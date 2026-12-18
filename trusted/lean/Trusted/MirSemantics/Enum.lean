-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Enum Admission and Value Validation (`Trusted.MirSemantics.Enum`)

Fieldless-enum discriminant rules, value well-formedness (`Val.ty?`,
`checkVal`, `checkArgsMatch`), ZST slot initialization (`liveUninitSlot`), and
pure list/string uniqueness helpers for $M_{\text{anneal}}$.
-/

/-- Check that `x` does not occur in `ys`. -/
noncomputable def natNotElem (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => !Nat.beq x y && natNotElem x ys

/-- Check that all elements of a `List Nat` are pairwise distinct. -/
noncomputable def natListPairwiseNe : List Nat → Bool
  | [] => true
  | x :: xs => natNotElem x xs && natListPairwiseNe xs

/-- Pure structural UTF-8 byte equality on `String`, defined over the locked
foundation primitives (`String.toByteArray`, `Array.toList`, and `List.beq`
over `UInt8`) without expanding `foundation-lock.json` to import
`Init.Data.String.Basic` (`String.decEq`). -/
noncomputable def stringBeq (a b : String) : Bool :=
  List.beq a.toByteArray.data.toList b.toByteArray.data.toList

/-- Check whether `s` has no UTF-8 bytes without comparing against `""`. -/
noncomputable def stringIsEmpty (s : String) : Bool :=
  s.toByteArray.data.toList.isEmpty

/-- Three-way comparison outcome for balanced-tree key ordering. -/
inductive ByteCmp where
  | lt
  | eq
  | gt

/-- Compare two `UInt8` bytes without requiring `Decidable` instances outside
the locked foundation imports. -/
noncomputable def byteCmp (x y : UInt8) : ByteCmp :=
  if Nat.blt x.toNat y.toNat then .lt
  else if Nat.blt y.toNat x.toNat then .gt
  else .eq

/-- Lexicographic byte-list comparison (`ByteCmp`). -/
noncomputable def byteListCmp : List UInt8 → List UInt8 → ByteCmp
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match byteCmp x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => byteListCmp xs ys

/-- Compare two byte lists 8 bytes per recursive call so long equal-prefix
identities stay shallow under `maxRecDepth`. -/
noncomputable def byteListCmp8 : List UInt8 → List UInt8 → ByteCmp
  | a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: as,
    b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: bs =>
    match byteCmp a1 b1 with
    | .lt => .lt | .gt => .gt | .eq =>
      match byteCmp a2 b2 with
      | .lt => .lt | .gt => .gt | .eq =>
        match byteCmp a3 b3 with
        | .lt => .lt | .gt => .gt | .eq =>
          match byteCmp a4 b4 with
          | .lt => .lt | .gt => .gt | .eq =>
            match byteCmp a5 b5 with
            | .lt => .lt | .gt => .gt | .eq =>
              match byteCmp a6 b6 with
              | .lt => .lt | .gt => .gt | .eq =>
                match byteCmp a7 b7 with
                | .lt => .lt | .gt => .gt | .eq =>
                  match byteCmp a8 b8 with
                  | .lt => .lt | .gt => .gt | .eq => byteListCmp8 as bs
  | xs, ys => byteListCmp xs ys

/-- Deterministic position-weighted byte checksum over `List UInt8` (unrolled
4 bytes per step). Used purely as a fast comparison pre-key in `IdentityKey`;
any checksum collision falls back to exact `byteListCmp8` comparison. -/
noncomputable def byteListTag (w sum : Nat) : List UInt8 → Nat
  | a1 :: a2 :: a3 :: a4 :: rest =>
    byteListTag (w + 4)
      (sum + w * a1.toNat + (w + 1) * a2.toNat +
        (w + 2) * a3.toNat + (w + 3) * a4.toNat)
      rest
  | a1 :: rest => byteListTag (w + 1) (sum + w * a1.toNat) rest
  | [] => sum

/-- Total comparison key pairing a deterministic checksum tag with the exact
UTF-8 byte sequence. For keys built by `identityKey?` (where
`tag = byteListTag 1 0 bytes`), `k1.bytes = k2.bytes ↔ identityKeyCmp k1 k2 =
.eq`. -/
structure IdentityKey where
  tag : Nat
  bytes : List UInt8

/-- Strict total order comparison over `IdentityKey`: compares `tag` first in
$O(1)$ (`Nat.blt`) and falls back to exact `byteListCmp8` when tags match. -/
noncomputable def identityKeyCmp (a b : IdentityKey) : ByteCmp :=
  if Nat.blt a.tag b.tag then .lt
  else if Nat.blt b.tag a.tag then .gt
  else byteListCmp8 a.bytes b.bytes

/-- Build the canonical `IdentityKey` for a non-empty `identity` string
(`none` on empty string). -/
noncomputable def identityKey? (identity : String) : Option IdentityKey :=
  match identity.toByteArray.data.toList with
  | [] => none
  | bs => some ⟨byteListTag 1 0 bs, bs⟩

/-- Red-Black tree node color for balanced $O(N \log N)$ identity indexing and
uniqueness checking. -/
inductive IdentityRbColor where
  | red
  | black

/-- Balanced Red-Black tree keyed by non-empty `IdentityKey`s with payload
type `α` for $O(\log N)$ uniqueness checking and lookup. -/
inductive IdentityRbTree (α : Type) where
  | empty
  | node :
      IdentityRbColor → IdentityRbTree α → IdentityKey → α →
        IdentityRbTree α → IdentityRbTree α

/-- Okasaki Red-Black rebalance step preserving in-order key sequence. -/
noncomputable def identityRbBalance {α : Type} :
    IdentityRbColor → IdentityRbTree α → IdentityKey → α →
      IdentityRbTree α → IdentityRbTree α
  | .black, .node .red (.node .red a x xv b) y yv c, z, zv, d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, .node .red a x xv (.node .red b y yv c), z, zv, d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, a, x, xv, .node .red (.node .red b y yv c) z zv d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, a, x, xv, .node .red b y yv (.node .red c z zv d) =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | c, a, x, xv, b => .node c a x xv b

/-- Insert `(k, v)` into `t`, returning `none` if an equal key is already
present. -/
noncomputable def identityRbInsertAux {α : Type} (k : IdentityKey) (v : α) :
    IdentityRbTree α → Option (IdentityRbTree α)
  | .empty => some (.node .red .empty k v .empty)
  | .node c l x xv r =>
    match identityKeyCmp k x with
    | .lt =>
      match identityRbInsertAux k v l with
      | none => none
      | some l' => some (identityRbBalance c l' x xv r)
    | .eq => none
    | .gt =>
      match identityRbInsertAux k v r with
      | none => none
      | some r' => some (identityRbBalance c l x xv r')

/-- Balanced insert returning `none` on collision and recoloring the root
black. -/
noncomputable def identityRbInsert {α : Type} (k : IdentityKey) (v : α)
    (t : IdentityRbTree α) : Option (IdentityRbTree α) :=
  match identityRbInsertAux k v t with
  | none => none
  | some .empty => some .empty
  | some (.node _ l x xv r) => some (.node .black l x xv r)

/-- Insert `(identity, v)` into `t`, returning `none` if `identity` is empty
or already present in `t`. -/
noncomputable def identityRbInsertByKey {α : Type} (identity : String)
    (v : α) (t : IdentityRbTree α) : Option (IdentityRbTree α) :=
  match identityKey? identity with
  | none => none
  | some k => identityRbInsert k v t

/-- Bind helper over `Option (IdentityRbTree α)` for chaining insertions. -/
noncomputable def identityRbInsertByKeyOpt {α : Type} (identity : String)
    (v : α) : Option (IdentityRbTree α) → Option (IdentityRbTree α)
  | none => none
  | some t => identityRbInsertByKey identity v t

/-- Single-pass balanced-tree builder unrolled 4 entries per recursive step so
crates with hundreds of items remain well within Lean's default
`maxRecDepth`, returning `none` if any `keyOf item` is empty or duplicated. -/
noncomputable def identityRbBuildAux {α β : Type} (keyOf : β → String)
    (valOf : β → α) : List β → IdentityRbTree α → Option (IdentityRbTree α)
  | [], t => some t
  | [x1], t => identityRbInsertByKey (keyOf x1) (valOf x1) t
  | [x1, x2], t =>
    identityRbInsertByKeyOpt (keyOf x2) (valOf x2)
      (identityRbInsertByKey (keyOf x1) (valOf x1) t)
  | [x1, x2, x3], t =>
    identityRbInsertByKeyOpt (keyOf x3) (valOf x3)
      (identityRbInsertByKeyOpt (keyOf x2) (valOf x2)
        (identityRbInsertByKey (keyOf x1) (valOf x1) t))
  | x1 :: x2 :: x3 :: x4 :: rest, t =>
    match identityRbInsertByKeyOpt (keyOf x4) (valOf x4)
        (identityRbInsertByKeyOpt (keyOf x3) (valOf x3)
          (identityRbInsertByKeyOpt (keyOf x2) (valOf x2)
            (identityRbInsertByKey (keyOf x1) (valOf x1) t))) with
    | none => none
    | some t' => identityRbBuildAux keyOf valOf rest t'

/-- Look up `k` inside an `IdentityRbTree α`. -/
noncomputable def identityRbLookupAux {α : Type} (k : IdentityKey) :
    IdentityRbTree α → Option α
  | .empty => none
  | .node _ l x v r =>
    match identityKeyCmp k x with
    | .lt => identityRbLookupAux k l
    | .eq => some v
    | .gt => identityRbLookupAux k r

/-- Look up the unique payload for `identity` in `t` in $O(\log N)$
comparisons. -/
noncomputable def identityRbLookup {α : Type} (t : IdentityRbTree α)
    (identity : String) : Option α :=
  match identityKey? identity with
  | none => none
  | some k => identityRbLookupAux k t

/-- Single-pass balanced-tree uniqueness check over `Body` identities. -/
noncomputable def bodiesHaveUniqueIdentitiesAux (bs : List Body)
    (t : IdentityRbTree Unit) : Bool :=
  (identityRbBuildAux
    (fun (b : Body) => b.identity) (fun _ => ()) bs t).isSome

/-- Extend or truncate an in-memory scalar enum tag `tagBits` of primitive
representation `(tagW, tagS)` to the enum's discriminant bit width `discrW`,
matching `read_discriminant` (`int_to_int_or_float`) in
`compiler/rustc_const_eval/src/interpret/discriminant.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.Discriminant.readDiscriminant`
(`vendor/lean-miri/Miri/Interpreter/Discriminant.lean`):

> "let discr_val = self.int_to_int_or_float(&tag_val, discr_layout).unwrap();
> let discr_bits = discr_val.to_scalar().to_bits(discr_layout.size)?;" -/
noncomputable def tagBitsToDiscrBits (tagW : IntWidth) (tagS : Bool)
    (discrW : IntWidth) (tagBits : BitVec 128) : BitVec 128 :=
  let extended :=
    if tagS then
      bvOfInt 128 (signExtendBits tagW tagBits)
    else
      truncateBits tagW tagBits
  truncateBits discrW extended

/-- Check that a fieldless enum descriptor `ety : EnumTy` is statically
well-formed:
1. `ety.discriminants` is non-empty and has fewer than $2^{32}$ variants,
   matching `lean-miri`'s `< 2^32` variant-index bound (used on `Niche`
   paths in `vendor/lean-miri/Miri/Interpreter/Discriminant.lean`). In `rustc`,
   `rustc_abi::VariantIdx` (`rustc_index::newtype_index!` in
   `compiler/rustc_abi/src/layout.rs`, with default `max` value `0xFFFF_FF00`
   supplied by `compiler/rustc_index_macros/src/newtype.rs:98`,
   `rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`) caps variant
   indices at `0xFFFF_FF00`; the small extra admitted range
   `[0xFFFF_FF01, 2^32)` cannot occur in real `rustc` MIR:

   > "rustc_index::newtype_index! {
   >     ...
   >     pub struct VariantIdx {
   >         /// Equivalent to `VariantIdx(0)`.
   >         const FIRST_VARIANT = 0;
   >     }
   > }"

2. Every entry `d ∈ ety.discriminants` fits unsigned in `ety.discrWidth`
   (`d < Nat.pow 2 ety.discrWidth.bitWidth`, matching `Discr.val` in
   `compiler/rustc_middle/src/ty/util.rs`).
3. All entries in `ety.discriminants` are pairwise distinct, matching the Rust
   Reference (`src/items/enumerations.md`, `rust-lang/reference`
   `a286e1ecb8ce193d50056e4bb042eea9b23876ef`):

   > "It is an error when two variants share the same discriminant."

4. `ety.tagRepr` accurately encodes every declared discriminant:
   - `.zeroSized` requires exactly 1 variant (`Variants::Single { index: 0 }`);
   - `.scalar tagW tagS` requires that truncating each `d` to `tagW` and
     re-extending via `tagBitsToDiscrBits tagW tagS ety.discrWidth` recovers
     `d` losslessly (`TagEncoding::Direct` in `tag_for_variant` /
     `read_discriminant`). -/
noncomputable def enumAdmitted (ety : EnumTy) : Bool :=
  !ety.discriminants.isEmpty &&
    Nat.blt ety.discriminants.length (Nat.pow 2 32) &&
    ety.discriminants.all
      (fun d => Nat.blt d (Nat.pow 2 ety.discrWidth.bitWidth)) &&
    natListPairwiseNe ety.discriminants &&
    match ety.tagRepr with
    | .zeroSized => Nat.beq ety.discriminants.length 1
    | .scalar tagW tagS =>
      ety.discriminants.all (fun d =>
        let dBits := BitVec.ofNat 128 d
        tagBitsToDiscrBits tagW tagS ety.discrWidth
          (truncateBits tagW dBits) == dBits)

/-- Check whether `ety` is an admitted 0-byte ZST 1-variant fieldless enum
(`Variants::Single { index: 0 }`). -/
noncomputable def isZstEnumTy (ety : EnumTy) : Bool :=
  match ety.tagRepr with
  | .zeroSized => enumAdmitted ety
  | .scalar _ _ => false

/-- Linear search from `idx` for the unique variant index whose declared
discriminant bit pattern equals `discrBits`. -/
noncomputable def findDiscrVariantAux (idx : Nat) (discrBits : BitVec 128) :
    List Nat → Option Nat
  | [] => none
  | d :: ds =>
    if BitVec.ofNat 128 d == discrBits then
      some idx
    else
      findDiscrVariantAux (idx + 1) discrBits ds

/-- Resolve a `discrWidth`-truncated discriminant bit pattern `discrBits` to its
0-based declaration variant index in `ds`, matching
`adt.discriminants(*self.tcx).find(|(_, var)| var.val == discr_bits)` in
`read_discriminant` (`compiler/rustc_const_eval/src/interpret/discriminant.rs`,
`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`). -/
noncomputable def findDiscrVariant? (discrBits : BitVec 128)
    (ds : List Nat) : Option Nat :=
  findDiscrVariantAux 0 discrBits ds

/-- Whether `n` is a Unicode scalar value, the values of Rust's `char`
(`src/types/char.md`, `rust-lang/reference`
`a286e1ecb8ce193d50056e4bb042eea9b23876ef`):

> "A value of type `char` is represented as a 32-bit unsigned word in the
> 0x0000 to 0xD7FF or 0xE000 to 0x10FFFF range. It is immediate [undefined
> behavior] to create a `char` that falls outside this range."

This is the check `Miri.Memory.ScalarInt.toChar`
(`vendor/lean-miri/Miri/Memory/ScalarInt.lean`) applies. -/
noncomputable def isUnicodeScalar (n : Nat) : Bool :=
  Nat.ble n 0x10ffff && !(Nat.ble 0xd800 n && Nat.ble n 0xdfff)

/-- The `i8` tag bit pattern of a `core::cmp::Ordering` value: `255` (`-1_i8`)
for `Less`, `0` for `Equal`, and `1` for `Greater`
(`library/core/src/cmp.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "// It has no special behavior, but does require that the three variants
> // `Less`/`Equal`/`Greater` remain `-1_i8`/`0_i8`/`+1_i8` respectively." -/
noncomputable def orderingTagBits : OrderingVal → Nat
  | .less => 255
  | .equal => 0
  | .greater => 1

/-- The `core::cmp::Ordering` value whose `i8` tag bit pattern is `bits`
(`orderingTagBits`), or `none` for any other bit pattern (an invalid tag). -/
noncomputable def orderingOfTagBits (bits : Nat) : Option OrderingVal :=
  if Nat.beq bits 255 then
    some .less
  else if Nat.beq bits 0 then
    some .equal
  else if Nat.beq bits 1 then
    some .greater
  else
    none

/-- Whether `ty` is the `(T, bool)` result type `.tuple [.int w s, .bool]` of
`BinOp::{Add,Sub,Mul}WithOverflow` on an integer `T`
(`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Like `Add`, but returns `(T, bool)` of both the wrapped result
> and a bool indicating whether it overflowed."

These are the only tuple types that $M_{\text{anneal}}$ executes. -/
noncomputable def isOverflowPairTy : MirTy → Bool
  | .tuple [.int _ _, .bool] => true
  | _ => false

namespace Val

/-- Intrinsic type and well-formedness of a runtime value `Val`: returns
`some ty` iff `v` is a well-formed scalar, boolean, `char`, `Ordering`, unit,
fieldless enum, or overflow-pair value of type `ty`. An overflow pair
`.tuple [.scalar sv, .bool b]` has type `.tuple [.int sv.width sv.signed,
.bool]` (`isOverflowPairTy`); every other tuple has no type. -/
noncomputable def ty? : Val → Option MirTy
  | .scalar sv => if sv.wf then some (.int sv.width sv.signed) else none
  | .bool _ => some .bool
  | .char _ => some .char
  | .ordering _ => some .ordering
  | .unit => some .unit
  | .enumVal ety v =>
    if enumAdmitted ety && Nat.blt v ety.discriminants.length then
      some (.enum ety)
    else
      none
  | .tuple [.scalar sv, .bool _] =>
    if sv.wf then some (.tuple [.int sv.width sv.signed, .bool]) else none
  | _ => none

end Val

/-- Check that runtime value `v` has a well-formed intrinsic type equal to
`ty`. -/
noncomputable def checkVal (v : Val) (ty : MirTy) : Bool :=
  match v.ty? with
  | some vTy => MirTy.beq vTy ty
  | none => false

/-- Check that argument list `vs` matches parameter type list `tys` in length
and element types. -/
noncomputable def checkArgsMatch : List Val → List MirTy → Bool
  | [], [] => true
  | v :: vs, ty :: tys => checkVal v ty && checkArgsMatch vs tys
  | _, _ => false

/-- Check whether `ty` belongs to the supported local-variable type fragment
(`.bool`, `.int`, `.char`, `.ordering`, `.unit`, uninhabited `.never`,
admitted fieldless `.enum`, or an overflow pair `.tuple [.int w s, .bool]`).
The fragment is wider than the name suggests; downstream proof modules refer
to the predicate by this name. -/
noncomputable def isSupportedScalarOrUnitTy : MirTy → Bool
  | .bool | .int _ _ | .char | .ordering | .unit | .never => true
  | .enum ety => enumAdmitted ety
  | .tuple fs => isOverflowPairTy (.tuple fs)
  | _ => false

/-- Initial state of a newly live local slot of type `ty`:
In `rustc_const_eval`
(`compiler/rustc_const_eval/src/interpret/discriminant.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and `lean-miri`
(`Miri/Interpreter/Immediate.lean`, `OperandMachine.lean`, and
`Discriminant.lean`), an inhabited 0-byte ZST (`MirTy.unit` or an admitted
`.zeroSized` 1-variant fieldless enum `Variants::Single { index: 0 }`) requires
zero initialized bytes in memory:

> "Variants::Single { index } => {
>     if op.layout().is_uninhabited() {
>         ...
>         throw_ub!(UninhabitedEnumVariantRead(Some(index)));
>     }
>     ...
>     return interp_ok(index);
> }"

Accordingly, live `.unit` locals start inhabited by `Val.unit` and live
`.zeroSized` fieldless enum locals start inhabited by `Val.enumVal ety 0` (and
`Operand.move` preserves their inhabited ZST value). All other local types
start uninitialized (`.immediate none`). -/
noncomputable def liveUninitSlot : MirTy → LocalSlot
  | .unit => .immediate (some .unit)
  | .enum ety =>
    if isZstEnumTy ety then .immediate (some (.enumVal ety 0))
    else .immediate none
  | _ => .immediate none

/-- Check whether `ty : MirTy` has a primitive-readable
`BackendRepr.Scalar (.Initialized ..)` or `BackendRepr.ScalarPair` layout in
`Miri.Interpreter.MemoryOperand.readImmediate`
(`Miri/Interpreter/MemoryOperand.lean`): `bool`, integers, `char`, and
overflow pairs. Fieldless enums and `Ordering` are not, because their layouts
in $M_{\text{ref}}$ mark the tag scalar `.Union` (see
`Trusted.Correspondence.refEnumLayoutData`). -/
noncomputable def isPrimitiveReadableTy : MirTy → Bool
  | .bool | .int _ _ | .char => true
  | .tuple fs => isOverflowPairTy (.tuple fs)
  | _ => false

/-- Check whether `ty` is an integer-like cast source (an integer, `bool`, or
`char`), the source types that `CastKind::IntToInt` admits in
`compiler/rustc_const_eval/src/interpret/cast.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.Cast.cast`:

> "match sourceKind with
> | .integer _ | .boolean | .character => pure ()
> | _ => invalid \"IntToInt/IntToFloat source type is not integer-like\""
> (`vendor/lean-miri/Miri/Interpreter/Cast.lean`) -/
noncomputable def isIntLikeTy : MirTy → Bool
  | .bool | .int _ _ | .char => true
  | _ => false

/-! ## Profile v2 Value and Type Predicates -/

/- Profile v2 static local and pointee type admission and runtime value checks.
-/

/-- Return `true` when `MirTy.simd elem lanes alignLog2` has a valid packed
fixed-width SIMD layout with zero trailing padding: `1 ≤ lanes ≤ 32768`
(`rustc` `MAX_SIMD_LANES`), byte size below `2^61`
(`TargetDataLayout::obj_size_bound`), alignment at least the lane's natural
alignment and at most `2^29` (`rustc_abi::Align::MAX`), and byte size a
multiple of alignment. -/
noncomputable def simdAdmitted (elem : SimdElemTy)
    (lanes alignLog2 : Nat) : Bool :=
  let size := lanes * elem.byteSize
  Nat.blt 0 lanes &&
    Nat.ble lanes 32768 &&
    Nat.blt size (Nat.pow 2 61) &&
    Nat.ble elem.alignLog2 alignLog2 &&
    Nat.ble alignLog2 29 &&
    Nat.beq (Nat.mod size (Nat.pow 2 alignLog2)) 0

/-- Validate a single SIMD lane value `v` against `elem : SimdElemTy`. -/
noncomputable def checkSimdLaneVal : SimdElemTy → Val → Bool
  | .int w s, .scalar sv => checkVal (.scalar sv) (.int w s)
  | .float w, .scalar sv => checkVal (.scalar sv) (.int w.bitsWidth false)
  | _, _ => false

mutual
  /-- Whether `ty` contains a `MirTy.fnPtr` anywhere in its runtime value
  representation (so its encoded bytes may carry reserved symbolic provenance
  `some 0` or data provenance under `tbValBytesProvOk`). -/
  noncomputable def tyHasFnPtrV2 : MirTy → Bool
    | .fnPtr _ => true
    | .array e _ | .option e | .recAdt _ e | .unsafeCell e => tyHasFnPtrV2 e
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasFnPtrV2 fs
    | _ => false

  noncomputable def tyListHasFnPtrV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasFnPtrV2 t || tyListHasFnPtrV2 ts
end

/-- Return `true` when `ty` is a provenance-free atomic scalar element (`bool`
or primitive integer). -/
noncomputable def isAtomicDataElemTyV2 : MirTy → Bool
  | .bool | .int _ _ => true
  | _ => false

mutual
  /-- Return `true` when `ty` is a fixed-size data type (without nested
  references or raw pointers) whose memory layout and byte representation are
  modeled in Profile v2: Profile v1 scalar types other than overflow pairs,
  admitted fieldless enums, admitted packed SIMD vectors, fixed-size arrays,
  structs, and payload enums whose fields/variants are all data types. (A
  struct or payload enum must also have a valid layout, `layoutOfTyV2`, before
  any memory access at its type.)

  A union must not have a field containing a function pointer
  (`tyListHasFnPtrV2`). Writing a reified function pointer (reserved symbolic
  provenance `some 0`, offset `callee + 1`) into one field and reading another
  field as an integer would observe the symbolic body index rather than the
  address Miri reports. -/
  noncomputable def isSupportedV2DataTy : MirTy → Bool
    | .nonZero _ _ | .float _ | .fnDef _ | .fnPtr _ => true
    | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
    | .array elem _ => isSupportedV2DataTy elem
    | .struct_ _ fs => isSupportedV2DataTyList fs
    | .union_ _ fs =>
      !fs.isEmpty && isSupportedV2DataTyList fs && !tyListHasFnPtrV2 fs
    | .adtEnum _ vs => isSupportedV2DataTyList vs
    | .unsafeCell inner => isSupportedV2DataTy inner
    | .atomic inner => isAtomicDataElemTyV2 inner
    | ty => !isOverflowPairTy ty && isSupportedScalarOrUnitTy ty

  noncomputable def isSupportedV2DataTyList : List MirTy → Bool
    | [] => true
    | t :: ts => isSupportedV2DataTy t && isSupportedV2DataTyList ts
end

/-- Return `true` when `ty` belongs to the Profile v2 structural `PartialEq`
fragment (`bool`, integers, `char`, `()`, `Ordering`, and fixed-size arrays
thereof), excluding user-defined `enum`s whose `PartialEq` impl may be
non-structural (`library/core/src/marker.rs` and `library/core/src/cmp.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "StructuralPartialEq for
>     usize, u8, u16, u32, u64, u128,
>     isize, i8, i16, i32, i64, i128,
>     bool,
>     char,
>     ...
>     (),
>     {T, const N: usize} [T; N],"
> "#[derive_const(Clone, Eq, PartialOrd, Ord, PartialEq)]
> ...
> pub enum Ordering {" -/
noncomputable def isArrayEqElemSupported : MirTy → Bool
  | .bool | .int _ _ | .float _ | .char | .unit | .ordering => true
  | .array elem _ => isArrayEqElemSupported elem
  | _ => false

mutual
  noncomputable def isStructuralArrayEqElemV2 : MirTy → Bool
    | .bool | .int _ _ | .float _ | .char | .unit | .ordering => true
    | .enum ety => enumAdmitted ety
    | .array elem _ => isStructuralArrayEqElemV2 elem
    | .struct_ _ fs => isStructuralArrayEqElemListV2 fs
    | .adtEnum _ vs => isStructuralArrayEqElemListV2 vs
    | _ => false

  noncomputable def isStructuralArrayEqElemListV2 : List MirTy → Bool
    | [] => true
    | t :: ts =>
      isStructuralArrayEqElemV2 t && isStructuralArrayEqElemListV2 ts
end

/-- Return `true` when `inner` uses `rustc` `TagEncoding::Direct` with fixed
layout (scalar integers and raw pointers; no niche packing inside
`Option<inner>`, and no `#[repr(Rust)]` tuple or range reordering). -/
noncomputable def isNicheFreeOptionPayloadV2 : MirTy → Bool
  | .int _ _ | .rawPtr _ _ => true
  | _ => false

/-- Return `true` when `inner` has a verified `rustc` layout inside
`Option<inner>` (explicit `.unit`/`.bool`/1-level `.ref` niche cases, or
niche-free `TagEncoding::Direct` payloads). Nested references `&&T` stay
excluded from `Option`. -/
noncomputable def isOptionPayloadSupportedV2 (inner : MirTy) : Bool :=
  match inner with
  | .unit | .bool => true
  | .ref _ (.ref _ _) => false
  | .ref _ .fmtFormatter => false
  | .ref _ _ => true
  | _ => isNicheFreeOptionPayloadV2 inner


/-- Return `true` when `ty` is a sized Profile v2 pointee or slice-element type
containing no nested references or raw pointers and having a fixed, guaranteed
ABI representation across `rustc` field optimizations, so flat 1-level
`refValidInMem` and `refsStayInCallerMem` remain sound without modeling
`#[repr(Rust)]` field permutation or recursive pointer chasing.

All tuples (`OverflowPair` and general `.tuple`) and `Range`/`RangeTo`/
`RangeFrom` return `false` here (they remain local-only in
`isSupportedV2LocalTy`): `rustc` lays out tuples and `#[repr(Rust)]` structs
via `univariant` (`compiler/rustc_ty_utils/src/layout.rs:571-575` and
`compiler/rustc_abi/src/layout.rs:1111-1120`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), which reorders fields:

> "ty::Tuple(tys) => {
>     ...
>     univariant(tys, kind)?
> }"
> "let optimize_field_order = !repr.inhibit_struct_field_reordering();
> ...
> if optimize_field_order && fields.len() > 1 {"

`library/core/src/ops/range.rs:82,197,281` declares `Range`, `RangeFrom`,
and `RangeTo` without `#[repr(C)]`, so their in-memory layout is also governed
by `univariant`. `.option inner` additionally requires
`isOptionPayloadSupportedV2 inner` so unmodeled nested options such as
`&Option<Option<u8>>` fail closed. Structs also return `false` here: their
layout comes from `rustc` (`Trusted.MirAst.StructLayout`), and
`isSupportedV2PointeeTy` admits them through `isSupportedV2DataTy`. -/
noncomputable def isSizedNoRefV2Ty : MirTy → Bool
  | .bool | .int _ _ | .nonZero _ _ | .float _ | .fnDef _ | .fnPtr _
  | .char | .ordering | .unit | .never => true
  | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
  | .enum ety => enumAdmitted ety
  | .option inner => isSizedNoRefV2Ty inner && isOptionPayloadSupportedV2 inner
  | .tuple _ | .array _ _ | .vec _ | .box _ | .ref _ _ | .rawPtr _ _ | .slice _
  | .unsupported
  | .str
  | .rangeTo _
  | .rangeFrom _
  | .range _
  | .struct_ _ _
  | .recAdt _ _
  | .recSelf _
  | .adtEnum _ _
  | .dynTrait _
  | .dynMetadata _
  | .fmtFormatter
  | .union_ _ _
  | .unsafeCell _
  | .atomic _ => false

mutual
  /-- Return `true` when `ty` is structurally inhabited in Rust (has at least
  one valid runtime value):
  - `.never`, `.unsupported`, and unsized `.slice` and `.str` have no value
    (`false`);
  - `.enum ety`: inhabited iff `enumAdmitted ety` (which requires
    `!ety.discriminants.isEmpty`);
  - `.array elem n`: `[T; 0]` is inhabited by `Val.array []` even when `T` is
    uninhabited (`[!; 0]`), whereas `[T; n + 1]` requires
    `isInhabitedV2Ty elem`;
  - `.tuple fs` and `.struct_ _ fs`: inhabited iff every field type is
    inhabited, and `.recAdt _ defn` iff `defn` is (its back edges `.recSelf`
    count as inhabited);
  - `.adtEnum _ vs`: inhabited iff some variant's payload struct is, as
    `rustc` treats an enum;
  - `.option _`: always inhabited by `None` (`Val.optionVal none`);
  - `.ref _ (.slice _)`, `.ref _ .str`, and `.ref _ (.dynTrait _)`: treated as
    inhabited wide references, whereas a thin reference `.ref _ pt` requires
    `isInhabitedV2Ty pt`;
  - `.vec _`: always inhabited by an empty `Vec`; `.box (.slice _)` by an
    empty boxed slice, whereas `.box pt` requires `isInhabitedV2Ty pt`;
  - primitives (`.bool`, `.int`, `.char`, `.ordering`, `.unit`), `.rawPtr`, and
    `Range`/`RangeTo`/`RangeFrom` over `usize` are inhabited. -/
  noncomputable def isInhabitedV2Ty : MirTy → Bool
    | .bool | .int _ _ | .nonZero _ _ | .float _ | .fnDef _ | .fnPtr _
    | .char | .ordering | .unit | .dynMetadata _ => true
    | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
    | .never | .slice _ | .str | .fmtFormatter | .dynTrait _ | .unsupported => false
    | .enum ety => enumAdmitted ety
    | .array elem n => Nat.beq n 0 || isInhabitedV2Ty elem
    | .tuple fs => isInhabitedV2TyList fs
    | .struct_ _ fs => isInhabitedV2TyList fs
    | .union_ _ fs => isInhabitedV2TyAny fs
    | .adtEnum _ vs => isInhabitedV2TyAny vs
    | .recAdt _ defn => isInhabitedV2Ty defn
    | .unsafeCell inner | .atomic inner => isInhabitedV2Ty inner
    -- A back edge is the pointee of a `Box` or `Vec` (`recTyWfV2`), which
    -- `rustc` treats as inhabited whatever the pointee.
    | .recSelf _ => true
    | .option _ => true
    | .ref _ (.slice _) | .ref _ .str | .ref _ (.dynTrait _) => true
    | .ref .mut .fmtFormatter => true
    | .ref .shared .fmtFormatter => false
    | .ref _ pt => isInhabitedV2Ty pt
    | .rawPtr _ _ => true
    | .vec _ => true
    | .box (.slice _) => true
    | .box pt => isInhabitedV2Ty pt
    | .rangeTo (.int .isize false) | .rangeFrom (.int .isize false)
    | .range (.int .isize false) => true
    | .rangeTo _ | .rangeFrom _ | .range _ => false

  noncomputable def isInhabitedV2TyList : List MirTy → Bool
    | [] => true
    | t :: ts => isInhabitedV2Ty t && isInhabitedV2TyList ts

  noncomputable def isInhabitedV2TyAny : List MirTy → Bool
    | [] => false
    | t :: ts => isInhabitedV2Ty t || isInhabitedV2TyAny ts
end

/-- Return `true` when `ty` is an admitted atomic element type (`bool`,
primitive integer, or raw pointer to a sized-no-ref or Profile v2 data
pointee). -/
noncomputable def isAtomicElemTyV2 : MirTy → Bool
  | .bool | .int _ _ => true
  | .rawPtr _ pt => isSizedNoRefV2Ty pt || isSupportedV2DataTy pt
  | _ => false

/-- Profile v2 sized pointee admission for thin references and raw pointers:
the union of the ref-free sized types handled by the core contracts
(`isSizedNoRefV2Ty`) and the fixed-size array data types
(`isSupportedV2DataTy`). -/
noncomputable def isSupportedV2PointeeTy : MirTy → Bool
  | .atomic inner => isAtomicElemTyV2 inner
  | pt => isSizedNoRefV2Ty pt || isSupportedV2DataTy pt

/-- Owned `Vec`/`Box` heap-handle types, which `&Vec<T>` / `&Box<T>`
references point to (their element admission is checked by
`isSupportedV2LocalTy`). -/
noncomputable def isHeapHandleTyV2 : MirTy → Bool
  | .vec _ | .box _ => true
  | _ => false

mutual
  /-- Return `true` when `ty` is owned Profile v2 data: a data type
  (`isSupportedV2DataTy`), a `Vec<T>`, `Box<T>`, or `Box<[T]>` handle whose
  element `T` is owned data, an `Option` of such a handle (encoded through
  the handle's niche, `encodeValV2`) or of plain sized data
  (`isSizedNoRefV2Ty`), a struct or payload enum (`.adtEnum`) whose fields
  are all owned data, or a self-recursive struct (`.recAdt`) whose
  definition is owned data, where the struct's back edges
  `Box<Self>`/`Vec<Self>` count as owned.
  Owned data has no references or raw pointers, so its only indirections are
  the heap buffers its handles own. Validating it (`ownedValidInMem`) recurses
  on the type, except that a self-recursive struct's unbounded chain of
  buffers is walked with fuel (`recOwnedValidV2`).

  Owned data that contains a handle is never `isSupportedV2DataTy`: it may
  sit in a local, behind a reference, in a heap buffer, or in a fixed-size
  array of owned data, but never behind a raw pointer, so the model's byte
  encoding of a handle (`encodeValV2`) is never observable by reinterpreting
  bytes. -/
  noncomputable def isOwnedDataTyV2 : MirTy → Bool
    -- A back edge of a self-recursive struct: its pointee is the enclosing
    -- binder, which is owned data when its definition is (`recTyWfV2` binds
    -- every `.recSelf` at admission).
    | .vec (.recSelf _) | .box (.recSelf _) => true
    | .vec e => isOwnedDataTyV2 e
    | .box (.slice e) => isOwnedDataTyV2 e
    | .box p => isOwnedDataTyV2 p
    | .struct_ _ fs => isOwnedDataTyListV2 fs
    -- An array is owned data when its element is, such as `[Type; 10]`,
    -- whose elements own `Box`es.
    | .array elem _ => isOwnedDataTyV2 elem
    -- `Option` of a handle uses the handle's niche; `Option` of plain sized
    -- data has its `rustc` layout (`isSizedNoRefV2Ty`, `layoutOfTyV2`).
    | .option inner =>
      isHeapHandleTyV2 inner && isOwnedDataTyV2 inner ||
        isSizedNoRefV2Ty (.option inner)
    | .recAdt _ defn => isOwnedDataTyV2 defn
    -- A payload enum is owned data when every variant's payload struct is.
    | .adtEnum _ vs => isOwnedDataTyListV2 vs
    | .unsafeCell inner => isOwnedDataTyV2 inner
    | ty => isSupportedV2DataTy ty

  noncomputable def isOwnedDataTyListV2 : List MirTy → Bool
    | [] => true
    | t :: ts => isOwnedDataTyV2 t && isOwnedDataTyListV2 ts
end

mutual
  /-- Return `true` when `ty` contains an owned `Vec` or `Box` handle (itself,
  or in a field, tuple component, array element, or `Option` payload). -/
  noncomputable def tyHasHeapHandleV2 : MirTy → Bool
    | .vec _ | .box _ => true
    | .array elem _ | .option elem | .unsafeCell elem => tyHasHeapHandleV2 elem
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasHeapHandleV2 fs
    | .recAdt _ defn => tyHasHeapHandleV2 defn
    | _ => false

  noncomputable def tyListHasHeapHandleV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasHeapHandleV2 t || tyListHasHeapHandleV2 ts
end

/-- Return `true` when `pt` may be the pointee of the inner reference of an
intra-body `&&T` local: a sized type with no reference or raw pointer at its
top, so the local is exactly two references deep, that `isSupportedV2LocalTy`
admits behind a 1-level reference. -/
noncomputable def isNestedRefInnerPointeeV2 : MirTy → Bool
  | .slice _ | .ref _ _ | .rawPtr _ _ => false
  | .vec elem => isOwnedDataTyV2 elem
  | .box (.slice elem) => isOwnedDataTyV2 elem
  | .box pt => isOwnedDataTyV2 pt
  | pt => isSupportedV2PointeeTy pt || isOwnedDataTyV2 pt

mutual
  noncomputable def isRefEnumFieldTyV2 : MirTy → Bool
    | .ref .shared (.slice elemTy) =>
      isSizedNoRefV2Ty elemTy || isOwnedDataTyV2 elemTy ||
        isSharedRefAggregateTyV2 elemTy
    | .ref .shared .str => true
    | .ref .shared pt =>
      isNestedRefInnerPointeeV2 pt ||
        isSharedRefAggregateTyV2 pt
    | .struct_ _ fs => isRefEnumFieldsV2 fs
    | .adtEnum _ vs => isRefEnumVariantsV2 vs
    | .array elem _ => isRefEnumFieldTyV2 elem
    | ty => isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty

  noncomputable def isSharedRefAggregateTyV2 : MirTy → Bool
    | .struct_ _ fs => isRefEnumFieldsV2 fs
    | .adtEnum _ vs => isRefEnumVariantsV2 vs
    | .array elem _ => isSharedRefAggregateTyV2 elem
    | _ => false

  noncomputable def isRefEnumVariantsV2 : List MirTy → Bool
    | [] => true
    | .struct_ _ fs :: vs => isRefEnumFieldsV2 fs && isRefEnumVariantsV2 vs
    | _ :: _ => false

  noncomputable def isRefEnumFieldsV2 : List MirTy → Bool
    | [] => true
    | f :: fs => isRefEnumFieldTyV2 f && isRefEnumFieldsV2 fs
end

mutual
  noncomputable def fieldHasRefV2 : MirTy → Bool
    | .ref _ _ => true
    | .struct_ _ fs => fieldsHaveRefV2 fs
    | .adtEnum _ vs => fieldsHaveRefV2 vs
    | .array elem _ => fieldHasRefV2 elem
    | _ => false

  /-- Whether some field in `fs` contains a reference (directly or inside a
  nested struct or enum). -/
  noncomputable def fieldsHaveRefV2 : List MirTy → Bool
    | [] => false
    | f :: fs => fieldHasRefV2 f || fieldsHaveRefV2 fs
end

/-- Whether some payload struct in `vs` has a reference field. -/
noncomputable def variantsHaveRefFieldV2 : List MirTy → Bool
  | [] => false
  | .struct_ _ fs :: vs => fieldsHaveRefV2 fs || variantsHaveRefFieldV2 vs
  | _ :: vs => variantsHaveRefFieldV2 vs

/-- Return `true` when `ty` is a payload enum, such as `Result<&T, E>`, with
at least one reference field, whose variant fields are 1-level shared
references or heap-free owned data (`isRefEnumVariantsV2`). Such an enum is
not owned data: it has no drop glue,
and it may be a local, an argument, or a return value, but never a heap
element, an array element, a struct field, an `Option` payload, or a pointee,
so every reference in it is visible to the 1-level reference checks
(`refsValidInMem`, `refAccessSpans`, `refAllocIds`, `ptrOrRefAllocIds`). -/
noncomputable def isRefEnumTyV2 : MirTy → Bool
  | .adtEnum _ vs => isRefEnumVariantsV2 vs && variantsHaveRefFieldV2 vs
  | _ => false

mutual
  /-- Whether `ty` is or contains an overflow-pair tuple
  (`.tuple [.int w s, .bool]`) anywhere in its structure. Used to keep
  overflow pairs and any payload enum carrying one strictly non-addressable so
  `encodeValV2`/`decodeValV2` and memory promotion never inspect their
  unspecified `#[repr(Rust)]` tuple layout. -/
  noncomputable def tyHasOverflowPairV2 : MirTy → Bool
    | .tuple fs => isOverflowPairTy (.tuple fs) || tyListHasOverflowPairV2 fs
    | .array elem _ | .option elem | .vec elem | .box elem
    | .ref _ elem | .rawPtr _ elem | .slice elem
    | .rangeTo elem | .rangeFrom elem | .range elem
    | .unsafeCell elem | .atomic elem => tyHasOverflowPairV2 elem
    | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasOverflowPairV2 fs
    | .recAdt _ defn => tyHasOverflowPairV2 defn
    | _ => false

  noncomputable def tyListHasOverflowPairV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasOverflowPairV2 t || tyListHasOverflowPairV2 ts
end

mutual
  /-- Return `true` when `ty` may be a field of a non-addressable payload enum
  carrying overflow-pair fields (`isOverflowPairEnumTyV2`): an overflow pair
  `(int, bool)`, a nested payload enum whose variants all satisfy
  `isOverflowPairEnumVariantsV2`, or heap-handle-free owned data. -/
  noncomputable def isOverflowPairEnumFieldTyV2 : MirTy → Bool
    | .tuple fs => isOverflowPairTy (.tuple fs)
    | .adtEnum _ vs => isOverflowPairEnumVariantsV2 vs
    | ty => isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty

  /-- Every variant in `vs` is a payload struct whose fields all satisfy
  `isOverflowPairEnumFieldTyV2`. -/
  noncomputable def isOverflowPairEnumVariantsV2 : List MirTy → Bool
    | [] => true
    | .struct_ _ fs :: vs =>
      isOverflowPairEnumFieldsV2 fs && isOverflowPairEnumVariantsV2 vs
    | _ :: _ => false

  noncomputable def isOverflowPairEnumFieldsV2 : List MirTy → Bool
    | [] => true
    | f :: fs =>
      isOverflowPairEnumFieldTyV2 f && isOverflowPairEnumFieldsV2 fs
end

/-- Return `true` when `ty` is a non-addressable payload enum, such as
`Result<(i128, bool), E>` or `ControlFlow<Result<Infallible, E>, (i128, bool)>`,
carrying at least one overflow-pair field (`tyListHasOverflowPairV2 vs`) whose
variant fields are overflow pairs, nested overflow-pair enums, or
heap-handle-free owned data (`isOverflowPairEnumVariantsV2`).

Such an enum is NOT owned data (`isOwnedDataTyV2`), NOT a data type
(`isSupportedV2DataTy`), NOT a pointee (`isSupportedV2PointeeTy`), and NOT a
shared-ref enum (`isSharedRefStructOrEnumTy`). It has no drop glue, no
references, and no heap handles, and stays a register-only local value — never
behind `&`, `&mut`, `*const`, `*mut`, or inside `Vec`, `Box`, `[T; N]`,
`struct`, `union`, `Option`, or `.rodata` — so `encodeValV2`/`decodeValV2`
never inspect its bytes. -/
noncomputable def isOverflowPairEnumTyV2 : MirTy → Bool
  | .adtEnum _ vs =>
    isOverflowPairEnumVariantsV2 vs && tyListHasOverflowPairV2 vs
  | _ => false

/-- Return `true` when `ty` is a non-recursive struct or payload enum whose
only references are read-only `.shared` references (no `.mut` refs, no raw
pointers, no `UnsafeCell`, no heap handles) and that carries at least one
`.shared` reference. -/
noncomputable def isSharedRefStructOrEnumTy : MirTy → Bool
  | .struct_ _ fs => isRefEnumFieldsV2 fs && fieldsHaveRefV2 fs
  | .adtEnum _ vs => isRefEnumVariantsV2 vs && variantsHaveRefFieldV2 vs
  | .array elem _ =>
    isSharedRefStructOrEnumTy elem ||
      match elem with
      | .ref .shared .str | .ref .shared (.dynTrait _) => true
      | _ => false
  | _ => false

/-- Return `true` when `ty` may appear as a field of a non-recursive
reference-bearing struct passed behind `&mut S` (such as a state-mutating
`FnMut` closure environment capturing `&mut T` / `&mut [T]` / `&T` / owned
fields, with no raw pointers, no `UnsafeCell`/`Atomic`, and no heap handles). -/
noncomputable def isMutRefOnlyStructFieldV2 : MirTy → Bool
  | .ref _ (.slice elemTy) => isSizedNoRefV2Ty elemTy || isOwnedDataTyV2 elemTy
  | .ref _ .str => true
  | .ref _ .fmtFormatter => false
  | .ref _ pt => isNestedRefInnerPointeeV2 pt
  | otherTy => isOwnedDataTyV2 otherTy && !tyHasHeapHandleV2 otherTy

noncomputable def isMutRefOnlyStructFieldsV2 : List MirTy → Bool
  | [] => true
  | f :: fs => isMutRefOnlyStructFieldV2 f && isMutRefOnlyStructFieldsV2 fs

noncomputable def fieldsHaveMutRefV2 : List MirTy → Bool
  | [] => false
  | (.ref .mut _) :: _ => true
  | _ :: fs => fieldsHaveMutRefV2 fs

/-- Return `true` when `ty` is a non-recursive struct whose fields satisfy
`isMutRefOnlyStructFieldsV2` and that carries at least one `.mut` reference
field (no raw pointers, no `UnsafeCell`/`Atomic`, no heap handles). Such a
struct may be referenced via `.ref .mut` (e.g. a state-mutating `FnMut`
closure's `&mut self` environment), never via `.ref .shared`. -/
noncomputable def isMutRefOnlyStructTyV2 : MirTy → Bool
  | .struct_ _ fs => isMutRefOnlyStructFieldsV2 fs && fieldsHaveMutRefV2 fs
  | _ => false

mutual
  /-- Return `true` when `ty` is or contains a two-level reference (`&&T`) or
  a mutable reference to a reference-bearing struct/enum (`&mut S` where
  `isSharedRefStructOrEnumTy S` or `isMutRefOnlyStructTyV2 S`, such as
  `&mut core::slice::Iter<'a, T>` or a state-mutating `FnMut` closure
  environment). -/
  noncomputable def tyHasNestedRefV2 : MirTy → Bool
    | .ref _ (.ref _ _) => true
    | .ref .mut pt => isSharedRefStructOrEnumTy pt || isMutRefOnlyStructTyV2 pt
    | .tuple fs => tyListHasNestedRefV2 fs
    | .option inner | .unsafeCell inner => tyHasNestedRefV2 inner
    | _ => false

  noncomputable def tyListHasNestedRefV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasNestedRefV2 t || tyListHasNestedRefV2 ts
end

mutual
  noncomputable def tyHasPtrOrRefLeafV2 : MirTy → Bool
    | .ref _ _ | .rawPtr _ _ | .dynTrait _ | .dynMetadata _ => true
    | .array elem _ => tyHasPtrOrRefLeafV2 elem
    | .option elem | .rangeTo elem | .rangeFrom elem | .range elem =>
      tyHasPtrOrRefLeafV2 elem
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasPtrOrRefLeafV2 fs
    | .recAdt _ defn => tyHasPtrOrRefLeafV2 defn
    | .unsafeCell elem | .atomic elem => tyHasPtrOrRefLeafV2 elem
    | _ => false

  noncomputable def tyListHasPtrOrRefLeafV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasPtrOrRefLeafV2 t || tyListHasPtrOrRefLeafV2 ts
end

mutual
  /-- Return `true` when `ty` may be a field of a non-recursive `Freeze`
  struct carrying borrowed references or raw pointers
  (`isPtrOrRefStructTyV2`):
  - 1-level shared/mutable thin, slice, or `str` references (`&str`,
    `&mut str`), excluding two-level `&&T` / `& &mut T` and `&*const T`;
  - 1-level `*const`/`*mut` raw pointers to `isSupportedV2PointeeTy`,
    sized-no-ref slices `[T]`, or `str`;
  - nested non-recursive `isPtrOrRefStructTyV2` structs (or fixed-size
    arrays thereof);
  - heap-handle-free owned data
    (`isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty`). -/
  noncomputable def isPtrOrRefStructFieldTyV2 : MirTy → Bool
    | .ref _ (.slice elemTy) => isSizedNoRefV2Ty elemTy || isOwnedDataTyV2 elemTy
    | .ref _ .str => true
    | .ref _ .fmtFormatter => false
    | .ref _ pointee => isNestedRefInnerPointeeV2 pointee
    | .rawPtr _ (.slice elemTy) => isSizedNoRefV2Ty elemTy
    | .rawPtr _ .str => true
    | .rawPtr _ pointee => isSupportedV2PointeeTy pointee
    | .struct_ _ fs => isPtrOrRefStructFieldsV2 fs
    | .adtEnum l vs =>
      isSharedRefStructOrEnumTy (.adtEnum l vs) ||
        (isOwnedDataTyV2 (.adtEnum l vs) && !tyHasHeapHandleV2 (.adtEnum l vs))
    | .array (.struct_ _ fs) _ => isPtrOrRefStructFieldsV2 fs
    | .unsafeCell inner => isPtrOrRefStructFieldTyV2 inner
    | .atomic inner => isAtomicElemTyV2 inner
    | otherTy => isOwnedDataTyV2 otherTy && !tyHasHeapHandleV2 otherTy

  noncomputable def isPtrOrRefStructFieldsV2 : List MirTy → Bool
    | [] => true
    | f :: fs => isPtrOrRefStructFieldTyV2 f && isPtrOrRefStructFieldsV2 fs
end

/-- Return `true` when `ty` is a non-recursive struct whose fields satisfy
`isPtrOrRefStructFieldsV2` and that carries at least one `.ref` or `.rawPtr`
field (directly or in a nested struct/array). Such a struct may appear as a
local, argument, return value, fixed-array element, or tuple element, without
admitting two-level indirections like `&StructWithRef`. -/
noncomputable def isPtrOrRefStructTyV2 : MirTy → Bool
  | .struct_ _ fs =>
    isPtrOrRefStructFieldsV2 fs && tyListHasPtrOrRefLeafV2 fs
  | _ => false

mutual
  /-- Return `true` when `ty` may own a nested heap buffer two or more handles
  deep (`Vec<Vec<T>>`, `Box<Box<T>>`, `Box<StructWithVec>`, or a self-recursive
  `.recAdt`) or reach an owned heap buffer through a reference (`&Vec<T>`,
  `&mut Vec<T>`, `&Box<T>`, `&mut Box<T>`, `&[Vec<T>]`, `&mut [Vec<T>]`, or a
  reference to a struct/enum containing a handle), whose inner buffer spans live
  in `MemoryState`. -/
  noncomputable def tyHasNestedHeapHandleV2 : MirTy → Bool
    | .vec elem => tyHasHeapHandleV2 elem
    | .box (.slice elem) => tyHasHeapHandleV2 elem
    | .box pt => tyHasHeapHandleV2 pt
    | .ref _ (.slice elem) => tyHasHeapHandleV2 elem
    | .ref _ pt => tyHasHeapHandleV2 pt
    | .array elem _ | .option elem | .unsafeCell elem =>
      tyHasNestedHeapHandleV2 elem
    | .tuple fs | .struct_ _ fs | .adtEnum _ fs =>
      tyListHasNestedHeapHandleV2 fs
    | .union_ _ fs => tyListHasNestedHeapHandleV2 fs
    | .recAdt _ defn => tyHasHeapHandleV2 defn
    | _ => false

  noncomputable def tyListHasNestedHeapHandleV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasNestedHeapHandleV2 t || tyListHasNestedHeapHandleV2 ts
end

mutual
  /-- Return `true` when `ty` is a valid Profile v2 sized local type
  (scalars, booleans, `char`, `Ordering`, `()`, `!`, admitted fieldless enums,
  owned-data structs, non-recursive `Freeze` structs carrying 1-level
  reference or raw-pointer fields (`isPtrOrRefStructTyV2`), fixed-size arrays
  `[T; N]` of data types, owned-data types, or `isPtrOrRefStructTyV2` structs,
  tuples, supported `Option`, `Range`/`RangeTo`/`RangeFrom` over `usize`,
  shared and mutable `&str`/`&mut str`, flat non-nested pointers or references
  to ref-free sized, fixed-array, or slice pointees, and bounded two-level
  shared `&&T`, `& &mut T`, `&&[T]`, `& &mut [T]`, `&&str`, and `& &mut str`
  intra-body references whose inner 1-level reference is itself an admitted
  local, as `<&T as PartialEq>` temporaries, slice/byteorder loops, and
  match-guard bindings create). Structs matching `isPtrOrRefStructTyV2` are
  admitted only as locals, arguments, returns, fixed-array elements, and tuple
  elements — never behind a reference or raw pointer, inside `Option`, or
  inside `Vec`/`Box` — and any body (or struct) mixing references and raw
  pointers remains refused by `bodyMixesRefsAndRawPtrsV2`. All other nested
  references/pointers (`&&&T`, `&mut &T`, `&mut &mut T`, `&mut &[T]`,
  `&mut &str`, `&mut &mut str`, `&&[&T]`, `*mut &T`, `&[&T]`, `[&T; N]`,
  `Option<&&T>`, `&StructWithRef`, `&[StructWithRef]`) are rejected
  fail-closed, and `BodyStaticAdmittedV2` rejects all two-level references in
  function signatures so entry/return reference checks stay complete at
  depth 1. References to `Vec` and `Box` handles, and to owned data
  (`isOwnedDataTyV2`) containing them, are admitted but raw pointers to them
  are not: Rust leaves the layout of `Vec` unspecified, so the model's byte
  encoding of a handle (`encodeValV2`) must not be observable by
  reinterpreting its bytes.

  Overflow-pair pointees and array elements (`&(T, bool)`, `*const (T, bool)`,
  `[(T, bool); N]`, and `Vec`, `Box`, and slice elements) are rejected too.
  The Rust Reference (`src/type-layout.md:94,184`, `rust-lang/reference`
  `ad35aca481751a06afeb23820a672b0f3b11a476`) leaves a tuple's field order
  and size unspecified:

  > "Tuples are laid out according to the [`Rust` representation][`Rust`]."
  > ...
  > "There are no other guarantees of data layout made by this
  > representation."

  `overflowPairLayout` fixes one layout that capture never checks against
  `rustc`, so an overflow pair must stay a non-addressable local. Taking its
  address (`Rvalue.ref`, `Rvalue.addressOf`) or casting to a pointer to it
  (`CastKind.ptrToPtr`) needs a local of a rejected pointer type. -/
  noncomputable def isSupportedV2LocalTy : MirTy → Bool
    | .bool | .int _ _ | .nonZero _ _ | .float _ | .fnDef _ | .fnPtr _
    | .char | .ordering | .unit | .never => true
    | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
    | .enum ety => enumAdmitted ety
    | .array elem _ =>
      isSupportedV2DataTy elem || isOwnedDataTyV2 elem ||
        isPtrOrRefStructTyV2 elem || isSharedRefStructOrEnumTy elem ||
        match elem with
        | .ref .shared .str | .ref .shared (.dynTrait _) => true
        | _ => false
    | .tuple fs => isSupportedV2LocalTyList fs
    | .vec elem => isOwnedDataTyV2 elem
    | .box (.slice elem) => isOwnedDataTyV2 elem
    | .box pt => isOwnedDataTyV2 pt
    | .ref m (.slice elem) =>
      isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem ||
        (Mutability.beq m .shared &&
          (isSharedRefStructOrEnumTy elem ||
            match elem with
            | .ref .shared .str | .ref .shared (.dynTrait _) => true
            | _ => false))
    | .rawPtr _ (.slice elem) => isSupportedV2PointeeTy elem
    | .ref _ .str => true
    | .ref _ (.dynTrait _) => true
    | .rawPtr _ (.dynTrait _) => true
    | .dynMetadata _ => true
    | .ref .mut .fmtFormatter => true
    | .ref _ (.vec elem) => isOwnedDataTyV2 elem
    | .ref _ (.box (.slice elem)) => isOwnedDataTyV2 elem
    | .ref _ (.box pt) => isOwnedDataTyV2 pt
    -- The outer shared reference points at a slot holding the inner one,
    -- which must be an admitted 1-level reference (thin, slice, or `&str` /
    -- `&mut str`). A `& &mut T`, `& &mut [T]`, or `& &mut str` is the view a
    -- match guard on `&mut self` has of a mutable reference binding; capture
    -- admits only reads through it and through the `&mut` reference copied
    -- out of it.
    | .ref .shared (.ref _ (.slice elem)) =>
      isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem
    | .ref .shared (.ref _ .str) => true
    | .ref .shared (.ref .shared pt) =>
      isNestedRefInnerPointeeV2 pt || isSharedRefStructOrEnumTy pt
    | .ref .shared (.ref .mut pt) => isNestedRefInnerPointeeV2 pt
    | .ref m pt =>
      isSupportedV2PointeeTy pt || isOwnedDataTyV2 pt ||
        isSharedRefStructOrEnumTy pt ||
        (Mutability.beq m .mut && isMutRefOnlyStructTyV2 pt)
    -- A raw `*const str` / `*mut str` is a wide `(ptr, byte_len)` pointer
    -- with no validity invariant on its target: unlike `&str` / `&mut str`,
    -- neither dereferenceability nor initialization is required, so both
    -- mutabilities are admitted.
    | .rawPtr _ .str => true
    | .rawPtr _ pt => isSupportedV2PointeeTy pt
    | .rangeTo (.int .isize false) | .rangeFrom (.int .isize false) => true
    | .range (.int .isize false) => true
    | .option inner =>
      isSupportedV2LocalTy inner && isOptionPayloadSupportedV2 inner ||
        isOwnedDataTyV2 (.option inner) ||
        isSharedRefStructOrEnumTy inner
    | .struct_ l fs =>
      isOwnedDataTyV2 (.struct_ l fs) || isPtrOrRefStructTyV2 (.struct_ l fs) ||
        isSharedRefStructOrEnumTy (.struct_ l fs)
    | .union_ l fs => isSupportedV2DataTy (.union_ l fs)
    | .recAdt id defn => isOwnedDataTyV2 (.recAdt id defn)
    | .adtEnum l vs =>
      isOwnedDataTyV2 (.adtEnum l vs) || isRefEnumTyV2 (.adtEnum l vs) ||
        isOverflowPairEnumTyV2 (.adtEnum l vs)
    | .unsafeCell inner => isSupportedV2LocalTy inner
    | .atomic inner => isAtomicElemTyV2 inner
    | _ => false

  noncomputable def isSupportedV2LocalTyList : List MirTy → Bool
    | [] => true
    | t :: ts => isSupportedV2LocalTy t && isSupportedV2LocalTyList ts
end

mutual
  /-- Replace every `.recSelf id` in a type by the closed type `r`. Nested
  `.recAdt` binders are left unchanged: well-formed types
  (`recTyWfV2`) give each binder only its own
  `.recSelf`. -/
  noncomputable def substRecSelfV2 (id : Nat) (r : MirTy) :
      MirTy → MirTy
    | .recSelf j => if Nat.beq j id then r else .recSelf j
    | .tuple fs => .tuple (substRecSelfListV2 id r fs)
    | .ref m p => .ref m (substRecSelfV2 id r p)
    | .rawPtr m p => .rawPtr m (substRecSelfV2 id r p)
    | .slice e => .slice (substRecSelfV2 id r e)
    | .array e n => .array (substRecSelfV2 id r e) n
    | .vec e => .vec (substRecSelfV2 id r e)
    | .box p => .box (substRecSelfV2 id r p)
    | .rangeTo e => .rangeTo (substRecSelfV2 id r e)
    | .rangeFrom e => .rangeFrom (substRecSelfV2 id r e)
    | .range e => .range (substRecSelfV2 id r e)
    | .option e => .option (substRecSelfV2 id r e)
    | .struct_ l fs => .struct_ l (substRecSelfListV2 id r fs)
    | .union_ l fs => .union_ l (substRecSelfListV2 id r fs)
    | .adtEnum l vs => .adtEnum l (substRecSelfListV2 id r vs)
    | .unsafeCell e => .unsafeCell (substRecSelfV2 id r e)
    | .atomic e => .atomic (substRecSelfV2 id r e)
    | t => t

  /-- Elementwise `substRecSelfV2`. -/
  noncomputable def substRecSelfListV2 (id : Nat) (r : MirTy) :
      List MirTy → List MirTy
    | [] => []
    | t :: ts => substRecSelfV2 id r t :: substRecSelfListV2 id r ts
end

/-- One unfolding of `.recAdt id defn`: `defn` with each `.recSelf id`
replaced by the closed `.recAdt id defn`, so the field types of the result
are closed and equal (`MirTy.beq`) to the types `rustc` gives the fields. -/
noncomputable def unfoldRecV2 (id : Nat) (defn : MirTy) : MirTy :=
  substRecSelfV2 id (.recAdt id defn) defn

/-- Return `true` when the self-recursive binder `.recAdt id defn` has
`defn = .struct_ l _` or `defn = .adtEnum l _` (a recursive payload enum such
as `enum Type { .., NullOr { inner: Box<Type>, .. } }`) with `l.id = id`, so
the binder's nominal key is the layout identity that capture took from
`rustc`. -/
noncomputable def recAdtHeadOkV2 (id : Nat) : MirTy → Bool
  | .struct_ l _ => Nat.beq l.id id
  | .adtEnum l _ => Nat.beq l.id id
  | _ => false

/-- The variant payloads of a payload enum, unfolding a recursive one
(`unfoldRecV2`) so that its back edges are the closed binder. -/
noncomputable def adtVariantsV2 : MirTy → Option (List MirTy)
  | .adtEnum _ vs => some vs
  | .recAdt id defn =>
    match unfoldRecV2 id defn with
    | .adtEnum _ vs => some vs
    | _ => none
  | _ => none

/-- The payload struct of variant `vi` of a payload enum, recursive or not. -/
noncomputable def adtVariantPayloadV2 (ty : MirTy) (vi : Nat) : Option MirTy :=
  match adtVariantsV2 ty with
  | some vs => getElem? vs vi
  | none => none

/-- Return `true` when `scope` is `some id`. -/
noncomputable def recScopeIs (scope : Option Nat) (id : Nat) : Bool :=
  match scope with
  | some s => Nat.beq s id
  | none => false

mutual
  /-- Well-formedness of self-recursive types, where `scope` is the id of the
  innermost enclosing `.recAdt` binder (`none` at top level):
  - every `.recSelf j` is the direct pointee of a `Box` or `Vec`
    (`Box<Self>`, `Vec<Self>`, possibly inside `Option`) and names the
    innermost binder, `scope = some j`, so every type is closed, a binder's
    definition mentions no outer binder (no mutual recursion), and no
    `.recSelf` sits inline, where its layout would be infinite (`E0072`);
  - a `.recAdt j defn` does not rebind the enclosing id, and its `defn` is
    the struct or payload enum with layout id `j` (`recAdtHeadOkV2`).
  A nested binder with a different id, such as a recursive struct used as a
  field of another recursive struct, is checked in its own scope. -/
  noncomputable def recTyWfV2 (scope : Option Nat) : MirTy → Bool
    | .recSelf _ => false
    | .box (.recSelf j) | .vec (.recSelf j) => recScopeIs scope j
    | .recAdt j defn =>
      !recScopeIs scope j && recAdtHeadOkV2 j defn && recTyWfV2 (some j) defn
    | .tuple fs => recTyWfListV2 scope fs
    | .struct_ _ fs | .union_ _ fs => recTyWfListV2 scope fs
    | .adtEnum _ vs => recTyWfListV2 scope vs
    | .ref _ p | .rawPtr _ p | .slice p | .array p _ | .vec p | .box p
    | .rangeTo p | .rangeFrom p | .range p | .option p
    | .unsafeCell p | .atomic p => recTyWfV2 scope p
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _
    | .unit
    | .never
    | .char
    | .str
    | .ordering
    | .enum _
    | .dynTrait _
    | .dynMetadata _
    | .unsupported
    | .fmtFormatter
    | .fnDef _
    | .fnPtr _ => true

  noncomputable def recTyWfListV2 (scope : Option Nat) : List MirTy → Bool
    | [] => true
    | t :: ts => recTyWfV2 scope t && recTyWfListV2 scope ts
end

/-- A binary trie of values keyed by natural numbers, least significant bit
first: `node v zero one` holds the value `v` of key `0` and the subtries of
the even keys `2k` (as `k`) and the odd keys `2k + 1` (as `k`). -/
inductive NatTrieV2 (α : Type) where
  | leaf : NatTrieV2 α
  | node : Option α → NatTrieV2 α → NatTrieV2 α → NatTrieV2 α

/-- The value at the root of `t`. -/
noncomputable def NatTrieV2.root {α : Type} : NatTrieV2 α → Option α
  | .leaf => none
  | .node v _ _ => v

/-- The subtrie of the even keys of `t`. -/
noncomputable def NatTrieV2.zero {α : Type} : NatTrieV2 α → NatTrieV2 α
  | .leaf => .leaf
  | .node _ z _ => z

/-- The subtrie of the odd keys of `t`. -/
noncomputable def NatTrieV2.one {α : Type} : NatTrieV2 α → NatTrieV2 α
  | .leaf => .leaf
  | .node _ _ o => o

/-- The value of key `k` in `t`, looking at most `fuel` bits deep: a key of
more than `fuel` bits is never found. -/
noncomputable def NatTrieV2.find? {α : Type} :
    Nat → NatTrieV2 α → Nat → Option α
  | 0, t, k => if Nat.beq k 0 then t.root else none
  | fuel + 1, t, k =>
    if Nat.beq k 0 then t.root
    else if Nat.beq (Nat.mod k 2) 0 then
      NatTrieV2.find? fuel t.zero (Nat.div k 2)
    else NatTrieV2.find? fuel t.one (Nat.div k 2)

/-- `t` with key `k` bound to `a`, or `none` when `k` has more than `fuel`
bits. -/
noncomputable def NatTrieV2.insert? {α : Type} :
    Nat → NatTrieV2 α → Nat → α → Option (NatTrieV2 α)
  | 0, t, k, a =>
    if Nat.beq k 0 then some (.node (some a) t.zero t.one) else none
  | fuel + 1, t, k, a =>
    if Nat.beq k 0 then some (.node (some a) t.zero t.one)
    else if Nat.beq (Nat.mod k 2) 0 then
      match NatTrieV2.insert? fuel t.zero (Nat.div k 2) a with
      | some z => some (.node t.root z t.one)
      | none => none
    else
      match NatTrieV2.insert? fuel t.one (Nat.div k 2) a with
      | some o => some (.node t.root t.zero o)
      | none => none

/-- Key width of the recursive-binder tries: layout ids are below `2^64`, and
a larger one fails closed. -/
noncomputable def recKeyFuelV2 : Nat := 64

mutual
  /-- Walk `ty` for `recTysAdmittedV2`, where `scope` is the id of the
  innermost enclosing `.recAdt` binder (`none` at top level). Return `none`
  when `ty` is not well formed (`recTyWfV2 scope ty`), when a binder id is
  bound to two different definitions (`MirTy.beq`), or when a binder id is
  also a plain layout id; otherwise extend `defs` (the definition of each
  binder id seen so far) and `plain` (the layout ids of the `.struct_` and
  `.adtEnum` types seen so far that do not head a binder's definition).

  A binder's head (`recAdtHeadOkV2`) and definition are checked only when
  its id is first bound, in the binder's own scope `some j`, which does not
  depend on where the binder occurs. A later binder with an equal definition
  is not walked again: it is well formed for the same reason, and its
  binders and plain ids are already in the state. A plain id already in
  `plain` is not inserted again, which keeps kernel evaluation of the walk
  from rebuilding the trie at every occurrence of a struct. A binder that
  rebinds the enclosing id `j` (rejected by `recTyWfV2`) is a proper part of
  the definition first bound to `j`, which is being walked, so its
  definition differs from that one and the binder is rejected as
  incoherent. -/
  noncomputable def recAdmitWalkV2 (scope : Option Nat) :
      MirTy → NatTrieV2 MirTy × NatTrieV2 Unit →
        Option (NatTrieV2 MirTy × NatTrieV2 Unit)
    | .recSelf _, _ => none
    | .box (.recSelf j), st | .vec (.recSelf j), st =>
      if recScopeIs scope j then some st else none
    | .recAdt j defn, (defs, plain) =>
      match plain.find? recKeyFuelV2 j with
      | some _ => none
      | none =>
        match defs.find? recKeyFuelV2 j with
        | some d0 => if MirTy.beq d0 defn then some (defs, plain) else none
        | none =>
          match defs.insert? recKeyFuelV2 j defn with
          | none => none
          | some defs' =>
            if recAdtHeadOkV2 j defn then
              match defn with
              | .struct_ _ fs | .adtEnum _ fs =>
                recAdmitWalkListV2 (some j) fs (defs', plain)
              | _ => none
            else none
    | .struct_ l fs, (defs, plain) =>
      match defs.find? recKeyFuelV2 l.id with
      | some _ => none
      | none =>
        match plain.find? recKeyFuelV2 l.id with
        | some _ => recAdmitWalkListV2 scope fs (defs, plain)
        | none =>
          match plain.insert? recKeyFuelV2 l.id () with
          | none => none
          | some plain' => recAdmitWalkListV2 scope fs (defs, plain')
    | .union_ l ufs, (defs, plain) =>
      match defs.find? recKeyFuelV2 l.id with
      | some _ => none
      | none =>
        match plain.find? recKeyFuelV2 l.id with
        | some _ => recAdmitWalkListV2 scope ufs (defs, plain)
        | none =>
          match plain.insert? recKeyFuelV2 l.id () with
          | none => none
          | some plain' => recAdmitWalkListV2 scope ufs (defs, plain')
    | .adtEnum l vs, (defs, plain) =>
      match defs.find? recKeyFuelV2 l.id with
      | some _ => none
      | none =>
        match plain.find? recKeyFuelV2 l.id with
        | some _ => recAdmitWalkListV2 scope vs (defs, plain)
        | none =>
          match plain.insert? recKeyFuelV2 l.id () with
          | none => none
          | some plain' => recAdmitWalkListV2 scope vs (defs, plain')
    | .tuple fs, st => recAdmitWalkListV2 scope fs st
    | .ref _ p, st | .rawPtr _ p, st | .slice p, st | .array p _, st
    | .vec p, st | .box p, st | .rangeTo p, st | .rangeFrom p, st
    | .range p, st | .option p, st
    | .unsafeCell p, st | .atomic p, st => recAdmitWalkV2 scope p st
    | .bool, st
    | .int _ _, st
    | .nonZero _ _, st
    | .float _, st
    | .simd _ _ _, st
    | .unit, st
    | .never, st
    | .char, st
    | .str, st
    | .ordering, st
    | .enum _, st
    | .fmtFormatter, st
    | .fnDef _, st
    | .fnPtr _, st
    | .dynTrait _, st | .dynMetadata _, st | .unsupported, st => some st

  noncomputable def recAdmitWalkListV2 (scope : Option Nat) :
      List MirTy → NatTrieV2 MirTy × NatTrieV2 Unit →
        Option (NatTrieV2 MirTy × NatTrieV2 Unit)
    | [], st => some st
    | t :: ts, st =>
      match recAdmitWalkV2 scope t st with
      | none => none
      | some st' => recAdmitWalkListV2 scope ts st'
end

/-- Return `true` when every type in `tys` is well formed (`recTyWfV2 none`)
and the recursive binders in `tys` are coherent: all binders with the same
id have syntactically equal definitions (`MirTy.beq`), and no plain
`.struct_` or `.adtEnum` reuses a binder's layout id. Then a binder's id
determines its type, so syntactic type equality never disagrees with the
nominal identity that `rustc` gave the struct or enum.

`recAdmitWalkV2` compares each binder with the first one of its id and
walks each distinct definition once, so the check is linear in the size of
`tys` with repeated definitions counted once. -/
noncomputable def recTysAdmittedV2 (tys : List MirTy) : Bool :=
  match recAdmitWalkListV2 none tys (.leaf, .leaf) with
  | some _ => true
  | none => false

/-- The local types of all bodies in `bodies`, in order. -/
noncomputable def bodiesLocalTysV2 : List Body → List MirTy
  | [] => []
  | b :: bs => b.locals ++ bodiesLocalTysV2 bs

/-- Concrete types recorded in vtable descriptors, in order. -/
noncomputable def vtableConcreteTysV2 : List VTableDesc → List MirTy
  | [] => []
  | vt :: vts => vt.concreteTy :: vtableConcreteTysV2 vts

/-- Static admission of the self-recursive types of program `p`: the local
types of all bodies and concrete types of all vtable descriptors are well
formed and their binders are coherent (`recTysAdmittedV2`). -/
noncomputable def programRecTysAdmittedV2 (p : Program) : Bool :=
  if p.vtables.isEmpty then
    recTysAdmittedV2 (bodiesLocalTysV2 p.bodies)
  else
    recTysAdmittedV2 (bodiesLocalTysV2 p.bodies ++ vtableConcreteTysV2 p.vtables)

/-- Validate uniform element types across a list of values (used for `[T; N]`
array element checking without requiring `mutual` recursion). -/
noncomputable def checkValUniformV2 (check : Val → Bool) : List Val → Bool
  | [] => true
  | v :: vs => check v && checkValUniformV2 check vs

/-- Return `true` when every `AllocByte` in a union value carries no
provenance. -/
noncomputable def unionBytesNoProv : List AllocByte → Bool
  | [] => true
  | .uninit :: bs => unionBytesNoProv bs
  | .init _ none :: bs => unionBytesNoProv bs
  | .init _ (some _) :: _ => false

mutual
  /-- Validate runtime value `v` against Profile v2 static type `ty`, matching
  Profile v1 `checkVal` on scalar/enum/unit types and adding thin pointers,
  wide slice pointers, shared `&str`, fixed-size arrays,
  `Range`/`RangeTo`/`RangeFrom`, `Option`, general tuples, and structs (whose
  values are `.tuple` lists of field values in source definition order). -/
  noncomputable def checkValV2 : Val → MirTy → Bool
    | .scalar sv, .int w s => checkVal (.scalar sv) (.int w s)
    | .scalar sv, .nonZero w s =>
      checkVal (.scalar sv) (.int w s) && !Nat.beq sv.bits.toNat 0
    -- A float value is its raw bit pattern, stored like the unsigned integer
    -- of the same width (`FloatWidth.bitsWidth`).
    | .scalar sv, .float w => checkVal (.scalar sv) (.int w.bitsWidth false)
    | .unit, .fnDef _ => true
    -- A function pointer is either an opaque non-null pointer-sized address
    -- (`Val.scalar`, provenance-free) or a provenance-bearing pointer
    -- (`Val.ptr` with reserved symbolic provenance `some 0` and non-zero
    -- 1-based body index `callee + 1`, or non-null data provenance `some aid`
    -- with `aid ≥ 1`).
    | .scalar sv, .fnPtr _ =>
      checkVal (.scalar sv) (.int .isize false) && !Nat.beq sv.bits.toNat 0
    | .ptr p, .fnPtr _ =>
      IntWidth.beq p.width .isize &&
      match p.allocId with
      | some 0 => !Nat.beq p.offsetBytes.toNat 0
      | some _ => true
      | none => false
    | .bool b, .bool => checkVal (.bool b) .bool
    | .char c, .char => checkVal (.char c) .char
    | .ordering ord, .ordering => checkVal (.ordering ord) .ordering
    | .unit, .unit => true
    | .enumVal ety v, .enum ety' => checkVal (.enumVal ety v) (.enum ety')
    | .ptr p, .rawPtr _ pt =>
      !MirTy.beq pt .fmtFormatter && !isUnsizedTy pt && IntWidth.beq p.width .isize
    | .ptr p, .ref reqMut pt =>
      !(MirTy.beq pt .fmtFormatter && Mutability.beq reqMut .shared) &&
        !isUnsizedTy pt && IntWidth.beq p.width .isize
    | .slicePtr p _, .rawPtr _ (.slice _) => IntWidth.beq p.width .isize
    | .slicePtr p _, .rawPtr _ .str => IntWidth.beq p.width .isize
    | .slicePtr p _, .ref _ (.slice _) => IntWidth.beq p.width .isize
    | .slicePtr p _, .ref _ .str => IntWidth.beq p.width .isize
    -- A `Vec`'s capacity is `alloc`'s `Cap`, `UsizeNoHighBit`, whose
    -- values are "usize is 0..=HALF_USIZE", that is, at most `isize::MAX`
    -- (`library/alloc/src/raw_vec/mod.rs:39`,
    -- `library/core/src/num/niche_types.rs:113,128`, `rust-lang/rust`
    -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
    | .vec p cap _, .vec _ =>
      IntWidth.beq p.width .isize && Nat.blt cap.toNat (Nat.pow 2 63)
    | .dynPtr p vtId, .rawPtr _ (.dynTrait _) =>
      IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)
    | .dynPtr p vtId, .ref _ (.dynTrait _) =>
      IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)
    | .dynMeta vtId, .dynMetadata _ => Nat.blt vtId (Nat.pow 2 64)
    | .boxPtr p none, .box pt => !isUnsizedTy pt && IntWidth.beq p.width .isize
    | .boxPtr p (some _), .box (.slice _) => IntWidth.beq p.width .isize
    | .rangeTo _, .rangeTo (.int .isize false) => true
    | .rangeFrom _, .rangeFrom (.int .isize false) => true
    | .array vs, .array elem len =>
      Nat.beq vs.length len && checkValUniformV2 (fun v => checkValV2 v elem) vs
    | .array vs, .simd elem lanes alignLog2 =>
      simdAdmitted elem lanes alignLog2 && Nat.beq vs.length lanes &&
        checkValUniformV2 (checkSimdLaneVal elem) vs
    | .range _ _, .range (.int .isize false) => true
    | .optionVal none, .option _ => true
    | .optionVal (some v), .option inner => checkValV2 v inner
    | .tuple vs, .tuple ts => checkValV2List vs ts
    | .tuple vs, .struct_ _ fs => checkValV2List vs fs
    | .bytes data, .union_ l fs =>
      isSupportedV2DataTy (.union_ l fs) &&
        Nat.beq data.length l.size &&
        unionBytesNoProv data
    | v, .recAdt _ defn => checkValV2 v defn
    | .adtVal i p, .adtEnum _ vs => checkValV2Nth p i vs
    | v, .unsafeCell inner => checkValV2 v inner
    | v, .atomic inner => checkValV2 v inner
    | _, _ => false

  noncomputable def checkValV2List : List Val → List MirTy → Bool
    | [], [] => true
    | v :: vs, t :: ts => checkValV2 v t && checkValV2List vs ts
    | _, _ => false

  /-- `checkValV2 p` against element `i` of `ts`; `false` when `i` is out of
  range. -/
  noncomputable def checkValV2Nth (p : Val) : Nat → List MirTy → Bool
    | _, [] => false
    | 0, t :: _ => checkValV2 p t
    | i + 1, _ :: ts => checkValV2Nth p i ts
end

/-- Check that Profile v2 argument list `vs` matches parameter type list `tys`
in length and well-formed runtime value representation. -/
noncomputable def checkArgsMatchV2 : List Val → List MirTy → Bool
  | [], [] => true
  | v :: vs, ty :: tys => checkValV2 v ty && checkArgsMatchV2 vs tys
  | _, _ => false

mutual
  /-- Whether `ty` contains any `MirTy.dynTrait` or `MirTy.dynMetadata`. -/
  noncomputable def tyHasDynV2 : MirTy → Bool
    | .dynTrait _ | .dynMetadata _ => true
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs => tyListHasDynV2 fs
    | .ref _ p | .rawPtr _ p | .slice p | .array p _ | .vec p | .box p
    | .rangeTo p | .rangeFrom p | .range p | .option p
    | .unsafeCell p | .atomic p => tyHasDynV2 p
    | .recAdt _ defn => tyHasDynV2 defn
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _ | .unit
    | .never
    | .char
    | .str | .ordering
    | .enum _
    | .recSelf _
    | .unsupported
    | .fmtFormatter
    | .fnDef _
    | .fnPtr _ => false

  /-- Elementwise `tyHasDynV2`. -/
  noncomputable def tyListHasDynV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasDynV2 t || tyListHasDynV2 ts
end

/-- Whether `ty` is an admissible concrete receiver type behind a `VTableDesc`
(sized, inhabited, nested-`dyn`-free, and well-formed as a Profile v2 pointee
or owned data type). Requiring `isInhabitedV2Ty ty` prevents uninhabited
vtable entries (e.g., `core::convert::Infallible`, `[Infallible; 1]`, or
`Box<Infallible>`) from satisfying `hasVTableForTraitId` while making
`ValidEntryArgsV2` vacuously `False`. -/
noncomputable def isDynV2ConcreteTyCore (ty : MirTy) : Bool :=
  (isSupportedV2PointeeTy ty || isOwnedDataTyV2 ty ||
    isSharedRefStructOrEnumTy ty ||
    match ty with
    | .ref .shared pt => isSupportedV2PointeeTy pt || isSharedRefStructOrEnumTy pt
    | _ => false) &&
    !tyHasDynV2 ty && !isUnsizedTy ty && isInhabitedV2Ty ty && recTyWfV2 none ty

end Trusted.MirSemantics

end
