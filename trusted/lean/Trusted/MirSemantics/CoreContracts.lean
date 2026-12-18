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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Core Library Contract Semantics (`Trusted.MirSemantics.CoreContracts`)

Operational semantics for modeled `core` operations (`CoreCallOp` additions)
aligned with pinned `rustc` (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
- `core::ops::Index` / `IndexMut` for `Range<usize>` and `RangeFrom<usize>`
- `core::num` scalar methods (`is_multiple_of`, `next_multiple_of`, `div_ceil`,
  `checked_{add,mul,sub,shl}`, `saturating_{add,sub,mul}`, `wrapping_{shl,shr}`,
  `rotate_{left,right}`, `leading_zeros`, `count_ones`, `trailing_zeros`,
  `count_zeros`, `swap_bytes`, `reverse_bits`, `{to,from}_{le,be}`,
  `next_power_of_two`, `is_power_of_two`, `overflowing_{add,sub,mul}`) and
  `core::num::NonZero::{get, new, new_unchecked}`
- `core::cmp::{min, max}`, `core::cmp::Ord::{cmp, min, max, clamp}`, and
  `PartialEq::{eq, ne}` on `()` and `&int`
- `core::default::Default::default` on primitive integers and `bool`
- `core::slice::{is_empty, split_at, split_at_mut}`
- `core::mem::{replace, swap}`
- `core::option::Option::{is_some, is_none, take, unwrap}`

Safe panicking traps (out-of-bounds slice and array ranges, `split_at` past
length, `Option::unwrap` on `None`, and primitive integer `Ord::clamp` with
`min > max`) return `CoreCallOutcome.panicked` from `execCoreContractOpOutcome`,
which `evalTerminatorV2` routes through `evalCorePanicAbort` (`.aborted` under
an eligible `--panic abort`).
-/

/-- Fail-closed trap returned when a safe `core` arithmetic precondition panics
(distinct from `.undefined` memory UB; maps to `.unsupported` in this profile).
Used by `next_power_of_two`, `next_multiple_of`, and `div_ceil`, which remain
fail-closed traps; the slice-range, array-range, `split_at`, and
`Option::unwrap` panics instead return `CoreCallOutcome.panicked` for
`evalTerminatorV2` to dispatch via `evalCorePanicAbort`.

Matches the panicking branches in `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
- `library/core/src/num/uint_macros.rs:3873-3906` (`next_power_of_two` overflow)
- `library/core/src/num/uint_macros.rs:3755-3763` (`div_ceil` by zero)
- `library/core/src/num/uint_macros.rs:3789-3794` (`next_multiple_of` by zero
  or overflow) -/
noncomputable def corePanicTrap : FaultKind := .unsupported

/-- Outcome of evaluating a `CoreCallOp` with a modeled safe panic path
(distinct from structural `.unsupported` and memory-UB `.undefined` faults),
allowing `evalTerminatorV2` to map safe panics to `.done (.aborted ...)` under
`--panic abort` while keeping structural faults fail-closed. -/
inductive CoreCallOutcome where
  | ok (val : Val) (mem : MemoryState)
  | panicked
  | fault (k : FaultKind)

/-- Lift a contract result that has no modeled panic path into
`CoreCallOutcome`, mapping every error to `.fault`. -/
noncomputable def CoreCallOutcome.ofExcept :
    Except FaultKind (Val × MemoryState) → CoreCallOutcome
  | .ok (v, m) => .ok v m
  | .error k => .fault k

/-- Count leading zero bits across the lowest `n` bit positions of `bits`,
returning `w.bitWidth` when `bits = 0`. Mirrors `leading_zeros` in
`library/core/src/num/uint_macros.rs:153-155` and
`library/core/src/num/int_macros.rs:112-114` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn leading_zeros(self) -> u32 {
>     return intrinsics::ctlz(self as $ActualT);
> }" -/
noncomputable def leadingZerosFrom (bits : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if Nat.beq (Nat.land (Nat.shiftRight bits n) 1) 1 then 0
    else 1 + leadingZerosFrom bits n

/-- Count `1` bits across the lowest `n` bit positions of `bits`. Mirrors
`count_ones` in `library/core/src/num/uint_macros.rs:84-86` and
`library/core/src/num/int_macros.rs:76` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn count_ones(self) -> u32 {
>     return intrinsics::ctpop(self);
> }" -/
noncomputable def countOnesFrom (bits : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.land bits 1 + countOnesFrom (Nat.shiftRight bits 1) n

/-- Count trailing zero bits across the lowest `n` bit positions of `bits`,
returning `n` when all `n` low bits are `0`. Mirrors `trailing_zeros` in
`library/core/src/num/uint_macros.rs:177-179` and
`library/core/src/num/int_macros.rs:130-132` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn trailing_zeros(self) -> u32 {
>     return intrinsics::cttz(self);
> }" -/
noncomputable def trailingZerosFrom (bits : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if Nat.beq (Nat.land bits 1) 1 then 0
    else 1 + trailingZerosFrom (Nat.shiftRight bits 1) n

/-- Reverse the lowest `n` bits of `bits`, accumulating into `acc`. Mirrors
`reverse_bits` in `library/core/src/num/uint_macros.rs` and
`library/core/src/num/int_macros.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn reverse_bits(self) -> Self {
>     intrinsics::bitreverse(self)
> }" -/
noncomputable def reverseBitsFrom (bits acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 =>
    reverseBitsFrom (Nat.shiftRight bits 1)
      (Nat.lor (Nat.shiftLeft acc 1) (Nat.land bits 1)) n

/-- Reverse the byte order of the `w.byteSize` two's-complement bytes of
`bits`. Mirrors `swap_bytes` in `library/core/src/num/uint_macros.rs` and
`library/core/src/num/int_macros.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn swap_bytes(self) -> Self {
>     intrinsics::bswap(self)
> }" -/
noncomputable def swapBytesBits (w : IntWidth) (bits : Nat) : Nat :=
  decodeUInt .big (encodeUInt .little w.byteSize bits)

/-- Convert the `w.byteSize` two's-complement bytes of `bits` between
`targetEndian` and `requestedEndian` (identity when they match, byte-swapped
when they differ). Mirrors `{to,from}_{le,be}` in
`library/core/src/num/uint_macros.rs` and `library/core/src/num/int_macros.rs`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def convertEndianBits (targetEndian requestedEndian : TargetEndian)
    (w : IntWidth) (bits : Nat) : Nat :=
  match targetEndian, requestedEndian with
  | .little, .little | .big, .big => bits
  | .little, .big | .big, .little => swapBytesBits w bits

/-- Compute `self.next_power_of_two()` on unsigned `w`-bit `bits`, failing
closed via `corePanicTrap` when `bits > 2^(w.bitWidth - 1)` (where `core`
overflows `one_less_than_next_power_of_two() + 1` and panics under
`#[rustc_inherit_overflow_checks]` or wraps to `0` in release). Mirrors
`library/core/src/num/uint_macros.rs:3873-3906` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn next_power_of_two(self) -> Self {
>     self.one_less_than_next_power_of_two() + 1
> }" -/
noncomputable def execNextPowerOfTwo (w : IntWidth) (bits : Nat) :
    Except FaultKind ScalarVal :=
  if Nat.blt (Nat.pow 2 (w.bitWidth - 1)) bits then
    .error corePanicTrap
  else
    let res :=
      if Nat.ble bits 1 then 1
      else
        let z := leadingZerosFrom (bits - 1) w.bitWidth
        let oneLess := Nat.shiftRight (Nat.pow 2 w.bitWidth - 1) z
        oneLess + 1
    .ok ⟨w, false, truncateBits w (BitVec.ofNat 128 res)⟩

/-- Compute `self.next_multiple_of(rhs)` on unsigned `w`-bit values, failing
closed via `corePanicTrap` when `rhs = 0` (`self % 0` panics) or when
`self + (rhs - r)` overflows `2^w.bitWidth` under
`#[rustc_inherit_overflow_checks]`. Mirrors
`library/core/src/num/uint_macros.rs:3789-3794` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn next_multiple_of(self, rhs: Self) -> Self {
>     match self % rhs {
>         0 => self,
>         r => self + (rhs - r)
>     }
> }" -/
noncomputable def execNextMultipleOf (w : IntWidth) (l r : Nat) :
    Except FaultKind ScalarVal :=
  if Nat.beq r 0 then
    .error corePanicTrap
  else
    let rem := Nat.mod l r
    let res := if Nat.beq rem 0 then l else l + (r - rem)
    if Nat.ble (Nat.pow 2 w.bitWidth) res then
      .error corePanicTrap
    else
      .ok ⟨w, false, truncateBits w (BitVec.ofNat 128 res)⟩

/-- Signed maximum representable integer at width `w` (`2^(w - 1) - 1`). -/
noncomputable def signedMaxInt (w : IntWidth) : Int :=
  HPow.hPow (2 : Int) (w.bitWidth - 1) - 1

/-- Unsigned maximum representable integer at width `w` (`2^w - 1`). -/
noncomputable def unsignedMaxInt (w : IntWidth) : Int :=
  HPow.hPow (2 : Int) w.bitWidth - 1

/-- Detect mathematical overflow past the 128-bit `BitVec 128` carrier used by
`truncateScalar`, matching `hostOverflow` in `evalArithOp`. -/
noncomputable def intHostOverflow (s : Bool) (value : Int) : Bool :=
  if s then
    decide (value < Neg.neg (HPow.hPow (2 : Int) 127)) ||
      decide (HPow.hPow (2 : Int) 127 ≤ value)
  else
    decide (value < 0) || decide (HPow.hPow (2 : Int) 128 ≤ value)

/-- Truncate mathematical integer `value` to `(w, s)`, reporting overflow when
`value` exceeds either `(w, s)` or the 128-bit host carrier. -/
noncomputable def truncateScalarWithHostOverflow (w : IntWidth) (s : Bool)
    (value : Int) : Except FaultKind (ScalarVal × Bool) :=
  match truncateScalar w s value with
  | .error k => .error k
  | .ok (sv, truncOvf) => .ok (sv, intHostOverflow s value || truncOvf)

/-- Saturate mathematical integer `value` to `(w, s)`, matching
`intrinsics::saturating_add(self, rhs)` in
`library/core/src/num/uint_macros.rs:2427-2429` and
`library/core/src/num/int_macros.rs:1959-1961` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def saturateScalar (w : IntWidth) (s : Bool) (value : Int) :
    Except FaultKind ScalarVal :=
  match truncateScalarWithHostOverflow w s value with
  | .error k => .error k
  | .ok (sv, ovf) =>
    if !ovf then
      .ok sv
    else if s then
      if decide (value < 0) then
        .ok ⟨w, true, truncateBits w (bvOfInt 128 (signedMinInt w))⟩
      else
        .ok ⟨w, true, truncateBits w (bvOfInt 128 (signedMaxInt w))⟩
    else if decide (value < 0) then
      .ok ⟨w, false, 0⟩
    else
      .ok ⟨w, false, truncateBits w (bvOfInt 128 (unsignedMaxInt w))⟩

/-- Execute a checked integer arithmetic contract (`checked_{add,mul,sub}`)
returning `Option<T>`, matching `library/core/src/num/uint_macros.rs`
(`896-901`, `1050-1055`, `1288-1289`) and `library/core/src/num/int_macros.rs`
(`591-594`, `731-734`, `871-874`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let (a, b) = self.overflowing_mul(rhs);
> if intrinsics::unlikely(b) { None } else { Some(a) }" -/
noncomputable def execCheckedArith (op : BinOp) (w : IntWidth) (s : Bool)
    (lSv rSv : ScalarVal) (m : MemoryState) :
    Except FaultKind (Val × MemoryState) :=
  let l := decodeScalar lSv
  let r := decodeScalar rSv
  let mathVal : Option Int :=
    match op with
    | .add => some (l + r)
    | .sub => some (l - r)
    | .mul => some (l * r)
    | _ => none
  match mathVal with
  | none => .error .unsupported
  | some v =>
    match truncateScalarWithHostOverflow w s v with
    | .error k => .error k
    | .ok (resSv, ovf) =>
      if ovf then .ok (.optionVal none, m)
      else .ok (.optionVal (some (.scalar resSv)), m)

/-- Execute an overflowing integer arithmetic contract
(`overflowing_{add,sub,mul}`) returning `(T, bool)`, matching
`library/core/src/num/uint_macros.rs:2955-2958,3054-3057,3177-3180` and
`library/core/src/num/int_macros.rs:2563-2566,2669-2672,2775-2778`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let (a, b) = intrinsics::mul_with_overflow(self as $ActualT,
>     rhs as $ActualT);
> (a as Self, b)" -/
noncomputable def execOverflowingArith (op : BinOp) (w : IntWidth) (s : Bool)
    (lSv rSv : ScalarVal) (m : MemoryState) :
    Except FaultKind (Val × MemoryState) :=
  let l := decodeScalar lSv
  let r := decodeScalar rSv
  let mathVal : Option Int :=
    match op with
    | .add => some (l + r)
    | .sub => some (l - r)
    | .mul => some (l * r)
    | _ => none
  match mathVal with
  | none => .error .unsupported
  | some v =>
    match truncateScalarWithHostOverflow w s v with
    | .error k => .error k
    | .ok (resSv, ovf) =>
      .ok (.tuple [.scalar resSv, .bool ovf], m)

/-- Execute `core::ops::Index<Range<usize>>` or `Index<RangeFrom<usize>>` on
`&[elem]` / `&mut [elem]` (`index_mut` shares the same bounds and panic
behavior), returning `CoreCallOutcome` so out-of-bounds ranges return
`.panicked`
rather than `.fault`, matching `library/core/src/slice/index.rs:435-458,567-588`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "if let Some(new_len) = usize::checked_sub(self.end, self.start)
>     && self.end <= slice.len()"
> "if self.start > slice.len() {
>     slice_index_fail(self.start, slice.len(), slice.len())
> }" -/
noncomputable def execSliceSubsliceOutcome (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (startOff endOff : Nat) : CoreCallOutcome :=
  if !isSizedNoRefV2Ty elem then
    .fault .unsupported
  else if Mutability.beq inMut .shared && Mutability.beq reqMut .mut then
    .fault .undefined
  else
    match refValidInMem m inMut (.slice elem) (.slicePtr p len) with
    | .error k => .fault k
    | .ok () =>
      if !Nat.ble startOff endOff || !Nat.ble endOff len.toNat then
        .panicked
      else
        match layoutOfTyV2 elem with
        | none => .fault .unsupported
        | some lay =>
          match ptrAddInMem m lay.size p startOff with
          | .error k => .fault k
          | .ok p' => .ok (.slicePtr p' (UInt64.ofNat (endOff - startOff))) m

/-- Execute `core::ops::Index<Range<usize>>` or `Index<RangeFrom<usize>>` on
`&[elem; len]` / `&mut [elem; len]` (`index_mut` shares the same bounds and
panic behavior), returning `CoreCallOutcome` so out-of-bounds ranges return
`.panicked`, matching `library/core/src/array/mod.rs:383-405` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "fn index(&self, index: I) -> &Self::Output {
>     Index::index(self as &[T], index)
> }" -/
noncomputable def execArraySubsliceOutcome (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (len : Nat) (p : PtrVal)
    (startOff endOff : Nat) : CoreCallOutcome :=
  if !Nat.blt len (Nat.pow 2 64) then
    .fault .unsupported
  else
    execSliceSubsliceOutcome m reqMut inMut elem p (UInt64.ofNat len)
      startOff endOff

/-- Execute `core::slice::split_at` or `split_at_mut` returning a structured
`CoreCallOutcome`: validates `elem`, forbids `&[T]` -> `&mut [T]` upgrades,
validates the input slice in `m`, returns `.panicked` when `mid > len`, and
otherwise returns `(prefix, suffix)` where `prefix` covers `[p, p + mid*size)`
and `suffix` covers `[p + mid*size, p + len*size)` (disjoint spans whose union
equals the input span, preserving provenance on both subslices). Matches
`library/core/src/slice/mod.rs:1953-1958,1987-1992,2154-2162` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "match self.split_at_checked(mid) {
>     Some(pair) => pair,
>     None => panic!("mid > len"),
> }" -/
noncomputable def execSliceSplitAtOutcome (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (mid : Nat) : CoreCallOutcome :=
  if !isSizedNoRefV2Ty elem then
    .fault .unsupported
  else if Mutability.beq inMut .shared && Mutability.beq reqMut .mut then
    .fault .undefined
  else
    match refValidInMem m inMut (.slice elem) (.slicePtr p len) with
    | .error k => .fault k
    | .ok () =>
      if !Nat.ble mid len.toNat then
        .panicked
      else
        match layoutOfTyV2 elem with
        | none => .fault .unsupported
        | some lay =>
          match ptrAddInMem m lay.size p mid with
          | .error k => .fault k
          | .ok p' =>
            let prefixVal := Val.slicePtr p (UInt64.ofNat mid)
            let suffixVal := Val.slicePtr p' (UInt64.ofNat (len.toNat - mid))
            .ok (.tuple [prefixVal, suffixVal]) m

/-- Type-checked `CoreCallOp.sliceSplitAt` entry point returning
`CoreCallOutcome` so `evalTerminatorV2` can distinguish safe `mid > len`
panics from structural `.unsupported` and memory-UB `.undefined` faults. -/
noncomputable def execSliceSplitAtCall (m : MemoryState) (reqMut : Mutability)
    (elem : MirTy) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome :=
  match args with
  | [(.ref inMut (.slice inElem), .slicePtr p len),
     (.int .isize false, .scalar midSv)] =>
    match dstTy with
    | .tuple [.ref outMut1 (.slice outE1), .ref outMut2 (.slice outE2)] =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outE1 ||
          !MirTy.beq elem outE2 || !Mutability.beq reqMut outMut1 ||
          !Mutability.beq reqMut outMut2 then
        .fault .unsupported
      else
        let mid := (truncateBits .isize midSv.bits).toNat
        execSliceSplitAtOutcome m reqMut inMut elem p len mid
    | _ => .fault .unsupported
  | _ => .fault .unsupported

/-- Execute `core::mem::replace::<ty>(dst : &mut ty, src : ty) -> ty`,
matching `library/core/src/mem/mod.rs:916,930-932` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let result = crate::intrinsics::read_via_copy(dest);
> crate::intrinsics::write_via_move(dest, src);
> result"

`ty` is plain sized data (`isSizedNoRefV2Ty`) or owned data
(`isOwnedDataTyV2`), such as a payload enum or an `Option` that owns
`Vec`/`Box` buffers; references and raw pointers inside `ty` stay
`.unsupported`. Before the overwrite, `*dest` must hold a valid `ty` at a
mutable place (`refValidInMem`), so the returned old value and every heap
buffer it owns are valid (`.undefined` otherwise), and all active spans of
`*dest` (including any owned buffers inside the replaced old value via
`nestedOwnedRefSpansV2`) and `src` (`valueAccessSpansList` over
`[.ref .mut ty, ty]`) must be pairwise disjoint so `mem::replace` cannot
alias buffers across `*dest`, `src`, and the returned old value. The caller,
`evalTerminatorV2`, checks the operands (`coreCallOperandsAdmittedV2`). -/
noncomputable def execMemReplace (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (srcVal : Val) : Except FaultKind (Val × MemoryState) :=
  if !(isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) || !checkValV2 srcVal ty then
    .error .unsupported
  else if !refsValidInMem m ty srcVal then
    .error .undefined
  else
    match refValidInMem m .mut ty (.ptr p) with
    | .error k => .error k
    | .ok () =>
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match p.allocId with
        | none =>
          if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
              !Nat.beq (Nat.mod p.offsetBytes.toNat
                (Nat.pow 2 lay.alignLog2)) 0 then
            .error .undefined
          else
            match decodeValV2 profileV2TargetEndian ty [] with
            | .ok (some oldVal) => .ok (oldVal, m)
            | .ok none => .error .undefined
            | .error k => .error k
        | some aid =>
          match findAllocation aid m.allocations with
          | none => .error .undefined
          | some a =>
            if !a.live || (Nat.blt 0 lay.size &&
                !Mutability.beq a.mutability .mut) then
              .error .undefined
            else
              let place : MemPlace := ⟨aid, p.offsetBytes.toNat⟩
              match loadIndirectV2 m ty place with
              | .error k => .error k
              | .ok none => .error .undefined
              | .ok (some oldVal) =>
                if !spansPairwiseDisjoint
                    (valueAccessSpansList m [.ref .mut ty, ty]
                      [.ptr p, srcVal]) then
                  .error .undefined
                else
                  match storeIndirectV2 m ty place srcVal with
                  | .error k => .error k
                  | .ok m1 => .ok (oldVal, m1)

/-- Whether `ty` is a synthetic 1-field `MirTy.struct_` modeling
`core::slice::Iter<'a, elem>` (size 16, alignment 8, single field
`.ref .shared (.slice elem)` at byte offset `0`). -/
noncomputable def isSliceIterStructV2 (ty elem : MirTy) : Bool :=
  match ty with
  | .struct_ l [.ref .shared (.slice fieldElem)] =>
    MirTy.beq elem fieldElem &&
      Nat.beq l.size 16 &&
      Nat.beq l.alignLog2 3 &&
      (match l.fieldOffsets with | [0] => true | _ => false) &&
      (match layoutOfTyV2 ty with
       | some ⟨16, 3⟩ => true
       | _ => false)
  | _ => false

/-- Execute `<core::slice::Iter<'a, elem> as core::iter::Iterator>::next(&mut self) -> Option<&'a elem>`. -/
noncomputable def execSliceIterNext (m : MemoryState) (elem : MirTy)
    (iterTy : MirTy) (selfPtr : PtrVal) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  match dstTy with
  | .option (.ref .shared outElem) =>
    if !(isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem ||
          isSharedRefStructOrEnumTy elem) ||
        !MirTy.beq elem outElem ||
        !isSliceIterStructV2 iterTy elem then
      .error .unsupported
    else
      match layoutOfTyV2 elem with
      | none => .error .unsupported
      | some elemLay =>
        match refValidInMem m .mut iterTy (.ptr selfPtr) with
        | .error k => .error k
        | .ok () =>
          match selfPtr.allocId with
          | none => .error .undefined
          | some aid =>
            let place : MemPlace := ⟨aid, selfPtr.offsetBytes.toNat⟩
            match loadIndirectV2 m iterTy place with
            | .error k => .error k
            | .ok none => .error .undefined
            | .ok (some (.tuple [.slicePtr p len])) =>
              if Nat.beq len.toNat 0 then
                .ok (.optionVal none, m)
              else
                let sliceDisjoint :=
                  match p.allocId with
                  | some sAid =>
                    spanDisjoint
                      (true, aid, selfPtr.offsetBytes.toNat, 16)
                      (false, sAid, p.offsetBytes.toNat,
                        len.toNat * elemLay.size)
                  | none => true
                if !sliceDisjoint then
                  .error .undefined
                else
                  match ptrAddInMem m elemLay.size p 1 with
                  | .error k => .error k
                  | .ok p' =>
                    let len' := UInt64.ofNat (len.toNat - 1)
                    match storeIndirectV2 m iterTy place
                        (.tuple [.slicePtr p' len']) with
                    | .error k => .error k
                    | .ok m' => .ok (.optionVal (some (.ptr p)), m')
            | .ok (some _) => .error .unsupported
  | _ => .error .unsupported

/-- Validate and read one mutable `&mut ty` endpoint of `core::mem::swap`.
Returns `(some place, val)` for a provenance-bearing allocation and
`(none, val)` for a non-null aligned provenance-free zero-sized pointer. -/
noncomputable def loadMutSwapEndpointV2 (m : MemoryState) (ty : MirTy)
    (lay : LayoutData) (p : PtrVal) :
    Except FaultKind (Option MemPlace × Val) :=
  match p.allocId with
  | none =>
    if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
        !Nat.beq (Nat.mod p.offsetBytes.toNat
          (Nat.pow 2 lay.alignLog2)) 0 then
      .error .undefined
    else
      match decodeValV2 profileV2TargetEndian ty [] with
      | .ok (some v) => .ok (none, v)
      | .ok none => .error .undefined
      | .error k => .error k
  | some aid =>
    match findAllocation aid m.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || (Nat.blt 0 lay.size && !Mutability.beq a.mutability .mut) then
        .error .undefined
      else
        let place : MemPlace := ⟨aid, p.offsetBytes.toNat⟩
        match loadIndirectV2 m ty place with
        | .error k => .error k
        | .ok none => .error .undefined
        | .ok (some v) => .ok (some place, v)

/-- Execute `core::mem::swap::<ty>(x : &mut ty, y : &mut ty) -> ()`, matching
`library/core/src/mem/mod.rs:785-789` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn swap<T>(x: &mut T, y: &mut T) {
>     // SAFETY: `&mut` guarantees these are typed readable and writable
>     // as well as non-overlapping.
>     unsafe { intrinsics::typed_swap_nonoverlapping(x, y) }
> }"

`ty` is plain sized data (`isSizedNoRefV2Ty`) or owned data (`isOwnedDataTyV2`),
matching `execMemReplace`; references and raw pointers inside `ty` stay
`.unsupported`. Both `&mut ty` references must be live, aligned, initialized,
and writable (with zero-sized types accepted in live `.shared` allocations and
non-null aligned dangling pointers, matching `execMemReplace`), and all active
spans across both `&mut ty` places and any nested owned heap buffers
(`valueAccessSpansList` over `[.ref .mut ty, .ref .mut ty]`) must be pairwise
disjoint so overlapping or same-location non-zero swaps and shared-buffer heap
aliasing fault with `.undefined`. -/
noncomputable def execMemSwap (m : MemoryState) (ty : MirTy)
    (p1 p2 : PtrVal) : Except FaultKind (Val × MemoryState) :=
  if !(isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) then
    .error .unsupported
  else
    match refValidInMem m .mut ty (.ptr p1),
        refValidInMem m .mut ty (.ptr p2) with
    | .error k, _ => .error k
    | _, .error k => .error k
    | .ok (), .ok () =>
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match loadMutSwapEndpointV2 m ty lay p1,
            loadMutSwapEndpointV2 m ty lay p2 with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok (optPlace1, val1), .ok (optPlace2, val2) =>
          if !spansPairwiseDisjoint
              (valueAccessSpansList m [.ref .mut ty, .ref .mut ty]
                [.ptr p1, .ptr p2]) then
            .error .undefined
          else if Nat.beq lay.size 0 then
            .ok (.unit, m)
          else
            match optPlace1, optPlace2 with
            | some place1, some place2 =>
              match storeIndirectV2 m ty place1 val2 with
              | .error k => .error k
              | .ok m1 =>
                match storeIndirectV2 m1 ty place2 val1 with
                | .error k => .error k
                | .ok m2 => .ok (.unit, m2)
            | _, _ => .error .undefined

/-- Validate and read `&Option<inner>` from memory via pointer `p`
(`library/core/src/option.rs:597-606`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Fails closed unless `inner` has a
fixed ref-free representation and a verified `Option<inner>` layout. -/
noncomputable def loadOptionRefV2 (m : MemoryState) (reqMut : Mutability)
    (inner : MirTy) (p : PtrVal) : Except FaultKind (Option Val) :=
  let optTy := MirTy.option inner
  if !isSizedNoRefV2Ty inner || !isOptionPayloadSupportedV2 inner then
    .error .unsupported
  else
    match refValidInMem m reqMut optTy (.ptr p) with
    | .error k => .error k
    | .ok () =>
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match loadIndirectV2 m optTy ⟨aid, p.offsetBytes.toNat⟩ with
        | .error k => .error k
        | .ok (some (.optionVal v)) => .ok v
        | .ok _ => .error .undefined

/-- Whether the variants `vs` of a payload enum have the shape of
`Option<inner>` (`library/core/src/option.rs:597-606`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): variant 0 (`None`) without
fields and variant 1 (`Some`) with one field of type `inner`. Capture
represents an `Option<inner>` without a `MirTy.option` layout this way. -/
noncomputable def adtOptionShapeV2 (inner : MirTy) : List MirTy → Bool
  | [.struct_ _ [], .struct_ _ [t]] => MirTy.beq t inner
  | _ => false

/-- `vs` are the variants `[Ok(ok), Err(err)]` of `Result<ok, err>`. -/
noncomputable def adtResultShapeV2 (ok err : MirTy) : List MirTy → Bool
  | [.struct_ _ [o], .struct_ _ [e]] => MirTy.beq o ok && MirTy.beq e err
  | _ => false

/-- `ty` is `?`'s residual `Result<Infallible, err>`, whose `Ok` holds `!`. -/
noncomputable def adtResultResidualV2 (err : MirTy) : MirTy → Bool
  | .adtEnum _ vs => adtResultShapeV2 .never err vs
  | _ => false

/-- `ty` is `?`'s residual `Option<Infallible>`, whose `Some` holds `!`. -/
noncomputable def adtOptionResidualV2 : MirTy → Bool
  | .adtEnum _ vs => adtOptionShapeV2 .never vs
  | _ => false

/-- `ty` is `ControlFlow<B, cont>`, with variants `[Continue(cont), Break(B)]`
(`library/core/src/ops/control_flow.rs`), for a `B` satisfying
`isResidual`. -/
noncomputable def adtControlFlowV2 (cont : MirTy) (isResidual : MirTy → Bool) :
    MirTy → Bool
  | .adtEnum _ [.struct_ _ [c], .struct_ _ [b]] =>
    MirTy.beq c cont && isResidual b
  | _ => false

/-- Validate `&ty` for a payload enum `ty` via pointer `p` and read the
variant it holds. -/
noncomputable def loadAdtRefVariantV2 (m : MemoryState) (reqMut : Mutability)
    (ty : MirTy) (p : PtrVal) : Except FaultKind Nat :=
  match refValidInMem m reqMut ty (.ptr p) with
  | .error k => .error k
  | .ok () =>
    match p.allocId with
    | none => .error .undefined
    | some aid =>
      match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok (some (.adtVal i _)) => .ok i
      | .ok _ => .error .undefined

/-- Validate a `&&int(w, s)` reference `p` (both outer and inner indirections
via `refValidInMem`) and load the pointed-to integer scalar from `m`, matching
`core`'s forwarding `impl<A, B> PartialEq<&B> for &A`
(`library/core/src/cmp.rs:2117-2129`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "impl<A: PointeeSized, B: PointeeSized> const PartialEq<&B> for &A
> where
>     A: [const] PartialEq<B>,
> {
>     #[inline]
>     fn eq(&self, other: &&B) -> bool {
>         PartialEq::eq(*self, *other)
>     }
>     #[inline]
>     fn ne(&self, other: &&B) -> bool {
>         PartialEq::ne(*self, *other)
>     }
> }"

and primitive `impl PartialEq for $t` (`library/core/src/cmp.rs:1876-1881`,
same pin):

> "fn eq(&self, other: &Self) -> bool { *self == *other }
> fn ne(&self, other: &Self) -> bool { *self != *other }" -/
noncomputable def loadRefIntV2 (m : MemoryState) (w : IntWidth) (s : Bool)
    (p : PtrVal) : Except FaultKind Val :=
  let innerRefTy := MirTy.ref .shared (.int w s)
  match refValidInMem m .shared innerRefTy (.ptr p) with
  | .error k => .error k
  | .ok () =>
    match p.allocId with
    | none => .error .undefined
    | some outerAid =>
      match loadIndirectV2 m innerRefTy ⟨outerAid, p.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok (some (.ptr innerP)) =>
        match innerP.allocId with
        | none => .error .undefined
        | some innerAid =>
          match loadIndirectV2 m (.int w s)
              ⟨innerAid, innerP.offsetBytes.toNat⟩ with
          | .error k => .error k
          | .ok (some (.scalar sv)) => .ok (.scalar sv)
          | .ok _ => .error .undefined
      | .ok _ => .error .undefined

/-- Validate and dereference a `&int(w, s)` argument of
`CoreCallOp.refIntOrdCmp` (`library/core/src/cmp.rs:2008-2012,2080`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "impl const Ord for $t {
>     #[inline]
>     fn cmp(&self, other: &Self) -> Ordering {
>         crate::intrinsics::three_way_compare(*self, *other)
>     }
> }" -/
noncomputable def loadIntRefV2 (m : MemoryState) (w : IntWidth) (s : Bool)
    (p : PtrVal) : Except FaultKind Val :=
  match p.allocId with
  | none => .error .undefined
  | some aid =>
    match loadIndirectV2 m (.int w s) ⟨aid, p.offsetBytes.toNat⟩ with
    | .error k => .error k
    | .ok (some (.scalar sv)) => .ok (.scalar sv)
    | .ok _ => .error .undefined

/-- Validate a by-value payload crossing a `Try::branch` or
`FromResidual::from_residual` call boundary: embedded references and heap
handles must satisfy `refsValidInMem`, and active mutable/owned byte spans
must be pairwise disjoint. -/
noncomputable def tryPayloadValidV2 (m : MemoryState) (ty : MirTy) (v : Val) : Bool :=
  refsValidInMem m ty v && spansPairwiseDisjoint (valueAccessSpans m ty v)

/-- Validate a pointer participating in a zero-byte `copy_nonoverlapping`.
Upstream `core::ptr::copy_nonoverlapping` requires only proper alignment when
`count * size_of::<T>() = 0` and permits null pointers
(`library/core/src/ptr/mod.rs:457-461,472-473,542-545`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "`src` must be [valid] for reads of `count * size_of::<T>()` bytes or that
> number must be 0."
> "`dst` must be [valid] for writes of `count * size_of::<T>()` bytes or that
> number must be 0."
> "Note that even if the effectively copied size (`count * size_of::<T>()`) is
> `0`, the pointers must be properly aligned."

For provenance-free pointers (`allocId = none`), upstream `copy_nonoverlapping`
permits null (`offsetBytes = 0`) when the effective byte count is zero
(`library/core/src/ptr/mod.rs:457-461,530-545`,
`ub_checks::maybe_is_aligned_and_not_null(ptr, align, zero_size)`), requiring
only alignment (`offsetBytes % 2^alignLog2 == 0`, which `0` satisfies). For
provenance-bearing pointers (`allocId = some aid`), unknown or out-of-bounds
allocations fail closed with `.unsupported`, while in-bounds pointers check
alignment via zero-length `readBytes` / `writeBytes` (which skip liveness and
writability when length is `0`, matching `Memory.lean` and upstream
`core::ptr::copy_nonoverlapping`). -/
noncomputable def checkZeroByteCopyPtr (m : MemoryState) (isMut : Bool)
    (alignLog2 : Nat) (p : PtrVal) : Except FaultKind Unit :=
  match p.allocId with
  | none =>
    if !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 alignLog2)) 0 then
      .error .undefined
    else
      .ok ()
  | some aid =>
    match findAllocation aid m.allocations with
    | none => .error .unsupported
    | some a =>
      if !Nat.ble p.offsetBytes.toNat a.bytes.length then
        .error .unsupported
      else if isMut then
        match writeBytes m ⟨aid, p.offsetBytes.toNat⟩ alignLog2 [] with
        | .error k => .error k
        | .ok _ => .ok ()
      else
        match readBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 alignLog2 with
        | .error k => .error k
        | .ok _ => .ok ()

/-- Execute untyped byte-preserving `core::ptr::copy_nonoverlapping`
(and `<*const T>::copy_to_nonoverlapping`, `<*mut T>::copy_to_nonoverlapping`,
and `<*mut T>::copy_from_nonoverlapping` with swapped `src`/`dst`) copying
`count * size_of::<elem>()` bytes (`library/core/src/ptr/mod.rs:439-473`,
`530-545`, `const_ptr.rs:1247-1253`, `mut_ptr.rs:1339-1385`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Rejects total byte counts
`> isize::MAX` (`≥ isize::MAX + 1 = 2^63`), overlapping source/destination
ranges in the same allocation, provenance-free non-zero copies, misaligned or
out-of-bounds spans, and misaligned zero-byte pointers as `.undefined`
(accepting aligned provenance-free null pointers on zero-byte copies per
upstream `mod.rs:457-461,530-545`), while failing closed with
`.unsupported` on unknown or out-of-bounds provenance pointers in zero-byte
copies, preserves per-byte initialization, and fails closed with
`.error .unsupported` whenever any copied source byte carries pointer
provenance (`anyByteHasProv bytes`), preventing byte-granular pointer splicing
under CTFE `OFFSET_IS_ADDR = false`:

> "The copy is 'untyped' in the sense that data may be uninitialized or
> otherwise violate the requirements of `T`. The initialization state is
> preserved exactly."
> "The region of memory beginning at `src` with a size of
> `count * size_of::<T>()` bytes must *not* overlap with the region of memory
> beginning at `dst` with the same size."
> "Note that even if the effectively copied size (`count * size_of::<T>()`) is
> `0`, the pointers must be properly aligned." -/
noncomputable def execPtrCopyNonoverlapping (m : MemoryState) (elem : MirTy)
    (srcPtr dstPtr : PtrVal) (count : Nat) :
    Except FaultKind (Val × MemoryState) :=
  if isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
      !IntWidth.beq srcPtr.width .isize || !IntWidth.beq dstPtr.width .isize then
    .error .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      let totalBytes := count * lay.size
      if !Nat.blt totalBytes isizeMaxBytes then
        .error .undefined
      else if Nat.beq totalBytes 0 then
        match checkZeroByteCopyPtr m false lay.alignLog2 srcPtr,
            checkZeroByteCopyPtr m true lay.alignLog2 dstPtr with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok (), .ok () => .ok (.unit, m)
      else
        match srcPtr.allocId, dstPtr.allocId with
        | some sAid, some dAid =>
          let sOff := srcPtr.offsetBytes.toNat
          let dOff := dstPtr.offsetBytes.toNat
          if Nat.beq sAid dAid &&
              !(Nat.ble (sOff + totalBytes) dOff ||
                Nat.ble (dOff + totalBytes) sOff) then
            .error .undefined
          else
            match readBytes m ⟨sAid, sOff⟩ totalBytes lay.alignLog2 with
            | .error k => .error k
            | .ok bytes =>
              if anyByteHasProv bytes then
                .error .unsupported
              else
                match writeBytes m ⟨dAid, dOff⟩ lay.alignLog2 bytes with
                | .error k => .error k
                | .ok m' => .ok (.unit, m')
        | _, _ => .error .undefined

/-- Execute untyped byte-preserving `core::ptr::copy` (and
`<*const T>::copy_to`, `<*mut T>::copy_to`, and `<*mut T>::copy_from` with
swapped `src`/`dst`), copying `count * size_of::<elem>()` bytes with `memmove`
semantics that allow overlapping source and destination regions
(`library/core/src/ptr/mod.rs:560-589,627-644`, `const_ptr.rs:1227`,
`mut_ptr.rs:1319,1359`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Reads the full source byte span
into an intermediate list before writing to destination, rejecting total byte
counts `≥ isizeMaxBytes`, provenance-free non-zero copies, misaligned or
out-of-bounds spans, dead allocations, read-only destinations, and misaligned
zero-byte pointers as `.undefined` (accepting aligned provenance-free null
pointers on zero-byte copies per `mod.rs:575-589,630-641`), while failing
closed with `.unsupported` on unknown or out-of-bounds provenance pointers in
zero-byte copies or whenever any copied source byte carries pointer provenance
(`anyByteHasProv`, preserving CTFE `OFFSET_IS_ADDR = false`):

> "Copying takes place as if the bytes were copied from `src` to a temporary
> array and then copied from the array to `dst`."
> "The copy is 'untyped' in the sense that data may be uninitialized or
> otherwise violate the requirements of `T`. The initialization state is
> preserved exactly."
> "Note that even if the effectively copied size (`count * size_of::<T>()`) is
> `0`, the pointers must be properly aligned." -/
noncomputable def execPtrCopy (m : MemoryState) (elem : MirTy)
    (srcPtr dstPtr : PtrVal) (count : Nat) :
    Except FaultKind (Val × MemoryState) :=
  if isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
      !IntWidth.beq srcPtr.width .isize || !IntWidth.beq dstPtr.width .isize then
    .error .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      let totalBytes := count * lay.size
      if !Nat.blt totalBytes isizeMaxBytes then
        .error .undefined
      else if Nat.beq totalBytes 0 then
        match checkZeroByteCopyPtr m false lay.alignLog2 srcPtr,
            checkZeroByteCopyPtr m true lay.alignLog2 dstPtr with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok (), .ok () => .ok (.unit, m)
      else
        match srcPtr.allocId, dstPtr.allocId with
        | some sAid, some dAid =>
          let sOff := srcPtr.offsetBytes.toNat
          let dOff := dstPtr.offsetBytes.toNat
          match readBytes m ⟨sAid, sOff⟩ totalBytes lay.alignLog2 with
          | .error k => .error k
          | .ok srcBytes =>
            if anyByteHasProv srcBytes then
              .error .unsupported
            else
              match writeBytes m ⟨dAid, dOff⟩ lay.alignLog2 srcBytes with
              | .error k => .error k
              | .ok m' => .ok (.unit, m')
        | _, _ => .error .undefined

/-- Execute untyped byte-preserving `core::ptr::swap` and `<*mut T>::swap`
(`library/core/src/ptr/mod.rs:1245-1331`, `mut_ptr.rs:1508-1514`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "The two pointed-to values may overlap. If the values do overlap, then the
> overlapping region of memory from `x` will be used."
> "The operation is 'untyped' in the sense that data may be uninitialized or
> otherwise violate the requirements of `T`. The initialization state is
> preserved exactly."
> "copy_nonoverlapping(x, tmp.as_mut_ptr(), 1); copy(y, x, 1);
> copy_nonoverlapping(tmp.as_ptr(), y, 1);"

Reads both `x` and `y` spans before mutating, writes `y`'s original bytes to
`x`, then writes `x`'s original bytes to `y`, matching the pinned 3-copy
implementation for disjoint, equal (`x == y`), and partially overlapping
regions. Rejects non-zero accesses through provenance-free, dead,
out-of-bounds, misaligned, or read-only pointers and misaligned zero-sized
pointers as `.undefined`, and fails closed with `.unsupported` when any
swapped byte carries pointer provenance (`anyByteHasProv`) or on unknown /
out-of-bounds provenance pointers for ZSTs. -/
noncomputable def execPtrSwap (m : MemoryState) (ty : MirTy)
    (xPtr yPtr : PtrVal) : Except FaultKind (Val × MemoryState) :=
  if isUnsizedTy ty || !isSupportedV2PointeeTy ty ||
      !IntWidth.beq xPtr.width .isize || !IntWidth.beq yPtr.width .isize then
    .error .unsupported
  else
    match layoutOfTyV2 ty with
    | none => .error .unsupported
    | some lay =>
      if !Nat.blt lay.size isizeMaxBytes then
        .error .undefined
      else if Nat.beq lay.size 0 then
        match checkZeroByteCopyPtr m true lay.alignLog2 xPtr,
            checkZeroByteCopyPtr m true lay.alignLog2 yPtr with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok (), .ok () => .ok (.unit, m)
      else
        match xPtr.allocId, yPtr.allocId with
        | some xAid, some yAid =>
          let xOff := xPtr.offsetBytes.toNat
          let yOff := yPtr.offsetBytes.toNat
          match readBytes m ⟨xAid, xOff⟩ lay.size lay.alignLog2,
              readBytes m ⟨yAid, yOff⟩ lay.size lay.alignLog2 with
          | .error k, _ => .error k
          | _, .error k => .error k
          | .ok xBytes, .ok yBytes =>
            if anyByteHasProv xBytes || anyByteHasProv yBytes then
              .error .unsupported
            else
              match writeBytes m ⟨xAid, xOff⟩ lay.alignLog2 yBytes with
              | .error k => .error k
              | .ok m1 =>
                match writeBytes m1 ⟨yAid, yOff⟩ lay.alignLog2 xBytes with
                | .error k => .error k
                | .ok m2 => .ok (.unit, m2)
        | _, _ => .error .undefined

/-- Execute `CoreCallOp` contract calls added for `core` scalars, slices,
`mem::replace`, `Range`, `Option`, `Default`, and `PartialEq` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Existing Profile v2 slice and raw
pointer ops are handled in `execCoreCallOp` and wrapped via
`execCoreCallWithMemOutcome`.

Upstream implementations for non-helper arms:
- `<[T]>::is_empty` (`library/core/src/slice/mod.rs:136-138`):
  `self.len() == 0`
- `core::ptr::write_unaligned` / `<*mut T>::write_unaligned`
  (`library/core/src/ptr/mod.rs:18-20,1952-1957,2014-2023`,
  `mut_ptr.rs:1473-1479`): writes encoded bytes with alignment requirement `0`
  (`align = 1`), requiring a non-null pointer even for ZSTs and failing closed
  with `.unsupported` on ZST writes through unknown or out-of-bounds
  provenance pointers (`"A [null] pointer is *never* valid for reads/writes"`,
  `"`dst` must be [valid] for writes"`).
- `core::ptr::copy_nonoverlapping` / `<*{const,mut} T>::copy_to_nonoverlapping`
  / `<*mut T>::copy_from_nonoverlapping` (`execPtrCopyNonoverlapping`,
  `library/core/src/ptr/mod.rs:439-473,530-545`, `const_ptr.rs:1247-1253`,
  `mut_ptr.rs:1339-1385`).
- `core::ptr::write` / `<*mut T>::write`
  (`library/core/src/ptr/mod.rs:41-44,1839-1850,1910-1935`,
  `mut_ptr.rs:1413-1419`): writes encoded bytes with alignment requirement
  `lay.alignLog2` without reading or dropping the old value; for ZSTs,
  requires proper alignment via `checkZeroByteCopyPtr` (allowing aligned null
  pointers per `mod.rs:41,1843,1848,1931`).
- `core::ptr::copy` / `<*{const,mut} T>::copy_to` / `<*mut T>::copy_from`
  (`execPtrCopy`, `library/core/src/ptr/mod.rs:560-589,627-644`,
  `const_ptr.rs:1227`, `mut_ptr.rs:1319,1359`).
- `core::ptr::swap` / `<*mut T>::swap` (`execPtrSwap`,
  `library/core/src/ptr/mod.rs:1245-1331`, `mut_ptr.rs:1508-1514`).
- `<uint>::is_multiple_of` (`library/core/src/num/uint_macros.rs:3840-3845`):
  `match rhs { 0 => self == 0, _ => self % rhs == 0 }`
- `<uint>::div_ceil` (`library/core/src/num/uint_macros.rs:3755-3763`):
  `if rhs == 0` panics (`corePanicTrap`); otherwise
  `let d := l / r; if l % r > 0 then d + 1 else d`
- `checked_shl` (`library/core/src/num/uint_macros.rs:1975-1983`,
  `int_macros.rs:1412-1420`):
  `if rhs < Self::BITS then Some(self.unchecked_shl(rhs)) else None`
- `wrapping_{shl,shr}` (`library/core/src/num/uint_macros.rs:2836,2880` and
  `int_macros.rs:2400,2437`): `self.unchecked_shl(rhs & (Self::BITS - 1))`
  (equivalent to `rhs % BITS` for power-of-2 integer widths)
- `rotate_{left,right}` (`library/core/src/num/uint_macros.rs:472-474,501-503`
  and `int_macros.rs:382-384,410-412`): bitwise rotation of the `Self::BITS`
  two's-complement representation by `n % Self::BITS` bits
- `<uint>::is_power_of_two` (`library/core/src/num/uint_macros.rs:3859-3861`):
  `pub const fn is_power_of_two(self) -> bool { self.count_ones() == 1 }`
- `NonZero::new` (`library/core/src/num/nonzero.rs:404-408`):
  `pub const fn new(n: T) -> Option<Self> { unsafe {`
  `intrinsics::transmute_unchecked(n) } }` (returns `None` when `n == 0` and
  `Some(NonZero(n))` otherwise)
- `NonZero::new_unchecked` (`library/core/src/num/nonzero.rs:421-436`):
  `match Self::new(n) { Some(n) => n, None => {`
  `ub_checks::assert_unsafe_precondition!(check_language_ub, ..., () => false);`
  `intrinsics::unreachable() } }` (immediate language UB `.undefined` on `0`)
- `NonZero::get` (`library/core/src/num/nonzero.rs:483-503`):
  `pub const fn get(self) -> T { unsafe { intrinsics::transmute_unchecked(self) } }`
  (returns the underlying non-zero primitive; an invalid zero value faults
  `.undefined`)
- `Ord::min` (`library/core/src/cmp.rs:1073-1078`):
  `if other < self { other } else { self }` (returns `self` on equal values)
- `Ord::max` (`library/core/src/cmp.rs:1034-1039`):
  `if other < self { self } else { other }` (returns `other` on equal values)
- `Option::{is_some, is_none}` (`library/core/src/option.rs:632-634,681-683`):
  `matches!(*self, Some(_))` and `!self.is_some()`
- `Option::take` (`library/core/src/option.rs:1900-1903`):
  `mem::replace(self, None)`
- `<T as Default>::default` (`library/core/src/default.rs:165,169-181`):
  `default_impl! { bool, false, ... }`, `default_impl! { usize..i128, 0, ... }`
- `<() as PartialEq>::{eq, ne}` (`library/core/src/cmp.rs:1887-1896`):
  `fn eq(&self, _other: &()) -> bool { true }` and
  `fn ne(&self, _other: &()) -> bool { false }`, after validating both `&()`
  references via `refValidInMem` (`src/behavior-considered-undefined.md:44-45`,
  `rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`).

This covers the operations without a modeled panic path;
`execCoreContractOpOutcome` dispatches the slice-range, `split_at`, and
`Option::unwrap` operations, which can panic. -/
noncomputable def execCoreContractOpInfallible (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  match op, args with
  | .sliceIsEmpty elem, [(.ref reqMut (.slice inElem), .slicePtr p len)] =>
    if !MirTy.beq elem inElem || !MirTy.beq dstTy .bool ||
        !(isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem ||
          (isSharedRefStructOrEnumTy elem && Mutability.beq reqMut .shared)) then
      .error .unsupported
    else
      match refValidInMem m reqMut (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.bool (Nat.beq len.toNat 0), m)
  | .numIsMultipleOf w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if s || ls || rs || !IntWidth.beq w lw || !IntWidth.beq w rw ||
        !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      let l := (truncateBits w lSv.bits).toNat
      let r := (truncateBits w rSv.bits).toNat
      if Nat.beq r 0 then .ok (.bool (Nat.beq l 0), m)
      else .ok (.bool (Nat.beq (Nat.mod l r) 0), m)
  | .numNextMultipleOf w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if s || ls || rs || !IntWidth.beq w lw || !IntWidth.beq w rw ||
        !MirTy.beq dstTy (.int w false) then
      .error .unsupported
    else
      let l := (truncateBits w lSv.bits).toNat
      let r := (truncateBits w rSv.bits).toNat
      match execNextMultipleOf w l r with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numDivCeil w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if s || ls || rs || !IntWidth.beq w lw || !IntWidth.beq w rw ||
        !MirTy.beq dstTy (.int w false) then
      .error .unsupported
    else
      let l := (truncateBits w lSv.bits).toNat
      let r := (truncateBits w rSv.bits).toNat
      if Nat.beq r 0 then
        .error corePanicTrap
      else
        let d := Nat.div l r
        let res := if Nat.blt 0 (Nat.mod l r) then d + 1 else d
        .ok (.scalar ⟨w, false, truncateBits w (BitVec.ofNat 128 res)⟩, m)
  | .numCheckedAdd w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.option (.int w s)) then
      .error .unsupported
    else
      execCheckedArith .add w s lSv rSv m
  | .numCheckedMul w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.option (.int w s)) then
      .error .unsupported
    else
      execCheckedArith .mul w s lSv rSv m
  | .numCheckedSub w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.option (.int w s)) then
      .error .unsupported
    else
      execCheckedArith .sub w s lSv rSv m
  | .numCheckedShl w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.option (.int w s)) then
      .error .unsupported
    else
      let amt := (truncateBits .i32 rSv.bits).toNat
      if !Nat.blt amt w.bitWidth then
        .ok (.optionVal none, m)
      else
        match evalShiftOp .shl w s (decodeScalar lSv) (Int.ofNat amt) with
        | .error k => .error k
        | .ok res => .ok (.optionVal (some res), m)
  | .numSaturatingAdd w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      match saturateScalar w s (decodeScalar lSv + decodeScalar rSv) with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numSaturatingSub w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      match saturateScalar w s (decodeScalar lSv - decodeScalar rSv) with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numSaturatingMul w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      match saturateScalar w s (decodeScalar lSv * decodeScalar rSv) with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numWrappingShl w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let amt := Nat.mod (truncateBits .i32 rSv.bits).toNat w.bitWidth
      match evalShiftOp .shl w s (decodeScalar lSv) (Int.ofNat amt) with
      | .error k => .error k
      | .ok res => .ok (res, m)
  | .numWrappingShr w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let amt := Nat.mod (truncateBits .i32 rSv.bits).toNat w.bitWidth
      match evalShiftOp .shr w s (decodeScalar lSv) (Int.ofNat amt) with
      | .error k => .error k
      | .ok res => .ok (res, m)
  | .numRotateLeft w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let amt := Nat.mod (truncateBits .i32 rSv.bits).toNat w.bitWidth
      let rot :=
        if Nat.beq amt 0 then bits
        else Nat.lor (Nat.shiftLeft bits amt)
          (Nat.shiftRight bits (w.bitWidth - amt))
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 rot)⟩, m)
  | .numRotateRight w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let amt := Nat.mod (truncateBits .i32 rSv.bits).toNat w.bitWidth
      let rot :=
        if Nat.beq amt 0 then bits
        else Nat.lor (Nat.shiftRight bits amt)
          (Nat.shiftLeft bits (w.bitWidth - amt))
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 rot)⟩, m)
  | .numLeadingZeros w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.int .i32 false) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let count := leadingZerosFrom bits w.bitWidth
      .ok (.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 count)⟩, m)
  | .numCountOnes w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.int .i32 false) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let count := countOnesFrom bits w.bitWidth
      .ok (.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 count)⟩, m)
  | .numTrailingZeros w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.int .i32 false) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let count := trailingZerosFrom bits w.bitWidth
      .ok (.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 count)⟩, m)
  | .numCountZeros w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.int .i32 false) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let count := w.bitWidth - countOnesFrom bits w.bitWidth
      .ok (.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 count)⟩, m)
  | .numSwapBytes w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let swapped := swapBytesBits w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 swapped)⟩, m)
  | .numReverseBits w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let rev := reverseBitsFrom bits 0 w.bitWidth
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 rev)⟩, m)
  | .numToLe w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let conv := convertEndianBits profileV2TargetEndian .little w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 conv)⟩, m)
  | .numFromLe w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let conv := convertEndianBits profileV2TargetEndian .little w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 conv)⟩, m)
  | .numToBe w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let conv := convertEndianBits profileV2TargetEndian .big w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 conv)⟩, m)
  | .numFromBe w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let conv := convertEndianBits profileV2TargetEndian .big w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 conv)⟩, m)
  | .numNextPowerOfTwo w s, [(.int lw ls, .scalar lSv)] =>
    if s || ls || !IntWidth.beq w lw || !MirTy.beq dstTy (.int w false) then
      .error .unsupported
    else
      match execNextPowerOfTwo w (truncateBits w lSv.bits).toNat with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numIsPowerOfTwo w, [(.int lw ls, .scalar lSv)] =>
    if ls || !IntWidth.beq w lw || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      .ok (.bool (Nat.beq (countOnesFrom bits w.bitWidth) 1), m)
  | .nonZeroGet w s, [(.nonZero lw ls, .scalar sv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else if !checkValV2 (.scalar sv) (.nonZero w s) then
      .error .undefined
    else
      .ok (.scalar sv, m)
  | .nonZeroNew w s, [(.int lw ls, .scalar sv)] =>
    if !IntWidth.beq w lw || !(s == ls) then
      .error .unsupported
    else
      match dstTy with
      | .adtEnum l vs =>
        if !adtOptionShapeV2 (.nonZero w s) vs ||
            (layoutOfTyV2 (.adtEnum l vs)).isNone then
          .error .unsupported
        else if !checkVal (.scalar sv) (.int w s) then
          .error .undefined
        else if Nat.beq sv.bits.toNat 0 then
          .ok (.adtVal 0 (.tuple []), m)
        else
          .ok (.adtVal 1 (.tuple [.scalar sv]), m)
      | _ => .error .unsupported
  | .nonZeroNewUnchecked w s, [(.int lw ls, .scalar sv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.nonZero w s) then
      .error .unsupported
    else if !checkVal (.scalar sv) (.int w s) || Nat.beq sv.bits.toNat 0 then
      .error .undefined
    else
      .ok (.scalar sv, m)
  | .numOverflowingAdd w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.tuple [.int w s, .bool]) then
      .error .unsupported
    else
      execOverflowingArith .add w s lSv rSv m
  | .numOverflowingSub w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.tuple [.int w s, .bool]) then
      .error .unsupported
    else
      execOverflowingArith .sub w s lSv rSv m
  | .numOverflowingMul w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.tuple [.int w s, .bool]) then
      .error .unsupported
    else
      execOverflowingArith .mul w s lSv rSv m
  | .cmpMin w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else if decide (decodeScalar lSv ≤ decodeScalar rSv) then
      .ok (.scalar lSv, m)
    else
      .ok (.scalar rSv, m)
  | .cmpMin w s,
      [(.struct_ l1 [.int lw ls], .tuple [.scalar lSv]),
       (.struct_ l2 [.int rw rs], .tuple [.scalar rSv])] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq (.struct_ l1 [.int lw ls]) (.struct_ l2 [.int rw rs]) ||
        !MirTy.beq dstTy (.struct_ l1 [.int lw ls]) then
      .error .unsupported
    else if decide (decodeScalar lSv ≤ decodeScalar rSv) then
      .ok (.tuple [.scalar lSv], m)
    else
      .ok (.tuple [.scalar rSv], m)
  | .cmpMax w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else if decide (decodeScalar rSv < decodeScalar lSv) then
      .ok (.scalar lSv, m)
    else
      .ok (.scalar rSv, m)
  | .cmpMax w s,
      [(.struct_ l1 [.int lw ls], .tuple [.scalar lSv]),
       (.struct_ l2 [.int rw rs], .tuple [.scalar rSv])] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq (.struct_ l1 [.int lw ls]) (.struct_ l2 [.int rw rs]) ||
        !MirTy.beq dstTy (.struct_ l1 [.int lw ls]) then
      .error .unsupported
    else if decide (decodeScalar rSv < decodeScalar lSv) then
      .ok (.tuple [.scalar lSv], m)
    else
      .ok (.tuple [.scalar rSv], m)
  | .memReplace ty, [(.ref .mut argPt, .ptr p), (srcTy, srcVal)] =>
    if !MirTy.beq ty argPt || !MirTy.beq ty srcTy || !MirTy.beq ty dstTy then
      .error .unsupported
    else
      execMemReplace m ty p srcVal
  | .memSwap ty, [(.ref .mut pt1, .ptr p1), (.ref .mut pt2, .ptr p2)] =>
    if !MirTy.beq ty pt1 || !MirTy.beq ty pt2 || !MirTy.beq dstTy .unit then
      .error .unsupported
    else
      execMemSwap m ty p1 p2
  | .optionIsSome inner, [(.ref reqMut (.option inInner), .ptr p)] =>
    if !MirTy.beq inner inInner || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadOptionRefV2 m reqMut inner p with
      | .error k => .error k
      | .ok optV => .ok (.bool optV.isSome, m)
  | .optionIsNone inner, [(.ref reqMut (.option inInner), .ptr p)] =>
    if !MirTy.beq inner inInner || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadOptionRefV2 m reqMut inner p with
      | .error k => .error k
      | .ok optV => .ok (.bool optV.isNone, m)
  -- An `Option<inner>` that is a payload enum holds `Some` in variant 1.
  | .optionIsSome inner, [(.ref reqMut (.adtEnum l vs), .ptr p)] =>
    if !adtOptionShapeV2 inner vs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p with
      | .error k => .error k
      | .ok i => .ok (.bool (Nat.beq i 1), m)
  | .optionIsNone inner, [(.ref reqMut (.adtEnum l vs), .ptr p)] =>
    if !adtOptionShapeV2 inner vs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p with
      | .error k => .error k
      | .ok i => .ok (.bool (Nat.beq i 0), m)
  | .optionTake inner, [(.ref .mut (.option inInner), .ptr p)] =>
    if !MirTy.beq inner inInner || !MirTy.beq dstTy (.option inner) then
      .error .unsupported
    else
      execMemReplace m (.option inner) p (.optionVal none)
  | .sliceIterNext elem, [(.ref .mut iterTy, .ptr selfPtr)] =>
    execSliceIterNext m elem iterTy selfPtr dstTy
  -- `<Result<ok, err> as Try>::branch` (`library/core/src/result.rs:2177-2182`,
  -- `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  -- "Ok(v) => ControlFlow::Continue(v), Err(e) => ControlFlow::Break(Err(e))".
  -- By-value payloads cross a call boundary, so dangling references, invalid
  -- heap handles, or aliasing owned handles fail with `.undefined`.
  | .tryBranchResult ok err, [(.adtEnum _ vs, .adtVal i p)] =>
    if !adtResultShapeV2 ok err vs ||
        !adtControlFlowV2 ok (adtResultResidualV2 err) dstTy then
      .error .unsupported
    else
      match i, p with
      | 0, .tuple [v] =>
        if !tryPayloadValidV2 m ok v then
          .error .undefined
        else
          .ok (.adtVal 0 (.tuple [v]), m)
      | 1, .tuple [e] =>
        if !tryPayloadValidV2 m err e then
          .error .undefined
        else
          .ok (.adtVal 1 (.tuple [.adtVal 1 (.tuple [e])]), m)
      | _, _ => .error .undefined
  -- `<Option<inner> as Try>::branch` (`library/core/src/option.rs:2779-2784`):
  -- "Some(v) => ControlFlow::Continue(v), None => ControlFlow::Break(None)".
  | .tryBranchOption inner, [(.option inInner, .optionVal o)] =>
    if !MirTy.beq inner inInner ||
        !adtControlFlowV2 inner adtOptionResidualV2 dstTy then
      .error .unsupported
    else if tyHasDynV2 inner then
      .error .unsupported
    else
      match o with
      | some v =>
        if !tryPayloadValidV2 m inner v then
          .error .undefined
        else
          .ok (.adtVal 0 (.tuple [v]), m)
      | none => .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), m)
  | .tryBranchOption inner, [(.adtEnum _ vs, .adtVal i p)] =>
    if !adtOptionShapeV2 inner vs ||
        !adtControlFlowV2 inner adtOptionResidualV2 dstTy then
      .error .unsupported
    else if tyHasDynV2 inner then
      .error .unsupported
    else
      match i, p with
      | 1, .tuple [v] =>
        if !tryPayloadValidV2 m inner v then
          .error .undefined
        else
          .ok (.adtVal 0 (.tuple [v]), m)
      | 0, .tuple [] => .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), m)
      | _, _ => .error .undefined
  -- `Option::<inner>::unwrap_or(self, default: inner) -> inner`
  | .optionUnwrapOr inner, [(.option inInner, .optionVal o), (defTy, defV)] =>
    if !MirTy.beq inner inInner || !MirTy.beq inner defTy || !MirTy.beq inner dstTy then
      .error .unsupported
    else if tyHasDynV2 inner then
      .error .unsupported
    else
      match o with
      | some v =>
        if !tryPayloadValidV2 m inner v then .error .undefined
        else .ok (v, m)
      | none =>
        if !tryPayloadValidV2 m inner defV then .error .undefined
        else .ok (defV, m)
  | .optionUnwrapOr inner, [(.adtEnum _ ovs, .adtVal i p), (defTy, defV)] =>
    if !adtOptionShapeV2 inner ovs || !MirTy.beq inner defTy || !MirTy.beq inner dstTy then
      .error .unsupported
    else if tyHasDynV2 inner then
      .error .unsupported
    else
      match i, p with
      | 1, .tuple [v] =>
        if !tryPayloadValidV2 m inner v then .error .undefined
        else .ok (v, m)
      | 0, .tuple [] =>
        if !tryPayloadValidV2 m inner defV then .error .undefined
        else .ok (defV, m)
      | _, _ => .error .undefined
  -- `Option::<ok>::ok_or<err>(self, err: err) -> Result<ok, err>`
  -- (`library/core/src/option.rs`): `Some(v) => Ok(v)`, `None => Err(err)`.
  | .optionOkOr ok err, [(.option inInner, .optionVal o), (errArgTy, e)] =>
    if !MirTy.beq ok inInner || !MirTy.beq err errArgTy then
      .error .unsupported
    else if tyHasDynV2 ok || tyHasDynV2 err then
      .error .unsupported
    else
      match dstTy with
      | .adtEnum _ vs =>
        if !adtResultShapeV2 ok err vs then
          .error .unsupported
        else
          match o with
          | some v =>
            if !tryPayloadValidV2 m ok v then .error .undefined
            else .ok (.adtVal 0 (.tuple [v]), m)
          | none =>
            if !tryPayloadValidV2 m err e then .error .undefined
            else .ok (.adtVal 1 (.tuple [e]), m)
      | _ => .error .unsupported
  | .optionOkOr ok err, [(.adtEnum _ ovs, .adtVal i p), (errArgTy, e)] =>
    if !adtOptionShapeV2 ok ovs || !MirTy.beq err errArgTy then
      .error .unsupported
    else if tyHasDynV2 ok || tyHasDynV2 err then
      .error .unsupported
    else
      match dstTy with
      | .adtEnum _ rvs =>
        if !adtResultShapeV2 ok err rvs then
          .error .unsupported
        else
          match i, p with
          | 1, .tuple [v] =>
            if !tryPayloadValidV2 m ok v then .error .undefined
            else .ok (.adtVal 0 (.tuple [v]), m)
          | 0, .tuple [] =>
            if !tryPayloadValidV2 m err e then .error .undefined
            else .ok (.adtVal 1 (.tuple [e]), m)
          | _, _ => .error .undefined
      | _ => .error .unsupported
  -- Lossless primitive integer widening `From<src> for dst` (`core::convert::num`).
  | .intFromInt sw ss dw ds, [(.int aw asg, .scalar sv)] =>
    if !IntWidth.beq sw aw || !(ss == asg) || !MirTy.beq dstTy (.int dw ds) then
      .error .unsupported
    else if !checkVal (.scalar sv) (.int sw ss) then
      .error .undefined
    else
      match evalIntToIntCast (.scalar sv) (.int dw ds) with
      | .error k => .error k
      | .ok res => .ok (res, m)
  -- `From<bool> for dst` (`core::convert::num`): `false => 0`, `true => 1`.
  | .intFromBool dw ds, [(.bool, .bool b)] =>
    if !MirTy.beq dstTy (.int dw ds) then
      .error .unsupported
    else
      match evalIntToIntCast (.bool b) (.int dw ds) with
      | .error k => .error k
      | .ok res => .ok (res, m)
  -- `f32`/`f64::abs`: clear IEEE 754 sign bit.
  | .floatAbs w, [(.float aw, .scalar sv)] =>
    if !FloatWidth.beq w aw || !MirTy.beq dstTy (.float w) ||
        !(IntWidth.beq sv.width w.bitsWidth && !sv.signed && ScalarVal.wf sv) then
      .error .unsupported
    else
      let sign := floatSignBitNat w
      let raw := sv.bits.toNat
      let mag := if Nat.blt raw sign then raw else raw - sign
      .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 mag⟩, m)
  -- `f32`/`f64::to_bits`: raw IEEE 754 unsigned bit pattern.
  | .floatToBits w, [(.float aw, .scalar sv)] =>
    if !FloatWidth.beq w aw || !MirTy.beq dstTy (.int w.bitsWidth false) ||
        !(IntWidth.beq sv.width w.bitsWidth && !sv.signed && ScalarVal.wf sv) then
      .error .unsupported
    else
      .ok (.scalar ⟨w.bitsWidth, false, sv.bits⟩, m)
  -- `f32`/`f64::from_bits`: construct float from raw IEEE 754 unsigned bit pattern.
  | .floatFromBits w, [(.int aw asg, .scalar sv)] =>
    if !IntWidth.beq w.bitsWidth aw || asg || !MirTy.beq dstTy (.float w) ||
        !(IntWidth.beq sv.width w.bitsWidth && !sv.signed && ScalarVal.wf sv) then
      .error .unsupported
    else
      .ok (.scalar ⟨w.bitsWidth, false, sv.bits⟩, m)
  -- `f32`/`f64::{min, max}`: IEEE 754 `minNum` / `maxNum`.
  | .floatMin w, [(.float lw, .scalar lsv), (.float rw, .scalar rsv)] =>
    if !FloatWidth.beq w lw || !FloatWidth.beq w rw || !MirTy.beq dstTy (.float w) ||
        !(IntWidth.beq lsv.width w.bitsWidth && !lsv.signed && ScalarVal.wf lsv &&
          IntWidth.beq rsv.width w.bitsWidth && !rsv.signed && ScalarVal.wf rsv) then
      .error .unsupported
    else
      let bits := floatMinMaxBits false w lsv.bits.toNat rsv.bits.toNat
      .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 bits⟩, m)
  | .floatMax w, [(.float lw, .scalar lsv), (.float rw, .scalar rsv)] =>
    if !FloatWidth.beq w lw || !FloatWidth.beq w rw || !MirTy.beq dstTy (.float w) ||
        !(IntWidth.beq lsv.width w.bitsWidth && !lsv.signed && ScalarVal.wf lsv &&
          IntWidth.beq rsv.width w.bitsWidth && !rsv.signed && ScalarVal.wf rsv) then
      .error .unsupported
    else
      let bits := floatMinMaxBits true w lsv.bits.toNat rsv.bits.toNat
      .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 bits⟩, m)
  -- `f32`/`f64::{next_down, next_up}`: exact IEEE 754 `nextDown` / `nextUp`.
  | .floatNextDown w, [(.float aw, .scalar sv)] =>
    if !FloatWidth.beq w aw || !MirTy.beq dstTy (.float w) ||
        !(IntWidth.beq sv.width w.bitsWidth && !sv.signed && ScalarVal.wf sv) then
      .error .unsupported
    else
      let bits := floatNextDownBits w sv.bits.toNat
      .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 bits⟩, m)
  | .floatNextUp w, [(.float aw, .scalar sv)] =>
    if !FloatWidth.beq w aw || !MirTy.beq dstTy (.float w) ||
        !(IntWidth.beq sv.width w.bitsWidth && !sv.signed && ScalarVal.wf sv) then
      .error .unsupported
    else
      let bits := floatNextUpBits w sv.bits.toNat
      .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 bits⟩, m)
  -- `f32`/`f64::copysign`: exact IEEE 754 bitwise `copySign`.
  | .floatCopysign w, [(.float lw, .scalar lsv), (.float rw, .scalar rsv)] =>
    if !FloatWidth.beq w lw || !FloatWidth.beq w rw || !MirTy.beq dstTy (.float w) ||
        !(IntWidth.beq lsv.width w.bitsWidth && !lsv.signed && ScalarVal.wf lsv &&
          IntWidth.beq rsv.width w.bitsWidth && !rsv.signed && ScalarVal.wf rsv) then
      .error .unsupported
    else
      let bits := floatCopysignBits w lsv.bits.toNat rsv.bits.toNat
      .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 bits⟩, m)
  -- `FromResidual<Result<Infallible, err>>` for `Result<ok, err>`
  -- (`library/core/src/result.rs:2192-2196`): "Err(e) => Err(From::from(e))",
  -- where `From` is the identity because both error types are `err`.
  | .fromResidualResult ok err, [(resTy, .adtVal 1 (.tuple [e]))] =>
    if !adtResultResidualV2 err resTy then
      .error .unsupported
    else
      match dstTy with
      | .adtEnum _ vs =>
        if !adtResultShapeV2 ok err vs then
          .error .unsupported
        else if !tryPayloadValidV2 m err e then
          .error .undefined
        else
          .ok (.adtVal 1 (.tuple [e]), m)
      | _ => .error .unsupported
  -- `FromResidual<Option<Infallible>>` for `Option<inner>`
  -- (`library/core/src/option.rs:2793-2797`): "None => None".
  | .fromResidualOption inner, [(resTy, .adtVal 0 (.tuple []))] =>
    if !adtOptionResidualV2 resTy then
      .error .unsupported
    else
      match dstTy with
      | .option dInner =>
        if MirTy.beq dInner inner then .ok (.optionVal none, m)
        else .error .unsupported
      | .adtEnum _ vs =>
        if adtOptionShapeV2 inner vs then .ok (.adtVal 0 (.tuple []), m)
        else .error .unsupported
      | _ => .error .unsupported
  | .defaultVal (.int w s), [] =>
    if !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      .ok (.scalar ⟨w, s, BitVec.ofNat 128 0⟩, m)
  | .defaultVal .bool, [] =>
    if !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      .ok (.bool false, m)
  | .refIntPartialEq w s isNe,
      [(.ref .shared (.ref .shared (.int lw ls)), .ptr p1),
       (.ref .shared (.ref .shared (.int rw rs)), .ptr p2)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) ||
        !(s == rs) || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadRefIntV2 m w s p1, loadRefIntV2 m w s p2 with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok v1, .ok v2 =>
        match evalBinOp (if isNe then .ne else .eq) v1 v2 with
        | .error k => .error k
        | .ok res => .ok (res, m)
  | .refIntOrdCmp w s,
      [(.ref .shared (.int lw ls), .ptr p1),
       (.ref .shared (.int rw rs), .ptr p2)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) ||
        !(s == rs) || !MirTy.beq dstTy .ordering then
      .error .unsupported
    else
      match loadIntRefV2 m w s p1, loadIntRefV2 m w s p2 with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok v1, .ok v2 =>
        match evalBinOp .cmp v1 v2 with
        | .error k => .error k
        | .ok res => .ok (res, m)
  | .unitPartialEq isNe,
      [(.ref m1 .unit, .ptr p1), (.ref m2 .unit, .ptr p2)] =>
    if !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match refValidInMem m m1 .unit (.ptr p1),
          refValidInMem m m2 .unit (.ptr p2) with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok (), .ok () => .ok (.bool (!isNe), m)
  | .scalarClone ty, [(.ref .shared pt, .ptr p)] =>
    if !isArrayEqElemSupported ty || !MirTy.beq ty pt || !MirTy.beq dstTy ty then
      .error .unsupported
    else
      match refValidInMem m .shared ty (.ptr p) with
      | .error k => .error k
      | .ok () =>
        if MirTy.beq ty .unit then
          .ok (.unit, m)
        else
          match p.allocId with
          | none => .error .undefined
          | some aid =>
            match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
            | .error k => .error k
            | .ok (some v) => .ok (v, m)
            | .ok none => .error .undefined
  | .refClone ty, [(.ref .shared pt, .ptr p)] =>
    let refTy := MirTy.ref .shared ty
    if !MirTy.beq refTy pt || !MirTy.beq dstTy refTy then
      .error .unsupported
    else
      match refValidInMem m .shared refTy (.ptr p) with
      | .error k => .error k
      | .ok () =>
        match p.allocId with
        | none => .error .undefined
        | some aid =>
          match loadIndirectV2 m refTy ⟨aid, p.offsetBytes.toNat⟩ with
          | .error k => .error k
          | .ok (some v) => .ok (v, m)
          | .ok none => .error .undefined
  | .ptrWriteUnaligned ty, [(.rawPtr argMut argPt, .ptr p), (valTy, v)] =>
    if !Mutability.beq argMut .mut || !MirTy.beq ty argPt ||
        !MirTy.beq ty valTy || !MirTy.beq dstTy .unit || isUnsizedTy ty ||
        !isSupportedV2PointeeTy ty || !IntWidth.beq p.width .isize ||
        !checkValV2 v ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match encodeValV2 profileV2TargetEndian ty v with
        | .error k => .error k
        | .ok bytes =>
          match p.allocId with
          | none =>
            if Nat.beq lay.size 0 && !Nat.beq p.offsetBytes.toNat 0 then
              .ok (.unit, m)
            else
              .error .undefined
          | some aid =>
            if Nat.beq lay.size 0 then
              match findAllocation aid m.allocations with
              | none => .error .unsupported
              | some a =>
                if !Nat.ble p.offsetBytes.toNat a.bytes.length then
                  .error .unsupported
                else
                  match writeBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 bytes with
                  | .error k => .error k
                  | .ok m' => .ok (.unit, m')
            else
              match writeBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 bytes with
              | .error k => .error k
              | .ok m' => .ok (.unit, m')
  | .ptrCopyNonoverlapping srcMut elem,
      [(.rawPtr sMut sPt, .ptr srcPtr), (.rawPtr dMut dPt, .ptr dstPtr),
       (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq srcMut sMut || !Mutability.beq dMut .mut ||
        !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
        !MirTy.beq dstTy .unit || countSv.signed || !countSv.wf ||
        !IntWidth.beq countSv.width .isize then
      .error .unsupported
    else
      execPtrCopyNonoverlapping m elem srcPtr dstPtr
        (truncateBits .isize countSv.bits).toNat
  | .ptrCopyFromNonoverlapping elem,
      [(.rawPtr dMut dPt, .ptr dstPtr), (.rawPtr sMut sPt, .ptr srcPtr),
       (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq dMut .mut || !Mutability.beq sMut .shared ||
        !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
        !MirTy.beq dstTy .unit || countSv.signed || !countSv.wf ||
        !IntWidth.beq countSv.width .isize then
      .error .unsupported
    else
      execPtrCopyNonoverlapping m elem srcPtr dstPtr
        (truncateBits .isize countSv.bits).toNat
  | .ptrWrite ty, [(.rawPtr argMut argPt, .ptr p), (valTy, v)] =>
    if !Mutability.beq argMut .mut || !MirTy.beq ty argPt ||
        !MirTy.beq ty valTy || !MirTy.beq dstTy .unit || isUnsizedTy ty ||
        !isSupportedV2PointeeTy ty || !IntWidth.beq p.width .isize ||
        !checkValV2 v ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match encodeValV2 profileV2TargetEndian ty v with
        | .error k => .error k
        | .ok writeBs =>
          if Nat.beq lay.size 0 then
            match checkZeroByteCopyPtr m true lay.alignLog2 p with
            | .error k => .error k
            | .ok () => .ok (.unit, m)
          else
            match p.allocId with
            | none => .error .undefined
            | some aid =>
              match writeBytes m ⟨aid, p.offsetBytes.toNat⟩ lay.alignLog2 writeBs with
              | .error k => .error k
              | .ok m' => .ok (.unit, m')
  | .ptrCopy srcMut elem,
      [(.rawPtr sMut sPt, .ptr srcPtr), (.rawPtr dMut dPt, .ptr dstPtr),
       (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq srcMut sMut || !Mutability.beq dMut .mut ||
        !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
        !MirTy.beq dstTy .unit || countSv.signed || !countSv.wf ||
        !IntWidth.beq countSv.width .isize then
      .error .unsupported
    else
      execPtrCopy m elem srcPtr dstPtr
        (truncateBits .isize countSv.bits).toNat
  | .ptrCopyFrom elem,
      [(.rawPtr dMut dPt, .ptr dstPtr), (.rawPtr sMut sPt, .ptr srcPtr),
       (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq dMut .mut || !Mutability.beq sMut .shared ||
        !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
        !MirTy.beq dstTy .unit || countSv.signed || !countSv.wf ||
        !IntWidth.beq countSv.width .isize then
      .error .unsupported
    else
      execPtrCopy m elem srcPtr dstPtr
        (truncateBits .isize countSv.bits).toNat
  | .ptrSwap ty,
      [(.rawPtr xMut xPt, .ptr xPtr), (.rawPtr yMut yPt, .ptr yPtr)] =>
    if !Mutability.beq xMut .mut || !Mutability.beq yMut .mut ||
        !MirTy.beq ty xPt || !MirTy.beq ty yPt ||
        !MirTy.beq dstTy .unit then
      .error .unsupported
    else
      execPtrSwap m ty xPtr yPtr
  | .unsafeCellNew inner, [(argTy, v)] =>
    if !MirTy.beq inner argTy || !MirTy.beq dstTy (.unsafeCell inner) then
      .error .unsupported
    else
      .ok (v, m)
  | .unsafeCellIntoInner inner, [(.unsafeCell argInner, v)] =>
    if !MirTy.beq inner argInner || !MirTy.beq dstTy inner then
      .error .unsupported
    else
      .ok (v, m)
  | .unsafeCellGet inner, [(.ref .shared (.unsafeCell argInner), .ptr p)] =>
    if !MirTy.beq inner argInner || !MirTy.beq dstTy (.rawPtr .mut inner) then
      .error .unsupported
    else
      match refValidInMem m .shared (.unsafeCell inner) (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p, m)
  | .unsafeCellRawGet inner, [(.rawPtr .shared (.unsafeCell argInner), .ptr p)] =>
    if !MirTy.beq inner argInner || !MirTy.beq dstTy (.rawPtr .mut inner) then
      .error .unsupported
    else
      .ok (.ptr p, m)
  | .unsafeCellGetMut inner, [(.ref .mut (.unsafeCell argInner), .ptr p)] =>
    if !MirTy.beq inner argInner || !MirTy.beq dstTy (.ref .mut inner) then
      .error .unsupported
    else
      match refValidInMem m .mut inner (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p, m)
  | .atomicNew inner, [(argTy, v)] =>
    if !isAtomicElemTyV2 inner || !MirTy.beq inner argTy ||
        !MirTy.beq dstTy (.atomic inner) then
      .error .unsupported
    else
      .ok (v, m)
  | .atomicIntoInner inner, [(.atomic argInner, v)] =>
    if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
        !MirTy.beq dstTy inner then
      .error .unsupported
    else
      .ok (v, m)
  | .atomicAsPtr inner, [(.ref .shared (.atomic argInner), .ptr p)] =>
    if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
        !MirTy.beq dstTy (.rawPtr .mut inner) then
      .error .unsupported
    else
      match refValidInMem m .shared (.atomic inner) (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p, m)
  | .atomicGetMut inner, [(.ref .mut (.atomic argInner), .ptr p)] =>
    if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
        !MirTy.beq dstTy (.ref .mut inner) then
      .error .unsupported
    else
      match refValidInMem m .mut inner (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p, m)
  | .spinLoop, [] =>
    if !MirTy.beq dstTy .unit then .error .unsupported else .ok (.unit, m)
  | .resultIsOk okTy errTy, [(.ref reqMut (.adtEnum l vs), .ptr p)] =>
    if !adtResultShapeV2 okTy errTy vs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p with
      | .error k => .error k
      | .ok i => .ok (.bool (Nat.beq i 0), m)
  | .resultIsErr okTy errTy, [(.ref reqMut (.adtEnum l vs), .ptr p)] =>
    if !adtResultShapeV2 okTy errTy vs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p with
      | .error k => .error k
      | .ok i => .ok (.bool (Nat.beq i 1), m)
  | _, _ => .error .unsupported

/-- Decode `core::sync::atomic::Ordering` enum value (`[0, 1, 2, 3, 4]`). -/
noncomputable def decodeAtomicOrdV2 : Val → Except FaultKind AtomicOrdering
  | .enumVal ety idx =>
    if !enumAdmitted ety || !natListBeq ety.discriminants [0, 1, 2, 3, 4] then
      .error .unsupported
    else
      match idx with
      | 0 => .ok .relaxed
      | 1 => .ok .release
      | 2 => .ok .acquire
      | 3 => .ok .acqRel
      | 4 => .ok .seqCst
      | _ => .error .undefined
  | _ => .error .unsupported

/-- Compare two `Atomic<T>` values (`bool`, `int`, or `rawPtr`) bitwise. -/
noncomputable def atomicValsEqual : Val → Val → Option Bool
  | .bool b1, .bool b2 => some (b1 == b2)
  | .scalar s1, .scalar s2 =>
    if IntWidth.beq s1.width s2.width && (s1.signed == s2.signed) then
      some (truncateBits s1.width s1.bits == truncateBits s2.width s2.bits)
    else
      none
  | .ptr p1, .ptr p2 =>
    let allocEq := match p1.allocId, p2.allocId with
      | none, none => true
      | some a1, some a2 => Nat.beq a1 a2
      | _, _ => false
    some (allocEq && p1.offsetBytes == p2.offsetBytes &&
      IntWidth.beq p1.width p2.width)
  | _, _ => none

/-- Primitive integer atomic RMW operation
(`fetch_{add,sub,and,or,xor,max,min}`). -/
inductive AtomicRmwBinOp where
  | add | sub | bitAnd | bitOr | bitXor | max | min

/-- Compute the updated integer scalar for an atomic fetch-RMW operation. -/
noncomputable def evalAtomicRmwIntVal (op : AtomicRmwBinOp) (w : IntWidth)
    (s : Bool) (cur rhs : ScalarVal) : Except FaultKind ScalarVal :=
  match op with
  | .add =>
    match truncateScalar w s (decodeScalar cur + decodeScalar rhs) with
    | .error k => .error k
    | .ok (sv, _) => .ok sv
  | .sub =>
    match truncateScalar w s (decodeScalar cur - decodeScalar rhs) with
    | .error k => .error k
    | .ok (sv, _) => .ok sv
  | .bitAnd => .ok ⟨w, s, truncateBits w (bvAnd cur.bits rhs.bits)⟩
  | .bitOr => .ok ⟨w, s, truncateBits w (bvOr cur.bits rhs.bits)⟩
  | .bitXor => .ok ⟨w, s, truncateBits w (bvXor cur.bits rhs.bits)⟩
  | .max =>
    .ok (if decide (decodeScalar cur < decodeScalar rhs) then rhs else cur)
  | .min =>
    .ok (if decide (decodeScalar rhs < decodeScalar cur) then rhs else cur)

/-- Execute a `CoreContracts` operation returning `CoreCallOutcome`, so the
safe unconditional panics of `sliceIndexRange`, `sliceIndexRangeFrom`,
`sliceSplitAt`, `optionUnwrap` on `None`, and primitive integer `cmpClamp` when
`min > max` return `.panicked`, while structural and UB errors return `.fault`.
Every other operation lifts `execCoreContractOpInfallible` via
`CoreCallOutcome.ofExcept`.

- `Option::unwrap` follows `library/core/src/option.rs:1010-1015,2251-2253`
  (`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  `match self { Some(val) => val, None => unwrap_failed() }`
- `<int as Ord>::clamp` follows `library/core/src/cmp.rs:2016-2031,2080`
  (same pin):
  `const_assert!(min <= max, ...); if self < min { min } else if self > max { max } else { self }` -/
noncomputable def execCoreContractOpOutcome (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args with
  | .sliceIndexRange reqMut elem,
      [(.ref inMut (.slice inElem), .slicePtr p len),
       (.range (.int .isize false), .range startOff endOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execSliceSubsliceOutcome m reqMut inMut elem p len startOff.toNat
          endOff.toNat
    | _ => .fault .unsupported
  | .sliceIndexRange reqMut elem,
      [(.ref inMut (.array inElem len), .ptr p),
       (.range (.int .isize false), .range startOff endOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execArraySubsliceOutcome m reqMut inMut elem len p startOff.toNat
          endOff.toNat
    | _ => .fault .unsupported
  | .sliceIndexRangeFrom reqMut elem,
      [(.ref inMut (.slice inElem), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execSliceSubsliceOutcome m reqMut inMut elem p len startOff.toNat
          len.toNat
    | _ => .fault .unsupported
  | .sliceIndexRangeFrom reqMut elem,
      [(.ref inMut (.array inElem len), .ptr p),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execArraySubsliceOutcome m reqMut inMut elem len p startOff.toNat len
    | _ => .fault .unsupported
  | .sliceSplitAt reqMut elem, args =>
    execSliceSplitAtCall m reqMut elem args dstTy
  | .optionUnwrap inner, [(.option inInner, .optionVal optV)] =>
    if !MirTy.beq inner inInner || !MirTy.beq inner dstTy then
      .fault .unsupported
    else
      match optV with
      | some v =>
        if !refsValidInMem m inner v then
          .fault .undefined
        else
          .ok v m
      | none => .panicked
  | .optionUnwrap (.nonZero w s), [(.adtEnum _ vs, .adtVal i p)] =>
    if !adtOptionShapeV2 (.nonZero w s) vs ||
        !MirTy.beq (.nonZero w s) dstTy then
      .fault .unsupported
    else
      match i, p with
      | 1, .tuple [v] =>
        if !checkValV2 v (.nonZero w s) then
          .fault .undefined
        else
          .ok v m
      | 0, .tuple [] => .panicked
      | _, _ => .fault .undefined
  | .cmpClamp w s,
      [(.int vw vs, .scalar vSv),
       (.int loW loS, .scalar loSv),
       (.int hiW hiS, .scalar hiSv)] =>
    if !IntWidth.beq w vw || !IntWidth.beq w loW || !IntWidth.beq w hiW ||
        !(s == vs) || !(s == loS) || !(s == hiS) ||
        !MirTy.beq dstTy (.int w s) then
      .fault .unsupported
    else if decide (decodeScalar hiSv < decodeScalar loSv) then
      .panicked
    else if decide (decodeScalar vSv < decodeScalar loSv) then
      .ok (.scalar loSv) m
    else if decide (decodeScalar hiSv < decodeScalar vSv) then
      .ok (.scalar hiSv) m
    else
      .ok (.scalar vSv) m
  | .floatClamp w,
      [(.float vw, .scalar vSv), (.float loW, .scalar loSv), (.float hiW, .scalar hiSv)] =>
    if !FloatWidth.beq w vw || !FloatWidth.beq w loW || !FloatWidth.beq w hiW ||
        !MirTy.beq dstTy (.float w) ||
        !(IntWidth.beq vSv.width w.bitsWidth && !vSv.signed && ScalarVal.wf vSv &&
          IntWidth.beq loSv.width w.bitsWidth && !loSv.signed && ScalarVal.wf loSv &&
          IntWidth.beq hiSv.width w.bitsWidth && !hiSv.signed && ScalarVal.wf hiSv) then
      .fault .unsupported
    else
      match floatPartialCompare w loSv.bits.toNat hiSv.bits.toNat with
      | some .less | some .equal =>
        let clampedLo :=
          match floatPartialCompare w vSv.bits.toNat loSv.bits.toNat with
          | some .less => loSv
          | _ => vSv
        let clamped :=
          match floatPartialCompare w clampedLo.bits.toNat hiSv.bits.toNat with
          | some .greater => hiSv
          | _ => clampedLo
        .ok (.scalar clamped) m
      | _ => .panicked
  | .sliceIndexRange _ _, _ | .sliceIndexRangeFrom _ _, _
  | .optionUnwrap _, _ | .cmpClamp _ _, _ | .floatClamp _, _ =>
    .fault .unsupported
  | _, _ =>
    CoreCallOutcome.ofExcept (execCoreContractOpInfallible m op args dstTy)

/-- Resolve `(byteSize, alignBytes)` for
`core::mem::size_of_val<T: ?Sized>(val: &T)` and
`core::mem::align_of_val<T: ?Sized>(val: &T)` against memory `m` and vtable
descriptors `vtables` when `tyHasDynV2 ty` holds (`.dynTrait` or a slice/sized
type containing `dynTrait`). Requires a shared `.ref .shared` argument matching
the `core::mem` signatures and refuses forged, dangling, invalid, or
trait-mismatched `&dyn Trait` arguments with `.error .undefined`. -/
noncomputable def sizeAndAlignOfValWithVTables (vtables : List VTableDesc)
    (m : MemoryState) (ty : MirTy) (args : List (MirTy × Val)) :
    Except FaultKind (Nat × Nat) :=
  match args with
  | [(.ref .shared argPt, argVal)] =>
    if !MirTy.beq argPt ty then
      .error .unsupported
    else
      match ty, argVal with
      | .dynTrait tid, .dynPtr p vtId =>
        match refValidInMemWithVTables vtables m .shared (.dynTrait tid)
            (.dynPtr p vtId) with
        | .error k => .error k
        | .ok () =>
          match getElem? vtables vtId with
          | none => .error .undefined
          | some vt =>
            if !Nat.beq vt.traitId tid then
              .error .undefined
            else
              match layoutOfTyV2 vt.concreteTy with
              | none => .error .undefined
              | some lay =>
                if !Nat.beq lay.size vt.size ||
                    !Nat.beq lay.alignLog2 vt.alignLog2 then
                  .error .undefined
                else
                  .ok (vt.size, Nat.pow 2 vt.alignLog2)
      | .slice elem, .slicePtr p len =>
        match refValidInMemWithVTables vtables m .shared (.slice elem)
            (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          match layoutOfTyV2 elem with
          | none => .error .unsupported
          | some lay => .ok (len.toNat * lay.size, Nat.pow 2 lay.alignLog2)
      | _, .ptr p =>
        if isUnsizedTy ty then
          .error .unsupported
        else
          match refValidInMemWithVTables vtables m .shared ty (.ptr p) with
          | .error k => .error k
          | .ok () =>
            match layoutOfTyV2 ty with
            | none => .error .unsupported
            | some lay => .ok (lay.size, Nat.pow 2 lay.alignLog2)
      | _, _ => .error .unsupported
  | _ => .error .unsupported

/-- Vtable-aware Profile v2 `CoreContracts` execution delegating
`.memSizeOfVal`, `.memAlignOfVal`, `.optionUnwrap`, and `.tryBranchOption`
(failing closed when `tyHasDynV2` holds) against `vtables`, and reducing
directly to `execCoreContractOpOutcome` on every other `CoreCallOp`. -/
noncomputable def execCoreContractOpWithVTablesOutcome
    (vtables : List VTableDesc) (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op with
  | .memSizeOfVal ty =>
    if !MirTy.beq dstTy (.int .isize false) then
      .fault .unsupported
    else
      match sizeAndAlignOfValWithVTables vtables m ty args with
      | .error k => .fault k
      | .ok (sz, _) =>
        if !Nat.blt sz isizeMaxBytes then
          .fault .unsupported
        else
          .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 sz)⟩) m
  | .memAlignOfVal ty =>
    if !MirTy.beq dstTy (.int .isize false) then
      .fault .unsupported
    else
      match sizeAndAlignOfValWithVTables vtables m ty args with
      | .error k => .fault k
      | .ok (_, al) =>
        if !Nat.blt al isizeMaxBytes then
          .fault .unsupported
        else
          .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 al)⟩) m
  | .optionUnwrap inner =>
    if !tyHasDynV2 inner then
      execCoreContractOpOutcome m (.optionUnwrap inner) args dstTy
    else
      match args with
      | [(.option inInner, .optionVal optV)] =>
        if !MirTy.beq inner inInner || !MirTy.beq inner dstTy then
          .fault .unsupported
        else
          match optV with
          | some v =>
            if !refsValidInMemWithVTables vtables m inner v then
              .fault .undefined
            else
              .ok v m
          | none => .panicked
      | _ => .fault .unsupported
  | .tryBranchOption inner =>
    if !tyHasDynV2 inner then
      execCoreContractOpOutcome m (.tryBranchOption inner) args dstTy
    else
      .fault .unsupported
  | .tryBranchResult ok err =>
    if !tyHasDynV2 ok && !tyHasDynV2 err then
      execCoreContractOpOutcome m (.tryBranchResult ok err) args dstTy
    else
      .fault .unsupported
  | .fromResidualResult ok err =>
    if !tyHasDynV2 ok && !tyHasDynV2 err then
      execCoreContractOpOutcome m (.fromResidualResult ok err) args dstTy
    else
      .fault .unsupported
  | _ => execCoreContractOpOutcome m op args dstTy

/-- Whether `ty` is a well-formed `Result<(), E>` payload enum whose `Ok`
variant carries `()`, whose `Err` variant carries a 1-aligned zero-sized struct
(`core::fmt::Error`, size 0, alignment 1, zero fields), and whose discriminants
are `[0, 1]`. -/
noncomputable def isFmtResultTyV2 : MirTy → Bool
  | .adtEnum l vs =>
    match vs with
    | [.struct_ _ [.unit], .struct_ _ [.struct_ errL []]] =>
      adtEnumHeadWfV2 l 2 &&
        adtVariantsWfV2 l 0 vs &&
        natListBeq l.discriminants [0, 1] &&
        Nat.beq errL.size 0 &&
        Nat.beq errL.alignLog2 0 &&
        errL.fieldOffsets.isEmpty
    | _ => false
  | _ => false

/-- Validate the evaluated `(&mut Formatter, &str)` arguments and
`Result<(), core::fmt::Error>` destination type of `CoreCallOp.fmtWriteStr`
(`core::fmt::Formatter::write_str`, `library/core/src/fmt/mod.rs:2098-2100`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).

Invalid `&mut Formatter` or `&str` references (null, provenance-free, dead,
out-of-bounds, immutable `&mut Formatter`, or uninitialized `&str` bytes) fault
`.undefined`. Non-UTF-8 `&str` bytes or signature mismatches fail closed with
`.unsupported` (matching `validatePanicAbortArgs`). -/
noncomputable def validateFmtWriteStrArgs (m : MemoryState)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Except FaultKind Unit :=
  match args with
  | [(.ref .mut .fmtFormatter, .ptr fmtP),
     (.ref .shared .str, .slicePtr strP strLen)] =>
    if !IntWidth.beq fmtP.width .isize ||
        !IntWidth.beq strP.width .isize ||
        !isFmtResultTyV2 dstTy then
      .error .unsupported
    else
      match refValidInMem m .mut .fmtFormatter (.ptr fmtP) with
      | .error k => .error k
      | .ok () =>
        match refValidInMem m .shared .str (.slicePtr strP strLen) with
        | .error k => .error k
        | .ok () =>
          if !strSliceUtf8InMem m strP strLen then
            .error .unsupported
          else
            .ok ()
  | _ => .error .unsupported

/-- Execute `CoreCallOp.fmtWriteStr` (`core::fmt::Formatter::write_str`) at
demonic choice `c : Choice` (`ValidChoiceV2`):
- `c = 0`: `Ok(())` (`.adtVal 0 (.tuple [.unit])`)
- `c = 1`: `Err(core::fmt::Error)` (`.adtVal 1 (.tuple [.tuple []])`)
- `c = 2`: `.panicked` (modeling a panic inside the underlying
  `<dyn core::fmt::Write>::write_str` implementation, dispatched via
  `evalCorePanicAbort`)
Any other choice fails closed with `.fault .unsupported`. -/
noncomputable def execFmtWriteStrOutcome (m : MemoryState)
    (args : List (MirTy × Val)) (dstTy : MirTy) (c : Choice) :
    CoreCallOutcome :=
  match validateFmtWriteStrArgs m args dstTy with
  | .error k => .fault k
  | .ok () =>
    if Nat.beq c 0 then
      .ok (.adtVal 0 (.tuple [.unit])) m
    else if Nat.beq c 1 then
      .ok (.adtVal 1 (.tuple [.tuple []])) m
    else if Nat.beq c 2 then
      .panicked
    else
      .fault .unsupported

/-- Recognizer for an authenticated synthetic `core::fmt::{DebugStruct,
DebugTuple, DebugList, DebugSet, DebugMap}` ZST builder struct
(`size = 0`, `align = 1`, `fields = []`). -/
noncomputable def isFmtBuilderTyV2 : MirTy → Bool
  | .struct_ lay fields =>
    fields.isEmpty && Nat.beq lay.size 0 && Nat.beq lay.alignLog2 0
  | _ => false

/-- Validate a single evaluated argument of a `core::fmt::Debug` formatting
helper (`&mut Formatter`, `&mut DebugBuilder`, `&str` with UTF-8, `&dyn Debug`,
or `&T`). Invalid pointers/references fault `.undefined`; invalid UTF-8 or
unsupported argument shapes fail closed with `.unsupported`. -/
noncomputable def validateFmtArgV2 (vtables : List VTableDesc) (m : MemoryState) :
    (MirTy × Val) → Except FaultKind Unit
  | (.ref .mut .fmtFormatter, .ptr fmtP) =>
    if !IntWidth.beq fmtP.width .isize then
      .error .unsupported
    else
      refValidInMem m .mut .fmtFormatter (.ptr fmtP)
  | (.ref .mut pt, .ptr p) =>
    if !isFmtBuilderTyV2 pt || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      refValidInMem m .mut pt (.ptr p)
  | (.ref .shared .str, .slicePtr strP strLen) =>
    if !IntWidth.beq strP.width .isize then
      .error .unsupported
    else
      match refValidInMem m .shared .str (.slicePtr strP strLen) with
      | .error k => .error k
      | .ok () =>
        if !strSliceUtf8InMem m strP strLen then
          .error .unsupported
        else
          .ok ()
  | (.ref .shared (.dynTrait tid), .dynPtr p vtId) =>
    if !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      refValidInMemWithVTables vtables m .shared (.dynTrait tid) (.dynPtr p vtId)
  | (.ref .shared pt, v) =>
    if !checkValV2 v (.ref .shared pt) then
      .error .unsupported
    else
      refValidInMemWithVTables vtables m .shared pt v
  | _ => .error .unsupported

/-- Validate every evaluated argument of a `core::fmt::Debug` helper. -/
noncomputable def validateFmtArgsV2 (vtables : List VTableDesc) (m : MemoryState) :
    List (MirTy × Val) → Except FaultKind Unit
  | [] => .ok ()
  | arg :: rest =>
    match validateFmtArgV2 vtables m arg with
    | .error k => .error k
    | .ok () => validateFmtArgsV2 vtables m rest

/-- Execute `CoreCallOp.fmtDebugCall` (`Formatter::debug_*_finish`,
`Debug*::finish*`, `<T as Debug>::fmt`) at demonic choice `c ∈ {0, 1, 2}`:
- `c = 0`: `Ok(())`
- `c = 1`: `Err(core::fmt::Error)`
- `c = 2`: `.panicked` -/
noncomputable def execFmtDebugCallOutcome (vtables : List VTableDesc)
    (m : MemoryState) (args : List (MirTy × Val)) (dstTy : MirTy)
    (c : Choice) : CoreCallOutcome :=
  if args.isEmpty || !isFmtResultTyV2 dstTy then
    .fault .unsupported
  else
    match validateFmtArgsV2 vtables m args with
    | .error k => .fault k
    | .ok () =>
      if Nat.beq c 0 then
        .ok (.adtVal 0 (.tuple [.unit])) m
      else if Nat.beq c 1 then
        .ok (.adtVal 1 (.tuple [.tuple []])) m
      else if Nat.beq c 2 then
        .panicked
      else
        .fault .unsupported

/-- Execute `CoreCallOp.fmtBuilderNew` (`Formatter::debug_{struct,tuple,list,
set,map}`) at demonic choice `c ∈ {0, 1, 2}`:
- `c = 0` or `c = 1`: returns the synthetic ZST builder value `.tuple []`
- `c = 2`: `.panicked` -/
noncomputable def execFmtBuilderNewOutcome (vtables : List VTableDesc)
    (m : MemoryState) (args : List (MirTy × Val)) (dstTy : MirTy)
    (c : Choice) : CoreCallOutcome :=
  if !isFmtBuilderTyV2 dstTy then
    .fault .unsupported
  else
    match args with
    | (.ref .mut .fmtFormatter, _) :: _ =>
      match validateFmtArgsV2 vtables m args with
      | .error k => .fault k
      | .ok () =>
        if Nat.beq c 0 || Nat.beq c 1 then
          .ok (.tuple []) m
        else if Nat.beq c 2 then
          .panicked
        else
          .fault .unsupported
    | _ => .fault .unsupported

/-- Execute `CoreCallOp.fmtBuilderStep` (`DebugStruct::field`, `DebugTuple::field`,
`DebugList::entry`, etc.) at demonic choice `c ∈ {0, 1, 2}`:
- `c = 0` or `c = 1`: returns the exact input `&mut DebugBuilder` pointer
- `c = 2`: `.panicked` -/
noncomputable def execFmtBuilderStepOutcome (vtables : List VTableDesc)
    (m : MemoryState) (args : List (MirTy × Val)) (dstTy : MirTy)
    (c : Choice) : CoreCallOutcome :=
  match args with
  | (.ref .mut bTy, .ptr selfP) :: _ =>
    if !isFmtBuilderTyV2 bTy || !MirTy.beq dstTy (.ref .mut bTy) then
      .fault .unsupported
    else
      match validateFmtArgsV2 vtables m args with
      | .error k => .fault k
      | .ok () =>
        if Nat.beq c 0 || Nat.beq c 1 then
          .ok (.ptr selfP) m
        else if Nat.beq c 2 then
          .panicked
        else
          .fault .unsupported
  | _ => .fault .unsupported

end Trusted.MirSemantics

end
