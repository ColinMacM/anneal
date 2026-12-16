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
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirSemantics.AllocContracts
public import Trusted.MirSemantics.Step.V1Core
public import Trusted.MirSemantics.Step.PlacesV2

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Small-Step Execution Cluster: `RvaluesV2` (`Trusted.MirSemantics.Step.RvaluesV2`)

Profile v2 operand, reference, cast, and rvalue evaluation rules.
-/

/-- Stage 1 of Profile v2 operand evaluation. -/
noncomputable def evalOperandToSlotV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) :
    Operand → Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)
  | .copy place => readPlaceV2 bodyLocals locals mem false place
  | .move place => readPlaceV2 bodyLocals locals mem true place
  | .constant c =>
    match c.lit with
    | .scalar _ =>
      match (match c.ty with
        | .nonZero _ _ | .float _ | .fnPtr _ => evalConstLitV2 c.ty c.lit
        | _ => evalConstLit c.ty c.lit) with
      | .ok v => .ok (c.ty, some v, locals, mem)
      | .error k => .error k
    | .zeroSized =>
      match c.ty with
      | .fnDef _ =>
        match evalConstLitV2 c.ty c.lit with
        | .ok v => .ok (c.ty, some v, locals, mem)
        | .error k => .error k
      | .struct_ l fs =>
        -- A zero-sized struct constant (`ConstValue::ZeroSized`) has no
        -- bytes; its value is decoded from the empty byte list.
        match decodeValV2 profileV2TargetEndian (.struct_ l fs) [] with
        | .ok (some v) => .ok (c.ty, some v, locals, mem)
        | .ok none => .error .undefined
        | .error k => .error k
      | .union_ l fs =>
        -- A zero-sized union constant (`ConstValue::ZeroSized`) has no bytes;
        -- its value is decoded from the empty byte list (`Val.bytes []`).
        match decodeValV2 profileV2TargetEndian (.union_ l fs) [] with
        | .ok (some v) => .ok (c.ty, some v, locals, mem)
        | .ok none => .error .undefined
        | .error k => .error k
      | .adtEnum l vs =>
        -- A zero-sized payload enum constant (`ConstValue::ZeroSized`) has no
        -- bytes; `decodeValV2` checks `layoutOfTyV2` (rejecting any non-ZST
        -- field) and decodes its single variant from the empty byte list.
        match decodeValV2 profileV2TargetEndian (.adtEnum l vs) [] with
        | .ok (some v) => .ok (c.ty, some v, locals, mem)
        | .ok none => .error .undefined
        | .error k => .error k
      | _ =>
        match evalConstLit c.ty c.lit with
        | .ok v => .ok (c.ty, some v, locals, mem)
        | .error k => .error k
    | .rodataBytes bytes =>
      let allocBytes := bytes.map rodataByteToAllocByte
      if !isSupportedV2DataTy c.ty &&
          !rodataAdtVariantDataOkV2 c.ty allocBytes then
        .error .unsupported
      else
        match decodeValV2 profileV2TargetEndian c.ty allocBytes with
        | .ok (some v) => .ok (c.ty, some v, locals, mem)
        | .ok none => .error .undefined
        | .error k => .error k
    | .rodataRef bytes alignLog2 offsetBytes sliceLen =>
      evalRodataRefConstV2 c.ty bytes alignLog2 offsetBytes sliceLen locals mem
    | .fnPtr _ =>
      match evalConstLitV2 c.ty c.lit with
      | .ok v => .ok (c.ty, some v, locals, mem)
      | .error k => .error k

/-- Stage 2 of Profile v2 operand evaluation for primitive values. -/
noncomputable def evalPrimitiveOperandV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (opnd : Operand) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  match evalOperandToSlotV2 bodyLocals locals mem opnd with
  | .error k => .error k
  | .ok (ty, optVal, locals1, mem1) =>
    if !isPrimitiveReadableTy ty then
      .error .unsupported
    else
      match optVal with
      | some v => .ok (v, locals1, mem1)
      | none => .error .undefined

/-- Evaluate a list of operands left-to-right in Profile v2, requiring each
operand to be initialized. -/
noncomputable def evalArgOperandsV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) :
    List Operand → Except FaultKind (List (MirTy × Val) × List LocalSlot × MemoryState)
  | [] => .ok ([], locals, mem)
  | opnd :: rest =>
    match evalOperandToSlotV2 bodyLocals locals mem opnd with
    | .error k => .error k
    | .ok (_, none, _, _) => .error .undefined
    | .ok (ty, some v, locals1, mem1) =>
      match evalArgOperandsV2 bodyLocals locals1 mem1 rest with
      | .error k => .error k
      | .ok (vs, locals2, mem2) => .ok ((ty, v) :: vs, locals2, mem2)

/-- Extract values only from an argument list when tuple-constructing. -/
noncomputable def argValues : List (MirTy × Val) → List Val
  | [] => []
  | (_, v) :: rest => v :: argValues rest

/-- Return `true` when `ty` is a `*const T` raw pointer type. -/
noncomputable def isConstRawPtrTy : MirTy → Bool
  | .rawPtr .shared _ => true
  | _ => false

/-- Check pointer-to-pointer cast compatibility in Profile v2 (preserving
provenance while disallowing forging references or unsized pointee/element
mismatches).

`CastKind::PtrToPtr` is the identity on the pointer value whenever source and
target have the same size
(`compiler/rustc_const_eval/src/interpret/cast.rs:197-200`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "// Handle casting any ptr to raw ptr (might be a wide ptr).
> if cast_to.size == src.layout.size {
>     // Thin or wide pointer that just has the ptr kind of target type
>     // changed.
>     return interp_ok(ImmTy::from_immediate(**src, cast_to));"

Profile v2 supports thin-to-thin casts, wide `[T]`-to-`[U]` casts across
admitted sized element types (preserving address, provenance, and raw element
count `len` verbatim without rescaling by element size, matching
`cast.rs:197-200`), and wide-to-thin casts from `*const/*mut [T]` to a sized
pointee `U` (dropping slice metadata and returning the thin pointer with the
same address and provenance, matching `cast.rs:201-207`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`; wide-to-thin relies on capture and
local-type admission for well-formed slice element types rather than inspecting
`T` inside `evalPtrToPtrCastV2`). Casting to an unsized target with mismatched
metadata or an unsized slice element on wide-to-wide casts fails closed with
`.unsupported`. Only raw-pointer sources are accepted, because MIR never
expresses a reference-to-raw conversion as a cast (see `CastKind.ptrToPtr`).

A `*const T` to `*mut T` cast also fails closed with `.unsupported`. Profile
v2 models no aliasing rules, and `allocateStack` makes every local's
allocation writable. In MIR that `rustc` accepts, the cast is the only way a
v2 body can obtain a writable pointer into a local it may not mutate
(`&raw const x as *mut T` with `x` not `mut`). The Rust Reference makes
writing through such a pointer undefined behavior
(`src/behavior-considered-undefined.md:50-57`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`):

> "* Mutating immutable bytes.
>   ...
>   The bytes owned by an immutable binding or immutable `static` are
>   immutable, unless those bytes are part of an [`UnsafeCell<U>`]."

The borrow checker rejects `&raw mut x` unless `x` is `mut`, and `&raw mut *p`
for `p : *const T`; Profile v2 has no `UnsafeCell`; and `writePlaceV2`
refuses stores through `*const T`. Refusing this cast removes that route. -/
noncomputable def evalPtrToPtrCastV2 (srcTy : MirTy) (srcVal : Val)
    (castTy : MirTy) : Except FaultKind Val :=
  match castTy with
  | .rawPtr castMut castPt =>
    if isConstRawPtrTy srcTy && Mutability.beq castMut .mut then
      .error .unsupported
    else
      match srcTy, srcVal with
      | .rawPtr _ srcPt, .ptr p =>
        if isUnsizedTy srcPt || isUnsizedTy castPt then
          .error .unsupported
        else
          .ok (.ptr p)
      | .rawPtr _ (.slice srcElem), .slicePtr p len =>
        match castPt with
        | .slice castElem =>
          if isUnsizedTy srcElem || isUnsizedTy castElem then
            .error .unsupported
          else
            .ok (.slicePtr p len)
        | .str =>
          if isUnsizedTy srcElem then
            .error .unsupported
          else
            .ok (.slicePtr p len)
        | _ =>
          if isUnsizedTy castPt then
            .error .unsupported
          else
            .ok (.ptr p)
      | .rawPtr _ .str, .slicePtr p len =>
        match castPt with
        | .slice strCastElem =>
          if isUnsizedTy strCastElem then
            .error .unsupported
          else
            .ok (.slicePtr p len)
        | .str => .ok (.slicePtr p len)
        | _ =>
          if isUnsizedTy castPt then
            .error .unsupported
          else
            .ok (.ptr p)
      | _, _ => .error .unsupported
  | _ => .error .unsupported

/-- Return `true` when the projections `projs` of a place of type `ty`
downcast anything other than an `Option`: a payload enum (`.adtEnum`), or a
type that the static walk below loses track of (conservatively). The walk
follows each `.field`'s recorded type, the pointee of a `.deref`, and the
element of an array or slice index.

A pointer that permits writes to a payload enum variant's field could store
bytes at the tag of a niche enum, whose untagged variant's fields overlap the
niche, without the check `adtFinishEncodeV2` makes when a whole enum value is
written. So `Rvalue.addressOf` refuses a mutable raw borrow through such a
downcast (`.unsupported`), as `rustc-capture` does (`ir.rs` `check_place`,
which also refuses writes), and `Rvalue.ref` refuses a mutable borrow except
of a field through which no valid store changes the variant
(`projsDowncastMutUnsafeV2`). Writes through a downcast place are already
refused: `resolvePlaceDestV2` has no downcast. -/
noncomputable def projsDowncastNonOptionV2 : MirTy → List ProjectionElem → Bool
  | _, [] => false
  | ty, .downcast _ :: rest =>
    match ty with
    | .option _ => projsDowncastNonOptionV2 ty rest
    | _ => true
  | _, .field _ fTy :: rest => projsDowncastNonOptionV2 fTy rest
  | ty, .deref :: rest =>
    match ty with
    | .ref _ pt | .rawPtr _ pt | .box pt => projsDowncastNonOptionV2 pt rest
    | _ => projsHaveDowncastV2 rest
  | ty, .index _ :: rest | ty, .constantIndex _ _ _ :: rest =>
    match ty with
    | .array elem _ | .slice elem => projsDowncastNonOptionV2 elem rest
    | _ => projsHaveDowncastV2 rest
  | ty, .subslice fromIdx toIdx fromEnd :: rest =>
    match ty with
    | .array elem len =>
      match subsliceRange len fromIdx toIdx fromEnd with
      | .ok (_, subLen) => projsDowncastNonOptionV2 (.array elem subLen) rest
      | .error _ => projsHaveDowncastV2 rest
    | .slice elem => projsDowncastNonOptionV2 (.slice elem) rest
    | _ => projsHaveDowncastV2 rest
  | _, .unsupported :: rest => projsHaveDowncastV2 rest

/-- The layout of a payload enum, recursive or not (as `adtVariantsV2`). -/
noncomputable def adtEnumLayoutV2 : MirTy → Option AdtEnumLayout
  | .adtEnum l _ => some l
  | .recAdt id defn =>
    match unfoldRecV2 id defn with
    | .adtEnum l _ => some l
    | _ => none
  | _ => none

/-- Return `true` when field `fi` (of type `fTy`) of variant `vi` of the
payload enum `ty` lies outside the enum's tag, so that no store through a
pointer to the field changes which variant the enum holds: the enum has
`.direct` encoding, variant `vi` is a struct whose field `fi` has type `fTy`
and a layout, and the field's byte span `(offset, size)` is disjoint from
the tag's (`adtTagSpanV2`). `adtVariantWfV2` already requires this of every
tagged variant; checking it here keeps the borrow rule independent of that.
A niche enum's untagged variant overlaps the niche, so `.niche`, and
`.single`, are refused. -/
noncomputable def adtDirectFieldOffTagV2 (ty : MirTy) (vi fi : Nat)
    (fTy : MirTy) : Bool :=
  match adtEnumLayoutV2 ty, adtVariantPayloadV2 ty vi with
  | some l, some (.struct_ sl fs) =>
    match l.encoding, getElem? sl.fieldOffsets fi, getElem? fs fi with
    | .direct, some off, some ty' =>
      if !MirTy.beq ty' fTy then
        false
      else
        match layoutOfTyV2 fTy with
        | some lay => natSpanDisjointWith (off, lay.size) [adtTagSpanV2 l]
        | none => false
    | _, _, _ => false
  | _, _ => false

mutual
  /-- The values that the `w` bytes at offset `off` of the encoding
  (`encodeValV2`) of any valid value of type `ty` can hold, read as an
  unsigned integer, as closed ranges `(lo, hi)`, or `none` when those bytes
  are not one whole scalar of a kind modeled here (failing closed):
  - `.bool`: its one byte is `0` or `1`;
  - `.option (.int _ _)`: its `TagEncoding::Direct` tag of `2^alignLog2`
    bytes at offset `0` is `0` (`None`) or `1` (`Some`);
  - `.vec _`: its capacity word at `vecCapOffsetV2` is at most `isize::MAX`
    (`checkValV2`);
  - `.struct_ l fs`: the bytes of the field that contains the whole span; a
    span in padding, or across a field boundary, is `none`.
  Each of these bytes is initialized and carries no provenance. -/
  noncomputable def nicheScalarRangesV2 :
      MirTy → Nat → Nat → Option (List (Nat × Nat))
    | .bool, off, w =>
      if Nat.beq off 0 && Nat.beq w 1 then some [(0, 1)] else none
    | .option (.int iw sg), off, w =>
      match layoutOfTyV2 (.int iw sg) with
      | some lay =>
        if Nat.beq off 0 && Nat.beq w (Nat.pow 2 lay.alignLog2) then
          some [(0, 1)]
        else none
      | none => none
    | .vec _, off, w =>
      if Nat.beq off vecCapOffsetV2 && Nat.beq w 8 then
        some [(0, Nat.pow 2 63 - 1)]
      else none
    | .struct_ l fs, off, w => nicheFieldRangesV2 l.fieldOffsets fs off w
    | _, _, _ => none

  /-- `nicheScalarRangesV2` of the field among `fs` (at the offsets `os`)
  whose bytes contain the span `(off, w)`. -/
  noncomputable def nicheFieldRangesV2 :
      List Nat → List MirTy → Nat → Nat → Option (List (Nat × Nat))
    | o :: os, f :: fs, off, w =>
      match layoutOfTyV2 f with
      | none => none
      | some lay =>
        if Nat.ble o off && Nat.ble (off + w) (o + lay.size) then
          nicheScalarRangesV2 f (off - o) w
        else if Nat.ble (off + w) o || Nat.ble (o + lay.size) off then
          nicheFieldRangesV2 os fs off w
        else none
    | _, _, _, _ => none
end

/-- Return `true` when every value in the ranges `rs`, as the tag of a
payload enum with layout `l` and encoding `.niche _ first last start`,
decodes as the untagged variant (`adtDecodeVariantV2`): it is outside the
niche values `start + k` for `k <= last - first` and inside the tag's valid
range from `l.tagValidStart` to `l.tagValidEnd`, both wrapping modulo
`2^bitWidth` of the tag. A range `(lo, hi)` with `lo` at niche-relative
value `n` holds exactly the relative values `n ..= n + (hi - lo)`. -/
noncomputable def nicheRangesUntaggedV2 (l : AdtEnumLayout)
    (first last start : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (lo, hi) :: rs =>
    let m := Nat.pow 2 l.tagWidth.bitWidth
    let n := adtNicheRelV2 m start lo
    let v := adtNicheRelV2 m l.tagValidStart lo
    Nat.ble lo hi && Nat.blt hi m && Nat.blt start m &&
      Nat.blt l.tagValidStart m && Nat.blt l.tagValidEnd m &&
      Nat.blt (last - first) n && Nat.blt (n + (hi - lo)) m &&
      Nat.ble (v + (hi - lo)) (adtNicheRelV2 m l.tagValidStart l.tagValidEnd) &&
      nicheRangesUntaggedV2 l first last start rs

/-- Return `true` when field `fi` (of type `fTy`) of the untagged variant
`vi` of the `.niche`-encoded payload enum `ty` may be borrowed mutably: no
store of a valid `fTy` through the reference can change which variant the
enum holds. The untagged variant has no tag of its own; its payload's bytes
at the tag are what make it decode as that variant (`adtFinishEncodeV2`).
So either the field's byte span is disjoint from the tag's (`adtTagSpanV2`),
or it contains the whole tag, and every value the tag bytes of a valid
`fTy` can hold (`nicheScalarRangesV2`) decodes as the untagged variant
(`nicheRangesUntaggedV2`). Any other case, including a tag in the field's
padding, is refused. -/
noncomputable def adtNicheFieldUntaggedV2 (ty : MirTy) (vi fi : Nat)
    (fTy : MirTy) : Bool :=
  match adtEnumLayoutV2 ty, adtVariantPayloadV2 ty vi with
  | some l, some (.struct_ sl fs) =>
    match l.encoding, getElem? sl.fieldOffsets fi, getElem? fs fi with
    | .niche u first last start, some off, some ty' =>
      if !Nat.beq vi u || !MirTy.beq ty' fTy || Nat.blt last first then
        false
      else
        match layoutOfTyV2 fTy with
        | none => false
        | some lay =>
          let tag := adtTagSpanV2 l
          if natSpanDisjointWith (off, lay.size) [tag] then
            true
          else if Nat.ble off tag.1 &&
              Nat.ble (tag.1 + tag.2) (off + lay.size) then
            match nicheScalarRangesV2 fTy (tag.1 - off) tag.2 with
            | some rs => nicheRangesUntaggedV2 l first last start rs
            | none => false
          else
            false
    | _, _, _ => false
  | _, _ => false

/-- Return `true` when a mutable reference to the place with projections
`projs` from a base of type `ty` could change which variant some payload
enum holds: as `projsDowncastNonOptionV2`, except that the field of a
payload enum variant that lies outside the tag (`adtDirectFieldOffTagV2`),
or a field of a niche enum's untagged variant that no valid store can move
into the niche (`adtNicheFieldUntaggedV2`), is admitted.
`projectMemoryPlaceV2` resolves such a field only when the enum holds
variant `vi` (`.undefined` otherwise), and the reference spans exactly the
field's bytes, so a store through it either leaves the tag alone or writes
tag bytes that still decode as `vi`. -/
noncomputable def projsDowncastMutUnsafeV2 : MirTy → List ProjectionElem → Bool
  | _, [] => false
  | ty, .downcast vi :: .field fi fTy :: rest =>
    match ty with
    | .option _ => projsDowncastMutUnsafeV2 fTy rest
    | _ =>
      !(adtDirectFieldOffTagV2 ty vi fi fTy ||
          adtNicheFieldUntaggedV2 ty vi fi fTy) ||
        projsDowncastMutUnsafeV2 fTy rest
  | ty, .downcast _ :: rest =>
    match ty with
    | .option _ => projsDowncastMutUnsafeV2 ty rest
    | _ => true
  | _, .field _ fTy :: rest => projsDowncastMutUnsafeV2 fTy rest
  | ty, .deref :: rest =>
    match ty with
    | .ref _ pt | .rawPtr _ pt | .box pt => projsDowncastMutUnsafeV2 pt rest
    | _ => projsHaveDowncastV2 rest
  | ty, .index _ :: rest | ty, .constantIndex _ _ _ :: rest =>
    match ty with
    | .array elem _ | .slice elem => projsDowncastMutUnsafeV2 elem rest
    | _ => projsHaveDowncastV2 rest
  | ty, .subslice fromIdx toIdx fromEnd :: rest =>
    match ty with
    | .array elem len =>
      match subsliceRange len fromIdx toIdx fromEnd with
      | .ok (_, subLen) => projsDowncastMutUnsafeV2 (.array elem subLen) rest
      | .error _ => projsHaveDowncastV2 rest
    | .slice elem => projsDowncastMutUnsafeV2 (.slice elem) rest
    | _ => projsHaveDowncastV2 rest
  | _, .unsupported :: rest => projsHaveDowncastV2 rest

/-- Return `true` when every element of `projs` is `.subslice`. -/
noncomputable def projsAllSubsliceV2 : List ProjectionElem → Bool
  | [] => true
  | .subslice _ _ _ :: rest => projsAllSubsliceV2 rest
  | _ :: _ => false

/-- Evaluate a reference (`viaRef = true`) or raw-pointer (`viaRef = false`)
borrow of a dereferenced slice subslice `(*s)[from..to]`, producing a wide
pointer `.slicePtr p' subLen` after checking bounds, mutability, destination
type, and (for references) `refValidInMem`. -/
noncomputable def evalSliceSubsliceBorrowV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (viaRef : Bool)
    (dstTy : MirTy) (reqMut : Mutability) (localId : LocalId) :
    List ProjectionElem →
      Except FaultKind (Val × List LocalSlot × MemoryState)
  | .deref :: subProjs =>
    match getElem? bodyLocals localId, getElem? locals localId with
    | some _, some .dead => .error .undefined
    | some baseTy, some slot =>
      let ptrRes : Except FaultKind (Option Val) :=
        match slot with
        | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
        | .immediate optVal => .ok optVal
        | .indirect mplace => loadIndirectV2 mem baseTy mplace
      match viaRef, baseTy with
      | true, .ref srcMut (.slice elem) =>
        if Mutability.beq srcMut .shared && Mutability.beq reqMut .mut then
          .error .undefined
        else if !MirTy.beq dstTy (.ref reqMut (.slice elem)) then
          .error .unsupported
        else
          match ptrRes with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some (.slicePtr p len)) =>
            match sliceSubslicePtrV2 mem elem p len.toNat subProjs with
            | .error k => .error k
            | .ok (p', subLen) =>
              let rv : Val := .slicePtr p' subLen
              match refValidInMem mem reqMut (.slice elem) rv with
              | .error k => .error k
              | .ok () => .ok (rv, locals, mem)
          | .ok (some _) => .error .unsupported
      | false, .rawPtr srcMut (.slice elem) =>
        if tyHasPtrOrRefLeafV2 elem || tyHasHeapHandleV2 elem then
          .error .unsupported
        else if Mutability.beq srcMut .shared && Mutability.beq reqMut .mut then
          .error .undefined
        else if !MirTy.beq dstTy (.rawPtr reqMut (.slice elem)) then
          .error .unsupported
        else
          match ptrRes with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some (.slicePtr p len)) =>
            match sliceSubslicePtrV2 mem elem p len.toNat subProjs with
            | .error k => .error k
            | .ok (p', subLen) => .ok (.slicePtr p' subLen, locals, mem)
          | .ok (some _) => .error .unsupported
      | _, _ => .error .unsupported
    | _, _ => .error .unsupported
  | _ => .error .unsupported

/-- Resolve a projected place (after `resolveIndexProjsV2`) of local
`localId` to the memory address of its leaf for `Rvalue.ref` and
`Rvalue.addressOf` in Profile v2, returning the leaf type, the mutability
that the base admits, the leaf pointer, and the updated locals and memory:
- `.deref :: rest` dereferences a reference (when `viaRef`) or a raw pointer
  (otherwise); the other pointer kind is unsupported, as for `[.deref]` in
  `evalRefRvalueV2` and `evalAddressOfRvalueV2`. A sized pointee
  must be live, in bounds, and aligned (as for reads in
  `readDerefProjectedV2`), and the leaf is at
  `projectMemoryLayoutV2 pt rest`. A slice pointee addresses an element
  place (`sliceElemAddrV2`).
- Any other projection list addresses a field or element of the local, which
  is first moved to memory (`promoteLocalToMemory`, as `rustc`'s
  `force_allocation` does for a place whose address is taken).
A provenance-free pointer base is unsupported. -/
noncomputable def placeAddrV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (viaRef : Bool)
    (localId : LocalId) :
    List ProjectionElem →
      Except FaultKind
        (MirTy × Mutability × PtrVal × List LocalSlot × MemoryState)
  | .deref :: rest =>
    match getElem? bodyLocals localId, getElem? locals localId with
    | some _, some .dead => .error .undefined
    | some baseTy, some slot =>
      let baseInfo : Option (Mutability × MirTy) :=
        match viaRef, baseTy with
        | true, .ref m pt => some (m, pt)
        | false, .rawPtr m pt =>
          -- Under CTFE `OFFSET_IS_ADDR = false`, raw-addressing a pointee that
          -- carries pointers, references, or heap handles would allow pointer
          -- arithmetic to read relative-offset pointer bytes as integers.
          if tyHasPtrOrRefLeafV2 pt || tyHasHeapHandleV2 pt then none else some (m, pt)
        | _, _ => none
      match baseInfo with
      | none => .error .unsupported
      | some (srcMut, pt) =>
        let ptrRes : Except FaultKind (Option Val) :=
          match slot with
          | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
          | .immediate optVal => .ok optVal
          | .indirect mplace => loadIndirectV2 mem baseTy mplace
        match ptrRes with
        | .error k => .error k
        | .ok none => .error .undefined
        | .ok (some (.slicePtr p len)) =>
          match pt with
          | .slice elem =>
            match sliceElemAddrV2 mem elem p len.toNat rest with
            | .error k => .error k
            | .ok (leafTy, aid, off) =>
              .ok (leafTy, srcMut, ⟨some aid, UInt64.ofNat off, .isize⟩,
                locals, mem)
          | _ => .error .unsupported
        | .ok (some (.ptr p)) =>
          if isUnsizedTy pt then
            .error .unsupported
          else
            match layoutOfTyV2 pt, projectMemoryLayoutV2 pt rest with
            | none, _ => .error .unsupported
            -- An `Option` payload downcast reads the discriminant in memory
            -- (`projectMemoryPlaceV2`); any other failure is unchanged.
            | some ptLay, .error k =>
              match p.allocId with
              | none => .error k
              | some aid =>
                match projectMemoryPlaceV2 mem aid p.offsetBytes.toNat pt [] rest with
                | .error k' => .error k'
                | .ok (leafTy, off) =>
                  match findAllocation aid mem.allocations with
                  | none => .error .undefined
                  | some a =>
                    if !a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                        !isAligned a p.offsetBytes.toNat ptLay.alignLog2 then
                      .error .undefined
                    else
                      .ok (leafTy, srcMut, ⟨some aid, UInt64.ofNat off, .isize⟩,
                        locals, mem)
            | some ptLay, .ok (leafTy, subOff) =>
              match p.allocId with
              | none => .error .unsupported
              | some aid =>
                match findAllocation aid mem.allocations with
                | none => .error .undefined
                | some a =>
                  if !a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                      !isAligned a p.offsetBytes.toNat ptLay.alignLog2 then
                    .error .undefined
                  else
                    .ok (leafTy, srcMut,
                      ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + subOff),
                        .isize⟩, locals, mem)
        | .ok (some _) => .error .unsupported
    | _, _ => .error .unsupported
  | projs =>
    -- Under CTFE `OFFSET_IS_ADDR = false`, promoting a pointer-, reference-,
    -- or heap-handle-bearing local (such as a `isPtrOrRefStructTyV2` struct)
    -- into stack memory via `&raw const`/`&raw mut` would place relative-offset
    -- pointer bytes (`encodeValV2`) into a raw-pointer-accessible allocation,
    -- allowing subsequent pointer arithmetic to read them back as integers.
    let rawGuard : Except FaultKind Unit :=
      match viaRef with
      | true => .ok ()
      | false =>
        let baseTy := (getElem? bodyLocals localId).getD .unsupported
        if tyHasPtrOrRefLeafV2 baseTy || tyHasHeapHandleV2 baseTy then
          .error .unsupported
        else
          .ok ()
    match rawGuard with
    | .error k => .error k
    | .ok () =>
    match promoteLocalToMemory bodyLocals locals mem localId with
    | .error k => .error k
    | .ok (localTy, mplace, locals1, mem1) =>
      match projectMemoryLayoutV2 localTy projs with
      | .error _ =>
        match projectMemoryPlaceV2 mem1 mplace.allocId mplace.offset localTy []
            projs with
        | .error k => .error k
        | .ok (leafTy, off) =>
          .ok (leafTy, .mut, ⟨some mplace.allocId, UInt64.ofNat off, .isize⟩,
            locals1, mem1)
      | .ok (leafTy, subOff) =>
        .ok (leafTy, .mut,
          ⟨some mplace.allocId, UInt64.ofNat (mplace.offset + subOff), .isize⟩,
          locals1, mem1)

/-- Evaluate `Rvalue.ref` in Profile v2 (`&local`, or the reborrow `&*r` of a
reference local `r`).

`Rvalue::Ref` forces the place into memory and yields a pointer to it
(`compiler/rustc_const_eval/src/interpret/step.rs:208-211`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "Ref(_, borrow_kind, place) => {
>     let src = self.eval_place(place)?;
>     let place = self.force_allocation(&src)?;
>     let mut val = ImmTy::from_immediate(place.to_ref(self), dest.layout);"

The value produced must be a valid reference, so `refValidInMem` checks it.
Retagging is not modeled; see `BodyVerifiedV2`. A `&mut *r` through a shared
`r : &T` returns `.undefined`, an arm that MIR type checking makes
unreachable. `&*p` for a raw pointer `p` is `.unsupported`. A body containing
it would mix reference and non-fake raw-pointer locals, which
`BodyStaticAdmittedV2` rejects anyway. Any other projected place is borrowed
at its `placeAddrV2` address (after `resolveIndexProjsV2`), with the same
mutability, type, and validity checks. -/
noncomputable def evalRefRvalueV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (reqMut : Mutability) (place : Place)
    (vtables : List VTableDesc := []) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  match place.projection with
  | [] =>
    match promoteLocalToMemory bodyLocals locals mem place.localId with
    | .error k => .error k
    | .ok (localTy, mplace, locals1, mem1) =>
      if !MirTy.beq dstTy (.ref reqMut localTy) then
        .error .unsupported
      else
        let rv : Val := .ptr ⟨some mplace.allocId, UInt64.ofNat mplace.offset, .isize⟩
        match refValidInMem mem1 reqMut localTy rv with
        | .error k => .error k
        | .ok () => .ok (rv, locals1, mem1)
  | [.deref] =>
    match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | some _, some .dead => .error .undefined
    | some baseTy, some slot =>
      match baseTy with
      | .ref srcMut pt =>
        if Mutability.beq srcMut .shared && Mutability.beq reqMut .mut then
          .error .undefined
        else if !MirTy.beq dstTy (.ref reqMut pt) then
          .error .unsupported
        else
          let ptrRes : Except FaultKind (Option Val) :=
            match slot with
            | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
            | .immediate optVal => .ok optVal
            | .indirect mplace => loadIndirectV2 mem baseTy mplace
          match ptrRes with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some v) =>
            match refValidInMemWithVTables vtables mem reqMut pt v with
            | .error k => .error k
            | .ok () => .ok (v, locals, mem)
      | _ => .error .unsupported
    | _, _ => .error .unsupported
  | projs =>
    match resolveIndexProjsV2 bodyLocals locals mem projs with
    | .error k => .error k
    | .ok projs' =>
      let baseTy := (getElem? bodyLocals place.localId).getD .unsupported
      if pathIsUnderAlignedV2 baseTy projs' then
        .error .unsupported
      else
      let isSliceSubslice :=
        match projs', baseTy with
        | .deref :: .subslice _ _ _ :: more, .ref _ (.slice _) =>
          projsAllSubsliceV2 more
        | _, _ => false
      if isSliceSubslice then
        evalSliceSubsliceBorrowV2 bodyLocals locals mem true dstTy reqMut
          place.localId projs'
      else
      if Mutability.beq reqMut .mut &&
          projsDowncastMutUnsafeV2 baseTy projs' then
        .error .unsupported
      else
      match placeAddrV2 bodyLocals locals mem true place.localId projs' with
      | .error k => .error k
      | .ok (leafTy, srcMut, ptr, locals1, mem1) =>
        if Mutability.beq srcMut .shared && Mutability.beq reqMut .mut then
          .error .undefined
        else if !MirTy.beq dstTy (.ref reqMut leafTy) then
          .error .unsupported
        else
          match refValidInMem mem1 reqMut leafTy (.ptr ptr) with
          | .error k => .error k
          | .ok () => .ok (.ptr ptr, locals1, mem1)

/-- Evaluate `Rvalue.addressOf` in Profile v2 (`&raw const/mut local`, or
`&raw const/mut *p` of a raw-pointer local `p`).

`Rvalue::RawPtr` also forces the place into memory (`promoteLocalToMemory`)
and produces a pointer without any validity check. The Reference permits a raw
borrow even of a place based on a misaligned pointer
(`src/behavior-considered-undefined.md:118-124`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`):

> "`&raw const`/`&raw mut` on such a place is allowed.
>
> `&`/`&mut` on a place requires the alignment of the field type (or else the
> program would be "producing an invalid value"), which generally is a less
> restrictive requirement than being based on an aligned pointer."

`&raw *r` for a reference `r` is `.unsupported`. A body containing it would
mix reference and non-fake raw-pointer locals, which `BodyStaticAdmittedV2`
rejects anyway. `&raw mut *p` through a `*const T` returns `.undefined`, like
`&mut *r` through a shared `r` in `evalRefRvalueV2`. MIR borrow checking makes
that arm unreachable, and refusing it keeps a `*const T` from yielding a
`*mut T` here, as `evalPtrToPtrCastV2` does for casts. Any other projected
place yields its `placeAddrV2` address (after `resolveIndexProjsV2`), with
the same mutability refusal. -/
noncomputable def evalAddressOfRvalueV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (reqMut : Mutability) (place : Place) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  match place.projection with
  | [] =>
    let baseTy := (getElem? bodyLocals place.localId).getD .unsupported
    if tyHasPtrOrRefLeafV2 baseTy || tyHasHeapHandleV2 baseTy then
      .error .unsupported
    else
    match promoteLocalToMemory bodyLocals locals mem place.localId with
    | .error k => .error k
    | .ok (localTy, mplace, locals1, mem1) =>
      if !MirTy.beq dstTy (.rawPtr reqMut localTy) then
        .error .unsupported
      else
        .ok (.ptr ⟨some mplace.allocId, UInt64.ofNat mplace.offset, .isize⟩, locals1, mem1)
  | [.deref] =>
    match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | some _, some .dead => .error .undefined
    | some baseTy, some slot =>
      match baseTy with
      | .rawPtr srcMut pt =>
        if Mutability.beq srcMut .shared && Mutability.beq reqMut .mut then
          .error .undefined
        else if !MirTy.beq dstTy (.rawPtr reqMut pt) then
          .error .unsupported
        else
          let ptrRes : Except FaultKind (Option Val) :=
            match slot with
            | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
            | .immediate optVal => .ok optVal
            | .indirect mplace => loadIndirectV2 mem baseTy mplace
          match ptrRes with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some v) => .ok (v, locals, mem)
      | _ => .error .unsupported
    | _, _ => .error .unsupported
  | projs =>
    match resolveIndexProjsV2 bodyLocals locals mem projs with
    | .error k => .error k
    | .ok projs' =>
      let baseTy := (getElem? bodyLocals place.localId).getD .unsupported
      let isSliceSubslice :=
        match projs', baseTy with
        | .deref :: .subslice _ _ _ :: more, .rawPtr _ (.slice _) =>
          projsAllSubsliceV2 more
        | _, _ => false
      if isSliceSubslice then
        evalSliceSubsliceBorrowV2 bodyLocals locals mem false dstTy reqMut
          place.localId projs'
      else
      if Mutability.beq reqMut .mut &&
          projsDowncastNonOptionV2 baseTy projs' then
        .error .unsupported
      else
      match placeAddrV2 bodyLocals locals mem false place.localId projs' with
      | .error k => .error k
      | .ok (leafTy, srcMut, ptr, locals1, mem1) =>
        if Mutability.beq srcMut .shared && Mutability.beq reqMut .mut then
          .error .undefined
        else if !MirTy.beq dstTy (.rawPtr reqMut leafTy) then
          .error .unsupported
        else
          .ok (.ptr ptr, locals1, mem1)

/-- Check that the static types of evaluated operands `typed` equal `tys`. -/
noncomputable def typedArgsMatchV2 : List (MirTy × Val) → List MirTy → Bool
  | [], [] => true
  | (ty, _) :: rest, t :: ts => MirTy.beq ty t && typedArgsMatchV2 rest ts
  | _, _ => false

/-- Evaluate `Rvalue.fakeAddressOf` (`RawPtrKind::FakeForPtrMetadata`) in
Profile v2 (`&raw const (fake) (*s)`).

Upstream `compiler/rustc_middle/src/mir/syntax.rs#L180-L192` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) specifies:

> "In terms of the operational semantics (i.e., Miri), this is equivalent to
> `RawPtrKind::Mut`, but will never incur a retag."

Matches `Miri.Interpreter.Rvalue` (`| .RawPtr kind src`) with
`kind = .FakeForPtrMetadata` (`vendor/lean-miri/Miri/Interpreter/Rvalue.lean`
and `PointerPlaceMachine.lean`):
1. Only `[.deref]` places are admitted (`rustc` emits `FakeForPtrMetadata`
   exclusively on dereferenced places for `PtrMetadata` queries).
2. On a reference base local (`.ref srcMut pt`), dereferencing checks
   `refValidInMem mem srcMut pt v` without Stacked/Tree Borrows retagging and
   yields `v` at destination type `.rawPtr .shared pt`. Checking
   `refValidInMem` is conservatively stricter than
   `PointerPlaceMachine.dereference` (it can only add faults on invalid
   references, consistent with `evalRefRvalueV2`).
3. On a raw-pointer base local (`.rawPtr _ pt`), dereferencing reads `v`
   without pointee bounds/alignment checks (matching raw-pointer place
   dereference) and yields `v` at destination type `.rawPtr .shared pt`. -/
noncomputable def evalFakeAddressOfRvalueV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (place : Place) (vtables : List VTableDesc := []) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  match place.projection with
  | [.deref] =>
    match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | some _, some .dead => .error .undefined
    | some baseTy, some slot =>
      let readSlot : Except FaultKind (Option Val) :=
        match slot with
        | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
        | .immediate optVal => .ok optVal
        | .indirect mplace => loadIndirectV2 mem baseTy mplace
      match baseTy with
      | .ref srcMut pt =>
        if isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt) then
          .error .unsupported
        else
          match readSlot with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some v) =>
            match refValidInMemWithVTables vtables mem srcMut pt v with
            | .error k => .error k
            | .ok () => .ok (v, locals, mem)
      | .rawPtr _ pt =>
        if isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt) then
          .error .unsupported
        else
          match readSlot with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some v) => .ok (v, locals, mem)
      | _ => .error .unsupported
    | _, _ => .error .unsupported
  | _ => .error .unsupported

mutual
  /-- Return `true` when `ty` is a layout-verified, provenance-free,
  heap-handle-free Profile v2 data type whose bytes `encodeValV2` and
  `decodeValV2` round-trip with full validity checking: primitives, `NonZero`,
  `f32`/`f64`, `FnDef`, `FnPtr`, `char`, `Ordering`, `()`, `!`, admitted
  fieldless enums, addressable `Option` of `bool`/`()`/integers, fixed arrays,
  structs (including owned-data tuples lowered to synthetic structs), and
  payload enums of plain data (including null-niche `Option<fn(...)>`).
  Excludes `OverflowPair` (unchecked layout), unlowered `Tuple`, `Range*`, heap
  handles (`Box`/`Vec`/`RecAdt`/`RecSelf`), and all references and raw
  pointers. -/
  noncomputable def isTransmuteDataTyV2 : MirTy → Bool
    | .bool | .int _ _ | .nonZero _ _ | .float _ | .char | .ordering | .unit
    | .never | .fnDef _ | .fnPtr _ => true
    | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
    | .enum ety => enumAdmitted ety
    | .option inner => isSizedNoRefV2Ty (.option inner)
    | .array elem _ => isTransmuteDataTyV2 elem
    | .struct_ _ fs => isTransmuteDataTyListV2 fs
    | .adtEnum _ vs => isTransmuteDataTyListV2 vs
    | _ => false

  /-- Elementwise `isTransmuteDataTyV2`. -/
  noncomputable def isTransmuteDataTyListV2 : List MirTy → Bool
    | [] => true
    | t :: ts => isTransmuteDataTyV2 t && isTransmuteDataTyListV2 ts
end

/-- Return `true` when `op` is an equality or relational comparison admitted on
equal-typed `MirTy.fnPtr` values (`==`, `!=`, `<`, `<=`, `>`, `>=`). -/
noncomputable def isFnPtrCmpOpV2 : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- Return `true` when `op` is an equality comparison (`==` or `!=`), the only
function-pointer comparisons that the statement-level demonic choice hooks
(`evalStepV2Choice`, `evalStepTbWith`) resolve for provenance-bearing
operands. Ordering comparisons on such operands stay refused. -/
noncomputable def isFnPtrEqNeOpV2 : BinOp → Bool
  | .eq | .ne => true
  | _ => false

/-- Return `true` when a pair of evaluated function-pointer values has
provenance on at least one side: each value is a provenance-free `Val.scalar`
or a provenance-bearing `Val.ptr`, and at least one is a `Val.ptr`. This is
exactly the set of `MirTy.fnPtr` operand pairs that the deterministic
`evalFnPtrScalarCmpV2` refuses. -/
noncomputable def fnPtrPairHasProvV2 (lVal rVal : Val) : Bool :=
  match lVal, rVal with
  | .ptr _, .ptr _ | .ptr _, .scalar _ | .scalar _, .ptr _ => true
  | _, _ => false

/-- Return `true` when `CastKind::Transmute` from `srcTy` to `castTy` is a
same-width raw-pointer reinterpretation (thin-to-thin 8 bytes or wide-to-wide
16 bytes across `[T]`/`str` with sized non-overflow-pair pointees/elements)
that does not upgrade `*const` to `*mut`. -/
noncomputable def isRawPtrTransmutePairV2 (srcTy castTy : MirTy) : Bool :=
  match srcTy, castTy with
  | .rawPtr srcMut srcPt, .rawPtr dstMut dstPt =>
    if Mutability.beq srcMut .shared && Mutability.beq dstMut .mut then
      false
    else
      match srcPt, dstPt with
      | .slice sElem, .slice dElem =>
        !isUnsizedTy sElem && !isUnsizedTy dElem &&
          !isOverflowPairTy sElem && !isOverflowPairTy dElem
      | .slice sElem, .str => !isUnsizedTy sElem && !isOverflowPairTy sElem
      | .str, .slice dElem => !isUnsizedTy dElem && !isOverflowPairTy dElem
      | .str, .str => true
      | _, _ =>
        !isUnsizedTy srcPt && !isUnsizedTy dstPt &&
          !isOverflowPairTy srcPt && !isOverflowPairTy dstPt
  | _, _ => false

/-- Element byte size of a wide shared-reference pointee admitted for
same-extent reference transmutation (`.str` has 1-byte `u8` elements;
`.slice elem` has `elem`'s layout size when `elem` is plain transmute data),
or `none` otherwise. -/
noncomputable def sharedWideRefElemSizeV2 : MirTy → Option Nat
  | .str => some 1
  | .slice elem =>
    if isTransmuteDataTyV2 elem then
      match layoutOfTyV2 elem with
      | some lay => some lay.size
      | none => none
    else
      none
  | _ => none

/-- Return `true` when `CastKind::Transmute` from `srcTy` to `castTy` is a
shared-reference-to-shared-reference reinterpretation over an identical byte
extent: thin `&T` to `&U` where `T` and `U` are `isTransmuteDataTyV2` with
equal byte size, or wide `&[T]`/`&str` to `&[U]`/`&str` with equal element
byte size. Keeping both references `.shared`, excluding heap handles and
nested references, and requiring equal byte extent preserves the borrow-tag
range and prevents mutating caller memory to an invalid value of `srcTy`;
`evalTransmuteV2` checks `refValidInMem` on the result for alignment, bounds,
and target-type validity. -/
noncomputable def isSharedRefTransmutePairV2 (srcTy castTy : MirTy) : Bool :=
  match srcTy, castTy with
  | .ref .shared srcPt, .ref .shared dstPt =>
    match sharedWideRefElemSizeV2 srcPt, sharedWideRefElemSizeV2 dstPt with
    | some sSz, some dSz => Nat.beq sSz dSz
    | none, none =>
      if isTransmuteDataTyV2 srcPt && isTransmuteDataTyV2 dstPt then
        match layoutOfTyV2 srcPt, layoutOfTyV2 dstPt with
        | some sLay, some dLay => Nat.beq sLay.size dLay.size
        | _, _ => false
      else
        false
    | _, _ => false
  | _, _ => false

mutual
  /-- Return `true` when `srcField` may be coerced to `dstField` inside a
  `CoerceShared` struct reborrow: downgrading `.ref .mut pt` to
  `.ref .shared pt` (identical pointee), preserving `.ref .shared pt`,
  recursing on matching-layout structs, or keeping an identical plain-data
  `isTransmuteDataTyV2` field. -/
  noncomputable def isCoerceSharedFieldPairV2 : MirTy → MirTy → Bool
    | .ref .mut sPt, .ref .shared dPt =>
      MirTy.beq sPt dPt &&
        isPtrOrRefStructFieldTyV2 (.ref .mut sPt) &&
        isPtrOrRefStructFieldTyV2 (.ref .shared dPt)
    | .ref .shared sPt, .ref .shared dPt =>
      MirTy.beq sPt dPt && isPtrOrRefStructFieldTyV2 (.ref .shared sPt)
    | .struct_ sLay sFs, .struct_ dLay dFs =>
      Nat.beq sLay.size dLay.size &&
      Nat.beq sLay.alignLog2 dLay.alignLog2 &&
      Nat.beq sLay.fieldOffsets.length sFs.length &&
      natListBeq sLay.fieldOffsets dLay.fieldOffsets &&
      Nat.beq sFs.length dFs.length &&
      isCoerceSharedFieldPairsV2 sFs dFs
    | s, d => MirTy.beq s d && isTransmuteDataTyV2 s

  noncomputable def isCoerceSharedFieldPairsV2 :
      List MirTy → List MirTy → Bool
    | [], [] => true
    | s :: ss, d :: ds =>
      isCoerceSharedFieldPairV2 s d && isCoerceSharedFieldPairsV2 ss ds
    | _, _ => false
end

/-- Return `true` when `srcTy` and `castTy` are matching-layout
reference-bearing structs related by `core::marker::CoerceShared`: each field
either downgrades `.ref .mut pt` to `.ref .shared pt` with an identical
pointee, preserves `.ref .shared pt`, recurses on a matching-layout struct, or
keeps an identical `isTransmuteDataTyV2` field at the exact same byte offset.
Never upgrades `.shared` to `.mut`, alters pointees, or admits raw pointers or
heap handles. -/
noncomputable def isCoerceSharedStructPairV2 (srcTy castTy : MirTy) : Bool :=
  match srcTy, castTy with
  | .struct_ sLay sFs, .struct_ dLay dFs =>
    tyHasRefV2 srcTy &&
    tyHasRefV2 castTy &&
    !tyHasRawPtrV2 srcTy &&
    !tyHasRawPtrV2 castTy &&
    !tyHasHeapHandleV2 srcTy &&
    !tyHasHeapHandleV2 castTy &&
    Nat.beq sLay.size dLay.size &&
    Nat.beq sLay.alignLog2 dLay.alignLog2 &&
    Nat.beq sLay.fieldOffsets.length sFs.length &&
    natListBeq sLay.fieldOffsets dLay.fieldOffsets &&
    Nat.beq sFs.length dFs.length &&
    isCoerceSharedFieldPairsV2 sFs dFs
  | _, _ => false

/-- Return `true` when `CastKind::Transmute` from `srcTy` to `castTy` is a
memory-independent byte reinterpretation that Profile v2 executes directly via
`encodeValV2` / `decodeValV2`: equal-size `isTransmuteDataTyV2` plain data
types (including integers, floats, `bool`, `char`, `NonZero`, `Ordering`,
`()`, `!`, fieldless and payload enums, addressable `Option`, arrays, and
structs) or same-width raw pointers (`isRawPtrTransmutePairV2`, excluding
`*const` to `*mut`). Pointer-to-integer, integer-to-pointer, and heap-handle
transmutes remain refused (`OFFSET_IS_ADDR = false`, unspecified `Vec`
layout). -/
noncomputable def isBitsTransmutePairV2 (srcTy castTy : MirTy) : Bool :=
  if isTransmuteDataTyV2 srcTy && isTransmuteDataTyV2 castTy then
    match layoutOfTyV2 srcTy, layoutOfTyV2 castTy with
    | some sLay, some dLay => Nat.beq sLay.size dLay.size
    | _, _ => false
  else
    isRawPtrTransmutePairV2 srcTy castTy

/-- Evaluate a memory-independent `CastKind::Transmute` of `srcVal : srcTy`
to `castTy`, which "Reinterpret[s] the bits of the input as a different type"
(`compiler/rustc_middle/src/mir/syntax.rs:1515`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): the result is the value of
`castTy` whose bytes are the bytes of `srcVal`, as `encodeValV2` and
`decodeValV2` lay them out (faulting `.undefined` on uninitialized padding or
invalid target bit patterns such as `bool` outside `0..=1`, surrogate `char`,
zero `NonZero`, invalid enum/Ordering/`Option` tags, or `!`). Only
`isBitsTransmutePairV2` pairs are executed here; every other transmute fails
closed with `.unsupported`. -/
noncomputable def evalBitsTransmuteV2 (srcTy : MirTy) (srcVal : Val)
    (castTy : MirTy) : Except FaultKind Val :=
  if !isBitsTransmutePairV2 srcTy castTy then
    .error .unsupported
  else
    match encodeValV2 profileV2TargetEndian srcTy srcVal with
    | .error k => .error k
    | .ok bytes =>
      if anyByteHasZeroProv bytes && !tyHasFnPtrV2 castTy && !tyHasDynV2 castTy then
        .error .unsupported
      else
        match decodeValV2 profileV2TargetEndian castTy bytes with
        | .error k => .error k
        | .ok none => .error .undefined
        | .ok (some v) => .ok v

/-- Evaluate `CastKind::Transmute` in Profile v2 against memory `mem`:
same-extent shared-reference transmutes (`isSharedRefTransmutePairV2`)
round-trip the pointer/metadata bytes and re-validate the target reference
with `refValidInMem mem .shared dstPt`; `CoerceShared` struct reborrows
(`isCoerceSharedStructPairV2`) validate both `srcTy` and `castTy` references
with `refsValidInMem` (matching Miri's two-sided validation in
`copy_op_inner`, `compiler/rustc_const_eval/src/interpret/place.rs:861-872`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) around the byte
round-trip; all other admitted pairs delegate to `evalBitsTransmuteV2`. -/
noncomputable def evalTransmuteV2 (mem : MemoryState) (srcTy : MirTy)
    (srcVal : Val) (castTy : MirTy) : Except FaultKind Val :=
  if isSharedRefTransmutePairV2 srcTy castTy then
    match castTy with
    | .ref .shared dstPt =>
      match encodeValV2 profileV2TargetEndian srcTy srcVal with
      | .error k => .error k
      | .ok bytes =>
        match decodeValV2 profileV2TargetEndian castTy bytes with
        | .error k => .error k
        | .ok none => .error .undefined
        | .ok (some v) =>
          match refValidInMem mem .shared dstPt v with
          | .error k => .error k
          | .ok () => .ok v
    | _ => .error .unsupported
  else if isCoerceSharedStructPairV2 srcTy castTy then
    if !refsValidInMem mem srcTy srcVal then
      .error .undefined
    else
      match encodeValV2 profileV2TargetEndian srcTy srcVal with
      | .error k => .error k
      | .ok bytes =>
        match decodeValV2 profileV2TargetEndian castTy bytes with
        | .error k => .error k
        | .ok none => .error .undefined
        | .ok (some v) =>
          if refsValidInMem mem castTy v then
            .ok v
          else
            .error .undefined
  else
    evalBitsTransmuteV2 srcTy srcVal castTy

/-- Evaluate `CastKind.ptrToInt` (`CastKind::PointerExposeProvenance`) on a
thin raw pointer `srcVal : srcTy` targeting integer type `castTy`:
- When `p.allocId = some aid`:
  - If `aid` resolves to a live allocation `a` in `mem`, require
    `allocAddrRepresentable a` (failing closed with `.unsupported` otherwise),
    mark `(aid, srcMut)` exposed in `mem.exposedAllocs`, and compute
    `rawAddr = allocBaseAddr aid + p.offsetBytes.toNat`.
  - If `aid` refers to a dead allocation or is missing from `mem` (dangling
    provenance), do not expose any allocation; require `0 < aid < 2^32` (and
    `allocAddrRepresentable a` when present) and compute
    `rawAddr = allocBaseAddr aid + p.offsetBytes.toNat`.
- When `p.allocId = none` (provenance-less integer pointer), do not expose any
  allocation and use `rawAddr = p.offsetBytes.toNat`.
The 64-bit unsigned pointer address is truncated to `(w, s)`, matching
`cast_from_int_like` (`ty::RawPtr => scalar.to_uint(ptr_size)` then
`size.truncate(v)`). -/
noncomputable def evalPtrToIntCastV2 (mem : MemoryState) (srcTy : MirTy)
    (srcVal : Val) (castTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  match srcTy, srcVal, castTy with
  | .rawPtr srcMut pt, .ptr p, .int w s =>
    if isUnsizedTy pt then
      .error .unsupported
    else
      match p.allocId with
      | none =>
        let addr64 :=
          (truncateBits .isize (BitVec.ofNat 128 p.offsetBytes.toNat)).toNat
        .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 addr64)⟩, mem)
      | some aid =>
        match findAllocation aid mem.allocations with
        | some a =>
          if !allocAddrRepresentable a then
            .error .unsupported
          else
            let rawAddr := allocBaseAddr aid + p.offsetBytes.toNat
            let addr64 :=
              (truncateBits .isize (BitVec.ofNat 128 rawAddr)).toNat
            let mem' :=
              if a.live then
                { mem with
                  exposedAllocs := markAllocExposed aid srcMut mem.exposedAllocs }
              else
                mem
            .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 addr64)⟩, mem')
        | none =>
          if Nat.beq aid 0 || !Nat.blt aid allocBaseAddrStride then
            .error .unsupported
          else
            let rawAddr := allocBaseAddr aid + p.offsetBytes.toNat
            let addr64 :=
              (truncateBits .isize (BitVec.ofNat 128 rawAddr)).toNat
            .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 addr64)⟩, mem)
  | _, _, _ => .error .unsupported

/-- Evaluate `CastKind.boxAsRef`: the shared dereference `&*b` of a
`Box<pt>` value, checking `refValidInMem mem .shared pt` of the result. -/
noncomputable def evalCastKindV2 (mem : MemoryState) (dstTy srcTy : MirTy)
    (val : Val) (castTy : MirTy) : Except FaultKind Val :=
  if !MirTy.beq dstTy castTy then
    .error .unsupported
  else
    match srcTy, val, castTy with
    | .box pt, .boxPtr p optLen, .ref .shared castPt =>
      if !MirTy.beq pt castPt then
        .error .unsupported
      else
        let ptrRes : Except FaultKind Val :=
          match pt, optLen with
          | .slice _, some len => .ok (.slicePtr p len)
          | _, none =>
            if isUnsizedTy pt then .error .unsupported else .ok (.ptr p)
          | _, _ => .error .unsupported
        match ptrRes with
        | .error k => .error k
        | .ok ptrVal =>
          match refValidInMem mem .shared pt ptrVal with
          | .error k => .error k
          | .ok () => .ok ptrVal
    | _, _, _ => .error .unsupported

/-- Evaluate `.aggregateAdtEnum enumTy vi fields` on a fieldless enum
`enumTy = .enum ety`: the payload-free variant `vi` is the tag-only value
`Val.enumVal ety vi`, whose discriminant `ety.discriminants[vi]` is the
in-memory tag. It takes no operands, needs `enumTy` as its destination type
and an admitted `ety`, and `vi` must name a variant. Every other type is
unsupported. -/
noncomputable def evalFieldlessEnumAggregateV2 (locals : List LocalSlot)
    (mem : MemoryState) (dstTy enumTy : MirTy) (vi : Nat)
    (fields : List Operand) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  match enumTy with
  | .enum ety =>
    if !fields.isEmpty || !MirTy.beq dstTy enumTy || !enumAdmitted ety ||
        !Nat.blt vi ety.discriminants.length then
      .error .unsupported
    else
      .ok (.enumVal ety vi, locals, mem)
  | _ => .error .unsupported

/-- Find the first `VTableDesc` index matching `(traitId, concreteTy)` in
`vtables`. -/
noncomputable def findVTableIdLoopV2 (traitId : Nat) (concreteTy : MirTy)
    (idx : Nat) : List VTableDesc → Option Nat
  | [] => none
  | vt :: rest =>
    if Nat.beq vt.traitId traitId && MirTy.beq vt.concreteTy concreteTy then
      some idx
    else
      findVTableIdLoopV2 traitId concreteTy (idx + 1) rest

/-- Resolve the canonical `vtableId` index in `vtables` for
`&concreteTy as &dyn Trait(traitId)` unsizing coercions. -/
noncomputable def findVTableIdV2 (vtables : List VTableDesc)
    (traitId : Nat) (concreteTy : MirTy) : Option Nat :=
  findVTableIdLoopV2 traitId concreteTy 0 vtables

/-- Evaluate an IEEE 754 binary comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`)
on same-width `MirTy.float` operands into `.bool` in Profile v2. Both operands
are evaluated left to right; float arithmetic, mixed float widths, non-float
operands, and non-`bool` destinations fail closed with `.unsupported`, while
uninitialized float operands fault with `.undefined`. -/
noncomputable def evalFloatBinOpRvalueV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (op : BinOp) (lhs rhs : Operand) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  if !isFloatCmpBinOp op || !MirTy.beq dstTy .bool then
    .error .unsupported
  else
    match evalOperandToSlotV2 bodyLocals locals mem lhs with
    | .error k => .error k
    | .ok (lTy, optLVal, locals1, mem1) =>
      match floatWidthOfTy? lTy with
      | none => .error .unsupported
      | some lw =>
        match optLVal with
        | none => .error .undefined
        | some lVal =>
          match evalOperandToSlotV2 bodyLocals locals1 mem1 rhs with
          | .error k => .error k
          | .ok (rTy, optRVal, locals2, mem2) =>
            match floatWidthOfTy? rTy with
            | none => .error .unsupported
            | some rw =>
              if !FloatWidth.beq lw rw then
                .error .unsupported
              else
                match optRVal with
                | none => .error .undefined
                | some rVal =>
                  match evalFloatBinOp op lw lVal rVal with
                  | .error k => .error k
                  | .ok res => .ok (res, locals2, mem2)

/-- Evaluate IEEE 754 unary negation (`UnOp.neg`) on a `MirTy.float w` operand
into `dstTy = .float w` in Profile v2. Non-`.neg` operators, non-float
operands, and destination-type mismatches fail closed with `.unsupported`,
while an uninitialized float operand faults with `.undefined`. -/
noncomputable def evalFloatUnOpRvalueV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (op : UnOp) (opnd : Operand) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  match op with
  | .neg =>
    match evalOperandToSlotV2 bodyLocals locals mem opnd with
    | .error k => .error k
    | .ok (srcTy, optVal, locals1, mem1) =>
      match floatWidthOfTy? srcTy with
      | none => .error .unsupported
      | some w =>
        if !MirTy.beq dstTy (.float w) then
          .error .unsupported
        else
          match optVal with
          | none => .error .undefined
          | some v =>
            match evalFloatUnOp .neg w v with
            | .error k => .error k
            | .ok res => .ok (res, locals1, mem1)
  | _ => .error .unsupported

/-- Compare two evaluated function-pointer values deterministically, but only
when both are provenance-free integer-derived values (`Val.scalar`).

A function pointer produced by `Rvalue.reifyFnPtr`, `ConstLit.fnPtr`, or a
`.rodata` relocation is a `Val.ptr` carrying provenance. Whether two such
pointers compare equal is not determined by the abstract machine: Miri
(`nightly-2026-05-31`) returns `false` for two reifications of the same `fn`
on most seeds and `true` on others, and LLVM identical-code folding can merge
distinct functions onto one address. A deterministic answer for those values
would therefore be unsound, so this helper fails closed with `.unsupported`
whenever either operand is not a `Val.scalar`. The demonic `{false, true}`
result for provenance-bearing `Eq`/`Ne` is supplied separately by the
statement-level choice hooks (`evalStepV2Choice`, `evalStepTbWith`), which fire
only when the deterministic step returns `.unsupported`; ordering comparisons
on provenance-bearing values remain refused. -/
noncomputable def evalFnPtrScalarCmpV2 (op : BinOp) (lVal rVal : Val) :
    Except FaultKind Val :=
  match lVal, rVal with
  | .scalar _, .scalar _ => evalBinOp op lVal rVal
  | _, _ => .error .unsupported

/-- Evaluate an equal-typed function-pointer comparison (`isFnPtrCmpOpV2`) on
`MirTy.fnPtr` operands into `.bool` in Profile v2. Both operands are evaluated
left to right; non-comparison operators, non-`bool` destinations, non-`fnPtr`
operands, operands of distinct `fnPtr` types, and provenance-bearing operands
(`evalFnPtrScalarCmpV2`) fail closed with `.unsupported`, while uninitialized
`fnPtr` operands fault with `.undefined`. -/
noncomputable def evalFnPtrCmpRvalueV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (op : BinOp) (lhs rhs : Operand) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  if !isFnPtrCmpOpV2 op || !MirTy.beq dstTy .bool then
    .error .unsupported
  else
    match evalOperandToSlotV2 bodyLocals locals mem lhs with
    | .error k => .error k
    | .ok (.fnPtr _, none, _, _) => .error .undefined
    | .ok (.fnPtr lid, some lVal, locals1, mem1) =>
      match evalOperandToSlotV2 bodyLocals locals1 mem1 rhs with
      | .error k => .error k
      | .ok (.fnPtr rid, some rVal, locals2, mem2) =>
        if !Nat.beq lid rid then
          .error .unsupported
        else
          match evalFnPtrScalarCmpV2 op lVal rVal with
          | .error k => .error k
          | .ok res => .ok (res, locals2, mem2)
      | .ok (.fnPtr _, none, _, _) => .error .undefined
      | .ok _ => .error .unsupported
    | .ok _ => .error .unsupported

/-- Evaluate a provenance-bearing function-pointer `==` or `!=` at demonic
choice `c` in Profile v2, returning `Val.bool (c == 1)` for both operators.

The abstract machine does not determine whether two provenance-bearing
function pointers are equal (see `evalFnPtrScalarCmpV2`), so the result is
quantified demonically: `ValidChoiceV2` admits `c ∈ {0, 1}` at such a
statement, and a verified property must hold for both `false` and `true`.
Operand evaluation order, typing, and initialization checks match
`evalFnPtrCmpRvalueV2`. Every operand pair that the deterministic evaluator
decides (both `Val.scalar`), every ordering operator, and every non-`bool`
destination fail closed with `.unsupported`. -/
noncomputable def evalFnPtrProvCmpRvalueV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (op : BinOp) (lhs rhs : Operand) (c : Choice) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  if !isFnPtrEqNeOpV2 op || !MirTy.beq dstTy .bool then
    .error .unsupported
  else
    match evalOperandToSlotV2 bodyLocals locals mem lhs with
    | .error k => .error k
    | .ok (.fnPtr _, none, _, _) => .error .undefined
    | .ok (.fnPtr lid, some lVal, locals1, mem1) =>
      match evalOperandToSlotV2 bodyLocals locals1 mem1 rhs with
      | .error k => .error k
      | .ok (.fnPtr rid, some rVal, locals2, mem2) =>
        if !Nat.beq lid rid || !fnPtrPairHasProvV2 lVal rVal then
          .error .unsupported
        else
          .ok (.bool (Nat.beq c 1), locals2, mem2)
      | .ok (.fnPtr _, none, _, _) => .error .undefined
      | .ok _ => .error .unsupported
    | .ok _ => .error .unsupported

/-- Non-`offset` binary operation helper for `evalRvalueV2`, matching the
`.binaryOp op lhs rhs` arm (for `op ≠ .offset`) definitionally. Primitive
operands use `evalBinOp`; when the left operand is not primitive, same-width
float comparisons (`evalFloatBinOpRvalueV2`) are tried first and then
equal-typed function-pointer comparisons (`evalFnPtrCmpRvalueV2`). The two
fallbacks are disjoint: the float path requires a `MirTy.float` left operand
and the function-pointer path requires a `MirTy.fnPtr` one. -/
noncomputable def evalBinaryOpNonOffsetV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (op : BinOp) (lhs rhs : Operand) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  match evalPrimitiveOperandV2 bodyLocals locals mem lhs with
  | .ok (lVal, locals1, mem1) =>
    match evalPrimitiveOperandV2 bodyLocals locals1 mem1 rhs with
    | .error k => .error k
    | .ok (rVal, locals2, mem2) =>
      match evalBinOp op lVal rVal with
      | .error k => .error k
      | .ok res => .ok (res, locals2, mem2)
  | .error .unsupported =>
    match evalFloatBinOpRvalueV2 bodyLocals locals mem dstTy op lhs rhs with
    | .ok res => .ok res
    | .error .unsupported =>
      evalFnPtrCmpRvalueV2 bodyLocals locals mem dstTy op lhs rhs
    | .error k => .error k
  | .error k => .error k

/-- Read ONLY the discriminant/tag bytes of an in-memory enum (`MirTy.enum`,
`MirTy.ordering`, `MirTy.option`, `MirTy.adtEnum`, or
`MirTy.recAdt _ (.adtEnum)`), leaving payload bytes untouched so
`SetDiscriminant` followed by `Discriminant` with an uninitialized payload
matches Miri (`interpret/discriminant.rs`). -/
noncomputable def readMemDiscriminantV2 (mem : MemoryState)
    (aid baseOff placeAlignLog2 : Nat) (srcTy dstTy : MirTy) :
    Except FaultKind Val :=
  match srcTy with
  | .enum ety =>
    if !MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned) then
      .error .unsupported
    else
      match layoutOfTyV2 srcTy with
      | none => .error .unsupported
      | some lay =>
        match readBytes mem ⟨aid, baseOff⟩ lay.size
            (Nat.min placeAlignLog2 lay.alignLog2) with
        | .error k => .error k
        | .ok bs =>
          match decodeValV2 profileV2TargetEndian srcTy bs with
          | .error k => .error k
          | .ok optV =>
            match evalDiscriminantOfVal ety optV [] mem with
            | .error k => .error k
            | .ok (v, _, _) => .ok v
  | .ordering =>
    if !MirTy.beq dstTy (.int .i8 true) then
      .error .unsupported
    else
      match readBytes mem ⟨aid, baseOff⟩ 1 0 with
      | .error k => .error k
      | .ok bs =>
        match decodeValV2 profileV2TargetEndian .ordering bs with
        | .error k => .error k
        | .ok optV =>
          match evalOrderingDiscriminantOfVal optV [] mem with
          | .error k => .error k
          | .ok (v, _, _) => .ok v
  | .option inner =>
    if !MirTy.beq dstTy (.int .isize true) then
      .error .unsupported
    else
      match layoutOfTyV2 (.option inner), findAllocation aid mem.allocations with
      | none, _ => .error .unsupported
      | some _, none => .error .undefined
      | some _, some a =>
        if !a.live || !isAligned a baseOff placeAlignLog2 then
          .error .undefined
        else
          match inner with
          | .bool | .unit =>
            match readBytes mem ⟨aid, baseOff⟩ 1 0 with
            | .error k => .error k
            | .ok bs =>
              match decodeValV2 profileV2TargetEndian (.option inner) bs with
              | .error k => .error k
              | .ok optV =>
                match evalOptionDiscriminantOfVal optV [] mem with
                | .error k => .error k
                | .ok (v, _, _) => .ok v
          | .box _ =>
            match readBytes mem ⟨aid, baseOff⟩ 8 (Nat.min placeAlignLog2 3) with
            | .error k => .error k
            | .ok tagBytes =>
              if isAllZeroNoProv tagBytes then
                .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
              else
                match initBytes? tagBytes, readPtrProv? tagBytes with
                | some raw, some prov =>
                  if prov.isNone &&
                      Nat.beq (decodeUInt profileV2TargetEndian raw) 0 then
                    .error .undefined
                  else
                    .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
                | _, _ => .error .undefined
          | .vec _ =>
            let effAlign :=
              Nat.min (restrictAlignForOffsetV2 placeAlignLog2 vecCapOffsetV2) 3
            match readBytes mem ⟨aid, baseOff + vecCapOffsetV2⟩ 8 effAlign with
            | .error k => .error k
            | .ok tagBytes =>
              match initBytes? tagBytes with
              | none => .error .undefined
              | some raw =>
                let capNat := decodeUInt profileV2TargetEndian raw
                if Nat.beq capNat vecNoneNicheV2 then
                  .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
                else if Nat.blt capNat isizeMaxBytes then
                  .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
                else
                  .error .undefined
          | _ =>
            if !isSizedNoRefV2Ty inner || !isOptionPayloadSupportedV2 inner then
              .error .unsupported
            else
              match layoutOfTyV2 inner with
              | none => .error .unsupported
              | some lay =>
                let tagSz := Nat.pow 2 lay.alignLog2
                let effAlign := Nat.min placeAlignLog2 lay.alignLog2
                match readBytes mem ⟨aid, baseOff⟩ tagSz effAlign with
                | .error k => .error k
                | .ok tagBytes =>
                  match initBytes? tagBytes with
                  | none => .error .undefined
                  | some raw =>
                    let tv := decodeUInt profileV2TargetEndian raw
                    if Nat.beq tv 0 then
                      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
                    else if Nat.beq tv 1 then
                      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
                    else
                      .error .undefined
  | .adtEnum l vs | .recAdt _ (.adtEnum l vs) =>
    match layoutOfTyV2 srcTy with
    | none => .error .unsupported
    | some _ =>
      if !MirTy.beq dstTy (.int l.discrWidth l.discrSigned) then
        .error .unsupported
      else
        match l.encoding with
        | .empty => .error .undefined
        | .single =>
          match getElem? vs l.tagValidStart with
          | none => .error .unsupported
          | some vStruct =>
            if !isInhabitedV2Ty vStruct then
              .error .undefined
            else
              match getElem? l.discriminants l.tagValidStart with
              | some d =>
                .ok (.scalar ⟨l.discrWidth, l.discrSigned,
                  truncateBits l.discrWidth (BitVec.ofNat 128 d)⟩)
              | none => .error .unsupported
        | _ =>
          match findAllocation aid mem.allocations with
          | none => .error .undefined
          | some a =>
            if !a.live || !isAligned a baseOff placeAlignLog2 then
              .error .undefined
            else
              let tagSz := l.tagWidth.byteSize
              let effTagAlign :=
                Nat.min (restrictAlignForOffsetV2 placeAlignLog2 l.tagOffset)
                  (intLayout l.tagWidth).alignLog2
              match readBytes mem ⟨aid, baseOff + l.tagOffset⟩ tagSz effTagAlign with
              | .error k => .error k
              | .ok tagBytes =>
                match adtDecodeTagBytesV2 profileV2TargetEndian l tagBytes with
                | .error k => .error k
                | .ok none => .error .undefined
                | .ok (some vi) =>
                  match getElem? vs vi with
                  | none => .error .unsupported
                  | some vStruct =>
                    if !isInhabitedV2Ty vStruct then
                      .error .undefined
                    else
                      match getElem? l.discriminants vi with
                      | some d =>
                        .ok (.scalar ⟨l.discrWidth, l.discrSigned,
                          truncateBits l.discrWidth (BitVec.ofNat 128 d)⟩)
                      | none => .error .unsupported
  | _ => .error .unsupported

/-- Read the discriminant of a projected memory-backed place (`*p`, `(*p).f`,
`(*slice)[i]`, or an indirect local's projected field) using tag-only reads
(`readMemDiscriminantV2`), returning `.ok none` when `place` is a projected
immediate local so the caller falls back to `readPlaceV2`. -/
noncomputable def readProjMemDiscriminantV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy)
    (place : Place) : Except FaultKind (Option Val) :=
  match getElem? bodyLocals place.localId, getElem? locals place.localId with
  | some _, some .dead => .error .undefined
  | some baseTy, some slot =>
    match resolveIndexProjsV2 bodyLocals locals mem place.projection with
    | .error k => .error k
    | .ok projs' =>
      match projs' with
      | .deref :: rest =>
        match baseTy with
        | .ref _ pt | .rawPtr _ pt =>
          let isRef := match baseTy with | .ref _ _ => true | _ => false
          let ptrRes : Except FaultKind (Option Val) :=
            match slot with
            | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
            | .immediate optVal => .ok optVal
            | .indirect mplace => loadIndirectV2 mem baseTy mplace
          match ptrRes with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some (.slicePtr p len)) =>
            match pt with
            | .slice elem =>
              match sliceElemAddrV2 mem elem p len.toNat rest with
              | .error k => .error k
              | .ok (leafTy, aid, off) =>
                match layoutOfTyV2 leafTy with
                | none => .error .unsupported
                | some leafLay =>
                  let effAlign :=
                    (underAlignedPlaceAlignV2 baseTy (.deref :: rest)).getD leafLay.alignLog2
                  match readMemDiscriminantV2 mem aid off effAlign leafTy dstTy with
                  | .error k => .error k
                  | .ok v => .ok (some v)
            | _ => .error .unsupported
          | .ok (some (.ptr pv)) =>
            match layoutOfTyV2 pt with
            | none => .error .unsupported
            | some ptLay =>
              match pv.allocId with
              | none => .ok none
              | some aid =>
                match projectMemoryPlaceV2 mem aid pv.offsetBytes.toNat pt [] rest with
                | .error k => .error k
                | .ok (leafTy, off) =>
                  match layoutOfTyV2 leafTy, findAllocation aid mem.allocations with
                  | none, _ => .error .unsupported
                  | _, none => .error .undefined
                  | some leafLay, some a =>
                    let bad :=
                      !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                      (isRef && (!rest.isEmpty || Nat.blt 0 ptLay.size) &&
                        (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                      (!isRef && Nat.blt 0 leafLay.size && !a.live) ||
                      !Nat.blt off (Nat.pow 2 64) ||
                      (!isRef && Nat.blt pv.offsetBytes.toNat off &&
                        (!a.live || !isInBounds a off leafLay.size))
                    if bad then
                      .error .undefined
                    else
                      let effAlign :=
                        (underAlignedPlaceAlignV2 baseTy (.deref :: rest)).getD leafLay.alignLog2
                      match readMemDiscriminantV2 mem aid off effAlign leafTy dstTy with
                      | .error k => .error k
                      | .ok v => .ok (some v)
          | .ok (some _) => .error .unsupported
        | _ => .error .unsupported
      | projs =>
        match slot with
        | .indirect mp =>
          match projectMemoryPlaceV2 mem mp.allocId mp.offset baseTy [] projs with
          | .error k => .error k
          | .ok (leafTy, off) =>
            match layoutOfTyV2 leafTy with
            | none => .error .unsupported
            | some leafLay =>
              let effAlign :=
                (underAlignedPlaceAlignV2 baseTy projs).getD leafLay.alignLog2
              match readMemDiscriminantV2 mem mp.allocId off effAlign leafTy dstTy with
              | .error k => .error k
              | .ok v => .ok (some v)
        | _ => .ok none
  | _, _ => .error .unsupported

/-- Evaluate an `Rvalue` in Profile v2.

The Profile v2 arms correspond to rustc as follows (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`).

- `.useRetag` is `Use(op, WithRetag::Yes)`
  (`compiler/rustc_middle/src/mir/syntax.rs:1364-1365`):

  > "/// Yields the operand unchanged, except for a potential retag.
  > Use(Operand<'tcx>, WithRetag),"

  Profile v2 does not model Stacked or Tree Borrows tags. Instead it
  re-validates every contained reference (`refsValidInMem`). A copied
  reference is produced and considered live
  (`src/behavior-considered-undefined.md:44-45`):

  > "  * Each time a reference or box is dereferenced or reborrowed, it is
  >     considered live.
  >   * Each time a reference or box is passed to or returned from a function,
  >     it is considered live."

  This under-approximates aliasing UB (see `BodyVerifiedV2`) and
  over-approximates validity UB by requiring initialized pointees.
- `.binaryOp .offset` is `BinOp::Offset` on a raw pointer whose result type
  equals the left operand type (see `evalPtrOffsetV2`).
- `.unaryOp .ptrMetadata` is `UnOp::PtrMetadata`
  (`compiler/rustc_middle/src/mir/syntax.rs:1608-1611`):

  > "Gets the metadata `M` from a `*const`/`*mut`/`&`/`&mut` to `impl
  > Pointee<Metadata = M>`.
  >
  > For example, this will give a `()` from `*const i32`, a `usize` from `&mut
  > [u8]`, or a `ptr::DynMetadata<dyn Foo>` (internally a pointer) from a `*mut
  > dyn Foo`."

  The interpreter returns the slice metadata, or `ImmTy::uninit` of `()` for
  thin pointers
  (`compiler/rustc_const_eval/src/interpret/operator.rs:487-500`). Lean
  returns `.unit` for thin pointers, which is equivalent for a ZST. For
  reference operands Lean also re-checks `refValidInMem`, which is
  conservative.
- `.cast .ptrToPtr` is `CastKind::PtrToPtr` (see `evalPtrToPtrCastV2`).
- `.cast .boxAsRef` is the shared dereference `&*b` of a `Box` (see
  `evalCastKindV2`).
- `.cast .transmute` is `CastKind::Transmute` across equal-size plain data
  types, same-width raw pointers (excluding `*const` to `*mut`), same-extent
  shared references, or `CoerceShared` struct reborrows (see
  `evalBitsTransmuteV2` and `evalTransmuteV2`).
- `.unaryOp .neg` on `MirTy.float w` flips solely the IEEE 754 sign bit
  (`evalFloatUnOpRvalueV2` / `evalFloatUnOp`), and `.binaryOp` comparisons
  (`.eq`, `.ne`, `.lt`, `.le`, `.gt`, `.ge`) on same-width `MirTy.float w`
  operands implement IEEE 754 partial-order comparison into `bool`
  (`evalFloatBinOpRvalueV2` / `evalFloatBinOp`). Float arithmetic remains
  unsupported.
- `.cast .intToPtr` is `CastKind::PointerWithExposedProvenance` from any
  integer type to a thin raw pointer. The integer is first cast to `usize`
  (`cast_from_int_like`), then `findExposedAllocAt` checks live exposed
  allocations whose closed `[base, base + size]` footprint contains `addr`.
  When no exposed allocation matches (including whenever `exposedAllocs = []`),
  the result has `none` provenance (`Pointer::without_provenance(addr)`).
  In Profile v2 (which has no borrow tracker), reconstituting a `*mut` pointer
  from an allocation exposed only as `*const` fails closed with `.unsupported`
  so an immutable binding cannot be mutated through an expose/reconstitute
  round-trip.
- `.cast .ptrToInt` is `CastKind::PointerExposeProvenance` from a thin raw
  pointer to any integer type (see `evalPtrToIntCastV2`).
- `.ref`, `.addressOf`, and `.fakeAddressOf` are `Rvalue::Ref` and
  `Rvalue::RawPtr` (see `evalRefRvalueV2`, `evalAddressOfRvalueV2`, and
  `evalFakeAddressOfRvalueV2`).
- `.aggregateTuple []` into `.unit` evaluates to `Val.unit`; as a ZST
  aggregate write it stores zero bytes (no memory write).
- `.aggregateRangeTo` and `.aggregateRangeFrom` construct the one-field
  `core::ops::RangeTo { end }` and `RangeFrom { start }` with `Idx = usize`
  (field layout quoted at `MirTy.rangeTo`).
- `.aggregateAdtEnum (.enum ety) vi []` constructs variant `vi` of a
  fieldless enum (see `evalFieldlessEnumAggregateV2`).
- `.aggregateOrdering tagBits` constructs `core::cmp::Ordering` from its
  `#[repr(i8)]` discriminant bit pattern (`255` = `Less`, `0` = `Equal`,
  `1` = `Greater`, matching `library/core/src/cmp.rs:400-415`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`); any other bit pattern fails
  closed with `.unsupported`. -/
noncomputable def evalRvalueV2 (bodyLocals : List MirTy) (locals : List LocalSlot)
    (mem : MemoryState) (dstTy : MirTy) (rv : Rvalue)
    (vtables : List VTableDesc := []) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  match rv with
  | .use opnd =>
    match evalOperandToSlotV2 bodyLocals locals mem opnd with
    | .error k => .error k
    | .ok (srcTy, optVal, locals1, mem1) =>
      if !MirTy.beq srcTy dstTy then
        .error .unsupported
      else
        match optVal with
        | some v => .ok (v, locals1, mem1)
        | none => .error .undefined
  | .useRetag opnd =>
    match evalOperandToSlotV2 bodyLocals locals mem opnd with
    | .error k => .error k
    | .ok (srcTy, optVal, locals1, mem1) =>
      if !MirTy.beq srcTy dstTy then
        .error .unsupported
      else
        match optVal with
        | none => .error .undefined
        | some v =>
          if !(if !tyHasDynV2 srcTy then
                refsValidInMem mem1 srcTy v
               else
                refsValidInMemWithVTables vtables mem1 srcTy v) then
            .error .undefined
          else
            .ok (v, locals1, mem1)
  | .binaryOp .offset lhs rhs =>
    match evalOperandToSlotV2 bodyLocals locals mem lhs with
    | .error k => .error k
    | .ok (lhsTy, optLhsVal, locals1, mem1) =>
      match optLhsVal with
      | none => .error .undefined
      | some (.ptr p) =>
        match lhsTy with
        | .rawPtr _ pt =>
          if isUnsizedTy pt || !MirTy.beq dstTy lhsTy then
            .error .unsupported
          else
            match layoutOfTyV2 pt with
            | none => .error .unsupported
            | some lay =>
              match evalOperandToSlotV2 bodyLocals locals1 mem1 rhs with
              | .error k => .error k
              | .ok (_, none, _, _) => .error .undefined
              | .ok (.int .isize _, some rVal, locals2, mem2) =>
                match evalPtrOffsetV2 mem2 lay.size p rVal with
                | .error k => .error k
                | .ok res => .ok (res, locals2, mem2)
              | .ok (_, some _, _, _) => .error .unsupported
        | _ => .error .unsupported
      | some _ => .error .unsupported
  | .binaryOp op lhs rhs =>
    match evalPrimitiveOperandV2 bodyLocals locals mem lhs with
    | .ok (lVal, locals1, mem1) =>
      match evalPrimitiveOperandV2 bodyLocals locals1 mem1 rhs with
      | .error k => .error k
      | .ok (rVal, locals2, mem2) =>
        match evalBinOp op lVal rVal with
        | .error k => .error k
        | .ok res => .ok (res, locals2, mem2)
    | .error .unsupported =>
      match evalFloatBinOpRvalueV2 bodyLocals locals mem dstTy op lhs rhs with
      | .ok res => .ok res
      | .error .unsupported =>
        evalFnPtrCmpRvalueV2 bodyLocals locals mem dstTy op lhs rhs
      | .error k => .error k
    | .error k => .error k
  | .unaryOp .ptrMetadata opnd =>
    match evalOperandToSlotV2 bodyLocals locals mem opnd with
    | .error k => .error k
    | .ok (_, none, _, _) => .error .undefined
    | .ok (srcTy, some val, locals1, mem1) =>
      match srcTy, val with
      | .ref srcMut (.slice elem), .slicePtr p len =>
        if !MirTy.beq dstTy (.int .isize false) then
          .error .unsupported
        else
          match refValidInMem mem1 srcMut (.slice elem) (.slicePtr p len) with
          | .error k => .error k
          | .ok () =>
            .ok (.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
              locals1, mem1)
      | .ref srcMut .str, .slicePtr p len =>
        if !MirTy.beq dstTy (.int .isize false) then
          .error .unsupported
        else
          match refValidInMem mem1 srcMut .str (.slicePtr p len) with
          | .error k => .error k
          | .ok () =>
            .ok (.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
              locals1, mem1)
      | .rawPtr _ (.slice _), .slicePtr _ len =>
        if !MirTy.beq dstTy (.int .isize false) then
          .error .unsupported
        else
          .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
            locals1, mem1)
      -- The metadata of a raw `*const str` / `*mut str` is its byte length,
      -- read without `refValidInMem`: a raw pointer need not be
      -- dereferenceable or point at UTF-8.
      | .rawPtr _ .str, .slicePtr _ strLen =>
        if !MirTy.beq dstTy (.int .isize false) then
          .error .unsupported
        else
          .ok (.scalar ⟨.isize, false,
            truncateBits .isize (BitVec.ofNat 128 strLen.toNat)⟩,
            locals1, mem1)
      | .ref srcMut (.dynTrait traitId), .dynPtr p vtId =>
        if !MirTy.beq dstTy (.dynMetadata traitId) then
          .error .unsupported
        else
          match refValidInMemWithVTables vtables mem1 srcMut
              (.dynTrait traitId) (.dynPtr p vtId) with
          | .error k => .error k
          | .ok () => .ok (.dynMeta vtId, locals1, mem1)
      | .rawPtr _ (.dynTrait traitId), .dynPtr _ vtId =>
        if !MirTy.beq dstTy (.dynMetadata traitId) then
          .error .unsupported
        else
          match getElem? vtables vtId with
          | none => .error .undefined
          | some vt =>
            if !Nat.beq vt.traitId traitId then
              .error .undefined
            else
              .ok (.dynMeta vtId, locals1, mem1)
      | .ref srcMut pt, .ptr p =>
        if isUnsizedTy pt || !MirTy.beq dstTy .unit then
          .error .unsupported
        else
          match refValidInMem mem1 srcMut pt (.ptr p) with
          | .error k => .error k
          | .ok () => .ok (.unit, locals1, mem1)
      | .rawPtr _ pt, .ptr _ =>
        if isUnsizedTy pt || !MirTy.beq dstTy .unit then
          .error .unsupported
        else
          .ok (.unit, locals1, mem1)
      | _, _ => .error .unsupported
  | .unaryOp op opnd =>
    match evalPrimitiveOperandV2 bodyLocals locals mem opnd with
    | .ok (v, locals1, mem1) =>
      match evalUnOp op v with
      | .error k => .error k
      | .ok res => .ok (res, locals1, mem1)
    | .error .unsupported =>
      evalFloatUnOpRvalueV2 bodyLocals locals mem dstTy op opnd
    | .error k => .error k
  | .cast .intToInt opnd castTy =>
    match evalOperandToSlotV2 bodyLocals locals mem opnd with
    | .error k => .error k
    | .ok (srcTy, optCastVal, locals1, mem1) =>
      if !isIntLikeTy srcTy || !MirTy.beq dstTy castTy then
        .error .unsupported
      else
        match optCastVal with
        | some castV =>
          match evalIntToIntCast castV castTy with
          | .error k => .error k
          | .ok res => .ok (res, locals1, mem1)
        | none => .error .undefined
  | .cast .ptrToPtr opnd castTy =>
    if !MirTy.beq dstTy castTy then
      .error .unsupported
    else
      match evalOperandToSlotV2 bodyLocals locals mem opnd with
      | .error k => .error k
      | .ok (_, none, _, _) => .error .undefined
      | .ok (srcTy, some v, locals1, mem1) =>
        match evalPtrToPtrCastV2 srcTy v castTy with
        | .error k => .error k
        | .ok res => .ok (res, locals1, mem1)
  | .cast .intToPtr opnd castTy =>
    if !MirTy.beq dstTy castTy then
      .error .unsupported
    else
      match castTy with
      | .rawPtr castMut pt =>
        if isUnsizedTy pt then
          .error .unsupported
        else
          match evalOperandToSlotV2 bodyLocals locals mem opnd with
          | .error k => .error k
          | .ok (.int .isize false, some (.scalar sv), locals1, mem1) =>
            match findExposedAllocAt mem1 sv.bits.toNat with
            | none =>
              .ok (.ptr ⟨none, UInt64.ofNat sv.bits.toNat, .isize⟩, locals1, mem1)
            | some (aid, off, expMut) =>
              if Mutability.beq castMut .mut && Mutability.beq expMut .shared then
                .error .unsupported
              else
                .ok (.ptr ⟨some aid, UInt64.ofNat off, .isize⟩, locals1, mem1)
          | .ok (.int _ _, some (.scalar sv), locals1, mem1) =>
            match evalIntToIntCast (.scalar sv) (.int .isize false) with
            | .error k => .error k
            | .ok (.scalar usv) =>
              match findExposedAllocAt mem1 usv.bits.toNat with
              | none =>
                .ok (.ptr ⟨none, UInt64.ofNat usv.bits.toNat, .isize⟩, locals1, mem1)
              | some (aid, off, expMut) =>
                if Mutability.beq castMut .mut && Mutability.beq expMut .shared then
                  .error .unsupported
                else
                  .ok (.ptr ⟨some aid, UInt64.ofNat off, .isize⟩, locals1, mem1)
            | .ok _ => .error .unsupported
          | .ok (_, none, _, _) => .error .undefined
          | .ok (_, _, _, _) => .error .unsupported
      | _ => .error .unsupported
  | .cast .ptrToInt opnd castTy =>
    if !MirTy.beq dstTy castTy then
      .error .unsupported
    else
      match evalOperandToSlotV2 bodyLocals locals mem opnd with
      | .error k => .error k
      | .ok (_, none, _, _) => .error .undefined
      | .ok (srcTy, some v, locals1, mem1) =>
        match evalPtrToIntCastV2 mem1 srcTy v castTy with
        | .error k => .error k
        | .ok (res, mem2) => .ok (res, locals1, mem2)
  | .cast .unsize opnd castTy =>
    if !MirTy.beq dstTy castTy then
      .error .unsupported
    else
      match evalOperandToSlotV2 bodyLocals locals mem opnd with
      | .error k => .error k
      | .ok (_, none, _, _) => .error .undefined
      | .ok (srcTy, some v, locals1, mem1) =>
        match srcTy, castTy, v with
        | .ref srcMut (.array srcElem len), .ref dstMut (.slice dstElem), .ptr p =>
          if !MirTy.beq srcElem dstElem || !Nat.blt len (Nat.pow 2 64) then
            .error .unsupported
          else if Mutability.beq srcMut .shared &&
              Mutability.beq dstMut .mut then
            .error .undefined
          else
            match refValidInMem mem1 srcMut (.array srcElem len) (.ptr p) with
            | .error k => .error k
            | .ok () =>
              let sv : Val := .slicePtr p (UInt64.ofNat len)
              match refValidInMem mem1 dstMut (.slice dstElem) sv with
              | .error k => .error k
              | .ok () => .ok (sv, locals1, mem1)
        | .rawPtr srcMut (.array srcElem len),
          .rawPtr dstMut (.slice dstElem), .ptr p =>
          if !MirTy.beq srcElem dstElem || !Nat.blt len (Nat.pow 2 64) then
            .error .unsupported
          else if Mutability.beq srcMut .shared &&
              Mutability.beq dstMut .mut then
            .error .undefined
          else
            .ok (.slicePtr p (UInt64.ofNat len), locals1, mem1)
        | .ref srcMut (.dynTrait srcTid),
          .ref dstMut (.dynTrait dstTid), .dynPtr p vtId =>
          if !Nat.beq srcTid dstTid then
            .error .unsupported
          else if Mutability.beq srcMut .shared &&
              Mutability.beq dstMut .mut then
            .error .undefined
          else
            match refValidInMemWithVTables vtables mem1 srcMut
                (.dynTrait srcTid) (.dynPtr p vtId) with
            | .error k => .error k
            | .ok () =>
              match refValidInMemWithVTables vtables mem1 dstMut
                  (.dynTrait dstTid) (.dynPtr p vtId) with
              | .error k => .error k
              | .ok () => .ok (.dynPtr p vtId, locals1, mem1)
        | .rawPtr srcMut (.dynTrait srcTid),
          .rawPtr dstMut (.dynTrait dstTid), .dynPtr p vtId =>
          if !Nat.beq srcTid dstTid then
            .error .unsupported
          else if Mutability.beq srcMut .shared &&
              Mutability.beq dstMut .mut then
            .error .undefined
          else
            match getElem? vtables vtId with
            | none => .error .undefined
            | some vt =>
              if !Nat.beq vt.traitId srcTid then
                .error .undefined
              else
                .ok (.dynPtr p vtId, locals1, mem1)
        | .ref srcMut srcPt, .ref dstMut (.dynTrait traitId), .ptr p =>
          if isUnsizedTy srcPt then
            .error .unsupported
          else if Mutability.beq srcMut .shared &&
              Mutability.beq dstMut .mut then
            .error .undefined
          else
            match refValidInMem mem1 srcMut srcPt (.ptr p) with
            | .error k => .error k
            | .ok () =>
              match findVTableIdV2 vtables traitId srcPt with
              | none => .error .unsupported
              | some vtId =>
                let dv : Val := .dynPtr p vtId
                match refValidInMemWithVTables vtables mem1 dstMut
                    (.dynTrait traitId) dv with
                | .error k => .error k
                | .ok () => .ok (dv, locals1, mem1)
        | .rawPtr srcMut srcPt, .rawPtr dstMut (.dynTrait traitId), .ptr p =>
          if isUnsizedTy srcPt then
            .error .unsupported
          else if Mutability.beq srcMut .shared &&
              Mutability.beq dstMut .mut then
            .error .undefined
          else
            match findVTableIdV2 vtables traitId srcPt with
            | none => .error .unsupported
            | some vtId =>
              match getElem? vtables vtId with
              | none => .error .unsupported
              | some vt =>
                if !isDynV2ConcreteTyCore vt.concreteTy then
                  .error .unsupported
                else
                  .ok (.dynPtr p vtId, locals1, mem1)
        | _, _, _ => .error .unsupported
  | .cast .transmute opnd castTy =>
    if !MirTy.beq dstTy castTy then
      .error .unsupported
    else
      match evalOperandToSlotV2 bodyLocals locals mem opnd with
      | .error k => .error k
      | .ok (_, none, _, _) => .error .undefined
      | .ok (srcTy, some v, locals1, mem1) =>
        match evalTransmuteV2 mem1 srcTy v castTy with
        | .error k => .error k
        | .ok res => .ok (res, locals1, mem1)
  | .cast .boxAsRef opnd castTy =>
    match evalOperandToSlotV2 bodyLocals locals mem opnd with
    | .error k => .error k
    | .ok (_, none, _, _) => .error .undefined
    | .ok (srcTy, some val, locals1, mem1) =>
      match evalCastKindV2 mem1 dstTy srcTy val castTy with
      | .error k => .error k
      | .ok res => .ok (res, locals1, mem1)
  | .cast .unsafeFnPointer opnd castTy =>
    match castTy with
    | .fnPtr _ =>
      if !MirTy.beq dstTy castTy then
        .error .unsupported
      else
        match evalOperandToSlotV2 bodyLocals locals mem opnd with
        | .error k => .error k
        | .ok (_, none, _, _) => .error .undefined
        | .ok (.fnPtr _, some val, locals1, mem1) =>
          if checkValV2 val castTy then
            .ok (val, locals1, mem1)
          else
            .error .undefined
        | .ok (_, some _, _, _) => .error .unsupported
    | _ => .error .unsupported
  | .reifyFnPtr callee opnd castTy =>
    match castTy with
    | .fnPtr _ =>
      if !MirTy.beq dstTy castTy || !Nat.blt (callee + 1) (Nat.pow 2 64) then
        .error .unsupported
      else
        match evalOperandToSlotV2 bodyLocals locals mem opnd with
        | .error k => .error k
        | .ok (_, none, _, _) => .error .undefined
        | .ok (.fnDef _, some .unit, locals1, mem1) =>
          .ok (.ptr ⟨some 0, UInt64.ofNat (callee + 1), .isize⟩, locals1, mem1)
        | .ok (_, some _, _, _) => .error .unsupported
    | _ => .error .unsupported
  | .discriminant place =>
    if !place.projection.isEmpty then
      match readPlaceV2 bodyLocals locals mem false place with
      | .error k =>
        match readProjMemDiscriminantV2 bodyLocals locals mem dstTy place with
        | .error k' => .error k'
        | .ok (some v) => .ok (v, locals, mem)
        | .ok none => .error k
      | .ok (srcTy, optVal, locals1, mem1) =>
        match (match optVal with
            | some _ => Except.ok none
            | none => readProjMemDiscriminantV2 bodyLocals locals mem dstTy place) with
        | .error k => .error k
        | .ok (some v) => .ok (v, locals, mem)
        | .ok none =>
          match srcTy with
          | .enum ety =>
            if !MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned) then
              .error .unsupported
            else
              evalDiscriminantOfVal ety optVal locals1 mem1
          | .ordering =>
            if !MirTy.beq dstTy (.int .i8 true) then
              .error .unsupported
            else
              evalOrderingDiscriminantOfVal optVal locals1 mem1
          | .option _ =>
            if !MirTy.beq dstTy (.int .isize true) then
              .error .unsupported
            else
              evalOptionDiscriminantOfVal optVal locals1 mem1
          | .adtEnum l _ | .recAdt _ (.adtEnum l _) =>
            evalAdtDiscriminantOfVal l dstTy optVal locals1 mem1
          | _ => .error .unsupported
    else
      match getElem? bodyLocals place.localId, getElem? locals place.localId with
      | some _, some .dead => .error .undefined
      | some srcTy, some (.immediate optVal) =>
        match srcTy with
        | .enum ety =>
          if !MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned) then
            .error .unsupported
          else
            evalDiscriminantOfVal ety optVal locals mem
        | .ordering =>
          if !MirTy.beq dstTy (.int .i8 true) then
            .error .unsupported
          else
            evalOrderingDiscriminantOfVal optVal locals mem
        | .option _ =>
          if !MirTy.beq dstTy (.int .isize true) then
            .error .unsupported
          else
            evalOptionDiscriminantOfVal optVal locals mem
        | .adtEnum l _ | .recAdt _ (.adtEnum l _) =>
          evalAdtDiscriminantOfVal l dstTy optVal locals mem
        | _ => .error .unsupported
      | some srcTy, some (.indirect mplace) =>
        match layoutOfTyV2 srcTy with
        | none => .error .unsupported
        | some lay =>
          match readMemDiscriminantV2 mem mplace.allocId mplace.offset lay.alignLog2
              srcTy dstTy with
          | .error k => .error k
          | .ok v => .ok (v, locals, mem)
      | some srcTy, some (.movedEnumDiscr vi) =>
        -- After `move ((_k as V).f)`, drop elaboration selects
        -- `DropStyle::Open`
        -- (`compiler/rustc_mir_transform/src/elaborate_drops.rs:187-192`,
        -- `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), which
        -- dispatches through `open_drop_for_adt_contents` /
        -- `open_drop_for_multivariant` to `adt_switch_block`
        -- (`compiler/rustc_mir_transform/src/elaborate_drop.rs:829-831`,
        -- `948-968`, same pin):
        --
        -- > // If there are multiple variants, then if something
        -- > // is present within the enum the discriminant, tracked
        -- > // by the rest path, must be initialized.
        -- > ...
        -- > let discr_rv = Rvalue::Discriminant(self.place);
        -- > let switch_block = self.new_block_with_statements(
        -- >     unwind,
        -- >     vec![self.assign(discr, discr_rv)],
        --
        -- Reconciling with the UCG#188 fail-closed rationale on `readPlaceV2`
        -- (`move` of a `.deref` place): a `.deref` move could change
        -- caller-visible bytes observed by `extractCallerMemory`, so failing
        -- closed avoids picking between deinitialization and copy semantics
        -- across the caller boundary. Here `_k` is a non-address-taken
        -- immediate local (never visible in `extractCallerMemory`), every
        -- payload read, move, borrow, or drop still faults, and `rustc` itself
        -- emits this `Rvalue::Discriminant` read even for niche-encoded enums
        -- such as `Option<Box<T>>`, relying on the pinned compiler's current
        -- Miri and codegen behavior ("Currently (both in Miri and codegen) it
        -- has no effect at all unless it appears in an argument to `Call`",
        -- `compiler/rustc_middle/src/mir/syntax.rs:1316-1318`, same pin). Any
        -- future UCG#188 change that deinitialized moved niche bytes would
        -- also require `rustc` to change `elaborate_drop.rs` and would be
        -- re-audited when advancing the pinned toolchain SHA.
        --
        -- The moved payload is uninitialized and unreadable, while the variant
        -- discriminant recorded in `.movedEnumDiscr vi` remains valid.
        match srcTy with
        | .option _ =>
          if !MirTy.beq dstTy (.int .isize true) ||
              !(Nat.beq vi 0 || Nat.beq vi 1) then
            .error .unsupported
          else
            .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 vi⟩, locals, mem)
        | .adtEnum l _ | .recAdt _ (.adtEnum l _) =>
          if MirTy.beq dstTy (.int l.discrWidth l.discrSigned) then
            match getElem? l.discriminants vi with
            | some d =>
              .ok (.scalar ⟨l.discrWidth, l.discrSigned,
                truncateBits l.discrWidth (BitVec.ofNat 128 d)⟩, locals, mem)
            | none => .error .unsupported
          else
            .error .unsupported
        | _ => .error .unsupported
      | _, _ => .error .unsupported
  | .ref reqMut place => evalRefRvalueV2 bodyLocals locals mem dstTy reqMut place vtables
  | .addressOf reqMut place => evalAddressOfRvalueV2 bodyLocals locals mem dstTy reqMut place
  | .fakeAddressOf place =>
    evalFakeAddressOfRvalueV2 bodyLocals locals mem dstTy place vtables
  | .aggregateTuple fields =>
    match dstTy with
    | .unit =>
      if fields.isEmpty then
        .ok (.unit, locals, mem)
      else
        .error .unsupported
    | .tuple fieldTys =>
      match evalArgOperandsV2 bodyLocals locals mem fields with
      | .error k => .error k
      | .ok (typedVals, locals1, mem1) =>
        let vs := argValues typedVals
        if !checkValV2List vs fieldTys then
          .error .unsupported
        else
          .ok (.tuple vs, locals1, mem1)
    | _ => .error .unsupported
  | .aggregateArray elemTy elems =>
    match dstTy with
    | .array dstElem dstLen =>
      if !MirTy.beq elemTy dstElem || !Nat.beq elems.length dstLen then
        .error .unsupported
      else
        match evalArgOperandsV2 bodyLocals locals mem elems with
        | .error k => .error k
        | .ok (typedVals, locals1, mem1) =>
          let vs := argValues typedVals
          if !checkValUniformV2 (fun v => checkValV2 v dstElem) vs then
            .error .unsupported
          else
            .ok (.array vs, locals1, mem1)
    | _ => .error .unsupported
  | .repeat_ op elemTy count =>
    match dstTy with
    | .array dstElem dstLen =>
      if !MirTy.beq elemTy dstElem || !Nat.beq count dstLen then
        .error .unsupported
      else
        match evalOperandToSlotV2 bodyLocals locals mem op with
        | .error k => .error k
        | .ok (opTy, optVal, locals1, mem1) =>
          if !MirTy.beq opTy elemTy then
            .error .unsupported
          else
            match optVal with
            | none => .error .undefined
            | some v =>
              if !checkValV2 v elemTy then
                .error .unsupported
              else
                .ok (.array (List.replicate count v), locals1, mem1)
    | _ => .error .unsupported
  | .aggregateRangeTo elemTy endOp =>
    match elemTy with
    | .int .isize false =>
      if !MirTy.beq dstTy (.rangeTo (.int .isize false)) then
        .error .unsupported
      else
        match evalOperandToSlotV2 bodyLocals locals mem endOp with
        | .error k => .error k
        | .ok (.int .isize false, some (.scalar sv), locals1, mem1) =>
          .ok (.rangeTo (UInt64.ofNat sv.bits.toNat), locals1, mem1)
        | .ok (_, none, _, _) => .error .undefined
        | .ok (_, _, _, _) => .error .unsupported
    | _ => .error .unsupported
  | .aggregateRangeFrom elemTy startOp =>
    match elemTy with
    | .int .isize false =>
      if !MirTy.beq dstTy (.rangeFrom (.int .isize false)) then
        .error .unsupported
      else
        match evalOperandToSlotV2 bodyLocals locals mem startOp with
        | .error k => .error k
        | .ok (.int .isize false, some (.scalar sv), locals1, mem1) =>
          .ok (.rangeFrom (UInt64.ofNat sv.bits.toNat), locals1, mem1)
        | .ok (_, none, _, _) => .error .undefined
        | .ok (_, _, _, _) => .error .unsupported
    | _ => .error .unsupported
  | .aggregateRange elemTy startOp endOp =>
    match elemTy with
    | .int .isize false =>
      if !MirTy.beq dstTy (.range (.int .isize false)) then
        .error .unsupported
      else
        match evalOperandToSlotV2 bodyLocals locals mem startOp with
        | .error k => .error k
        | .ok (.int .isize false, some (.scalar sSv), locals1, mem1) =>
          match evalOperandToSlotV2 bodyLocals locals1 mem1 endOp with
          | .error k => .error k
          | .ok (.int .isize false, some (.scalar eSv), locals2, mem2) =>
            let s := UInt64.ofNat sSv.bits.toNat
            let e := UInt64.ofNat eSv.bits.toNat
            .ok (.range s e, locals2, mem2)
          | .ok (_, none, _, _) => .error .undefined
          | .ok (_, _, _, _) => .error .unsupported
        | .ok (_, none, _, _) => .error .undefined
        | .ok (_, _, _, _) => .error .unsupported
    | _ => .error .unsupported
  | .aggregateOption variantIdx innerTy payload =>
    if !MirTy.beq dstTy (.option innerTy) then
      .error .unsupported
    else
      match variantIdx, payload with
      | 0, none => .ok (.optionVal none, locals, mem)
      | 1, some pOp =>
        match evalOperandToSlotV2 bodyLocals locals mem pOp with
        | .error k => .error k
        | .ok (pTy, some pVal, locals1, mem1) =>
          if !MirTy.beq pTy innerTy || !checkValV2 pVal innerTy then
            .error .unsupported
          else
            .ok (.optionVal (some pVal), locals1, mem1)
        | .ok (_, none, _, _) => .error .undefined
      | _, _ => .error .unsupported
  | .aggregateStruct structTy fields =>
    match structTy with
    | .struct_ _ fieldTys =>
      if !MirTy.beq dstTy structTy then
        .error .unsupported
      else
        match evalArgOperandsV2 bodyLocals locals mem fields with
        | .error k => .error k
        | .ok (typedVals, locals1, mem1) =>
          let vs := argValues typedVals
          if !typedArgsMatchV2 typedVals fieldTys ||
              !checkValV2List vs fieldTys then
            .error .unsupported
          else
            .ok (.tuple vs, locals1, mem1)
    -- A recursive struct's fields have the types of its one-step unfolding,
    -- in which `Box<Self>` is the closed `Box<.recAdt id defn>`.
    | .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .struct_ _ fieldTys =>
        if !MirTy.beq dstTy structTy then
          .error .unsupported
        else
          match evalArgOperandsV2 bodyLocals locals mem fields with
          | .error k => .error k
          | .ok (typedVals, locals1, mem1) =>
            let vs := argValues typedVals
            if !typedArgsMatchV2 typedVals fieldTys ||
                !checkValV2List vs fieldTys then
              .error .unsupported
            else
              .ok (.tuple vs, locals1, mem1)
      | _ => .error .unsupported
    | _ => .error .unsupported
  | .aggregateUnion unionTy fieldIdx valOp =>
    match unionTy with
    | .union_ _ fs =>
      if !MirTy.beq dstTy unionTy || !isSupportedV2DataTy unionTy then
        .error .unsupported
      else
        match layoutOfTyV2 unionTy, getElem? fs fieldIdx with
        | some uLay, some fTy =>
          match evalOperandToSlotV2 bodyLocals locals mem valOp with
          | .error k => .error k
          | .ok (_, none, _, _) => .error .undefined
          | .ok (argTy, some argVal, locals1, mem1) =>
            if !MirTy.beq argTy fTy || !checkValV2 argVal fTy then
              .error .unsupported
            else
              match encodeValV2 profileV2TargetEndian fTy argVal with
              | .error k => .error k
              | .ok fBytes =>
                if !Nat.ble fBytes.length uLay.size ||
                    !unionBytesNoProv fBytes then
                  .error .unsupported
                else
                  let uBytes :=
                    fBytes ++ List.replicate (uLay.size - fBytes.length) .uninit
                  .ok (.bytes uBytes, locals1, mem1)
        | _, _ => .error .unsupported
    | _ => .error .unsupported
  | .aggregateRawPtr pointeeTy mutability dataOp metaOp =>
    if !MirTy.beq dstTy (.rawPtr mutability pointeeTy) ||
        isOverflowPairTy pointeeTy then
      .error .unsupported
    else
      match evalOperandToSlotV2 bodyLocals locals mem dataOp with
      | .error k => .error k
      | .ok (_, none, _, _) => .error .undefined
      | .ok (.rawPtr dataMut dataPt, some (.ptr p), locals1, mem1) =>
        if isUnsizedTy dataPt || !IntWidth.beq p.width .isize ||
            (Mutability.beq dataMut .shared && Mutability.beq mutability .mut) then
          .error .unsupported
        else
          match evalOperandToSlotV2 bodyLocals locals1 mem1 metaOp with
          | .error k => .error k
          | .ok (_, none, _, _) => .error .undefined
          | .ok (metaTy, some metaVal, locals2, mem2) =>
            match pointeeTy with
            | .slice elem =>
              if isUnsizedTy elem then
                .error .unsupported
              else
                match metaTy, metaVal with
                | .int .isize false, .scalar sv =>
                  if IntWidth.beq sv.width .isize && !sv.signed && sv.wf then
                    .ok (.slicePtr p (UInt64.ofNat sv.bits.toNat), locals2, mem2)
                  else
                    .error .unsupported
                | _, _ => .error .unsupported
            | .str =>
              match metaTy, metaVal with
              | .int .isize false, .scalar sv =>
                if IntWidth.beq sv.width .isize && !sv.signed && sv.wf then
                  .ok (.slicePtr p (UInt64.ofNat sv.bits.toNat), locals2, mem2)
                else
                  .error .unsupported
              | _, _ => .error .unsupported
            | _ =>
              if isUnsizedTy pointeeTy then
                .error .unsupported
              else
                match metaTy, metaVal with
                | .unit, .unit => .ok (.ptr p, locals2, mem2)
                | _, _ => .error .unsupported
      | .ok (_, some _, _, _) => .error .unsupported
  -- Variant `vi` of a payload enum holds its fields' values as the `.tuple`
  -- of its payload struct.
  | .aggregateAdtEnum enumTy vi fields =>
    match adtVariantsV2 enumTy, layoutOfTyV2 enumTy with
    | some vs, some _ =>
      match getElem? vs vi with
      | some (.struct_ _ fieldTys) =>
        if !MirTy.beq dstTy enumTy then
          .error .unsupported
        else
          match evalArgOperandsV2 bodyLocals locals mem fields with
          | .error k => .error k
          | .ok (typedVals, locals1, mem1) =>
            let vals := argValues typedVals
            if !typedArgsMatchV2 typedVals fieldTys ||
                !checkValV2List vals fieldTys then
              .error .unsupported
            else
              .ok (.adtVal vi (.tuple vals), locals1, mem1)
      | _ => .error .unsupported
    | _, _ => evalFieldlessEnumAggregateV2 locals mem dstTy enumTy vi fields
  | .aggregateOrdering tagBits =>
    if !MirTy.beq dstTy .ordering then
      .error .unsupported
    else
      match orderingOfTagBits tagBits with
      | some ord => .ok (.ordering ord, locals, mem)
      | none => .error .unsupported
  | .cast .unsupported _ _ | .unsupported => .error .unsupported


/-! ### Cluster: RvaluesV2 — Tree Borrows Rvalue Hooks -/

/-- Resolve operand with Tree Borrows read/move checks and provenance tags. -/
noncomputable def evalOperandToSlotTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb) :
    Operand →
      Except FaultKind
        (MirTy × Option Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb)
  | .copy place => readPlaceTb bodyLocals locals lTags st false place
  | .move place => readPlaceTb bodyLocals locals lTags st true place
  | .constant c =>
    match evalOperandToSlotV2 bodyLocals locals st.mem (.constant c) with
    | .error k => .error k
    | .ok (ty, optVal, locals1, mem1) =>
      match c.lit with
      | .rodataRef _ _ _ _ =>
        let st1 := tbRegisterMissingAllocs { st with mem := mem1 } mem1.allocations
        let tv :=
          match optVal with
          | Option.some v => tbStampValFromRoots st1.allocRootTags v
          | Option.none => .none
        .ok (ty, optVal, tv, locals1, lTags, st1)
      | _ => .ok (ty, optVal, .none, locals1, lTags, { st with mem := mem1 })

/-- Left-to-right argument operand evaluation under TB returning values and
tags. -/
noncomputable def evalArgOperandsTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb) :
    List Operand →
      Except FaultKind
        (List (MirTy × Val) × List TbTagVal × List LocalSlot × List TbTagVal × StateTb)
  | [] => .ok ([], [], locals, lTags, st)
  | opnd :: rest =>
    match evalOperandToSlotTb bodyLocals locals lTags st opnd with
    | .error k => .error k
    | .ok (_, Option.none, _, _, _, _) => .error .undefined
    | .ok (ty, Option.some v, tv, locals1, lTags1, st1) =>
      match evalArgOperandsTb bodyLocals locals1 lTags1 st1 rest with
      | .error k => .error k
      | .ok (vs, tvs, locals2, lTags2, st2) =>
        .ok ((ty, v) :: vs, tv :: tvs, locals2, lTags2, st2)

/-- Resolve projected place address under Tree Borrows by promoting stack
locals via `promoteLocalToMemoryTb` and projecting memory places through
`projectMemoryPlaceTb` so `.downcast` discriminant loads incur TB `.read`
checks. -/
noncomputable def placeAddrTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb)
    (localId : LocalId) (projs : List ProjectionElem) :
    Except FaultKind
      (MirTy × Mutability × PtrVal × Option Nat × List LocalSlot × List TbTagVal × StateTb) :=
  match projs with
  | .deref :: rest =>
    match getElem? bodyLocals localId, getElem? locals localId with
    | Option.some _, Option.some .dead => .error .undefined
    | Option.some baseTy, Option.some slot =>
      let baseInfo : Option (Mutability × MirTy) :=
        match baseTy with
        | .ref m pt | .rawPtr m pt => Option.some (m, pt)
        | _ => Option.none
      match baseInfo with
      | Option.none => .error .unsupported
      | Option.some (srcMut, pt) =>
        match readSlotValTb st baseTy slot ((getElem? lTags localId).getD .none) with
        | .error k => .error k
        | .ok (Option.none, _) => .error .undefined
        | .ok (Option.some (ptrVal, pTval), st1) =>
          let pTagOpt := tbExtractPtrTag? pTval
          match ptrVal with
          | .slicePtr p len =>
            match pt with
            | .slice elem =>
              match sliceElemAddrV2 st1.mem elem p len.toNat rest with
              | .error k => .error k
              | .ok (leafTy, aid, off) =>
                .ok (leafTy, srcMut, ⟨Option.some aid, UInt64.ofNat off, .isize⟩,
                  pTagOpt, locals, lTags, st1)
            | _ => .error .unsupported
          | .ptr p =>
            if isUnsizedTy pt then .error .unsupported
            else
              match layoutOfTyV2 pt, p.allocId with
              | Option.none, _ => .error .unsupported
              | Option.some _, Option.none => .error .unsupported
              | Option.some ptLay, Option.some aid =>
                let projRes : Except FaultKind (MirTy × Nat × StateTb) :=
                  match projectMemoryLayoutV2 pt rest with
                  | .ok (leafTy, subOff) =>
                    .ok (leafTy, p.offsetBytes.toNat + subOff, st1)
                  | .error _ =>
                    projectMemoryPlaceTb st1 aid pTagOpt p.offsetBytes.toNat
                      pt [] rest
                match projRes with
                | .error k => .error k
                | .ok (leafTy, off, st2) =>
                  match findAllocation aid st2.mem.allocations with
                  | Option.none => .error .undefined
                  | Option.some a =>
                    if !a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                        !isAligned a p.offsetBytes.toNat ptLay.alignLog2 then
                      .error .undefined
                    else
                      .ok (leafTy, srcMut,
                        ⟨Option.some aid, UInt64.ofNat off, .isize⟩,
                        pTagOpt, locals, lTags, st2)
          | _ => .error .unsupported
    | _, _ => .error .unsupported
  | _ =>
    match promoteLocalToMemoryTb bodyLocals locals lTags st localId with
    | .error k => .error k
    | .ok (localTy, mplace, locals1, lTags1, st1) =>
      let rootTagOpt := tbLookupRootTag mplace.allocId st1.allocRootTags
      let projRes : Except FaultKind (MirTy × Nat × StateTb) :=
        match projectMemoryLayoutV2 localTy projs with
        | .ok (leafTy, subOff) => .ok (leafTy, mplace.offset + subOff, st1)
        | .error _ =>
          projectMemoryPlaceTb st1 mplace.allocId rootTagOpt mplace.offset
            localTy [] projs
      match projRes with
      | .error k => .error k
      | .ok (leafTy, off, st2) =>
        .ok (leafTy, .mut,
          ⟨Option.some mplace.allocId, UInt64.ofNat off, .isize⟩,
          rootTagOpt, locals1, lTags1, st2)


/-- Evaluate `Rvalue.ref` under Tree Borrows (admitting reborrows through
references and raw pointers, `!Unpin` exemptions, `&dyn Trait` `VTableDesc.size`
and `RetagPermV2.sharedReadWrite`, and per-byte `UnsafeCell` freeze maps). -/
noncomputable def evalRefRvalueTb (tmeta : TbTypeMeta) (dstId : LocalId)
    (bodyLocals : List MirTy) (locals : List LocalSlot) (lTags : List TbTagVal)
    (st : StateTb) (dstTy : MirTy) (reqMut : Mutability) (place : Place)
    (vtables : List VTableDesc := []) :
    Except FaultKind (Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  let facts := lookupLocalFacts dstId tmeta.localFacts
  let ptSizeOpt := lookupPointeeSize dstId tmeta.pointeeSizes
  let finishRef (pt : MirTy) (rv : Val) (pTval : TbTagVal)
      (ls : List LocalSlot) (ts : List TbTagVal) (s : StateTb) :=
    if !MirTy.beq dstTy (.ref reqMut pt) then .error .unsupported
    else match refValidInMemTb s.mem reqMut pt rv facts ptSizeOpt vtables with
      | .error k => .error k
      | .ok () => match tbReborrowVal s Option.none .default_ false dstTy rv pTval facts ptSizeOpt vtables with
        | .error k => .error k | .ok (s', newTv) => .ok (rv, newTv, ls, ts, s')
  match place.projection with
  | [] => match promoteLocalToMemoryTb bodyLocals locals lTags st place.localId with
    | .error k => .error k
    | .ok (localTy, mp, ls1, ts1, st1) =>
      let rv := .ptr ⟨Option.some mp.allocId, UInt64.ofNat mp.offset, .isize⟩
      finishRef localTy rv (.ptrTag (tbLookupRootTag mp.allocId st1.allocRootTags)) ls1 ts1 st1
  | [.deref] => match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | Option.some _, Option.some .dead => .error .undefined
    | Option.some baseTy, Option.some slot => match baseTy with
      | .ref _ pt | .rawPtr _ pt =>
        let sharedToMut := match baseTy with | .ref .shared _ => Mutability.beq reqMut .mut | _ => false
        if sharedToMut then .error .undefined
        else match readSlotValTb st baseTy slot ((getElem? lTags place.localId).getD .none) with
          | .error k => .error k | .ok (Option.none, _) => .error .undefined
          | .ok (Option.some (v, pTval), st1) => finishRef pt v pTval locals lTags st1
      | _ => .error .unsupported
    | _, _ => .error .unsupported
  | projs =>
    match tbTouchIndexProjs bodyLocals locals st projs, resolveIndexProjsV2 bodyLocals locals st.mem projs with
    | .error k, _ | _, .error k => .error k
    | .ok st0, .ok projs' =>
      let baseTy := (getElem? bodyLocals place.localId).getD .unsupported
      let isRefBase := match baseTy with | .ref _ _ => true | _ => false
      if pathIsUnderAlignedV2 baseTy projs' then .error .unsupported
      else
      let sliceSubElem? : Option (MirTy × List ProjectionElem) :=
        match projs', baseTy with
        | .deref :: (.subslice _ _ _ :: more), .ref _ (.slice elem)
        | .deref :: (.subslice _ _ _ :: more), .rawPtr _ (.slice elem) =>
          if projsAllSubsliceV2 more then Option.some (elem, projs'.tail) else Option.none
        | _, _ => Option.none
      match sliceSubElem? with
      | Option.some (elem, subProjs) =>
        match getElem? locals place.localId with
        | Option.none | Option.some .dead => .error .undefined
        | Option.some slot =>
          let sharedToMut := match baseTy with | .ref .shared _ => Mutability.beq reqMut .mut | _ => false
          if sharedToMut then .error .undefined
          else match readSlotValTb st0 baseTy slot ((getElem? lTags place.localId).getD .none) with
            | .error k => .error k
            | .ok (Option.none, _) => .error .undefined
            | .ok (Option.some (.slicePtr p len, pTval), st1) =>
              match sliceSubslicePtrV2 st1.mem elem p len.toNat subProjs with
              | .error k => .error k
              | .ok (p', subLen) => finishRef (.slice elem) (.slicePtr p' subLen) pTval locals lTags st1
            | .ok (Option.some _, _) => .error .unsupported
      | Option.none =>
      if Mutability.beq reqMut .mut && projsDowncastMutUnsafeV2 baseTy projs' then .error .unsupported
      else match placeAddrTb bodyLocals locals lTags st0 place.localId projs' with
        | .error k => .error k
        | .ok (leafTy, srcMut, ptr, pTagOpt, ls1, ts1, st1) =>
          if isRefBase && Mutability.beq srcMut .shared && Mutability.beq reqMut .mut then .error .undefined
          else finishRef leafTy (.ptr ptr) (.ptrTag pTagOpt) ls1 ts1 st1

/-- Evaluate `Rvalue.addressOf` (`&raw const/mut`) under Tree Borrows (admitting
both references and raw pointers without retagging, preserving parent tags). -/
noncomputable def evalAddressOfRvalueTb (tmeta : TbTypeMeta)
    (bodyLocals : List MirTy) (locals : List LocalSlot) (lTags : List TbTagVal)
    (st : StateTb) (dstTy : MirTy) (reqMut : Mutability) (place : Place)
    (vtables : List VTableDesc := []) :
    Except FaultKind (Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  let srcFacts := lookupLocalFacts place.localId tmeta.localFacts
  match place.projection with
  | [] => match promoteLocalToMemoryTb bodyLocals locals lTags st place.localId with
    | .error k => .error k
    | .ok (localTy, mp, ls1, ts1, st1) =>
      if !MirTy.beq dstTy (.rawPtr reqMut localTy) then .error .unsupported
      else .ok (.ptr ⟨Option.some mp.allocId, UInt64.ofNat mp.offset, .isize⟩,
        .ptrTag (tbLookupRootTag mp.allocId st1.allocRootTags), ls1, ts1, st1)
  | [.deref] => match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | Option.some _, Option.some .dead => .error .undefined
    | Option.some baseTy, Option.some slot => match baseTy with
      | .rawPtr _ pt =>
        if !MirTy.beq dstTy (.rawPtr reqMut pt) then .error .unsupported
        else match readSlotValTb st baseTy slot ((getElem? lTags place.localId).getD .none) with
          | .error k => .error k | .ok (Option.none, _) => .error .undefined
          | .ok (Option.some (v, pTval), st1) => .ok (v, pTval, locals, lTags, st1)
      | .ref srcMut pt =>
        let srcPtSize := lookupPointeeSize place.localId tmeta.pointeeSizes
        let effSrcFacts := tbDynRetagFacts srcMut pt srcFacts
        if Mutability.beq srcMut .shared && Mutability.beq reqMut .mut && effSrcFacts.isFreeze then .error .undefined
        else if !MirTy.beq dstTy (.rawPtr reqMut pt) then .error .unsupported
        else
          match readSlotValTb st baseTy slot ((getElem? lTags place.localId).getD .none) with
          | .error k => .error k
          | .ok (Option.none, _) => .error .undefined
          | .ok (Option.some (v, pTval), st1) =>
            match refValidInMemTb st1.mem srcMut pt v effSrcFacts srcPtSize vtables with
            | .error k => .error k
            | .ok () => .ok (v, pTval, locals, lTags, st1)
      | _ => .error .unsupported
    | _, _ => .error .unsupported
  | projs =>
    match tbTouchIndexProjs bodyLocals locals st projs, resolveIndexProjsV2 bodyLocals locals st.mem projs with
    | .error k, _ | _, .error k => .error k
    | .ok st0, .ok projs' =>
      let baseTy := (getElem? bodyLocals place.localId).getD .unsupported
      let isRefBase := match baseTy with | .ref _ _ => true | _ => false
      let sliceSubElem? : Option (MirTy × List ProjectionElem) :=
        match projs', baseTy with
        | .deref :: (.subslice _ _ _ :: more), .ref _ (.slice elem)
        | .deref :: (.subslice _ _ _ :: more), .rawPtr _ (.slice elem) =>
          if projsAllSubsliceV2 more then Option.some (elem, projs'.tail) else Option.none
        | _, _ => Option.none
      match sliceSubElem? with
      | Option.some (elem, subProjs) =>
        match getElem? locals place.localId with
        | Option.none | Option.some .dead => .error .undefined
        | Option.some slot =>
          let sharedToMut := match baseTy with
            | .ref .shared _ => Mutability.beq reqMut .mut && srcFacts.isFreeze
            | _ => false
          if sharedToMut then .error .undefined
          else if !MirTy.beq dstTy (.rawPtr reqMut (.slice elem)) then .error .unsupported
          else match readSlotValTb st0 baseTy slot ((getElem? lTags place.localId).getD .none) with
            | .error k => .error k
            | .ok (Option.none, _) => .error .undefined
            | .ok (Option.some (.slicePtr p len, pTval), st1) =>
              let validSrc : Except FaultKind Unit := match baseTy with
                | .ref srcMut pt =>
                  refValidInMemTb st1.mem srcMut pt (.slicePtr p len) srcFacts
                    (lookupPointeeSize place.localId tmeta.pointeeSizes)
                | _ => .ok ()
              match validSrc with
              | .error k => .error k
              | .ok () =>
                match sliceSubslicePtrV2 st1.mem elem p len.toNat subProjs with
                | .error k => .error k
                | .ok (p', subLen) => .ok (.slicePtr p' subLen, pTval, locals, lTags, st1)
            | .ok (Option.some _, _) => .error .unsupported
      | Option.none =>
      if Mutability.beq reqMut .mut && projsDowncastNonOptionV2 baseTy projs' then .error .unsupported
      else match placeAddrTb bodyLocals locals lTags st0 place.localId projs' with
        | .error k => .error k
        | .ok (leafTy, srcMut, ptr, pTagOpt, ls1, ts1, st1) =>
          if isRefBase && Mutability.beq srcMut .shared && Mutability.beq reqMut .mut && srcFacts.isFreeze then
            .error .undefined
          else if !MirTy.beq dstTy (.rawPtr reqMut leafTy) then .error .unsupported
          else .ok (.ptr ptr, .ptrTag pTagOpt, ls1, ts1, st1)

/-- Pointer-to-pointer cast under Tree Borrows (`*const T -> *mut T` permitted
preserving provenance tag; illegal writes fail UB inside Tree Borrows). -/
noncomputable def evalPtrToPtrCastTb (srcTy : MirTy) (srcVal : Val)
    (castTy : MirTy) : Except FaultKind Val :=
  match castTy, srcTy, srcVal with
  | .rawPtr _ castPt, .rawPtr _ srcPt, .ptr p =>
    if isUnsizedTy srcPt || isUnsizedTy castPt then .error .unsupported else .ok (.ptr p)
  | .rawPtr _ (.slice castElem), .rawPtr _ (.slice srcElem), .slicePtr p len =>
    if isUnsizedTy srcElem || isUnsizedTy castElem then .error .unsupported else .ok (.slicePtr p len)
  | .rawPtr _ .str, .rawPtr _ (.slice srcElem), .slicePtr p len =>
    if isUnsizedTy srcElem then .error .unsupported else .ok (.slicePtr p len)
  | .rawPtr _ castPt, .rawPtr _ (.slice _), .slicePtr p _ =>
    if isUnsizedTy castPt then .error .unsupported else .ok (.ptr p)
  | .rawPtr _ (.slice castElem), .rawPtr _ .str, .slicePtr p len =>
    if isUnsizedTy castElem then .error .unsupported else .ok (.slicePtr p len)
  | .rawPtr _ .str, .rawPtr _ .str, .slicePtr p len =>
    .ok (.slicePtr p len)
  | .rawPtr _ castPt, .rawPtr _ .str, .slicePtr p _ =>
    if isUnsizedTy castPt then .error .unsupported else .ok (.ptr p)
  | .rawPtr _ (.dynTrait castTid), .rawPtr _ (.dynTrait srcTid), .dynPtr p vtId =>
    if Nat.beq srcTid castTid then .ok (.dynPtr p vtId) else .error .unsupported
  | .rawPtr _ castPt, .rawPtr _ (.dynTrait _), .dynPtr p _ =>
    if isUnsizedTy castPt then .error .unsupported else .ok (.ptr p)
  | _, _, _ => .error .unsupported

/-- Evaluate a primitive operand under Tree Borrows (mirroring
`evalPrimitiveOperandV2` without re-evaluating on stale state). -/
noncomputable def evalPrimitiveOperandTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb) (opnd : Operand) :
    Except FaultKind (Val × List LocalSlot × List TbTagVal × StateTb) :=
  match evalOperandToSlotTb bodyLocals locals lTags st opnd with
  | .error k => .error k
  | .ok (ty, Option.some v, _, ls1, ts1, st1) =>
    if isPrimitiveReadableTy ty then .ok (v, ls1, ts1, st1) else .error .unsupported
  | .ok (ty, Option.none, _, _, _, _) =>
    if isPrimitiveReadableTy ty then .error .undefined else .error .unsupported

/-- Compute the discriminant scalar value for `(srcTy, optVal)` matching
`evalRvalueV2`'s `.discriminant` arms. -/
noncomputable def evalDiscriminantOfTyTb (srcTy dstTy : MirTy)
    (optVal : Option Val) (locals : List LocalSlot) (mem : MemoryState) : Except FaultKind Val :=
  let res : Except FaultKind (Val × List LocalSlot × MemoryState) :=
    match srcTy with
    | .enum ety =>
      if !MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned) then .error .unsupported
      else evalDiscriminantOfVal ety optVal locals mem
    | .ordering =>
      if !MirTy.beq dstTy (.int .i8 true) then .error .unsupported
      else evalOrderingDiscriminantOfVal optVal locals mem
    | .option _ =>
      if !MirTy.beq dstTy (.int .isize true) then .error .unsupported
      else evalOptionDiscriminantOfVal optVal locals mem
    | .adtEnum l _ | .recAdt _ (.adtEnum l _) => evalAdtDiscriminantOfVal l dstTy optVal locals mem
    | _ => .error .unsupported
  match res with | .error k => .error k | .ok (v, _, _) => .ok v

/-- Read and provenance-check ONLY the discriminant/tag bytes of an in-memory
enum/`Option`/`Ordering`/`.adtEnum`/`.recAdt` at `(aid, base)` under Tree
Borrows, leaving disjoint payload field bytes untouched so active split borrows
stay valid (matching `Miri/Interpreter/Discriminant.lean:94-105`). -/
noncomputable def tbReadMemDiscriminant (st : StateTb) (aid base : Nat)
    (tagOpt : Option Nat) (srcTy dstTy : MirTy) : Except FaultKind (Val × StateTb) :=
  let andThen {α β : Type} (r : Except FaultKind α) (f : α → Except FaultKind β) :
      Except FaultKind β := match r with | .error k => .error k | .ok a => f a
  let unwrapDiscr (r : Except FaultKind (Val × List LocalSlot × MemoryState)) (st1 : StateTb) :=
    andThen r fun (v, _, _) => .ok (v, st1)
  let readPlain (expDst : MirTy) (sz alignLog2 : Nat)
      (decode : Option Val → List LocalSlot → MemoryState →
        Except FaultKind (Val × List LocalSlot × MemoryState)) :=
    if !MirTy.beq dstTy expDst then .error .unsupported
    else andThen (readBytes st.mem ⟨aid, base⟩ sz alignLog2) fun bs =>
      andThen (tbAccessMem st (Option.some aid) tagOpt base sz .read) fun st1 =>
        if !tbBytesHaveNoProv bs then .error .unsupported
        else andThen (decodeValV2 profileV2TargetEndian srcTy bs) fun optV =>
          unwrapDiscr (decode optV [] st1.mem) st1
  match srcTy with
  | .enum ety =>
    match layoutOfTyV2 srcTy with
    | Option.none => .error .unsupported
    | Option.some lay =>
      readPlain (.int ety.discrWidth ety.discrSigned) lay.size lay.alignLog2 (evalDiscriminantOfVal ety)
  | .ordering => readPlain (.int .i8 true) 1 0 evalOrderingDiscriminantOfVal
  | .option .bool | .option .unit => readPlain (.int .isize true) 1 0 evalOptionDiscriminantOfVal
  | .option inner =>
    if !MirTy.beq dstTy (.int .isize true) then .error .unsupported
    else
      let tagSpec : Option (Nat × Nat × Bool) := match inner with
        | .box _ => Option.some (0, 8, false)
        | .vec _ => Option.some (vecCapOffsetV2, 8, true)
        | _ => match optionSomeOffsetV2 inner with
          | Option.some someOff => Option.some (0, someOff, true)
          | Option.none => Option.none
      match layoutOfTyV2 (.option inner), tagSpec with
      | Option.some optLay, Option.some (tagRel, tagSz, needNoProv) =>
        andThen (readBytes st.mem ⟨aid, base⟩ optLay.size optLay.alignLog2) fun allBytes =>
          andThen (tbAccessMem st (Option.some aid) tagOpt (base + tagRel) tagSz .read) fun st1 =>
            let tagBytes := (allBytes.drop tagRel).take tagSz
            if needNoProv && !tbBytesHaveNoProv tagBytes then .error .unsupported
            else
              let isSomeRes : Except FaultKind Bool := match inner with
                | .box _ =>
                  if isAllZeroNoProv tagBytes then .ok false
                  else match initBytes? tagBytes, readPtrProv? tagBytes with
                    | Option.some raw, Option.some prov =>
                      if prov.isNone && Nat.beq (decodeUInt profileV2TargetEndian raw) 0 then
                        .error .undefined
                      else .ok true
                    | _, _ => .error .undefined
                | .vec _ => match initBytes? tagBytes with
                  | Option.none => .error .undefined
                  | Option.some raw =>
                    let capNat := decodeUInt profileV2TargetEndian raw
                    if Nat.beq capNat vecNoneNicheV2 then .ok false
                    else if Nat.blt capNat isizeMaxBytes then .ok true else .error .undefined
                | _ => match initBytes? tagBytes with
                  | Option.none => .error .undefined
                  | Option.some raw =>
                    let tv := decodeUInt profileV2TargetEndian raw
                    if Nat.beq tv 0 then .ok false else if Nat.beq tv 1 then .ok true else .error .undefined
              andThen isSomeRes fun isSome =>
                .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 (if isSome then 1 else 0)⟩, st1)
      | _, _ => .error .unsupported
  | _ =>
    let adtOpt := match srcTy with
      | .adtEnum l vs => Option.some (l, vs)
      | .recAdt id defn => match unfoldRecV2 id defn with | .adtEnum l vs => Option.some (l, vs) | _ => Option.none
      | _ => Option.none
    match adtOpt, layoutOfTyV2 srcTy with
    | Option.some (l, vs), Option.some eLay =>
      if !MirTy.beq dstTy (.int l.discrWidth l.discrSigned) then .error .unsupported
      else match l.encoding with
        | .empty => .error .undefined
        | .single =>
          match getElem? vs l.tagValidStart with
          | Option.none => .error .unsupported
          | Option.some vStruct =>
            if !isInhabitedV2Ty vStruct then .error .undefined
            else unwrapDiscr (evalAdtDiscriminantOfVal l dstTy (Option.some (.adtVal l.tagValidStart .unit)) [] st.mem) st
        | _ =>
          andThen (readBytes st.mem ⟨aid, base⟩ eLay.size eLay.alignLog2) fun allBytes =>
            let (tagRel, tagSz) := (l.tagOffset, l.tagWidth.byteSize)
            andThen (tbAccessMem st (Option.some aid) tagOpt (base + tagRel) tagSz .read) fun st1 =>
              match adtDecodeVariantV2 profileV2TargetEndian l allBytes with
              | .error k => .error k
              | .ok Option.none => .error .undefined
              | .ok (Option.some vi) =>
                match getElem? vs vi with
                | Option.none => .error .unsupported
                | Option.some vStruct =>
                  if !isInhabitedV2Ty vStruct then .error .undefined
                  else if adtVariantTaggedV2 l vi &&
                      !tbBytesHaveNoProv ((allBytes.drop tagRel).take tagSz) then .error .unsupported
                  else unwrapDiscr (evalAdtDiscriminantOfVal l dstTy (Option.some (.adtVal vi .unit)) [] st1.mem) st1
    | _, _ => .error .unsupported

/-- Validate reference validity and run `.default_` Tree Borrows retagging
for reference- or `Box`-bearing aggregate rvalues (matching Miri
`Aggregate.lean:73-74, 90`). Fast-paths tag-free aggregates via
`!tyHasRefV2 ty`. -/
noncomputable def tbValidateAndRetagAggregate (st : StateTb) (ty : MirTy)
    (val : Val) (tval : TbTagVal) (facts : MiriTypeFacts) (ptSizeOpt : Option Nat)
    (vtables : List VTableDesc := [])
    (sff : List ((Nat × Nat) × MiriTypeFacts) := []) :
    Except FaultKind (TbTagVal × StateTb) :=
  if !tyHasRefV2 ty && !tyHasDynV2 ty then .ok (tval, st)
  else match refsValidInMemTb st.mem ty val facts ptSizeOpt vtables sff with
    | .error k => .error k
    | .ok () => match tbReborrowVal st Option.none .default_ false ty val tval facts ptSizeOpt vtables sff with
      | .error k => .error k | .ok (st', tv') => .ok (tv', st')

/-- Evaluate an IEEE 754 binary comparison on same-width `MirTy.float` operands
into `.bool` under Tree Borrows (mirroring `evalFloatBinOpRvalueV2`). -/
noncomputable def evalFloatBinOpRvalueTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb)
    (dstTy : MirTy) (op : BinOp) (lhs rhs : Operand) :
    Except FaultKind (Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  if !isFloatCmpBinOp op || !MirTy.beq dstTy .bool then
    .error .unsupported
  else
    match evalOperandToSlotTb bodyLocals locals lTags st lhs with
    | .error k => .error k
    | .ok (lTy, optLVal, _, ls1, ts1, st1) =>
      match floatWidthOfTy? lTy with
      | Option.none => .error .unsupported
      | Option.some lw =>
        match optLVal with
        | Option.none => .error .undefined
        | Option.some lVal =>
          match evalOperandToSlotTb bodyLocals ls1 ts1 st1 rhs with
          | .error k => .error k
          | .ok (rTy, optRVal, _, ls2, ts2, st2) =>
            match floatWidthOfTy? rTy with
            | Option.none => .error .unsupported
            | Option.some rw =>
              if !FloatWidth.beq lw rw then
                .error .unsupported
              else
                match optRVal with
                | Option.none => .error .undefined
                | Option.some rVal =>
                  match evalFloatBinOp op lw lVal rVal with
                  | .error k => .error k
                  | .ok res => .ok (res, .none, ls2, ts2, st2)

/-- Evaluate an equal-typed function-pointer comparison on `MirTy.fnPtr`
operands into `.bool` under Tree Borrows (mirroring `evalFnPtrCmpRvalueV2`). -/
noncomputable def evalFnPtrCmpRvalueTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb)
    (dstTy : MirTy) (op : BinOp) (lhs rhs : Operand) :
    Except FaultKind (Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  if !isFnPtrCmpOpV2 op || !MirTy.beq dstTy .bool then .error .unsupported
  else match evalOperandToSlotTb bodyLocals locals lTags st lhs with
    | .error k => .error k
    | .ok (.fnPtr _, Option.none, _, _, _, _) => .error .undefined
    | .ok (.fnPtr lid, Option.some lVal, _, ls1, ts1, st1) =>
      match evalOperandToSlotTb bodyLocals ls1 ts1 st1 rhs with
      | .error k => .error k
      | .ok (.fnPtr rid, Option.some rVal, _, ls2, ts2, st2) =>
        if !Nat.beq lid rid then .error .unsupported
        else match evalFnPtrScalarCmpV2 op lVal rVal with
          | .error k => .error k
          | .ok res => .ok (res, .none, ls2, ts2, st2)
      | .ok (.fnPtr _, Option.none, _, _, _, _) => .error .undefined
      | .ok _ => .error .unsupported
    | .ok _ => .error .unsupported

/-- Evaluate a provenance-bearing function-pointer `==` or `!=` at demonic
choice `c` under Tree Borrows (mirroring `evalFnPtrProvCmpRvalueV2`), returning
`Val.bool (c == 1)` with no tag. `ValidChoiceTb` admits `c ∈ {0, 1}` at such a
statement. -/
noncomputable def evalFnPtrProvCmpRvalueTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb)
    (dstTy : MirTy) (op : BinOp) (lhs rhs : Operand) (c : Choice) :
    Except FaultKind (Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  if !isFnPtrEqNeOpV2 op || !MirTy.beq dstTy .bool then .error .unsupported
  else match evalOperandToSlotTb bodyLocals locals lTags st lhs with
    | .error k => .error k
    | .ok (.fnPtr _, Option.none, _, _, _, _) => .error .undefined
    | .ok (.fnPtr lid, Option.some lVal, _, ls1, ts1, st1) =>
      match evalOperandToSlotTb bodyLocals ls1 ts1 st1 rhs with
      | .error k => .error k
      | .ok (.fnPtr rid, Option.some rVal, _, ls2, ts2, st2) =>
        if !Nat.beq lid rid || !fnPtrPairHasProvV2 lVal rVal then .error .unsupported
        else .ok (.bool (Nat.beq c 1), .none, ls2, ts2, st2)
      | .ok (.fnPtr _, Option.none, _, _, _, _) => .error .undefined
      | .ok _ => .error .unsupported
    | .ok _ => .error .unsupported

/-- Evaluate IEEE 754 unary negation (`UnOp.neg`) on a `MirTy.float w` operand
into `dstTy = .float w` under Tree Borrows (mirroring
`evalFloatUnOpRvalueV2`). -/
noncomputable def evalFloatUnOpRvalueTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb)
    (dstTy : MirTy) (op : UnOp) (opnd : Operand) :
    Except FaultKind (Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  match op with
  | .neg =>
    match evalOperandToSlotTb bodyLocals locals lTags st opnd with
    | .error k => .error k
    | .ok (srcTy, optVal, _, ls1, ts1, st1) =>
      match floatWidthOfTy? srcTy with
      | Option.none => .error .unsupported
      | Option.some w =>
        if !MirTy.beq dstTy (.float w) then
          .error .unsupported
        else
          match optVal with
          | Option.none => .error .undefined
          | Option.some v =>
            match evalFloatUnOp .neg w v with
            | .error k => .error k
            | .ok res => .ok (res, .none, ls1, ts1, st1)
  | _ => .error .unsupported

/-- Evaluate an `Rvalue` into `dstTy` (with optional unprojected destination
local `dstIdOpt`) in a single TB-aware pass without re-invoking `evalRvalueV2`
on stale state. -/
noncomputable def evalRvalueTb (tmeta : TbTypeMeta) (dstIdOpt : Option LocalId)
    (bodyLocals : List MirTy) (locals : List LocalSlot) (lTags : List TbTagVal)
    (st : StateTb) (dstTy : MirTy) (rv : Rvalue)
    (vtables : List VTableDesc := []) :
    Except FaultKind (Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  let andThen {α β : Type} (r : Except FaultKind α) (f : α → Except FaultKind β) :
      Except FaultKind β := match r with | .error k => .error k | .ok a => f a
  let dstFacts := match dstIdOpt with
    | Option.some id => lookupLocalFacts id tmeta.localFacts | Option.none => { isFreeze := true }
  let dstPtSizeOpt := match dstIdOpt with
    | Option.some id => lookupPointeeSize id tmeta.pointeeSizes | Option.none => Option.none
  let evalAggOps (ops : List Operand) := evalArgOperandsTb bodyLocals locals lTags st ops
  let finishAgg (st1 : StateTb) (resVal : Val) (tv : TbTagVal) (ls : List LocalSlot) (ts : List TbTagVal) :=
    andThen (tbValidateAndRetagAggregate st1 dstTy resVal tv dstFacts dstPtSizeOpt vtables tmeta.structFieldFacts) fun (tv', st2) =>
      .ok (resVal, tv', ls, ts, st2)
  let evalUsizeOp (ls : List LocalSlot) (ts : List TbTagVal) (s : StateTb) (op : Operand) :
      Except FaultKind (UInt64 × List LocalSlot × List TbTagVal × StateTb) :=
    andThen (evalOperandToSlotTb bodyLocals ls ts s op) fun res =>
      match res with
      | (.int .isize false, Option.some (.scalar sv), _, ls1, ts1, s1) =>
        .ok (UInt64.ofNat sv.bits.toNat, ls1, ts1, s1)
      | (_, Option.none, _, _, _, _) => .error .undefined
      | _ => .error .unsupported
  let evalSomeOp (opnd : Operand) :
      Except FaultKind (MirTy × Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
    andThen (evalOperandToSlotTb bodyLocals locals lTags st opnd) fun res =>
      match res with
      | (_, Option.none, _, _, _, _) => .error .undefined
      | (srcTy, Option.some v, tv, ls1, ts1, s1) => .ok (srcTy, v, tv, ls1, ts1, s1)
  match rv with
  | .use opnd | .useRetag opnd =>
    let doRetag := match rv with | .useRetag _ => tmeta.retagSafeUse | _ => false
    andThen (evalSomeOp opnd) fun (srcTy, v, tval, locals1, lTags1, st1) =>
      if !MirTy.beq srcTy dstTy then .error .unsupported
      else andThen (refsValidInMemTb st1.mem srcTy v dstFacts dstPtSizeOpt vtables tmeta.structFieldFacts) fun () =>
        if !doRetag then .ok (v, tval, locals1, lTags1, st1)
        else andThen (tbReborrowVal st1 Option.none .default_ false dstTy v tval dstFacts dstPtSizeOpt vtables tmeta.structFieldFacts)
          fun (st2, tval') => .ok (v, tval', locals1, lTags1, st2)
  | .binaryOp .offset lhs rhs =>
    andThen (evalSomeOp lhs) fun res => match res with
      | (.rawPtr m pt, .ptr p, lhsTval, ls1, ts1, st1) =>
        if isUnsizedTy pt || !MirTy.beq dstTy (.rawPtr m pt) then .error .unsupported
        else match layoutOfTyV2 pt, evalOperandToSlotTb bodyLocals ls1 ts1 st1 rhs with
          | Option.none, _ => .error .unsupported
          | _, .error k => .error k
          | _, .ok (_, Option.none, _, _, _, _) => .error .undefined
          | Option.some lay, .ok (_, Option.some rVal, _, ls2, ts2, st2) =>
            andThen (evalPtrOffsetV2 st2.mem lay.size p rVal) fun r => .ok (r, lhsTval, ls2, ts2, st2)
      | _ => .error .unsupported
  | .binaryOp op lhs rhs =>
    match evalPrimitiveOperandTb bodyLocals locals lTags st lhs with
    | .ok (lVal, ls1, ts1, st1) =>
      andThen (evalPrimitiveOperandTb bodyLocals ls1 ts1 st1 rhs) fun (rVal, ls2, ts2, st2) =>
        andThen (evalBinOp op lVal rVal) fun res => .ok (res, .none, ls2, ts2, st2)
    | .error .unsupported =>
      match evalFloatBinOpRvalueTb bodyLocals locals lTags st dstTy op lhs rhs with
      | .ok res => .ok res
      | .error .unsupported =>
        evalFnPtrCmpRvalueTb bodyLocals locals lTags st dstTy op lhs rhs
      | .error k => .error k
    | .error k => .error k
  | .unaryOp .ptrMetadata opnd =>
    andThen (evalSomeOp opnd) fun (srcTy, val, _, ls1, ts1, st1) =>
      let lenScalar (len : UInt64) : Val :=
        .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
      let checkRef (m : Mutability) (pt : MirTy) (res : Val) :=
        andThen (refValidInMemTb st1.mem m pt val { isFreeze := true } Option.none) fun () =>
          .ok (res, .none, ls1, ts1, st1)
      match srcTy, val with
      | .ref srcMut (.slice elem), .slicePtr _ len =>
        if !MirTy.beq dstTy (.int .isize false) then .error .unsupported
        else checkRef srcMut (.slice elem) (lenScalar len)
      | .ref .shared .str, .slicePtr _ len =>
        if !MirTy.beq dstTy (.int .isize false) then .error .unsupported
        else checkRef .shared .str (lenScalar len)
      | .rawPtr _ (.slice _), .slicePtr _ len =>
        if !MirTy.beq dstTy (.int .isize false) then .error .unsupported
        else .ok (lenScalar len, .none, ls1, ts1, st1)
      | .rawPtr _ .str, .slicePtr _ len =>
        if !MirTy.beq dstTy (.int .isize false) then .error .unsupported
        else .ok (lenScalar len, .none, ls1, ts1, st1)
      | .ref srcMut (.dynTrait traitId), .dynPtr p vtId =>
        if !MirTy.beq dstTy (.dynMetadata traitId) then .error .unsupported
        else andThen (refValidInMemWithVTables vtables st1.mem srcMut (.dynTrait traitId) (.dynPtr p vtId)) fun () =>
          .ok (.dynMeta vtId, .none, ls1, ts1, st1)
      | .rawPtr _ (.dynTrait traitId), .dynPtr _ vtId =>
        if !MirTy.beq dstTy (.dynMetadata traitId) then .error .unsupported
        else match tbDynPointeeSize vtables traitId vtId with
          | Option.none => .error .undefined
          | Option.some _ => .ok (.dynMeta vtId, .none, ls1, ts1, st1)
      | .ref srcMut pt, .ptr _ =>
        if isUnsizedTy pt || !MirTy.beq dstTy .unit then .error .unsupported else checkRef srcMut pt .unit
      | .rawPtr _ pt, .ptr _ =>
        if isUnsizedTy pt || !MirTy.beq dstTy .unit then .error .unsupported else .ok (.unit, .none, ls1, ts1, st1)
      | _, _ => .error .unsupported
  | .unaryOp op opnd =>
    match evalPrimitiveOperandTb bodyLocals locals lTags st opnd with
    | .ok (v, ls1, ts1, st1) =>
      andThen (evalUnOp op v) fun res => .ok (res, .none, ls1, ts1, st1)
    | .error .unsupported =>
      evalFloatUnOpRvalueTb bodyLocals locals lTags st dstTy op opnd
    | .error k => .error k
  | .cast .intToInt opnd castTy =>
    andThen (evalSomeOp opnd) fun (srcTy, castV, _, ls1, ts1, st1) =>
      if !isIntLikeTy srcTy || !MirTy.beq dstTy castTy then .error .unsupported
      else andThen (evalIntToIntCast castV castTy) fun res => .ok (res, .none, ls1, ts1, st1)
  | .cast .ptrToPtr opnd castTy =>
    if !MirTy.beq dstTy castTy then .error .unsupported
    else andThen (evalSomeOp opnd) fun (srcTy, v, tval, ls1, ts1, st1) =>
      andThen (evalPtrToPtrCastTb srcTy v castTy) fun res => .ok (res, tval, ls1, ts1, st1)
  | .cast .intToPtr opnd castTy =>
    match castTy with
    | .rawPtr _ pt =>
      if !MirTy.beq dstTy castTy || isUnsizedTy pt then .error .unsupported
      else andThen (evalSomeOp opnd) fun res =>
        let addrRes : Except FaultKind (Nat × List LocalSlot × List TbTagVal × StateTb) :=
          match res with
          | (.int .isize false, .scalar sv, _, ls1, ts1, st1) =>
            .ok (sv.bits.toNat, ls1, ts1, st1)
          | (.int _ _, .scalar sv, _, ls1, ts1, st1) =>
            match evalIntToIntCast (.scalar sv) (.int .isize false) with
            | .error k => .error k
            | .ok (.scalar usv) => .ok (usv.bits.toNat, ls1, ts1, st1)
            | .ok _ => .error .unsupported
          | _ => .error .unsupported
        andThen addrRes fun (addr, ls1, ts1, st1) =>
          match findExposedAllocAt st1.mem addr with
          | Option.none =>
            .ok (.ptr ⟨Option.none, UInt64.ofNat addr, .isize⟩, .none, ls1, ts1, st1)
          | Option.some (aid, off, _) =>
            .ok (.ptr ⟨Option.some aid, UInt64.ofNat off, .isize⟩,
              .ptrTag (tbLookupExposedTag aid st1.exposedTags), ls1, ts1, st1)
    | _ => .error .unsupported
  | .cast .ptrToInt opnd castTy =>
    if !MirTy.beq dstTy castTy then .error .unsupported
    else andThen (evalSomeOp opnd) fun (srcTy, val, tval, ls1, ts1, st1) =>
      andThen (evalPtrToIntCastV2 st1.mem srcTy val castTy) fun (res, mem2) =>
        let expTags' :=
          match val, tbExtractPtrTag? tval with
          | .ptr p, Option.some tag =>
            match p.allocId with
            | Option.some aid =>
              match findAllocation aid st1.mem.allocations with
              | Option.some a =>
                if a.live then tbRecordExposedTag aid tag st1.exposedTags
                else st1.exposedTags
              | Option.none => st1.exposedTags
            | Option.none => st1.exposedTags
          | _, _ => st1.exposedTags
        .ok (res, .none, ls1, ts1, { st1 with mem := mem2, exposedTags := expTags' })
  | .cast .unsize opnd castTy =>
    if !MirTy.beq dstTy castTy then .error .unsupported
    else andThen (evalSomeOp opnd) fun (srcTy, v, tval, ls1, ts1, st1) =>
      let badUnsize (srcElem dstElem : MirTy) (len : Nat) :=
        !MirTy.beq srcElem dstElem || !Nat.blt len (Nat.pow 2 64)
      match srcTy, castTy, v with
      | .ref srcMut (.array srcElem len), .ref dstMut (.slice dstElem), .ptr p =>
        if badUnsize srcElem dstElem len then .error .unsupported
        else if Mutability.beq srcMut .shared && Mutability.beq dstMut .mut then .error .undefined
        else andThen (refValidInMemTb st1.mem srcMut (.array srcElem len) (.ptr p) dstFacts dstPtSizeOpt) fun () =>
          let sv : Val := .slicePtr p (UInt64.ofNat len)
          andThen (refValidInMemTb st1.mem dstMut (.slice dstElem) sv dstFacts dstPtSizeOpt) fun () =>
            andThen (tbReborrowVal st1 Option.none .default_ false castTy sv tval dstFacts dstPtSizeOpt)
              fun (st2, tv') => .ok (sv, tv', ls1, ts1, st2)
      | .rawPtr srcMut (.array srcElem len), .rawPtr dstMut (.slice dstElem), .ptr p =>
        if badUnsize srcElem dstElem len then .error .unsupported
        else if Mutability.beq srcMut .shared && Mutability.beq dstMut .mut then .error .undefined
        else .ok (.slicePtr p (UInt64.ofNat len), tval, ls1, ts1, st1)
      | .ref srcMut (.dynTrait srcTid), .ref dstMut (.dynTrait dstTid), .dynPtr p vtId =>
        if !Nat.beq srcTid dstTid then .error .unsupported
        else if Mutability.beq srcMut .shared && Mutability.beq dstMut .mut then .error .undefined
        else andThen (refValidInMemWithVTables vtables st1.mem srcMut (.dynTrait srcTid) (.dynPtr p vtId)) fun () =>
          andThen (refValidInMemWithVTables vtables st1.mem dstMut (.dynTrait dstTid) (.dynPtr p vtId)) fun () =>
            andThen (tbReborrowVal st1 Option.none .default_ false castTy (.dynPtr p vtId) tval dstFacts dstPtSizeOpt vtables)
              fun (st2, tv') => .ok (.dynPtr p vtId, tv', ls1, ts1, st2)
      | .rawPtr srcMut (.dynTrait srcTid), .rawPtr dstMut (.dynTrait dstTid), .dynPtr p vtId =>
        if !Nat.beq srcTid dstTid then .error .unsupported
        else if Mutability.beq srcMut .shared && Mutability.beq dstMut .mut then .error .undefined
        else match tbDynPointeeSize vtables srcTid vtId with
          | Option.none => .error .undefined
          | Option.some _ => .ok (.dynPtr p vtId, tval, ls1, ts1, st1)
      | .ref srcMut srcPt, .ref dstMut (.dynTrait traitId), .ptr p =>
        if isUnsizedTy srcPt then .error .unsupported
        else if Mutability.beq srcMut .shared && Mutability.beq dstMut .mut then .error .undefined
        else andThen (refValidInMemTb st1.mem srcMut srcPt (.ptr p) dstFacts Option.none vtables) fun () =>
          match findVTableIdV2 vtables traitId srcPt with
          | Option.none => .error .unsupported
          | Option.some vtId =>
            let dv : Val := .dynPtr p vtId
            andThen (refValidInMemWithVTables vtables st1.mem dstMut (.dynTrait traitId) dv) fun () =>
              andThen (tbReborrowVal st1 Option.none .default_ false castTy dv tval dstFacts dstPtSizeOpt vtables)
                fun (st2, tv') => .ok (dv, tv', ls1, ts1, st2)
      | .rawPtr srcMut srcPt, .rawPtr dstMut (.dynTrait traitId), .ptr p =>
        if isUnsizedTy srcPt then .error .unsupported
        else if Mutability.beq srcMut .shared && Mutability.beq dstMut .mut then .error .undefined
        else match findVTableIdV2 vtables traitId srcPt with
          | Option.none => .error .unsupported
          | Option.some vtId =>
            match getElem? vtables vtId with
            | Option.none => .error .unsupported
            | Option.some vt =>
              if !isDynV2ConcreteTyCore vt.concreteTy then .error .unsupported
              else .ok (.dynPtr p vtId, tval, ls1, ts1, st1)
      | _, _, _ => .error .unsupported
  | .cast .transmute opnd castTy =>
    if !MirTy.beq dstTy castTy then .error .unsupported
    else andThen (evalSomeOp opnd) fun (srcTy, val, tval, ls1, ts1, st1) =>
      if isCoerceSharedStructPairV2 srcTy castTy then
        andThen (evalTransmuteV2 st1.mem srcTy val castTy) fun res =>
          andThen (tbReborrowVal st1 Option.none .default_ false castTy res tval
              dstFacts dstPtSizeOpt vtables)
            fun (st2, tv') => .ok (res, tv', ls1, ts1, st2)
      else
        andThen (evalBitsTransmuteV2 srcTy val castTy) fun res =>
          let resTag := if isRawPtrTransmutePairV2 srcTy castTy then tval else .none
          .ok (res, resTag, ls1, ts1, st1)
  | .cast .boxAsRef opnd castTy =>
    andThen (evalSomeOp opnd) fun (srcTy, val, tval, ls1, ts1, st1) =>
      andThen (evalCastKindV2 st1.mem dstTy srcTy val castTy) fun res =>
        andThen (tbReborrowVal st1 Option.none .default_ false dstTy res tval dstFacts dstPtSizeOpt)
          fun (st2, tv') => .ok (res, tv', ls1, ts1, st2)
  | .cast .unsafeFnPointer opnd castTy =>
    match castTy with
    | .fnPtr _ =>
      if !MirTy.beq dstTy castTy then .error .unsupported
      else andThen (evalSomeOp opnd) fun (srcTy, val, _, ls1, ts1, st1) =>
        match srcTy with
        | .fnPtr _ =>
          if checkValV2 val castTy then .ok (val, .none, ls1, ts1, st1)
          else .error .undefined
        | _ => .error .unsupported
    | _ => .error .unsupported
  | .reifyFnPtr callee opnd castTy =>
    match castTy with
    | .fnPtr _ =>
      if !MirTy.beq dstTy castTy || !Nat.blt (callee + 1) (Nat.pow 2 64) then
        .error .unsupported
      else andThen (evalSomeOp opnd) fun (srcTy, val, _, ls1, ts1, st1) =>
        match srcTy, val with
        | .fnDef _, .unit =>
          .ok (.ptr ⟨some 0, UInt64.ofNat (callee + 1), .isize⟩, .none, ls1, ts1, st1)
        | _, _ => .error .unsupported
    | _ => .error .unsupported
  | .cast .unsupported _ _ => .error .unsupported
  | .discriminant place =>
    match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | Option.some _, Option.some .dead => .error .undefined
    | Option.some baseTy, Option.some slot =>
      let lTag := (getElem? lTags place.localId).getD .none
      match place.projection with
      | [] =>
        match slot with
        | .dead | .partialTuple _ => .error .undefined
        | .movedEnumDiscr _ =>
          andThen (evalRvalueV2 bodyLocals locals st.mem dstTy (.discriminant place)) fun (v, ls1, mem1) =>
            .ok (v, .none, ls1, lTags, { st with mem := mem1 })
        | .immediate optVal =>
          andThen (evalDiscriminantOfTyTb baseTy dstTy optVal locals st.mem) fun v =>
            .ok (v, .none, locals, lTags, st)
        | .indirect mp =>
          andThen (tbReadMemDiscriminant st mp.allocId mp.offset
              (tbLookupRootTag mp.allocId st.allocRootTags) baseTy dstTy) fun (v, st1) =>
            .ok (v, .none, locals, lTags, st1)
      | .deref :: rest =>
        match baseTy with
        | .ref _ pt | .rawPtr _ pt =>
          let isRef := match baseTy with | .ref _ _ => true | _ => false
          andThen (readSlotValTb st baseTy slot lTag) fun res => match res with
            | (Option.none, _) => .error .undefined
            | (Option.some (ptrVal, ptrTval), st1) =>
              match tbTouchIndexProjs bodyLocals locals st1 rest,
                  resolveIndexProjsV2 bodyLocals locals st1.mem rest with
              | .error k, _ | _, .error k => .error k
              | .ok st2, .ok rest' =>
                let pTagOpt := tbExtractPtrTag? ptrTval
                match ptrVal, pt with
                | .slicePtr p len, .slice elem =>
                  andThen (sliceElemAddrV2 st2.mem elem p len.toNat rest') fun (leafTy, aid, off) =>
                    andThen (tbCheckDowncastProjs st2 baseTy slot
                        (Option.some (ptrVal, pTagOpt)) (.deref :: rest')) fun st2' =>
                      andThen (tbReadMemDiscriminant st2' aid off pTagOpt leafTy dstTy) fun (v, st3) =>
                        .ok (v, .none, locals, lTags, st3)
                | .ptr pv, _ => match layoutOfTyV2 pt with
                  | Option.none => .error .unsupported
                  | Option.some ptLay => match pv.allocId with
                    | Option.none =>
                      andThen (projectMemoryLayoutV2 pt rest') fun (leafTy, subOff) =>
                        match layoutOfTyV2 leafTy with
                        | Option.none => .error .unsupported
                        | Option.some leafLay =>
                          let addr := pv.offsetBytes.toNat + subOff
                          let bad := !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 ptLay.alignLog2)) 0 ||
                            (isRef && (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 ptLay.size)) ||
                            Nat.blt 0 subOff || !Nat.blt addr (Nat.pow 2 64) ||
                            Nat.beq addr 0 || Nat.blt 0 leafLay.size
                          if bad then .error .undefined
                          else andThen (decodeValV2 profileV2TargetEndian leafTy []) fun optV =>
                            andThen (evalDiscriminantOfTyTb leafTy dstTy optV locals st2.mem) fun v =>
                              .ok (v, .none, locals, lTags, st2)
                    | Option.some aid =>
                      andThen (projectMemoryPlaceTb st2 aid pTagOpt pv.offsetBytes.toNat pt [] rest')
                        fun (leafTy, off, st2') =>
                          match layoutOfTyV2 leafTy, findAllocation aid st2'.mem.allocations with
                          | Option.none, _ => .error .unsupported
                          | _, Option.none => .error .undefined
                          | Option.some leafLay, Option.some a =>
                            let bad := !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                              (isRef && (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                              (!isRef && Nat.blt 0 leafLay.size && !a.live) || !Nat.blt off (Nat.pow 2 64) ||
                              (!isRef && Nat.blt pv.offsetBytes.toNat off &&
                                (!a.live || !isInBounds a off leafLay.size))
                            if bad then .error .undefined
                            else andThen (tbReadMemDiscriminant st2' aid off pTagOpt leafTy dstTy) fun (v, st3) =>
                              .ok (v, .none, locals, lTags, st3)
                | _, _ => .error .unsupported
        | _ => .error .unsupported
      | projs =>
        match slot with
        | .indirect mp =>
          match tbTouchIndexProjs bodyLocals locals st projs,
              resolveIndexProjsV2 bodyLocals locals st.mem projs with
          | .error k, _ | _, .error k => .error k
          | .ok st1, .ok projs' =>
            let rootTag := tbLookupRootTag mp.allocId st1.allocRootTags
            andThen (projectMemoryPlaceTb st1 mp.allocId rootTag mp.offset baseTy [] projs')
              fun (leafTy, off, st1') =>
                andThen (tbReadMemDiscriminant st1' mp.allocId off rootTag leafTy dstTy) fun (v, st2) =>
                  .ok (v, .none, locals, lTags, st2)
        | _ =>
          andThen (readPlaceTb bodyLocals locals lTags st false place) fun (srcTy, optVal, _, ls1, ts1, st1) =>
            andThen (evalDiscriminantOfTyTb srcTy dstTy optVal ls1 st1.mem) fun v =>
              .ok (v, .none, ls1, ts1, st1)
    | _, _ => .error .unsupported
  | .ref reqMut place =>
    let effMeta := match dstIdOpt with
      | Option.some _ => tmeta | Option.none => { tmeta with localFacts := [], pointeeSizes := [] }
    evalRefRvalueTb effMeta (dstIdOpt.getD 0) bodyLocals locals lTags st dstTy reqMut place vtables
  | .addressOf reqMut place =>
    evalAddressOfRvalueTb tmeta bodyLocals locals lTags st dstTy reqMut place vtables
  | .fakeAddressOf place =>
    match place.projection, getElem? bodyLocals place.localId, getElem? locals place.localId with
    | [.deref], Option.some _, Option.some .dead => .error .undefined
    | [.deref], Option.some baseTy, Option.some slot =>
      let ptrInfo := match baseTy with
        | .ref srcMut pt => Option.some (pt, Option.some srcMut)
        | .rawPtr _ pt => Option.some (pt, Option.none)
        | _ => Option.none
      match ptrInfo with
      | Option.none => .error .unsupported
      | Option.some (pt, checkRef) =>
        if isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt) then .error .unsupported
        else andThen (readSlotValTb st baseTy slot ((getElem? lTags place.localId).getD .none)) fun res =>
          match res with
          | (Option.none, _) => .error .undefined
          | (Option.some (v, tval), st1) => match checkRef with
            | Option.none => .ok (v, tval, locals, lTags, st1)
            | Option.some srcMut =>
              let srcFacts := lookupLocalFacts place.localId tmeta.localFacts
              let srcPtSize := lookupPointeeSize place.localId tmeta.pointeeSizes
              andThen (refValidInMemTb st1.mem srcMut pt v srcFacts srcPtSize vtables) fun () =>
                .ok (v, tval, locals, lTags, st1)
    | _, _, _ => .error .unsupported
  | .aggregateTuple fields =>
    match dstTy, fields with
    | .unit, [] => .ok (.unit, .none, locals, lTags, st)
    | .tuple fieldTys, _ =>
      andThen (evalAggOps fields) fun (typedVals, tagVals, ls1, ts1, st1) =>
        let vs := argValues typedVals
        if !checkValV2List vs fieldTys then .error .unsupported
        else finishAgg st1 (.tuple vs) (.seq tagVals) ls1 ts1
    | _, _ => .error .unsupported
  | .aggregateArray elemTy elems =>
    match dstTy with
    | .array dstElem dstLen =>
      if !MirTy.beq elemTy dstElem || !Nat.beq elems.length dstLen then .error .unsupported
      else andThen (evalAggOps elems) fun (typedVals, tagVals, ls1, ts1, st1) =>
        let vs := argValues typedVals
        if !checkValUniformV2 (fun v => checkValV2 v dstElem) vs then .error .unsupported
        else finishAgg st1 (.array vs) (.seq tagVals) ls1 ts1
    | _ => .error .unsupported
  | .repeat_ op elemTy count =>
    match dstTy with
    | .array dstElem dstLen =>
      if !MirTy.beq elemTy dstElem || !Nat.beq count dstLen then .error .unsupported
      else andThen (evalSomeOp op) fun (opTy, v, tval, ls1, ts1, st1) =>
        if !MirTy.beq opTy elemTy || !checkValV2 v elemTy then .error .unsupported
        else if Nat.beq count 0 then .ok (.array [], .seq [], ls1, ts1, st1)
        else finishAgg st1 (.array (List.replicate count v)) (.seq (List.replicate count tval)) ls1 ts1
    | _ => .error .unsupported
  | .aggregateRangeTo (.int .isize false) endOp =>
    if !MirTy.beq dstTy (.rangeTo (.int .isize false)) then .error .unsupported
    else andThen (evalUsizeOp locals lTags st endOp) fun (e, ls1, ts1, s1) => .ok (.rangeTo e, .none, ls1, ts1, s1)
  | .aggregateRangeFrom (.int .isize false) startOp =>
    if !MirTy.beq dstTy (.rangeFrom (.int .isize false)) then .error .unsupported
    else andThen (evalUsizeOp locals lTags st startOp) fun (s, ls1, ts1, s1) => .ok (.rangeFrom s, .none, ls1, ts1, s1)
  | .aggregateRange (.int .isize false) startOp endOp =>
    if !MirTy.beq dstTy (.range (.int .isize false)) then .error .unsupported
    else andThen (evalUsizeOp locals lTags st startOp) fun (s, ls1, ts1, s1) =>
      andThen (evalUsizeOp ls1 ts1 s1 endOp) fun (e, ls2, ts2, s2) => .ok (.range s e, .none, ls2, ts2, s2)
  | .aggregateRangeTo _ _ | .aggregateRangeFrom _ _ | .aggregateRange _ _ _ => .error .unsupported
  | .aggregateOption variantIdx innerTy payload =>
    if !MirTy.beq dstTy (.option innerTy) then .error .unsupported
    else match variantIdx, payload with
      | 0, Option.none => .ok (.optionVal Option.none, .none, locals, lTags, st)
      | 1, Option.some pOp =>
        andThen (evalSomeOp pOp) fun (pTy, pVal, ptval, ls1, ts1, st1) =>
          if !MirTy.beq pTy innerTy || !checkValV2 pVal innerTy then .error .unsupported
          else finishAgg st1 (.optionVal (Option.some pVal)) (.some ptval) ls1 ts1
      | _, _ => .error .unsupported
  | .aggregateStruct structTy fields =>
    let fieldTysOpt := match structTy with
      | .struct_ _ fs => Option.some fs
      | .recAdt id defn => match unfoldRecV2 id defn with | .struct_ _ fs => Option.some fs | _ => Option.none
      | _ => Option.none
    match fieldTysOpt with
    | Option.none => .error .unsupported
    | Option.some fieldTys =>
      if !MirTy.beq dstTy structTy then .error .unsupported
      else andThen (evalAggOps fields) fun (typedVals, tagVals, ls1, ts1, st1) =>
        let vs := argValues typedVals
        if !typedArgsMatchV2 typedVals fieldTys || !checkValV2List vs fieldTys then .error .unsupported
        else finishAgg st1 (.tuple vs) (.seq tagVals) ls1 ts1
  | .aggregateUnion unionTy fieldIdx valOp =>
    match unionTy with
    | .union_ _ fs =>
      if !MirTy.beq dstTy unionTy || !isSupportedV2DataTy unionTy then .error .unsupported
      else match layoutOfTyV2 unionTy, getElem? fs fieldIdx with
        | Option.some uLay, Option.some fTy =>
          andThen (evalSomeOp valOp) fun (argTy, argVal, _, ls1, ts1, st1) =>
            if !MirTy.beq argTy fTy || !checkValV2 argVal fTy then .error .unsupported
            else andThen (encodeValV2 profileV2TargetEndian fTy argVal) fun fBytes =>
              if !Nat.ble fBytes.length uLay.size || !unionBytesNoProv fBytes then .error .unsupported
              else
                let uBytes := fBytes ++ List.replicate (uLay.size - fBytes.length) .uninit
                .ok (.bytes uBytes, .none, ls1, ts1, st1)
        | _, _ => .error .unsupported
    | _ => .error .unsupported
  | .aggregateRawPtr pointeeTy mutability dataOp metaOp =>
    if !MirTy.beq dstTy (.rawPtr mutability pointeeTy) || isOverflowPairTy pointeeTy then .error .unsupported
    else andThen (evalSomeOp dataOp) fun res => match res with
      | (.rawPtr dataMut dataPt, .ptr p, dataTval, ls1, ts1, st1) =>
        if isUnsizedTy dataPt || !IntWidth.beq p.width .isize ||
            (Mutability.beq dataMut .shared && Mutability.beq mutability .mut) then .error .unsupported
        else andThen (evalOperandToSlotTb bodyLocals ls1 ts1 st1 metaOp) fun mres => match mres with
          | (_, Option.none, _, _, _, _) => .error .undefined
          | (metaTy, Option.some metaVal, _, ls2, ts2, st2) =>
            match pointeeTy with
            | .slice elem =>
              if isUnsizedTy elem then .error .unsupported
              else match metaTy, metaVal with
                | .int .isize false, .scalar sv =>
                  if IntWidth.beq sv.width .isize && !sv.signed && sv.wf then
                    .ok (.slicePtr p (UInt64.ofNat sv.bits.toNat), dataTval, ls2, ts2, st2)
                  else .error .unsupported
                | _, _ => .error .unsupported
            | .str =>
              match metaTy, metaVal with
              | .int .isize false, .scalar sv =>
                if IntWidth.beq sv.width .isize && !sv.signed && sv.wf then
                  .ok (.slicePtr p (UInt64.ofNat sv.bits.toNat), dataTval, ls2, ts2, st2)
                else .error .unsupported
              | _, _ => .error .unsupported
            | _ =>
              if isUnsizedTy pointeeTy then .error .unsupported
              else match metaTy, metaVal with
                | .unit, .unit => .ok (.ptr p, dataTval, ls2, ts2, st2)
                | _, _ => .error .unsupported
      | _ => .error .unsupported
  | .aggregateAdtEnum enumTy vi fields =>
    match layoutOfTyV2 enumTy, adtVariantsV2 enumTy with
    | Option.some _, Option.some vs =>
      match getElem? vs vi with
      | Option.some (.struct_ _ fieldTys) =>
        if !MirTy.beq enumTy dstTy then .error .unsupported
        else andThen (evalAggOps fields) fun (typedVals, tagVals, ls1, ts1, st1) =>
          let vals := argValues typedVals
          if !typedArgsMatchV2 typedVals fieldTys || !checkValV2List vals fieldTys then .error .unsupported
          else finishAgg st1 (.adtVal vi (.tuple vals)) (.some (.seq tagVals)) ls1 ts1
      | _ => .error .unsupported
    | _, _ =>
      andThen (evalFieldlessEnumAggregateV2 locals st.mem dstTy enumTy vi fields) fun (v, ls1, mem1) =>
        .ok (v, .none, ls1, lTags, { st with mem := mem1 })
  | .aggregateOrdering tagBits =>
    if !MirTy.beq dstTy .ordering then .error .unsupported
    else match orderingOfTagBits tagBits with
      | Option.some ord => .ok (.ordering ord, .none, locals, lTags, st)
      | Option.none => .error .unsupported
  | .unsupported => .error .unsupported

end Trusted.MirSemantics

end
