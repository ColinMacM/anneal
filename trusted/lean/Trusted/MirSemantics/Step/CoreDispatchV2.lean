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

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Small-Step Execution Cluster: `CoreDispatchV2` (`Trusted.MirSemantics.Step.CoreDispatchV2`)

Profile v2 core and alloc contract call dispatch helpers.
-/

/-- Checked signed Rust `pointer::offset` in `m`: decodes signed `isize` count
`countSv` via `decodeScalar`, delegating non-negative offsets to `ptrAddInMem`
and negative offsets `-(k + 1)` to `ptrSubInMem` with magnitude `k + 1`.

Models `<*const T>::offset`, `<*mut T>::offset`, `<*const T>::byte_offset`,
and `<*mut T>::byte_offset` (`elemSize = 1`;
`library/core/src/ptr/const_ptr.rs:349-405`, `mut_ptr.rs:352-410`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Because every
live allocation has length strictly below `isizeMaxBytes` (`2^63`), a negative
byte delta `>= 2^63` can never remain in bounds of an allocation (and is
non-zero, so it is also UB without provenance); for ZSTs (`elemSize = 0`),
`delta = 0 < isizeMaxBytes` succeeds even for `count = isize::MIN`. -/
noncomputable def ptrOffsetInMem (m : MemoryState) (elemSize : Nat)
    (p : PtrVal) (countSv : ScalarVal) : Except FaultKind PtrVal :=
  if !IntWidth.beq countSv.width .isize || !countSv.signed then
    .error .unsupported
  else
    match decodeScalar countSv with
    | .ofNat n => ptrAddInMem m elemSize p n
    | .negSucc k => ptrSubInMem m elemSize p (k + 1)

/-- Shared dispatcher for sized element-stride raw-pointer arithmetic
(`.ptrOffset`, `.ptrSub`, `.ptrWrappingOffset`, `.ptrWrappingAdd`,
`.ptrWrappingSub`). Checks mutability, pointee/destination type agreement,
sizedness, `isize`/`usize` signedness, and `layoutOfTyV2 pointee` with
`lay.size < isizeMaxBytes` before invoking `step lay.size p countSv`. -/
noncomputable def execPtrElemArith (reqMut : Mutability) (pointee : MirTy)
    (wantSigned : Bool) (args : List (MirTy × Val)) (dstTy : MirTy)
    (step : Nat → PtrVal → ScalarVal → Except FaultKind PtrVal) :
    Except FaultKind Val :=
  match args with
  | [(.rawPtr argMut argPt, .ptr p), (.int .isize argSigned, .scalar countSv)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy (.rawPtr reqMut pointee) || isUnsizedTy pointee ||
        argSigned != wantSigned || !IntWidth.beq p.width .isize ||
        !IntWidth.beq countSv.width .isize ||
        countSv.signed != wantSigned then
      .error .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some ptLay =>
        if !Nat.blt ptLay.size isizeMaxBytes then
          .error .unsupported
        else
          match step ptLay.size p countSv with
          | .error k => .error k
          | .ok p' => .ok (.ptr p')
  | _ => .error .unsupported

/-- Shared dispatcher for byte-stride raw-pointer arithmetic (`.ptrByteOffset`,
`.ptrByteAdd`, `.ptrByteSub`, `.ptrWrappingByteOffset`, `.ptrWrappingByteAdd`,
`.ptrWrappingByteSub`). Admits both sized pointees (`Val.ptr`) and unsized
`[T]` / `str` wide pointers (`Val.slicePtr`), preserving wide metadata as in
`self.cast::<u8>().<op>(count).with_metadata_of(self)`
(`library/core/src/ptr/const_ptr.rs:402-405,485-487,881-884,993-996,1073-1075,1152-1154`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def execPtrByteArith (reqMut : Mutability) (pointee : MirTy)
    (wantSigned : Bool) (args : List (MirTy × Val)) (dstTy : MirTy)
    (step : PtrVal → ScalarVal → Except FaultKind PtrVal) :
    Except FaultKind Val :=
  match args with
  | [(.rawPtr argMut argPt, argV), (.int .isize argSigned, .scalar countSv)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy (.rawPtr reqMut pointee) ||
        !isSupportedV2LocalTy (.rawPtr reqMut pointee) ||
        argSigned != wantSigned || !IntWidth.beq countSv.width .isize ||
        countSv.signed != wantSigned then
      .error .unsupported
    else
      match isUnsizedTy pointee, pointee, argV with
      | false, _, .ptr p =>
        if !IntWidth.beq p.width .isize then
          .error .unsupported
        else
          match step p countSv with
          | .error k => .error k
          | .ok p' => .ok (.ptr p')
      | true, .slice _, .slicePtr p len
      | true, .str, .slicePtr p len =>
        if !IntWidth.beq p.width .isize then
          .error .unsupported
        else
          match step p countSv with
          | .error k => .error k
          | .ok p' => .ok (.slicePtr p' len)
      | _, _, _ => .error .unsupported
  | _ => .error .unsupported

/-- Element-wise equality helper over two value lists using a fixed element
comparator (factored out for structural recursion in `arrayValEqV2`). -/
noncomputable def valEqListWith
    (f : Val → Val → Except FaultKind Bool) :
    List Val → List Val → Except FaultKind Bool
  | [], [] => .ok true
  | x :: xs, y :: ys =>
    match f x y with
    | .ok true => valEqListWith f xs ys
    | .ok false => .ok false
    | .error k => .error k
  | _, _ => .error .unsupported

/-- Structural value equality for `CoreCallOp.arrayEq` on Profile v2 scalar,
unit, ordering, and nested fixed-size array elements. -/
noncomputable def arrayValEqV2 : MirTy → Val → Val → Except FaultKind Bool
  | .int _ _, x, y
  | .bool, x, y
  | .char, x, y =>
    match evalBinOp .eq x y with
    | .ok (.bool b) => .ok b
    | .ok _ => .error .unsupported
    | .error k => .error k
  | .unit, .unit, .unit => .ok true
  | .ordering, .ordering .less, .ordering .less
  | .ordering, .ordering .equal, .ordering .equal
  | .ordering, .ordering .greater, .ordering .greater => .ok true
  | .ordering, .ordering _, .ordering _ => .ok false
  | .array elem _, .array xs, .array ys =>
    valEqListWith (arrayValEqV2 elem) xs ys
  | _, _, _ => .error .unsupported

/-- Load the pointee value of type `ty` behind a valid reference pointer `p`
(a provenance-free pointer addresses a zero-sized value decoded from no
bytes). -/
noncomputable def loadRefPointeeV2 (m : MemoryState) (ty : MirTy)
    (p : PtrVal) : Except FaultKind Val :=
  match p.allocId with
  | none =>
    match decodeValV2 profileV2TargetEndian ty [] with
    | .ok (some v) => .ok v
    | .ok none => .error .undefined
    | .error k => .error k
  | some aid =>
    match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
    | .ok (some v) => .ok v
    | .ok none => .error .undefined
    | .error k => .error k

/-- Extract `u8` scalar byte values from a captured `[u8; N]` value. -/
noncomputable def byteArrayVals? : List Val → Option (List UInt8)
  | [] => some []
  | .scalar sv :: rest =>
    if IntWidth.beq sv.width .i8 && !sv.signed && sv.wf then
      match byteArrayVals? rest with
      | some bs => some (UInt8.ofNat sv.bits.toNat :: bs)
      | none => none
    else
      none
  | _ => none

/-- Execute `to_{le,be,ne}_bytes` against byte order `endian`. -/
noncomputable def execIntToBytes (endian : TargetEndian) (w : IntWidth)
    (s : Bool) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind Val :=
  match args with
  | [(.int argW argS, .scalar sv)] =>
    if !IntWidth.beq w argW || !IntWidth.beq sv.width w ||
        s != argS || sv.signed != s ||
        !MirTy.beq dstTy (.array (.int .i8 false) w.byteSize) || !sv.wf then
      .error .unsupported
    else
      let bytes := encodeUInt endian w.byteSize sv.bits.toNat
      .ok (.array (bytes.map (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)))
  | _ => .error .unsupported

/-- Execute `from_{le,be,ne}_bytes` against byte order `endian`. -/
noncomputable def execIntFromBytes (endian : TargetEndian) (w : IntWidth)
    (s : Bool) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind Val :=
  match args with
  | [(.array (.int .i8 false) len, .array vs)] =>
    if !Nat.beq len w.byteSize || !Nat.beq vs.length w.byteSize ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      match byteArrayVals? vs with
      | none => .error .unsupported
      | some bs =>
        let raw := decodeUInt endian bs
        .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 raw)⟩)
  | _ => .error .unsupported

/-- Whether the thin (or slice data) pointer `p` is null, decided as
`.ptrIsNull` decides it in `execCoreCallOp`: a provenance-free pointer is null
iff its offset is `0`; a pointer in bounds or one past the end of a known
allocation is not null; and a pointer into an unknown allocation or out of
bounds of a known one (which may alias address `0` at runtime) fails closed
with `.unsupported`. `.nonNullNewUnchecked` faults `.undefined` on `true`. -/
noncomputable def nonNullPtrNullInMem (m : MemoryState) (p : PtrVal) :
    Except FaultKind Bool :=
  if !IntWidth.beq p.width .isize then
    .error .unsupported
  else
    match p.allocId with
    | none => .ok (Nat.beq p.offsetBytes.toNat 0)
    | some aid =>
      match findAllocation aid m.allocations with
      | none => .error .unsupported
      | some a =>
        if Nat.ble p.offsetBytes.toNat a.bytes.length then .ok false
        else .error .unsupported

/-- Whether the thin (or slice data) pointers `p` and `q` have equal
addresses, for `core::ptr::eq` (`.rawPtrEq`). Addresses are decided only when
the model fixes them relative to each other:

- Two provenance-free pointers, or two pointers into the same allocation,
  compare their offsets.
- Pointers into two distinct live allocations, each strictly in bounds
  (`offset < size`), are unequal: distinct live allocations occupy disjoint
  address ranges, so no in-bounds byte address is shared.
- A provenance-free null pointer differs from a pointer that
  `nonNullPtrNullInMem` decides is non-null.

Every other pair fails closed with `.unsupported`: a provenance-free non-null
address (such as `NonNull::dangling`, whose documentation notes that "the
address of the returned pointer may potentially be that of a valid pointer")
may coincide with any allocation's address, and a one-past-the-end pointer may
coincide with the start of another allocation. Provenance is otherwise
ignored, as `a == b` on raw pointers compares addresses
(`library/core/src/ptr/mod.rs:2465-2467`, `non_null.rs:110-113`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def ptrAddrEqInMem (m : MemoryState) (p q : PtrVal) :
    Except FaultKind Bool :=
  if !IntWidth.beq p.width .isize || !IntWidth.beq q.width .isize then
    .error .unsupported
  else
    match p.allocId, q.allocId with
    | none, none => .ok (Nat.beq p.offsetBytes.toNat q.offsetBytes.toNat)
    | some a, some b =>
      if Nat.beq a b then
        .ok (Nat.beq p.offsetBytes.toNat q.offsetBytes.toNat)
      else
        match findAllocation a m.allocations, findAllocation b m.allocations with
        | some aa, some ab =>
          if aa.live && ab.live && Nat.blt p.offsetBytes.toNat aa.bytes.length &&
              Nat.blt q.offsetBytes.toNat ab.bytes.length then
            .ok false
          else .error .unsupported
        | _, _ => .error .unsupported
    | none, some _ =>
      if Nat.beq p.offsetBytes.toNat 0 then
        match nonNullPtrNullInMem m q with
        | .ok false => .ok false
        | _ => .error .unsupported
      else .error .unsupported
    | some _, none =>
      if Nat.beq q.offsetBytes.toNat 0 then
        match nonNullPtrNullInMem m p with
        | .ok false => .ok false
        | _ => .error .unsupported
      else .error .unsupported

/-- Whether `.struct_ lay fs` is a single-field transparent wrapper around
`inner` (`fieldOffsets = [0]`, `fs = [inner]`, and its size and alignment agree
with `layoutOfTyV2 inner`), matching `core::mem::ManuallyDrop<T>`
(`library/core/src/mem/manually_drop.rs:156-163`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def isTransparentWrapperStructV2 (inner : MirTy)
    (lay : StructLayout) (fs : List MirTy) : Bool :=
  match lay.fieldOffsets, fs with
  | [0], [f] =>
    if !MirTy.beq inner f then
      false
    else
      match layoutOfTyV2 inner with
      | some innerLay =>
        Nat.beq lay.size innerLay.size &&
          Nat.beq lay.alignLog2 innerLay.alignLog2
      | none => false
  | _, _ => false

/-- Whether `muTy` is the lowering of `core::mem::MaybeUninit<inner>` for a
pointer-free payload `inner`: the `.union_` with fields
`[.unit, ManuallyDrop<T>]` (`isTransparentWrapperStructV2` wrapping `inner`)
and the size and alignment of `inner`, matching the pinned definition
(`library/core/src/mem/maybe_uninit.rs:351-358`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "#[lang = "maybe_uninit"]
> #[derive(Copy)]
> #[repr(transparent)]
> #[rustc_pub_transparent]
> pub union MaybeUninit<T> {
>     uninit: (),
>     value: ManuallyDrop<T>,
> }"

`inner` must be inhabited, sized, pointer-free data without function
pointers or interior mutability (`isSupportedV2DataTy` on the union), so
every byte of a `MaybeUninit<inner>` value is provenance-free and
`assume_init`'s `intrinsics::assert_inhabited::<T>()` abort is
unreachable. -/
noncomputable def isMaybeUninitTyV2 (inner : MirTy) : MirTy → Bool
  | .union_ lay [.unit, .struct_ mdLay [f]] =>
    isTransparentWrapperStructV2 inner mdLay [f] &&
      !isUnsizedTy inner && isInhabitedV2Ty inner &&
      !tyContainsUnsafeCellOrAtomic inner &&
      isSupportedV2DataTy (.union_ lay [.unit, .struct_ mdLay [f]]) &&
      (match layoutOfTyV2 inner,
          layoutOfTyV2 (.union_ lay [.unit, .struct_ mdLay [f]]) with
       | some innerLay, some muLay =>
         Nat.beq innerLay.size muLay.size &&
           Nat.beq innerLay.alignLog2 muLay.alignLog2 &&
           Nat.blt muLay.size isizeMaxBytes
       | _, _ => false)
  | _ => false

/-- Byte size of `muTy` when it is `MaybeUninit<inner>` (`isMaybeUninitTyV2`),
or `none` otherwise. -/
noncomputable def maybeUninitSizeV2 (inner muTy : MirTy) : Option Nat :=
  if !isMaybeUninitTyV2 inner muTy then
    none
  else
    (layoutOfTyV2 muTy).map LayoutData.size

/-- Execute `MaybeUninit::<T>::write(&mut self, val: T) -> &mut T` against
`m` for `T = inner` and `self : &mut muTy` holding `p`, returning the updated
memory (`library/core/src/mem/maybe_uninit.rs:573-577`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn write(&mut self, val: T) -> &mut T {
>     *self = MaybeUninit::new(val);
>     // SAFETY: We just initialized this value.
>     unsafe { self.assume_init_mut() }
> }"

Validates `self` as a `&mut MaybeUninit<T>` (`refValidInMem`, which admits
uninitialized bytes) and stores `encodeValV2 inner v`, which is
`MaybeUninit::new(val)`'s byte image (padding bytes uninitialized). A
provenance-free `self` addresses only a zero-sized `T`. -/
noncomputable def execMaybeUninitWrite (m : MemoryState) (inner muTy : MirTy)
    (p : PtrVal) (v : Val) : Except FaultKind MemoryState :=
  if !isMaybeUninitTyV2 inner muTy || !checkValV2 v inner then
    .error .unsupported
  else
    match refValidInMem m .mut muTy (.ptr p) with
    | .error k => .error k
    | .ok () =>
      match layoutOfTyV2 inner, p.allocId with
      | none, _ => .error .unsupported
      | some lay, none =>
        if Nat.blt 0 lay.size then .error .undefined else .ok m
      | some _, some aid => storeIndirectV2 m inner ⟨aid, p.offsetBytes.toNat⟩ v

/-- Whether `core` implements `From<Src> for Dst` as a lossless integer
widening for `Src = int srcW srcS` and `Dst = int dstW dstS`: every value of
`Src` is a value of `Dst`. A same-signedness widening needs at least as many
bits; an unsigned-to-signed widening needs strictly more. Signed-to-unsigned
and narrowing pairs are lossy (`library/core/src/convert/num.rs:72-86`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, asserts both
bounds):

> "debug_assert!(<$large>::MIN as i128 <= <$small>::MIN as i128);
> debug_assert!(<$small>::MAX as u128 <= <$large>::MAX as u128);" -/
noncomputable def intWidenLosslessV2 (srcW : IntWidth) (srcS : Bool)
    (dstW : IntWidth) (dstS : Bool) : Bool :=
  if srcS == dstS then Nat.ble srcW.bitWidth dstW.bitWidth
  else !srcS && Nat.blt srcW.bitWidth dstW.bitWidth

/-- Whether `ty` is the synthetic `.struct_` lowering of
`core::ops::range::RangeInclusive<Idx>` for `Idx = idx`, whose fields are
`start: Idx, end: Idx, exhausted: bool` in declaration order
(`library/core/src/ops/range.rs:357-371`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Capture checks the field offsets
against `rustc`'s layout. -/
noncomputable def isRangeInclusiveTyV2 (idx : MirTy) : MirTy → Bool
  | .struct_ _ [f0, f1, f2] =>
    MirTy.beq f0 idx && MirTy.beq f1 idx && MirTy.beq f2 .bool
  | _ => false

/-- The UTF-8 encoding of the Unicode scalar value `u` (one to four bytes),
as `char::encode_utf8` produces it. -/
noncomputable def utf8EncodeScalarV2 (u : Nat) : List UInt8 :=
  match Nat.blt u 0x80 with
  | true => [UInt8.ofNat u]
  | false =>
    let u1 := Nat.div u 64
    let bLast := UInt8.ofNat (0x80 + Nat.mod u 64)
    match Nat.blt u 0x800 with
    | true => [UInt8.ofNat (0xC0 + u1), bLast]
    | false =>
      let u2 := Nat.div u1 64
      let bMid := UInt8.ofNat (0x80 + Nat.mod u1 64)
      match Nat.blt u 0x10000 with
      | true => [UInt8.ofNat (0xE0 + u2), bMid, bLast]
      | false =>
        [UInt8.ofNat (0xF0 + Nat.div u2 64), UInt8.ofNat (0x80 + Nat.mod u2 64),
          bMid, bLast]

/-- Byte-wise equality of two byte lists. -/
noncomputable def bytesEqV2 : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && bytesEqV2 xs ys
  | _, _ => false

/-- Length of the prefix of `bs[..len]` left after repeatedly removing a
trailing copy of `needle`, with at most `fuel` removals. -/
noncomputable def strTrimEndLenV2 (needle bs : List UInt8) : Nat → Nat → Nat
  | 0, len => len
  | fuel + 1, len =>
    let n := needle.length
    if Nat.beq n 0 || Nat.blt len n then
      len
    else if bytesEqV2 ((bs.take len).drop (len - n)) needle then
      strTrimEndLenV2 needle bs fuel (len - n)
    else
      len

/-- The `len` initialized bytes of the `&str` `(p, len)` in `m`, or `none` when
any byte is uninitialized or out of bounds. -/
noncomputable def strBytesInMemV2 (m : MemoryState) (p : PtrVal)
    (len : UInt64) : Option (List UInt8) :=
  if Nat.beq len.toNat 0 then
    some []
  else
    match p.allocId with
    | none => none
    | some aid =>
      match findAllocation aid m.allocations with
      | none => none
      | some a =>
        let slice := (a.bytes.drop p.offsetBytes.toNat).take len.toNat
        if !Nat.beq slice.length len.toNat then none else initBytes? slice

/-- Execute a closed-world `CoreCallOp` primitive in Profile v2 against memory
`m`. Every argument and result is checked against the callee's `core`
signature, and any mismatch is `.unsupported`.

- `.sliceLen`: `<[T]>::len(&self)` is `ptr::metadata(self)`
  (`library/core/src/slice/mod.rs:116-118`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so it reads no element and is
  admitted for every slice element type `refValidInMem` admits. Lean also
  re-validates the `&[T]` argument, which is conservative: a reference passed
  to a function is considered live. On raw slice pointers (`*const [T]` /
  `*mut [T]`), `.sliceLen` models `<*const [T]>::len` and `<*mut [T]>::len`
  (`library/core/src/ptr/const_ptr.rs:1459-1461`,
  `library/core/src/ptr/mut_ptr.rs:1736-1738`, same pin), which return
  `ptr::metadata(self)` directly without dereferencing, alignment, or
  `refValidInMem` checks (even on null or dangling raw slice pointers).
- `.sliceAsPtr elem` / `.sliceAsMutPtr elem`: `<[T]>::as_ptr(&self) -> *const T`
  and `<[T]>::as_mut_ptr(&mut self) -> *mut T`
  (`library/core/src/slice/mod.rs:722-760`, same pin):

  > "pub const fn as_ptr(&self) -> *const T {
  >     self as *const [T] as *const T
  > }"
  > "#[rustc_no_writable]
  > pub const fn as_mut_ptr(&mut self) -> *mut T {
  >     self as *mut [T] as *mut T
  > }"

  Validates the `&[T]` / `&mut [T]` reference via `refValidInMem` and returns
  its data pointer `.ptr p` preserving provenance. Under Tree Borrows
  (`execCoreCallTb`), `as_mut_ptr` runs its transient `FnEntry` retag with
  `implicitWrites := false` matching `#[rustc_no_writable]`, so the returned
  raw pointer begins in `Reserved` rather than `Unique`.
- `.sliceFromRawParts elem` / `.sliceFromRawPartsMut elem`:
  `core::slice::from_raw_parts` and `core::slice::from_raw_parts_mut`
  (`library/core/src/slice/raw.rs:124-196`, same pin):

  > "&*ptr::slice_from_raw_parts(data, len)"
  > "&mut *ptr::slice_from_raw_parts_mut(data, len)"

  Validates non-null, alignment, `len * size_of::<T>() <= isize::MAX`,
  single live allocation containment, mutability (for `.mut` with
  `len * size > 0`), and initialized valid `elem` values via `refValidInMem`,
  and returns `.slicePtr p len`. Under Tree Borrows (`execCoreCallTb`),
  reborrows the raw pointer's tag into a shared `&[T]` / mutable `&mut [T]`
  reference via `tbReborrowVal`.
- `.sliceGetUncheckedRangeTo`/`RangeFrom`/`Range`: see
  `sliceGetUncheckedCheck`. The input integer-slice reference is
  validated at its own mutability `inMut`. Capture produces these only for
  `get_unchecked(&self)` on `[Int]`, as `&[Int] -> &[Int]`, so the
  `&[Int] -> &mut [Int]` arm (`.undefined`) is unreachable.
- `.sliceGetUncheckedIndex`: `<[T]>::get_unchecked(idx: usize) -> &T` for
  sized ref-free elements (`library/core/src/slice/index.rs:237-255`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), UB when
  `idx >= len`.
- `.ptrAdd`: see `ptrAddInMem`.
- `.ptrOffset`, `.ptrSub`: checked signed/unsigned element-stride pointer
  arithmetic via `ptrOffsetInMem` / `ptrSubInMem` (`execPtrElemArith`).
- `.ptrWrappingOffset`, `.ptrWrappingAdd`, `.ptrWrappingSub`: modular 64-bit
  element-stride wrapping pointer arithmetic preserving provenance without UB
  via `ptrWrappingAdd` / `ptrWrappingSub` (`execPtrElemArith`).
- `.ptrByteOffset`, `.ptrByteAdd`, `.ptrByteSub`, `.ptrWrappingByteOffset`,
  `.ptrWrappingByteAdd`, `.ptrWrappingByteSub`: byte-stride (`elemSize = 1`)
  variants for sized and unsized (`[T]` / `str`) raw pointers via
  `execPtrByteArith`, preserving wide-pointer metadata.
- `.ptrIsNull`: returns `true` iff a provenance-free pointer has offset `0`
  (considering only the data pointer for slice raw pointers), returns `false`
  for a pointer in bounds or one-past-the-end of a known allocation, and fails
  closed with `.unsupported` on unknown allocations or out-of-bounds
  provenance offsets (`library/core/src/ptr/{const_ptr,mut_ptr}.rs:22-35`,
  `library/core/src/ptr/docs/is_null.md:1-18`,
  `library/core/src/ptr/mod.rs:126-141`, same pin):

  > "Note that unsized types have many possible null pointers, as only the
  > raw data pointer is considered, not their length, vtable, etc."
  > "In-bounds pointers are never null, so the method will never panic for
  > such pointers."
  > "To remain maximally conservative, we stop execution when we don't
  > know whether the pointer is null or not."
- `.ptrNull`: returns the provenance-free zero-address thin raw pointer
  `.ptr ⟨none, 0, .isize⟩` for any sized admitted pointee `pointee`
  (`!isUnsizedTy pointee && isSupportedV2PointeeTy pointee`), performing no
  memory access and never raising UB at construction time
  (`library/core/src/ptr/mod.rs:1488-1519`, same pin):

  > "pub const fn null<T: ?Sized + Thin>() -> *const T"
  > "pub const fn null_mut<T: ?Sized + Thin>() -> *mut T"
- `.ptrSliceFromRawParts`: takes `(data: *const/*mut elem, len: usize)` and
  returns the wide raw slice pointer
  `.slicePtr p (UInt64.ofNat lenSv.bits.toNat)` at `*const [elem]` /
  `*mut [elem]` (`isSizedNoRefV2Ty elem`), preserving `data`'s exact address
  and provenance and `len` metadata with no dereference, bounds, null, or
  alignment check at construction time
  (`library/core/src/ptr/mod.rs:1596-1636`, same pin):

  > "pub const fn slice_from_raw_parts<T>(data: *const T, len: usize)"
  > "pub const fn slice_from_raw_parts_mut<T>(data: *mut T, len: usize)"
- `.ptrIsAligned`: checks `offset % 2^lay.alignLog2 == 0` for `alignLog2 = 0`
  or provenance-free pointers, and for provenance-bearing pointers checks
  `offset % 2^lay.alignLog2 == 0` only when `lay.alignLog2 ≤ a.alignLog2`,
  failing closed with `.unsupported` when the allocation's modeled alignment
  bound is smaller than the pointee's (since a lower bound does not fix
  whether the runtime base address happens to satisfy the stricter alignment;
  `library/core/src/ptr/const_ptr.rs:1332-1337`,
  `library/core/src/ptr/mut_ptr.rs:1598-1603`, same pin):

  > "pub fn is_aligned(self) -> bool where T: Sized {
  >     self.is_aligned_to(align_of::<T>())
  > }"
- `.ptrReadUnaligned`: reads `lay.size` bytes with alignment requirement
  `0` (`align = 1`), fails closed with `.unsupported` if any read byte carries
  pointer provenance (`anyByteHasProv`, preserving CTFE `OFFSET_IS_ADDR = false`
  as `execPtrCopyNonoverlapping` does), and decodes a valid `ty` value; a ZST
  read still requires
  a non-null pointer (failing closed with `.unsupported` on unknown or
  out-of-bounds provenance pointers, matching `.ptrIsNull`;
  `library/core/src/ptr/mod.rs:18-20`, `1744-1748`, `1812-1824`,
  `const_ptr.rs:1207-1213`, `mut_ptr.rs:1299-1305`, same pin):

  > "A [null] pointer is *never* valid for reads/writes."
  > "For memory accesses of [size zero][zst], *every* non-null pointer is
  > valid for reads/writes."
  > "`src` must be [valid] for reads."
  > "`src` must point to a properly initialized value of type `T`."
- `.ptrRead`: aligned bitwise load (`core::ptr::read`, `<*const T>::read`,
  `<*mut T>::read`, `library/core/src/ptr/mod.rs:41-44,1587-1598,1694-1735`,
  `const_ptr.rs:1166-1171`, `mut_ptr.rs:1258-1263`, same pin). Reads
  `lay.size` bytes at alignment `lay.alignLog2`, fails closed with
  `.unsupported` if any read byte carries pointer provenance (`anyByteHasProv`),
  and decodes a valid `ty` value (faulting `.undefined` on null, unaligned,
  dead, out-of-bounds, uninitialized, or invalid bit patterns); for ZSTs,
  requires proper alignment via `checkZeroByteCopyPtr` (allowing aligned null
  pointers per `mod.rs:41,1591,1598,1731`) before decoding `[]`:

  > "`src` must be [valid] for reads or `T` must be a ZST."
  > "`src` must be properly aligned."
  > "Note that even if `T` has size `0`, the pointer must be properly aligned."
- `.usizeUncheckedSub`: UB exactly when `rhs > lhs`, which is the
  precondition of `usize::unchecked_sub`
  (`library/core/src/num/uint_macros.rs:1139-1146`, same pin):

  > "assert_unsafe_precondition!(
  >     check_language_ub,
  >     concat!(stringify!($SelfT), "::unchecked_sub cannot overflow"),
  >     (
  >         lhs: $SelfT = self,
  >         rhs: $SelfT = rhs,
  >     ) => !lhs.overflowing_sub(rhs).1,
  > );"
- `.intFromLeBytes`, `.intFromBeBytes`, `.intFromNeBytes`: reconstruct an
  integer from `[u8; size_of::<Self>()]` via `decodeUInt`, matching
  `library/core/src/num/uint_macros.rs:{4054-4056,4083-4085,4126-4129}` and
  `library/core/src/num/int_macros.rs:{3856-3858,3885-3887,3928-3931}`
  (same pin):

  > "pub const fn from_le_bytes(bytes: [u8; size_of::<Self>()]) -> Self {
  >     Self::from_le(Self::from_ne_bytes(bytes))
  > }"
  > "pub const fn from_be_bytes(bytes: [u8; size_of::<Self>()]) -> Self {
  >     Self::from_be(Self::from_ne_bytes(bytes))
  > }"
  > "pub const fn from_ne_bytes(bytes: [u8; size_of::<Self>()]) -> Self {
  >     unsafe { mem::transmute(bytes) }
  > }"
- `.intToLeBytes`, `.intToBeBytes`, `.intToNeBytes`: convert an integer to
  `[u8; size_of::<Self>()]` in little-endian, big-endian, or
  `profileV2TargetEndian` native byte order (`encodeUInt`).
- `.memSizeOf`: returns `lay.size` from `layoutOfTyV2 ty` for sized Profile v2
  types, matching `library/core/src/mem/mod.rs:373-375` (same pin). A size of
  `isize::MAX + 1` bytes or more, which `rustc`'s layout computation rejects,
  fails closed with `.unsupported` instead of truncating:

  > "pub const fn size_of<T>() -> usize {
  >     <T as SizedTypeProperties>::SIZE
  > }"
- `.memAlignOf`: returns `2 ^ lay.alignLog2` from `layoutOfTyV2 ty` for sized
  Profile v2 types, matching `library/core/src/mem/mod.rs:528-530` (same pin):

  > "pub const fn align_of<T>() -> usize {
  >     <T as SizedTypeProperties>::ALIGN
  > }"
- `.memForget`: consumes a valid `T` and returns `()` without running drop
  glue, matching `library/core/src/mem/mod.rs:189-191` (same pin). Only types
  that own no heap buffer (`!tyHasHeapHandleV2`) are admitted, so forgetting
  never leaks a modeled allocation and no drop glue is skipped:

  > "pub const fn forget<T>(t: T) {
  >     let _ = ManuallyDrop::new(t);
  > }"
- `.memZeroed`: decodes `zeroLay.size` zero bytes
  (`List.replicate zeroLay.size 0`) via `decodeValV2 profileV2TargetEndian ty`
  for sized, non-heap-handle Profile v2 types. When all-zero bytes are valid
  for `ty`, this produces the zeroed value matching
  `library/core/src/mem/mod.rs:710-716` (same pin):

  > "pub const unsafe fn zeroed<T>() -> T {
  >     unsafe {
  >         intrinsics::assert_zero_valid::<T>();
  >         MaybeUninit::zeroed().assume_init()
  >     }
  > }"

  For types where all-zero bytes are invalid (such as `&T`, `!`, or enums
  without a zero discriminant), `rustc` either aborts via `panic_nounwind`
  (`assert_zero_valid`) or, where the default lax init check does not inspect
  composite elements (such as arrays of such enums), exhibits UB. Anneal
  intentionally fails closed with `.unsupported` whenever decoding/validating
  all-zero bytes fails (or when layout/handle checks fail), so it neither
  treats a defined abort as `.undefined` nor claims to model that UB.
- `.memSizeOfVal`: validates the input `&pointee` reference (`refValidInMem`)
  and returns `lay.size` for sized Profile v2 pointees, byte length `len` for
  unsized `str`, or `len * elemLay.size` for unsized `[T]` (over sized-no-ref
  or owned-data elements whose layout matches `rustc`), failing closed with
  `.unsupported` when the byte size reaches `isizeMaxBytes`, matching
  `library/core/src/mem/mod.rs:401-404` (same pin):

  > "pub const fn size_of_val<T: ?Sized>(val: &T) -> usize {
  >     unsafe { intrinsics::size_of_val(val) }
  > }"
- `.strAsBytes`: validates `&str` (`refValidInMem m .shared .str ...`) and
  returns the identical `.slicePtr p len` at `&[u8]`, matching
  `library/core/src/str/mod.rs:498-501` (same pin):

  > "pub const fn as_bytes(&self) -> &[u8] {
  >     unsafe { mem::transmute(self) }
  > }"
- `.ptrCast`: preserves raw pointer address and provenance across thin-to-thin,
  wide-to-thin (dropping slice/`str` metadata), and same-pointee slice/`str`
  wide-to-wide `*const T -> *const U` (`.shared`) or `*mut T -> *mut U` (`.mut`)
  casts without dereferencing, matching
  `library/core/src/ptr/const_ptr.rs:48-50` and
  `library/core/src/ptr/mut_ptr.rs:31-33` (same pin):

  > "pub const fn cast<U>(self) -> *const U { self as _ }"
  > "pub const fn cast<U>(self) -> *mut U { self as _ }"

  On the `*mut T` model of `NonNull<T>`, `.ptrCast .mut` is also
  `NonNull::<T>::cast::<U>` and `NonNull::<T>::as_ptr`
  (`library/core/src/ptr/non_null.rs:398-404,499-502`, same pin):

  > "unsafe { mem::transmute::<Self, *mut T>(self) }"
  > "unsafe { transmute(self.as_ptr() as *mut U) }"
- `.nonNullNewUnchecked`: `NonNull::<T>::new_unchecked(ptr: *mut T)` returns
  `ptr` unchanged as the `*mut T` model of `NonNull<T>` when `ptr` is
  non-null, and faults with `.undefined` when it is null, deciding nullness of
  the (data) pointer as `.ptrIsNull` does (`nonNullPtrNullInMem`, failing
  closed with `.unsupported` when that is unknown;
  `library/core/src/ptr/non_null.rs:213-218,230-239`, same pin):

  > "// NEVER DO THAT!!! This is undefined behavior. ...
  > let ptr = unsafe { NonNull::<u32>::new_unchecked(std::ptr::null_mut()) };"
  > "assert_unsafe_precondition!(
  >     check_language_ub,
  >     "NonNull::new_unchecked requires that the pointer is non-null",
  >     (ptr: *mut () = ptr as *mut ()) => !ptr.is_null()
  > );
  > transmute(ptr)"

  A failed check either aborts (`panic_nounwind`, when UB checks are enabled)
  or produces an invalid `NonNull`; both fault here.
- `.ptrCastMut` / `.ptrCastConst`: `<*const T>::cast_mut` and
  `<*mut T>::cast_const` change only the pointer's mutability, returning the
  argument (address, provenance, and slice/`str` metadata) unchanged
  (`library/core/src/ptr/const_ptr.rs:145-147`, `mut_ptr.rs:134-136`, same
  pin):

  > "pub const fn cast_mut(self) -> *mut T {
  >     self as _
  > }"
  > "pub const fn cast_const(self) -> *const T {
  >     self as _
  > }"
- `.nonNullDangling`: `NonNull::<T>::dangling()` (on the `*mut T` model of
  `NonNull<T>`) and `ptr::dangling_mut::<T>()` return the provenance-free
  address `align_of::<T>()`, which is non-null
  (`library/core/src/ptr/non_null.rs:126-129`, `mod.rs:963-965`, same pin):

  > "let align = crate::mem::Alignment::of::<T>();
  > NonNull::without_provenance(align.as_nonzero_usize())"
- `.rawPtrEq`: `core::ptr::eq(a, b)` compares addresses as `a == b` does, and
  for slice and `str` pointers also lengths, deciding addresses with
  `ptrAddrEqInMem` (`library/core/src/ptr/mod.rs:2465-2467`, same pin):

  > "pub fn eq<T: PointeeSized>(a: *const T, b: *const T) -> bool {
  >     a == b
  > }"
- `.intFromWiden srcW srcS dstW dstS`: `<Dst as From<Src>>::from` is
  `small as Self` (`library/core/src/convert/num.rs:72-86`, same pin), so for
  a lossless pair (`intWidenLosslessV2`) it is the `IntToInt` cast
  `evalIntToIntCast`; every other pair is `.unsupported`.
- `.rangeInclusiveNew idx`: returns `RangeInclusive { start, end, exhausted:
  false }` (`library/core/src/ops/range.rs:390-392`, same pin) as the field
  tuple of the synthetic struct `dstTy` (`isRangeInclusiveTyV2`), for `idx` in
  the Profile v2 data fragment.
- `.strAsPtr`: validates `&str` and returns its data pointer at `*const u8`,
  preserving provenance (`self as *const str as *const u8`,
  `library/core/src/str/mod.rs:574-576`, same pin).
- `.arrayCopyClone elem len`: validates `&[elem; len]` and loads the array,
  the `ptr::read(array)` of `SpecArrayClone`'s `TrivialClone` specialization
  (`library/core/src/array/mod.rs:482-487`, same pin), for pointer-free data
  elements without interior mutability or function pointers. Capture admits
  only `TrivialClone` elements, whose `Clone` is a copy.
- `.strTrimEndMatchesChar`: validates `&str` and returns the prefix left after
  removing every trailing copy of the `char` pattern
  (`library/core/src/str/mod.rs:2627-2638`, same pin). `CharSearcher`'s
  `next_reject_back` returns the end of the last character that differs from
  the needle (`library/core/src/str/pattern.rs:479-499`). On valid UTF-8, a
  trailing occurrence of the needle's UTF-8 encoding always starts at a
  character boundary, so removing trailing copies of the encoded bytes
  (`strTrimEndLenV2`) gives the same index. Bytes that are not valid UTF-8
  (`validUtf8Bytes`), on which the searcher's behavior is a library-level
  precondition violation, fail closed with `.unsupported`.
A failed `core` precondition faults with `.undefined` instead of panicking,
so no call unwinds (see `UnwindAction`). -/
noncomputable def execCoreCallOp (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Except FaultKind Val :=
  match op, args with
  | .sliceLen, [(.ref reqMut (.slice elem), .slicePtr p len)] =>
    if !MirTy.beq dstTy (.int .isize false) then
      .error .unsupported
    else
      match refValidInMem m reqMut (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () =>
        .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
  | .sliceLen, [(.rawPtr _ (.slice elem), .slicePtr _ len)] =>
    if !MirTy.beq dstTy (.int .isize false) || !isSupportedV2PointeeTy elem then
      .error .unsupported
    else
      .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
  | .sliceAsPtr elem, [(.ref .shared (.slice argElem), .slicePtr p len)] =>
    if !MirTy.beq elem argElem || !MirTy.beq dstTy (.rawPtr .shared elem) ||
        isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .shared (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  | .sliceAsMutPtr elem, [(.ref .mut (.slice argElem), .slicePtr p len)] =>
    if !MirTy.beq elem argElem || !MirTy.beq dstTy (.rawPtr .mut elem) ||
        isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .mut (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  | .sliceFromRawParts elem,
      [(.rawPtr .shared argElem, .ptr p), (.int .isize false, .scalar lenSv)] =>
    if !MirTy.beq elem argElem || !MirTy.beq dstTy (.ref .shared (.slice elem)) ||
        isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq p.width .isize || !lenSv.wf then
      .error .unsupported
    else
      let len := UInt64.ofNat (truncateBits .isize lenSv.bits).toNat
      match refValidInMem m .shared (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.slicePtr p len)
  | .sliceFromRawPartsMut elem,
      [(.rawPtr .mut argElem, .ptr p), (.int .isize false, .scalar lenSv)] =>
    if !MirTy.beq elem argElem || !MirTy.beq dstTy (.ref .mut (.slice elem)) ||
        isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq p.width .isize || !lenSv.wf then
      .error .unsupported
    else
      let len := UInt64.ofNat (truncateBits .isize lenSv.bits).toNat
      match refValidInMem m .mut (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.slicePtr p len)
  | .sliceGetUncheckedRangeTo,
      [(.ref inMut (.slice (.int w s)), .slicePtr p len),
       (.rangeTo (.int .isize false), .rangeTo endOff)] =>
    match dstTy with
    | .ref outMut (.slice (.int outW outS)) =>
      if !IntWidth.beq w outW || !(s == outS) then
        .error .unsupported
      else if Mutability.beq inMut .shared && Mutability.beq outMut .mut then
        .error .undefined
      else
        match refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          sliceGetUncheckedCheck m p len.toNat 0 endOff.toNat w.byteSize
    | _ => .error .unsupported
  | .sliceGetUncheckedRangeFrom,
      [(.ref inMut (.slice (.int w s)), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)] =>
    match dstTy with
    | .ref outMut (.slice (.int outW outS)) =>
      if !IntWidth.beq w outW || !(s == outS) then
        .error .unsupported
      else if Mutability.beq inMut .shared && Mutability.beq outMut .mut then
        .error .undefined
      else
        match refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          sliceGetUncheckedCheck m p len.toNat startOff.toNat len.toNat
            w.byteSize
    | _ => .error .unsupported
  | .sliceGetUncheckedRange,
      [(.ref inMut (.slice (.int w s)), .slicePtr p len),
       (.range (.int .isize false), .range startOff endOff)] =>
    match dstTy with
    | .ref outMut (.slice (.int outW outS)) =>
      if !IntWidth.beq w outW || !(s == outS) then
        .error .unsupported
      else if Mutability.beq inMut .shared && Mutability.beq outMut .mut then
        .error .undefined
      else
        match refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          sliceGetUncheckedCheck m p len.toNat startOff.toNat endOff.toNat
            w.byteSize
    | _ => .error .unsupported
  | .sliceGetUncheckedIndex,
      [(.ref inMut (.slice elem), .slicePtr p len),
       (.int .isize false, .scalar idxSv)] =>
    match dstTy with
    | .ref outMut outElem =>
      if !isSizedNoRefV2Ty elem || !MirTy.beq elem outElem then
        .error .unsupported
      else if Mutability.beq inMut .shared && Mutability.beq outMut .mut then
        .error .undefined
      else
        match refValidInMem m inMut (.slice elem) (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          let idx := (truncateBits .isize idxSv.bits).toNat
          if !Nat.blt idx len.toNat then
            .error .undefined
          else
            match layoutOfTyV2 elem with
            | none => .error .unsupported
            | some lay =>
              match ptrAddInMem m lay.size p idx with
              | .error k => .error k
              | .ok p' => .ok (.ptr p')
    | _ => .error .unsupported
  | .ptrAdd reqMut pointee,
      [(.rawPtr argMut argPt, .ptr p), (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy (.rawPtr reqMut pointee) || isUnsizedTy pointee then
      .error .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some lay =>
        match ptrAddInMem m lay.size p countSv.bits.toNat with
        | .error k => .error k
        | .ok p' => .ok (.ptr p')
  | .ptrOffset reqMut pointee, args =>
    execPtrElemArith reqMut pointee true args dstTy (ptrOffsetInMem m)
  | .ptrSub reqMut pointee, args =>
    execPtrElemArith reqMut pointee false args dstTy
      (fun sz p sv => ptrSubInMem m sz p (truncateBits .isize sv.bits).toNat)
  | .ptrWrappingOffset reqMut pointee, args =>
    execPtrElemArith reqMut pointee true args dstTy
      (fun sz p sv => .ok (ptrWrappingAdd sz p (truncateBits .isize sv.bits).toNat))
  | .ptrWrappingAdd reqMut pointee, args =>
    execPtrElemArith reqMut pointee false args dstTy
      (fun sz p sv => .ok (ptrWrappingAdd sz p (truncateBits .isize sv.bits).toNat))
  | .ptrWrappingSub reqMut pointee, args =>
    execPtrElemArith reqMut pointee false args dstTy
      (fun sz p sv => .ok (ptrWrappingSub sz p (truncateBits .isize sv.bits).toNat))
  | .ptrByteOffset reqMut pointee, args =>
    execPtrByteArith reqMut pointee true args dstTy (ptrOffsetInMem m 1)
  | .ptrByteAdd reqMut pointee, args =>
    execPtrByteArith reqMut pointee false args dstTy
      (fun p sv => ptrAddInMem m 1 p (truncateBits .isize sv.bits).toNat)
  | .ptrByteSub reqMut pointee, args =>
    execPtrByteArith reqMut pointee false args dstTy
      (fun p sv => ptrSubInMem m 1 p (truncateBits .isize sv.bits).toNat)
  | .ptrWrappingByteOffset reqMut pointee, args =>
    execPtrByteArith reqMut pointee true args dstTy
      (fun p sv => .ok (ptrWrappingAdd 1 p (truncateBits .isize sv.bits).toNat))
  | .ptrWrappingByteAdd reqMut pointee, args =>
    execPtrByteArith reqMut pointee false args dstTy
      (fun p sv => .ok (ptrWrappingAdd 1 p (truncateBits .isize sv.bits).toNat))
  | .ptrWrappingByteSub reqMut pointee, args =>
    execPtrByteArith reqMut pointee false args dstTy
      (fun p sv => .ok (ptrWrappingSub 1 p (truncateBits .isize sv.bits).toNat))
  -- A provenance-free pointer is null iff its address offset is 0. A pointer
  -- carrying allocation provenance is guaranteed non-null while in bounds or
  -- one-past-the-end of a known allocation; unknown allocations or
  -- out-of-bounds offsets (e.g., from caller-side wrapping arithmetic) can
  -- alias address 0 at runtime, so fail closed with `.unsupported`.
  | .ptrIsNull reqMut pointee, [(.rawPtr argMut argPt, argV)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy .bool ||
        !isSupportedV2LocalTy (.rawPtr reqMut pointee) then
      .error .unsupported
    else
      let checkPtr : PtrVal → Except FaultKind Val := fun p =>
        if !IntWidth.beq p.width .isize then
          .error .unsupported
        else
          match p.allocId with
          | none => .ok (.bool (Nat.beq p.offsetBytes.toNat 0))
          | some aid =>
            match findAllocation aid m.allocations with
            | none => .error .unsupported
            | some a =>
              if Nat.ble p.offsetBytes.toNat a.bytes.length then
                .ok (.bool false)
              else
                .error .unsupported
      match isUnsizedTy pointee, argV with
      | false, .ptr p => checkPtr p
      | true, .slicePtr p _ =>
        match pointee with
        | .slice _ => checkPtr p
        | _ => .error .unsupported
      | _, _ => .error .unsupported
  | .ptrNull reqMut pointee, [] =>
    if !MirTy.beq dstTy (.rawPtr reqMut pointee) || isUnsizedTy pointee ||
        !isSupportedV2PointeeTy pointee then
      .error .unsupported
    else
      .ok (.ptr ⟨none, 0, .isize⟩)
  | .ptrSliceFromRawParts reqMut elem,
      [(.rawPtr argMut argPt, .ptr p), (.int .isize false, .scalar lenSv)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq elem argPt ||
        !MirTy.beq dstTy (.rawPtr reqMut (.slice elem)) ||
        isUnsizedTy elem || !isSizedNoRefV2Ty elem ||
        !IntWidth.beq p.width .isize ||
        !IntWidth.beq lenSv.width .isize || lenSv.signed || !lenSv.wf then
      .error .unsupported
    else
      .ok (.slicePtr p (UInt64.ofNat lenSv.bits.toNat))
  -- Deterministic alignment check: fails closed with `.unsupported` when the
  -- pointer carries an allocation whose modeled `alignLog2` bound is smaller
  -- than `2^lay.alignLog2`, since a lower allocation alignment bound does not
  -- determine whether the runtime base address happens to satisfy the higher
  -- alignment.
  | .ptrIsAligned reqMut pointee, [(.rawPtr argMut argPt, .ptr p)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy .bool || isUnsizedTy pointee ||
        !isSupportedV2PointeeTy pointee || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some lay =>
        if Nat.beq lay.alignLog2 0 then
          .ok (.bool true)
        else
          match p.allocId with
          | none =>
            .ok (.bool
              (Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0))
          | some aid =>
            match findAllocation aid m.allocations with
            | none => .error .unsupported
            | some a =>
              if !Nat.ble lay.alignLog2 a.alignLog2 then
                .error .unsupported
              else
                .ok (.bool
                  (Nat.beq
                    (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0))
  | .ptrReadUnaligned reqMut ty, [(.rawPtr argMut argPt, .ptr p)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq ty argPt ||
        !MirTy.beq dstTy ty || isUnsizedTy ty ||
        !isSupportedV2PointeeTy ty || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match p.allocId with
        | none =>
          if !Nat.beq lay.size 0 || Nat.beq p.offsetBytes.toNat 0 then
            .error .undefined
          else
            match decodeValV2 profileV2TargetEndian ty [] with
            | .ok (some v) => .ok v
            | .ok none => .error .undefined
            | .error k => .error k
        | some aid =>
          if Nat.beq lay.size 0 then
            match findAllocation aid m.allocations with
            | none => .error .unsupported
            | some a =>
              if !Nat.ble p.offsetBytes.toNat a.bytes.length then
                .error .unsupported
              else
                match readBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 0 with
                | .error k => .error k
                | .ok bytes =>
                  match decodeValV2 profileV2TargetEndian ty bytes with
                  | .ok (some v) => .ok v
                  | .ok none => .error .undefined
                  | .error k => .error k
          else
            match readBytes m ⟨aid, p.offsetBytes.toNat⟩ lay.size 0 with
            | .error k => .error k
            | .ok bytes =>
              if anyByteHasProv bytes then
                .error .unsupported
              else
                match decodeValV2 profileV2TargetEndian ty bytes with
                | .ok (some v) => .ok v
                | .ok none => .error .undefined
                | .error k => .error k
  | .ptrRead reqMut ty, [(.rawPtr argMut argPt, .ptr p)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq ty argPt ||
        !MirTy.beq dstTy ty || isUnsizedTy ty ||
        !isSupportedV2PointeeTy ty || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        if Nat.beq lay.size 0 then
          match checkZeroByteCopyPtr m false lay.alignLog2 p with
          | .error k => .error k
          | .ok () =>
            match decodeValV2 profileV2TargetEndian ty [] with
            | .ok (some v) => .ok v
            | .ok none => .error .undefined
            | .error k => .error k
        else
          match p.allocId with
          | none => .error .undefined
          | some aid =>
            match readBytes m ⟨aid, p.offsetBytes.toNat⟩ lay.size lay.alignLog2 with
            | .error k => .error k
            | .ok readBs =>
              if anyByteHasProv readBs then
                .error .unsupported
              else
                match decodeValV2 profileV2TargetEndian ty readBs with
                | .ok (some v) => .ok v
                | .ok none => .error .undefined
                | .error k => .error k
  | .usizeUncheckedSub,
      [(.int .isize false, .scalar lSv), (.int .isize false, .scalar rSv)] =>
    if !MirTy.beq dstTy (.int .isize false) then
      .error .unsupported
    else if !Nat.ble rSv.bits.toNat lSv.bits.toNat then
      .error .undefined
    else
      let diff := lSv.bits.toNat - rSv.bits.toNat
      .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 diff)⟩)
  | .intToLeBytes w s, args => execIntToBytes .little w s args dstTy
  | .intFromLeBytes w s, args => execIntFromBytes .little w s args dstTy
  | .intToBeBytes w s, args => execIntToBytes .big w s args dstTy
  | .intFromBeBytes w s, args => execIntFromBytes .big w s args dstTy
  | .intToNeBytes w s, args =>
    execIntToBytes profileV2TargetEndian w s args dstTy
  | .intFromNeBytes w s, args =>
    execIntFromBytes profileV2TargetEndian w s args dstTy
  | .memSizeOf ty, [] =>
    if !MirTy.beq dstTy (.int .isize false) || isUnsizedTy ty ||
        !isSupportedV2LocalTy ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        if !Nat.blt lay.size isizeMaxBytes then
          .error .unsupported
        else
          .ok (.scalar ⟨.isize, false,
            truncateBits .isize (BitVec.ofNat 128 lay.size)⟩)
  | .memAlignOf ty, [] =>
    if !MirTy.beq dstTy (.int .isize false) || isUnsizedTy ty ||
        !isSupportedV2LocalTy ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        if !Nat.blt (Nat.pow 2 lay.alignLog2) isizeMaxBytes then
          .error .unsupported
        else
          .ok (.scalar ⟨.isize, false,
            truncateBits .isize (BitVec.ofNat 128 (Nat.pow 2 lay.alignLog2))⟩)
  | .memForget ty, [(argTy, v)] =>
    if !MirTy.beq ty argTy || !MirTy.beq dstTy .unit ||
        !isSupportedV2LocalTy ty || tyHasHeapHandleV2 ty || !checkValV2 v ty then
      .error .unsupported
    else
      .ok .unit
  | .arrayEq elem len,
      [(.ref m1 (.array e1 n1), .ptr p1), (.ref m2 (.array e2 n2), .ptr p2)] =>
    if !MirTy.beq dstTy .bool || !MirTy.beq elem e1 || !MirTy.beq elem e2 ||
        !Nat.beq len n1 || !Nat.beq len n2 || !isArrayEqElemSupported elem then
      .error .unsupported
    else
      match refValidInMem m m1 (.array elem len) (.ptr p1),
          refValidInMem m m2 (.array elem len) (.ptr p2) with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok (), .ok () =>
        let loadArr (p : PtrVal) : Except FaultKind (List Val) :=
          match p.allocId with
          | none =>
            match decodeValV2 profileV2TargetEndian (.array elem len) [] with
            | .ok (some (.array vs)) => .ok vs
            | .ok _ => .error .unsupported
            | .error k => .error k
          | some aid =>
            match loadIndirectV2 m (.array elem len) ⟨aid, p.offsetBytes.toNat⟩ with
            | .ok (some (.array vs)) => .ok vs
            | .ok none => .error .undefined
            | .ok (some _) => .error .unsupported
            | .error k => .error k
        match loadArr p1, loadArr p2 with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok vs1, .ok vs2 =>
          match valEqListWith (arrayValEqV2 elem) vs1 vs2 with
          | .ok b => .ok (.bool b)
          | .error k => .error k
  -- `<T as PartialEq>::ne` on a primitive or fixed array `T` is the negation
  -- of the structural `eq`, as in `core`'s provided method
  -- (`library/core/src/cmp.rs`, `rust-lang/rust`
  -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  -- "fn ne(&self, other: &Rhs) -> bool {" ... "!self.eq(other)".
  | .partialEqNe ty, [(.ref m1 t1, .ptr p1), (.ref m2 t2, .ptr p2)] =>
    if !MirTy.beq dstTy .bool || !MirTy.beq ty t1 || !MirTy.beq ty t2 ||
        !isArrayEqElemSupported ty then
      .error .unsupported
    else
      match refValidInMem m m1 ty (.ptr p1), refValidInMem m m2 ty (.ptr p2) with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok (), .ok () =>
        match loadRefPointeeV2 m ty p1, loadRefPointeeV2 m ty p2 with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok v1, .ok v2 =>
          match arrayValEqV2 ty v1 v2 with
          | .ok b => .ok (.bool !b)
          | .error k => .error k
  | .memZeroed ty, [] =>
    -- `isOverflowPairTy ty` is load-bearing: `layoutOfTyV2` inherits
    -- `layoutOfTy`'s `some (overflowPairLayout w)` for overflow-pair tuples
    -- `.tuple [.int w _, .bool]`, and `decodeValV2` delegates to `decodeVal`,
    -- which decodes all-zero bytes to a valid overflow pair. That unverified
    -- fixed layout must not be exposed to byte-level memory ops (see
    -- `isSupportedV2LocalTy` in `Enum.lean`).
    if !MirTy.beq dstTy ty || isUnsizedTy ty ||
        !isSupportedV2LocalTy ty || isOverflowPairTy ty ||
        tyHasHeapHandleV2 ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some zeroLay =>
        -- Defense-in-depth against layouts `>= isize::MAX + 1` (rejected by
        -- `rustc`), preventing an unbounded `List.replicate` in the kernel.
        if !Nat.blt zeroLay.size isizeMaxBytes then
          .error .unsupported
        else
          match decodeValV2 profileV2TargetEndian ty
              (List.replicate zeroLay.size (AllocByte.init 0 none)) with
          | .error _ => .error .unsupported
          | .ok none => .error .unsupported
          | .ok (some v) =>
            if !checkValV2 v ty || !refsValidInMem m ty v then
              .error .unsupported
            else
              .ok v
  | .memSizeOfVal pointee, [(.ref .shared argPt, argVal)] =>
    if !MirTy.beq dstTy (.int .isize false) || !MirTy.beq pointee argPt then
      .error .unsupported
    else
      match refValidInMem m .shared pointee argVal with
      | .error k => .error k
      | .ok () =>
        let sizeBytes? : Option Nat :=
          match pointee, argVal with
          | .str, .slicePtr _ len => some len.toNat
          | .slice elem, .slicePtr _ len =>
            match layoutOfTyV2 elem with
            | some elemLay => some (len.toNat * elemLay.size)
            | none => none
          | _, .ptr _ =>
            if isUnsizedTy pointee then none
            else (layoutOfTyV2 pointee).map LayoutData.size
          | _, _ => none
        match sizeBytes? with
        | none => .error .unsupported
        | some sz =>
          -- Defense-in-depth: `refValidInMem` already bounds `sz` by the
          -- finite allocation's byte length.
          if !Nat.blt sz isizeMaxBytes then
            .error .unsupported
          else
            .ok (.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 sz)⟩)
  | .memAlignOfVal pointee, [(.ref .shared argPt, argVal)] =>
    if !MirTy.beq dstTy (.int .isize false) || !MirTy.beq pointee argPt then
      .error .unsupported
    else
      match refValidInMem m .shared pointee argVal with
      | .error k => .error k
      | .ok () =>
        let alignBytes? : Option Nat :=
          match pointee, argVal with
          | .str, .slicePtr _ _ => some 1
          | .slice elem, .slicePtr _ _ =>
            match layoutOfTyV2 elem with
            | some elemLay => some (Nat.pow 2 elemLay.alignLog2)
            | none => none
          | _, .ptr _ =>
            if isUnsizedTy pointee then none
            else (layoutOfTyV2 pointee).map (fun lay => Nat.pow 2 lay.alignLog2)
          | _, _ => none
        match alignBytes? with
        | none => .error .unsupported
        | some al =>
          if !Nat.blt al isizeMaxBytes then
            .error .unsupported
          else
            .ok (.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 al)⟩)
  | .strAsBytes, [(.ref .shared .str, .slicePtr p len)] =>
    if !MirTy.beq dstTy (.ref .shared (.slice (.int .i8 false))) then
      .error .unsupported
    else
      match refValidInMem m .shared .str (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.slicePtr p len)
  | .ptrCast reqMut, [(.rawPtr argMut argPt, argVal)] =>
    match dstTy with
    | .rawPtr dstMut dstPt =>
      if !Mutability.beq reqMut argMut || !Mutability.beq reqMut dstMut then
        .error .unsupported
      else
        match argPt, argVal, dstPt with
        | .slice elem, .slicePtr p len, .slice dstElem =>
          if isUnsizedTy elem || !MirTy.beq elem dstElem then
            .error .unsupported
          else
            .ok (.slicePtr p len)
        | .str, .slicePtr p len, .str =>
          .ok (.slicePtr p len)
        | .slice elem, .slicePtr p _, _ =>
          if isUnsizedTy elem || isUnsizedTy dstPt then .error .unsupported else .ok (.ptr p)
        | .str, .slicePtr p _, _ =>
          if isUnsizedTy dstPt then .error .unsupported else .ok (.ptr p)
        | _, .ptr p, _ =>
          if isUnsizedTy argPt || isUnsizedTy dstPt then .error .unsupported else .ok (.ptr p)
        | _, _, _ => .error .unsupported
    | _ => .error .unsupported
  | .nonNullNewUnchecked pointee, [(.rawPtr .mut argPt, argV)] =>
    if !MirTy.beq pointee argPt || !MirTy.beq dstTy (.rawPtr .mut pointee) ||
        !isSupportedV2LocalTy (.rawPtr .mut pointee) then
      .error .unsupported
    else
      let dataPtr? : Option PtrVal :=
        match isUnsizedTy pointee, pointee, argV with
        | false, _, .ptr p => some p
        | true, .slice _, .slicePtr p _ => some p
        | true, .str, .slicePtr p _ => some p
        | _, _, _ => none
      match dataPtr? with
      | none => .error .unsupported
      | some p =>
        match nonNullPtrNullInMem m p with
        | .error k => .error k
        | .ok true => .error .undefined
        | .ok false => .ok argV
  | .ptrCastMut pointee, [(.rawPtr .shared argPt, argV)] =>
    if !MirTy.beq pointee argPt || !MirTy.beq dstTy (.rawPtr .mut pointee) ||
        !isSupportedV2LocalTy (.rawPtr .mut pointee) then
      .error .unsupported
    else
      match isUnsizedTy pointee, pointee, argV with
      | false, _, .ptr _ | true, .slice _, .slicePtr _ _ | true, .str, .slicePtr _ _ =>
        .ok argV
      | _, _, _ => .error .unsupported
  | .ptrCastConst pointee, [(.rawPtr .mut argPt, argV)] =>
    if !MirTy.beq pointee argPt || !MirTy.beq dstTy (.rawPtr .shared pointee) ||
        !isSupportedV2LocalTy (.rawPtr .shared pointee) then
      .error .unsupported
    else
      match isUnsizedTy pointee, pointee, argV with
      | false, _, .ptr _ | true, .slice _, .slicePtr _ _ | true, .str, .slicePtr _ _ =>
        .ok argV
      | _, _, _ => .error .unsupported
  | .nonNullDangling pointee, [] =>
    if !MirTy.beq dstTy (.rawPtr .mut pointee) || isUnsizedTy pointee ||
        !isSupportedV2PointeeTy pointee then
      .error .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some lay =>
        if !Nat.blt (Nat.pow 2 lay.alignLog2) isizeMaxBytes then
          .error .unsupported
        else
          .ok (.ptr ⟨none, UInt64.ofNat (Nat.pow 2 lay.alignLog2), .isize⟩)
  | .rawPtrEq pointee, [(.rawPtr .shared aPt, aV), (.rawPtr .shared bPt, bV)] =>
    if !MirTy.beq pointee aPt || !MirTy.beq pointee bPt || !MirTy.beq dstTy .bool ||
        !isSupportedV2LocalTy (.rawPtr .shared pointee) then
      .error .unsupported
    else
      match isUnsizedTy pointee, pointee, aV, bV with
      | false, _, .ptr p, .ptr q =>
        match ptrAddrEqInMem m p q with
        | .error k => .error k
        | .ok b => .ok (.bool b)
      | true, .slice _, .slicePtr p lp, .slicePtr q lq
      | true, .str, .slicePtr p lp, .slicePtr q lq =>
        -- Wide pointers are equal iff both addresses and lengths are.
        if !Nat.beq lp.toNat lq.toNat then
          .ok (.bool false)
        else
          match ptrAddrEqInMem m p q with
          | .error k => .error k
          | .ok b => .ok (.bool b)
      | _, _, _, _ => .error .unsupported
  -- `core::mem::ManuallyDrop::<T>::new(value: T) -> ManuallyDrop<T>`
  -- (`library/core/src/mem/manually_drop.rs:182-184`, `rust-lang/rust`
  -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  -- "pub const fn new(value: T) -> ManuallyDrop<T> {
  --     ManuallyDrop { value: MaybeDangling::new(value) }
  -- }"
  | .manuallyDropNew ty, [(argTy, v)] =>
    match dstTy with
    | .struct_ lay fs =>
      if !MirTy.beq ty argTy ||
          !isTransparentWrapperStructV2 ty lay fs ||
          !isSupportedV2LocalTy dstTy ||
          !checkValV2 v ty then
        .error .unsupported
      else if !refsValidInMem m ty v then
        .error .undefined
      else
        .ok (.tuple [v])
    | _ => .error .unsupported
  -- `core::mem::ManuallyDrop::<T>::into_inner(slot: ManuallyDrop<T>) -> T`
  -- (`library/core/src/mem/manually_drop.rs:197-201`, same pin):
  -- "pub const fn into_inner(slot: ManuallyDrop<T>) -> T {
  --     unsafe { (&raw const slot).cast::<T>().read() }
  -- }"
  | .manuallyDropIntoInner ty, [(.struct_ lay fs, .tuple [v])] =>
    if !MirTy.beq ty dstTy ||
        !isTransparentWrapperStructV2 ty lay fs ||
        !isSupportedV2LocalTy (.struct_ lay fs) ||
        !checkValV2 v ty then
      .error .unsupported
    else if !refsValidInMem m ty v then
      .error .undefined
    else
      .ok v
  -- `<core::mem::ManuallyDrop<T> as Deref>::deref` and
  -- `<core::mem::ManuallyDrop<T> as DerefMut>::deref_mut`
  -- (`library/core/src/mem/manually_drop.rs:256-272`, same pin):
  -- "fn deref(&self) -> &T { self.value.as_ref() }"
  -- "fn deref_mut(&mut self) -> &mut T { self.value.as_mut() }"
  | .manuallyDropDeref reqMut ty, [(.ref argMut (.struct_ lay fs), .ptr p)] =>
    match dstTy with
    | .ref dstMut outTy =>
      if !Mutability.beq reqMut argMut || !Mutability.beq reqMut dstMut ||
          !MirTy.beq ty outTy ||
          !isTransparentWrapperStructV2 ty lay fs ||
          !isSupportedV2LocalTy (.ref reqMut (.struct_ lay fs)) ||
          !isSupportedV2LocalTy (.ref reqMut ty) then
        .error .unsupported
      else
        match refValidInMem m reqMut (.struct_ lay fs) (.ptr p) with
        | .error k => .error k
        | .ok () => .ok (.ptr p)
    | _ => .error .unsupported
  -- `MaybeUninit::<T>::uninit() -> MaybeUninit<T>`
  -- (`library/core/src/mem/maybe_uninit.rs:429-431`, same pin):
  -- "pub const fn uninit() -> MaybeUninit<T> {
  --     MaybeUninit { uninit: () }
  -- }"
  -- The active `()` field covers no byte, so every byte is uninitialized.
  | .maybeUninitUninit ty, [] =>
    match maybeUninitSizeV2 ty dstTy with
    | none => .error .unsupported
    | some sz => .ok (.bytes (List.replicate sz .uninit))
  -- `MaybeUninit::<T>::new(val: T) -> MaybeUninit<T>`
  -- (`library/core/src/mem/maybe_uninit.rs:406-408`, same pin):
  -- "pub const fn new(val: T) -> MaybeUninit<T> {
  --     MaybeUninit { value: ManuallyDrop::new(val) }
  -- }"
  | .maybeUninitNew ty, [(argTy, v)] =>
    if !MirTy.beq ty argTy || !checkValV2 v ty then
      .error .unsupported
    else
      match maybeUninitSizeV2 ty dstTy with
      | none => .error .unsupported
      | some sz =>
        match encodeValV2 profileV2TargetEndian ty v with
        | .error k => .error k
        | .ok bs =>
          if !Nat.beq bs.length sz || !unionBytesNoProv bs then
            .error .unsupported
          else
            .ok (.bytes bs)
  -- `MaybeUninit::<T>::zeroed() -> MaybeUninit<T>`
  -- (`library/core/src/mem/maybe_uninit.rs:479-484`, same pin):
  -- "let mut u = MaybeUninit::<T>::uninit();
  --  unsafe { u.as_mut_ptr().write_bytes(0u8, 1) };
  --  u"
  | .maybeUninitZeroed ty, [] =>
    match maybeUninitSizeV2 ty dstTy with
    | none => .error .unsupported
    | some sz => .ok (.bytes (List.replicate sz (AllocByte.init 0 none)))
  -- `MaybeUninit::<T>::as_ptr(&self) -> *const T` and
  -- `MaybeUninit::<T>::as_mut_ptr(&mut self) -> *mut T`
  -- (`library/core/src/mem/maybe_uninit.rs:616-619,658-661`, same pin):
  -- "self as *const _ as *const T" and "self as *mut _ as *mut T".
  -- Neither carries `#[rustc_no_writable]`.
  | .maybeUninitAsPtr ty, [(.ref .shared muTy, .ptr p)] =>
    if !MirTy.beq dstTy (.rawPtr .shared ty) || !isMaybeUninitTyV2 ty muTy ||
        !isSupportedV2LocalTy dstTy then
      .error .unsupported
    else
      match refValidInMem m .shared muTy (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  | .maybeUninitAsMutPtr ty, [(.ref .mut muTy, .ptr p)] =>
    if !MirTy.beq dstTy (.rawPtr .mut ty) || !isMaybeUninitTyV2 ty muTy ||
        !isSupportedV2LocalTy dstTy then
      .error .unsupported
    else
      match refValidInMem m .mut muTy (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  -- `MaybeUninit::<T>::assume_init(self) -> T`
  -- (`library/core/src/mem/maybe_uninit.rs:721-729`, same pin):
  -- "intrinsics::assert_inhabited::<T>();
  --  (&raw const self.value).cast::<T>().read()"
  -- The typed read of uninitialized or invalid bytes (`decodeValV2` returns
  -- `.ok none`) is undefined behavior.
  | .maybeUninitAssumeInit ty, [(muTy, .bytes bs)] =>
    if !MirTy.beq ty dstTy then
      .error .unsupported
    else
      match maybeUninitSizeV2 ty muTy with
      | none => .error .unsupported
      | some sz =>
        if !Nat.beq bs.length sz || !unionBytesNoProv bs then
          .error .unsupported
        else
          match decodeValV2 profileV2TargetEndian ty bs with
          | .ok (some v) => if checkValV2 v ty then .ok v else .error .undefined
          | .ok none => .error .undefined
          | .error k => .error k
  -- `MaybeUninit::<T>::assume_init_read(&self) -> T`
  -- (`library/core/src/mem/maybe_uninit.rs:793-800`, same pin):
  -- "intrinsics::assert_inhabited::<T>();
  --  self.as_ptr().read()"
  | .maybeUninitAssumeInitRead ty, [(.ref .shared muTy, .ptr p)] =>
    if !MirTy.beq ty dstTy || !isMaybeUninitTyV2 ty muTy then
      .error .unsupported
    else
      match refValidInMem m .shared muTy (.ptr p) with
      | .error k => .error k
      | .ok () => loadRefPointeeV2 m ty p
  -- `MaybeUninit::<T>::assume_init_ref(&self) -> &T` and
  -- `MaybeUninit::<T>::assume_init_mut(&mut self) -> &mut T`
  -- (`library/core/src/mem/maybe_uninit.rs:893-900,1010-1017`, same pin):
  -- "&*self.as_ptr()" and "&mut *self.as_mut_ptr()".
  -- The returned reference must point to a valid `T` (`refValidInMem` at
  -- `T` faults `.undefined` on uninitialized or invalid bytes).
  | .maybeUninitAssumeInitRef ty, [(.ref .shared muTy, .ptr p)] =>
    if !MirTy.beq dstTy (.ref .shared ty) || !isMaybeUninitTyV2 ty muTy ||
        !isSupportedV2LocalTy dstTy then
      .error .unsupported
    else
      match refValidInMem m .shared muTy (.ptr p) with
      | .error k => .error k
      | .ok () =>
        match refValidInMem m .shared ty (.ptr p) with
        | .error k => .error k
        | .ok () => .ok (.ptr p)
  | .maybeUninitAssumeInitMut ty, [(.ref .mut muTy, .ptr p)] =>
    if !MirTy.beq dstTy (.ref .mut ty) || !isMaybeUninitTyV2 ty muTy ||
        !isSupportedV2LocalTy dstTy then
      .error .unsupported
    else
      match refValidInMem m .mut muTy (.ptr p) with
      | .error k => .error k
      | .ok () =>
        match refValidInMem m .mut ty (.ptr p) with
        | .error k => .error k
        | .ok () => .ok (.ptr p)
  -- `core::intrinsics::simd::simd_splat` / `core::simd::Simd::<T, N>::splat`
  -- (`library/core/src/intrinsics/simd/mod.rs` and
  -- `library/portable-simd/crates/core_simd/src/vector.rs`, `rust-lang/rust`
  -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): replicates a validated scalar
  -- lane value across every lane of an admitted packed SIMD vector.
  | .simdSplat ty, [(argTy, argVal)] =>
    match ty with
    | .simd elem lanes alignLog2 =>
      if !MirTy.beq dstTy ty || !MirTy.beq argTy elem.toMirTy ||
          !simdAdmitted elem lanes alignLog2 ||
          !checkSimdLaneVal elem argVal then
        .error .unsupported
      else
        .ok (.array (List.replicate lanes argVal))
    | _ => .error .unsupported
  -- `core::simd::Simd::<T, N>::from_array`: converts a fixed array `[T; N]`
  -- into the lane-identical packed SIMD vector `Simd<T, N>` (same pin).
  | .simdFromArray ty, [(.array argElem argLen, .array vs)] =>
    match ty with
    | .simd elem lanes alignLog2 =>
      if !MirTy.beq dstTy ty || !MirTy.beq argElem elem.toMirTy ||
          !Nat.beq argLen lanes || !simdAdmitted elem lanes alignLog2 ||
          !checkValV2 (.array vs) ty then
        .error .unsupported
      else
        .ok (.array vs)
    | _ => .error .unsupported
  -- `core::simd::Simd::<T, N>::to_array`: extracts the lane values of an
  -- admitted packed SIMD vector `Simd<T, N>` into `[T; N]` (same pin).
  | .simdToArray ty, [(.simd argElem argLanes argAlign, .array vs)] =>
    match ty with
    | .simd elem lanes alignLog2 =>
      if !MirTy.beq (.simd argElem argLanes argAlign) ty ||
          !MirTy.beq dstTy (.array elem.toMirTy lanes) ||
          !simdAdmitted elem lanes alignLog2 ||
          !checkValV2 (.array vs) ty then
        .error .unsupported
      else
        .ok (.array vs)
    | _ => .error .unsupported
  | .intFromWiden srcW srcS dstW dstS, [(.int argW argS, .scalar sv)] =>
    if !IntWidth.beq argW srcW || argS != srcS || !IntWidth.beq sv.width srcW ||
        sv.signed != srcS || !sv.wf || !MirTy.beq dstTy (.int dstW dstS) ||
        !intWidenLosslessV2 srcW srcS dstW dstS then
      .error .unsupported
    else
      evalIntToIntCast (.scalar sv) (.int dstW dstS)
  | .rangeInclusiveNew idx, [(startTy, startV), (endTy, endV)] =>
    let v : Val := .tuple [startV, endV, .bool false]
    if !MirTy.beq startTy idx || !MirTy.beq endTy idx ||
        !isRangeInclusiveTyV2 idx dstTy || !isSupportedV2DataTy idx ||
        !checkValV2 v dstTy then
      .error .unsupported
    else
      match layoutOfTyV2 dstTy with
      | none => .error .unsupported
      | some _ => .ok v
  | .strAsPtr, [(.ref .shared .str, .slicePtr p len)] =>
    if !MirTy.beq dstTy (.rawPtr .shared (.int .i8 false)) ||
        !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .shared .str (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  | .arrayCopyClone elem len, [(.ref .shared argTy, .ptr p)] =>
    if !MirTy.beq argTy (.array elem len) || !MirTy.beq dstTy (.array elem len) ||
        !isSupportedV2DataTy (.array elem len) || tyContainsUnsafeCellOrAtomic elem ||
        tyHasFnPtrV2 elem || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .shared (.array elem len) (.ptr p) with
      | .error k => .error k
      | .ok () => loadRefPointeeV2 m (.array elem len) p
  | .strTrimEndMatchesChar,
      [(.ref .shared .str, .slicePtr p len), (.char, .char c)] =>
    if !MirTy.beq dstTy (.ref .shared .str) || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .shared .str (.slicePtr p len) with
      | .error k => .error k
      | .ok () =>
        match strBytesInMemV2 m p len with
        | none => .error .unsupported
        | some bs =>
          if !validUtf8Bytes bs then
            .error .unsupported
          else
            let newLen :=
              strTrimEndLenV2 (utf8EncodeScalarV2 c.toNat) bs bs.length bs.length
            .ok (.slicePtr p (UInt64.ofNat newLen))
  | _, _ => .error .unsupported

/-- Execute any `CoreCallOp` in Profile v2, threading updated `MemoryState`
for memory-mutating core contracts (`CoreContracts`) while delegating
slice, raw-pointer, integer byte-conversion, equality, and `size_of`
primitives to `execCoreCallOp`. The diverging `.panicAbort` never returns, so
a returning call fails closed with `.unsupported` (`evalTerminatorV2` handles
its `target = none` form). Exhaustive matching over `CoreCallOp` ensures new
constructors cannot silently fall through to the wrong executor. Safe
unconditional `CoreContracts` panics return `.panicked`. -/
noncomputable def execCoreCallWithMemOutcome (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome :=
  match op with
  | .sliceLen | .sliceAsPtr _ | .sliceAsMutPtr _
  | .sliceFromRawParts _ | .sliceFromRawPartsMut _
  | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex | .ptrAdd _ _
  | .ptrOffset _ _ | .ptrSub _ _ | .ptrWrappingOffset _ _ | .ptrWrappingAdd _ _
  | .ptrWrappingSub _ _ | .ptrByteOffset _ _ | .ptrByteAdd _ _
  | .ptrByteSub _ _ | .ptrWrappingByteOffset _ _ | .ptrWrappingByteAdd _ _
  | .ptrWrappingByteSub _ _
  | .intToBeBytes _ _ | .intFromBeBytes _ _ | .intToNeBytes _ _
  | .intFromNeBytes _ _ | .memZeroed _ | .memSizeOfVal _ | .memAlignOfVal _
  | .strAsBytes
  | .ptrCast _
  | .nonNullNewUnchecked _
  | .ptrIsNull _ _
  | .ptrIsAligned _ _
  | .ptrReadUnaligned _ _
  | .ptrNull _ _
  | .ptrSliceFromRawParts _ _
  | .ptrRead _ _
  | .ptrCastMut _ | .ptrCastConst _ | .nonNullDangling _ | .rawPtrEq _
  | .manuallyDropNew _
  | .manuallyDropIntoInner _
  | .manuallyDropDeref _ _
  | .maybeUninitUninit _ | .maybeUninitNew _ | .maybeUninitZeroed _
  | .maybeUninitAsPtr _ | .maybeUninitAsMutPtr _
  | .maybeUninitAssumeInit _ | .maybeUninitAssumeInitRead _
  | .maybeUninitAssumeInitRef _ | .maybeUninitAssumeInitMut _
  | .memAlignOf _ | .memForget _
  | .usizeUncheckedSub | .intToLeBytes _ _ | .intFromLeBytes _ _ | .memSizeOf _
  | .arrayEq _ _
  | .partialEqNe _
  | .simdSplat _ | .simdFromArray _ | .simdToArray _ =>
    match execCoreCallOp m op args dstTy with
    | .ok v => .ok v m
    | .error k => .fault k
  | .sliceIndexRange _ _ | .sliceIndexRangeFrom _ _ | .sliceIsEmpty _
  | .sliceIndexRangeTo _ _
  | .sliceCopyFromSlice _ | .sliceCopyWithin _ | .sliceFill _ | .memTake _
  | .sliceSplitAt _ _ | .numIsMultipleOf _ _ | .numNextMultipleOf _ _
  | .numDivCeil _ _ | .numCheckedAdd _ _ | .numCheckedMul _ _
  | .numCheckedSub _ _ | .numCheckedShl _ _ | .numSaturatingAdd _ _
  | .numSaturatingSub _ _ | .numSaturatingMul _ _
  | .numWrappingShl _ _ | .numWrappingShr _ _
  | .numRotateLeft _ _ | .numRotateRight _ _ | .numLeadingZeros _ _
  | .numCountOnes _ _ | .numTrailingZeros _ _ | .numCountZeros _ _
  | .numSwapBytes _ _ | .numReverseBits _ _ | .numToLe _ _ | .numFromLe _ _
  | .numToBe _ _ | .numFromBe _ _ | .numNextPowerOfTwo _ _
  | .numIsPowerOfTwo _ | .nonZeroGet _ _ | .nonZeroNew _ _
  | .nonZeroNewUnchecked _ _
  | .numOverflowingAdd _ _ | .numOverflowingSub _ _ | .numOverflowingMul _ _
  | .cmpMin _ _ | .cmpMax _ _ | .cmpClamp _ _ | .memReplace _ | .memSwap _
  | .ptrWriteUnaligned _
  | .ptrWriteBytes _
  | .ptrCopyNonoverlapping _ _ | .ptrCopyFromNonoverlapping _ | .ptrWrite _
  | .ptrCopy _ _ | .ptrCopyFrom _ | .ptrSwap _ | .optionIsSome _
  | .optionIsNone _ | .optionTake _ | .optionUnwrap _ | .tryBranchResult _ _
  | .tryBranchOption _ | .fromResidualResult _ _ | .fromResidualOption _
  | .defaultVal _ | .refIntPartialEq _ _ _ | .refIntOrdCmp _ _
  | .unitPartialEq _
  | .scalarClone _ | .vecNew _
  | .vecWithCapacity _ | .vecLen | .vecPush | .vecResize | .vecExtendFromSlice
  | .vecIndex | .vecIndexMut | .vecDeref | .vecDerefMut | .vecReserve
  | .boxFromVec | .boxDeref | .boxDerefMut | .boxClone | .boxNew _
  | .unsafeCellNew _ | .unsafeCellGet _ | .unsafeCellRawGet _
  | .unsafeCellGetMut _ | .unsafeCellIntoInner _
  | .atomicNew _ | .atomicAsPtr _ | .atomicGetMut _ | .atomicIntoInner _
  | .spinLoop | .resultIsOk _ _ | .resultIsErr _ _ =>
    execCoreContractOpOutcome m op args dstTy
  | .intFromWiden _ _ _ _ | .rangeInclusiveNew _ | .strAsPtr
  | .arrayCopyClone _ _ | .strTrimEndMatchesChar =>
    match execCoreCallOp m op args dstTy with
    | .ok v => .ok v m
    | .error k => .fault k
  | .maybeUninitWrite ty =>
    match args with
    | [(.ref .mut muTy, .ptr p), (valTy, v)] =>
      if !MirTy.beq ty valTy || !MirTy.beq dstTy (.ref .mut ty) ||
          !isSupportedV2LocalTy dstTy then
        .fault .unsupported
      else
        match execMaybeUninitWrite m ty muTy p v with
        | .error k => .fault k
        | .ok m' => .ok (.ptr p) m'
    | _ => .fault .unsupported
  | .panicAbort
  | .atomicLoad _
  | .atomicStore _
  | .atomicSwap _
  | .atomicCompareExchange _
  | .atomicCompareExchangeWeak _
  | .atomicFetchAdd _
  | .atomicFetchSub _
  | .atomicFetchAnd _
  | .atomicFetchOr _
  | .atomicFetchXor _
  | .atomicFetchMax _
  | .atomicFetchMin _
  | .atomicFence
  | .atomicCompilerFence
  | .cellNew _
  | .cellAsPtr _
  | .cellGet _
  | .cellSet _
  | .cellReplace _
  | .cellGetMut _
  | .cellIntoInner _
  | .fmtWriteStr => .fault .unsupported

/-- Validate the evaluated `&str` argument of `CoreCallOp.panicAbort`
(`core::panicking::{panic, panic_nounwind}`) against `m`, requiring a single
shared `&str` wide pointer (`Val.slicePtr` with `isize` pointer width) that
satisfies `refValidInMem m .shared .str` (live, aligned, non-null, initialized
bytes per `src/behavior-considered-undefined.md:44-45,69-73,180-181`,
`rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`) and contains
valid UTF-8 bytes (`strSliceUtf8InMem`).

At `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
`core::panicking::{panic, panic_nounwind}` wraps `expr: &'static str` via
`fmt::Arguments::from_str(expr)` (`library/core/src/panicking.rs:150,225`), and
`Arguments::as_str()` (`library/core/src/fmt/mod.rs:871-889`) reconstructs
`&'static str` with `str::from_utf8_unchecked`
(`library/core/src/str/converts.rs:178-182`):

> "pub const fn as_str(&self) -> Option<&'static str> {
>     ...
>     if bits & 1 == 1 {
>         // SAFETY: This fmt::Arguments stores a &'static str. See encoding
>         // documentation above.
>         Some(unsafe {
>             str::from_utf8_unchecked(crate::slice::from_raw_parts(
>                 self.template.as_ptr(),
>                 bits >> 1,
>             ))
>         })
>     } else {
>         None
>     }
> }"

> "pub const unsafe fn from_utf8_unchecked(v: &[u8]) -> &str {
>     // SAFETY: the caller must guarantee that the bytes `v` are valid UTF-8.
>     // Also relies on `&str` and `&[u8]` having the same layout.
>     unsafe { mem::transmute(v) }
> }"

If `refValidInMem` succeeds (`[undefined.validity.str]`) but `strSliceUtf8InMem`
is `false`, `validatePanicAbortArgs` fails closed with `.error .unsupported`
(conservative when a custom panic hook or absent stderr output avoids calling
`Arguments::as_str()`, while rejecting `WellFormedV2` on non-UTF-8
`&'static str` inputs without an explicit UTF-8 `safetyPre`). -/
noncomputable def validatePanicAbortArgs (m : MemoryState) :
    List (MirTy × Val) → Except FaultKind Unit
  | [(.ref .shared .str, .slicePtr p len)] =>
    if !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .shared .str (.slicePtr p len) with
      | .error k => .error k
      | .ok () =>
        if !strSliceUtf8InMem m p len then
          .error .unsupported
        else
          .ok ()
  | _ => .error .unsupported

/-- Execute a Profile v2 `CoreCallOp` in `m`, returning `CoreCallOutcome`.
Heap-allocating contracts go through `execAllocCoreCallOutcome` and every other
op through `execCoreCallWithMemOutcome`. Safe unconditional panics (`Vec`
indexing out of bounds, `Vec` capacity overflow, out-of-bounds slice and array
ranges, `split_at` past length, and `Option::unwrap` on `None`) return
`.panicked` for `evalTerminatorV2` to dispatch via `evalCorePanicAbort`. -/
noncomputable def execCoreCallOpWithMemOutcome (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome :=
  match execAllocCoreCallOutcome m op args dstTy with
  | some res => res
  | none => execCoreCallWithMemOutcome m op args dstTy

/-- Execute a Profile v2 `CoreCallOp` with access to `vtables` for
`.memSizeOfVal`, `.memAlignOfVal`, `.optionUnwrap`, and `.tryBranchOption`
(when `tyHasDynV2`), reducing definitionally to `execCoreCallOpWithMemOutcome`
on every other `CoreCallOp`. -/
noncomputable def execCoreCallOpWithVTablesOutcome (vtables : List VTableDesc)
    (m : MemoryState) (op : CoreCallOp) (args : List (MirTy × Val))
    (dstTy : MirTy) : CoreCallOutcome :=
  match op with
  | .memSizeOfVal pointee =>
    if tyHasDynV2 pointee then
      execCoreContractOpWithVTablesOutcome vtables m op args dstTy
    else
      execCoreCallOpWithMemOutcome m op args dstTy
  | .memAlignOfVal pointee =>
    if tyHasDynV2 pointee then
      execCoreContractOpWithVTablesOutcome vtables m op args dstTy
    else
      execCoreCallOpWithMemOutcome m op args dstTy
  | .optionUnwrap inner =>
    if !tyHasDynV2 inner then
      execCoreCallOpWithMemOutcome m (.optionUnwrap inner) args dstTy
    else
      execCoreContractOpWithVTablesOutcome vtables m (.optionUnwrap inner) args dstTy
  | .tryBranchOption inner =>
    if !tyHasDynV2 inner then
      execCoreCallOpWithMemOutcome m (.tryBranchOption inner) args dstTy
    else
      execCoreContractOpWithVTablesOutcome vtables m (.tryBranchOption inner) args dstTy
  | _ => execCoreCallOpWithMemOutcome m op args dstTy

/-! ### Cluster: CoreDispatchV2 — Tree Borrows Core-Call Hooks -/

/-- Retag the left/right slices produced by `CoreCallOp.sliceSplitAt` under TB.
Fails closed on unexpected return value shapes. -/
noncomputable def tbSplitSliceTags (st : StateTb) (inMut : Mutability)
    (elem : MirTy) (origP : PtrVal) (origTagOpt : Option Nat)
    (facts : MiriTypeFacts) (outVal : Val) :
    Except FaultKind (StateTb × TbTagVal) :=
  if !facts.freezeSpans.isEmpty then .error .unsupported
  else
  match outVal, origP.allocId, layoutOfTyV2 elem with
  | .tuple [.slicePtr pL lenL, .slicePtr pR lenR], Option.some _, Option.some lay =>
    let rk := if Mutability.beq inMut .mut then .mutable else .shared
    match tbReborrowOnePtr st Option.none .default_ false rk false pL
        (.ptrTag origTagOpt) facts (lenL.toNat * lay.size) with
    | .error k => .error k
    | .ok (st1, tvL) =>
      match tbReborrowOnePtr st1 Option.none .default_ false rk false pR
          (.ptrTag origTagOpt) facts (lenR.toNat * lay.size) with
      | .error k => .error k
      | .ok (st2, tvR) => .ok (st2, .seq [tvL, tvR])
  | .tuple [.slicePtr _ _, .slicePtr _ _], Option.none, _ =>
    .ok (st, .seq [.ptrTag Option.none, .ptrTag Option.none])
  | _, _, _ => .error .unsupported

/-- Begin a transient `FnEntry` protector frame for a slice-taking `CoreCallOp`
and retag the full input slice `self` under `tmeta.implicitWrites` (failing
`.undefined` on disabled or frozen `&mut` slices before any bounds check or
empty-subslice return). -/
noncomputable def tbBeginTransientSliceCall (tmeta : TbTypeMeta)
    (recvFacts : MiriTypeFacts) (st : StateTb)
    (inTy : MirTy) (inVal : Val) (inTag : TbTagVal)
    (vtables : List VTableDesc := []) :
    Except FaultKind (Nat × StateTb × TbTagVal) :=
  let fid := st.nextFrameId
  match miriBeginFrame st.tbState fid with
  | .err _ _ => .error .undefined
  | .ok tbBegin =>
    let stFrame : StateTb :=
      { st with nextFrameId := fid + 1, tbState := tbBegin }
    match tbReborrowVal stFrame (Option.some fid) .fnEntry tmeta.implicitWrites
        inTy inVal inTag recvFacts Option.none vtables with
    | .error fk => .error fk
    | .ok (stRetagged, selfTag) => .ok (fid, stRetagged, selfTag)

/-- Release the transient `FnEntry` protector frame `fid` opened by
`tbBeginTransientSliceCall` before returning from a slice `CoreCallOp`. -/
noncomputable def tbEndTransientSliceCall (fid : Nat)
    (res : CoreCallOutcome × TbTagVal × StateTb) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match res with
  | (.fault k, _, stPost) => (.fault k, .none, stPost)
  | (.panicked, _, stPost) =>
    match miriExitCallFrame stPost.mem stPost.tbState fid with
    | .err _ _ => (.fault .undefined, .none, stPost)
    | .ok tbEnd => (.panicked, .none, { stPost with tbState := tbEnd })
  | (.ok resV mem2, resTag, stPost) =>
    match miriExitCallFrame mem2 stPost.tbState fid with
    | .err _ _ => (.fault .undefined, .none, stPost)
    | .ok tbEnd => (.ok resV mem2, resTag, { stPost with tbState := tbEnd })

/-- Whether `op` is a pure scalar/value `CoreCallOp` that neither reads nor
writes memory through pointer arguments and introduces no unmodeled heap
allocations under `MirProfileV3Tb`. -/
noncomputable def isPureValueCoreCallOpTb : CoreCallOp → Bool
  | .numIsMultipleOf _ _ | .numNextMultipleOf _ _ | .numDivCeil _ _
  | .numCheckedAdd _ _ | .numCheckedMul _ _ | .numCheckedSub _ _
  | .numCheckedShl _ _ | .numSaturatingAdd _ _ | .numSaturatingSub _ _
  | .numSaturatingMul _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numLeadingZeros _ _ | .numCountOnes _ _
  | .numTrailingZeros _ _ | .numCountZeros _ _ | .numSwapBytes _ _
  | .numReverseBits _ _ | .numToLe _ _ | .numFromLe _ _ | .numToBe _ _
  | .numFromBe _ _ | .numNextPowerOfTwo _ _
  | .numOverflowingAdd _ _ | .numOverflowingSub _ _ | .numOverflowingMul _ _
  | .cmpMin _ _ | .cmpMax _ _ | .cmpClamp _ _ | .memSizeOf _ | .usizeUncheckedSub
  | .intToLeBytes _ _ | .intFromLeBytes _ _ | .optionUnwrap _
  | .simdSplat _ | .simdFromArray _ | .simdToArray _
  | .maybeUninitUninit _ | .maybeUninitNew _ | .maybeUninitZeroed _
  | .maybeUninitAssumeInit _
  | .tryBranchResult _ _ | .tryBranchOption _
  | .fromResidualResult _ _ | .fromResidualOption _ | .panicAbort => true
  | .intFromWiden _ _ _ _ | .rangeInclusiveNew _ => true
  | _ => false

/-- Execute `CoreCallOp.ptrCopyNonoverlapping` / `ptrCopyFromNonoverlapping`
under Tree Borrows: delegates memory validation, overlap, alignment, and
provenance-free byte copy to `execCoreCallOpWithMemOutcome`, then for non-zero
copies (`count * elemSize > 0`) runs Tree Borrows `.read` on `src` and `.write`
on `dst` and clears overwritten `memTags` in `dst`. -/
noncomputable def execPtrCopyTb (st : StateTb) (op : CoreCallOp)
    (elem : MirTy) (srcPtr dstPtr : PtrVal) (tSrc tDst : TbTagVal)
    (count : Nat) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match layoutOfTyV2 elem with
  | Option.none => (.fault .unsupported, .none, st)
  | Option.some lay =>
    match execCoreCallOpWithMemOutcome st.mem op args dstTy with
    | .fault k => (.fault k, .none, st)
    | .panicked => (.panicked, .none, st)
    | .ok resVal mem2 =>
      let totalBytes := count * lay.size
      if Nat.beq totalBytes 0 then
        (.ok resVal mem2, .none, { st with mem := mem2 })
      else
        match tbAccessMem st srcPtr.allocId (tbExtractPtrTag? tSrc)
            srcPtr.offsetBytes.toNat totalBytes .read with
        | .error k => (.fault k, .none, st)
        | .ok st1 =>
          match tbAccessMem st1 dstPtr.allocId (tbExtractPtrTag? tDst)
              dstPtr.offsetBytes.toNat totalBytes .write with
          | .error k => (.fault k, .none, st1)
          | .ok st2 =>
            let tags2 :=
              match dstPtr.allocId with
              | Option.some dAid =>
                tbClearMemTagsRange dAid dstPtr.offsetBytes.toNat totalBytes st2.memTags
              | Option.none => st2.memTags
            (.ok resVal mem2, .none, { st2 with mem := mem2, memTags := tags2 })

/-- Execute `CoreCallOp.ptrWriteBytes` under Tree Borrows: delegates memory
validation, alignment, and the byte fill to `execCoreCallOpWithMemOutcome`,
then for non-zero fills (`count * size > 0`) runs a Tree Borrows `.write` on
`dst` and clears the overwritten `memTags`, mirroring `execPtrCopyTb`'s
destination side. -/
noncomputable def execPtrWriteBytesTb (st : StateTb) (op : CoreCallOp)
    (ty : MirTy) (dstPtr : PtrVal) (tDst : TbTagVal) (count : Nat)
    (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match layoutOfTyV2 ty with
  | Option.none => (.fault .unsupported, .none, st)
  | Option.some lay =>
    match execCoreCallOpWithMemOutcome st.mem op args dstTy with
    | .fault k => (.fault k, .none, st)
    | .panicked => (.panicked, .none, st)
    | .ok resVal mem2 =>
      let totalBytes := count * lay.size
      if Nat.beq totalBytes 0 then
        (.ok resVal mem2, .none, { st with mem := mem2 })
      else
        match tbAccessMem st dstPtr.allocId (tbExtractPtrTag? tDst)
            dstPtr.offsetBytes.toNat totalBytes .write with
        | .error k => (.fault k, .none, st)
        | .ok st2 =>
          let tags2 :=
            match dstPtr.allocId with
            | Option.some dAid =>
              tbClearMemTagsRange dAid dstPtr.offsetBytes.toNat totalBytes st2.memTags
            | Option.none => st2.memTags
          (.ok resVal mem2, .none, { st2 with mem := mem2, memTags := tags2 })

/-- Whether `wrapperTy` is a single-field `#[repr(transparent)]` struct
wrapping `inner` at offset `0` with identical size and alignment (matching
`core::cell::UnsafeCell<T>`). -/
noncomputable def tbTransparent1WrapperOk (wrapperTy inner : MirTy) : Bool :=
  match wrapperTy, layoutOfTyV2 inner with
  | .struct_ lay [fieldTy], Option.some innerLay =>
    MirTy.beq fieldTy inner &&
      (match lay.fieldOffsets with | [0] => true | _ => false) &&
      Nat.beq lay.size innerLay.size &&
      Nat.beq lay.alignLog2 innerLay.alignLog2
  | _, _ => false

/-- Whether `wrapperTy` is a two-layer `#[repr(transparent)]` struct wrapping
`UnsafeCell<inner>` at offset `0` with identical size and alignment (matching
`core::cell::Cell<T>`). -/
noncomputable def tbTransparent2WrapperOk (wrapperTy inner : MirTy) : Bool :=
  match wrapperTy, layoutOfTyV2 inner with
  | .struct_ lay [ucTy], Option.some innerLay =>
    tbTransparent1WrapperOk ucTy inner &&
      (match lay.fieldOffsets with | [0] => true | _ => false) &&
      Nat.beq lay.size innerLay.size &&
      Nat.beq lay.alignLog2 innerLay.alignLog2
  | _, _ => false

/-- Verify that `facts` marks the entire `[0, sz)` byte range of an
`UnsafeCell<T>` / `Cell<T>` receiver as interior-mutable (`frozen = false`).
Fails closed when `TbProgramMeta` is missing or marks any byte frozen. -/
noncomputable def tbRecvIsUnfrozenCell (facts : MiriTypeFacts) (sz : Nat) : Bool :=
  !facts.isFreeze &&
    match miriNormalizeFreezeSpans sz facts with
    | Option.none => false
    | Option.some spans => spans.all (fun sp => !sp.frozen)

/-- Begin a transient `FnEntry` protector frame for an `UnsafeCell<T>` or
`Cell<T>` reference-taking `CoreCallOp`, checking reference validity and
requiring `tbRecvIsUnfrozenCell` before retagging `self`. -/
noncomputable def tbBeginTransientCellCall (tmeta : TbTypeMeta)
    (recvFacts : MiriTypeFacts) (st : StateTb) (reqMut : Mutability)
    (wrapperTy inner : MirTy) (p : PtrVal) (t0 : TbTagVal) :
    Except FaultKind (Nat × StateTb × TbTagVal × StructLayout) :=
  match layoutOfTyV2 inner with
  | Option.none => .error .unsupported
  | Option.some innerLay =>
    if !tbRecvIsUnfrozenCell recvFacts innerLay.size then .error .unsupported
    else
      match refValidInMemTb st.mem reqMut wrapperTy (.ptr p) recvFacts Option.none with
      | .error k => .error k
      | .ok () =>
        let fid := st.nextFrameId
        match miriBeginFrame st.tbState fid with
        | .err _ _ => .error .undefined
        | .ok tbBegin =>
          let stFrame : StateTb :=
            { st with nextFrameId := fid + 1, tbState := tbBegin }
          match tbReborrowVal stFrame (Option.some fid) .fnEntry tmeta.implicitWrites
              (.ref reqMut wrapperTy) (.ptr p) t0 recvFacts Option.none with
          | .error fk => .error fk
          | .ok (stRetagged, selfTag) =>
            .ok (fid, stRetagged, selfTag,
              { id := 0, size := innerLay.size, alignLog2 := innerLay.alignLog2, fieldOffsets := [] })

/-- Read `inner` from `p` under Tree Borrows tag `selfTag` (used by
`Cell::{get, set, replace}`). -/
noncomputable def tbCellReadVal (st : StateTb) (inner : MirTy) (p : PtrVal)
    (selfTag : TbTagVal) (lay : StructLayout) :
    Except FaultKind (Val × TbTagVal × StateTb) :=
  match p.allocId with
  | Option.none =>
    if !Nat.beq lay.size 0 then .error .undefined
    else match decodeValV2 profileV2TargetEndian inner [] with
      | .error k => .error k
      | .ok Option.none => .error .undefined
      | .ok (Option.some v) => .ok (v, .none, st)
  | Option.some aid =>
    let off := p.offsetBytes.toNat
    match tbAccessMem st (Option.some aid) (tbExtractPtrTag? selfTag) off lay.size .read with
    | .error k => .error k
    | .ok st1 =>
      match readBytes st1.mem ⟨aid, off⟩ lay.size lay.alignLog2 with
      | .error k => .error k
      | .ok bs =>
        match decodeValV2 profileV2TargetEndian inner bs with
        | .error k => .error k
        | .ok Option.none => .error .undefined
        | .ok (Option.some v) =>
          if !tbValBytesProvOk bs v inner then .error .unsupported
          else
            let tv := tbReadValTags aid off inner v st1.memTags
            .ok (v, tv, st1)

/-- Write `newVal` of type `inner` at `p` under Tree Borrows tag `selfTag`
(used by `Cell::{set, replace}`). -/
noncomputable def tbCellWriteVal (st : StateTb) (inner : MirTy) (p : PtrVal)
    (selfTag : TbTagVal) (lay : StructLayout) (newVal : Val) (newTag : TbTagVal) :
    Except FaultKind StateTb :=
  match encodeValV2 profileV2TargetEndian inner newVal with
  | .error k => .error k
  | .ok bs =>
    match p.allocId with
    | Option.none =>
      if !Nat.beq lay.size 0 then .error .undefined else .ok st
    | Option.some aid =>
      let off := p.offsetBytes.toNat
      match tbAccessMem st (Option.some aid) (tbExtractPtrTag? selfTag) off lay.size .write with
      | .error k => .error k
      | .ok st1 =>
        match writeBytes st1.mem ⟨aid, off⟩ lay.alignLog2 bs with
        | .error k => .error k
        | .ok mem2 =>
          let cleared := tbClearMemTagsRange aid off lay.size st1.memTags
          let tags2 := tbRecordValTags aid off inner newVal newTag cleared
          .ok { st1 with mem := mem2, memTags := tags2 }

/-- Extract inner provenance tag from a 1-layer transparent wrapper tag
(`.seq [tv]`), failing closed if `inner` carries references or raw pointers
and the wrapper tag is malformed. -/
noncomputable def tbUnwrap1Tag (inner : MirTy) (t0 : TbTagVal) :
    Except FaultKind TbTagVal :=
  match t0 with
  | .seq [tv] => .ok tv
  | _ => if tyHasRefV2 inner || tyHasRawPtrTb inner then .error .unsupported else .ok .none

/-- Extract inner provenance tag from a 2-layer transparent wrapper tag
(`.seq [.seq [tv]]`), failing closed if `inner` carries references or raw
pointers and the wrapper tag is malformed. -/
noncomputable def tbUnwrap2Tag (inner : MirTy) (t0 : TbTagVal) :
    Except FaultKind TbTagVal :=
  match t0 with
  | .seq [.seq [tv]] => .ok tv
  | _ => if tyHasRefV2 inner || tyHasRawPtrTb inner then .error .unsupported else .ok .none

/-- Execute `CoreCallOp` with Tree Borrows tag propagation and reborrowing,
running a transient `FnEntry` retag over the full input slice for slice core
calls, delegating core value/memory semantics to `execCoreCallOpWithMemOutcome`,
and failing closed on unmodeled memory-accessing or heap-allocating core calls.
-/
noncomputable def execCoreCallTb (tmeta : TbTypeMeta) (dstId : LocalId)
    (recvFacts : MiriTypeFacts) (st : StateTb) (op : CoreCallOp)
    (args : List (MirTy × Val)) (argTags : List TbTagVal) (dstTy : MirTy)
    (vtables : List VTableDesc := []) :
    CoreCallOutcome × TbTagVal × StateTb :=
  let dstFacts := lookupLocalFacts dstId tmeta.localFacts
  let execPure (resTag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
    match execCoreCallOpWithVTablesOutcome vtables st.mem op args dstTy with
    | .fault k => (.fault k, .none, st)
    | .panicked => (.panicked, .none, st)
    | .ok resVal mem2 => (.ok resVal mem2, resTag, { st with mem := mem2 })
  let runSlice (reqMut inMut : Mutability) (pt : MirTy) (inVal : Val) (t0 : TbTagVal)
      (f : StateTb → TbTagVal → CoreCallOutcome × TbTagVal × StateTb) :=
    if Mutability.beq inMut .shared && Mutability.beq reqMut .mut then (.fault .undefined, .none, st)
    else match tbBeginTransientSliceCall tmeta recvFacts st (.ref reqMut pt) inVal t0 vtables with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, selfTag) => tbEndTransientSliceCall fid (f st1 selfTag)
  let runCell (reqMut : Mutability) (wrapperTy inner : MirTy) (p : PtrVal) (t0 : TbTagVal)
      (f : StateTb → TbTagVal → StructLayout → CoreCallOutcome × TbTagVal × StateTb) :
      CoreCallOutcome × TbTagVal × StateTb :=
    match tbBeginTransientCellCall tmeta recvFacts st reqMut wrapperTy inner p t0 with
    | .error k => (.fault k, .none, st)
    | .ok (fid, st1, selfTag, lay) => tbEndTransientSliceCall fid (f st1 selfTag lay)
  let reborrowRes (st1 : StateTb) (resV : Val) (mem2 : MemoryState) (selfTag : TbTagVal) :=
    match tbReborrowVal { st1 with mem := mem2 } Option.none .default_ false
        dstTy resV selfTag dstFacts Option.none vtables with
    | .error k => (.fault k, .none, st1)
    | .ok (st2, tv') => (.ok resV st2.mem, tv', st2)
  match op, args, argTags with
  | .memSizeOfVal ty, [(.ref .shared argPt, argVal)], t0 :: _
  | .memAlignOfVal ty, [(.ref .shared argPt, argVal)], t0 :: _ =>
    if !MirTy.beq argPt ty then (.fault .unsupported, .none, st)
    else runSlice .shared .shared ty argVal t0 fun st1 _ =>
      match execCoreCallOpWithVTablesOutcome vtables st1.mem op args dstTy with
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.panicked, .none, st1)
      | .ok v mem2 => (.ok v mem2, .none, { st1 with mem := mem2 })
  | .sliceSplitAt reqMut elem,
      [(.ref inMut (.slice inElem), .slicePtr p len), _], t0 :: _ =>
    if !MirTy.beq elem inElem then (.fault .unsupported, .none, st)
    else runSlice reqMut inMut (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
      match execSliceSplitAtCall st1.mem reqMut elem args dstTy with
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.panicked, .none, st1)
      | .ok resVal mem2 =>
        match tbSplitSliceTags { st1 with mem := mem2 } reqMut elem p
            (tbExtractPtrTag? selfTag) recvFacts resVal with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, pairTag) => (.ok resVal mem2, pairTag, st2)
  | .sliceLen, [(.ref _ pt, .slicePtr p len)], t0 :: _ =>
    runSlice .shared .shared pt (.slicePtr p len) t0 fun st1 _ =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok v => (.ok v st1.mem, .none, st1)
  | .sliceLen, [(.rawPtr _ (.slice _), .slicePtr _ _)], _ :: _ =>
    execPure .none
  | .sliceAsPtr elem, [(.ref .shared (.slice argElem), .slicePtr p len)], t0 :: _ =>
    if !MirTy.beq elem argElem then (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => (.ok resV st1.mem, selfTag, st1)
  -- `<[T]>::as_mut_ptr` carries `#[rustc_no_writable]`
  -- (`library/core/src/slice/mod.rs:757`), so its transient `FnEntry` retag
  -- passes `implicitWrites := false`, starting the returned `*mut T` tag in
  -- `Reserved` rather than `Unique`.
  | .sliceAsMutPtr elem, [(.ref .mut (.slice argElem), .slicePtr p len)], t0 :: _ =>
    if !MirTy.beq elem argElem then (.fault .unsupported, .none, st)
    else
      match tbBeginTransientSliceCall { tmeta with implicitWrites := false }
          recvFacts st (.ref .mut (.slice elem)) (.slicePtr p len) t0 with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, selfTag) =>
        tbEndTransientSliceCall fid (
          match execCoreCallOp st1.mem op args dstTy with
          | .error k => (.fault k, .none, st1)
          | .ok resV => (.ok resV st1.mem, selfTag, st1))
  | .sliceFromRawParts elem,
      [(.rawPtr .shared argElem, .ptr _), (.int .isize false, .scalar _)], t0 :: _ =>
    if !MirTy.beq elem argElem then (.fault .unsupported, .none, st)
    else
      match execCoreCallOp st.mem op args dstTy with
      | .error k => (.fault k, .none, st)
      | .ok resV => reborrowRes st resV st.mem t0
  | .sliceFromRawPartsMut elem,
      [(.rawPtr .mut argElem, .ptr _), (.int .isize false, .scalar _)], t0 :: _ =>
    if !MirTy.beq elem argElem then (.fault .unsupported, .none, st)
    else
      match execCoreCallOp st.mem op args dstTy with
      | .error k => (.fault k, .none, st)
      | .ok resV => reborrowRes st resV st.mem t0
  | .sliceIsEmpty elem, [(.ref _ (.slice inElem), .slicePtr p len)], t0 :: _ =>
    if !MirTy.beq elem inElem then (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice elem) (.slicePtr p len) t0 fun st1 _ =>
      match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.panicked, .none, st1)
      | .ok v mem2 => (.ok v mem2, .none, { st1 with mem := mem2 })
  | .sliceGetUncheckedRangeTo, [(.ref inMut pt, .slicePtr p len), _], t0 :: _
  | .sliceGetUncheckedRangeFrom, [(.ref inMut pt, .slicePtr p len), _], t0 :: _
  | .sliceGetUncheckedRange, [(.ref inMut pt, .slicePtr p len), _], t0 :: _
  | .sliceGetUncheckedIndex, [(.ref inMut pt, .slicePtr p len), _], t0 :: _ =>
    match dstTy with
    | .ref outMut _ =>
      runSlice outMut inMut pt (.slicePtr p len) t0 fun st1 selfTag =>
        match execCoreCallOp st1.mem op args dstTy with
        | .error k => (.fault k, .none, st1)
        | .ok resV => reborrowRes st1 resV st1.mem selfTag
    | _ => (.fault .unsupported, .none, st)
  | .sliceIndexRange reqMut elem, [(.ref inMut (.slice inElem), .slicePtr p len), _], t0 :: _
  | .sliceIndexRangeFrom reqMut elem, [(.ref inMut (.slice inElem), .slicePtr p len), _], t0 :: _
  | .sliceIndexRangeTo reqMut elem, [(.ref inMut (.slice inElem), .slicePtr p len), _], t0 :: _ =>
    if !MirTy.beq elem inElem then (.fault .unsupported, .none, st)
    else runSlice reqMut inMut (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
      match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.panicked, .none, st1)
      | .ok resV mem2 => reborrowRes st1 resV mem2 selfTag
  | .memReplace ty, [(.ref .mut argPt, .ptr p), (srcTy, srcVal)], t0 :: tSrc :: _ =>
    if !MirTy.beq ty argPt || !MirTy.beq ty srcTy || !MirTy.beq ty dstTy ||
        tyHasRefV2 ty then
      (.fault .unsupported, .none, st)
    else
      match layoutOfTyV2 ty, p.allocId with
      | Option.none, _ => (.fault .unsupported, .none, st)
      | Option.some _, Option.none => execPure .none
      | Option.some lay, Option.some aid =>
        match tbAccessMem st (Option.some aid) (tbExtractPtrTag? t0)
            p.offsetBytes.toNat lay.size .write with
        | .error k => (.fault k, .none, st)
        | .ok st1 =>
          match execMemReplace st1.mem ty p srcVal with
          | .error k => (.fault k, .none, st1)
          | .ok (oldVal, mem2) =>
            if !tbCheckMemProvOk st1.mem aid p.offsetBytes.toNat lay.size ty oldVal then
              (.fault .unsupported, .none, st1)
            else
              let oldTv := tbReadValTags aid p.offsetBytes.toNat ty oldVal st1.memTags
              let cleared := tbClearMemTagsRange aid p.offsetBytes.toNat lay.size st1.memTags
              let tags2 := tbRecordValTags aid p.offsetBytes.toNat ty srcVal tSrc cleared
              (.ok oldVal mem2, oldTv, { st1 with mem := mem2, memTags := tags2 })
  -- `mem::take` is `mem::replace(dest, T::default())` with a reference- and
  -- pointer-free `T`, so neither the old nor the default value carries a tag.
  | .memTake ty, [(.ref .mut argPt, .ptr p)], t0 :: _ =>
    if !MirTy.beq ty argPt || !MirTy.beq ty dstTy || tyHasRefV2 ty ||
        tyHasRawPtrTb ty then
      (.fault .unsupported, .none, st)
    else
      match layoutOfTyV2 ty, p.allocId with
      | Option.none, _ => (.fault .unsupported, .none, st)
      | Option.some _, Option.none => execPure .none
      | Option.some lay, Option.some aid =>
        match tbAccessMem st (Option.some aid) (tbExtractPtrTag? t0)
            p.offsetBytes.toNat lay.size .write with
        | .error k => (.fault k, .none, st)
        | .ok st1 =>
          match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
          | .fault k => (.fault k, .none, st1)
          | .panicked => (.panicked, .none, st1)
          | .ok oldVal mem2 =>
            let cleared := tbClearMemTagsRange aid p.offsetBytes.toNat lay.size st1.memTags
            (.ok oldVal mem2, .none, { st1 with mem := mem2, memTags := cleared })
  -- `copy_from_slice(&mut self, src: &[T])`: both references get a
  -- transient `FnEntry` retag in one protector frame, then the copy reads
  -- `src` and writes `self` (`ptr::copy_nonoverlapping`). `T` is plain data,
  -- so both pointees are `Freeze`.
  | .sliceCopyFromSlice elem,
      [(.ref .mut (.slice dElem), .slicePtr dstP dstLen),
       (.ref .shared (.slice sElem), .slicePtr srcP srcLen)], tDst :: tSrc :: _ =>
    if !MirTy.beq elem dElem || !MirTy.beq elem sElem || !recvFacts.isFreeze ||
        !recvFacts.freezeSpans.isEmpty then
      (.fault .unsupported, .none, st)
    else
      match layoutOfTyV2 elem,
          tbBeginTransientSliceCall tmeta recvFacts st (.ref .mut (.slice elem))
            (.slicePtr dstP dstLen) tDst vtables with
      | Option.none, _ => (.fault .unsupported, .none, st)
      | _, .error k => (.fault k, .none, st)
      | Option.some lay, .ok (fid, st1, dTag) =>
        match tbReborrowVal st1 (Option.some fid) .fnEntry tmeta.implicitWrites
            (.ref .shared (.slice elem)) (.slicePtr srcP srcLen) tSrc recvFacts
            Option.none vtables with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, sTag) =>
          tbEndTransientSliceCall fid (
            match execCoreCallOpWithMemOutcome st2.mem op args dstTy with
            | .fault k => (.fault k, .none, st2)
            | .panicked => (.panicked, .none, st2)
            | .ok resV mem2 =>
              let total := dstLen.toNat * lay.size
              if Nat.beq total 0 then
                (.ok resV mem2, .none, { st2 with mem := mem2 })
              else
                match tbAccessMem st2 srcP.allocId (tbExtractPtrTag? sTag)
                    srcP.offsetBytes.toNat total .read with
                | .error k => (.fault k, .none, st2)
                | .ok st3 =>
                  match tbAccessMem st3 dstP.allocId (tbExtractPtrTag? dTag)
                      dstP.offsetBytes.toNat total .write with
                  | .error k => (.fault k, .none, st3)
                  | .ok st4 =>
                    let tags :=
                      match dstP.allocId with
                      | Option.some dAid =>
                        tbClearMemTagsRange dAid dstP.offsetBytes.toNat total st4.memTags
                      | Option.none => st4.memTags
                    (.ok resV mem2, .none, { st4 with mem := mem2, memTags := tags }))
  -- `copy_within(&mut self, src, dest)`: after the transient retag of
  -- `self`, `ptr::copy` reads `count` elements at `src_start` and writes them
  -- at `dest`, both through pointers derived from `self`.
  | .sliceCopyWithin elem,
      [(.ref .mut (.slice inElem), .slicePtr p len), rArg, _], t0 :: _ =>
    if !MirTy.beq elem inElem then (.fault .unsupported, .none, st)
    else
      match layoutOfTyV2 elem, sliceCopyWithinRangeV2 len.toNat rArg, args with
      | Option.some lay, Option.some (s, e), [_, _, (_, .scalar destSv)] =>
        runSlice .mut .mut (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
          match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
          | .fault k => (.fault k, .none, st1)
          | .panicked => (.panicked, .none, st1)
          | .ok resV mem2 =>
            let total := (e - s) * lay.size
            let srcOff := p.offsetBytes.toNat + s * lay.size
            let dstOff := p.offsetBytes.toNat +
              (truncateBits .isize destSv.bits).toNat * lay.size
            if Nat.beq total 0 then
              (.ok resV mem2, .none, { st1 with mem := mem2 })
            else
              match tbAccessMem st1 p.allocId (tbExtractPtrTag? selfTag) srcOff total .read with
              | .error k => (.fault k, .none, st1)
              | .ok st2 =>
                match tbAccessMem st2 p.allocId (tbExtractPtrTag? selfTag) dstOff total .write with
                | .error k => (.fault k, .none, st2)
                | .ok st3 =>
                  let tags :=
                    match p.allocId with
                    | Option.some aid => tbClearMemTagsRange aid dstOff total st3.memTags
                    | Option.none => st3.memTags
                  (.ok resV mem2, .none, { st3 with mem := mem2, memTags := tags })
      | _, _, _ => (.fault .unsupported, .none, st)
  -- `fill(&mut self, value)`: after the transient retag of `self`, every
  -- element is written through `self`. `value` is a primitive scalar.
  | .sliceFill elem, [(.ref .mut (.slice inElem), .slicePtr p len), _], t0 :: _ =>
    if !MirTy.beq elem inElem then (.fault .unsupported, .none, st)
    else
      match layoutOfTyV2 elem with
      | Option.none => (.fault .unsupported, .none, st)
      | Option.some lay =>
        runSlice .mut .mut (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
          match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
          | .fault k => (.fault k, .none, st1)
          | .panicked => (.panicked, .none, st1)
          | .ok resV mem2 =>
            let total := len.toNat * lay.size
            if Nat.beq total 0 then
              (.ok resV mem2, .none, { st1 with mem := mem2 })
            else
              match tbAccessMem st1 p.allocId (tbExtractPtrTag? selfTag)
                  p.offsetBytes.toNat total .write with
              | .error k => (.fault k, .none, st1)
              | .ok st2 =>
                let tags :=
                  match p.allocId with
                  | Option.some aid =>
                    tbClearMemTagsRange aid p.offsetBytes.toNat total st2.memTags
                  | Option.none => st2.memTags
                (.ok resV mem2, .none, { st2 with mem := mem2, memTags := tags })
  -- `mem::align_of` accesses no memory; `mem::forget` drops its argument,
  -- and with it the argument's tag.
  | .memAlignOf _, _, _
  | .memForget _, _, _ => execPure .none
  | .ptrCopyNonoverlapping _ elem,
      [(.rawPtr _ _, .ptr srcPtr), (.rawPtr .mut _, .ptr dstPtr),
       (.int .isize false, .scalar countSv)], tSrc :: tDst :: _ =>
    execPtrCopyTb st op elem srcPtr dstPtr tSrc tDst
      (truncateBits .isize countSv.bits).toNat args dstTy
  | .ptrCopyFromNonoverlapping elem,
      [(.rawPtr .mut _, .ptr dstPtr), (.rawPtr .shared _, .ptr srcPtr),
       (.int .isize false, .scalar countSv)], tDst :: tSrc :: _ =>
    execPtrCopyTb st op elem srcPtr dstPtr tSrc tDst
      (truncateBits .isize countSv.bits).toNat args dstTy
  | .unsafeCellNew inner, [(argTy, argVal)], t0 :: _ =>
    if !MirTy.beq argTy inner || !tbTransparent1WrapperOk dstTy inner ||
        !checkValV2 argVal inner then
      (.fault .unsupported, .none, st)
    else (.ok (.tuple [argVal]) st.mem, .seq [t0], st)
  | .unsafeCellGet inner, [(.ref .shared wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent1WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.rawPtr .mut inner) then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag _ =>
      (.ok (.ptr p) st1.mem, selfTag, st1)
  | .unsafeCellRawGet inner, [(.rawPtr .shared wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent1WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.rawPtr .mut inner) then
      (.fault .unsupported, .none, st)
    else (.ok (.ptr p) st.mem, t0, st)
  | .unsafeCellGetMut inner, [(.ref .mut wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent1WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.ref .mut inner) then
      (.fault .unsupported, .none, st)
    else runCell .mut wrapperTy inner p t0 fun st1 selfTag _ =>
      reborrowRes st1 (.ptr p) st1.mem selfTag
  | .unsafeCellIntoInner inner, [(wrapperTy, .tuple [v])], t0 :: _ =>
    if !tbTransparent1WrapperOk wrapperTy inner || !MirTy.beq dstTy inner ||
        !checkValV2 v inner then
      (.fault .unsupported, .none, st)
    else match tbUnwrap1Tag inner t0 with
      | .error k => (.fault k, .none, st)
      | .ok tv => (.ok v st.mem, tv, st)
  | .cellNew inner, [(argTy, argVal)], t0 :: _ =>
    if !MirTy.beq argTy inner || !tbTransparent2WrapperOk dstTy inner ||
        !checkValV2 argVal inner then
      (.fault .unsupported, .none, st)
    else (.ok (.tuple [.tuple [argVal]]) st.mem, .seq [.seq [t0]], st)
  | .cellAsPtr inner, [(.ref .shared wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.rawPtr .mut inner) then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag _ =>
      (.ok (.ptr p) st1.mem, selfTag, st1)
  | .cellGetMut inner, [(.ref .mut wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.ref .mut inner) then
      (.fault .unsupported, .none, st)
    else runCell .mut wrapperTy inner p t0 fun st1 selfTag _ =>
      reborrowRes st1 (.ptr p) st1.mem selfTag
  | .cellIntoInner inner, [(wrapperTy, .tuple [.tuple [v]])], t0 :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner || !MirTy.beq dstTy inner ||
        !checkValV2 v inner then
      (.fault .unsupported, .none, st)
    else match tbUnwrap2Tag inner t0 with
      | .error k => (.fault k, .none, st)
      | .ok tv => (.ok v st.mem, tv, st)
  | .cellGet inner, [(.ref .shared wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner || !MirTy.beq dstTy inner ||
        tyHasRefV2 inner || tyHasHeapHandleV2 inner then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag lay =>
      match tbCellReadVal st1 inner p selfTag lay with
      | .error k => (.fault k, .none, st1)
      | .ok (v, tv, st2) => (.ok v st2.mem, tv, st2)
  | .cellSet inner, [(.ref .shared wrapperTy, .ptr p), (valTy, newVal)], t0 :: tVal :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner || !MirTy.beq valTy inner ||
        !MirTy.beq dstTy .unit || tyHasRefV2 inner || tyHasHeapHandleV2 inner then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag lay =>
      match tbCellReadVal st1 inner p selfTag lay with
      | .error k => (.fault k, .none, st1)
      | .ok (_, _, st2) =>
        match tbCellWriteVal st2 inner p selfTag lay newVal tVal with
        | .error k => (.fault k, .none, st2)
        | .ok st3 => (.ok .unit st3.mem, .none, st3)
  | .cellReplace inner, [(.ref .shared wrapperTy, .ptr p), (valTy, newVal)], t0 :: tVal :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner || !MirTy.beq valTy inner ||
        !MirTy.beq dstTy inner || tyHasRefV2 inner || tyHasHeapHandleV2 inner then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag lay =>
      match tbCellReadVal st1 inner p selfTag lay with
      | .error k => (.fault k, .none, st1)
      | .ok (oldVal, oldTv, st2) =>
        match tbCellWriteVal st2 inner p selfTag lay newVal tVal with
        | .error k => (.fault k, .none, st2)
        | .ok st3 => (.ok oldVal st3.mem, oldTv, st3)
  -- `MaybeUninit::<T>::{as_ptr, as_mut_ptr}` return `self`'s address with
  -- the transient `FnEntry` retag of `self` (neither method carries
  -- `#[rustc_no_writable]`).
  | .maybeUninitAsPtr _, [(.ref .shared muTy, .ptr p)], t0 :: _ =>
    runSlice .shared .shared muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => (.ok resV st1.mem, selfTag, st1)
  | .maybeUninitAsMutPtr _, [(.ref .mut muTy, .ptr p)], t0 :: _ =>
    runSlice .mut .mut muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => (.ok resV st1.mem, selfTag, st1)
  | .maybeUninitAssumeInitRef _, [(.ref .shared muTy, .ptr p)], t0 :: _ =>
    runSlice .shared .shared muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => reborrowRes st1 resV st1.mem selfTag
  | .maybeUninitAssumeInitMut _, [(.ref .mut muTy, .ptr p)], t0 :: _ =>
    runSlice .mut .mut muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => reborrowRes st1 resV st1.mem selfTag
  -- `assume_init_read` reads `T` through `self.as_ptr()`, a Tree Borrows
  -- read access with `self`'s retagged tag. A pointer-free `T` carries no
  -- tags.
  | .maybeUninitAssumeInitRead ty, [(.ref .shared muTy, .ptr p)], t0 :: _ =>
    runSlice .shared .shared muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV =>
        match p.allocId, layoutOfTyV2 ty with
        | Option.none, _ => (.ok resV st1.mem, .none, st1)
        | Option.some _, Option.none => (.fault .unsupported, .none, st1)
        | Option.some aid, Option.some lay =>
          match tbAccessMem st1 (Option.some aid) (tbExtractPtrTag? selfTag)
              p.offsetBytes.toNat lay.size .read with
          | .error k => (.fault k, .none, st1)
          | .ok st2 => (.ok resV st2.mem, .none, st2)
  -- `write` stores through `self` (a Tree Borrows write access with
  -- `self`'s retagged tag), clears the overwritten tags, and returns
  -- `&mut T` reborrowed from `self`.
  | .maybeUninitWrite ty, [(.ref .mut muTy, .ptr p), _], t0 :: _ =>
    runSlice .mut .mut muTy (.ptr p) t0 fun st1 selfTag =>
      match layoutOfTyV2 ty with
      | Option.none => (.fault .unsupported, .none, st1)
      | Option.some lay =>
        let accessed : Except FaultKind StateTb :=
          match p.allocId with
          | Option.none => .ok st1
          | Option.some aid =>
            tbAccessMem st1 (Option.some aid) (tbExtractPtrTag? selfTag)
              p.offsetBytes.toNat lay.size .write
        match accessed with
        | .error k => (.fault k, .none, st1)
        | .ok st2 =>
          match execCoreCallOpWithMemOutcome st2.mem op args dstTy with
          | .fault k => (.fault k, .none, st2)
          | .panicked => (.panicked, .none, st2)
          | .ok resV mem2 =>
            let tags2 :=
              match p.allocId with
              | Option.some aid =>
                tbClearMemTagsRange aid p.offsetBytes.toNat lay.size st2.memTags
              | Option.none => st2.memTags
            reborrowRes { st2 with memTags := tags2 } resV mem2 selfTag
  | .ptrAdd _ _, _, t0 :: _
  | .ptrOffset _ _, _, t0 :: _
  | .ptrSub _ _, _, t0 :: _
  | .ptrWrappingOffset _ _, _, t0 :: _
  | .ptrWrappingAdd _ _, _, t0 :: _
  | .ptrWrappingSub _ _, _, t0 :: _
  | .ptrByteOffset _ _, _, t0 :: _
  | .ptrByteAdd _ _, _, t0 :: _
  | .ptrByteSub _ _, _, t0 :: _
  | .ptrWrappingByteOffset _ _, _, t0 :: _
  | .ptrWrappingByteAdd _ _, _, t0 :: _
  | .ptrWrappingByteSub _ _, _, t0 :: _
  | .ptrSliceFromRawParts _ _, _, t0 :: _
  | .ptrCast _, _, t0 :: _
  | .nonNullNewUnchecked _, _, t0 :: _ => execPure t0
  -- `cast_mut` / `cast_const` keep the argument's tag, like `.ptrCast`; a
  -- dangling pointer carries no tag; `ptr::eq` reads no memory.
  | .ptrCastMut _, _, t0 :: _
  | .ptrCastConst _, _, t0 :: _ => execPure t0
  | .nonNullDangling _, _, _ => execPure (.ptrTag Option.none)
  | .rawPtrEq _, _, _ => execPure .none
  | .ptrWriteBytes ty,
      [(.rawPtr .mut _, .ptr dstPtr), (.int .i8 false, .scalar _),
       (.int .isize false, .scalar countSv)], tDst :: _ =>
    execPtrWriteBytesTb st op ty dstPtr tDst
      (truncateBits .isize countSv.bits).toNat args dstTy
  | .ptrNull _ _, _, _ => execPure (.ptrTag Option.none)
  | .ptrIsNull _ _, _, _
  | .ptrIsAligned _ _, _, _ => execPure .none
  | .defaultVal _, _, _ =>
    if !tyHasRefV2 dstTy && !tyHasRawPtrTb dstTy then execPure .none
    else (.fault .unsupported, .none, st)
  -- `str::as_ptr` returns `self`'s data pointer with the transient `FnEntry`
  -- retag of `self`, as `<[T]>::as_ptr` does.
  | .strAsPtr, [(.ref .shared .str, .slicePtr p len)], t0 :: _ =>
    runSlice .shared .shared .str (.slicePtr p len) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => (.ok resV st1.mem, selfTag, st1)
  -- `trim_end_matches` reads `self` (covered by the shared `FnEntry` retag)
  -- and returns a subslice reborrowed from `self`, as `get_unchecked` does.
  | .strTrimEndMatchesChar, [(.ref .shared .str, .slicePtr p len), _], t0 :: _ =>
    runSlice .shared .shared .str (.slicePtr p len) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => reborrowRes st1 resV st1.mem selfTag
  -- `<[T; N] as Clone>::clone` reads the array through `self.as_ptr()` (a
  -- Tree Borrows read access with `self`'s retagged tag). Pointer-free data
  -- carries no tags.
  | .arrayCopyClone elem len, [(.ref .shared argTy, .ptr p)], t0 :: _ =>
    if !MirTy.beq argTy (.array elem len) then (.fault .unsupported, .none, st)
    else runSlice .shared .shared argTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV =>
        match p.allocId, layoutOfTyV2 argTy with
        | Option.none, _ => (.ok resV st1.mem, .none, st1)
        | Option.some _, Option.none => (.fault .unsupported, .none, st1)
        | Option.some aid, Option.some lay =>
          match tbAccessMem st1 (Option.some aid) (tbExtractPtrTag? selfTag)
              p.offsetBytes.toNat lay.size .read with
          | .error k => (.fault k, .none, st1)
          | .ok st2 => (.ok resV st2.mem, .none, st2)
  | _, _, _ =>
    if isPureValueCoreCallOpTb op && !tyHasRefV2 dstTy && !tyHasRawPtrTb dstTy then
      execPure .none
    else (.fault .unsupported, .none, st)

end Trusted.MirSemantics

end
