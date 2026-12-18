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
public import Init.Data.Nat.Div.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Value Representations (`Trusted.MirSemantics.Bytes`)

How $M_{\text{anneal}}$ turns bit patterns and bytes into values and back:
decoding a scalar bit pattern or zero-sized constant at a MIR type
(`evalConstLit`, shared by constant operands and memory reads), the
endian-parameterized integer byte codec (`encodeUInt`, `decodeUInt`), the
typed byte codec for Day-1 values (`encodeVal`, `decodeVal`), and typed loads
and stores through a memory place (`loadIndirect`, `storeIndirect`,
`deinitIndirect`).
-/

/-- Decode a typed constant literal `ConstLit` into a runtime `Val`, matching
`ScalarInt::try_from_uint` and `ScalarInt::try_to_bool` in
`compiler/rustc_middle/src/ty/consts/int.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and `Miri.Memory.ScalarInt`
(`vendor/lean-miri/Miri/Memory/ScalarInt.lean`):

> "pub fn try_from_uint(i: impl Into<u128>, size: Size) -> Option<Self> {
>     let (r, overflow) = Self::truncate_from_uint(i, size);
>     if overflow { None } else { Some(r) }
> }"
> "pub fn try_to_bool(self) -> Result<bool, ()> {
>     match self.to_u8() {
>         0 => Ok(false),
>         1 => Ok(true),
>         _ => Err(()),
>     }
> }"
> (`compiler/rustc_middle/src/ty/consts/int.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

A 1-byte `.bool` scalar whose value is neither `0` nor `1` triggers
`ScalarIntError.invalidBool`, which `Miri.Interpreter.ScalarOps.scalarError`
maps to `.undefinedBehavior`, so `evalConstLit` returns `.error .undefined`.

For fieldless enums (`.enum ety`), constant decoding matches `op_to_const`
(`compiler/rustc_const_eval/src/const_eval/eval_queries.rs:258`,
`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`read_discriminant` (`compiler/rustc_const_eval/src/interpret/discriminant.rs`,
`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "let discr_val = self.int_to_int_or_float(&tag_val, discr_layout).unwrap();
> let discr_bits = discr_val.to_scalar().to_bits(discr_layout.size)?;
> ...
> adt.discriminants(*self.tcx).find(|(_, var)| var.val == discr_bits)
> ...
> .ok_or_else(|| err_ub!(InvalidTag(Scalar::from_uint(tag_bits,
>     tag_layout.size))))?;"

- Admitted 1-variant ZST enums (`ety.tagRepr = .zeroSized`) decode
  `ConstLit.zeroSized` to `.ok (.enumVal ety 0)`.
- Admitted direct-tagged enums (`ety.tagRepr = .scalar tagW tagS`) validate
  that `bits` fits in `tagW`, extend/truncate `bits` to `ety.discrWidth` via
  `tagBitsToDiscrBits`, and resolve the matching declaration index via
  `findDiscrVariant?` (returning `.error .undefined` on an invalid tag bit
  pattern not matching any declared discriminant).
- `char` constants validate that `bits` fits in 4 bytes and is a Unicode
  scalar value (`isUnicodeScalar`), faulting with `.error .undefined` like
  `ScalarIntError.invalidChar` (which `Miri.Interpreter.ScalarOps.scalarError`
  maps to `.undefinedBehavior`).
- `core::cmp::Ordering` constants validate that `bits` fits in 1 byte and is
  one of the tags `255`, `0`, and `1` (`orderingOfTagBits`), faulting with
  `.error .undefined` on any other tag as for a fieldless enum.

`decodeVal` reuses `evalConstLit` to interpret the bytes read from memory, so
constant operands and memory reads apply the same validity checks. -/
noncomputable def evalConstLit : MirTy → ConstLit → Except FaultKind Val
  | _, .rodataBytes _ | _, .rodataRef _ _ _ _ | _, .strArrayRef _ | _, .fnPtr _ => .error .unsupported
  | .int w s, .scalar bits =>
    if truncateBits w bits != bits then
      .error .unsupported
    else
      .ok (.scalar ⟨w, s, truncateBits w bits⟩)
  | .bool, .scalar bits =>
    if truncateBits .i8 bits != bits then
      .error .unsupported
    else
      let v := UInt8.ofNat (truncateBits .i8 bits).toNat
      if v == 0 then
        .ok (.bool false)
      else if v == 1 then
        .ok (.bool true)
      else
        .error .undefined
  | .unit, .zeroSized => .ok .unit
  | .char, .scalar bits =>
    if truncateBits .i32 bits != bits then
      .error .unsupported
    else if isUnicodeScalar bits.toNat then
      .ok (.char (Char.ofNat bits.toNat))
    else
      .error .undefined
  | .ordering, .scalar bits =>
    if truncateBits .i8 bits != bits then
      .error .unsupported
    else
      match orderingOfTagBits bits.toNat with
      | some ord => .ok (.ordering ord)
      | none => .error .undefined
  | .enum ety, .zeroSized =>
    if isZstEnumTy ety then .ok (.enumVal ety 0) else .error .unsupported
  | .enum ety, .scalar bits =>
    match ety.tagRepr with
    | .zeroSized => .error .unsupported
    | .scalar tagW tagS =>
      if !enumAdmitted ety || truncateBits tagW bits != bits then
        .error .unsupported
      else
        let discrBits := tagBitsToDiscrBits tagW tagS ety.discrWidth bits
        match findDiscrVariant? discrBits ety.discriminants with
        | some v => .ok (.enumVal ety v)
        | none => .error .undefined
  | _, _ => .error .unsupported

/-- The low `n` bytes of `value`, least significant byte first (the first `n`
bytes of `u128::to_le_bytes`). -/
noncomputable def leBytesOfNat : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, value =>
    UInt8.ofNat (Nat.mod value 256) :: leBytesOfNat n (Nat.div value 256)

/-- Encode the low `n` bytes of `value` in byte order `endian`, matching
`write_target_uint` in `compiler/rustc_middle/src/mir/interpret/mod.rs`
(`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "match endianness {
>     Endian::Little => target.write(&data.to_le_bytes())?,
>     Endian::Big => target.write(&data.to_be_bytes()[16 - target.len()..])?,
> };"

The last `n` bytes of `to_be_bytes` are the first `n` bytes of `to_le_bytes`
in reverse order. -/
noncomputable def encodeUInt (endian : TargetEndian) (n value : Nat) :
    List UInt8 :=
  match endian with
  | .little => leBytesOfNat n value
  | .big => (leBytesOfNat n value).reverse

/-- The unsigned integer whose little-endian bytes are `bytes`. -/
noncomputable def natOfLeBytes : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * natOfLeBytes rest

/-- Decode `bytes` as an unsigned integer in byte order `endian`, matching
`read_target_uint` in `compiler/rustc_middle/src/mir/interpret/mod.rs`
(`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "let uint = match endianness {
>     Endian::Little => {
>         source.read_exact(&mut buf[..source.len()])?;
>         Ok(u128::from_le_bytes(buf))
>     }
>     Endian::Big => {
>         source.read_exact(&mut buf[16 - source.len()..])?;
>         Ok(u128::from_be_bytes(buf))
>     }
> };" -/
noncomputable def decodeUInt (endian : TargetEndian) (bytes : List UInt8) :
    Nat :=
  match endian with
  | .little => natOfLeBytes bytes
  | .big => natOfLeBytes bytes.reverse

/-- The raw bytes of `bytes` if every byte is initialized, dropping
provenance, or `none` if any byte is uninitialized. Matches the start of
`Allocation::read_scalar` in
`compiler/rustc_middle/src/mir/interpret/allocation.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) for Miri's provenance, whose
offsets are absolute addresses (`OFFSET_IS_ADDR`):

> "// First and foremost, if anything is uninit, bail.
> if let Err(bad) = self.init_mask.is_range_initialized(range) {
>     return Err(AllocError::InvalidUninitBytes(Some(BadBytesAccess {
>         access: range,
>         bad,
>     })));
> }
> ...
> // We are *not* reading a pointer.
> // If we can just ignore provenance or there is none, that's easy.
> if Prov::OFFSET_IS_ADDR || self.provenance.range_empty(range, cx) {
>     // We just strip provenance.
>     return Ok(Scalar::from_uint(bits, range.size));
> }" -/
noncomputable def initBytes? : List AllocByte → Option (List UInt8)
  | [] => some []
  | .uninit :: _ => none
  | .init b _ :: rest =>
    match initBytes? rest with
    | some bs => some (b :: bs)
    | none => none

/-- Encode the Day-1 value `v` of type `ty` as the bytes that
`Allocation::write_scalar`
(`compiler/rustc_middle/src/mir/interpret/allocation.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) stores, in byte order `endian`:

> "let endian = cx.data_layout().endian;
> // Yes we do overwrite all the bytes in `dst`.
> let dst = self.get_bytes_unchecked_for_overwrite(cx, range);
> write_target_uint(endian, dst, bytes).unwrap();"

- `.int w _`: the `w.byteSize` bytes of the scalar's bits.
- `.bool`: one byte, `1` for `true` and `0` for `false`.
- `.char`: the four bytes of the Unicode scalar value (`char` has the size of
  `u32`).
- `.ordering`: the one byte of the `i8` tag (`orderingTagBits`).
- `.unit` and 1-variant `.zeroSized` enums: no bytes.
- `.scalar tagW _` enums: the `tagW.byteSize` low bytes of the variant's
  discriminant (a `TagEncoding::Direct` tag stores the discriminant truncated
  to the tag width).
- Overflow pairs `.tuple [.int w _, .bool]`: the integer's `w.byteSize` bytes,
  the `bool`'s byte, and `w.byteSize - 1` uninitialized padding bytes
  (`overflowPairLayout`), matching `write_immediate_to_mplace_no_validate`'s
  `Immediate::ScalarPair` case
  (`compiler/rustc_const_eval/src/interpret/place.rs`, `rust-lang/rust`
  `8144389c895da997dbdecaa635e41d6a50be6ffd`):

  > "// In preparation, if we do *not* later reset the padding, we clear the
  > // entire destination now to ensure that no stray pointer fragments are
  > // being preserved (see <https://github.com/rust-lang/rust/issues/148470>).
  > // We can skip this if there is no padding (e.g. for wide pointers).
  > if !will_later_validate && a_size + b_size != layout.size {
  >     alloc.write_uninit_full();
  > }
  >
  > alloc.write_scalar(alloc_range(Size::ZERO, a_size), a_val)?;
  > alloc.write_scalar(alloc_range(b_offset, b_size), b_val)?;"

  The padding bytes end up uninitialized either way: this write clears them,
  or validation resets them.

Every encoded value byte is initialized and carries no provenance. A value
that is not a well-formed value of `ty` (`checkVal v ty = false`), and any
other `(ty, v)` pair outside the Day-1 fragment, returns
`.error .unsupported`. -/
noncomputable def encodeVal (endian : TargetEndian) (ty : MirTy) (v : Val) :
    Except FaultKind (List AllocByte) :=
  if !checkVal v ty then
    .error .unsupported
  else
    match ty, v with
    | .int w _, .scalar sv =>
      .ok ((encodeUInt endian w.byteSize sv.bits.toNat).map
        (fun b => AllocByte.init b none))
    | .bool, .bool b =>
      .ok [AllocByte.init (if b then 1 else 0) none]
    | .char, .char c =>
      .ok ((encodeUInt endian 4 c.toNat).map (fun b => AllocByte.init b none))
    | .ordering, .ordering ord =>
      .ok ((encodeUInt endian 1 (orderingTagBits ord)).map
        (fun b => AllocByte.init b none))
    | .unit, .unit => .ok []
    | .enum ety, .enumVal _ variant =>
      match ety.tagRepr with
      | .zeroSized => .ok []
      | .scalar tagW _ =>
        match getElem? ety.discriminants variant with
        | some disc =>
          .ok ((encodeUInt endian tagW.byteSize disc).map
            (fun b => AllocByte.init b none))
        | none => .error .unsupported
    | .tuple [.int w _, .bool], .tuple [.scalar sv, .bool b] =>
      .ok ((encodeUInt endian w.byteSize sv.bits.toNat).map
          (fun byte => AllocByte.init byte none) ++
        [AllocByte.init (if b then 1 else 0) none] ++
        List.replicate (w.byteSize - 1) AllocByte.uninit)
    | _, _ => .error .unsupported

/-- Decode the bytes `bytes` of a value of type `ty` in byte order `endian`:
`.ok (some v)` for a valid value `v`, `.ok none` for bytes that do not hold an
initialized value, or a fault.

- `.never`: no valid value exists, so the result is `.ok none` (as for an
  uninitialized `.immediate none` slot of type `.never`, a later use faults
  with `.undefined`).
- Overflow pairs `.tuple [.int w s, .bool]`: the integer from the first
  `w.byteSize` bytes and the `bool` from the next byte, ignoring the padding
  bytes (`read_immediate_from_mplace_raw` reads only the two scalars of a
  `BackendRepr::ScalarPair`); `.ok none` if a value byte is uninitialized.
- Zero-sized types (`.unit` and 1-variant `.zeroSized` enums): the type's
  unique value, via `evalConstLit ty .zeroSized`.
- Other Day-1 types: `.ok none` if any byte is uninitialized (`initBytes?`),
  and otherwise the result of `evalConstLit ty` on the bytes decoded as an
  unsigned integer (`decodeUInt`), which faults with `.undefined` on an
  invalid `bool` byte, an invalid `char`, or an enum or `Ordering` tag that
  matches no discriminant.

A byte count that differs from `layoutOfTy ty`, or a type outside the Day-1
fragment (including an enum that `enumAdmitted` rejects, which has no
layout), returns `.error .unsupported` before any byte is inspected. -/
noncomputable def decodeVal (endian : TargetEndian) (ty : MirTy)
    (bytes : List AllocByte) : Except FaultKind (Option Val) :=
  match ty with
  | .never => .ok none
  | .tuple [.int w s, .bool] =>
    if !Nat.beq bytes.length (overflowPairLayout w).size then
      .error .unsupported
    else
      match initBytes? (bytes.take w.byteSize),
          initBytes? ((bytes.drop w.byteSize).take 1) with
      | some intRaw, some boolRaw =>
        match evalConstLit (.int w s)
            (.scalar (BitVec.ofNat 128 (decodeUInt endian intRaw))) with
        | .error k => .error k
        | .ok intVal =>
          match evalConstLit .bool
              (.scalar (BitVec.ofNat 128 (decodeUInt endian boolRaw))) with
          | .error k => .error k
          | .ok boolVal => .ok (some (.tuple [intVal, boolVal]))
      | _, _ => .ok none
  | _ =>
    match layoutOfTy ty with
    | none => .error .unsupported
    | some layout =>
      if !Nat.beq bytes.length layout.size then
        .error .unsupported
      else if Nat.beq layout.size 0 then
        match evalConstLit ty .zeroSized with
        | .ok v => .ok (some v)
        | .error k => .error k
      else
        match initBytes? bytes with
        | none => .ok none
        | some raw =>
          match evalConstLit ty
              (.scalar (BitVec.ofNat 128 (decodeUInt endian raw))) with
          | .ok v => .ok (some v)
          | .error k => .error k

/-- Load the value of type `ty` stored at `place`, matching
`read_immediate_from_mplace_raw` and `read_immediate` in
`compiler/rustc_const_eval/src/interpret/operand.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`): `readBytes` checks alignment
(plus liveness and bounds when `layout.size > 0`), and `decodeVal` checks
initialization and validity. -/
noncomputable def loadIndirect (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) : Except FaultKind (Option Val) :=
  match layoutOfTy ty with
  | none => .error .unsupported
  | some layout =>
    match readBytes mem place layout.size layout.alignLog2 with
    | .error k => .error k
    | .ok bytes => decodeVal profileTargetEndian ty bytes

/-- Store the value `v` of type `ty` at `place`, matching
`write_immediate_to_mplace_no_validate` in
`compiler/rustc_const_eval/src/interpret/place.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`): `encodeVal` produces the bytes
and `writeBytes` checks alignment (plus liveness, bounds, and mutability when
`bytes.length > 0`). -/
noncomputable def storeIndirect (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) (v : Val) : Except FaultKind MemoryState :=
  match layoutOfTy ty with
  | none => .error .unsupported
  | some layout =>
    match encodeVal profileTargetEndian ty v with
    | .error k => .error k
    | .ok bytes => writeBytes mem place layout.alignLog2 bytes

/-- Mark the bytes of a value of type `ty` at `place` uninitialized
(`writeUninit`). $M_{\text{anneal}}$ uses this to deinitialize an indirect
local moved by `Operand.move` (see `evalOperandToSlot`). -/
noncomputable def deinitIndirect (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) : Except FaultKind MemoryState :=
  match layoutOfTy ty with
  | none => .error .unsupported
  | some layout => writeUninit mem place layout.size layout.alignLog2

/-! ## Profile v2 Byte Codec, Indirect Access, and Reference Validity -/

/-- Profile v2 constant literal evaluator: extends `evalConstLit` with
`MirTy.nonZero` scalar literals, faulting with `.error .undefined` on the
all-zero bit pattern, and `MirTy.float` scalar literals, whose value is the
literal's exact bit pattern (every bit pattern, including every NaN, is a
valid float). -/
noncomputable def evalConstLitV2 (ty : MirTy) (lit : ConstLit) :
    Except FaultKind Val :=
  match ty, lit with
  | .nonZero w s, .scalar bits =>
    if truncateBits w bits != bits then
      .error .unsupported
    else if Nat.beq bits.toNat 0 then
      .error .undefined
    else
      .ok (.scalar ⟨w, s, truncateBits w bits⟩)
  | .float w, .scalar bits =>
    if truncateBits w.bitsWidth bits != bits then
      .error .unsupported
    else
      .ok (.scalar ⟨w.bitsWidth, false, truncateBits w.bitsWidth bits⟩)
  | .fnDef _, .zeroSized => .ok .unit
  | .fnPtr _, .fnPtr callee =>
    if Nat.blt (callee + 1) (Nat.pow 2 64) then
      .ok (.ptr ⟨some 0, UInt64.ofNat (callee + 1), .isize⟩)
    else
      .error .unsupported
  | .fnPtr _, .scalar bits =>
    if truncateBits .isize bits != bits then
      .error .unsupported
    else if Nat.beq bits.toNat 0 then
      .error .undefined
    else
      .ok (.scalar ⟨.isize, false, truncateBits .isize bits⟩)
  | _, _ => evalConstLit ty lit

/-- Accumulate uniform provenance across remaining bytes of an encoded pointer.
-/
noncomputable def provMatch :
    Option AllocId → List AllocByte → Option (Option AllocId)
  | _, .uninit :: _ => none
  | cur, [] => some cur
  | cur, .init _ p :: rest =>
    let next :=
      match cur, p with
      | some a, some b => if Nat.beq a b then some a else none
      | _, _ => none
    provMatch next rest

/-- Check initialization and extract uniform provenance across `bytes`.
Returns `none` if any byte is `.uninit`, `some (some aid)` if every byte carries
the identical provenance `some aid`, and `some none` if any byte lacks or
disagrees on provenance. -/
noncomputable def readPtrProv? : List AllocByte → Option (Option AllocId)
  | [] => none
  | .uninit :: _ => none
  | .init _ p :: rest => provMatch p rest

/-- Convert a provenance-free `.rodata` byte into an `AllocByte` with `none`
provenance. -/
noncomputable def rodataByteToAllocByte : RodataByte → AllocByte
  | .uninit => .uninit
  | .init b => .init b none

/-- Encode a list of elements using a fixed element encoder (factored out to
keep `encodeValV2` structurally recursive on `MirTy`). -/
noncomputable def encodeValListWith
    (f : Val → Except FaultKind (List AllocByte)) :
    List Val → Except FaultKind (List AllocByte)
  | [] => .ok []
  | v :: vs =>
    match f v, encodeValListWith f vs with
    | .ok bs, .ok rest => .ok (bs ++ rest)
    | .error k, _ => .error k
    | _, .error k => .error k

/-- Decode `count` fixed-size chunks using element decoder `f` (factored out to
keep `decodeValV2` structurally recursive on `MirTy`). -/
noncomputable def decodeFixedChunks (elemSize : Nat)
    (f : List AllocByte → Except FaultKind (Option Val)) :
    Nat → List AllocByte → Except FaultKind (Option (List Val))
  | 0, bytes => if bytes.isEmpty then .ok (some []) else .error .unsupported
  | count + 1, bytes =>
    match f (bytes.take elemSize),
        decodeFixedChunks elemSize f count (bytes.drop elemSize) with
    | .error k, _ => .error k
    | _, .error k => .error k
    | .ok none, _ => .ok none
    | _, .ok none => .ok none
    | .ok (some v), .ok (some vs) => .ok (some (v :: vs))

/-- Overwrite `buf` with `bytes` starting at byte `off`, or `none` when the
write would extend past the end of `buf`. -/
noncomputable def overwriteBytesAt (buf : List AllocByte) (off : Nat)
    (bytes : List AllocByte) : Option (List AllocByte) :=
  if Nat.ble (off + bytes.length) buf.length then
    some (buf.take off ++ bytes ++ buf.drop (off + bytes.length))
  else
    none

/-! ### The `Vec<T>` handle

Every byte position of the model's 24-byte `Vec<T>` handle is defined here
and nowhere else. Rust leaves the field order unspecified
(`library/alloc/src/vec/mod.rs:312-314`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "Most fundamentally, `Vec` is and always will be a (pointer, capacity,
> length) triplet. No more, no less. The order of these fields is
> completely unspecified"

The model uses `rustc`'s order at the pinned compiler, capacity at 0, buffer
pointer at 8, and length at 16. Capture reads the offsets of
`buf.inner.cap`, `buf.inner.ptr`, and `len` from `rustc`'s layout of every
`Vec` it admits and refuses the `Vec` unless they are these. Only an enum
whose niche is the capacity (`Result<Vec<T>, E>`) observes the order. -/

/-- Byte offset of a `Vec` handle's capacity word. -/
noncomputable def vecCapOffsetV2 : Nat := 0

/-- Byte offset of a `Vec` handle's buffer pointer word. -/
noncomputable def vecPtrOffsetV2 : Nat := 8

/-- Byte offset of a `Vec` handle's length word. -/
noncomputable def vecLenOffsetV2 : Nat := 16

/-- The 8-byte word at `off` of a `Vec` handle's bytes. -/
noncomputable def vecWordV2 (bytes : List AllocByte) (off : Nat) :
    List AllocByte :=
  (bytes.drop off).take 8

/-- Encode a `Vec` handle: the capacity, pointer, and length words at
`vecCapOffsetV2`, `vecPtrOffsetV2`, and `vecLenOffsetV2`. The pointer word
carries the buffer's provenance; the others carry none. -/
noncomputable def encodeVecHandleV2 (endian : TargetEndian) (p : PtrVal)
    (cap len : UInt64) : List AllocByte :=
  (encodeUInt endian 8 cap.toNat).map (fun b => AllocByte.init b none) ++
    (encodeUInt endian 8 p.offsetBytes.toNat).map
      (fun b => AllocByte.init b p.allocId) ++
    (encodeUInt endian 8 len.toNat).map (fun b => AllocByte.init b none)

/-- `rustc`'s niche value for `Option<Vec<T>>::None` in `RawVecInner.cap`
(`UsizeNoHighBit` valid range `0..=isize::MAX`; `Niche::reserve` assigns
`u64::MAX = 2^64 - 1`, cross-checked against `tcx.layout_of` by
`ir::check_niche_option_handle_layout`). -/
noncomputable def vecNoneNicheV2 : Nat := Nat.pow 2 64 - 1

/-- Encode `rustc`'s `None` of `Option<Vec<T>>`: capacity `vecNoneNicheV2`
(`u64::MAX = 2^64 - 1`, above `isize::MAX`, so no `Vec` has it) at
`vecCapOffsetV2`, and uninitialized pointer and length words. -/
noncomputable def encodeVecNoneV2 (endian : TargetEndian) : List AllocByte :=
  (encodeUInt endian 8 vecNoneNicheV2).map (fun b => AllocByte.init b none) ++
    List.replicate 16 .uninit

/-- Decode a `Vec` handle encoded by `encodeVecHandleV2`, or `none` when a
word is uninitialized or the capacity word violates `RawVecInner.cap`'s
`UsizeNoHighBit` validity range (`0..=isize::MAX`, i.e., `< 2^63`;
`library/alloc/src/raw_vec/mod.rs:39,85-94`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). The pointer has the provenance its
bytes agree on (`readPtrProv?`). -/
noncomputable def decodeVecHandleV2 (endian : TargetEndian)
    (bytes : List AllocByte) : Option Val :=
  let pBytes := vecWordV2 bytes vecPtrOffsetV2
  match initBytes? pBytes, readPtrProv? pBytes,
      initBytes? (vecWordV2 bytes vecCapOffsetV2),
      initBytes? (vecWordV2 bytes vecLenOffsetV2) with
  | some pRaw, some prov, some cRaw, some lRaw =>
    let capNat := decodeUInt endian cRaw
    if !Nat.blt capNat isizeMaxBytes then
      none
    else
      some (.vec ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩
        (UInt64.ofNat capNat)
        (UInt64.ofNat (decodeUInt endian lRaw)))
  | _, _, _, _ => none

/-! ### Payload enum tags (`MirTy.adtEnum`) -/

/-- `(tag - start) mod tagMod` for `tag, start < tagMod`, the niche-relative
variant index of `read_discriminant`
("`variant_index_relative = tag_val - niche_start_val`" in the tag's machine
arithmetic). It avoids `Nat.mod` so that it reduces by `rfl` on concrete
tags. -/
noncomputable def adtNicheRelV2 (tagMod start tag : Nat) : Nat :=
  if Nat.ble start tag then tag - start else tag + tagMod - start

/-- Whether any byte of `bytes` carries provenance. -/
noncomputable def anyByteHasProv : List AllocByte → Bool
  | [] => false
  | .init _ (some _) :: _ => true
  | _ :: rest => anyByteHasProv rest

/-- Whether any byte of `bytes` carries reserved symbolic provenance `some 0`
(used for non-forged `DynMetadata` handles and reified callable `FnPtr` values,
which must never be observed as concrete integer bit patterns under CTFE
`OFFSET_IS_ADDR = false`). -/
noncomputable def anyByteHasZeroProv : List AllocByte → Bool
  | [] => false
  | .init _ (some 0) :: _ => true
  | _ :: rest => anyByteHasZeroProv rest

/-- The variant that the bytes of a payload enum with layout `l` hold, read
from its tag as `read_discriminant` does
(`compiler/rustc_const_eval/src/interpret/discriminant.rs:105-207`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), or `.ok none`
for an invalid tag, which the caller faults on with `.undefined`
(`throw_ub!(InvalidTag(..))`):
- `.single` holds its one inhabited variant, `tagValidStart`, and reads no
  tag.
- An uninitialized tag is invalid.
- A tag with provenance on every byte is a pointer: for the niche `{0}` of
  a single niche variant it holds the untagged variant (a pointer with
  provenance is not null; rustc: "The niche must be just 0, and the ptr not
  null, then we know this is okay. Everything else, we conservatively
  reject."), and otherwise it is `.unsupported`, as is a tag with
  provenance on only some bytes.
- `.direct`: the tag must be in its valid range ("Ensure the tag is in its
  layout range") and, cast to the discriminant type, equal a variant's
  discriminant.
- `.niche u first last start`: `rel = (tag - start) mod 2^tagWidth`. If
  `rel <= last - first`, the variant is `first + rel`, unless that is `u`
  ("The untagged variant can be in the niche range, but even then it is not
  a valid encoding"). Otherwise the tag must be in its valid range, and the
  variant is `u`. -/
noncomputable def adtDecodeVariantV2 (endian : TargetEndian)
    (l : AdtEnumLayout) (bytes : List AllocByte) :
    Except FaultKind (Option Nat) :=
  match l.encoding with
  | .empty => .ok none
  | .single => .ok (some l.tagValidStart)
  | enc =>
    let tagBytes := (bytes.drop l.tagOffset).take l.tagWidth.byteSize
    let tagMod := Nat.pow 2 l.tagWidth.bitWidth
    match initBytes? tagBytes with
    | none => .ok none
    | some raw =>
      if anyByteHasProv tagBytes then
        match readPtrProv? tagBytes, enc with
        | some (some _), .niche u first last start =>
          if IntWidth.beq l.tagWidth .isize && Nat.beq start 0 &&
              Nat.beq first last then
            .ok (some u)
          else .error .unsupported
        | _, _ => .error .unsupported
      else
        let tag := decodeUInt endian raw
        let inRange := inWrappingRangeV2 l.tagValidStart l.tagValidEnd tag
        match enc with
        | .niche u first last start =>
          if Nat.ble (adtNicheRelV2 tagMod start tag) (last - first) then
            if Nat.beq (first + adtNicheRelV2 tagMod start tag) u then .ok none
            else .ok (some (first + adtNicheRelV2 tagMod start tag))
          else if inRange then .ok (some u)
          else .ok none
        | _ =>
          if !inRange then
            .ok none
          else
            .ok (findDiscrVariant?
              (tagBitsToDiscrBits l.tagWidth l.tagSigned l.discrWidth
                (BitVec.ofNat 128 tag))
              l.discriminants)

/-- Decode the variant of a payload enum with layout `l` from ONLY its
`l.tagWidth.byteSize` tag bytes `tagBytes` (as read at offset `l.tagOffset`),
without requiring the enum's payload bytes to be readable or initialized. -/
noncomputable def adtDecodeTagBytesV2 (endian : TargetEndian)
    (l : AdtEnumLayout) (tagBytes : List AllocByte) :
    Except FaultKind (Option Nat) :=
  adtDecodeVariantV2 endian { l with tagOffset := 0 } tagBytes

/-- The tag value that variant `v` of a payload enum with layout `l` writes
(`write_discriminant`): the discriminant truncated to the tag for
`.direct`, and `(v - first + start) mod 2^tagWidth` for a niche variant
`first <= v <= last` of `.niche u first last start` (`v - first` and
`start` are each below `2^tagWidth`, `adtEnumHeadWfV2`, so one subtraction
reduces the sum). Untagged variants (`adtVariantTaggedV2`) and niche
variants outside `first..=last`, which `rustc` cannot represent, have
none. -/
noncomputable def adtTagValueV2 (l : AdtEnumLayout) (v : Nat) : Option Nat :=
  match l.encoding with
  | .empty | .single => none
  | .direct =>
    match getElem? l.discriminants v with
    | some d =>
      some (truncateBits l.tagWidth (BitVec.ofNat 128 d)).toNat
    | none => none
  | .niche u first last start =>
    if Nat.beq v u || Nat.blt v first || Nat.blt last v then none
    else if Nat.blt (v - first + start) (Nat.pow 2 l.tagWidth.bitWidth) then
      some (v - first + start)
    else
      some (v - first + start - Nat.pow 2 l.tagWidth.bitWidth)

/-- Finish encoding variant `v` of a payload enum with layout `l` from the
encoding `buf` of its payload struct: write the tag of a tagged variant
(`adtTagValueV2`) at `l.tagOffset`, then require that the bytes read back
as variant `v` (`adtDecodeVariantV2`), else `.unsupported`. For the
untagged variant of a niche enum, which writes no tag, the check is what
keeps its payload's bytes at the tag out of the niche and inside the tag's
valid range, initialized, and free of provenance unless the niche is a
pointer's `{0}`. -/
noncomputable def adtFinishEncodeV2 (endian : TargetEndian)
    (l : AdtEnumLayout) (v : Nat) (buf : List AllocByte) :
    Except FaultKind (List AllocByte) :=
  let tagged : Option (List AllocByte) :=
    if adtVariantTaggedV2 l v then
      match adtTagValueV2 l v with
      | none => none
      | some t =>
        overwriteBytesAt buf l.tagOffset
          ((encodeUInt endian l.tagWidth.byteSize t).map
            (fun b => AllocByte.init b none))
    else
      some buf
  match tagged with
  | none => .error .unsupported
  | some bytes =>
    match adtDecodeVariantV2 endian l bytes with
    | .ok (some w) => if Nat.beq w v then .ok bytes else .error .unsupported
    | _ => .error .unsupported

/-- Encode a single SIMD lane value `v` of type `elem` into `elem.byteSize`
initialized, provenance-free bytes in `endian` order. -/
noncomputable def encodeSimdLaneV2 (endian : TargetEndian)
    (elem : SimdElemTy) (v : Val) : Except FaultKind (List AllocByte) :=
  match elem, v with
  | .int w _, .scalar sv =>
    if checkSimdLaneVal elem (.scalar sv) then
      .ok ((encodeUInt endian w.byteSize sv.bits.toNat).map
        (fun b => AllocByte.init b none))
    else
      .error .unsupported
  | .float w, .scalar sv =>
    if checkSimdLaneVal elem (.scalar sv) then
      .ok ((encodeUInt endian w.bitsWidth.byteSize sv.bits.toNat).map
        (fun b => AllocByte.init b none))
    else
      .error .unsupported
  | _, _ => .error .unsupported

/-- Decode a single SIMD lane of type `elem` from `elem.byteSize` bytes in
`endian` order, returning `.ok none` on any uninitialized byte. -/
noncomputable def decodeSimdLaneV2 (endian : TargetEndian)
    (elem : SimdElemTy) (bytes : List AllocByte) :
    Except FaultKind (Option Val) :=
  if !Nat.beq bytes.length elem.byteSize then
    .error .unsupported
  else
    match initBytes? bytes with
    | none => .ok none
    | some raw =>
      match evalConstLitV2 elem.toMirTy
          (.scalar (BitVec.ofNat 128 (decodeUInt endian raw))) with
      | .ok v => .ok (some v)
      | .error k => .error k

mutual
  /-- Profile v2 byte encoder: encodes fixed-size arrays `[T; N]`, thin/wide
  pointers (preserving `allocId` provenance on the pointer bytes),
  `RangeTo`/`RangeFrom`, supported `Option<T>`, and structs, delegating all
  Profile v1 scalar, enum, and overflow-pair types to `encodeVal`.

  A wide slice pointer is laid out as the `(ptr, meta)` scalar pair that
  `layoutOfTyV2` documents: 8 data-pointer bytes, then 8 bytes of `usize`
  length, in `profileV2TargetEndian` order. The pointer bytes store the offset
  relative to the allocation and carry its `allocId` as provenance. That is the
  CTFE representation
  (`compiler/rustc_middle/src/mir/interpret/pointer.rs:166-169`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "impl Provenance for CtfeProvenance {
  >     // With the `CtfeProvenance` as provenance, the `offset` is interpreted
  >     // *relative to the allocation*, so ptr-to-int casts are not possible
  >     // (since we do not know the global physical offset).
  >     const OFFSET_IS_ADDR: bool = false;"

  At runtime, rustc stores absolute addresses instead. Profile v2 never reads
  pointer bytes it wrote back at an integer type: pointees of raw pointers
  cannot themselves contain pointers or heap handles (`isSupportedV2LocalTy`),
  `bodyMixesRefsAndRawPtrsV2` keeps references/`Box`/`Vec` out of raw-pointer
  bodies, `evalAddressOfRvalueV2`/`placeAddrV2` refuse raw-addressing any local
  whose type carries a pointer, reference, or heap handle
  (`tyHasPtrOrRefLeafV2 || tyHasHeapHandleV2`), `ptrReadUnaligned` and
  `execPtrCopyNonoverlapping` reject `anyByteHasProv bytes`, and length and
  range bytes carry no provenance.

  For addressable `Option<T>` (where both `isSizedNoRefV2Ty inner` and
  `isOptionPayloadSupportedV2 inner` hold, verified against `rustc`'s
  `layout_of` at capture time; `library/core/src/option.rs:597-606`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  - `Option<bool>`: `bool` has `valid_range: WrappingRange { start: 0, end: 1 }`
    (`compiler/rustc_ty_utils/src/layout.rs:388`); `Niche::reserve` takes
    `move_end` (`is_bool` at `compiler/rustc_abi/src/lib.rs:2067-2068, 2084`),
    setting tag `2` for `None`, `0` for `Some(false)`, and `1` for `Some(true)`.
  - `Option<()>`: `None` is declared before `Some`
    (`library/core/src/option.rs:597-606`), so `TagEncoding::Direct` writes
    1-byte `I8` tag `0` for `None` and `1` for `Some(())`
    (`compiler/rustc_abi/src/layout.rs:844,897`).
  - Niche-free addressable `Option<inner>` (`.int _ _`):
    `TagEncoding::Direct` writes `0` (`None`) or `1` (`Some`) in
    `tagBytes = 2^lay.alignLog2` tag bytes
    (`compiler/rustc_abi/src/layout.rs:897,912`), followed by `.uninit`
    payload bytes for `None` or the encoded payload for `Some`.
    Non-addressable `Option<&T>` / `Option<*const/*mut T>` fail closed with
    `.unsupported`.

  An array whose element type has no `layoutOfTyV2` (such as
  `[Option<bool>; 2]` nested in another array, which `layoutOfArrayV2` does not
  lay out) also fails closed with `.unsupported`, matching `decodeValV2`, which
  needs the element layout to split the bytes.

  A struct value is encoded into `l.size` uninitialized bytes with each field's
  bytes written at its `l.fieldOffsets` offset, so the padding between and after
  fields stays uninitialized (a plain `struct` has no enum tag in its gaps; see
  `Trusted.MirAst.StructLayout`). -/
  noncomputable def encodeValV2 (endian : TargetEndian) (ty : MirTy) (v : Val) :
      Except FaultKind (List AllocByte) :=
    if !checkValV2 v ty then
      .error .unsupported
    else
      match ty, v with
      | .rawPtr _ pt, .ptr p | .ref _ pt, .ptr p =>
        if isUnsizedTy pt then
          .error .unsupported
        else
          .ok ((encodeUInt endian 8 p.offsetBytes.toNat).map
            (fun b => AllocByte.init b p.allocId))
      | .rawPtr _ (.dynTrait _), .dynPtr p vtId
      | .ref _ (.dynTrait _), .dynPtr p vtId =>
        if !Nat.blt vtId (Nat.pow 2 64) then
          .error .unsupported
        else
          .ok ((encodeUInt endian 8 p.offsetBytes.toNat).map
              (fun b => AllocByte.init b p.allocId) ++
            (encodeUInt endian 8 vtId).map
              (fun b => AllocByte.init b (some 0)))
      | .dynMetadata _, .dynMeta vtId =>
        if !Nat.blt vtId (Nat.pow 2 64) then
          .error .unsupported
        else
          .ok ((encodeUInt endian 8 vtId).map
            (fun b => AllocByte.init b (some 0)))
      | .rawPtr _ (.slice _), .slicePtr p len
      | .rawPtr _ .str, .slicePtr p len
      | .ref _ (.slice _), .slicePtr p len
      | .ref _ .str, .slicePtr p len =>
        .ok ((encodeUInt endian 8 p.offsetBytes.toNat).map
            (fun b => AllocByte.init b p.allocId) ++
          (encodeUInt endian 8 len.toNat).map
            (fun b => AllocByte.init b none))
      -- A `Vec` handle has `rustc`'s word order (`encodeVecHandleV2`).
      -- Profile v2 admits no raw pointer to a `Vec` or `Box`
      -- (`isSupportedV2LocalTy`), so no program reads these bytes at
      -- another type. Capacities `>= 2^63` are already refused above by
      -- `checkValV2`, matching `RawVecInner.cap : UsizeNoHighBit` and
      -- `decodeVecHandleV2`.
      | .vec _, .vec p cap len =>
        .ok (encodeVecHandleV2 endian p cap len)
      | .box pt, .boxPtr p none =>
        if isUnsizedTy pt then
          .error .unsupported
        else
          .ok ((encodeUInt endian 8 p.offsetBytes.toNat).map
            (fun b => AllocByte.init b p.allocId))
      | .box (.slice _), .boxPtr p (some len) =>
        .ok ((encodeUInt endian 8 p.offsetBytes.toNat).map
            (fun b => AllocByte.init b p.allocId) ++
          (encodeUInt endian 8 len.toNat).map
            (fun b => AllocByte.init b none))
      | .rangeTo (.int .isize false), .rangeTo e =>
        .ok ((encodeUInt endian 8 e.toNat).map (fun b => AllocByte.init b none))
      | .rangeFrom (.int .isize false), .rangeFrom s =>
        .ok ((encodeUInt endian 8 s.toNat).map (fun b => AllocByte.init b none))
      | .array elem len, .array vs =>
        if !(layoutOfTyV2 elem).isSome || !Nat.beq vs.length len then
          .error .unsupported
        else
          encodeValListWith (encodeValV2 endian elem) vs
      -- `Option<Box<T>>` uses the null niche of the box pointer, as
      -- `Option<&T>` does above, and `Option<Vec<T>>` uses `rustc`'s
      -- `UsizeNoHighBit` niche (`vecNoneNicheV2 = u64::MAX`, cross-checked
      -- against `tcx.layout_of` at capture time): a `Some` handle with a
      -- null box pointer or a capacity `>= 2^63` (checked in the `.vec` arm)
      -- is refused. (The `Vec` contracts never produce that capacity; see
      -- `ensureVecCapacity` and `vecGrowCap`.)
      | .option (.box pt), .optionVal optV =>
        match optV with
        | none =>
          if isUnsizedTy pt then
            .ok (List.replicate 8 (AllocByte.init 0 none) ++
              List.replicate 8 .uninit)
          else
            .ok (List.replicate 8 (AllocByte.init 0 none))
        | some (.boxPtr p optLen) =>
          if p.allocId.isNone && Nat.beq p.offsetBytes.toNat 0 then
            .error .unsupported
          else
            encodeValV2 endian (.box pt) (.boxPtr p optLen)
        | some _ => .error .unsupported
      | .option (.vec e), .optionVal optV =>
        match optV with
        | none => .ok (encodeVecNoneV2 endian)
        | some (.vec p cap len) =>
          encodeValV2 endian (.vec e) (.vec p cap len)
        | some _ => .error .unsupported
      | .option .bool, .optionVal optV =>
        match optV with
        | none => .ok [AllocByte.init 2 none]
        | some (.bool false) => .ok [AllocByte.init 0 none]
        | some (.bool true) => .ok [AllocByte.init 1 none]
        | _ => .error .unsupported
      | .option .unit, .optionVal optV =>
        match optV with
        | none => .ok [AllocByte.init 0 none]
        | some .unit => .ok [AllocByte.init 1 none]
        | _ => .error .unsupported
      | .option inner, .optionVal optV =>
        if !isSizedNoRefV2Ty inner || !isOptionPayloadSupportedV2 inner then
          .error .unsupported
        else
          match layoutOfTyV2 inner with
          | none => .error .unsupported
          | some lay =>
            let tagBytes := Nat.pow 2 lay.alignLog2
            match optV with
            | none =>
              .ok ((encodeUInt endian tagBytes 0).map
                  (fun b => AllocByte.init b none) ++
                List.replicate lay.size .uninit)
            | some innerV =>
              match encodeValV2 endian inner innerV with
              | .error k => .error k
              | .ok payload =>
                .ok ((encodeUInt endian tagBytes 1).map
                    (fun b => AllocByte.init b none) ++
                  payload)
      | .struct_ l fs, .tuple vs =>
        if tyListHasOverflowPairV2 fs then
          .error .unsupported
        else
          match layoutOfTyV2 (.struct_ l fs) with
          | none => .error .unsupported
          | some _ =>
            encodeStructFieldsV2 endian (List.replicate l.size .uninit)
              l.fieldOffsets fs vs
      | .union_ l fs, .bytes data =>
        if !isSupportedV2DataTy (.union_ l fs) then
          .error .unsupported
        else
          match layoutOfTyV2 (.union_ l fs) with
          | none => .error .unsupported
          | some lay =>
            if !Nat.beq data.length lay.size || !unionBytesNoProv data then
              .error .unsupported
            else
              .ok data
      | .recAdt _ defn, v => encodeValV2 endian defn v
      | .nonZero w _, .scalar sv =>
        .ok ((encodeUInt endian w.byteSize sv.bits.toNat).map
          (fun b => AllocByte.init b none))
      | .float w, .scalar sv =>
        .ok ((encodeUInt endian w.bitsWidth.byteSize sv.bits.toNat).map
          (fun b => AllocByte.init b none))
      | .simd elem lanes alignLog2, .array vs =>
        if !simdAdmitted elem lanes alignLog2 || !Nat.beq vs.length lanes then
          .error .unsupported
        else
          encodeValListWith (encodeSimdLaneV2 endian elem) vs
      | .fnDef _, .unit => .ok []
      | .fnPtr _, .scalar sv =>
        .ok ((encodeUInt endian 8 sv.bits.toNat).map
          (fun b => AllocByte.init b none))
      | .fnPtr _, .ptr p =>
        .ok ((encodeUInt endian 8 p.offsetBytes.toNat).map
          (fun b => AllocByte.init b p.allocId))
      -- A payload enum encodes its variant's payload struct, then its tag
      -- (`adtFinishEncodeV2`). Payload enums carrying overflow-pair fields
      -- stay non-addressable register values (`isOverflowPairEnumTyV2`) and
      -- must never be encoded to bytes.
      | .adtEnum l vs, .adtVal i p =>
        if tyListHasOverflowPairV2 vs then
          .error .unsupported
        else
          match layoutOfTyV2 (.adtEnum l vs) with
          | none => .error .unsupported
          | some _ =>
            match encodeValNthV2 endian p i vs with
            | .error k => .error k
            | .ok buf => adtFinishEncodeV2 endian l i buf
      | .unsafeCell inner, v => encodeValV2 endian inner v
      | .atomic inner, v => encodeValV2 endian inner v
      | _, _ => encodeVal endian ty v

  /-- Write the encodings of struct field values `vs` of types `tys` into
  `buf` at offsets `offs`. -/
  noncomputable def encodeStructFieldsV2 (endian : TargetEndian)
      (buf : List AllocByte) :
      List Nat → List MirTy → List Val → Except FaultKind (List AllocByte)
    | [], [], [] => .ok buf
    | off :: offs, ty :: tys, v :: vs =>
      match encodeValV2 endian ty v with
      | .error k => .error k
      | .ok bs =>
        match overwriteBytesAt buf off bs with
        | none => .error .unsupported
        | some buf' => encodeStructFieldsV2 endian buf' offs tys vs
    | _, _, _ => .error .unsupported

  /-- `encodeValV2` of `p` at element `i` of `tys`. -/
  noncomputable def encodeValNthV2 (endian : TargetEndian) (p : Val) :
      Nat → List MirTy → Except FaultKind (List AllocByte)
    | _, [] => .error .unsupported
    | 0, t :: _ => encodeValV2 endian t p
    | i + 1, _ :: ts => encodeValNthV2 endian p i ts
end

/-- Helper for `decodeValV2` on `.rawPtr` and `.ref` types (thin/wide pointers
and slices), factored out so `decodeValV2`'s equation lemma stays free of
`Quot.sound`. -/
noncomputable def decodePtrLikeV2 (endian : TargetEndian) (pt : MirTy)
    (bytes : List AllocByte) : Except FaultKind (Option Val) :=
  if isUnsizedTy pt then
    match pt with
    | .slice _ | .str =>
      if !Nat.beq bytes.length 16 then
        .error .unsupported
      else
        let pBytes := bytes.take 8
        let lBytes := bytes.drop 8
        match initBytes? pBytes, readPtrProv? pBytes, initBytes? lBytes with
        | some pRaw, some prov, some lRaw =>
          let p : PtrVal := ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩
          let len := UInt64.ofNat (decodeUInt endian lRaw)
          .ok (some (.slicePtr p len))
        | _, _, _ => .ok none
    | .dynTrait _ =>
      if !Nat.beq bytes.length 16 then
        .error .unsupported
      else
        let pBytes := bytes.take 8
        let mBytes := bytes.drop 8
        match initBytes? pBytes, readPtrProv? pBytes,
            initBytes? mBytes, readPtrProv? mBytes with
        | some pRaw, some prov, some mRaw, some (some 0) =>
          let p : PtrVal := ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩
          .ok (some (.dynPtr p (decodeUInt endian mRaw)))
        | _, _, _, _ => .ok none
    | _ => .error .unsupported
  else
    if !Nat.beq bytes.length 8 then
      .error .unsupported
    else
      match initBytes? bytes, readPtrProv? bytes with
      | some pRaw, some prov =>
        .ok (some (.ptr ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩))
      | _, _ => .ok none

/-- Check if `bytes` is an all-zero, provenance-free, initialized scalar. -/
noncomputable def isAllZeroNoProv : List AllocByte → Bool
  | [] => true
  | .init b none :: rest => Nat.beq b.toNat 0 && isAllZeroNoProv rest
  | _ => false

mutual
  /-- Profile v2 byte decoder: decodes fixed-size arrays `[T; N]`, thin/wide
  pointers (recovering uniform byte provenance), `RangeTo`/`RangeFrom`, and
  supported `Option<T>`, and structs (reading each field at its
  `l.fieldOffsets` offset and ignoring padding bytes), delegating all Profile
  v1 types to `decodeVal`.

  This inverts `encodeValV2`. Any uninitialized byte in an active field yields
  `.ok none`, and the caller faults with `.undefined`: raw pointers and integers
  "must not be obtained from uninitialized memory" (`refsValidInMem` quotes the
  rule). If the 8 pointer bytes do not all carry the same `allocId`, the decoded
  pointer has no provenance and can be used only for zero-sized accesses. That
  choice is conservative. Length and range bytes ignore provenance, as integer
  loads do at runtime.

  Invalid `Option<bool>`, `Option<()>`, or `TagEncoding::Direct` tags likewise
  return `.ok none` (which `loadIndirectV2` and `refValidInMem` reject as
  `.error .undefined`, matching `throw_ub!(InvalidTag)` in
  `compiler/rustc_const_eval/src/interpret/discriminant.rs:157`).
  So does `Option<Box<T>>` whose pointer bytes are zero but carry mixed
  provenance: they decode to a null box, the `None` niche, which
  `encodeValV2` refuses under `Some`.
  `Option<&T>`, `Option<&[T]>`, and `Option<*const T>` have no byte layout
  (they stay immediate locals), so they fail closed here; `Option<bool>`
  accepts `0`, `1`, and niche tag `2`
  (`compiler/rustc_abi/src/lib.rs:2060-2068`), and `Option<()>` accepts direct
  `I8` tags `0` (`None`) and `1` (`Some(())`)
  (`compiler/rustc_abi/src/layout.rs:844,897`; all pinned at `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
  noncomputable def decodeValV2 (endian : TargetEndian) :
      MirTy → List AllocByte → Except FaultKind (Option Val)
    | .ref .shared .fmtFormatter, _ | .rawPtr _ .fmtFormatter, _ =>
      .error .unsupported
    | .rawPtr _ pt, bytes => decodePtrLikeV2 endian pt bytes
    | .ref _ pt, bytes => decodePtrLikeV2 endian pt bytes
    | .rangeTo (.int .isize false), bytes =>
      if !Nat.beq bytes.length 8 then
        .error .unsupported
      else
        match initBytes? bytes with
        | none => .ok none
        | some raw =>
          .ok (some (.rangeTo (UInt64.ofNat (decodeUInt endian raw))))
    | .rangeFrom (.int .isize false), bytes =>
      if !Nat.beq bytes.length 8 then
        .error .unsupported
      else
        match initBytes? bytes with
        | none => .ok none
        | some raw =>
          .ok (some (.rangeFrom (UInt64.ofNat (decodeUInt endian raw))))
    | .option (.box pt), bytes =>
      if !Nat.beq bytes.length (if isUnsizedTy pt then 16 else 8) then
        .error .unsupported
      else if isAllZeroNoProv (bytes.take 8) then
        .ok (some (.optionVal none))
      else
        match decodeValV2 endian (.box pt) bytes with
        | .ok (some innerV) =>
          -- Zero pointer bytes with mixed provenance decode to a null box,
          -- which is the `None` niche: `encodeValV2` refuses `Some` of it,
          -- so it is not a valid `Some` either.
          match innerV with
          | .boxPtr p _ =>
            if p.allocId.isNone && Nat.beq p.offsetBytes.toNat 0 then
              .ok none
            else
              .ok (some (.optionVal (some innerV)))
          | _ => .ok (some (.optionVal (some innerV)))
        | .ok none => .ok none
        | .error k => .error k
    | .option (.vec e), bytes =>
      if !Nat.beq bytes.length 24 then
        .error .unsupported
      else
        match initBytes? (vecWordV2 bytes vecCapOffsetV2) with
        | none => .ok none
        | some cRaw =>
          if Nat.beq (decodeUInt endian cRaw) vecNoneNicheV2 then
            .ok (some (.optionVal none))
          else
            match decodeValV2 endian (.vec e) bytes with
            | .ok (some innerV) => .ok (some (.optionVal (some innerV)))
            | .ok none => .ok none
            | .error k => .error k
    | .vec _, bytes =>
      if !Nat.beq bytes.length 24 then
        .error .unsupported
      else
        .ok (decodeVecHandleV2 endian bytes)
    | .box pt, bytes =>
      if isUnsizedTy pt then
        match pt with
        | .slice _ =>
          if !Nat.beq bytes.length 16 then
            .error .unsupported
          else
            let pBytes := bytes.take 8
            let lBytes := bytes.drop 8
            match initBytes? pBytes with
            | none => .ok none
            | some pRaw =>
              match readPtrProv? pBytes with
              | none => .ok none
              | some prov =>
                match initBytes? lBytes with
                | none => .ok none
                | some lRaw =>
                  let p : PtrVal :=
                    ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩
                  let len := UInt64.ofNat (decodeUInt endian lRaw)
                  .ok (some (.boxPtr p (some len)))
        | _ => .error .unsupported
      else
        if !Nat.beq bytes.length 8 then
          .error .unsupported
        else
          match initBytes? bytes with
          | none => .ok none
          | some pRaw =>
            match readPtrProv? bytes with
            | none => .ok none
            | some prov =>
              let off := UInt64.ofNat (decodeUInt endian pRaw)
              .ok (some (.boxPtr ⟨prov, off, .isize⟩ none))
    | .option .bool, bytes =>
      if !Nat.beq bytes.length 1 then
        .error .unsupported
      else
        match initBytes? bytes with
        | none => .ok none
        | some [b] =>
          if Nat.beq b.toNat 0 then
            .ok (some (.optionVal (some (.bool false))))
          else if Nat.beq b.toNat 1 then
            .ok (some (.optionVal (some (.bool true))))
          else if Nat.beq b.toNat 2 then .ok (some (.optionVal none))
          else .ok none
        | some _ => .error .unsupported
    | .option .unit, bytes =>
      if !Nat.beq bytes.length 1 then
        .error .unsupported
      else
        match initBytes? bytes with
        | none => .ok none
        | some [b] =>
          if Nat.beq b.toNat 0 then .ok (some (.optionVal none))
          else if Nat.beq b.toNat 1 then .ok (some (.optionVal (some .unit)))
          else .ok none
        | some _ => .error .unsupported
    | .option inner, bytes =>
      if !isSizedNoRefV2Ty inner || !isOptionPayloadSupportedV2 inner then
        .error .unsupported
      else
        match layoutOfTyV2 inner with
        | none => .error .unsupported
        | some lay =>
          let tagBytes := Nat.pow 2 lay.alignLog2
          if !Nat.beq bytes.length (tagBytes + lay.size) then
            .error .unsupported
          else
            match initBytes? (bytes.take tagBytes) with
            | none => .ok none
            | some tagRaw =>
              let tag := decodeUInt endian tagRaw
              if Nat.beq tag 0 then
                .ok (some (.optionVal none))
              else if Nat.beq tag 1 then
                match decodeValV2 endian inner (bytes.drop tagBytes) with
                | .ok (some innerV) => .ok (some (.optionVal (some innerV)))
                | .ok none => .ok none
                | .error k => .error k
              else
                .ok none
    | .array elem len, bytes =>
      match layoutOfTyV2 elem with
      | none => .error .unsupported
      | some elemLay =>
        if !Nat.beq bytes.length (len * elemLay.size) then
          .error .unsupported
        else
          match decodeFixedChunks elemLay.size (decodeValV2 endian elem) len
              bytes with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some vs) => .ok (some (.array vs))
    | .struct_ l fs, bytes =>
      if tyListHasOverflowPairV2 fs then
        .error .unsupported
      else
        match layoutOfTyV2 (.struct_ l fs) with
        | none => .error .unsupported
        | some lay =>
          if !Nat.beq bytes.length lay.size then
            .error .unsupported
          else
            match decodeStructFieldsV2 endian bytes l.fieldOffsets fs with
            | .error k => .error k
            | .ok none => .ok none
            | .ok (some vs) => .ok (some (.tuple vs))
    | .union_ l fs, bytes =>
      if !isSupportedV2DataTy (.union_ l fs) then
        .error .unsupported
      else
        match layoutOfTyV2 (.union_ l fs) with
        | none => .error .unsupported
        | some lay =>
          if !Nat.beq bytes.length lay.size || !unionBytesNoProv bytes then
            .error .unsupported
          else
            .ok (some (.bytes bytes))
    | .nonZero w s, bytes =>
      if !Nat.beq bytes.length w.byteSize then
        .error .unsupported
      else
        match initBytes? bytes with
        | none => .ok none
        | some raw =>
          match evalConstLitV2 (.nonZero w s)
              (.scalar (BitVec.ofNat 128 (decodeUInt endian raw))) with
          | .ok v => .ok (some v)
          | .error k => .error k
    | .float w, bytes =>
      if !Nat.beq bytes.length w.bitsWidth.byteSize then
        .error .unsupported
      else
        match initBytes? bytes with
        | none => .ok none
        | some raw =>
          match evalConstLitV2 (.float w)
              (.scalar (BitVec.ofNat 128 (decodeUInt endian raw))) with
          | .ok v => .ok (some v)
          | .error k => .error k
    | .simd elem lanes alignLog2, bytes =>
      if !simdAdmitted elem lanes alignLog2 ||
          !Nat.beq bytes.length (lanes * elem.byteSize) then
        .error .unsupported
      else
        match decodeFixedChunks elem.byteSize (decodeSimdLaneV2 endian elem)
            lanes bytes with
        | .error k => .error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (.array vs))
    | .fnDef _, bytes =>
      if !Nat.beq bytes.length 0 then
        .error .unsupported
      else
        .ok (some .unit)
    | .fnPtr id, bytes =>
      if !Nat.beq bytes.length 8 then
        .error .unsupported
      else
        match initBytes? bytes, readPtrProv? bytes with
        | none, _ => .ok none
        | some raw, some (some 0) =>
          let v := decodeUInt endian raw
          if Nat.beq v 0 then
            .error .undefined
          else
            .ok (some (.ptr ⟨some 0, UInt64.ofNat v, .isize⟩))
        | some raw, some (some aid) =>
          .ok (some (.ptr ⟨some aid, UInt64.ofNat (decodeUInt endian raw), .isize⟩))
        | some raw, some none =>
          match evalConstLitV2 (.fnPtr id)
              (.scalar (BitVec.ofNat 128 (decodeUInt endian raw))) with
          | .ok v => .ok (some v)
          | .error k => .error k
        | some _, none => .ok none
    | .recAdt _ defn, bytes => decodeValV2 endian defn bytes
    | .recSelf _, _ => .error .unsupported
    -- A payload enum reads its variant from its tag (`adtDecodeVariantV2`),
    -- then that variant's payload struct from the same bytes. Payload enums
    -- carrying overflow-pair fields stay non-addressable register values
    -- (`isOverflowPairEnumTyV2`) and must never be decoded from bytes.
    | .adtEnum l vs, bytes =>
      if tyListHasOverflowPairV2 vs then
        .error .unsupported
      else
        match layoutOfTyV2 (.adtEnum l vs) with
        | none => .error .unsupported
        | some lay =>
          if !Nat.beq bytes.length lay.size then
            .error .unsupported
          else
            match adtDecodeVariantV2 endian l bytes with
            | .error k => .error k
            | .ok none => .ok none
            | .ok (some i) =>
              match decodeValNthV2 endian bytes i vs with
              | .error k => .error k
              | .ok none => .ok none
              | .ok (some p) => .ok (some (.adtVal i p))
    | .dynMetadata _, bytes =>
      if !Nat.beq bytes.length 8 then
        .error .unsupported
      else
        match initBytes? bytes, readPtrProv? bytes with
        | some mRaw, some (some 0) =>
          .ok (some (.dynMeta (decodeUInt endian mRaw)))
        | _, _ => .ok none
    | .unsafeCell inner, bytes => decodeValV2 endian inner bytes
    | .atomic inner, bytes => decodeValV2 endian inner bytes
    | ty, bytes => decodeVal endian ty bytes

  /-- Decode struct fields of types `tys` at offsets `offs` from the struct
  bytes `bytes`. -/
  noncomputable def decodeStructFieldsV2 (endian : TargetEndian)
      (bytes : List AllocByte) :
      List Nat → List MirTy → Except FaultKind (Option (List Val))
    | [], [] => .ok (some [])
    | off :: offs, ty :: tys =>
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some fl =>
        match decodeValV2 endian ty ((bytes.drop off).take fl.size),
            decodeStructFieldsV2 endian bytes offs tys with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok none, _ => .ok none
        | _, .ok none => .ok none
        | .ok (some v), .ok (some vs) => .ok (some (v :: vs))
    | _, _ => .error .unsupported

  /-- `decodeValV2` of `bytes` at element `i` of `tys`. An uninhabited
  variant payload returns `.ok none` immediately (faulting `.undefined` in
  callers, matching `UninhabitedEnumVariantRead`) without decoding its
  unlaid-out `FieldsShape::Union` fields. -/
  noncomputable def decodeValNthV2 (endian : TargetEndian)
      (bytes : List AllocByte) :
      Nat → List MirTy → Except FaultKind (Option Val)
    | _, [] => .error .unsupported
    | 0, t :: _ =>
      if !isInhabitedV2Ty t then .ok none else decodeValV2 endian t bytes
    | i + 1, _ :: ts => decodeValNthV2 endian bytes i ts
end

/-- Profile v2 typed load from `place` in `mem` using an explicit access
alignment `2^alignLog2`. Used for accesses through `#[repr(packed)]` struct
fields whose effective place alignment is smaller than `layout.alignLog2`;
when `alignLog2 = layout.alignLog2` this agrees definitionally (`rfl`) with
`loadIndirectV2`. -/
noncomputable def loadIndirectAtV2 (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) (alignLog2 : Nat) : Except FaultKind (Option Val) :=
  match layoutOfTyV2 ty with
  | none => .error .unsupported
  | some layout =>
    match readBytes mem place layout.size alignLog2 with
    | .error k => .error k
    | .ok bytes => decodeValV2 profileV2TargetEndian ty bytes

/-- Profile v2 typed load from `place` in `mem`. -/
noncomputable def loadIndirectV2 (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) : Except FaultKind (Option Val) :=
  match layoutOfTyV2 ty with
  | none => .error .unsupported
  | some layout =>
    match readBytes mem place layout.size layout.alignLog2 with
    | .error k => .error k
    | .ok bytes => decodeValV2 profileV2TargetEndian ty bytes

/-- Profile v2 typed store into `place` in `mem` using an explicit access
alignment `2^alignLog2`. Used for stores through `#[repr(packed)]` struct
fields whose effective place alignment is smaller than `layout.alignLog2`;
when `alignLog2 = layout.alignLog2` this agrees definitionally (`rfl`) with
`storeIndirectV2`. -/
noncomputable def storeIndirectAtV2 (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) (alignLog2 : Nat) (v : Val) :
    Except FaultKind MemoryState :=
  match layoutOfTyV2 ty with
  | none => .error .unsupported
  | some _ =>
    match encodeValV2 profileV2TargetEndian ty v with
    | .error k => .error k
    | .ok bytes => writeBytes mem place alignLog2 bytes

/-- Profile v2 typed store into `place` in `mem`. -/
noncomputable def storeIndirectV2 (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) (v : Val) : Except FaultKind MemoryState :=
  match layoutOfTyV2 ty with
  | none => .error .unsupported
  | some layout =>
    match encodeValV2 profileV2TargetEndian ty v with
    | .error k => .error k
    | .ok bytes => writeBytes mem place layout.alignLog2 bytes

/-- Profile v2 indirect local deinitialization (`writeUninit`) using an
explicit access alignment `2^alignLog2`. -/
noncomputable def deinitIndirectAtV2 (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) (alignLog2 : Nat) : Except FaultKind MemoryState :=
  match layoutOfTyV2 ty with
  | none => .error .unsupported
  | some layout => writeUninit mem place layout.size alignLog2

/-- Profile v2 indirect local deinitialization (`writeUninit`). -/
noncomputable def deinitIndirectV2 (mem : MemoryState) (ty : MirTy)
    (place : MemPlace) : Except FaultKind MemoryState :=
  match layoutOfTyV2 ty with
  | none => .error .unsupported
  | some layout => writeUninit mem place layout.size layout.alignLog2

/-- Validate `count` consecutive elements of non-integer sized type `elem` in
`allocBytes` starting at `off` with stride `elemSize`. -/
noncomputable def validateSliceElemsV2 (elem : MirTy)
    (allocBytes : List AllocByte) (elemSize off count : Nat) :
    Except FaultKind Unit :=
  match count with
  | 0 => .ok ()
  | n + 1 =>
    let sliceBytes := (allocBytes.drop off).take elemSize
    match decodeValV2 profileV2TargetEndian elem sliceBytes with
    | .ok (some _) =>
      validateSliceElemsV2 elem allocBytes elemSize (off + elemSize) n
    | .ok none => .error .undefined
    | .error k => .error k

/-- Decode-check `count` consecutive initialized elements of `elem` (`elemSize`
bytes each) inside a contiguous slice buffer. -/
noncomputable def sliceElemsValidV2 (elem : MirTy) (elemSize : Nat) :
    Nat → List AllocByte → Except FaultKind Unit
  | 0, _ => .ok ()
  | count + 1, bs =>
    match decodeValV2 profileV2TargetEndian elem (bs.take elemSize) with
    | .ok (some _) => sliceElemsValidV2 elem elemSize count (bs.drop elemSize)
    | .ok none => .error .undefined
    | .error k => .error k

/-- Check whether `elem` is a plain integer type (where every initialized byte
sequence is a valid value). -/
noncomputable def isIntMirTy : MirTy → Bool
  | .int _ _ => true
  | _ => false

/-- Validate a dangling or zero-length aligned non-null pointer with zero
allocated capacity. -/
noncomputable def zeroCapPtrValidInMem (m : MemoryState)
    (alignLog2 : Nat) (p : PtrVal) : Except FaultKind Unit :=
  match p.allocId with
  | none =>
    let align := Nat.pow 2 alignLog2
    if Nat.beq p.offsetBytes.toNat 0 ||
        !Nat.beq (Nat.mod p.offsetBytes.toNat align) 0 then
      .error .undefined
    else
      .ok ()
  | some aid =>
    match findAllocation aid m.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isInBounds a p.offsetBytes.toNat 0 ||
          !isAligned a p.offsetBytes.toNat alignLog2 then
        .error .undefined
      else
        .ok ()

/-- Validate `len` initialized `elem` elements (out of `cap >= len` capacity
slots for non-zero-sized elements) at `(p, elem)` in `m`. When `elemSize = 0`,
upstream `RawVecInner::capacity(0)` is `usize::MAX` regardless of
`self.cap : UsizeNoHighBit`, so `len` is not bounded by `cap` (`len` may reach
`usize::MAX`, including `>= 2^63`). When `elemSize > 0` and `cap > 0`, `p`
must carry live provenance in `m` covering `[offset, offset + cap * elemSize)`
with alignment `elemAlignLog2`, mutable when `isMut = true`, and valid
elements over `[offset, offset + len * elemSize)`. -/
noncomputable def heapBufValidInMem (m : MemoryState) (isMut : Bool)
    (elem : MirTy) (p : PtrVal) (cap len : UInt64) : Except FaultKind Unit :=
  if !IntWidth.beq p.width .isize then
    .error .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      if !Nat.beq lay.size 0 && !Nat.ble len.toNat cap.toNat then
        .error .undefined
      else
        let capBytes := cap.toNat * lay.size
        if !Nat.blt capBytes isizeMaxBytes then
          .error .undefined
        else if Nat.beq lay.size 0 then
          match zeroCapPtrValidInMem m lay.alignLog2 p with
          | .error k => .error k
          | .ok () =>
            if Nat.beq len.toNat 0 then
              .ok ()
            else
              match decodeValV2 profileV2TargetEndian elem [] with
              | .ok (some _) => .ok ()
              | .ok none => .error .undefined
              | .error k => .error k
        else if Nat.beq cap.toNat 0 then
          zeroCapPtrValidInMem m lay.alignLog2 p
        else
          match p.allocId with
          | none => .error .undefined
          | some aid =>
            match findAllocation aid m.allocations with
            | none => .error .undefined
            | some a =>
              if !a.live || !isInBounds a p.offsetBytes.toNat capBytes ||
                  !isAligned a p.offsetBytes.toNat lay.alignLog2 then
                .error .undefined
              else if isMut && !Mutability.beq a.mutability .mut then
                .error .undefined
              else
                let lenBytes := len.toNat * lay.size
                let initSlice := (a.bytes.drop p.offsetBytes.toNat).take lenBytes
                -- An integer has no padding, so its elements are valid exactly
                -- when every byte is initialized. Any other element is decoded
                -- (`decodeValV2`), which reads only its fields' bytes, so the
                -- padding of a struct element may stay uninitialized.
                if isIntMirTy elem then
                  if !isSliceAllInit initSlice then
                    .error .undefined
                  else
                    .ok ()
                else
                  sliceElemsValidV2 elem lay.size len.toNat initSlice

/-- Validate the owned heap buffer of a `Vec<elem>` with `cap` slots (or of a
`Box`, with `cap = len`). In addition to `heapBufValidInMem`, a non-empty
buffer of a non-zero-sized `elem` must start at offset `0` of an allocation
whose size is exactly `cap * size` bytes and whose alignment is exactly the
alignment of `elem`. That is the layout `RawVecInner::current_memory`
reconstructs and passes back to the allocator when the buffer grows, shrinks,
or is freed (`library/alloc/src/raw_vec/mod.rs:633-645`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "if elem_layout.size() == 0 || self.cap.as_inner() == 0 {
>     None
> } else {
> ...
>     let alloc_size = elem_layout.size().unchecked_mul(self.cap.as_inner());
>     let layout = Layout::from_size_align_unchecked(alloc_size,
> elem_layout.align());
>     Some((self.ptr.into(), layout))"

(The last three lines are dedented by four spaces, and the
`from_size_align_unchecked` line is wrapped, here.) An allocation of any
other layout is not one the buffer could have been allocated with. -/
noncomputable def ownedHeapBufValidInMem (m : MemoryState) (isMut : Bool)
    (elem : MirTy) (p : PtrVal) (cap len : UInt64) : Except FaultKind Unit :=
  match heapBufValidInMem m isMut elem p cap len with
  | .error k => .error k
  | .ok () =>
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      if Nat.beq lay.size 0 || Nat.beq cap.toNat 0 then
        .ok ()
      else
        match p.allocId with
        | none => .error .undefined
        | some aid =>
          match findAllocation aid m.allocations with
          | none => .error .undefined
          | some a =>
            if !Nat.beq p.offsetBytes.toNat 0 ||
                !Nat.beq a.bytes.length (cap.toNat * lay.size) ||
                !Nat.beq a.alignLog2 lay.alignLog2 then
              .error .undefined
            else
              .ok ()

/-- Validate an owned `Box<pointee>` handle `(p, optLen)` in `m`. -/
noncomputable def boxPointeeValidInMem (m : MemoryState) (isMut : Bool)
    (pointee : MirTy) (p : PtrVal) (optLen : Option UInt64) :
    Except FaultKind Unit :=
  match pointee, optLen with
  | .slice elem, some len => ownedHeapBufValidInMem m isMut elem p len len
  | pt, none =>
    if isUnsizedTy pt then
      .error .unsupported
    else
      ownedHeapBufValidInMem m isMut pt p 1 1
  | _, _ => .error .unsupported

/-- Validate an inner shared integer reference `&int(w, s)` stored behind
`&&int(w, s)` (`library/core/src/cmp.rs:2117-2129`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): non-null, live provenance in `m`,
in-bounds, naturally aligned, and initialized (`intLayout w`). -/
noncomputable def sharedIntRefValidInMem (m : MemoryState) (w : IntWidth)
    (s : Bool) (p : PtrVal) : Except FaultKind Unit :=
  let lay := intLayout w
  match p.allocId with
  | none => .error .undefined
  | some aid =>
    match findAllocation aid m.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
          !isAligned a p.offsetBytes.toNat lay.alignLog2 then
        .error .undefined
      else
        let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take lay.size
        match decodeValV2 profileV2TargetEndian (.int w s) sliceBytes with
        | .ok (some _) => .ok ()
        | .ok none => .error .undefined
        | .error k => .error k

/-- Decode `count` consecutive `elem` values of `elemSize` bytes each,
starting at byte `off` of `bytes`. -/
noncomputable def decodeElemsV2 (elem : MirTy) (bytes : List AllocByte)
    (elemSize : Nat) : Nat → Nat → Except FaultKind (List Val)
  | _, 0 => .ok []
  | off, n + 1 =>
    match decodeValV2 profileV2TargetEndian elem
        ((bytes.drop off).take elemSize) with
    | .ok (some v) =>
      match decodeElemsV2 elem bytes elemSize (off + elemSize) n with
      | .ok vs => .ok (v :: vs)
      | .error k => .error k
    | .ok none => .error .undefined
    | .error k => .error k

/-- Decode the first `count` elements of the buffer of `elem` values at `p` in
`m`. A pointer without provenance has no bytes, which is only valid for a
zero-sized `elem` (the buffer validators reject it otherwise). -/
noncomputable def heapElemsOfV2 (m : MemoryState) (elem : MirTy) (p : PtrVal)
    (count : Nat) : Except FaultKind (List Val) :=
  match layoutOfTyV2 elem with
  | none => .error .unsupported
  | some lay =>
    match p.allocId with
    | none => decodeElemsV2 elem [] lay.size 0 count
    | some aid =>
      match findAllocation aid m.allocations with
      | none => .error .undefined
      | some a => decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat count

/-! ## Heap validity of owned data and self-recursive structs

A value of a self-recursive struct `.recAdt id defn` (such as
`struct Node { next: Option<Box<Node>> }`) owns a chain of heap buffers whose
length no type bounds, so its validity cannot recurse on the type alone. The
walk below recurses structurally on the type within one buffer and on a heap
fuel across buffers, and records every buffer it enters. Ownership makes the
buffers a tree: a buffer entered twice (a cycle, which safe Rust cannot build,
or two handles to one buffer) is `.undefined`, and since every entered buffer
is a distinct live allocation, `m.allocations.length + 2` fuel always
suffices; running out still fails closed with `.unsupported`. -/

/-- Return `true` when `aid` occurs in `ids`. -/
noncomputable def allocIdListContains (aid : AllocId) : List AllocId → Bool
  | [] => false
  | a :: as => Nat.beq a aid || allocIdListContains aid as

/-- The closed type of a handle's pointee or elements `t` inside the
definition of the innermost recursive binder `self`: every back edge
`.recSelf id` in `t`, including one under further handles (`Vec<Box<Self>>`),
becomes the closed `.recAdt id defn` (`substRecSelfV2`). The result must be
closed and well formed (`recTyWfV2 none`), so a back edge to no binder or to
another binder is `none`. -/
noncomputable def recResolveV2 (self : Option (Nat × MirTy)) (t : MirTy) :
    Option MirTy :=
  let t' :=
    match self with
    | some (i, d) => substRecSelfV2 i (.recAdt i d) t
    | none => t
  if recTyWfV2 none t' then some t' else none

/-- Check `vs` in order with `check`, threading the entered-buffer list. -/
noncomputable def recAllValsV2
    (check : List AllocId → Val → Except FaultKind (List AllocId)) :
    List AllocId → List Val → Except FaultKind (List AllocId)
  | vis, [] => .ok vis
  | vis, v :: vs =>
    match check vis v with
    | .error k => .error k
    | .ok vis' => recAllValsV2 check vis' vs

/-- Enter the heap buffer of a handle `(p, cap, len)` with element type `elem`
(closed): whenever the handle carries provenance (`p.allocId = some aid`,
including zero-capacity and zero-sized-element handles with provenance), its
allocation must not have been entered before (`.undefined`) and is recorded in
`vis`; dangling handles (`p.allocId = none`) leave `vis` unchanged. The buffer
must pass `ownedHeapBufValidInMem`, and each of its first `len` elements must
pass `heapRec` (the walk at one less fuel) when `elem` may own buffers in turn.
-/
noncomputable def recEnterBufV2 (m : MemoryState) (isMut : Bool)
    (heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (vis : List AllocId) (elem : MirTy) (p : PtrVal) (cap len : UInt64) :
    Except FaultKind (List AllocId) :=
  let entered : Option (List AllocId) :=
    match p.allocId with
    | some aid =>
      if allocIdListContains aid vis then none else some (aid :: vis)
    | none => some vis
  match entered with
  | none => .error .undefined
  | some vis' =>
    match ownedHeapBufValidInMem m isMut elem p cap len with
    | .error k => .error k
    | .ok () =>
      if !tyHasHeapHandleV2 elem then
        .ok vis'
      else
        match heapElemsOfV2 m elem p len.toNat with
        | .error k => .error k
        | .ok vs => recAllValsV2 (fun vs' v => heapRec vs' elem v) vis' vs

mutual
  /-- One buffer's worth of the owned-data validity walk: recurse on the type
  through struct fields, tuple components, `Option` payloads, array elements,
  and recursive binders (switching `self` to the innermost binder), and hand
  every heap buffer to `recEnterBufV2` with the closed element type
  (`recResolveV2`). An inline `.recSelf` or an unbound back edge is
  `.unsupported`; a value that does not have the shape of its type is
  `.undefined`. -/
  noncomputable def recOwnedWalkV2 (m : MemoryState) (isMut : Bool)
      (heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
      (self : Option (Nat × MirTy)) :
      List AllocId → MirTy → Val → Except FaultKind (List AllocId)
    | vis, .recAdt j defn, v =>
      recOwnedWalkV2 m isMut heapRec (some (j, defn)) vis defn v
    | vis, .vec e, .vec p cap len =>
      match recResolveV2 self e with
      | none => .error .unsupported
      | some e' =>
        -- Upstream `RawVecInner.cap : UsizeNoHighBit` requires `cap < 2^63`
        -- even for zero-sized elements (`lay.size = 0`).
        if !Nat.blt cap.toNat isizeMaxBytes then
          .error .undefined
        else
          recEnterBufV2 m isMut heapRec vis e' p cap len
    | vis, .box (.slice e), .boxPtr p (some len) =>
      match recResolveV2 self e with
      | none => .error .unsupported
      | some e' => recEnterBufV2 m isMut heapRec vis e' p len len
    | vis, .box pt, .boxPtr p none =>
      match recResolveV2 self pt with
      | none => .error .unsupported
      | some pt' =>
        if isUnsizedTy pt' then .error .unsupported
        else recEnterBufV2 m isMut heapRec vis pt' p 1 1
    | vis, .struct_ _ fs, .tuple vs =>
      recOwnedWalkListV2 m isMut heapRec self vis fs vs
    | vis, .tuple fs, .tuple vs =>
      recOwnedWalkListV2 m isMut heapRec self vis fs vs
    | vis, .option inner, .optionVal (some v) =>
      recOwnedWalkV2 m isMut heapRec self vis inner v
    | vis, .option _, .optionVal none => .ok vis
    | vis, .array elem n, .array vs =>
      match recResolveV2 self elem with
      | none => .error .unsupported
      | some _ =>
        if !Nat.beq vs.length n then
          .error .undefined
        else
          recAllValsV2
            (fun vis' v => recOwnedWalkV2 m isMut heapRec self vis' elem v)
            vis vs
    | vis, .adtEnum _ vs, .adtVal i p =>
      recOwnedWalkNthV2 m isMut heapRec self vis p i vs
    | vis, .unsafeCell inner, v =>
      recOwnedWalkV2 m isMut heapRec self vis inner v
    | vis, .atomic inner, v =>
      recOwnedWalkV2 m isMut heapRec self vis inner v
    | _, .recSelf _, _ => .error .unsupported
    | _, .vec _, _ | _, .box _, _ | _, .struct_ _ _, _ | _, .tuple _, _
    | _, .option _, _ | _, .array _ _, _ | _, .adtEnum _ _, _ =>
      .error .undefined
    | vis, _, _ => .ok vis

  noncomputable def recOwnedWalkListV2 (m : MemoryState) (isMut : Bool)
      (heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
      (self : Option (Nat × MirTy)) :
      List AllocId → List MirTy → List Val → Except FaultKind (List AllocId)
    | vis, [], [] => .ok vis
    | vis, t :: ts, v :: vs =>
      match recOwnedWalkV2 m isMut heapRec self vis t v with
      | .error k => .error k
      | .ok vis' => recOwnedWalkListV2 m isMut heapRec self vis' ts vs
    | _, _, _ => .error .undefined

  /-- `recOwnedWalkV2` of the payload `p` at variant `i` of `vs`. -/
  noncomputable def recOwnedWalkNthV2 (m : MemoryState) (isMut : Bool)
      (heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
      (self : Option (Nat × MirTy)) (vis : List AllocId) (p : Val) :
      Nat → List MirTy → Except FaultKind (List AllocId)
    | _, [] => .error .undefined
    | 0, t :: _ => recOwnedWalkV2 m isMut heapRec self vis t p
    | i + 1, _ :: ts => recOwnedWalkNthV2 m isMut heapRec self vis p i ts
end

/-- The recursive validity walk with heap fuel `fuel` (structural on `fuel`;
each buffer entered recurses at one less fuel). Values entered at a closed
type start with no enclosing binder. -/
noncomputable def recOwnedValidAtV2 (m : MemoryState) (isMut : Bool) :
    Nat → List AllocId → MirTy → Val → Except FaultKind (List AllocId)
  | 0 => fun _ _ _ => .error .unsupported
  | fuel + 1 => recOwnedWalkV2 m isMut (recOwnedValidAtV2 m isMut fuel) none

/-- Validate the heap buffers owned by a value `v` of type `ty`, starting from
an initial list `vis` of already-visited allocations (such as `[aid]` for a
reference whose pointee resides in allocation `aid`, so no provenance-carrying
heap buffer owned by `v` may alias its own handle allocation). -/
noncomputable def recOwnedValidFromV2 (m : MemoryState) (isMut : Bool)
    (vis : List AllocId) (ty : MirTy) (v : Val) : Except FaultKind Unit :=
  match recOwnedValidAtV2 m isMut (m.allocations.length + 2) vis ty v with
  | .ok _ => .ok ()
  | .error k => .error k

/-- Validate the heap buffers owned by a value `v` of type `ty`, which may
contain self-recursive structs: every reachable `Vec`/`Box` buffer is a
valid owned buffer whose elements are valid in turn, and no provenance-carrying
buffer allocation is owned twice. -/
noncomputable def recOwnedValidV2 (m : MemoryState) (isMut : Bool)
    (ty : MirTy) (v : Val) : Except FaultKind Unit :=
  match recOwnedValidAtV2 m isMut (m.allocations.length + 2) [] ty v with
  | .ok _ => .ok ()
  | .error k => .error k

/-- Validate the owned heap buffers reachable from a value `v` of owned data
type `ty` (`isOwnedDataTyV2`): the buffer of every `Vec` and `Box` handle
(`ownedHeapBufValidInMem`, mutable when `isMut = true`), and, through each
buffer's decoded elements and each compound component, the buffers those own in
turn, enforcing pairwise allocation-ID disjointness across all
provenance-carrying buffers via `recOwnedValidV2`.

The Reference requires a `Box` to point to a valid value and every `struct`,
tuple, and array element to be valid
(`src/behavior-considered-undefined.md:186-187, 195-199`,
`rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`):

> "* A `struct`, tuple, and array requires all fields/elements to be valid
>   at their respective type."

> "* A reference or [`Box<T>`] must be aligned and non-null, it cannot be
>   [dangling], and it must point to a valid value (in case of dynamically
>   sized types, using the actual dynamic type of the pointee as determined
>   by the metadata)."

and a `Vec` must own a buffer of `len` initialized elements, as
`ownedHeapBufValidInMem` describes. -/
noncomputable def ownedValidInMem (m : MemoryState) (isMut : Bool)
    (ty : MirTy) (v : Val) : Except FaultKind Unit :=
  recOwnedValidV2 m isMut ty v

/-- UTF-8 validation state machine over `bs`, structurally recursive on the
byte list. `need` counts the continuation bytes still expected for the current
code point, and `lo`/`hi` bound the next continuation byte (the second byte of
`E0`, `ED`, `F0`, and `F4` sequences is narrowed to exclude overlong
encodings, UTF-16 surrogates, and code points above `U+10FFFF`; every other
continuation byte is `0x80..=0xBF`). -/
noncomputable def validUtf8Go : Nat → Nat → Nat → List UInt8 → Bool
  | 0, _, _, [] => true
  | _ + 1, _, _, [] => false
  | k + 1, lo, hi, b :: rest =>
    Nat.ble lo b.toNat && Nat.ble b.toNat hi && validUtf8Go k 0x80 0xBF rest
  | 0, _, _, b :: rest =>
    let n := b.toNat
    if Nat.blt n 0x80 then validUtf8Go 0 0x80 0xBF rest
    else if Nat.ble 0xC2 n && Nat.ble n 0xDF then validUtf8Go 1 0x80 0xBF rest
    else if Nat.beq n 0xE0 then validUtf8Go 2 0xA0 0xBF rest
    else if Nat.beq n 0xED then validUtf8Go 2 0x80 0x9F rest
    else if Nat.ble 0xE1 n && Nat.ble n 0xEF then validUtf8Go 2 0x80 0xBF rest
    else if Nat.beq n 0xF0 then validUtf8Go 3 0x90 0xBF rest
    else if Nat.ble 0xF1 n && Nat.ble n 0xF3 then validUtf8Go 3 0x80 0xBF rest
    else if Nat.beq n 0xF4 then validUtf8Go 3 0x80 0x8F rest
    else false

/-- Return `true` iff `bs` is a valid UTF-8 byte sequence per RFC 3629 and
`core::str::validations::run_utf8_validation`
(`library/core/src/str/validations.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), rejecting overlong encodings,
UTF-16 surrogates (`U+D800..=U+DFFF`), and code points above `U+10FFFF`. -/
noncomputable def validUtf8Bytes (bs : List UInt8) : Bool :=
  validUtf8Go 0 0x80 0xBF bs

/-- Check whether an already-validated `&str` slice `(p, len)` in `m` contains
valid UTF-8 bytes. -/
noncomputable def strSliceUtf8InMem (m : MemoryState) (p : PtrVal)
    (len : UInt64) : Bool :=
  if Nat.beq len.toNat 0 then
    true
  else
    match p.allocId with
    | none => false
    | some aid =>
      match findAllocation aid m.allocations with
      | none => false
      | some a =>
        let slice := (a.bytes.drop p.offsetBytes.toNat).take len.toNat
        if !Nat.beq slice.length len.toNat then
          false
        else
          match initBytes? slice with
          | none => false
          | some raw => validUtf8Bytes raw

/-- The access span `(isMut, allocId, offset, cap * size)` of the heap buffer
`(p, cap)` of `elem` slots reachable with mutability `isMut`, or `[]` when the
buffer is empty or zero-sized or `p` carries no provenance. -/
noncomputable def ownedBufAccessSpansWithMut (isMut : Bool) (elem : MirTy)
    (p : PtrVal) (cap : UInt64) : List (Bool × AllocId × Nat × Nat) :=
  match layoutOfTyV2 elem, p.allocId with
  | some lay, some aid =>
    if Nat.beq (cap.toNat * lay.size) 0 then
      []
    else
      [(isMut, aid, p.offsetBytes.toNat, cap.toNat * lay.size)]
  | _, _ => []

/-- The access span `(true, allocId, offset, cap * size)` of the heap buffer
`(p, cap)` of `elem` slots that a `Vec` or `Box` owns, or `[]` when the buffer
is empty or zero-sized or `p` carries no provenance. A `Vec` or `Box` owns its
buffer uniquely, so the span is mutable. -/
noncomputable def ownedBufAccessSpans (elem : MirTy) (p : PtrVal)
    (cap : UInt64) : List (Bool × AllocId × Nat × Nat) :=
  ownedBufAccessSpansWithMut true elem p cap

/-- Collect access spans produced by `f` across a list of values. -/
noncomputable def collectValSpansV2
    (f : Val → List (Bool × AllocId × Nat × Nat)) :
    List Val → List (Bool × AllocId × Nat × Nat)
  | [] => []
  | v :: vs => f v ++ collectValSpansV2 f vs

/-- Close a handle element type against an optional enclosing `.recAdt`
binder for top-level owned-buffer span collection. -/
noncomputable def ownedHandleCloseTyV2 (self : Option (Nat × MirTy))
    (t : MirTy) : MirTy :=
  match self with
  | some (j, defn) => substRecSelfV2 j (.recAdt j defn) t
  | none => t

mutual
  /-- Top-level owned-buffer access spans inside `t`, resolving back edges
  `.recSelf j` to `.recAdt j defn` when inside `self = some (j, defn)`. -/
  noncomputable def ownedHandleWalkAccessSpans (self : Option (Nat × MirTy)) :
      MirTy → Val → List (Bool × AllocId × Nat × Nat)
    | .vec elem, .vec p cap _ =>
      ownedBufAccessSpans (ownedHandleCloseTyV2 self elem) p cap
    | .box (.slice elem), .boxPtr p (some len) =>
      ownedBufAccessSpans (ownedHandleCloseTyV2 self elem) p len
    | .box pt, .boxPtr p none =>
      ownedBufAccessSpans (ownedHandleCloseTyV2 self pt) p 1
    | .option inner, .optionVal (some innerV) =>
      ownedHandleWalkAccessSpans self inner innerV
    | .tuple ts, .tuple vs | .struct_ _ ts, .tuple vs =>
      ownedHandleWalkAccessSpansList self ts vs
    | .array elem _, .array vs =>
      collectValSpansV2 (fun v => ownedHandleWalkAccessSpans self elem v) vs
    | .adtEnum _ vs, .adtVal i p =>
      ownedHandleWalkAccessSpansNth self p i vs
    | .recAdt k defn2, v =>
      ownedHandleWalkAccessSpans (some (k, defn2)) defn2 v
    | .unsafeCell inner, v => ownedHandleWalkAccessSpans self inner v
    | _, _ => []

  noncomputable def ownedHandleWalkAccessSpansList
      (self : Option (Nat × MirTy)) :
      List MirTy → List Val → List (Bool × AllocId × Nat × Nat)
    | [], [] => []
    | t :: ts, v :: vs =>
      ownedHandleWalkAccessSpans self t v ++
        ownedHandleWalkAccessSpansList self ts vs
    | _, _ => []

  /-- `ownedHandleWalkAccessSpans` of payload `p` at variant `i` of `vs`. -/
  noncomputable def ownedHandleWalkAccessSpansNth
      (self : Option (Nat × MirTy)) (p : Val) :
      Nat → List MirTy → List (Bool × AllocId × Nat × Nat)
    | _, [] => []
    | 0, t :: _ => ownedHandleWalkAccessSpans self t p
    | i + 1, _ :: ts => ownedHandleWalkAccessSpansNth self p i ts
end

/-- Top-level owned-buffer access spans inside the body `t` of an enclosing
self-recursive binder `.recAdt j defn`. -/
noncomputable def ownedHandleRecAccessSpans (j : Nat) (defn : MirTy)
    (t : MirTy) (v : Val) : List (Bool × AllocId × Nat × Nat) :=
  ownedHandleWalkAccessSpans (some (j, defn)) t v

/-- The access spans of the top-level heap buffers that an owned `Vec`, `Box`,
or self-recursive `.recAdt` value `(ty, v)` owns (`ownedBufAccessSpans`), or
`[]` for any other value (non-recursive payload `.adtEnum` values are walked
directly by `refAccessSpans`). -/
noncomputable def ownedHandleAccessSpans :
    MirTy → Val → List (Bool × AllocId × Nat × Nat)
  | .vec elem, .vec p cap _ => ownedBufAccessSpans elem p cap
  | .box (.slice elem), .boxPtr p (some len) => ownedBufAccessSpans elem p len
  | .box pt, .boxPtr p none => ownedBufAccessSpans pt p 1
  | .recAdt j defn, v => ownedHandleRecAccessSpans j defn defn v
  | _, _ => []

mutual
  /-- Return `true` when `ty` is `.unsafeCell`, `.atomic`, or contains one
  anywhere in its sub-structure. Reference validation skips decoding and
  initialization checks inside `.unsafeCell`/`.atomic` subtrees so shared
  interior-mutable memory stays opaque behind `&T`/`&[T]`. -/
  noncomputable def tyContainsUnsafeCellOrAtomic : MirTy → Bool
    | .unsafeCell _ | .atomic _ => true
    | .tuple fs | .struct_ _ fs | .union_ _ fs =>
      tyListContainsUnsafeCellOrAtomic fs
    | .adtEnum _ vs => tyListContainsUnsafeCellOrAtomic vs
    | .array elem _ | .slice elem | .option elem | .box elem | .vec elem =>
      tyContainsUnsafeCellOrAtomic elem
    | .recAdt _ defn => tyContainsUnsafeCellOrAtomic defn
    | _ => false

  noncomputable def tyListContainsUnsafeCellOrAtomic : List MirTy → Bool
    | [] => false
    | t :: ts =>
      tyContainsUnsafeCellOrAtomic t || tyListContainsUnsafeCellOrAtomic ts
end

/-- Iterate `check` across `count` contiguous `chunkSize`-byte elements. -/
noncomputable def refChunksValidWith
    (check : List AllocByte → Except FaultKind Unit)
    (chunkSize : Nat) : Nat → List AllocByte → Except FaultKind Unit
  | 0, _ => .ok ()
  | n + 1, bs =>
    match check (bs.take chunkSize) with
    | .error k => .error k
    | .ok () => refChunksValidWith check chunkSize n (bs.drop chunkSize)

mutual
  /-- Pointee-byte validation for `&T`/`&mut T` that treats `.unsafeCell` and
  `.atomic` subtrees as opaque while validating non-`UnsafeCell` sibling
  fields normally. -/
  noncomputable def refPointeeBytesValidV2 (m : MemoryState) (isMut : Bool)
      (vis : List AllocId) : MirTy → List AllocByte → Except FaultKind Unit
    | .unsafeCell _, _ => .ok ()
    | .atomic _, _ => .ok ()
    | .struct_ l fs, bs =>
      if !tyContainsUnsafeCellOrAtomic (.struct_ l fs) then
        match decodeValV2 profileV2TargetEndian (.struct_ l fs) bs with
        | .ok (some decVal) =>
          recOwnedValidFromV2 m isMut vis (.struct_ l fs) decVal
        | .ok none => .error .undefined
        | .error k => .error k
      else
        refStructFieldsValidV2 m isMut vis bs l.fieldOffsets fs
    | .array elem len, bs =>
      if !tyContainsUnsafeCellOrAtomic elem then
        match decodeValV2 profileV2TargetEndian (.array elem len) bs with
        | .ok (some decVal) =>
          recOwnedValidFromV2 m isMut vis (.array elem len) decVal
        | .ok none => .error .undefined
        | .error k => .error k
      else
        .ok ()
    | .recAdt id defn, bs =>
      if !tyContainsUnsafeCellOrAtomic (.recAdt id defn) then
        match decodeValV2 profileV2TargetEndian (.recAdt id defn) bs with
        | .ok (some decVal) =>
          recOwnedValidFromV2 m isMut vis (.recAdt id defn) decVal
        | .ok none => .error .undefined
        | .error k => .error k
      else
        refPointeeBytesValidV2 m isMut vis defn bs
    | ty, bs =>
      if tyContainsUnsafeCellOrAtomic ty then
        .ok ()
      else
        match decodeValV2 profileV2TargetEndian ty bs with
        | .ok (some decVal) => recOwnedValidFromV2 m isMut vis ty decVal
        | .ok none => .error .undefined
        | .error k => .error k

  noncomputable def refStructFieldsValidV2 (m : MemoryState) (isMut : Bool)
      (vis : List AllocId) (bs : List AllocByte) :
      List Nat → List MirTy → Except FaultKind Unit
    | [], [] => .ok ()
    | off :: offs, f :: fs =>
      match layoutOfTyV2 f with
      | none => .error .unsupported
      | some fLay =>
        match refPointeeBytesValidV2 m isMut vis f ((bs.drop off).take fLay.size) with
        | .error k => .error k
        | .ok () => refStructFieldsValidV2 m isMut vis bs offs fs
    | _, _ => .error .unsupported
end

/-- Validity of a reference `p` to `pointee`, a sized type that is not itself
a reference, exactly as `refValidInMem m .shared pointee (.ptr p)` checks it
(`isMut = false`) or `refValidInMem m .mut pointee (.ptr p)` does
(`isMut = true`: the pointee's allocation and any heap buffer it owns must be
mutable), while seeding the owned-buffer visited list with `outerVis` so a
two-level `&&T` or `& &mut T` cannot own either its inner or outer reference
allocation. `refValidInMem` uses `ptrValidInMemFromV2` for the inner reference
of an intra-body `&&T` or `& &mut T` local, which it cannot validate by calling
itself without becoming recursive. -/
noncomputable def ptrValidInMemFromV2 (m : MemoryState) (isMut : Bool)
    (outerVis : List AllocId) (pointee : MirTy) (p : PtrVal) :
    Except FaultKind Unit :=
  if !isSupportedV2PointeeTy pointee && !isOwnedDataTyV2 pointee then
    .error .unsupported
  else
    match layoutOfTyV2 pointee with
    | none => .error .unsupported
    | some lay =>
      match p.allocId with
      | none =>
        if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size then
          .error .undefined
        else if !Nat.beq
            (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then
          .error .undefined
        else if tyContainsUnsafeCellOrAtomic pointee then
          refPointeeBytesValidV2 m isMut outerVis pointee []
        else
          match decodeValV2 profileV2TargetEndian pointee [] with
          | .ok (some decVal) =>
            recOwnedValidFromV2 m isMut outerVis pointee decVal
          | .ok none => .error .undefined
          | .error k => .error k
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
              !isAligned a p.offsetBytes.toNat lay.alignLog2 then
            .error .undefined
          else if isMut && Nat.blt 0 lay.size &&
              !Mutability.beq a.mutability .mut then
            .error .undefined
          else
            let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take lay.size
            if tyContainsUnsafeCellOrAtomic pointee then
              refPointeeBytesValidV2 m isMut (aid :: outerVis) pointee sliceBytes
            else
              match decodeValV2 profileV2TargetEndian pointee sliceBytes with
              | .ok (some decVal) =>
                recOwnedValidFromV2 m isMut (aid :: outerVis) pointee decVal
              | .ok none => .error .undefined
              | .error k => .error k

/-- Validity of a slice reference `(p, len)` to `[elem]` at mutability `isMut`,
mirroring the 1-level `.slice` arm of `refValidInMem` while seeding the
owned-buffer visited list with `outerVis` so an intra-body `&&[T]` or
`& &mut [T]` cannot own either its outer reference slot or its inner slice
allocation. -/
noncomputable def sliceValidInMemFromV2 (m : MemoryState) (isMut : Bool)
    (outerVis : List AllocId) (elem : MirTy) (p : PtrVal) (len : UInt64) :
    Except FaultKind Unit :=
  if !isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem then
    .error .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      match elem with
      | .int _ _ =>
        match sliceFromRawPartsCheck m isMut lay.size lay.alignLog2 p len with
        | .error k => .error k
        | .ok _ => .ok ()
      | _ =>
        if Nat.blt 0 len.toNat && !isInhabitedV2Ty elem then
          .error .undefined
        else
          match sliceRefRawCheck m isMut lay.size lay.alignLog2 p len with
          | .error k => .error k
          | .ok optAlloc =>
            if Nat.beq len.toNat 0 || Nat.beq lay.size 0 then
              .ok ()
            else
              match optAlloc with
              | none => .error .undefined
              | some a =>
                if tyContainsUnsafeCellOrAtomic elem then
                  match elem with
                  | .unsafeCell _ | .atomic _ => .ok ()
                  | _ =>
                    refChunksValidWith
                      (refPointeeBytesValidV2 m isMut (a.allocId :: outerVis) elem)
                      lay.size len.toNat
                      ((a.bytes.drop p.offsetBytes.toNat).take
                        (len.toNat * lay.size))
                else
                  match validateSliceElemsV2 elem a.bytes lay.size
                      p.offsetBytes.toNat len.toNat with
                  | .error k => .error k
                  | .ok () =>
                    if !tyHasHeapHandleV2 elem then
                      .ok ()
                    else
                      match decodeElemsV2 elem a.bytes lay.size
                          p.offsetBytes.toNat len.toNat with
                      | .error k => .error k
                      | .ok vs =>
                        match recAllValsV2
                            (fun vis v =>
                              recOwnedValidAtV2 m isMut
                                (m.allocations.length + 2) vis elem v)
                            (a.allocId :: outerVis) vs with
                        | .ok _ => .ok ()
                        | .error k => .error k

/-- Validate Rust language validity invariants for a `&T`, `&mut T`, `&[T]`,
`&mut [T]`, `&str`, or `&mut str` value `v` in `m`: non-null, provenance-backed
(except valid aligned non-null `len = 0` slices / ZSTs), live allocation,
bounds, alignment, mutability for `.mut`, and initialized valid pointee value.

This implements the Reference's validity invariant for references and `str`
(`src/behavior-considered-undefined.md:180-181,195-199,136-143`,
`rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`):

> "* A `str` value is treated like `[u8]`, i.e. it must be initialized."

> "* A reference or [`Box<T>`] must be aligned and non-null, it cannot be
>   [dangling], and it must point to a valid value (in case of dynamically
>   sized types, using the actual dynamic type of the pointee as determined by
>   the metadata). Note that the last point (about pointing to a valid value)
>   remains a subject of some debate."

> "A reference/pointer is "dangling" if not all of the bytes it [points to]
> are part of the same live allocation (so in particular they all have to be
> part of *some* allocation).
>
> If the [size is 0][zero-sized], then the pointer is trivially never
> "dangling" (even if it is a null pointer)."

Integer slices and `str` delegate to `sliceFromRawPartsCheck`; non-integer
slices reject positive-length uninhabited elements via `isInhabitedV2Ty`,
validate raw bounds, alignment, and mutability via `sliceRefRawCheck`, and
enforce active-field initialization per element via `validateSliceElemsV2`.
A pointer with no provenance is accepted only for a zero-sized pointee or
zero-byte slice span at a non-null aligned address, such as
`NonNull::dangling()`.
The following approximations are intentional and conservative (`.undefined`
where Rust is defined):
- A pointer with provenance into a dead or out-of-bounds allocation is
  rejected even for a zero-sized pointee.
- The debated "point to a valid value" requirement is enforced. Because
  `ValidEntryArgsV2` assumes it of entry arguments, it also narrows the
  entry quantification (see `ValidEntryArgsV2`).
Non-zero-sized `&mut` references require a `.mut` allocation, while zero-byte
spans (`lay.size == 0` or `len * lay.size == 0`, such as `&mut ()` or promoted
`.rodata` `&mut []`) accept `.shared` allocations regardless of backing
allocation size because zero-byte spans access and mutate no bytes
(`src/behavior-considered-undefined.md:50-57`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`; `rustc` promotes `&mut []` at
`compiler/rustc_mir_transform/src/promote_consts.rs:414-418`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Note that `rustc`'s CTFE-only check
(`compiler/rustc_const_eval/src/interpret/validity.rs:778-779,821-838` at the
same SHA) tests the backing allocation's size (`size != Size::ZERO`) rather than
the pointee span, so gating on the pointee span also accepts a zero-sized `&mut`
pointing into a non-zero-sized `.shared` allocation; in `ValidEntryArgsV2`,
accepting more zero-byte `.shared` callers strictly widens the quantified caller
domain. -/
noncomputable def checkAllValsWith (f : Val → Except FaultKind Unit) :
    List Val → Except FaultKind Unit
  | [] => .ok ()
  | v :: vs =>
    match f v with
    | .error k => .error k
    | .ok () => checkAllValsWith f vs

noncomputable def checkAllFieldsWith (f : MirTy → Val → Except FaultKind Unit) :
    List MirTy → List Val → Except FaultKind Unit
  | [], [] => .ok ()
  | ft :: fts, fv :: fvs =>
    match f ft fv with
    | .error k => .error k
    | .ok () => checkAllFieldsWith f fts fvs
  | _, _ => .error .undefined

/-- Validate inner `.shared` references carried by a decoded read-only
`isSharedRefStructOrEnumTy` value against memory `m`. -/
noncomputable def sharedRefValValidInMem (m : MemoryState) :
    Nat → MirTy → Val → Except FaultKind Unit
  | 0, _, _ => .error .unsupported
  | fuel + 1, .ref .shared pt, .ptr p =>
    if isSharedRefStructOrEnumTy pt then
      match layoutOfTyV2 pt, p.allocId with
      | some lay, some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
              !isAligned a p.offsetBytes.toNat lay.alignLog2 then
            .error .undefined
          else
            match decodeValV2 profileV2TargetEndian pt
                ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
            | .ok (some dv) => sharedRefValValidInMem m fuel pt dv
            | .ok none => .error .undefined
            | .error k => .error k
      | _, _ => .error .undefined
    else
      ptrValidInMemFromV2 m false [] pt p
  | fuel + 1, .ref .shared .str, .slicePtr p len =>
    match sliceFromRawPartsCheck m false 1 0 p len with
    | .ok _ => .ok ()
    | .error k => .error k
  | fuel + 1, .ref .shared (.slice elem), .slicePtr p len =>
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      if Nat.blt 0 len.toNat && !isInhabitedV2Ty elem then
        .error .undefined
      else
        match sliceRefRawCheck m false lay.size lay.alignLog2 p len with
        | .error k => .error k
        | .ok optAlloc =>
          if Nat.beq len.toNat 0 || Nat.beq lay.size 0 then .ok ()
          else
            match optAlloc with
            | none => .error .undefined
            | some a =>
              if isSharedRefStructOrEnumTy elem then
                match decodeElemsV2 elem a.bytes lay.size
                    p.offsetBytes.toNat len.toNat with
                | .error k => .error k
                | .ok vs => checkAllValsWith (sharedRefValValidInMem m fuel elem) vs
              else
                match validateSliceElemsV2 elem a.bytes lay.size
                    p.offsetBytes.toNat len.toNat with
                | .error k => .error k
                | .ok () =>
                  if !tyHasHeapHandleV2 elem then
                    .ok ()
                  else
                    match decodeElemsV2 elem a.bytes lay.size
                        p.offsetBytes.toNat len.toNat with
                    | .error k => .error k
                    | .ok vs =>
                      match recAllValsV2
                          (fun vis v =>
                            recOwnedValidAtV2 m false
                              (m.allocations.length + 2) vis elem v)
                          [a.allocId] vs with
                      | .ok _ => .ok ()
                      | .error k => .error k
  | fuel + 1, .ref .mut pt, .ptr p =>
    ptrValidInMemFromV2 m true [] pt p
  | fuel + 1, .ref .mut .str, .slicePtr p len =>
    match sliceFromRawPartsCheck m true 1 0 p len with
    | .ok _ => .ok ()
    | .error k => .error k
  | fuel + 1, .ref .mut (.slice elem), .slicePtr p len =>
    sliceValidInMemFromV2 m true [] elem p len
  | fuel + 1, .struct_ _ fs, .tuple vs =>
    checkAllFieldsWith (sharedRefValValidInMem m fuel) fs vs
  | fuel + 1, .adtEnum _ vs, .adtVal i pv =>
    match getElem? vs i with
    | some vt => sharedRefValValidInMem m fuel vt pv
    | none => .error .undefined
  | fuel + 1, .array elem _, .array vs =>
    checkAllValsWith (sharedRefValValidInMem m fuel elem) vs
  | _ + 1, _, _ => .ok ()

/-- Validate a thin `.shared` or `.mut` reference `p` to an
`isSharedRefStructOrEnumTy` pointee `pt` against memory `m`: checks
allocation liveness, bounds, alignment, mutability (requiring `a.mutability = .mut`
when `reqMut = .mut` and `lay.size > 0`), decodes `pt`, and validates all
inner `.shared` references via `sharedRefValValidInMem`. -/
noncomputable def sharedRefPtrValidInMem (m : MemoryState)
    (reqMut : Mutability) (pt : MirTy) (p : PtrVal) :
    Except FaultKind Unit :=
  match layoutOfTyV2 pt, p.allocId with
  | some lay, some aid =>
    match findAllocation aid m.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
          !isAligned a p.offsetBytes.toNat lay.alignLog2 then
        .error .undefined
      else if Mutability.beq reqMut .mut && Nat.blt 0 lay.size &&
          !Mutability.beq a.mutability .mut then
        .error .undefined
      else
        match decodeValV2 profileV2TargetEndian pt
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
        | .ok (some dv) =>
          sharedRefValValidInMem m (m.allocations.length + 3) pt dv
        | .ok none => .error .undefined
        | .error k => .error k
  | _, _ => .error .undefined

noncomputable def refValidInMem (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (v : Val) : Except FaultKind Unit :=
  match pointee, v with
  | .str, .slicePtr p len =>
    match sliceFromRawPartsCheck m (Mutability.beq reqMut .mut) 1 0 p len with
    | .ok _ => .ok ()
    | .error k => .error k
  | .slice elem, .slicePtr p len =>
    if !isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem then
      if isSharedRefStructOrEnumTy elem && Mutability.beq reqMut .shared then
        sharedRefValValidInMem m (m.allocations.length + 4) (.ref .shared (.slice elem)) (.slicePtr p len)
      else
        .error .unsupported
    else
      match layoutOfTyV2 elem with
      | none => .error .unsupported
      | some lay =>
        let isMut := Mutability.beq reqMut .mut
        match elem with
        | .int _ _ =>
          match sliceFromRawPartsCheck m isMut lay.size lay.alignLog2
              p len with
          | .error k => .error k
          | .ok _ => .ok ()
        | _ =>
          if Nat.blt 0 len.toNat && !isInhabitedV2Ty elem then
            .error .undefined
          else
            match sliceRefRawCheck m isMut lay.size lay.alignLog2 p len with
            | .error k => .error k
            | .ok optAlloc =>
              if Nat.beq len.toNat 0 || Nat.beq lay.size 0 then
                .ok ()
              else
                match optAlloc with
                | none => .error .undefined
                | some a =>
                  if tyContainsUnsafeCellOrAtomic elem then
                    match elem with
                    | .unsafeCell _ | .atomic _ => .ok ()
                    | _ =>
                      refChunksValidWith
                        (refPointeeBytesValidV2 m isMut [a.allocId] elem)
                        lay.size len.toNat
                        ((a.bytes.drop p.offsetBytes.toNat).take
                          (len.toNat * lay.size))
                  else
                    match validateSliceElemsV2 elem a.bytes lay.size
                        p.offsetBytes.toNat len.toNat with
                    | .error k => .error k
                    | .ok () =>
                      if !tyHasHeapHandleV2 elem then
                        .ok ()
                      else
                        match decodeElemsV2 elem a.bytes lay.size
                            p.offsetBytes.toNat len.toNat with
                        | .error k => .error k
                        | .ok vs =>
                          match recAllValsV2
                              (fun vis v =>
                                recOwnedValidAtV2 m isMut
                                  (m.allocations.length + 2) vis elem v)
                              [a.allocId] vs with
                          | .ok _ => .ok ()
                          | .error k => .error k
  | .str, _ => .error .unsupported
  -- Baseline vtable-independent validity for `&dyn Trait` / `&mut dyn Trait`:
  -- requires non-null (for `allocId = none`) or a live in-bounds allocation
  -- (for `allocId = some aid`). Full vtable, trait-id, size/alignment,
  -- mutability, and concrete pointee decoding checks are enforced by
  -- `refValidInMemWithVTables`.
  | .dynTrait _, .dynPtr p _ =>
    match p.allocId with
    | none =>
      if Nat.beq p.offsetBytes.toNat 0 then .error .undefined else .ok ()
    | some aid =>
      match findAllocation aid m.allocations with
      | none => .error .undefined
      | some a =>
        if !a.live || !isInBounds a p.offsetBytes.toNat 0 then
          .error .undefined
        else
          .ok ()
  | .fmtFormatter, .ptr p =>
    if !Mutability.beq reqMut .mut then
      .error .unsupported
    else
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat 1 ||
              !Mutability.beq a.mutability .mut then
            .error .undefined
          else
            .ok ()
  | .fmtFormatter, _ => .error .unsupported
  | .ref .shared (.int w s), .ptr p =>
    if !Mutability.beq reqMut .shared then
      .error .unsupported
    else
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat 8 ||
              !isAligned a p.offsetBytes.toNat 3 then
            .error .undefined
          else
            let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take 8
            match decodeValV2 profileV2TargetEndian
                (.ref .shared (.int w s)) sliceBytes with
            | .ok (some (.ptr innerP)) =>
              sharedIntRefValidInMem m w s innerP
            | .ok (some _) => .error .unsupported
            | .ok none => .error .undefined
            | .error k => .error k
  -- An intra-body `&&str` or `& &mut str`: the outer shared thin reference
  -- points at a live, aligned, 16-byte slot holding a wide `str` reference
  -- that is valid at its own mutability (`sliceFromRawPartsCheck`).
  | .ref innerMut .str, .ptr p =>
    if !Mutability.beq reqMut .shared then
      .error .unsupported
    else
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat 16 ||
              !isAligned a p.offsetBytes.toNat 3 then
            .error .undefined
          else
            let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take 16
            match decodeValV2 profileV2TargetEndian (.ref innerMut .str)
                sliceBytes with
            | .ok (some (.slicePtr innerP len)) =>
              match sliceFromRawPartsCheck m (Mutability.beq innerMut .mut) 1 0 innerP len with
              | .ok _ => .ok ()
              | .error k => .error k
            | .ok (some _) => .error .unsupported
            | .ok none => .error .undefined
            | .error k => .error k
  -- An intra-body `&&[T]` or `& &mut [T]`: the outer shared thin reference
  -- points at a live, aligned, 16-byte slot holding a wide slice reference
  -- that is valid at its own mutability (`sliceValidInMemFromV2`).
  | .ref innerMut (.slice elem), .ptr p =>
    if !Mutability.beq reqMut .shared ||
        (!isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem &&
          !isSharedRefStructOrEnumTy elem) then
      .error .unsupported
    else
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat 16 ||
              !isAligned a p.offsetBytes.toNat 3 then
            .error .undefined
          else
            let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take 16
            match decodeValV2 profileV2TargetEndian (.ref innerMut (.slice elem))
                sliceBytes with
            | .ok (some (.slicePtr innerP len)) =>
              sliceValidInMemFromV2 m (Mutability.beq innerMut .mut) [aid]
                elem innerP len
            | .ok (some _) => .error .unsupported
            | .ok none => .error .undefined
            | .error k => .error k
  -- An intra-body `&&T` or `& &mut T` (`isNestedRefInnerPointeeV2`): the
  -- outer reference must point at a live, aligned, pointer-sized slot holding
  -- a reference to `innerPt` that is valid at its own mutability.
  | .ref innerMut innerPt, .ptr p =>
    if !Mutability.beq reqMut .shared ||
        !isNestedRefInnerPointeeV2 innerPt then
      .error .unsupported
    else
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat 8 ||
              !isAligned a p.offsetBytes.toNat 3 then
            .error .undefined
          else
            let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take 8
            match decodeValV2 profileV2TargetEndian (.ref innerMut innerPt)
                sliceBytes with
            | .ok (some (.ptr innerP)) =>
              ptrValidInMemFromV2 m (Mutability.beq innerMut .mut) [aid]
                innerPt innerP
            | .ok (some _) => .error .unsupported
            | .ok none => .error .undefined
            | .error k => .error k
  | _, .ptr p =>
    if !isSupportedV2PointeeTy pointee && !isOwnedDataTyV2 pointee then
      if isSharedRefStructOrEnumTy pointee || isMutRefOnlyStructTyV2 pointee then
        sharedRefPtrValidInMem m reqMut pointee p
      else
        .error .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some lay =>
        match p.allocId with
        | none =>
          if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size then
            .error .undefined
          else if !Nat.beq
              (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then
            .error .undefined
          else if tyContainsUnsafeCellOrAtomic pointee then
            refPointeeBytesValidV2 m (Mutability.beq reqMut .mut) [] pointee []
          else
            match decodeValV2 profileV2TargetEndian pointee [] with
            | .ok (some decVal) =>
              ownedValidInMem m (Mutability.beq reqMut .mut) pointee decVal
            | .ok none => .error .undefined
            | .error k => .error k
        | some aid =>
          match findAllocation aid m.allocations with
          | none => .error .undefined
          | some a =>
            if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
                !isAligned a p.offsetBytes.toNat lay.alignLog2 then
              .error .undefined
            else if Mutability.beq reqMut .mut && Nat.blt 0 lay.size &&
                !Mutability.beq a.mutability .mut then
              .error .undefined
            else
              let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take lay.size
              if tyContainsUnsafeCellOrAtomic pointee then
                refPointeeBytesValidV2 m (Mutability.beq reqMut .mut) [aid]
                  pointee sliceBytes
              else
                match decodeValV2 profileV2TargetEndian pointee sliceBytes with
                | .ok (some decVal) =>
                  recOwnedValidFromV2 m (Mutability.beq reqMut .mut) [aid] pointee decVal
                | .ok none => .error .undefined
                | .error k => .error k
  | _, _ => .error .unsupported

/-- Validate `v` as a Profile v2 reference of mutability `reqMut` and pointee
type `pointee` against memory `m` and program vtable descriptors `vtables`.
For non-`.dynTrait` pointees this delegates directly to `refValidInMem`; for
`.dynTrait traitId`, it requires `v = .dynPtr p vtId` naming a coherent
`vtables[vtId]` matching `traitId` and validates `p` at `vt.concreteTy`. -/
noncomputable def refValidInMemWithVTables (vtables : List VTableDesc)
    (m : MemoryState) (reqMut : Mutability) (pointee : MirTy) (v : Val) :
    Except FaultKind Unit :=
  match pointee with
  | .dynTrait traitId =>
    match v with
    | .dynPtr p vtId =>
      match getElem? vtables vtId with
      | none => .error .undefined
      | some vt =>
        if !Nat.beq vt.traitId traitId || !isDynV2ConcreteTyCore vt.concreteTy then
          .error .undefined
        else
          match layoutOfTyV2 vt.concreteTy with
          | none => .error .undefined
          | some lay =>
            if !Nat.beq lay.size vt.size || !Nat.beq lay.alignLog2 vt.alignLog2 then
              .error .undefined
            else
              refValidInMem m reqMut vt.concreteTy (.ptr p)
    | _ => .error .unsupported
  | _ => refValidInMem m reqMut pointee v

/-- Unwrap any leading `MirTy.unsafeCell` transparent wrappers. Reduces
definitionally (`rfl`) to `ty` for every non-`.unsafeCell` constructor. -/
noncomputable def stripUnsafeCell : MirTy → MirTy
  | .unsafeCell inner => stripUnsafeCell inner
  | ty => ty

mutual
  /-- Vtable-aware reference validation (`refsValidInMemWithVTables`). -/
  noncomputable def refsValidInMemWithVTables (vtables : List VTableDesc)
      (m : MemoryState) : MirTy → Val → Bool
    | .ref reqMut pt, v =>
      match refValidInMemWithVTables vtables m reqMut pt v with
      | .ok () => true
      | .error _ => false
    | .rawPtr _ (.dynTrait traitId), .dynPtr _ vtId =>
      match getElem? vtables vtId with
      | some vt => Nat.beq vt.traitId traitId
      | none => false
    | .rawPtr _ (.dynTrait _), _ => false
    | .dynMetadata traitId, .dynMeta vtId =>
      match getElem? vtables vtId with
      | some vt => Nat.beq vt.traitId traitId
      | none => false
    | .dynMetadata _, _ => false
    | .option inner, .optionVal (some innerV) =>
      refsValidInMemWithVTables vtables m inner innerV
    | .option _, .optionVal none => true
    | .vec elem, .vec bufPtr cap len =>
      match ownedValidInMem m true (.vec elem) (.vec bufPtr cap len) with
      | .ok () => true
      | .error _ => false
    | .box pt, .boxPtr boxP optLen =>
      match ownedValidInMem m true (.box pt) (.boxPtr boxP optLen) with
      | .ok () => true
      | .error _ => false
    | .tuple ts, .tuple vs => refsValidInMemListWithVTables vtables m ts vs
    | .array elem n, v =>
      if tyHasHeapHandleV2 elem then
        match ownedValidInMem m true (.array elem n) v with
        | .ok () => true
        | .error _ => false
      else
        match v with
        | .array vs => refsValidInMemArrayWithVTables vtables m elem vs
        | _ => true
    | .struct_ _ ts, .tuple vs => refsValidInMemListWithVTables vtables m ts vs
    | .recAdt id defn, v =>
      match ownedValidInMem m true (.recAdt id defn) v with
      | .ok () => true
      | .error _ => false
    | .adtEnum l vs, v =>
      if isRefEnumTyV2 (.adtEnum l vs) then
        match v with
        | .adtVal i (.tuple pvs) =>
          match getElem? vs i with
          | some (.struct_ _ fs) => refsValidInMemListWithVTables vtables m fs pvs
          | _ => false
        | _ => false
      else
        match ownedValidInMem m true (.adtEnum l vs) v with
        | .ok () => true
        | .error _ => false
    | .unsafeCell inner, v =>
      match stripUnsafeCell inner, v with
      | .ref reqMut pt, v =>
        match refValidInMemWithVTables vtables m reqMut pt v with
        | .ok () => true
        | .error _ => false
      | .rawPtr _ (.dynTrait traitId), .dynPtr _ vtId =>
        match getElem? vtables vtId with
        | some vt => Nat.beq vt.traitId traitId
        | none => false
      | .rawPtr _ (.dynTrait _), _ => false
      | .dynMetadata traitId, .dynMeta vtId =>
        match getElem? vtables vtId with
        | some vt => Nat.beq vt.traitId traitId
        | none => false
      | .dynMetadata _, _ => false
      | .option inner', .optionVal (some innerV) =>
        refsValidInMemWithVTables vtables m inner' innerV
      | .option _, .optionVal none => true
      | .vec elem, .vec bufPtr cap len =>
        match ownedValidInMem m true (.vec elem) (.vec bufPtr cap len) with
        | .ok () => true
        | .error _ => false
      | .box pt, .boxPtr boxP optLen =>
        match ownedValidInMem m true (.box pt) (.boxPtr boxP optLen) with
        | .ok () => true
        | .error _ => false
      | .tuple ts, .tuple vs => refsValidInMemListWithVTables vtables m ts vs
      | .array elem n, v =>
        if tyHasHeapHandleV2 elem then
          match ownedValidInMem m true (.array elem n) v with
          | .ok () => true
          | .error _ => false
        else
          match v with
          | .array vs => refsValidInMemArrayWithVTables vtables m elem vs
          | _ => true
      | .struct_ _ ts, .tuple vs => refsValidInMemListWithVTables vtables m ts vs
      | .recAdt id defn, v =>
        match ownedValidInMem m true (.recAdt id defn) v with
        | .ok () => true
        | .error _ => false
      | .adtEnum l vs, v =>
        if isRefEnumTyV2 (.adtEnum l vs) then
          match v with
          | .adtVal i (.tuple pvs) =>
            match getElem? vs i with
            | some (.struct_ _ fs) => refsValidInMemListWithVTables vtables m fs pvs
            | _ => false
          | _ => false
        else
          match ownedValidInMem m true (.adtEnum l vs) v with
          | .ok () => true
          | .error _ => false
      | _, _ => true
    | _, _ => true

  noncomputable def refsValidInMemListWithVTables (vtables : List VTableDesc)
      (m : MemoryState) : List MirTy → List Val → Bool
    | [], [] => true
    | t :: ts, v :: vs =>
      refsValidInMemWithVTables vtables m t v &&
        refsValidInMemListWithVTables vtables m ts vs
    | _, _ => false

  noncomputable def refsValidInMemArrayWithVTables (vtables : List VTableDesc)
      (m : MemoryState) (elem : MirTy) : List Val → Bool
    | [] => true
    | v :: vs =>
      refsValidInMemWithVTables vtables m elem v &&
        refsValidInMemArrayWithVTables vtables m elem vs
end

mutual
  /-- Validate all references and owned heap handles inside `v` (including
  `Option` and tuple components) against `m`. Raw pointers `.rawPtr` are not
  constrained by reference validity.

  Validity is checked per field and never through a pointer indirection
  (`src/behavior-considered-undefined.md:186-187,176-178`,
  `rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`):

  > "* A `struct`, tuple, and array requires all fields/elements to be valid
  >   at their respective type."

  > "* An integer (`i*`/`u*`), floating point value (`f*`), or raw pointer
  >   must be initialized, i.e., must not be obtained from uninitialized
  >   memory."

  The pointee of a raw pointer has no validity requirement, and initialization
  of the raw pointer itself is enforced by `checkValV2` and `decodeValV2`.
  Profile v2 pointees contain no references (`isSupportedV2LocalTy`), so the
  recursion stops at the first reference, owned heap handle, or
  self-recursive struct, whose owned data `ownedValidInMem` checks whole. -/
  noncomputable def refsValidInMem (m : MemoryState) : MirTy → Val → Bool
    | .ref reqMut pt, v =>
      match refValidInMem m reqMut pt v with
      | .ok () => true
      | .error _ => false
    | .option inner, .optionVal (some innerV) => refsValidInMem m inner innerV
    | .option _, .optionVal none => true
    | .vec elem, .vec bufPtr cap len =>
      match ownedValidInMem m true (.vec elem) (.vec bufPtr cap len) with
      | .ok () => true
      | .error _ => false
    | .box pt, .boxPtr boxP optLen =>
      match ownedValidInMem m true (.box pt) (.boxPtr boxP optLen) with
      | .ok () => true
      | .error _ => false
    | .tuple ts, .tuple vs => refsValidInMemList m ts vs
    -- An array whose elements own heap buffers is checked as owned data, and
    -- any other array element by element.
    | .array elem n, v =>
      if tyHasHeapHandleV2 elem then
        match ownedValidInMem m true (.array elem n) v with
        | .ok () => true
        | .error _ => false
      else
        match v with
        | .array vs => refsValidInMemArray m elem vs
        | _ => true
    | .struct_ _ ts, .tuple vs => refsValidInMemList m ts vs
    | .recAdt id defn, v =>
      match ownedValidInMem m true (.recAdt id defn) v with
      | .ok () => true
      | .error _ => false
    -- A payload enum with reference fields (`isRefEnumTyV2`) is valid when
    -- its active variant's payload is; any other payload enum is owned data
    -- (`isOwnedDataTyV2`), checked whole.
    | .adtEnum l vs, v =>
      if isRefEnumTyV2 (.adtEnum l vs) then
        match v with
        | .adtVal i (.tuple pvs) =>
          match getElem? vs i with
          | some (.struct_ _ fs) => refsValidInMemList m fs pvs
          | _ => false
        | _ => false
      else
        match ownedValidInMem m true (.adtEnum l vs) v with
        | .ok () => true
        | .error _ => false
    | .unsafeCell inner, v =>
      match stripUnsafeCell inner, v with
      | .ref reqMut pt, v =>
        match refValidInMem m reqMut pt v with
        | .ok () => true
        | .error _ => false
      | .option inner', .optionVal (some innerV) => refsValidInMem m inner' innerV
      | .option _, .optionVal none => true
      | .vec elem, .vec bufPtr cap len =>
        match ownedValidInMem m true (.vec elem) (.vec bufPtr cap len) with
        | .ok () => true
        | .error _ => false
      | .box pt, .boxPtr boxP optLen =>
        match ownedValidInMem m true (.box pt) (.boxPtr boxP optLen) with
        | .ok () => true
        | .error _ => false
      | .tuple ts, .tuple vs => refsValidInMemList m ts vs
      | .array elem n, v =>
        if tyHasHeapHandleV2 elem then
          match ownedValidInMem m true (.array elem n) v with
          | .ok () => true
          | .error _ => false
        else
          match v with
          | .array vs => refsValidInMemArray m elem vs
          | _ => true
      | .struct_ _ ts, .tuple vs => refsValidInMemList m ts vs
      | .recAdt id defn, v =>
        match ownedValidInMem m true (.recAdt id defn) v with
        | .ok () => true
        | .error _ => false
      | .adtEnum l vs, v =>
        if isRefEnumTyV2 (.adtEnum l vs) then
          match v with
          | .adtVal i (.tuple pvs) =>
            match getElem? vs i with
            | some (.struct_ _ fs) => refsValidInMemList m fs pvs
            | _ => false
          | _ => false
        else
          match ownedValidInMem m true (.adtEnum l vs) v with
          | .ok () => true
          | .error _ => false
      | _, _ => true
    | _, _ => true

  noncomputable def refsValidInMemList (m : MemoryState) :
      List MirTy → List Val → Bool
    | [], [] => true
    | t :: ts, v :: vs => refsValidInMem m t v && refsValidInMemList m ts vs
    | _, _ => false

  noncomputable def refsValidInMemArray (m : MemoryState) (elem : MirTy) :
      List Val → Bool
    | [] => true
    | v :: vs => refsValidInMem m elem v && refsValidInMemArray m elem vs

end

mutual
  /-- Extract provenance-backed `(isMut, allocId, offset, byteSize)` access
  spans for every reference component inside `(ty, v)`, and the mutable span of
  the heap buffer of every top-level owned `Vec` or `Box` component
  (`ownedBufAccessSpans`). Heap buffers strictly nested inside owned values or
  reachable through reference arguments are collected separately from
  `MemoryState` by `nestedOwnedAccessSpans` and combined by `valueAccessSpans`;
  `ownedTreeOkV2` in `ValidEntryArgsV2` additionally enforces the
  allocation-level unique-ownership forest invariant (including zero-capacity
  and zero-sized handles that carry provenance). -/
  noncomputable def refAccessSpans :
      MirTy → Val → List (Bool × AllocId × Nat × Nat)
    | .ref reqMut (.slice elem), .slicePtr p len =>
      match layoutOfTyV2 elem, p.allocId with
      | some lay, some aid =>
        [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat,
          len.toNat * lay.size)]
      | _, _ => []
    | .ref reqMut .str, .slicePtr p len =>
      match p.allocId with
      | some aid =>
        [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat, len.toNat)]
      | none => []
    | .ref .mut .fmtFormatter, .ptr p =>
      match p.allocId with
      | some aid => [(true, aid, p.offsetBytes.toNat, 1)]
      | none => []
    | .ref reqMut pt, .ptr p =>
      match layoutOfTyV2 pt, p.allocId with
      | some lay, some aid => [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat, lay.size)]
      | _, _ => []
    | .option inner, .optionVal (some innerV) => refAccessSpans inner innerV
    | .option _, .optionVal none => []
    | .tuple ts, .tuple vs => refAccessSpansList ts vs
    | .array elem _, .array vs => refAccessSpansArray elem vs
    | .struct_ _ ts, .tuple vs => refAccessSpansList ts vs
    | .adtEnum _ vs, .adtVal i p =>
      match getElem? vs i with
      | some t => refAccessSpans t p
      | none => []
    | .unsafeCell inner, v =>
      match stripUnsafeCell inner, v with
      | .ref reqMut (.slice elem), .slicePtr p len =>
        match layoutOfTyV2 elem, p.allocId with
        | some lay, some aid =>
          [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat,
            len.toNat * lay.size)]
        | _, _ => []
      | .ref reqMut .str, .slicePtr p len =>
        match p.allocId with
        | some aid =>
          [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat, len.toNat)]
        | none => []
      | .ref .mut .fmtFormatter, .ptr p =>
        match p.allocId with
        | some aid => [(true, aid, p.offsetBytes.toNat, 1)]
        | none => []
      | .ref reqMut pt, .ptr p =>
        match layoutOfTyV2 pt, p.allocId with
        | some lay, some aid =>
          [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat, lay.size)]
        | _, _ => []
      | .option inner', .optionVal (some innerV) => refAccessSpans inner' innerV
      | .option _, .optionVal none => []
      | .tuple ts, .tuple vs => refAccessSpansList ts vs
      | .array elem _, .array vs => refAccessSpansArray elem vs
      | .struct_ _ ts, .tuple vs => refAccessSpansList ts vs
      | .adtEnum _ vs, .adtVal i p =>
        match getElem? vs i with
        | some t => refAccessSpans t p
        | none => []
      | ty', v => ownedHandleAccessSpans ty' v
    | ty, v => ownedHandleAccessSpans ty v

  noncomputable def refAccessSpansList :
      List MirTy → List Val → List (Bool × AllocId × Nat × Nat)
    | [], [] => []
    | t :: ts, v :: vs => refAccessSpans t v ++ refAccessSpansList ts vs
    | _, _ => []

  noncomputable def refAccessSpansArray (elem : MirTy) :
      List Val → List (Bool × AllocId × Nat × Nat)
    | [] => []
    | v :: vs => refAccessSpans elem v ++ refAccessSpansArray elem vs

end

/-- Emit nested owned-buffer spans for a handle `(p, cap, len)` of closed
element type `elem` reachable with mutability `isMut`: include
`(isMut, aid, off, cap * size)` only when already inside an outer heap buffer
or behind a reference (`inHeap = true`, avoiding duplicating top-level spans
from `refAccessSpans`), and walk the first `len` elements in `m` when `elem`
may own further heap handles. -/
noncomputable def nestedOwnedEnterBufSpansV2 (m : MemoryState)
    (heapRec : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat))
    (inHeap isMut : Bool) (elem : MirTy) (p : PtrVal) (cap len : UInt64) :
    List (Bool × AllocId × Nat × Nat) :=
  let own := if inHeap then ownedBufAccessSpansWithMut isMut elem p cap else []
  if !tyHasHeapHandleV2 elem then
    own
  else
    match heapElemsOfV2 m elem p len.toNat with
    | .error _ => own
    | .ok vs => own ++ collectValSpansV2 (heapRec isMut elem) vs

/-- Collect owned heap-buffer spans reachable through a reference
`.ref reqMut pt` with runtime value `v`, narrowing mutability to
`isMut && Mutability.beq reqMut .mut`. -/
noncomputable def nestedOwnedRefSpansV2 (m : MemoryState)
    (heapRec : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat))
    (isMut : Bool) (reqMut : Mutability) (pt : MirTy) (v : Val) :
    List (Bool × AllocId × Nat × Nat) :=
  match pt, v with
  | .slice elem, .slicePtr p len =>
    if !tyHasHeapHandleV2 elem || Nat.beq len.toNat 0 then
      []
    else
      match layoutOfTyV2 elem, p.allocId with
      | some lay, some aid =>
        if Nat.beq lay.size 0 then
          []
        else
          match findAllocation aid m.allocations with
          | none => []
          | some a =>
            match decodeElemsV2 elem a.bytes lay.size
                p.offsetBytes.toNat len.toNat with
            | .error _ => []
            | .ok vs =>
              let refMut := isMut && Mutability.beq reqMut .mut
              collectValSpansV2 (heapRec refMut elem) vs
      | _, _ => []
  | pt, .ptr p =>
    if !tyHasHeapHandleV2 pt then
      []
    else
      match layoutOfTyV2 pt, p.allocId with
      | some lay, some aid =>
        match findAllocation aid m.allocations with
        | none => []
        | some a =>
          let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take lay.size
          match decodeValV2 profileV2TargetEndian pt sliceBytes with
          | .ok (some decVal) =>
            let refMut := isMut && Mutability.beq reqMut .mut
            heapRec refMut pt decVal
          | _ => []
      | _, _ => []
  | _, _ => []

mutual
  /-- Walk one level of `(ty, v)` to collect strictly nested owned heap-buffer
  spans stored in `m`, as well as owned heap-buffer spans reachable through
  references (`&T`, `&mut T`, `&[T]`, `&mut [T]`) with mutability narrowed by
  the reference's mutability (`isMut && Mutability.beq reqMut .mut`).
  `ownedTreeOkV2` in `ValidEntryArgsV2` additionally enforces the
  allocation-level unique-ownership forest invariant (including zero-capacity
  and zero-sized handles that carry provenance). -/
  noncomputable def nestedOwnedWalkSpansV2 (m : MemoryState)
      (heapRec : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat))
      (inHeap isMut : Bool) (self : Option (Nat × MirTy)) :
      MirTy → Val → List (Bool × AllocId × Nat × Nat)
    | .recAdt j defn, v =>
      nestedOwnedWalkSpansV2 m heapRec inHeap isMut (some (j, defn)) defn v
    | .vec e, .vec p cap len =>
      match recResolveV2 self e with
      | none => []
      | some e' =>
        nestedOwnedEnterBufSpansV2 m heapRec inHeap isMut e' p cap len
    | .box (.slice e), .boxPtr p (some len) =>
      match recResolveV2 self e with
      | none => []
      | some e' =>
        nestedOwnedEnterBufSpansV2 m heapRec inHeap isMut e' p len len
    | .box pt, .boxPtr p none =>
      match recResolveV2 self pt with
      | none => []
      | some pt' =>
        if isUnsizedTy pt' then []
        else nestedOwnedEnterBufSpansV2 m heapRec inHeap isMut pt' p 1 1
    | .ref reqMut pt, v =>
      nestedOwnedRefSpansV2 m heapRec isMut reqMut pt v
    | .struct_ _ fs, .tuple vs | .tuple fs, .tuple vs =>
      nestedOwnedWalkSpansListV2 m heapRec inHeap isMut self fs vs
    | .option inner, .optionVal (some v) =>
      nestedOwnedWalkSpansV2 m heapRec inHeap isMut self inner v
    | .array elem _, .array vs =>
      collectValSpansV2
        (fun v => nestedOwnedWalkSpansV2 m heapRec inHeap isMut self elem v) vs
    | .adtEnum _ vs, .adtVal i p =>
      nestedOwnedWalkSpansNthV2 m heapRec inHeap isMut self p i vs
    | _, _ => []

  noncomputable def nestedOwnedWalkSpansListV2 (m : MemoryState)
      (heapRec : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat))
      (inHeap isMut : Bool) (self : Option (Nat × MirTy)) :
      List MirTy → List Val → List (Bool × AllocId × Nat × Nat)
    | [], [] => []
    | t :: ts, v :: vs =>
      nestedOwnedWalkSpansV2 m heapRec inHeap isMut self t v ++
        nestedOwnedWalkSpansListV2 m heapRec inHeap isMut self ts vs
    | _, _ => []

  /-- `nestedOwnedWalkSpansV2` of payload `p` at variant `i` of `vs`. -/
  noncomputable def nestedOwnedWalkSpansNthV2 (m : MemoryState)
      (heapRec : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat))
      (inHeap isMut : Bool) (self : Option (Nat × MirTy)) (p : Val) :
      Nat → List MirTy → List (Bool × AllocId × Nat × Nat)
    | _, [] => []
    | 0, t :: _ => nestedOwnedWalkSpansV2 m heapRec inHeap isMut self t p
    | i + 1, _ :: ts =>
      nestedOwnedWalkSpansNthV2 m heapRec inHeap isMut self p i ts
end

/-- Fuelled nested owned-buffer span walk (`inHeap = false`, `isMut = true` at
top level; `inHeap = true` inside decoded heap buffers or behind references). -/
noncomputable def nestedOwnedSpansAtV2 (m : MemoryState) :
    Nat → Bool → Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, inHeap, isMut, ty, v =>
    nestedOwnedWalkSpansV2 m (nestedOwnedSpansAtV2 m fuel true) inHeap isMut
      none ty v

/-- Strictly nested and reference-reachable owned-buffer spans from `(ty, v)`
in `m`, short-circuiting to `[]` whenever `ty` cannot reach any owned heap
buffer stored in memory (`tyHasNestedHeapHandleV2 ty = false`). -/
noncomputable def nestedOwnedAccessSpans (m : MemoryState) (ty : MirTy)
    (v : Val) : List (Bool × AllocId × Nat × Nat) :=
  if !tyHasNestedHeapHandleV2 ty then
    []
  else
    nestedOwnedSpansAtV2 m (m.allocations.length + 2) false true ty v

/-- Elementwise `nestedOwnedAccessSpans`. -/
noncomputable def nestedOwnedAccessSpansList (m : MemoryState) :
    List MirTy → List Val → List (Bool × AllocId × Nat × Nat)
  | [], [] => []
  | t :: ts, v :: vs =>
    nestedOwnedAccessSpans m t v ++ nestedOwnedAccessSpansList m ts vs
  | _, _ => []

/-- All reference and owned heap-buffer spans (top-level and nested in `m`) of
`(ty, v)`, reducing definitionally to `refAccessSpans ty v` whenever
`tyHasNestedHeapHandleV2 ty = false`. -/
noncomputable def valueAccessSpans (m : MemoryState) (ty : MirTy) (v : Val) :
    List (Bool × AllocId × Nat × Nat) :=
  if !tyHasNestedHeapHandleV2 ty then
    refAccessSpans ty v
  else
    nestedOwnedAccessSpans m ty v ++ refAccessSpans ty v

/-- List form of `valueAccessSpans`, reducing definitionally to
`refAccessSpansList tys vs` whenever `tyListHasNestedHeapHandleV2 tys = false`.
-/
noncomputable def valueAccessSpansList (m : MemoryState) (tys : List MirTy)
    (vs : List Val) : List (Bool × AllocId × Nat × Nat) :=
  if !tyListHasNestedHeapHandleV2 tys then
    refAccessSpansList tys vs
  else
    nestedOwnedAccessSpansList m tys vs ++ refAccessSpansList tys vs

mutual
  /-- Vtable-aware reference access spans, classifying `&dyn`/`&mut dyn` via
  `retagPermOfRefV2`: `.unique` emits exclusive spans
  `(true, aid, off, vt.size)` and `.sharedReadWrite`/`.frozen` emit shared
  spans `(false, aid, off, vt.size)` under Profile v2's span-disjointness
  model (permitting shared-shared aliasing while rejecting overlap with
  exclusive `&mut` spans). -/
  noncomputable def refAccessSpansWithVTables (vtables : List VTableDesc) :
      MirTy → Val → List (Bool × AllocId × Nat × Nat)
    | .ref reqMut (.dynTrait traitId), .dynPtr p vtId =>
      match getElem? vtables vtId, p.allocId with
      | some vt, some aid =>
        if Nat.beq vt.traitId traitId then
          match retagPermOfRefV2 reqMut (.dynTrait traitId) with
          | .unique => [(true, aid, p.offsetBytes.toNat, vt.size)]
          | .sharedReadWrite | .frozen =>
            [(false, aid, p.offsetBytes.toNat, vt.size)]
        else
          []
      | _, _ => []
    | .option inner, .optionVal (some innerV) =>
      refAccessSpansWithVTables vtables inner innerV
    | .option _, .optionVal none => []
    | .tuple ts, .tuple vs => refAccessSpansListWithVTables vtables ts vs
    | .array elem _, .array vs => refAccessSpansArrayWithVTables vtables elem vs
    | .struct_ _ ts, .tuple vs => refAccessSpansListWithVTables vtables ts vs
    | .adtEnum _ vs, .adtVal i p =>
      match getElem? vs i with
      | some t => refAccessSpansWithVTables vtables t p
      | none => []
    | .unsafeCell inner, v =>
      match stripUnsafeCell inner, v with
      | .ref reqMut (.dynTrait traitId), .dynPtr p vtId =>
        match getElem? vtables vtId, p.allocId with
        | some vt, some aid =>
          if Nat.beq vt.traitId traitId then
            match retagPermOfRefV2 reqMut (.dynTrait traitId) with
            | .unique => [(true, aid, p.offsetBytes.toNat, vt.size)]
            | .sharedReadWrite | .frozen =>
              [(false, aid, p.offsetBytes.toNat, vt.size)]
          else
            []
        | _, _ => []
      | .option inner', .optionVal (some innerV) =>
        refAccessSpansWithVTables vtables inner' innerV
      | .option _, .optionVal none => []
      | .tuple ts, .tuple vs => refAccessSpansListWithVTables vtables ts vs
      | .array elem _, .array vs => refAccessSpansArrayWithVTables vtables elem vs
      | .struct_ _ ts, .tuple vs => refAccessSpansListWithVTables vtables ts vs
      | .adtEnum _ vs, .adtVal i p =>
        match getElem? vs i with
        | some t => refAccessSpansWithVTables vtables t p
        | none => []
      | ty', v => refAccessSpans ty' v
    | ty, v => refAccessSpans ty v

  noncomputable def refAccessSpansListWithVTables (vtables : List VTableDesc) :
      List MirTy → List Val → List (Bool × AllocId × Nat × Nat)
    | [], [] => []
    | t :: ts, v :: vs =>
      refAccessSpansWithVTables vtables t v ++
        refAccessSpansListWithVTables vtables ts vs
    | _, _ => []

  noncomputable def refAccessSpansArrayWithVTables (vtables : List VTableDesc)
      (elem : MirTy) : List Val → List (Bool × AllocId × Nat × Nat)
    | [] => []
    | v :: vs =>
      refAccessSpansWithVTables vtables elem v ++
        refAccessSpansArrayWithVTables vtables elem vs
end

mutual
  /-- Collect owned heap-buffer spans reachable through `.dynTrait` pointees
  whose concrete underlying type owns `Vec`/`Box` handles. -/
  noncomputable def nestedOwnedRefDynSpansV2 (vtables : List VTableDesc)
      (m : MemoryState) : MirTy → Val → List (Bool × AllocId × Nat × Nat)
    | .ref reqMut (.dynTrait traitId), .dynPtr p vtId =>
      match getElem? vtables vtId, p.allocId with
      | some vt, some aid =>
        if Nat.beq vt.traitId traitId && tyHasHeapHandleV2 vt.concreteTy then
          match findAllocation aid m.allocations with
          | none => []
          | some a =>
            let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take vt.size
            match decodeValV2 profileV2TargetEndian vt.concreteTy sliceBytes with
            | .ok (some decVal) =>
              let isExcl : Bool :=
                match retagPermOfRefV2 reqMut (.dynTrait traitId) with
                | .unique => true
                | .sharedReadWrite | .frozen => false
              nestedOwnedSpansAtV2 m (m.allocations.length + 2) true
                isExcl vt.concreteTy decVal
            | _ => []
        else
          []
      | _, _ => []
    | .option inner, .optionVal (some innerV) =>
      nestedOwnedRefDynSpansV2 vtables m inner innerV
    | .tuple ts, .tuple vs | .struct_ _ ts, .tuple vs =>
      nestedOwnedRefDynSpansListV2 vtables m ts vs
    | .array elem _, .array vs =>
      nestedOwnedRefDynSpansArrayV2 vtables m elem vs
    | .adtEnum _ vs, .adtVal i p =>
      match getElem? vs i with
      | some t => nestedOwnedRefDynSpansV2 vtables m t p
      | none => []
    | _, _ => []

  noncomputable def nestedOwnedRefDynSpansListV2 (vtables : List VTableDesc)
      (m : MemoryState) : List MirTy → List Val → List (Bool × AllocId × Nat × Nat)
    | [], [] => []
    | t :: ts, v :: vs =>
      nestedOwnedRefDynSpansV2 vtables m t v ++
        nestedOwnedRefDynSpansListV2 vtables m ts vs
    | _, _ => []

  noncomputable def nestedOwnedRefDynSpansArrayV2 (vtables : List VTableDesc)
      (m : MemoryState) (elem : MirTy) :
      List Val → List (Bool × AllocId × Nat × Nat)
    | [] => []
    | v :: vs =>
      nestedOwnedRefDynSpansV2 vtables m elem v ++
        nestedOwnedRefDynSpansArrayV2 vtables m elem vs
end

/-- Vtable-aware `valueAccessSpans` reducing definitionally to
`valueAccessSpans` when `tyHasDynV2 ty = false`. -/
noncomputable def valueAccessSpansWithVTables (vtables : List VTableDesc)
    (m : MemoryState) (ty : MirTy) (v : Val) :
    List (Bool × AllocId × Nat × Nat) :=
  if !tyHasDynV2 ty then
    valueAccessSpans m ty v
  else
    nestedOwnedAccessSpans m ty v ++
      nestedOwnedRefDynSpansV2 vtables m ty v ++
      refAccessSpansWithVTables vtables ty v

/-- List form of `valueAccessSpansWithVTables`, reducing definitionally to
`valueAccessSpansList` when `tyListHasDynV2 tys = false`. -/
noncomputable def valueAccessSpansListWithVTables (vtables : List VTableDesc)
    (m : MemoryState) (tys : List MirTy) (vs : List Val) :
    List (Bool × AllocId × Nat × Nat) :=
  if !tyListHasDynV2 tys then
    valueAccessSpansList m tys vs
  else
    nestedOwnedAccessSpansList m tys vs ++
      nestedOwnedRefDynSpansListV2 vtables m tys vs ++
      refAccessSpansListWithVTables vtables tys vs

mutual
  /-- Extract all allocation ids referenced by any `.ref` inside `(ty, v)`. -/
  noncomputable def refAllocIds : MirTy → Val → List AllocId
    | .ref _ (.slice _), .slicePtr p _
    | .ref _ .str, .slicePtr p _
    | .ref _ (.dynTrait _), .dynPtr p _ =>
      match p.allocId with
      | some aid => [aid]
      | none => []
    | .ref _ _, .ptr p =>
      match p.allocId with
      | some aid => [aid]
      | none => []
    | .option inner, .optionVal (some innerV) => refAllocIds inner innerV
    | .option _, .optionVal none => []
    | .tuple ts, .tuple vs => refAllocIdsList ts vs
    | .array elem _, .array vs => refAllocIdsArray elem vs
    | .struct_ _ ts, .tuple vs => refAllocIdsList ts vs
    | .adtEnum _ vs, .adtVal i p =>
      match getElem? vs i with
      | some t => refAllocIds t p
      | none => []
    | _, _ => []

  noncomputable def refAllocIdsList : List MirTy → List Val → List AllocId
    | [], [] => []
    | t :: ts, v :: vs => refAllocIds t v ++ refAllocIdsList ts vs
    | _, _ => []

  noncomputable def refAllocIdsArray (elem : MirTy) : List Val → List AllocId
    | [] => []
    | v :: vs => refAllocIds elem v ++ refAllocIdsArray elem vs

end

mutual
  /-- Extract all allocation ids referenced by any `.ref` or `.rawPtr` inside
  `(ty, v)`. -/
  noncomputable def ptrOrRefAllocIds : MirTy → Val → List AllocId
    | .ref _ (.slice _), .slicePtr p _
    | .rawPtr _ (.slice _), .slicePtr p _
    | .rawPtr _ .str, .slicePtr p _
    | .ref _ .str, .slicePtr p _
    | .ref _ (.dynTrait _), .dynPtr p _
    | .rawPtr _ (.dynTrait _), .dynPtr p _ =>
      match p.allocId with
      | some aid => [aid]
      | none => []
    | .ref _ _, .ptr p
    | .rawPtr _ _, .ptr p =>
      match p.allocId with
      | some aid => [aid]
      | none => []
    | .option inner, .optionVal (some innerV) => ptrOrRefAllocIds inner innerV
    | .tuple ts, .tuple vs => ptrOrRefAllocIdsList ts vs
    | .array elem _, .array vs => ptrOrRefAllocIdsArray elem vs
    | .struct_ _ ts, .tuple vs => ptrOrRefAllocIdsList ts vs
    | .adtEnum _ vs, .adtVal i p =>
      match getElem? vs i with
      | some t => ptrOrRefAllocIds t p
      | none => []
    | _, _ => []

  noncomputable def ptrOrRefAllocIdsList : List MirTy → List Val → List AllocId
    | [], [] => []
    | t :: ts, v :: vs => ptrOrRefAllocIds t v ++ ptrOrRefAllocIdsList ts vs
    | _, _ => []

  noncomputable def ptrOrRefAllocIdsArray (elem : MirTy) :
      List Val → List AllocId
    | [] => []
    | v :: vs => ptrOrRefAllocIds elem v ++ ptrOrRefAllocIdsArray elem vs

end

/-- Return `true` when `aid` identifies a callee-allocated immutable `.rodata`
allocation (present in `mem` with `mutability = .shared`, absent from `cm`).
Callee stack allocations always have `mutability = .mut`. -/
noncomputable def isRodataAllocId (cm : CallerMemory) (mem : MemoryState)
    (aid : AllocId) : Bool :=
  match findAllocation aid cm.allocations with
  | some _ => false
  | none =>
    match findAllocation aid mem.allocations with
    | some a => Mutability.beq a.mutability .shared
    | none => false

/-- Check whether any allocation id in `ids` is a callee `.rodata`
allocation. -/
noncomputable def anyRodataAllocId (cm : CallerMemory) (mem : MemoryState) :
    List AllocId → Bool
  | [] => false
  | aid :: rest => isRodataAllocId cm mem aid || anyRodataAllocId cm mem rest

/-- Return `true` when any `.ref` or `.rawPtr` inside `(ty, v)` points into a
callee-allocated immutable `.rodata` allocation. -/
noncomputable def hasEscapingRodataPtr (cm : CallerMemory) (mem : MemoryState)
    (ty : MirTy) (v : Val) : Bool :=
  anyRodataAllocId cm mem (ptrOrRefAllocIds ty v)

/-- Check that every reference's provenance `allocId` belongs to `cm` (so callee
stack references can never escape past return). -/
noncomputable def refsStayInCallerMem (cm : CallerMemory) (ty : MirTy)
    (v : Val) : Bool :=
  (refAllocIds ty v).all (fun aid => (findAllocation aid cm.allocations).isSome)

noncomputable def spanDisjoint (a b : Bool × AllocId × Nat × Nat) : Bool :=
  let (m1, id1, s1, n1) := a
  let (m2, id2, s2, n2) := b
  if !(m1 || m2) || Nat.beq n1 0 || Nat.beq n2 0 || !Nat.beq id1 id2 then
    true
  else
    Nat.ble (s1 + n1) s2 || Nat.ble (s2 + n2) s1

noncomputable def spanDisjointWith (a : Bool × AllocId × Nat × Nat) :
    List (Bool × AllocId × Nat × Nat) → Bool
  | [] => true
  | b :: rest => spanDisjoint a b && spanDisjointWith a rest

/-- Check pairwise disjointness across active mutable borrow byte spans. -/
noncomputable def spansPairwiseDisjoint :
    List (Bool × AllocId × Nat × Nat) → Bool
  | [] => true
  | a :: rest => spanDisjointWith a rest && spansPairwiseDisjoint rest

/-! ## Ownership roots of entry arguments

Safe Rust's `Box` and `Vec` own their heap buffers uniquely, so the buffers
reachable from a function's arguments form a forest: no buffer is owned
twice, no handle owns the storage it lives in, and nothing else reaches the
subtree of a value held uniquely (by value or through `&mut`).
`ValidEntryArgsV2` assumes this through `ownedTreeOkV2`. -/

/-- An ownership root of an entry argument: whether it is held uniquely (by
value or through `&mut`), the allocation its reference points into (`none` for
a value held by value), and the heap buffers its owned data reaches, in walk
order (pairwise distinct; see `ownedFootprintV2`). -/
abbrev OwnedRootV2 := Bool × Option AllocId × List AllocId

/-- The heap buffers that `v : ty` owns, as the recursive validity walk
`recOwnedValidAtV2` enters them (mutable when `isMut`), after the buffers
`vis`; `none` when the walk faults, including when it reaches a buffer
twice. -/
noncomputable def ownedFootprintV2 (m : MemoryState) (isMut : Bool)
    (vis : List AllocId) (ty : MirTy) (v : Val) : Option (List AllocId) :=
  match recOwnedValidAtV2 m isMut (m.allocations.length + 2) vis ty v with
  | .ok fp => some fp
  | .error _ => none

mutual
  /-- The ownership roots of `v : ty` in `m`: one by-value root for owned
  data that holds a heap handle, and one root per reference, whose
  footprint is that of its pointee (of every element, in one walk, for a
  slice), read from `m`. A reference whose pointee holds no handle has an
  empty footprint. `none` when a pointee cannot be read or its walk
  faults. -/
  noncomputable def ownedRootsV2 (m : MemoryState) (ty : MirTy) (v : Val) :
      Option (List OwnedRootV2) :=
    if tyHasHeapHandleV2 ty && isOwnedDataTyV2 ty then
      match ownedFootprintV2 m true [] ty v with
      | some fp => some [(true, none, fp)]
      | none => none
    else
      match ty, v with
      | .ref reqMut (.slice elem), .slicePtr p len =>
        let isMut := Mutability.beq reqMut .mut
        match layoutOfTyV2 elem, p.allocId with
        | some lay, some aid =>
          if !tyHasHeapHandleV2 elem then
            some [(isMut, some aid, [])]
          else
            match findAllocation aid m.allocations with
            | none => none
            | some a =>
              match decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
                  len.toNat with
              | .error _ => none
              | .ok vs =>
                match recAllValsV2 (fun vis' ev =>
                    recOwnedValidAtV2 m isMut (m.allocations.length + 2)
                      vis' elem ev) [] vs with
                | .ok fp => some [(isMut, some aid, fp)]
                | .error _ => none
        | _, _ => some []
      | .ref reqMut .str, .slicePtr p _ =>
        match p.allocId with
        | some aid => some [(Mutability.beq reqMut .mut, some aid, [])]
        | none => some []
      | .ref .mut .fmtFormatter, .ptr p =>
        match p.allocId with
        | some aid => some [(true, some aid, [])]
        | none => some []
      | .ref reqMut pt, .ptr p =>
        let isMut := Mutability.beq reqMut .mut
        match layoutOfTyV2 pt, p.allocId with
        | some lay, some aid =>
          if !tyHasHeapHandleV2 pt then
            some [(isMut, some aid, [])]
          else
            match findAllocation aid m.allocations with
            | none => none
            | some a =>
              let bytes := (a.bytes.drop p.offsetBytes.toNat).take lay.size
              match decodeValV2 profileV2TargetEndian pt bytes with
              | .ok (some pv) =>
                match ownedFootprintV2 m isMut [] pt pv with
                | some fp => some [(isMut, some aid, fp)]
                | none => none
              | _ => none
        | _, _ => some []
      | .option inner, .optionVal (some innerV) => ownedRootsV2 m inner innerV
      | .tuple ts, .tuple vs => ownedRootsListV2 m ts vs
      | .array elem _, .array vs => ownedRootsArrayV2 m elem vs
      | .struct_ _ ts, .tuple vs => ownedRootsListV2 m ts vs
      | .adtEnum _ vs, .adtVal i p =>
        match getElem? vs i with
        | some t => ownedRootsV2 m t p
        | none => some []
      | _, _ => some []

  noncomputable def ownedRootsListV2 (m : MemoryState) :
      List MirTy → List Val → Option (List OwnedRootV2)
    | [], [] => some []
    | t :: ts, v :: vs =>
      match ownedRootsV2 m t v, ownedRootsListV2 m ts vs with
      | some rs, some rest => some (rs ++ rest)
      | _, _ => none
    | _, _ => some []

  noncomputable def ownedRootsArrayV2 (m : MemoryState) (elem : MirTy) :
      List Val → Option (List OwnedRootV2)
    | [] => some []
    | v :: vs =>
      match ownedRootsV2 m elem v, ownedRootsArrayV2 m elem vs with
      | some rs, some rest => some (rs ++ rest)
      | _, _ => none
end

/-- A root's footprint does not contain the allocation its reference points
into: no handle owns the storage it lives in. -/
noncomputable def ownedRootSelfOkV2 (r : OwnedRootV2) : Bool :=
  match r.2.1 with
  | some a => !allocIdListContains a r.2.2
  | none => true

/-- Two roots of which at least one is held uniquely reach disjoint buffers,
and neither's footprint contains the allocation the other's reference points
into. Two shared roots may reach the same buffers. -/
noncomputable def ownedRootPairOkV2 (r o : OwnedRootV2) : Bool :=
  if !(r.1 || o.1) then
    true
  else
    r.2.2.all (fun a => !allocIdListContains a o.2.2) &&
      (match o.2.1 with
       | some a => !allocIdListContains a r.2.2
       | none => true) &&
      (match r.2.1 with
       | some a => !allocIdListContains a o.2.2
       | none => true)

noncomputable def ownedRootsPairwiseOkV2 : List OwnedRootV2 → Bool
  | [] => true
  | r :: rest => rest.all (ownedRootPairOkV2 r) && ownedRootsPairwiseOkV2 rest

/-- The heap buffers owned by the arguments `vs : tys` form a forest in `m`,
as safe Rust's unique ownership guarantees (`ownedRootsV2`,
`ownedRootSelfOkV2`, `ownedRootPairOkV2`). -/
noncomputable def ownedTreeOkV2 (m : MemoryState) (tys : List MirTy)
    (vs : List Val) : Bool :=
  match ownedRootsListV2 m tys vs with
  | none => false
  | some roots => roots.all ownedRootSelfOkV2 && ownedRootsPairwiseOkV2 roots

mutual
  /-- Vtable-aware ownership roots of `v : ty` in `m`, extending
  `ownedRootsV2` so `&dyn Trait` and `&mut dyn Trait` entry arguments record
  their allocation id and any owned heap footprint reachable through their
  concrete receiver type (`VTableDesc.concreteTy`). -/
  noncomputable def ownedRootsWithVTablesV2 (vtables : List VTableDesc)
      (m : MemoryState) (ty : MirTy) (v : Val) : Option (List OwnedRootV2) :=
    if !tyHasDynV2 ty then
      ownedRootsV2 m ty v
    else
      match ty, v with
      | .ref reqMut (.dynTrait traitId), .dynPtr p vtId =>
        let isMut := Mutability.beq reqMut .mut
        match getElem? vtables vtId with
        | none => none
        | some vt =>
          if !Nat.beq vt.traitId traitId then
            none
          else
            match p.allocId with
            | none => some []
            | some aid =>
              if !tyHasHeapHandleV2 vt.concreteTy then
                some [(isMut, some aid, [])]
              else
                match layoutOfTyV2 vt.concreteTy, findAllocation aid m.allocations with
                | some lay, some a =>
                  let bytes := (a.bytes.drop p.offsetBytes.toNat).take lay.size
                  match decodeValV2 profileV2TargetEndian vt.concreteTy bytes with
                  | .ok (some pv) =>
                    match ownedFootprintV2 m isMut [] vt.concreteTy pv with
                    | some fp => some [(isMut, some aid, fp)]
                    | none => none
                  | _ => none
                | _, _ => none
      | .option inner, .optionVal (some innerV) =>
        ownedRootsWithVTablesV2 vtables m inner innerV
      | .tuple ts, .tuple vs => ownedRootsListWithVTablesV2 vtables m ts vs
      | .array elem _, .array vs =>
        ownedRootsArrayWithVTablesV2 vtables m elem vs
      | .struct_ _ ts, .tuple vs => ownedRootsListWithVTablesV2 vtables m ts vs
      | .adtEnum _ vs, .adtVal i p =>
        match getElem? vs i with
        | some t => ownedRootsWithVTablesV2 vtables m t p
        | none => some []
      | _, _ => some []

  noncomputable def ownedRootsListWithVTablesV2 (vtables : List VTableDesc)
      (m : MemoryState) : List MirTy → List Val → Option (List OwnedRootV2)
    | [], [] => some []
    | t :: ts, v :: vs =>
      match ownedRootsWithVTablesV2 vtables m t v,
          ownedRootsListWithVTablesV2 vtables m ts vs with
      | some rs, some rest => some (rs ++ rest)
      | _, _ => none
    | _, _ => some []

  noncomputable def ownedRootsArrayWithVTablesV2 (vtables : List VTableDesc)
      (m : MemoryState) (elem : MirTy) :
      List Val → Option (List OwnedRootV2)
    | [] => some []
    | v :: vs =>
      match ownedRootsWithVTablesV2 vtables m elem v,
          ownedRootsArrayWithVTablesV2 vtables m elem vs with
      | some rs, some rest => some (rs ++ rest)
      | _, _ => none
end

/-- Vtable-aware counterpart of `ownedTreeOkV2` for entry signatures containing
`dyn Trait` references. -/
noncomputable def ownedTreeOkWithVTablesV2 (vtables : List VTableDesc)
    (m : MemoryState) (tys : List MirTy) (vs : List Val) : Bool :=
  match ownedRootsListWithVTablesV2 vtables m tys vs with
  | none => false
  | some roots => roots.all ownedRootSelfOkV2 && ownedRootsPairwiseOkV2 roots

end Trusted.MirSemantics

end
