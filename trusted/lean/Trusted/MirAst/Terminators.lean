-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_ast
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Trusted.MirAst.Types
public import Trusted.MirAst.Places
public import Trusted.MirAst.Rvalues

@[expose] public section

namespace Trusted.MirAst

/-!
# MIR Terminators (`Trusted.MirAst.Terminators`)

Control-flow terminators, switch targets, unwind actions, and assertion kinds
for captured `Runtime(PostCleanup)` MIR.
-/

/-- Branch table for `TerminatorKind.switchInt`
(`rustc_middle::mir::SwitchTargets` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub struct SwitchTargets {
>     pub(super) values: SmallVec<[Pu128; 1]>,
>     pub(super) targets: SmallVec<[BasicBlock; 2]>,
> }"

Represented explicitly as `branches : List (BitVec 128 × BasicBlockId)` paired
with the fallback target `otherwise : BasicBlockId` (matching the comment in
`syntax.rs`: `normal: SmallVec<[(Pu128, BasicBlock); 1]>, otherwise:
BasicBlock`). -/
structure SwitchTargets where
  branches : List (BitVec 128 × BasicBlockId)
  otherwise : BasicBlockId

/-- Unwind continuation action on panicking terminators
(`rustc_middle::mir::UnwindAction` in
`compiler/rustc_middle/src/mir/syntax.rs:1030-1044`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub enum UnwindAction {
>     /// No action is to be taken. Continue unwinding.
>     ...
>     Continue,
>     /// Triggers undefined behavior if unwind happens.
>     Unreachable,
>     /// Terminates the execution if unwind happens.
>     ...
>     Terminate(UnwindTerminateReason),
>     /// Cleanups to be done.
>     Cleanup(BasicBlock),
> }"

Constructor correspondence: `.continue_`, `.unreachable`, and `.terminate`
correspond 1:1 to `Continue`, `Unreachable`, and `Terminate(_)`. Capture drops
the `UnwindTerminateReason`, which only selects the panic message. Capture
refuses `Cleanup(_)` on `Assert` and `Call` terminators, so `.cleanup` never
reaches $M_{\text{anneal}}$ from capture. Neither profile ever unwinds: Profile
v1 fails closed as `.fault .unsupported` on every failing `Assert` terminator;
under Profile v2, eligible non-optional failed `Assert`s, failed optional
overflow `Assert`s when `overflowChecks = true`, diverging `core::panicking::*`
calls, and safe panics of admitted `core`/`alloc` contracts
(`execCoreCallOpWithMemOutcome` returning `.panicked`) step to
`.done (.aborted _)` only under `--panic abort` without a crate-local
`#[panic_handler]` and with a non-cleanup unwind action. Every other panic path
(including `AssertKind.misalignedPtrDeref` and `AssertKind.nullPtrDeref`, which
are defined nounwind panics) faults with `.unsupported` (never `.undefined`). -/
inductive UnwindAction where
  | continue_
  | unreachable
  | terminate
  | cleanup (block : BasicBlockId)

/-- Built-in MIR `Assert` condition kind (`rustc_middle::mir::AssertKind` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum AssertKind<O> {
>     BoundsCheck { len: O, index: O },
>     Overflow(BinOp, O, O),
>     OverflowNeg(O),
>     DivisionByZero(O),
>     RemainderByZero(O),
>     ResumedAfterReturn(CoroutineKind),
>     ResumedAfterPanic(CoroutineKind),
>     ResumedAfterDrop(CoroutineKind),
>     MisalignedPointerDereference { required: O, found: O },
>     NullPointerDereference,
>     NullReferenceConstructed,
>     InvalidEnumConstruction(O),
> }"

Constructor correspondence:
- `.overflow op` corresponds to `AssertKind::Overflow(op, _, _)`.
- `.overflowNeg` corresponds to `AssertKind::OverflowNeg(_)`.
- `.divByZero` corresponds to `AssertKind::DivisionByZero(_)`.
- `.remByZero` corresponds to `AssertKind::RemainderByZero(_)`.
- `.boundsCheck` corresponds to `AssertKind::BoundsCheck { .. }`.
- `.misalignedPtrDeref` corresponds to
  `AssertKind::MisalignedPointerDereference { .. }`.
- `.nullPtrDeref` corresponds to `AssertKind::NullPointerDereference`.
- `.unsupported` represents all other `AssertKind` variants
  (`ResumedAfterReturn`, `ResumedAfterPanic`, `ResumedAfterDrop`,
  `NullReferenceConstructed`, and `InvalidEnumConstruction`), as well as
  `AssertKind::Overflow(BinOp::Cmp, _, _)` whose `BinOp` lowers to
  `.unsupported`. -/
inductive AssertKind where
  | overflow (op : BinOp)
  | overflowNeg
  | divByZero
  | remByZero
  | boundsCheck
  | misalignedPtrDeref
  | nullPtrDeref
  | unsupported

/-- Closed set of modeled `core` library calls in Profile v2
(`TerminatorKind.coreCall`). Capture (`core_call_op` for returning calls and
`terminator` for diverging `.panicAbort` in
`trusted/rustc-capture/src/extract.rs`) maps a direct `FnDef` call to one of
these constructors only when the callee is the sysroot `core` function below.
Every other external `Call` remains `.unsupported`.

- `.sliceLen` is `core::slice::<impl [T]>::len` (`execCoreCallOp`).
- `.sliceAsPtr elem` and `.sliceAsMutPtr elem` are
  `core::slice::<impl [T]>::as_ptr` and `core::slice::<impl [T]>::as_mut_ptr`
  (`library/core/src/slice/mod.rs:722-760`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), stripping slice length metadata
  into a thin `*const T` / `*mut T` preserving provenance (with
  `#[rustc_no_writable]` on `as_mut_ptr` under Tree Borrows).
- `.sliceFromRawParts elem` and `.sliceFromRawPartsMut elem` are
  `core::slice::from_raw_parts` and `core::slice::from_raw_parts_mut`
  (`library/core/src/slice/raw.rs:124-196`, same pin), validating non-null,
  alignment, `len * size_of::<T>() <= isize::MAX`, single live allocation
  bounds, mutability, and initialized valid elements (`refValidInMem`), and
  reborrowing the raw pointer tag into a shared `&[T]` / mutable `&mut [T]`
  under Tree Borrows (`execCoreCallTb`).
- `.sliceGetUncheckedRangeTo`, `.sliceGetUncheckedRangeFrom`,
  `.sliceGetUncheckedRange`, and `.sliceGetUncheckedIndex` are
  `core::slice::<impl [T]>::get_unchecked` with `core::ops::RangeTo<usize>`,
  `RangeFrom<usize>`, `Range<usize>` (over integer slices), and `usize` index
  (over sized ref-free elements). `get_unchecked_mut` is not captured.
- `.ptrAdd mutability pointee` is `core::ptr::const_ptr::<impl *const T>::add`
  (`.shared`) or `core::ptr::mut_ptr::<impl *mut T>::add` (`.mut`) with
  `T = pointee` (`ptrAddInMem`).
- `.ptrOffset mutability pointee` and `.ptrSub mutability pointee` are
  `<*const T>::{offset,sub}` (`.shared`) and `<*mut T>::{offset,sub}` (`.mut`)
  with sized `T = pointee` (`ptrOffsetInMem`, `ptrSubInMem`).
- `.ptrWrappingOffset`, `.ptrWrappingAdd`, and `.ptrWrappingSub` are
  `<*const T>::wrapping_{offset,add,sub}` (`.shared`) and
  `<*mut T>::wrapping_{offset,add,sub}` (`.mut`) with sized `T = pointee`
  (`ptrWrappingAdd`, `ptrWrappingSub`), performing modular 64-bit arithmetic
  that preserves provenance and never triggers UB.
- `.ptrByteOffset`, `.ptrByteAdd`, `.ptrByteSub`, `.ptrWrappingByteOffset`,
  `.ptrWrappingByteAdd`, and `.ptrWrappingByteSub` are the byte-stride
  `<*const T>::{byte_*,wrapping_byte_*}` (`.shared`) and
  `<*mut T>::{byte_*,wrapping_byte_*}` (`.mut`) methods (`elemSize = 1`),
  admitting both sized pointees and unsized `[T]` / `str` wide pointers while
  preserving metadata.
- `.usizeUncheckedSub` is `core::num::<impl usize>::unchecked_sub`.
- `.intToLeBytes width signed`, `.intFromLeBytes width signed`,
  `.intToBeBytes width signed`, `.intFromBeBytes width signed`,
  `.intToNeBytes width signed`, and `.intFromNeBytes width signed` are
  `core::num::<impl int>::{to,from}_{le,be,ne}_bytes`
  (`library/core/src/num/{uint_macros,int_macros}.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "Returns the memory representation of this integer as a byte array in
  > little-endian byte order."
  > "Returns the memory representation of this integer as a byte array in
  > big-endian (network) byte order."
  > "Returns the memory representation of this integer as a byte array in
  > native byte order."
- `.simdSplat ty`, `.simdFromArray ty`, and `.simdToArray ty` are the pure
  value-level portable SIMD constructors and conversions for an admitted
  `MirTy.simd` vector `ty`: `core::intrinsics::simd::simd_splat` /
  `core::simd::Simd::<T, N>::splat` (`library/core/src/intrinsics/simd/mod.rs`
  and `library/portable-simd/crates/core_simd/src/vector.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), `Simd::<T, N>::from_array`, and
  `Simd::<T, N>::to_array`.
- `.memSizeOf ty` is `core::mem::size_of::<T>()` for sized Profile v2 types
  (`library/core/src/mem/mod.rs:373-375`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
- `.memZeroed ty` is `core::mem::zeroed::<T>()` for sized, non-heap-handle
  Profile v2 types (`library/core/src/mem/mod.rs:710-716`, same pin); fails
  closed with `.unsupported` whenever all-zero bytes are invalid for `ty`
  (covering both `rustc`'s `assert_zero_valid` `panic_nounwind` aborts and
  lax-check UB cases).
- `.memSizeOfVal pointee` and `.memAlignOfVal pointee` are
  `core::mem::size_of_val<T: ?Sized>(val: &T)`
  (`library/core/src/mem/mod.rs:401-404`, same pin) and
  `core::mem::align_of_val<T: ?Sized>(val: &T)`
  (`library/core/src/mem/mod.rs:548-551`, same pin), returning dynamic size
  and alignment from `VTableDesc` for `&dyn Trait`, from slice length for
  `&str` and `&[T]` (over sized-no-ref or owned-data elements whose layout
  matches `rustc`), and from `layoutOfTyV2` for sized Profile v2 pointees.
- `.sliceCopyFromSlice elem`, `.sliceCopyWithin elem`, and `.sliceFill elem`
  are `core::slice::<impl [T]>::copy_from_slice(&mut self, src: &[T])`,
  `copy_within<R>(&mut self, src: R, dest: usize)` (for `R` one of
  `Range<usize>`, `RangeFrom<usize>`, `RangeTo<usize>`), and
  `fill(&mut self, value: T)` (`library/core/src/slice/mod.rs:4167-4172,
  4321-4373`, same pin; see `execSliceCopyFromSliceOutcome`,
  `execSliceCopyWithinOutcome`, and `execSliceFill`).
- `.memTake ty`, `.memAlignOf ty`, and `.memForget ty` are
  `core::mem::take<T: Default>(dest: &mut T) -> T`,
  `core::mem::align_of<T>() -> usize`, and `core::mem::forget<T>(t: T)`
  (`library/core/src/mem/mod.rs:189-191,528-530,849-851`, same pin; see
  `execCoreContractOpInfallible` and `execCoreCallOp`).
- `.strAsBytes` is `core::str::<impl str>::as_bytes(&self) -> &[u8]`
  (`library/core/src/str/mod.rs:498-501`, same pin).
- `.fmtWriteStr` is `core::fmt::Formatter::<'_>::write_str(&mut self,
  data: &str) -> Result<(), core::fmt::Error>`
  (`library/core/src/fmt/mod.rs:2098-2100`, same pin), modeled as a 3-way
  demonic choice via `ValidChoiceV2` (`Ok(())`, `Err(core::fmt::Error)`, or
  underlying `<dyn core::fmt::Write>::write_str` panic/abort) after validating
  `&mut Formatter` and `&str`.
- `.ptrCast mutability` is `core::ptr::const_ptr::<impl *const T>::cast::<U>`
  (`.shared`, `library/core/src/ptr/const_ptr.rs:48-50`, same pin) or
  `core::ptr::mut_ptr::<impl *mut T>::cast::<U>` (`.mut`,
  `library/core/src/ptr/mut_ptr.rs:31-33`, same pin). With `.mut`, it is also
  `core::ptr::NonNull::<T>::cast::<U>` and `NonNull::<T>::as_ptr` on the
  `*mut T` model of `NonNull<T>`, both of which keep the address and
  provenance (`library/core/src/ptr/non_null.rs:398-404,499-502`, same pin).
- `.arrayEq elem len` is structural `<[T; N] as PartialEq>::eq`
  (`library/core/src/array/equality.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "Arrays are compared element-wise, and don't add any padding between
  > elements, so when the elements are `BytewiseEq`, we can compare the entire
  > array at once."
- `.sliceIndexRange`, `.sliceIndexRangeFrom`, `.sliceIndexRangeTo`,
  `.sliceIsEmpty`, `.sliceSplitAt`,
  `.numIsMultipleOf`, `.numNextMultipleOf`, `.numDivCeil`, `.numCheckedAdd`,
  `.numCheckedMul`, `.numCheckedSub`, `.numCheckedShl`, `.numSaturatingAdd`,
  `.numSaturatingSub`, `.numSaturatingMul`, `.numWrappingShl`,
  `.numWrappingShr`, `.numRotateLeft`, `.numRotateRight`, `.numLeadingZeros`,
  `.numCountOnes`, `.numTrailingZeros`, `.numCountZeros`, `.numSwapBytes`,
  `.numReverseBits`, `.numToLe`, `.numFromLe`, `.numToBe`, `.numFromBe`,
  `.numNextPowerOfTwo`, `.numIsPowerOfTwo`,
  `.numOverflowingAdd`, `.numOverflowingSub`, `.numOverflowingMul`,
  `.nonZeroGet`, `.nonZeroNew`, `.nonZeroNewUnchecked`, `.cmpMin`, `.cmpMax`,
  `.cmpClamp`, `.memReplace`, `.memSwap`, `.optionIsSome`, `.optionIsNone`,
  `.optionTake`, `.optionUnwrap`, `.defaultVal`, `.refIntPartialEq`,
  `.refIntOrdCmp`, and `.unitPartialEq`
  model the corresponding `core` slice, scalar, `NonZero`, `cmp`, `default`,
  `mem`, and `Option` operations (`Trusted.MirSemantics.CoreContracts`).
- `.tryBranchResult ok err` and `.tryBranchOption inner` are
  `<Result<ok, err> as Try>::branch` and `<Option<inner> as Try>::branch`,
  and `.fromResidualResult ok err` and `.fromResidualOption inner` are
  `FromResidual::from_residual` of their residuals, as `?` calls them
  (`library/core/src/result.rs`, `library/core/src/option.rs`), with the
  error converted by the identity `From` (`Trusted.MirSemantics.CoreContracts`).
- `.partialEqNe ty` is the provided `core::cmp::PartialEq::ne` method
  (`!self.eq(other)`, quoted at `TerminatorKind.callNe`) on `T = ty`, a
  primitive type or a fixed array thereof, whose `eq` is structural.
- `.scalarClone ty` models `<T as core::clone::Clone>::clone(&self) -> Self`
  for primitive `Copy` scalars (`bool`, `char`, and integer widths), whose
  pinned `library/core/src/clone.rs` body (`impl_clone!`, same pin) is:

  > "fn clone(&self) -> Self {"
  > "    *self"
  > "}"
- `.ptrIsNull mutability pointee` models `<*const T>::is_null` and
  `<*mut T>::is_null` (`library/core/src/ptr/{const_ptr,mut_ptr}.rs:22`,
  `library/core/src/ptr/docs/is_null.md`; see `execCoreCallOp`).
- `.ptrNull mutability pointee` models `core::ptr::null::<T>` (`.shared`) and
  `core::ptr::null_mut::<T>` (`.mut`) (`library/core/src/ptr/mod.rs:1488-1519`,
  same pin; see `execCoreCallOp`), constructing a provenance-free zero-address
  thin raw pointer for any sized admitted pointee `T` without memory access or
  UB.
- `.ptrSliceFromRawParts mutability elem` models
  `core::ptr::slice_from_raw_parts::<T>` (`.shared`) and
  `core::ptr::slice_from_raw_parts_mut::<T>` (`.mut`)
  (`library/core/src/ptr/mod.rs:1596-1636`, same pin; see `execCoreCallOp`),
  constructing `*const [T]` / `*mut [T]` carrying the data pointer's address
  and provenance plus `len` metadata with no dereference, bounds, null, or
  alignment checks.
- `.ptrIsAligned mutability pointee` models `<*const T>::is_aligned` and
  `<*mut T>::is_aligned` (`library/core/src/ptr/const_ptr.rs:1332`,
  `library/core/src/ptr/mut_ptr.rs:1598`; see `execCoreCallOp`).
- `.ptrReadUnaligned mutability ty` models `core::ptr::read_unaligned`,
  `<*const T>::read_unaligned`, and `<*mut T>::read_unaligned`
  (`library/core/src/ptr/mod.rs:1812`, `const_ptr.rs:1207`, `mut_ptr.rs:1299`;
  see `execCoreCallOp`).
- `.ptrWriteUnaligned ty` models `core::ptr::write_unaligned` and
  `<*mut T>::write_unaligned` (`library/core/src/ptr/mod.rs:2014`,
  `mut_ptr.rs:1473`; see `execCoreContractOpInfallible`).
- `.ptrCopyNonoverlapping srcMutability elem` models
  `core::ptr::copy_nonoverlapping`, `<*const T>::copy_to_nonoverlapping`, and
  `<*mut T>::copy_to_nonoverlapping` (`library/core/src/ptr/mod.rs:530`,
  `const_ptr.rs:1247`, `mut_ptr.rs:1339`), and
  `.ptrCopyFromNonoverlapping elem` models
  `<*mut T>::copy_from_nonoverlapping` (`mut_ptr.rs:1379`, reversed
  destination/source argument order; see `execPtrCopyNonoverlapping` and
  `execCoreContractOpInfallible`).
- `.ptrRead mutability ty` models `core::ptr::read`, `<*const T>::read`, and
  `<*mut T>::read` (`library/core/src/ptr/mod.rs:1694`, `const_ptr.rs:1166`,
  `mut_ptr.rs:1258`; see `execCoreCallOp`).
- `.ptrWrite ty` models `core::ptr::write` and `<*mut T>::write`
  (`library/core/src/ptr/mod.rs:1910`, `mut_ptr.rs:1413`; see
  `execCoreContractOpInfallible`).
- `.ptrCopy srcMutability elem` models `core::ptr::copy`,
  `<*const T>::copy_to`, and `<*mut T>::copy_to`
  (`library/core/src/ptr/mod.rs:627`, `const_ptr.rs:1227`, `mut_ptr.rs:1319`),
  and `.ptrCopyFrom elem` models `<*mut T>::copy_from` (`mut_ptr.rs:1359`,
  reversed destination/source argument order; see `execPtrCopy` and
  `execCoreContractOpInfallible`).
- `.ptrSwap ty` models `core::ptr::swap` and `<*mut T>::swap`
  (`library/core/src/ptr/mod.rs:1316`, `mut_ptr.rs:1508`; see `execPtrSwap`
  and `execCoreContractOpInfallible`).
- `.nonNullNewUnchecked pointee` models
  `core::ptr::NonNull::<T>::new_unchecked(ptr: *mut T)` on the `*mut T` model
  of `NonNull<T>` (`library/core/src/ptr/non_null.rs:230-239`, same pin; see
  `execCoreCallOp`).
- `.ptrWriteBytes ty` models `core::ptr::write_bytes::<T>(dst: *mut T, val:
  u8, count: usize)` and `<*mut T>::write_bytes(self, val, count)`
  (`library/core/src/ptr/mod.rs:701`, `mut_ptr.rs:1432`, same pin; see
  `execPtrWriteBytes`).
- `.ptrCastMut pointee` and `.ptrCastConst pointee` model
  `<*const T>::cast_mut(self) -> *mut T` and `<*mut T>::cast_const(self) ->
  *const T` (`library/core/src/ptr/const_ptr.rs:145`, `mut_ptr.rs:134`, same
  pin; see `execCoreCallOp`).
- `.nonNullDangling pointee` models `core::ptr::NonNull::<T>::dangling()` on
  the `*mut T` model of `NonNull<T>` and `core::ptr::dangling_mut::<T>()`
  (`library/core/src/ptr/non_null.rs:126`, `mod.rs:963`, same pin; see
  `execCoreCallOp`).
- `.rawPtrEq pointee` models
  `core::ptr::eq::<T>(a: *const T, b: *const T) -> bool`
  (`library/core/src/ptr/mod.rs:2465`, same pin; see `ptrAddrEqInMem`).
- `.panicAbort` is a diverging call (`target = none`) to
  `core::panicking::{panic, panic_nounwind}` taking its evaluated shared
  `&'static str` operand (`args = [expr]`,
  `library/core/src/panicking.rs:138,224`, same pin; see `evalCorePanicAbort`
  and `validatePanicAbortArgs`):

  > "pub const fn panic(expr: &'static str) -> !"
  > "pub const fn panic_nounwind(expr: &'static str) -> !"
- `.unsafeCellNew`, `.unsafeCellGet`, `.unsafeCellRawGet`, `.unsafeCellGetMut`,
  and `.unsafeCellIntoInner` model `core::cell::UnsafeCell::<T>::{new, get,
  raw_get, get_mut, into_inner}` (`library/core/src/cell.rs`, same pin) under
  Profile v3 Tree Borrows (`MirProfileV3Tb`), failing closed with
  `.fault .unsupported` in Profile v2.
- `.cellNew`, `.cellAsPtr`, `.cellGet`, `.cellSet`, `.cellReplace`,
  `.cellGetMut`, and `.cellIntoInner` model `core::cell::Cell::<T>::{new,
  as_ptr, get, set, replace, get_mut, into_inner}` (`library/core/src/cell.rs`,
  same pin) under Profile v3 Tree Borrows (`MirProfileV3Tb`), failing closed
  with `.fault .unsupported` in Profile v2.
- `.maybeUninitUninit`, `.maybeUninitNew`, `.maybeUninitZeroed`,
  `.maybeUninitWrite`, `.maybeUninitAsPtr`, `.maybeUninitAsMutPtr`,
  `.maybeUninitAssumeInit`, `.maybeUninitAssumeInitRead`,
  `.maybeUninitAssumeInitRef`, and `.maybeUninitAssumeInitMut` model
  `core::mem::MaybeUninit::<T>::{uninit, new, zeroed, write, as_ptr,
  as_mut_ptr, assume_init, assume_init_read, assume_init_ref,
  assume_init_mut}` (`library/core/src/mem/maybe_uninit.rs`, same pin) for a
  pointer-free, `Freeze` data type `T = ty`. `MaybeUninit<T>` is the
  `.union_` with fields `[.unit, ManuallyDrop<T>]` and `T`'s layout (see
  `isMaybeUninitTyV2` and `execCoreCallOp`).
- `.intFromWiden srcWidth srcSigned dstWidth dstSigned` models the lossless
  integer widenings `core::convert::num::<impl From<Src> for Dst>::from`
  (`impl_from!`, `library/core/src/convert/num.rs:72-86`, same pin), such as
  `usize::from(u8)`:

  > "fn from(small: $small) -> Self {"
  > "    debug_assert!(<$large>::MIN as i128 <= <$small>::MIN as i128);"
  > "    debug_assert!(<$small>::MAX as u128 <= <$large>::MAX as u128);"
  > "    small as Self"
  > "}"

  Narrowing and lossy sign-changing pairs fail closed (`intWidenLosslessV2`).
- `.rangeInclusiveNew idx` models `core::ops::range::RangeInclusive::<Idx>::new`
  (`library/core/src/ops/range.rs:390-392`, same pin) for `Idx = idx`. The
  result is the synthetic `.struct_` lowering of `RangeInclusive<Idx>`, whose
  fields are `[start, end, exhausted]` (`isRangeInclusiveTyV2`):

  > "pub const fn new(start: Idx, end: Idx) -> Self {"
  > "    Self { start, end, exhausted: false }"
  > "}"
- `.strAsPtr` models `core::str::<impl str>::as_ptr`
  (`library/core/src/str/mod.rs:574-576`, same pin):

  > "pub const fn as_ptr(&self) -> *const u8 {"
  > "    self as *const str as *const u8"
  > "}"
- `.arrayCopyClone elem len` models `<[T; N] as Clone>::clone` for
  `T = elem`, `N = len`, when `T` is pointer-free `TrivialClone` data, whose
  `SpecArrayClone` specialization copies the array
  (`library/core/src/array/mod.rs:447-451,482-487`, same pin):

  > "fn clone(&self) -> Self {"
  > "    SpecArrayClone::clone(self)"
  > "}"
  > "impl<T: TrivialClone> SpecArrayClone for T {"
  > "    fn clone<const N: usize>(array: &[T; N]) -> [T; N] {"
  > "        unsafe { ptr::read(array) }"
- `.strTrimEndMatchesChar` models `core::str::<impl str>::trim_end_matches`
  with a `char` pattern (`P = char`, `library/core/src/str/mod.rs:2627-2638`,
  same pin). Every other `Pattern` stays unsupported:

  > "let mut j = 0;"
  > "let mut matcher = pat.into_searcher(self);"
  > "if let Some((_, b)) = matcher.next_reject_back() {"
  > "    j = b;"
  > "}"
  > "unsafe { self.get_unchecked(0..j) }"

Each semantic definition cited above quotes the corresponding `core` safety
contract at `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`. -/
inductive CoreCallOp where
  | sliceLen
  | sliceGetUncheckedRangeTo
  | sliceGetUncheckedRangeFrom
  | sliceGetUncheckedRange
  | sliceGetUncheckedIndex
  | sliceIndexRange (mutability : Mutability) (elem : MirTy)
  | sliceIndexRangeFrom (mutability : Mutability) (elem : MirTy)
  | sliceIndexRangeTo (mutability : Mutability) (elem : MirTy)
  | sliceIsEmpty (elem : MirTy)
  | sliceSplitAt (mutability : Mutability) (elem : MirTy)
  | sliceAsPtr (elem : MirTy)
  | sliceAsMutPtr (elem : MirTy)
  | sliceFromRawParts (elem : MirTy)
  | sliceFromRawPartsMut (elem : MirTy)
  | numIsMultipleOf (width : IntWidth) (signed : Bool)
  | numNextMultipleOf (width : IntWidth) (signed : Bool)
  | numDivCeil (width : IntWidth) (signed : Bool)
  | numCheckedAdd (width : IntWidth) (signed : Bool)
  | numCheckedMul (width : IntWidth) (signed : Bool)
  | numCheckedSub (width : IntWidth) (signed : Bool)
  | numCheckedShl (width : IntWidth) (signed : Bool)
  | numSaturatingAdd (width : IntWidth) (signed : Bool)
  | numSaturatingSub (width : IntWidth) (signed : Bool)
  | numSaturatingMul (width : IntWidth) (signed : Bool)
  | numWrappingShl (width : IntWidth) (signed : Bool)
  | numWrappingShr (width : IntWidth) (signed : Bool)
  | numRotateLeft (width : IntWidth) (signed : Bool)
  | numRotateRight (width : IntWidth) (signed : Bool)
  | numLeadingZeros (width : IntWidth) (signed : Bool)
  | numCountOnes (width : IntWidth) (signed : Bool)
  | numTrailingZeros (width : IntWidth) (signed : Bool)
  | numCountZeros (width : IntWidth) (signed : Bool)
  | numSwapBytes (width : IntWidth) (signed : Bool)
  | numReverseBits (width : IntWidth) (signed : Bool)
  | numToLe (width : IntWidth) (signed : Bool)
  | numFromLe (width : IntWidth) (signed : Bool)
  | numToBe (width : IntWidth) (signed : Bool)
  | numFromBe (width : IntWidth) (signed : Bool)
  | numNextPowerOfTwo (width : IntWidth) (signed : Bool)
  | numIsPowerOfTwo (width : IntWidth)
  | numOverflowingAdd (width : IntWidth) (signed : Bool)
  | numOverflowingSub (width : IntWidth) (signed : Bool)
  | numOverflowingMul (width : IntWidth) (signed : Bool)
  | nonZeroGet (width : IntWidth) (signed : Bool)
  | nonZeroNew (width : IntWidth) (signed : Bool)
  | nonZeroNewUnchecked (width : IntWidth) (signed : Bool)
  | cmpMin (width : IntWidth) (signed : Bool)
  | cmpMax (width : IntWidth) (signed : Bool)
  | cmpClamp (width : IntWidth) (signed : Bool)
  | memReplace (ty : MirTy)
  | memSwap (ty : MirTy)
  | manuallyDropNew (ty : MirTy)
  | manuallyDropIntoInner (ty : MirTy)
  | manuallyDropDeref (mutability : Mutability) (ty : MirTy)
  | maybeUninitUninit (ty : MirTy)
  | maybeUninitNew (ty : MirTy)
  | maybeUninitZeroed (ty : MirTy)
  | maybeUninitWrite (ty : MirTy)
  | maybeUninitAsPtr (ty : MirTy)
  | maybeUninitAsMutPtr (ty : MirTy)
  | maybeUninitAssumeInit (ty : MirTy)
  | maybeUninitAssumeInitRead (ty : MirTy)
  | maybeUninitAssumeInitRef (ty : MirTy)
  | maybeUninitAssumeInitMut (ty : MirTy)
  | memSizeOf (ty : MirTy)
  | memZeroed (ty : MirTy)
  | memSizeOfVal (pointee : MirTy)
  | memAlignOfVal (pointee : MirTy)
  | sliceCopyFromSlice (elem : MirTy)
  | sliceCopyWithin (elem : MirTy)
  | sliceFill (elem : MirTy)
  | memTake (ty : MirTy)
  | memAlignOf (ty : MirTy)
  | memForget (ty : MirTy)
  | strAsBytes
  | fmtWriteStr
  | ptrCast (mutability : Mutability)
  | optionIsSome (inner : MirTy)
  | optionIsNone (inner : MirTy)
  | optionTake (inner : MirTy)
  | optionUnwrap (inner : MirTy)
  | tryBranchResult (ok err : MirTy)
  | tryBranchOption (inner : MirTy)
  | fromResidualResult (ok err : MirTy)
  | fromResidualOption (inner : MirTy)
  | defaultVal (ty : MirTy)
  | refIntPartialEq (width : IntWidth) (signed : Bool) (isNe : Bool)
  | refIntOrdCmp (width : IntWidth) (signed : Bool)
  | unitPartialEq (isNe : Bool)
  | ptrAdd (mutability : Mutability) (pointee : MirTy)
  | ptrOffset (mutability : Mutability) (pointee : MirTy)
  | ptrSub (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingOffset (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingAdd (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingSub (mutability : Mutability) (pointee : MirTy)
  | ptrByteOffset (mutability : Mutability) (pointee : MirTy)
  | ptrByteAdd (mutability : Mutability) (pointee : MirTy)
  | ptrByteSub (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingByteOffset (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingByteAdd (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingByteSub (mutability : Mutability) (pointee : MirTy)
  | ptrIsNull (mutability : Mutability) (pointee : MirTy)
  | ptrNull (mutability : Mutability) (pointee : MirTy)
  | ptrSliceFromRawParts (mutability : Mutability) (elem : MirTy)
  | ptrIsAligned (mutability : Mutability) (pointee : MirTy)
  | ptrReadUnaligned (mutability : Mutability) (ty : MirTy)
  | ptrWriteUnaligned (ty : MirTy)
  | ptrCopyNonoverlapping (srcMutability : Mutability) (elem : MirTy)
  | ptrCopyFromNonoverlapping (elem : MirTy)
  | ptrRead (mutability : Mutability) (ty : MirTy)
  | ptrWrite (ty : MirTy)
  | ptrCopy (srcMutability : Mutability) (elem : MirTy)
  | ptrCopyFrom (elem : MirTy)
  | ptrSwap (ty : MirTy)
  | nonNullNewUnchecked (pointee : MirTy)
  | ptrWriteBytes (ty : MirTy)
  | ptrCastMut (pointee : MirTy)
  | ptrCastConst (pointee : MirTy)
  | nonNullDangling (pointee : MirTy)
  | rawPtrEq (pointee : MirTy)
  | usizeUncheckedSub
  | intToLeBytes (width : IntWidth) (signed : Bool)
  | intFromLeBytes (width : IntWidth) (signed : Bool)
  | intToBeBytes (width : IntWidth) (signed : Bool)
  | intFromBeBytes (width : IntWidth) (signed : Bool)
  | intToNeBytes (width : IntWidth) (signed : Bool)
  | intFromNeBytes (width : IntWidth) (signed : Bool)
  | arrayEq (elem : MirTy) (len : Nat)
  | panicAbort
  | vecNew (elem : MirTy)
  | vecWithCapacity (elem : MirTy)
  | vecLen
  | vecPush
  | vecResize
  | vecExtendFromSlice
  | vecIndex
  | vecIndexMut
  | vecDeref
  | vecDerefMut
  | vecReserve
  | boxFromVec
  | boxDeref
  | boxDerefMut
  | boxClone
  | boxNew (pointee : MirTy)
  | partialEqNe (ty : MirTy)
  | scalarClone (ty : MirTy)
  | unsafeCellNew (inner : MirTy)
  | unsafeCellGet (inner : MirTy)
  | unsafeCellRawGet (inner : MirTy)
  | unsafeCellGetMut (inner : MirTy)
  | unsafeCellIntoInner (inner : MirTy)
  | cellNew (inner : MirTy)
  | cellAsPtr (inner : MirTy)
  | cellGet (inner : MirTy)
  | cellSet (inner : MirTy)
  | cellReplace (inner : MirTy)
  | cellGetMut (inner : MirTy)
  | cellIntoInner (inner : MirTy)
  | simdSplat (ty : MirTy)
  | simdFromArray (ty : MirTy)
  | simdToArray (ty : MirTy)
  | atomicNew (inner : MirTy)
  | atomicLoad (inner : MirTy)
  | atomicStore (inner : MirTy)
  | atomicSwap (inner : MirTy)
  | atomicCompareExchange (inner : MirTy)
  | atomicCompareExchangeWeak (inner : MirTy)
  | atomicFetchAdd (inner : MirTy)
  | atomicFetchSub (inner : MirTy)
  | atomicFetchAnd (inner : MirTy)
  | atomicFetchOr (inner : MirTy)
  | atomicFetchXor (inner : MirTy)
  | atomicFetchMax (inner : MirTy)
  | atomicFetchMin (inner : MirTy)
  | atomicAsPtr (inner : MirTy)
  | atomicGetMut (inner : MirTy)
  | atomicIntoInner (inner : MirTy)
  | atomicFence
  | atomicCompilerFence
  | spinLoop
  | resultIsOk (okTy errTy : MirTy)
  | resultIsErr (okTy errTy : MirTy)
  | intFromWiden (srcWidth : IntWidth) (srcSigned : Bool) (dstWidth : IntWidth)
      (dstSigned : Bool)
  | rangeInclusiveNew (idx : MirTy)
  | strAsPtr
  | arrayCopyClone (elem : MirTy) (len : Nat)
  | strTrimEndMatchesChar

/-- Closed set of `core::num` primitive arithmetic operations supported via
pinned sysroot-body lowering (verified at capture time against `core`'s
`tcx.instance_mir`): checked-UB (`unchecked_{add,sub,mul}`) and wrapping
(`wrapping_{add,sub,mul}`) integer arithmetic.

This terminator (`TerminatorKind.sysrootCall`) executes in both Profile v1
(by pushing `sysrootNumBody`) and Profile v2 (atomically via `evalBinOp` in
`evalTerminatorV2`). -/
inductive SysrootNumKind where
  | uncheckedAdd
  | uncheckedSub
  | uncheckedMul
  | wrappingAdd
  | wrappingSub
  | wrappingMul

/-- Typed `core::num` sysroot call descriptor (`op : SysrootNumOp`), specifying
the operation kind (`SysrootNumKind`) and the integer operand/return width and
signedness. -/
structure SysrootNumOp where
  kind : SysrootNumKind
  width : IntWidth
  signed : Bool

/-- How a `TerminatorKind.callVia` reaches its captured callee: a sysroot
function whose body only prepares the arguments of one call to a crate-local
method (`callee`) and post-processes its result, executed as that call. The
sysroot function is identified at capture time, and capture checks its
`tcx.instance_mir` against the shape described here at `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

- `.refPartialEq negate` is `<&A as PartialEq<&B>>::{eq, ne}`, `core`'s
  forwarding impl for shared references (`library/core/src/cmp.rs`, same
  pin):

  > "fn eq(&self, other: &&B) -> bool {
  >     PartialEq::eq(*self, *other)
  > }"

  and likewise for `ne`. It takes `args = [a, b]` with `a b : &&A` and calls
  `callee`, the crate-local `A::eq` (or an overriding `A::ne`), with `*a` and
  `*b`. With `negate`, the call is `ne` and `A`'s `ne` is the provided
  `!self.eq(other)`, so the result of `A::eq` is negated (as for
  `TerminatorKind.callNe`).
- `.boxClone pointee` is `<Box<T> as Clone>::clone` for `T = pointee` that
  is not `TrivialClone`, with the global allocator
  (`library/alloc/src/boxed.rs:2043-2049`, same pin):

  > "let mut boxed = Self::new_uninit_in(self.1.clone());
  > unsafe {
  >     (**self).clone_to_uninit(boxed.as_mut_ptr().cast());
  >     boxed.assume_init()
  > }"

  where `clone_to_uninit` is `CopySpec::clone_one`, whose body for such a
  `T` is (`library/core/src/clone/uninit.rs:12-22`, same pin):

  > "ptr::write(dst, src.clone());"

  It takes `args = [self]` with `self : &Box<T>` and calls `callee`, the
  crate-local `T::clone`, with `&**self`, between allocating the box and
  writing the result into it.
- `.partialOrd greater orEqual` is `PartialOrd`'s provided `lt` (`false`,
  `false`), `le` (`false`, `true`), `gt` (`true`, `false`), or `ge`
  (`true`, `true`) for `Self = Rhs = A` with a crate-local `A`
  (`library/core/src/cmp.rs:1410-1412,1428-1430,1446-1448,1464-1466`, same
  pin):

  > "fn ge(&self, other: &Rhs) -> bool {
  >     self.partial_cmp(other).is_some_and(Ordering::is_ge)
  > }"

  and likewise with `is_lt`, `is_le`, and `is_gt`, which compare the
  `Ordering`'s discriminant (`Less = -1`, `Equal = 0`, `Greater = 1`,
  `cmp.rs:408-414`) with zero (`cmp.rs:481-483,500-502,519-521,538-540`):

  > "pub const fn is_ge(self) -> bool {
  >     self.as_raw() >= 0
  > }"

  It takes `args = [a, b]` with `a b : &A` and calls `callee`, the
  crate-local `A::partial_cmp`, with them unchanged. A `None` result gives
  `false` (`Option::is_some_and`, `library/core/src/option.rs:658-663`), and
  `Some(o)` gives `greater` for `Greater`, `orEqual` for `Equal`, and
  `!greater` for `Less`. -/
inductive CallVia where
  | refPartialEq (negate : Bool)
  | boxClone (pointee : MirTy)
  | partialOrd (greater : Bool) (orEqual : Bool)

/-- Call-site calling-convention ABI tag on `TerminatorKind.callIndirect`,
mirroring `Trusted.MirAst.AbiKind` (`Trusted.MirAst.Body`) so
`Trusted.MirAst.Terminators` remains acyclic with `Trusted.MirAst.Body`. -/
inductive CallAbi where
  | rust
  | c (unwind : Bool)
  | system (unwind : Bool)

/-- Futex effect of an OS synchronization call (`TerminatorKind.osSync`).
Capture (`os_sync_futex_eff` in `trusted/rustc-capture/src/extract/calls.rs`)
maps a direct call to one of these constructors only under `--concurrent`,
and only when the callee is a crate-local `unsafe extern "Rust"` foreign
declaration whose definition path ends in `sys::futex::futex_wait` or
`sys::futex::futex_wake` with exactly the signature below. Every other
foreign call remains refused by capture.

- `.futexWait` is `futex_wait` with parameters `futex: &Atomic<u32>`,
  `expected: u32`, and `timeout: Option<u64>`, returning `bool`.
- `.futexWake` is `futex_wake` with parameter `futex: &Atomic<u32>`,
  returning `bool`. -/
inductive FutexEff where
  | futexWait
  | futexWake

/-- Explicit structural equality on `FutexEff`. -/
noncomputable def FutexEff.beq : FutexEff → FutexEff → Bool
  | .futexWait, .futexWait => true
  | .futexWake, .futexWake => true
  | _, _ => false

/-- A MIR basic-block terminator (`rustc_middle::mir::TerminatorKind` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum TerminatorKind<'tcx> {
>     Goto { target: BasicBlock, loop_hint_attrs: ThinVec<UnrollAttr> },
>     SwitchInt { discr: Operand<'tcx>, targets: SwitchTargets },
>     UnwindResume,
>     UnwindTerminate(UnwindTerminateReason),
>     Return,
>     Unreachable,
>     Drop { place: Place<'tcx>, target: BasicBlock, unwind: UnwindAction,
>            replace: bool, drop: Option<BasicBlock> },
>     Call { func: Operand<'tcx>, args: Box<[Spanned<Operand<'tcx>>]>,
>            destination: Place<'tcx>, target: Option<BasicBlock>,
>            unwind: UnwindAction, call_source: CallSource, fn_span: Span },
>     TailCall { ... },
>     Assert { cond: Operand<'tcx>, expected: bool,
>              msg: Box<AssertMessage<'tcx>>,
>              target: BasicBlock, unwind: UnwindAction },
>     Yield { ... },
>     CoroutineDrop,
>     FalseEdge { real_target: BasicBlock, imaginary_target: BasicBlock },
>     FalseUnwind { real_target: BasicBlock, unwind: UnwindAction },
>     InlineAsm { ... },
> }"

Constructor correspondence:
- `.goto target` corresponds to `TerminatorKind::Goto { target, .. }`
  (`loop_hint_attrs` are diagnostic/optimization hints with no operational
  effect).
- `.switchInt discr targets` corresponds to
  `TerminatorKind::SwitchInt { discr, targets }`.
- `.return_` corresponds to `TerminatorKind::Return`.
- `.unreachable` corresponds to `TerminatorKind::Unreachable`.
- `.unwindResume` corresponds to `TerminatorKind::UnwindResume`.
- `.assert cond expected msg target unwind` corresponds to
  `TerminatorKind::Assert { cond, expected, msg, target, unwind }`.
- `.call callee args dst target unwind` corresponds to a direct intra-crate
  `FnDef` `TerminatorKind::Call` whose callee is the captured body
  `Program.bodies[callee]`, executed in a new frame.
- `.coreCall op args dst target unwind` corresponds to a direct `FnDef`
  `TerminatorKind::Call` whose callee is the sysroot `core` function that
  `op` names (Profile v2).
- `.sysrootCall op args dst target unwind` corresponds to a pinned `core::num`
  `FnDef` `TerminatorKind::Call` verified against `core`'s `tcx.instance_mir`
  (Profile v1 and Profile v2).
- `.callNe eqCallee args dst target unwind` corresponds to a direct `FnDef`
  `TerminatorKind::Call` of the provided `core::cmp::PartialEq::ne` method,
  executed as a call to the captured `PartialEq::eq` body
  `Program.bodies[eqCallee]` whose result is negated (Profile v2;
  `library/core/src/cmp.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "fn ne(&self, other: &Rhs) -> bool {
  >     !self.eq(other)
  > }"
- `.callVia via callee args dst target unwind` corresponds to a direct `FnDef`
  `TerminatorKind::Call` of the sysroot function that `via` names, executed
  as the call of the captured body `Program.bodies[callee]` that the
  function's body makes (`CallVia`, Profile v2).
- `.drop place target unwind` corresponds to
  `TerminatorKind::Drop { place, target, unwind, .. }` after drop elaboration
  (Profile v2; `compiler/rustc_middle/src/mir/syntax.rs:744-746`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "After drop elaboration: `Drop` terminators are a complete nop for types
  > that have no drop glue. For other types, `Drop` terminators behave exactly
  > like a call to `core::mem::drop_glue` with a reference to the given
  > place."

  The place is an unprojected local, or `*r` with `r : &mut Vec<T>` or
  `r : &mut Box<P>`; `Trusted.MirSemantics.dropGlueV2` models the drop
  glue.
- `.vtableCall traitId slotIdx args dst target unwind` is a virtual method call
  on a `&dyn Trait` or `&mut dyn Trait` receiver (`args[0]`), corresponding to
  `TerminatorKind::Call` resolved to `rustc_middle::ty::InstanceKind::Virtual`
  at vtable slot `slotIdx` from `TyCtxt::vtable_entries`
  (`Trusted.MirSemantics.evalVtableCallV2`).
- `.callIndirect abi func args dst target unwind` is an indirect call through a
  `MirTy.fnPtr _` operand `func` with call-site calling convention `abi`,
  corresponding to `TerminatorKind::Call` whose callee operand has type
  `TyKind::FnPtr` with an admitted non-variadic non-unwinding ABI
  (`ExternAbi::Rust`, `ExternAbi::C { unwind: false }`, or Linux
  `ExternAbi::System { unwind: false }`)
  (`Trusted.MirSemantics.evalCallIndirectV2`, `evalCallIndirectTb`).
- `.osSync eff args dst target unwind` is a direct `FnDef`
  `TerminatorKind::Call` of the crate-local `unsafe extern "Rust"` futex
  declaration that `eff` names (`FutexEff`), captured only under
  `--concurrent`. No profile executes it yet: every evaluator faults with
  `.unsupported`.
- `.unsupported` represents all other `TerminatorKind` variants
  (`UnwindTerminate`, other `Drop`s, unadmitted-ABI indirect or unverified
  external `Call`, `TailCall`, `Yield`, `CoroutineDrop`, `FalseEdge`,
  `FalseUnwind`, and `InlineAsm`). -/
inductive TerminatorKind where
  | goto (target : BasicBlockId)
  | switchInt (discr : Operand) (targets : SwitchTargets)
  | return_
  | unreachable
  | unwindResume
  | assert (cond : Operand) (expected : Bool) (msg : AssertKind)
      (target : BasicBlockId) (unwind : UnwindAction)
  | call (callee : DefId) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | coreCall (op : CoreCallOp) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | sysrootCall (op : SysrootNumOp) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | callNe (eqCallee : DefId) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | callVia (via : CallVia) (callee : DefId) (args : List Operand)
      (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
  | vtableCall (traitId : Nat) (slotIdx : Nat) (args : List Operand)
      (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
  | callIndirect (abi : CallAbi) (func : Operand) (args : List Operand)
      (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
  | osSync (eff : FutexEff) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | drop (place : Place) (target : BasicBlockId) (unwind : UnwindAction)
  | unsupported

end Trusted.MirAst

end
