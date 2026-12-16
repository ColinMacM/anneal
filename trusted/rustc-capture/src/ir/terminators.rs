// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use serde::Serialize;

use super::{
    body::Body,
    rvalues::{BinOp, Operand, Place},
    serialize::serialize_switch_targets_decimal,
    types::{IntTy, IntWidth, Mutability, Ty, is_unicode_scalar},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AssertKind {
    Overflow { op: BinOp },
    OverflowNeg,
    DivByZero,
    RemByZero,
    BoundsCheck,
    MisalignedPtrDeref,
    NullPtrDeref,
}

/// Reason a MIR `UnwindAction::Terminate` edge aborts execution, matching
/// `rustc_middle::mir::UnwindTerminateReason` in
/// `compiler/rustc_middle/src/mir/syntax.rs` (`rust-lang/rust` commit
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum UnwindTerminateReason {
    Abi,
    InCleanup,
}

/// Unwind action of a captured `Assert`, `Drop`, or `Call`, matching the
/// constructors of `Trusted.MirAst.UnwindAction` 1:1 while preserving rustc's
/// `UnwindTerminateReason` in the capture IR/JSON.
///
/// Upstream `UnwindAction::Continue` is "No action is to be taken. Continue
/// unwinding.", `Unreachable` "Triggers undefined behavior if unwind
/// happens.", `Terminate(UnwindTerminateReason)` "Terminates the execution if
/// unwind happens.", and `Cleanup(BasicBlock)` names "Cleanups to be done."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1027-L1055
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnwindAction {
    Continue,
    Unreachable,
    Terminate { reason: UnwindTerminateReason },
    Cleanup { block: u32 },
}

impl Serialize for UnwindAction {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        match self {
            Self::Continue => serializer.serialize_str("continue"),
            Self::Unreachable => serializer.serialize_str("unreachable"),
            Self::Terminate { reason } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "terminate")?;
                map.serialize_entry("reason", reason)?;
                map.end()
            }
            Self::Cleanup { block } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "cleanup")?;
                map.serialize_entry("block", block)?;
                map.end()
            }
        }
    }
}

impl UnwindAction {
    /// The Lean expression representing this `Trusted.MirAst.UnwindAction`.
    pub fn lean_expr(self) -> String {
        match self {
            Self::Continue => "Trusted.MirAst.UnwindAction.continue_".into(),
            Self::Unreachable => "Trusted.MirAst.UnwindAction.unreachable".into(),
            Self::Terminate { .. } => "Trusted.MirAst.UnwindAction.terminate".into(),
            Self::Cleanup { block } => format!("(Trusted.MirAst.UnwindAction.cleanup {block})"),
        }
    }
}

/// Function calling-convention ABI tag matching `Trusted.MirAst.AbiKind`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AbiKind {
    #[default]
    Rust,
    C {
        unwind: bool,
    },
    System {
        unwind: bool,
    },
}

impl AbiKind {
    pub const fn is_rust(&self) -> bool {
        matches!(self, Self::Rust)
    }

    pub const fn lean_expr(self) -> &'static str {
        match self {
            Self::Rust => "Trusted.MirAst.AbiKind.rust",
            Self::C { unwind: false } => "(Trusted.MirAst.AbiKind.c false)",
            Self::C { unwind: true } => "(Trusted.MirAst.AbiKind.c true)",
            Self::System { unwind: false } => "(Trusted.MirAst.AbiKind.system false)",
            Self::System { unwind: true } => "(Trusted.MirAst.AbiKind.system true)",
        }
    }

    pub const fn lean_call_abi_expr(self) -> &'static str {
        match self {
            Self::Rust => "Trusted.MirAst.CallAbi.rust",
            Self::C { unwind: false } => "(Trusted.MirAst.CallAbi.c false)",
            Self::C { unwind: true } => "(Trusted.MirAst.CallAbi.c true)",
            Self::System { unwind: false } => "(Trusted.MirAst.CallAbi.system false)",
            Self::System { unwind: true } => "(Trusted.MirAst.CallAbi.system true)",
        }
    }
}

/// Futex effect of [`Terminator::OsSync`], matching
/// `Trusted.MirAst.FutexEff` 1:1.
///
/// `extract::calls::os_sync_futex_eff` produces one only under `--concurrent`
/// for a crate-local `unsafe extern "Rust"` declaration whose definition path
/// ends in `sys::futex::futex_wait` or `sys::futex::futex_wake`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FutexEff {
    /// `futex_wait` with parameters `futex: &Atomic<u32>`, `expected: u32`,
    /// and `timeout: Option<u64>`, returning `bool`.
    FutexWait,
    /// `futex_wake` with parameter `futex: &Atomic<u32>`, returning `bool`.
    FutexWake,
}

impl FutexEff {
    pub const fn lean_expr(self) -> &'static str {
        match self {
            Self::FutexWait => "Trusted.MirAst.FutexEff.futexWait",
            Self::FutexWake => "Trusted.MirAst.FutexEff.futexWake",
        }
    }

    /// The exact argument types of the futex declaration that this effect
    /// names. Both capture and IR validation compare against this list, and
    /// the return type is always `bool`.
    pub fn arg_tys(self) -> Vec<Ty> {
        let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
        let futex_ty = Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Atomic { inner: Box::new(u32_ty.clone()) }),
        };
        match self {
            Self::FutexWait => {
                let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
                vec![futex_ty, u32_ty, Ty::Option { elem: Box::new(u64_ty) }]
            }
            Self::FutexWake => vec![futex_ty],
        }
    }
}

/// The closed table of sysroot `core` calls that Profile v2 executes,
/// matching `Trusted.MirAst.CoreCallOp` 1:1. `extract::core_call_op` maps
/// returning entries and `extract::terminator` maps diverging
/// [`Self::PanicAbort`] from pinned `library/core` definitions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CoreCallOp {
    SliceLen,
    SliceGetUncheckedRangeTo,
    SliceGetUncheckedRangeFrom,
    SliceGetUncheckedRange,
    SliceGetUncheckedIndex,
    SliceIndexRange {
        mutability: Mutability,
        elem: Ty,
    },
    SliceIndexRangeFrom {
        mutability: Mutability,
        elem: Ty,
    },
    /// `<[T] as Index<RangeTo<usize>>>::index` and `IndexMut::index_mut`
    /// (also on `[T; N]` receivers).
    SliceIndexRangeTo {
        mutability: Mutability,
        elem: Ty,
    },
    SliceIsEmpty {
        elem: Ty,
    },
    SliceSplitAt {
        mutability: Mutability,
        elem: Ty,
    },
    NumIsMultipleOf(IntTy),
    NumNextMultipleOf(IntTy),
    NumDivCeil(IntTy),
    NumCheckedAdd(IntTy),
    NumCheckedMul(IntTy),
    NumCheckedSub(IntTy),
    NumCheckedShl(IntTy),
    NumSaturatingAdd(IntTy),
    NumSaturatingSub(IntTy),
    NumSaturatingMul(IntTy),
    NumWrappingShl(IntTy),
    NumWrappingShr(IntTy),
    NumRotateLeft(IntTy),
    NumRotateRight(IntTy),
    NumLeadingZeros(IntTy),
    NumCountOnes(IntTy),
    NumTrailingZeros(IntTy),
    NumCountZeros(IntTy),
    NumSwapBytes(IntTy),
    NumReverseBits(IntTy),
    NumToLe(IntTy),
    NumFromLe(IntTy),
    NumToBe(IntTy),
    NumFromBe(IntTy),
    NumNextPowerOfTwo(IntTy),
    NumIsPowerOfTwo(IntTy),
    NonZeroGet(IntTy),
    NonZeroNew(IntTy),
    NonZeroNewUnchecked(IntTy),
    NumOverflowingAdd(IntTy),
    NumOverflowingSub(IntTy),
    NumOverflowingMul(IntTy),
    CmpMin(IntTy),
    CmpMax(IntTy),
    CmpClamp(IntTy),
    MemReplace {
        ty: Ty,
    },
    MemSwap {
        ty: Ty,
    },
    /// `core::mem::ManuallyDrop::<T>::new(value: T) -> ManuallyDrop<T>`.
    ManuallyDropNew {
        ty: Ty,
    },
    /// `core::mem::ManuallyDrop::<T>::into_inner(slot: ManuallyDrop<T>) -> T`.
    ManuallyDropIntoInner {
        ty: Ty,
    },
    /// `<core::mem::ManuallyDrop<T> as Deref>::deref` (`Shared`) or
    /// `<core::mem::ManuallyDrop<T> as DerefMut>::deref_mut` (`Mut`).
    ManuallyDropDeref {
        mutability: Mutability,
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::uninit() -> MaybeUninit<T>`.
    MaybeUninitUninit {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::new(val: T) -> MaybeUninit<T>`.
    MaybeUninitNew {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::zeroed() -> MaybeUninit<T>`.
    MaybeUninitZeroed {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::write(&mut self, val: T) -> &mut T`.
    MaybeUninitWrite {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::as_ptr(&self) -> *const T`.
    MaybeUninitAsPtr {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::as_mut_ptr(&mut self) -> *mut T`.
    MaybeUninitAsMutPtr {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::assume_init(self) -> T`.
    MaybeUninitAssumeInit {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::assume_init_read(&self) -> T`.
    MaybeUninitAssumeInitRead {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::assume_init_ref(&self) -> &T`.
    MaybeUninitAssumeInitRef {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::assume_init_mut(&mut self) -> &mut T`.
    MaybeUninitAssumeInitMut {
        ty: Ty,
    },
    MemSizeOf {
        ty: Ty,
    },
    MemZeroed {
        ty: Ty,
    },
    MemSizeOfVal {
        pointee: Ty,
    },
    StrAsBytes,
    /// `core::fmt::Formatter::write_str(&mut self, s: &str) -> fmt::Result`,
    /// modeled as a 3-way demonic choice (`Ok(())`, `Err(fmt::Error)`, or
    /// panic/abort) after validating `&mut Formatter` and `&str`.
    FmtWriteStr,
    /// `core::intrinsics::simd::simd_splat` or
    /// `core::simd::Simd::<T, N>::splat`.
    SimdSplat {
        ty: Ty,
    },
    /// `core::simd::Simd::<T, N>::from_array`.
    SimdFromArray {
        ty: Ty,
    },
    /// `core::simd::Simd::<T, N>::to_array`.
    SimdToArray {
        ty: Ty,
    },
    PtrCast {
        mutability: Mutability,
    },
    OptionIsSome {
        inner: Ty,
    },
    OptionIsNone {
        inner: Ty,
    },
    OptionTake {
        inner: Ty,
    },
    OptionUnwrap {
        inner: Ty,
    },
    /// `<Result<ok, err> as Try>::branch`.
    TryBranchResult {
        ok: Ty,
        err: Ty,
    },
    /// `<Option<inner> as Try>::branch`.
    TryBranchOption {
        inner: Ty,
    },
    /// `FromResidual<Result<Infallible, err>>::from_residual` for
    /// `Result<ok, err>` (the identity `From` on `err`).
    FromResidualResult {
        ok: Ty,
        err: Ty,
    },
    /// `<Option<inner> as FromResidual<Option<Infallible>>>::from_residual`.
    FromResidualOption {
        inner: Ty,
    },
    DefaultVal {
        ty: Ty,
    },
    RefIntPartialEq {
        int_ty: IntTy,
        is_ne: bool,
    },
    /// `<int as core::cmp::Ord>::cmp(&self, other: &Self) -> Ordering` for
    /// primitive integers (`i8..=i128`, `isize`, `u8..=u128`, `usize`).
    RefIntOrdCmp {
        int_ty: IntTy,
    },
    UnitPartialEq {
        is_ne: bool,
    },
    /// `<T as core::clone::Clone>::clone(&self) -> Self` for primitive `Copy`
    /// scalars (`bool`, `char`, and integer widths).
    ScalarClone {
        ty: Ty,
    },
    PtrAdd {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrSub {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingAdd {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingSub {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrByteOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrByteAdd {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrByteSub {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingByteOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingByteAdd {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingByteSub {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrIsNull {
        mutability: Mutability,
        pointee: Ty,
    },
    /// `core::ptr::null::<T>() -> *const T` (`.shared`) or
    /// `core::ptr::null_mut::<T>() -> *mut T` (`.mut`).
    PtrNull {
        mutability: Mutability,
        pointee: Ty,
    },
    /// `core::ptr::slice_from_raw_parts::<T>(data: *const T, len: usize) -> *const [T]`
    /// (`.shared`) or `core::ptr::slice_from_raw_parts_mut::<T>(data: *mut T, len: usize) -> *mut [T]`
    /// (`.mut`).
    PtrSliceFromRawParts {
        mutability: Mutability,
        elem: Ty,
    },
    PtrIsAligned {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrReadUnaligned {
        mutability: Mutability,
        ty: Ty,
    },
    PtrWriteUnaligned {
        ty: Ty,
    },
    PtrCopyNonoverlapping {
        src_mutability: Mutability,
        elem: Ty,
    },
    PtrCopyFromNonoverlapping {
        elem: Ty,
    },
    PtrRead {
        mutability: Mutability,
        ty: Ty,
    },
    PtrWrite {
        ty: Ty,
    },
    PtrCopy {
        src_mutability: Mutability,
        elem: Ty,
    },
    PtrCopyFrom {
        elem: Ty,
    },
    PtrSwap {
        ty: Ty,
    },
    /// `core::ptr::NonNull::<T>::new_unchecked(ptr: *mut T)`, on the `*mut T`
    /// model of `NonNull<T>` (`extract::non_null_core_call_op`).
    NonNullNewUnchecked {
        pointee: Ty,
    },
    /// `core::ptr::write_bytes<T>(dst: *mut T, val: u8, count: usize)` and
    /// `<*mut T>::write_bytes(self, val: u8, count: usize)`.
    PtrWriteBytes {
        ty: Ty,
    },
    /// `<*const T>::cast_mut(self) -> *mut T`.
    PtrCastMut {
        pointee: Ty,
    },
    /// `<*mut T>::cast_const(self) -> *const T`.
    PtrCastConst {
        pointee: Ty,
    },
    /// `core::ptr::NonNull::<T>::dangling() -> NonNull<T>` (on the `*mut T`
    /// model of `NonNull<T>`) and `core::ptr::dangling_mut<T>() -> *mut T`.
    NonNullDangling {
        pointee: Ty,
    },
    /// `core::ptr::eq<T>(a: *const T, b: *const T) -> bool`.
    RawPtrEq {
        pointee: Ty,
    },
    /// `core::slice::<impl [T]>::as_ptr(&self) -> *const T`.
    SliceAsPtr {
        elem: Ty,
    },
    /// `core::slice::<impl [T]>::as_mut_ptr(&mut self) -> *mut T`.
    SliceAsMutPtr {
        elem: Ty,
    },
    /// `core::slice::from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T]`.
    SliceFromRawParts {
        elem: Ty,
    },
    /// `core::slice::from_raw_parts_mut<'a, T>(data: *mut T, len: usize) -> &'a mut [T]`.
    SliceFromRawPartsMut {
        elem: Ty,
    },
    UsizeUncheckedSub,
    IntToLeBytes {
        int_ty: IntTy,
    },
    IntFromLeBytes {
        int_ty: IntTy,
    },
    IntToBeBytes {
        int_ty: IntTy,
    },
    IntFromBeBytes {
        int_ty: IntTy,
    },
    IntToNeBytes {
        int_ty: IntTy,
    },
    IntFromNeBytes {
        int_ty: IntTy,
    },
    ArrayEq {
        elem: Ty,
        len: usize,
    },
    VecNew {
        elem: Ty,
    },
    VecWithCapacity {
        elem: Ty,
    },
    VecLen,
    VecPush,
    VecResize,
    VecExtendFromSlice,
    VecIndex,
    VecIndexMut,
    VecDeref,
    VecDerefMut,
    VecReserve,
    BoxFromVec,
    BoxDeref,
    BoxDerefMut,
    BoxClone,
    BoxNew {
        pointee: Ty,
    },
    PanicAbort,
    PartialEqNe {
        ty: Ty,
    },
    MemAlignOfVal {
        pointee: Ty,
    },
    /// `core::slice::<impl [T]>::copy_from_slice(&mut self, src: &[T])`.
    SliceCopyFromSlice {
        elem: Ty,
    },
    /// `core::slice::<impl [T]>::copy_within::<R>` for `R` one of
    /// `Range<usize>`, `RangeFrom<usize>`, and `RangeTo<usize>`.
    SliceCopyWithin {
        elem: Ty,
    },
    /// `core::slice::<impl [T]>::fill(&mut self, value: T)` for a primitive
    /// scalar `T`.
    SliceFill {
        elem: Ty,
    },
    /// `core::mem::take::<T>(dest: &mut T) -> T` for a `T` whose `Default`
    /// is provided by `core` (integers, `bool`, `Option<_>`).
    MemTake {
        ty: Ty,
    },
    /// `core::mem::align_of::<T>() -> usize`.
    MemAlignOf {
        ty: Ty,
    },
    /// `core::mem::forget::<T>(t: T)` for a `T` that owns no heap buffer.
    MemForget {
        ty: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::new(value: T) -> UnsafeCell<T>`
    /// (Profile v3 TB).
    UnsafeCellNew {
        inner: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::get(&self) -> *mut T` (Profile v3 TB).
    UnsafeCellGet {
        inner: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::raw_get(this: *const Self) -> *mut T`
    /// (Profile v3 TB).
    UnsafeCellRawGet {
        inner: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::get_mut(&mut self) -> &mut T`
    /// (Profile v3 TB).
    UnsafeCellGetMut {
        inner: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::into_inner(self) -> T` (Profile v3 TB).
    UnsafeCellIntoInner {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::new(value: T) -> Cell<T>` (Profile v3 TB).
    CellNew {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::as_ptr(&self) -> *mut T` (Profile v3 TB).
    CellAsPtr {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::get(&self) -> T` (Profile v3 TB).
    CellGet {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::set(&self, val: T)` (Profile v3 TB).
    CellSet {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::replace(&self, val: T) -> T` (Profile v3 TB).
    CellReplace {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::get_mut(&mut self) -> &mut T` (Profile v3 TB).
    CellGetMut {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::into_inner(self) -> T` (Profile v3 TB).
    CellIntoInner {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::new(v: T) -> Atomic<T>`.
    AtomicNew {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::load(&self, order: Ordering) -> T`.
    AtomicLoad {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::store(&self, val: T, order: Ordering)`.
    AtomicStore {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::swap(&self, val: T, order: Ordering) -> T`.
    AtomicSwap {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::compare_exchange`.
    AtomicCompareExchange {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::compare_exchange_weak`.
    AtomicCompareExchangeWeak {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_add`.
    AtomicFetchAdd {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_sub`.
    AtomicFetchSub {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_and`.
    AtomicFetchAnd {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_or`.
    AtomicFetchOr {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_xor`.
    AtomicFetchXor {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_max`.
    AtomicFetchMax {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_min`.
    AtomicFetchMin {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::as_ptr(&self) -> *mut T`.
    AtomicAsPtr {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::get_mut(&mut self) -> &mut T`.
    AtomicGetMut {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::into_inner(self) -> T`.
    AtomicIntoInner {
        inner: Ty,
    },
    /// `core::sync::atomic::fence(order: Ordering)`.
    AtomicFence,
    /// `core::sync::atomic::compiler_fence(order: Ordering)`.
    AtomicCompilerFence,
    /// `core::hint::spin_loop()`.
    SpinLoop,
    /// `core::result::Result::<T, E>::is_ok(&self) -> bool`.
    ResultIsOk {
        ok_ty: Ty,
        err_ty: Ty,
    },
    /// `core::result::Result::<T, E>::is_err(&self) -> bool`.
    ResultIsErr {
        ok_ty: Ty,
        err_ty: Ty,
    },
    /// `core::convert::num::<impl From<Src> for Dst>::from(small: Src) -> Dst`
    /// for a lossless integer widening ([`int_widen_lossless`]).
    IntFromWiden {
        src: IntTy,
        dst: IntTy,
    },
    /// `core::ops::range::RangeInclusive::<Idx>::new(start: Idx, end: Idx)`.
    RangeInclusiveNew {
        idx: Ty,
    },
    /// `core::str::<impl str>::as_ptr(&self) -> *const u8`.
    StrAsPtr,
    /// `<[T; N] as core::clone::Clone>::clone(&self) -> [T; N]` for
    /// pointer-free `TrivialClone` data `T`.
    ArrayCopyClone {
        elem: Ty,
        len: usize,
    },
    /// `core::str::<impl str>::trim_end_matches::<char>(&self, pat: char) ->
    /// &str`.
    StrTrimEndMatchesChar,
}

/// Whether every value of `src` is a value of `dst`, so that
/// `<dst as From<src>>::from` is a lossless widening (matching
/// `Trusted.MirSemantics.intWidenLosslessV2`): a same-signedness widening
/// needs at least as many bits, and an unsigned-to-signed widening strictly
/// more.
pub fn int_widen_lossless(src: IntTy, dst: IntTy) -> bool {
    let (src_bits, dst_bits) = (src.width.bits(), dst.width.bits());
    if src.signed == dst.signed { src_bits <= dst_bits } else { !src.signed && src_bits < dst_bits }
}

/// A `core::num` arithmetic method that Profile v1 calls through its pinned
/// sysroot body (`Trusted.MirAst.SysrootNumKind`). Profile v2 instead models
/// its `core` calls atomically through [`CoreCallOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SysrootNumKind {
    UncheckedAdd,
    UncheckedSub,
    UncheckedMul,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct SysrootNumOp {
    pub kind: SysrootNumKind,
    pub ty: IntTy,
}

/// How a [`Terminator::CallVia`] reaches its captured callee
/// (`Trusted.MirAst.CallVia`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CallVia {
    /// `<&A as PartialEq<&B>>::{eq, ne}`, calling `A::eq` (or an overriding
    /// `A::ne`) with the two dereferenced arguments; `negate` negates the
    /// result for the provided `ne`.
    RefPartialEq { negate: bool },
    /// `<Box<T> as Clone>::clone` for a crate-local `T = pointee` that is not
    /// `TrivialClone`, calling `T::clone` with `&**self` between allocating
    /// the box and writing the result into it.
    BoxClone { pointee: Ty },
    /// `PartialOrd`'s provided `lt` (`greater = false`, `or_equal = false`),
    /// `le` (`false`, `true`), `gt` (`true`, `false`), or `ge` (`true`, `true`)
    /// for `Self = Rhs = A` with a crate-local `A`, calling `A::partial_cmp`
    /// with the two arguments unchanged and mapping its `Option<Ordering>` to
    /// a `bool`.
    PartialOrd { greater: bool, or_equal: bool },
}

/// A single virtual method slot inside [`VTableDesc`]
/// (`Trusted.MirAst.VTableMethodEntry`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VTableMethodEntry {
    pub slot_idx: usize,
    pub callee: usize,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub requires_mut: bool,
}

/// Static vtable descriptor for one `(trait_id, concrete_ty)` pair
/// (`Trusted.MirAst.VTableDesc`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VTableDesc {
    pub trait_id: u32,
    pub concrete_ty: Ty,
    pub size: usize,
    pub align_log2: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub methods: Vec<VTableMethodEntry>,
}

impl VTableDesc {
    pub(super) fn ast_nodes(&self) -> usize {
        4 + self.concrete_ty.ast_nodes() + self.methods.len() * 3
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Terminator {
    Goto {
        block: u32,
    },
    SwitchInt {
        operand: Operand,
        #[serde(serialize_with = "serialize_switch_targets_decimal")]
        targets: Vec<(u128, u32)>,
        otherwise: u32,
    },
    Assert {
        cond: Operand,
        expected: bool,
        msg: AssertKind,
        target: u32,
        unwind: UnwindAction,
    },
    CoreCall {
        op: CoreCallOp,
        args: Vec<Operand>,
        dst: Place,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    Call {
        callee: usize,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    SysrootCall {
        op: SysrootNumOp,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// Call to `core::cmp::PartialEq::ne`'s default body on a crate-local
    /// type whose `PartialEq` impl does not override `ne`, executed as a call
    /// to that impl's `eq` (`Program::bodies[eq_callee]`) whose result is
    /// negated. Like [`Terminator::Call`], it is resolved from a crate-local
    /// callee when the program is assembled.
    CallNe {
        eq_callee: usize,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// Call of the sysroot function that `via` names, executed as the call
    /// of `Program::bodies[callee]` that its body makes. Like
    /// [`Terminator::Call`], it is resolved from a crate-local callee when the
    /// program is assembled.
    CallVia {
        via: CallVia,
        callee: usize,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// Dynamic dispatch through a trait-object vtable slot
    /// (`Trusted.MirAst.TerminatorKind.vtableCall`).
    VtableCall {
        trait_id: u32,
        slot_idx: usize,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// Indirect call through a `Ty::FnPtr` operand
    /// (`Trusted.MirAst.TerminatorKind.callIndirect`).
    CallIndirect {
        #[serde(default, skip_serializing_if = "AbiKind::is_rust")]
        abi: AbiKind,
        func: Operand,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// OS synchronization call to an authenticated crate-local futex
    /// declaration (`Trusted.MirAst.TerminatorKind.osSync`), admitted only
    /// under `AliasingMode::ConcurrentV2`.
    OsSync {
        eff: FutexEff,
        args: Vec<Operand>,
        dst: Place,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// `Drop` of an unprojected local or `*r` dereference (`r: &mut Vec<T>` or
    /// `&mut Box<P>`) whose drop glue is admitted in Profile v2.
    Drop {
        place: Place,
        target: u32,
        unwind: UnwindAction,
    },
    Ret,
    Unreachable,
    UnwindResume,
    Unsupported,
}

/// Pairwise local-disjointness of `.move` call operands and `dst`, allowing
/// projected `.copyPlace` operands while rejecting projected `.movePlace`,
/// duplicate `.move` locals, and `dst` aliasing a `.move` local — matching
/// `Trusted.MirSemantics.moveDefinitelyDisjoint` 1:1.
pub(super) fn check_move_definitely_disjoint(args: &[Operand], dst: u32) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for arg in args {
        match arg {
            Operand::Move { local } if !seen.insert(*local) => {
                return Err(format!("duplicate Move operand local _{local} in call"));
            }
            Operand::MovePlace { .. } => {
                return Err("projected MovePlace operand is unsupported in call".into());
            }
            _ => {}
        }
    }
    if !seen.insert(dst) {
        return Err(format!("call destination _{dst} aliases a Move operand"));
    }
    Ok(())
}

/// Pairwise local-disjointness of `.move` call operands and `dst`, matching
/// `Trusted.MirSemantics.moveDefinitelyDisjoint`.
pub(super) fn check_move_disjoint(args: &[Operand], dst: u32) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for arg in args {
        match arg {
            Operand::Move { local } if !seen.insert(*local) => {
                return Err(format!("duplicate Move operand local _{local} in call"));
            }
            Operand::CopyPlace { .. } | Operand::MovePlace { .. } => {
                return Err("call operands must be unprojected locals or constants".into());
            }
            _ => {}
        }
    }
    if !seen.insert(dst) {
        return Err(format!("call destination _{dst} aliases a Move operand"));
    }
    Ok(())
}

/// Check a [`Terminator::CallVia`] against its resolved callee, mirroring
/// the static checks of `Trusted.MirSemantics.evalCallViaV2`.
pub(super) fn check_call_via_callee(
    local_tys: &[Ty],
    via: &CallVia,
    args: &[Operand],
    dst: u32,
    callee_body: &Body,
) -> Result<(), String> {
    let arg_ty = |op: &Operand| match op {
        Operand::Copy { local } | Operand::Move { local } => {
            local_tys.get(*local as usize).cloned()
        }
        Operand::Constant { ty, .. } => Some(ty.clone()),
        Operand::CopyPlace { .. } | Operand::MovePlace { .. } => None,
    };
    let params = callee_body.local_tys.iter().skip(1).take(callee_body.arg_count);
    match via {
        // `A::eq(&A, &A) -> bool` (or an overriding `A::ne`), called with the
        // `&A`s that the two `&&A` arguments point to.
        CallVia::RefPartialEq { .. } => {
            let derefed: Vec<Option<Ty>> = args
                .iter()
                .map(|op| match arg_ty(op) {
                    Some(Ty::Ref { mutability: Mutability::Shared, pointee }) => Some(*pointee),
                    _ => None,
                })
                .collect();
            let params: Vec<Option<Ty>> = params.cloned().map(Some).collect();
            if derefed != params
                || callee_body.local_tys[0] != Ty::Bool
                || local_tys.get(dst as usize) != Some(&Ty::Bool)
            {
                return Err(format!(
                    "reference PartialEq call of {} with {derefed:?} disagrees with its \
                     signature",
                    callee_body.identity
                ));
            }
        }
        // `A::partial_cmp(&A, &A) -> Option<Ordering>`, called with the two
        // `&A` arguments unchanged.
        CallVia::PartialOrd { .. } => {
            let arg_tys: Vec<Option<Ty>> = args.iter().map(arg_ty).collect();
            let params: Vec<Option<Ty>> = params.cloned().map(Some).collect();
            if arg_tys != params
                || callee_body.local_tys[0].adt_option_payload() != Some(&Ty::Ordering)
                || local_tys.get(dst as usize) != Some(&Ty::Bool)
            {
                return Err(format!(
                    "PartialOrd comparison call of {} with {arg_tys:?} disagrees with its \
                     signature",
                    callee_body.identity
                ));
            }
        }
        // `T::clone(&T) -> T`, called with `&**self`.
        CallVia::BoxClone { pointee } => {
            let param =
                Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee.clone()) };
            let params: Vec<&Ty> = params.collect();
            if params != [&param] || callee_body.local_tys[0] != *pointee {
                return Err(format!(
                    "Box::clone call of {} disagrees with its signature",
                    callee_body.identity
                ));
            }
        }
    }
    Ok(())
}

impl Terminator {
    pub(super) fn ast_nodes(&self) -> usize {
        match self {
            Self::Goto { .. }
            | Self::Ret
            | Self::Unreachable
            | Self::UnwindResume
            | Self::Unsupported => 1,
            Self::SwitchInt { operand, targets, .. } => 2 + operand.ast_nodes() + targets.len(),
            Self::Assert { cond, .. } => 2 + cond.ast_nodes(),
            Self::CoreCall { op, args, dst, .. } => {
                let op_nodes = match op {
                    CoreCallOp::PtrAdd { pointee, .. }
                    | CoreCallOp::PtrOffset { pointee, .. }
                    | CoreCallOp::PtrSub { pointee, .. }
                    | CoreCallOp::PtrWrappingOffset { pointee, .. }
                    | CoreCallOp::PtrWrappingAdd { pointee, .. }
                    | CoreCallOp::PtrWrappingSub { pointee, .. }
                    | CoreCallOp::PtrByteOffset { pointee, .. }
                    | CoreCallOp::PtrByteAdd { pointee, .. }
                    | CoreCallOp::PtrByteSub { pointee, .. }
                    | CoreCallOp::PtrWrappingByteOffset { pointee, .. }
                    | CoreCallOp::PtrWrappingByteAdd { pointee, .. }
                    | CoreCallOp::PtrWrappingByteSub { pointee, .. }
                    | CoreCallOp::MemSizeOfVal { pointee }
                    | CoreCallOp::PtrIsNull { pointee, .. }
                    | CoreCallOp::PtrNull { pointee, .. }
                    | CoreCallOp::PtrIsAligned { pointee, .. }
                    | CoreCallOp::NonNullNewUnchecked { pointee }
                    | CoreCallOp::PtrCastMut { pointee }
                    | CoreCallOp::PtrCastConst { pointee }
                    | CoreCallOp::NonNullDangling { pointee }
                    | CoreCallOp::RawPtrEq { pointee }
                    | CoreCallOp::MemAlignOfVal { pointee }
                    | CoreCallOp::BoxNew { pointee } => 1 + pointee.ast_nodes(),
                    CoreCallOp::SliceIndexRange { elem, .. }
                    | CoreCallOp::SliceIndexRangeFrom { elem, .. }
                    | CoreCallOp::SliceIndexRangeTo { elem, .. }
                    | CoreCallOp::SliceCopyFromSlice { elem }
                    | CoreCallOp::SliceCopyWithin { elem }
                    | CoreCallOp::SliceFill { elem }
                    | CoreCallOp::SliceIsEmpty { elem }
                    | CoreCallOp::SliceSplitAt { elem, .. }
                    | CoreCallOp::SliceAsPtr { elem }
                    | CoreCallOp::SliceAsMutPtr { elem }
                    | CoreCallOp::SliceFromRawParts { elem }
                    | CoreCallOp::SliceFromRawPartsMut { elem }
                    | CoreCallOp::PtrCopyNonoverlapping { elem, .. }
                    | CoreCallOp::PtrCopyFromNonoverlapping { elem }
                    | CoreCallOp::PtrSliceFromRawParts { elem, .. }
                    | CoreCallOp::PtrCopy { elem, .. }
                    | CoreCallOp::PtrCopyFrom { elem }
                    | CoreCallOp::ArrayEq { elem, .. }
                    | CoreCallOp::ArrayCopyClone { elem, .. }
                    | CoreCallOp::VecNew { elem }
                    | CoreCallOp::VecWithCapacity { elem } => 1 + elem.ast_nodes(),
                    CoreCallOp::MemReplace { ty }
                    | CoreCallOp::MemSwap { ty }
                    | CoreCallOp::ManuallyDropNew { ty }
                    | CoreCallOp::ManuallyDropIntoInner { ty }
                    | CoreCallOp::ManuallyDropDeref { ty, .. }
                    | CoreCallOp::MaybeUninitUninit { ty }
                    | CoreCallOp::MaybeUninitNew { ty }
                    | CoreCallOp::MaybeUninitZeroed { ty }
                    | CoreCallOp::MaybeUninitWrite { ty }
                    | CoreCallOp::MaybeUninitAsPtr { ty }
                    | CoreCallOp::MaybeUninitAsMutPtr { ty }
                    | CoreCallOp::MaybeUninitAssumeInit { ty }
                    | CoreCallOp::MaybeUninitAssumeInitRead { ty }
                    | CoreCallOp::MaybeUninitAssumeInitRef { ty }
                    | CoreCallOp::MaybeUninitAssumeInitMut { ty }
                    | CoreCallOp::MemSizeOf { ty }
                    | CoreCallOp::MemTake { ty }
                    | CoreCallOp::MemAlignOf { ty }
                    | CoreCallOp::MemForget { ty }
                    | CoreCallOp::MemZeroed { ty }
                    | CoreCallOp::SimdSplat { ty }
                    | CoreCallOp::SimdFromArray { ty }
                    | CoreCallOp::SimdToArray { ty }
                    | CoreCallOp::RangeInclusiveNew { idx: ty }
                    | CoreCallOp::PtrReadUnaligned { ty, .. }
                    | CoreCallOp::PtrWriteUnaligned { ty }
                    | CoreCallOp::PtrRead { ty, .. }
                    | CoreCallOp::PtrWrite { ty }
                    | CoreCallOp::PtrSwap { ty }
                    | CoreCallOp::PtrWriteBytes { ty }
                    | CoreCallOp::PartialEqNe { ty }
                    | CoreCallOp::DefaultVal { ty }
                    | CoreCallOp::ScalarClone { ty } => 1 + ty.ast_nodes(),
                    CoreCallOp::OptionIsSome { inner }
                    | CoreCallOp::OptionIsNone { inner }
                    | CoreCallOp::OptionTake { inner }
                    | CoreCallOp::OptionUnwrap { inner }
                    | CoreCallOp::TryBranchOption { inner }
                    | CoreCallOp::FromResidualOption { inner }
                    | CoreCallOp::UnsafeCellNew { inner }
                    | CoreCallOp::UnsafeCellGet { inner }
                    | CoreCallOp::UnsafeCellRawGet { inner }
                    | CoreCallOp::UnsafeCellGetMut { inner }
                    | CoreCallOp::UnsafeCellIntoInner { inner }
                    | CoreCallOp::CellNew { inner }
                    | CoreCallOp::CellAsPtr { inner }
                    | CoreCallOp::CellGet { inner }
                    | CoreCallOp::CellSet { inner }
                    | CoreCallOp::CellReplace { inner }
                    | CoreCallOp::CellGetMut { inner }
                    | CoreCallOp::CellIntoInner { inner }
                    | CoreCallOp::AtomicNew { inner }
                    | CoreCallOp::AtomicLoad { inner }
                    | CoreCallOp::AtomicStore { inner }
                    | CoreCallOp::AtomicSwap { inner }
                    | CoreCallOp::AtomicCompareExchange { inner }
                    | CoreCallOp::AtomicCompareExchangeWeak { inner }
                    | CoreCallOp::AtomicFetchAdd { inner }
                    | CoreCallOp::AtomicFetchSub { inner }
                    | CoreCallOp::AtomicFetchAnd { inner }
                    | CoreCallOp::AtomicFetchOr { inner }
                    | CoreCallOp::AtomicFetchXor { inner }
                    | CoreCallOp::AtomicFetchMax { inner }
                    | CoreCallOp::AtomicFetchMin { inner }
                    | CoreCallOp::AtomicAsPtr { inner }
                    | CoreCallOp::AtomicGetMut { inner }
                    | CoreCallOp::AtomicIntoInner { inner } => 1 + inner.ast_nodes(),
                    CoreCallOp::TryBranchResult { ok, err }
                    | CoreCallOp::FromResidualResult { ok, err }
                    | CoreCallOp::ResultIsOk { ok_ty: ok, err_ty: err }
                    | CoreCallOp::ResultIsErr { ok_ty: ok, err_ty: err } => {
                        1 + ok.ast_nodes() + err.ast_nodes()
                    }
                    CoreCallOp::SliceLen
                    | CoreCallOp::SliceGetUncheckedRangeTo
                    | CoreCallOp::SliceGetUncheckedRangeFrom
                    | CoreCallOp::SliceGetUncheckedRange
                    | CoreCallOp::SliceGetUncheckedIndex
                    | CoreCallOp::NumIsMultipleOf(_)
                    | CoreCallOp::NumNextMultipleOf(_)
                    | CoreCallOp::NumDivCeil(_)
                    | CoreCallOp::NumCheckedAdd(_)
                    | CoreCallOp::NumCheckedMul(_)
                    | CoreCallOp::NumCheckedSub(_)
                    | CoreCallOp::NumCheckedShl(_)
                    | CoreCallOp::NumSaturatingAdd(_)
                    | CoreCallOp::NumSaturatingSub(_)
                    | CoreCallOp::NumSaturatingMul(_)
                    | CoreCallOp::NumWrappingShl(_)
                    | CoreCallOp::NumWrappingShr(_)
                    | CoreCallOp::NumRotateLeft(_)
                    | CoreCallOp::NumRotateRight(_)
                    | CoreCallOp::NumLeadingZeros(_)
                    | CoreCallOp::NumCountOnes(_)
                    | CoreCallOp::NumTrailingZeros(_)
                    | CoreCallOp::NumCountZeros(_)
                    | CoreCallOp::NumSwapBytes(_)
                    | CoreCallOp::NumReverseBits(_)
                    | CoreCallOp::NumToLe(_)
                    | CoreCallOp::NumFromLe(_)
                    | CoreCallOp::NumToBe(_)
                    | CoreCallOp::NumFromBe(_)
                    | CoreCallOp::NumNextPowerOfTwo(_)
                    | CoreCallOp::NumIsPowerOfTwo(_)
                    | CoreCallOp::NonZeroGet(_)
                    | CoreCallOp::NonZeroNew(_)
                    | CoreCallOp::NonZeroNewUnchecked(_)
                    | CoreCallOp::NumOverflowingAdd(_)
                    | CoreCallOp::NumOverflowingSub(_)
                    | CoreCallOp::NumOverflowingMul(_)
                    | CoreCallOp::CmpMin(_)
                    | CoreCallOp::CmpMax(_)
                    | CoreCallOp::CmpClamp(_)
                    | CoreCallOp::UsizeUncheckedSub
                    | CoreCallOp::IntToLeBytes { .. }
                    | CoreCallOp::IntFromLeBytes { .. }
                    | CoreCallOp::IntToBeBytes { .. }
                    | CoreCallOp::IntFromBeBytes { .. }
                    | CoreCallOp::IntToNeBytes { .. }
                    | CoreCallOp::IntFromNeBytes { .. }
                    | CoreCallOp::StrAsBytes
                    | CoreCallOp::FmtWriteStr
                    | CoreCallOp::PtrCast { .. }
                    | CoreCallOp::PanicAbort
                    | CoreCallOp::VecLen
                    | CoreCallOp::VecPush
                    | CoreCallOp::VecResize
                    | CoreCallOp::VecExtendFromSlice
                    | CoreCallOp::VecIndex
                    | CoreCallOp::VecIndexMut
                    | CoreCallOp::VecDeref
                    | CoreCallOp::VecDerefMut
                    | CoreCallOp::VecReserve
                    | CoreCallOp::BoxFromVec
                    | CoreCallOp::BoxDeref
                    | CoreCallOp::BoxDerefMut
                    | CoreCallOp::BoxClone
                    | CoreCallOp::RefIntPartialEq { .. }
                    | CoreCallOp::RefIntOrdCmp { .. }
                    | CoreCallOp::UnitPartialEq { .. }
                    | CoreCallOp::AtomicFence
                    | CoreCallOp::AtomicCompilerFence
                    | CoreCallOp::SpinLoop
                    | CoreCallOp::IntFromWiden { .. }
                    | CoreCallOp::StrAsPtr
                    | CoreCallOp::StrTrimEndMatchesChar => 1,
                };
                1 + op_nodes + args.iter().map(Operand::ast_nodes).sum::<usize>() + dst.ast_nodes()
            }
            Self::Call { args, .. }
            | Self::SysrootCall { args, .. }
            | Self::CallNe { args, .. } => 2 + args.iter().map(Operand::ast_nodes).sum::<usize>(),
            Self::CallVia { args, .. } | Self::VtableCall { args, .. } => {
                3 + args.iter().map(Operand::ast_nodes).sum::<usize>()
            }
            Self::CallIndirect { func, args, .. } => {
                2 + func.ast_nodes() + args.iter().map(Operand::ast_nodes).sum::<usize>()
            }
            Self::OsSync { args, dst, .. } => {
                2 + args.iter().map(Operand::ast_nodes).sum::<usize>() + dst.ast_nodes()
            }
            Self::Drop { place, .. } => 2 + place.ast_nodes(),
        }
    }

    pub(crate) fn try_visit_fn_ptr_callees_mut<E>(
        &mut self,
        f: &mut impl FnMut(&mut usize) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::SwitchInt { operand, .. } => operand.try_visit_fn_ptr_callees_mut(f),
            Self::Assert { cond, .. } => cond.try_visit_fn_ptr_callees_mut(f),
            Self::CoreCall { args, .. }
            | Self::OsSync { args, .. }
            | Self::Call { args, .. }
            | Self::SysrootCall { args, .. }
            | Self::CallNe { args, .. }
            | Self::CallVia { args, .. }
            | Self::VtableCall { args, .. } => {
                for a in args {
                    a.try_visit_fn_ptr_callees_mut(f)?;
                }
                Ok(())
            }
            Self::CallIndirect { func, args, .. } => {
                func.try_visit_fn_ptr_callees_mut(f)?;
                for a in args {
                    a.try_visit_fn_ptr_callees_mut(f)?;
                }
                Ok(())
            }
            Self::Goto { .. }
            | Self::Drop { .. }
            | Self::Ret
            | Self::Unreachable
            | Self::UnwindResume
            | Self::Unsupported => Ok(()),
        }
    }

    pub(crate) fn for_each_fn_ptr_callee(&self, f: &mut impl FnMut(usize)) {
        match self {
            Self::SwitchInt { operand, .. } => operand.for_each_fn_ptr_callee(f),
            Self::Assert { cond, .. } => cond.for_each_fn_ptr_callee(f),
            Self::CoreCall { args, .. }
            | Self::OsSync { args, .. }
            | Self::Call { args, .. }
            | Self::SysrootCall { args, .. }
            | Self::CallNe { args, .. }
            | Self::CallVia { args, .. }
            | Self::VtableCall { args, .. } => {
                for a in args {
                    a.for_each_fn_ptr_callee(f);
                }
            }
            Self::CallIndirect { func, args, .. } => {
                func.for_each_fn_ptr_callee(f);
                for a in args {
                    a.for_each_fn_ptr_callee(f);
                }
            }
            Self::Goto { .. }
            | Self::Drop { .. }
            | Self::Ret
            | Self::Unreachable
            | Self::UnwindResume
            | Self::Unsupported => {}
        }
    }
}

/// Check static operand and case-value typing for [`Terminator::SwitchInt`],
/// matching `Trusted.MirSemantics.evalTerminator`.
pub(super) fn check_switch_targets(discr_ty: &Ty, targets: &[(u128, u32)]) -> Result<(), String> {
    match discr_ty {
        Ty::Int(ity) => {
            let mask = ity.width.mask();
            for &(val, _) in targets {
                if val > mask {
                    return Err(format!(
                        "SwitchInt case {val:#x} exceeds {}-bit operand width",
                        ity.width.bits()
                    ));
                }
            }
            Ok(())
        }
        Ty::Bool => {
            for &(val, _) in targets {
                if val > 1 {
                    return Err(format!("invalid Boolean SwitchInt case {val:#x}"));
                }
            }
            Ok(())
        }
        Ty::Char => {
            for &(val, _) in targets {
                if !is_unicode_scalar(val) {
                    return Err(format!(
                        "invalid char SwitchInt case {val:#x}: outside Unicode scalar range"
                    ));
                }
            }
            Ok(())
        }
        Ty::OverflowPair(_) => {
            if targets.is_empty() {
                Ok(())
            } else {
                Err("non-empty SwitchInt branches on overflow-pair tuple are unsupported".into())
            }
        }
        Ty::Unit
        | Ty::Never
        | Ty::Ordering
        | Ty::Enum(_)
        | Ty::Struct(_)
        | Ty::Union(_)
        | Ty::Array { .. }
        | Ty::Tuple { .. }
        | Ty::Ref { .. }
        | Ty::RawPtr { .. }
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::FmtFormatter
        | Ty::Simd { .. }
        | Ty::Vec { .. }
        | Ty::Box { .. }
        | Ty::RangeTo { .. }
        | Ty::RangeFrom { .. }
        | Ty::Range { .. }
        | Ty::Option { .. }
        | Ty::RecAdt { .. }
        | Ty::RecSelf { .. }
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::DynTrait { .. }
        | Ty::DynMetadata { .. }
        | Ty::FnDef { .. }
        | Ty::FnPtr { .. }
        | Ty::AdtEnum(_)
        | Ty::UnsafeCell { .. }
        | Ty::Atomic { .. } => {
            Err(format!("SwitchInt operand type {discr_ty:?} is not primitive-switchable"))
        }
    }
}
