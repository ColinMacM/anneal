// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `core::ptr::NonNull<T>` as the first-class type [`ir::Ty::NonNull`], and
//! the `NonNull` constructors and conversions in the closed
//! [`ir::CoreCallOp`] table.
//!
//! `NonNull<T>` is "`*mut T` but non-zero and covariant", a
//! `#[repr(transparent)]` wrapper of a non-null `*const T`
//! (`library/core/src/ptr/non_null.rs:12,71-76`, `rust-lang/rust`
//! `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
//!
//! > #[repr(transparent)]
//! > #[rustc_nonnull_optimization_guaranteed]
//! > #[rustc_diagnostic_item = "NonNull"]
//! > pub struct NonNull<T: PointeeSized> {
//! >     pointer: crate::pattern_type!(*const T is !null),
//! > }
//!
//! Capture lowers a `NonNull<T>` to [`ir::Ty::NonNull`]
//! (`Trusted.MirAst.MirTy.nonNull`) wherever it occurs ([`non_null_ty`]): as
//! the type of a local, a struct field, or an `Option` payload. The model
//! type has the layout and values of `*mut T` and carries the non-null
//! invariant itself (`Trusted.MirSemantics.checkValV2`, `decodeValV2`), so
//! `Option<NonNull<T>>` is `Option` of it with the null-pointer niche
//! (`Trusted.MirSemantics.layoutOfTyV2`). Where the type may occur is decided
//! by the same admission rules as a raw pointer
//! ([`ir::Ty::is_supported_v2_local`]): it is not a pointee of a reference or
//! raw pointer in Profile v2, and a body holding both a reference and a
//! `NonNull` is refused outside Profile v3 Tree Borrows
//! (`ir::validate_local_tys_with_exemptions`).
//!
//! The producers of a new `NonNull` value are the calls classified by
//! [`non_null_core_call_op`] (`new_unchecked`, whose null argument is UB in
//! the model, `new`, `cast`, `add`, and `slice_from_raw_parts`) and
//! equal-width `transmute`s from a raw pointer or `NonNull` (as the sysroot
//! slice iterators that `crate::sysroot_mono` extracts perform), which decode
//! the result at `MirTy.nonNull` and so fault on null.
//! [`check_non_null_rvalue`] refuses every other cast that would build one,
//! constants of `NonNull` type are refused, and `core_call_op` refuses
//! `mem::zeroed::<NonNull<T>>()`.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};

use crate::extract::Result;
use crate::extract::atomic::raw_ptr_pointee_ty;
use crate::extract::types::{RecVisit, current_aliasing_mode, ty_in};
use crate::ir;
pub(crate) use crate::mir_shared::check_non_null_rvalue;

use super::is_nonnull_ptr_ty;

/// Lower `t` to [`ir::Ty::NonNull`] if it is sysroot `core::ptr::NonNull<T>`
/// (pinned by [`is_nonnull_ptr_ty`]), or return `None`.
///
/// `types::ty_in` calls this for every type position. The pointee is
/// translated as a raw-pointer pointee, which admits an atomic (see
/// `extract::atomic`) and otherwise goes through `types::ty_in`. `NonNull<T>`
/// must be `#[repr(transparent)]` and have exactly `*mut T`'s `rustc` layout,
/// which must equal the modeled Profile v2 layout of the type; `as_ptr`
/// documents that "`NonNull` is `transparent` over a `*const T`, and
/// `*const T` and `*mut T` have the same layout"
/// (`library/core/src/ptr/non_null.rs:401-403`, same pin).
pub(in crate::extract) fn non_null_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Option<Result<ir::Ty>> {
    is_nonnull_ptr_ty(tcx, t).then(|| {
        non_null_pointee_ty(tcx, t, visiting)
            .map(|pointee| ir::Ty::NonNull { pointee: Box::new(pointee) })
    })
}

/// Lower the `NonNull<T>` field of a sysroot `core::cell::{Ref, RefMut}`
/// borrow handle to the `*mut T` it wraps, or return `None` if `t` is not a
/// `NonNull`.
///
/// Only the cell-reference struct lowering in `types.rs` calls this. Those
/// handles are built and consumed solely by the sysroot bodies that
/// `calls::cell_map_split` lowers, which read the field as a raw pointer, so
/// the field keeps the raw-pointer model type rather than
/// [`ir::Ty::NonNull`].
pub(in crate::extract) fn cell_ref_non_null_field_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Option<Result<ir::Ty>> {
    is_nonnull_ptr_ty(tcx, t).then(|| {
        non_null_pointee_ty(tcx, t, &mut Vec::new()).map(|pointee| ir::Ty::RawPtr {
            mutability: ir::Mutability::Mut,
            pointee: Box::new(pointee),
        })
    })
}

/// The lowered pointee of the sysroot `NonNull<T>` type `t`, after checking
/// `t`'s representation and layout against the model (see [`non_null_ty`]).
fn non_null_pointee_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let t = tcx.erase_and_anonymize_regions(t);
    let ty::Adt(adt, args) = *t.kind() else {
        return Err(format!("unsupported NonNull type: {t:?}"));
    };
    let Some(pointee) = args.first().and_then(|a| a.as_type()).filter(|_| args.len() == 1) else {
        return Err(format!("unsupported NonNull type arguments: {t:?}"));
    };
    if !adt.repr().transparent() {
        return Err(format!("NonNull is not #[repr(transparent)]: {t:?}"));
    }
    let pointee_ty = if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2 {
        ty_in(tcx, pointee, visiting)?
    } else {
        raw_ptr_pointee_ty(tcx, pointee, visiting)?
    };
    let model = ir::Ty::NonNull { pointee: Box::new(pointee_ty.clone()) };
    let Some((size, align_log2)) = model.v2_layout() else {
        return Err(format!("{t:?} lowers to {model:?}, which lacks a Profile v2 layout"));
    };
    let typing_env = TypingEnv::fully_monomorphized();
    let raw = ty::Ty::new_mut_ptr(tcx, pointee);
    for checked in [t, raw] {
        let layout = tcx
            .layout_of(typing_env.as_query_input(checked))
            .map_err(|err| format!("failed to compute layout for {checked:?}: {err}"))?;
        if layout.is_unsized()
            || layout.size.bytes() != size as u64
            || layout.align.abi.bytes().trailing_zeros() != align_log2
        {
            return Err(format!(
                "{checked:?} layout (size {}, align {}) disagrees with modeled {model:?}",
                layout.size.bytes(),
                layout.align.abi.bytes(),
            ));
        }
    }
    Ok(pointee_ty)
}

/// Classify a call to a sysroot `NonNull` method, already resolved from a
/// trait method to its impl item and identified by its pinned `core` `path`
/// (see `core_call_op`), or return `None` for any other path. The argument
/// and destination types are checked by `ir::Body::try_new`, and the model
/// semantics are stated in `Trusted.MirSemantics.execCoreCallOp`
/// (`library/core/src/ptr/non_null.rs`, same pin):
///
/// - `cast::<U>(self) -> NonNull<U>` (`:499-502`) is
///   `transmute(self.as_ptr() as *mut U)`, and `as_ptr(self) -> *mut T`
///   (`:398-404`) is `mem::transmute::<Self, *mut T>(self)`. Both keep the
///   address, provenance, and (for wide `as_ptr`) metadata, so they lower to
///   `CoreCallOp::PtrCast { mutability: Mut }` on a `NonNull` argument
///   (`as_ptr` to the same thin or wide `*mut T`; `cast` to a thin
///   `NonNull<U>`, dropping any slice or `str` metadata). A non-null input
///   yields a non-null output.
/// - `new_unchecked(ptr: *mut T) -> Self` (`:230-239`) asserts
///   `!ptr.is_null()` under `check_language_ub` and transmutes; its documented
///   null case is "undefined behavior" (`:213-218`). It lowers to
///   `CoreCallOp::NonNullNewUnchecked`, which is UB in the model on null.
/// - `new(ptr: *mut T) -> Option<Self>` (`:266-273`) is `Some` of
///   `new_unchecked(ptr)` "if !ptr.is_null()" and `None` otherwise. It lowers
///   to `CoreCallOp::NonNullNew`.
/// - `add(self, count: usize) -> Self` (`:648-657`) is
///   `transmute(intrinsics::offset(self.as_ptr(), count))`. It lowers to
///   `CoreCallOp::PtrAdd { mutability: Mut }` on a `NonNull` argument.
/// - `as_ref(&self) -> &T` (`:437-442`) is `&*self.as_ptr().cast_const()` and
///   `as_mut(&mut self) -> &mut T` (`:475-479`) is `&mut *self.as_ptr()`. They
///   lower to `CoreCallOp::NonNullAsRef`. Their receiver is a reference to
///   the `NonNull`, and their body holds both a reference and a `NonNull`, so
///   `ir::Body::try_new` admits them only under Profile v3 Tree Borrows.
/// - `<NonNull<T> as PartialEq>::eq(&self, other: &Self)` (`:1713-1715`) is
///   `self.as_ptr() == other.as_ptr()`. The sysroot `PartialEq` call verifier
///   (`sysroot_traits::try_verify_sysroot_partial_eq_call`) classifies it as
///   `CoreCallOp::NonNullEq` before this table is consulted, likewise
///   admitted only under Profile v3 Tree Borrows.
/// - `NonNull::<[T]>::slice_from_raw_parts(data: NonNull<T>, len: usize)`
///   (`:1445-1448`) returns `Self` via
///   `Self::new_unchecked(ptr::slice_from_raw_parts_mut(data.as_ptr(), len))`.
///   It preserves `data`'s address, provenance, and non-nullness and attaches
///   `len` metadata, lowering to
///   `CoreCallOp::PtrSliceFromRawParts { mutability: Mut, elem }` on a
///   `NonNull` argument for `is_sized_no_ref` element types `T`.
///
/// `dangling` and every other method stay refused, as do
/// `From<&T>`/`From<&mut T>` and `from_ref`/`from_mut`.
pub(in crate::extract) fn non_null_core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Option<Result<ir::CoreCallOp>> {
    let pointee = || -> Result<ir::Ty> {
        let raw = fn_args
            .first()
            .and_then(|a| a.as_type())
            .ok_or_else(|| format!("missing NonNull pointee type in {path}"))?;
        ty_in(tcx, raw, &mut Vec::new())
    };
    Some(match path {
        "core::ptr::non_null::NonNull::<T>::cast" | "core::ptr::non_null::NonNull::<T>::as_ptr" => {
            Ok(ir::CoreCallOp::PtrCast { mutability: ir::Mutability::Mut })
        }
        "core::ptr::non_null::NonNull::<T>::new_unchecked" => {
            pointee().map(|pointee| ir::CoreCallOp::NonNullNewUnchecked { pointee })
        }
        "core::ptr::non_null::NonNull::<T>::new" => {
            pointee().map(|pointee| ir::CoreCallOp::NonNullNew { pointee })
        }
        "core::ptr::non_null::NonNull::<T>::add" => pointee()
            .map(|pointee| ir::CoreCallOp::PtrAdd { mutability: ir::Mutability::Mut, pointee }),
        "core::ptr::non_null::NonNull::<T>::as_ref" => pointee().map(|pointee| {
            ir::CoreCallOp::NonNullAsRef { mutability: ir::Mutability::Shared, pointee }
        }),
        "core::ptr::non_null::NonNull::<T>::as_mut" => pointee().map(|pointee| {
            ir::CoreCallOp::NonNullAsRef { mutability: ir::Mutability::Mut, pointee }
        }),
        "core::ptr::non_null::NonNull::<[T]>::slice_from_raw_parts" => {
            if fn_args.len() != 1 {
                Err(format!("unexpected type arguments in {path}"))
            } else {
                pointee().and_then(|elem| {
                    if !elem.is_sized_no_ref() {
                        Err(format!("unsupported {path} slice element type {elem:?}"))
                    } else {
                        Ok(ir::CoreCallOp::PtrSliceFromRawParts {
                            mutability: ir::Mutability::Mut,
                            elem,
                        })
                    }
                })
            }
        }
        _ => return None,
    })
}
