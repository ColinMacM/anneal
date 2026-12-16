// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `core::ptr::NonNull<T>` as a top-level value type, and the `NonNull`
//! constructors and conversions in the closed [`ir::CoreCallOp`] table.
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
//! Capture models a `NonNull<T>` value as the `*mut T` it wraps
//! ([`top_level_non_null_ty`]). The model type has no non-null invariant, so
//! soundness rests on every `NonNull`-typed value in a captured body being
//! non-null whenever Rust would require it:
//!
//! - `NonNull` is admitted only as the whole type of a local (including
//!   arguments and the return place). Every other occurrence (a struct, enum,
//!   tuple, array, or `Option` component, a closure upvar, or the pointee of a
//!   reference, raw pointer, `Box`, or `Vec`) goes through `types::ty_in`,
//!   which refuses it. No `NonNull`-typed memory is therefore ever reachable
//!   through a pointer, so no write at another type can replace a non-null
//!   value with null, and `Option<NonNull<T>>`'s null niche never arises.
//! - The only producers of a new `NonNull` value are the calls classified by
//!   [`non_null_core_call_op`]: `new_unchecked` (whose null argument is UB in
//!   the model) and `cast` of a `NonNull`. Otherwise a value is a copy or
//!   move of a `NonNull` local or the result of a captured intra-crate call,
//!   whose body follows the same rules. [`check_non_null_rvalue`] refuses an
//!   aggregate or cast that would build one, `transmute` stays refused
//!   (`rvalues::cast_kind`), constants of `*mut T` model type are refused, and
//!   `core_call_op` refuses `mem::zeroed::<NonNull<T>>()`.
//! - An argument of the entry function is any `*mut T`, including null. That
//!   over-approximates the values Rust admits, which is sound for proofs that
//!   a body is free of undefined behavior; proofs simply cannot assume such an
//!   argument is non-null.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};

use crate::extract::Result;
use crate::extract::atomic::raw_ptr_pointee_ty;
use crate::extract::c_void::address_pointee_ty_nested;
use crate::extract::types::{current_aliasing_mode, ty_in};
use crate::ir;
pub(crate) use crate::mir_shared::check_non_null_rvalue;

use super::is_nonnull_ptr_ty;

/// Lower `t` to `*mut T` if it is sysroot `core::ptr::NonNull<T>` (pinned by
/// [`is_nonnull_ptr_ty`]), or return `None`.
///
/// Only `types::ty` calls this, for a type at the top level of a local. The
/// pointee is translated as a raw-pointer pointee, which admits an atomic
/// (see `extract::atomic`) and otherwise goes through `types::ty_in`, so a
/// nested `NonNull` is refused (see the module documentation). `NonNull<T>`
/// must be `#[repr(transparent)]` and have exactly `*mut T`'s `rustc` layout,
/// which must equal the modeled Profile v2 layout of `*mut T`; `as_ptr`
/// documents that "`NonNull` is `transparent` over a `*const T`, and
/// `*const T` and `*mut T` have the same layout"
/// (`library/core/src/ptr/non_null.rs:401-403`, same pin).
pub(in crate::extract) fn top_level_non_null_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Option<Result<ir::Ty>> {
    is_nonnull_ptr_ty(tcx, t).then(|| non_null_as_mut_ptr(tcx, t))
}

fn non_null_as_mut_ptr<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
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
        ty_in(tcx, pointee, &mut Vec::new())?
    } else {
        raw_ptr_pointee_ty(tcx, pointee, &mut Vec::new())?
    };
    let model = ir::Ty::RawPtr { mutability: ir::Mutability::Mut, pointee: Box::new(pointee_ty) };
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
    Ok(model)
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
///   address, provenance, and (for wide `as_ptr`) metadata, so on the `*mut T`
///   model of `NonNull<T>` they lower to
///   `CoreCallOp::PtrCast { mutability: Mut }` (admitting thin-to-thin,
///   slice/str wide-to-thin, and same-pointee slice/str wide-to-wide
///   `as_ptr`). A non-null input yields a non-null output.
/// - `new_unchecked(ptr: *mut T) -> Self` (`:230-239`) asserts
///   `!ptr.is_null()` under `check_language_ub` and transmutes; its documented
///   null case is "undefined behavior" (`:213-218`). It lowers to
///   `CoreCallOp::NonNullNewUnchecked`, which is UB in the model on null.
/// - `NonNull::<[T]>::slice_from_raw_parts(data: NonNull<T>, len: usize)`
///   (`:1445-1448`) returns `Self` via
///   `Self::new_unchecked(ptr::slice_from_raw_parts_mut(data.as_ptr(), len))`.
///   On the `*mut T` model of `NonNull<T>`, it preserves `data`'s address,
///   provenance, and non-nullness and attaches `len` metadata, lowering to
///   `CoreCallOp::PtrSliceFromRawParts { mutability: Mut, elem }` for
///   `is_sized_no_ref` element types `T`.
///
/// `NonNull::new` (an `Option<NonNull<T>>`, refused as a nested `NonNull`),
/// `dangling`, and every other method stay refused.
/// So do `From<&T>`/`From<&mut T>` and `from_ref`/`from_mut`: a body holding
/// both a reference and a `NonNull` (a raw pointer in the model) is already
/// refused because Profile v2 does not model pointer aliasing
/// (`ir::validate_local_tys_with_exemptions`), so a model of them could not
/// be reached.
pub(in crate::extract) fn non_null_core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Option<Result<ir::CoreCallOp>> {
    let raw_pointee = || -> Result<ty::Ty<'tcx>> {
        fn_args
            .first()
            .and_then(|a| a.as_type())
            .ok_or_else(|| format!("missing NonNull pointee type in {path}"))
    };
    let pointee = || -> Result<ir::Ty> { ty_in(tcx, raw_pointee()?, &mut Vec::new()) };
    Some(match path {
        "core::ptr::non_null::NonNull::<T>::cast" | "core::ptr::non_null::NonNull::<T>::as_ptr" => {
            Ok(ir::CoreCallOp::PtrCast { mutability: ir::Mutability::Mut })
        }
        // `new_unchecked` only checks the address, so it also admits the
        // opaque `core::ffi::c_void` pointee (`extract::c_void`).
        "core::ptr::non_null::NonNull::<T>::new_unchecked" => raw_pointee()
            .and_then(|raw| address_pointee_ty_nested(tcx, raw))
            .map(|pointee| ir::CoreCallOp::NonNullNewUnchecked { pointee }),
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
