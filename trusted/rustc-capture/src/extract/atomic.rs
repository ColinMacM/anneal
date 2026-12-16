// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `core::sync::atomic::Atomic<T>` as the pointee of a raw pointer, and
//! nowhere else.
//!
//! Profile v2 is sequential and does not model atomic operations, memory
//! orderings, or the interior mutability of `Atomic<T>`'s
//! `UnsafeCell<T::Storage>` field
//! (`library/core/src/sync/atomic.rs:364-368`, `rust-lang/rust`
//! `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
//!
//! > #[repr(C)]
//! > #[rustc_diagnostic_item = "Atomic"]
//! > pub struct Atomic<T: AtomicPrimitive> {
//! >     v: UnsafeCell<T::Storage>,
//! > }
//!
//! A pointer to an atomic still has a well-defined address, provenance, and
//! pointee layout, and code that only casts such pointers needs nothing more.
//! zerocopy's `KnownLayout::raw_from_ptr_len` (`bytes.cast::<Self>()`) and
//! `KnownLayout::pointer_to_metadata` for `AtomicU8` and friends are examples.
//! Capture therefore admits `Atomic<T>`, for `T` a `bool` or primitive
//! integer, only as the direct pointee of a raw pointer (or of a `NonNull`,
//! which capture models as `*mut T`), and models it as an opaque struct whose
//! only field is a `[u8; N]` at offset 0, with the size and alignment that
//! `rustc` computes for `Atomic<T>` ([`raw_ptr_pointee_ty`]). The model never
//! interprets those bytes, because a captured body can never access them as
//! an atomic:
//!
//! - Every other occurrence of `Atomic<T>` (the type of a local, argument, or
//!   return place, a reference pointee, a struct, enum, tuple, or array
//!   component, a slice element, or a constant) goes through `types::ty_in`,
//!   which refuses it. So no `Atomic<T>` value or reference exists in a
//!   captured body, and no constant or aggregate of that type is built.
//! - [`check_body`] refuses every `Deref` projection through a pointer to an
//!   atomic, so no place of type `Atomic<T>` is read, written, borrowed, or
//!   dropped.
//! - [`check_core_call`] refuses every `core` call whose generic arguments
//!   or signature mention an atomic type, even inside a struct or enum field,
//!   except a pointer cast (`CoreCallOp::PtrCast`), which keeps the address
//!   and provenance and touches no memory. `ptr::read`, `ptr::write`,
//!   `ptr::copy`, `mem::size_of`, and the atomic methods themselves are thus
//!   refused.
//!
//! The pointee may still be reinterpreted at another type by casting the
//! pointer, as with any raw pointer; accesses at that type have that type's
//! semantics. Generic family lowering (`family::lower`) does not repeat the
//! checks above, so it refuses every type that mentions an atomic.

use std::collections::HashSet;

use rustc_abi::Size;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use super::Result;
use super::c_void::{c_void_pointee_ty, is_core_c_void};
use super::calls::core_def_path;
use super::types::{RecVisit, ty_in};
use crate::ir::{self, IntTy, IntWidth};

/// Whether `t` is the sysroot `core::sync::atomic::Atomic<T>`, pinned to the
/// authenticated sysroot `core` crate by [`core_def_path`].
pub(super) fn is_core_atomic(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, _) => {
            core_def_path(tcx, adt.did()).as_deref() == Some("core::sync::atomic::Atomic")
        }
        _ => false,
    }
}

/// Most distinct struct and enum instantiations [`mentions_core_atomic`]
/// expands before it gives up. Polymorphic recursion (such as
/// `struct P<T>(*const P<Option<T>>)`) has no fixed point, so without a cap
/// the walk would not terminate.
const MAX_ADT_EXPANSIONS: usize = 1024;

/// Whether `t` mentions an atomic type anywhere: in a type argument, behind a
/// pointer, or in a field of a struct or enum (recursively, after
/// substituting the ADT's type arguments). The answer fails closed: a type
/// that cannot be normalized, an alias that survives normalization, or a walk
/// that exceeds [`MAX_ADT_EXPANSIONS`] counts as mentioning an atomic.
pub(crate) fn mentions_core_atomic<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    mentions_ty_where(tcx, t, is_core_atomic)
}

/// Whether `t` mentions a type satisfying `is_target` anywhere, with the walk
/// and fail-closed answers of [`mentions_core_atomic`].
pub(super) fn mentions_ty_where<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    is_target: fn(TyCtxt<'_>, ty::Ty<'_>) -> bool,
) -> bool {
    let typing_env = TypingEnv::fully_monomorphized();
    let Ok(t) = tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t)) else {
        return true;
    };
    let mut seen = HashSet::new();
    let mut pending = vec![t];
    while let Some(t) = pending.pop() {
        for inner in t.walk().filter_map(|arg| arg.as_type()) {
            if is_target(tcx, inner) || matches!(inner.kind(), ty::Alias(..)) {
                return true;
            }
            let ty::Adt(adt, args) = *inner.kind() else { continue };
            if !seen.insert(inner) {
                continue;
            }
            if seen.len() > MAX_ADT_EXPANSIONS {
                return true;
            }
            for field in adt.all_fields() {
                match tcx.try_normalize_erasing_regions(typing_env, field.ty(tcx, args)) {
                    Ok(field_ty) => pending.push(field_ty),
                    Err(_) => return true,
                }
            }
        }
    }
    false
}

/// Translate the pointee of a raw pointer (or of a `NonNull`). An
/// `Atomic<T>` pointee lowers to the opaque struct described in the module
/// documentation, and a `core::ffi::c_void` pointee to the one-byte enum
/// described in `extract::c_void`; every other pointee goes through
/// `types::ty_in`.
pub(super) fn raw_ptr_pointee_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    pointee: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    if is_core_atomic(tcx, pointee) {
        atomic_pointee_ty(tcx, pointee)
    } else if is_core_c_void(tcx, pointee) {
        c_void_pointee_ty(tcx, pointee)
    } else {
        ty_in(tcx, pointee, visiting)
    }
}

/// Lower `Atomic<T>`, for `T` a `bool` or primitive integer, to a synthetic
/// struct with one `[u8; N]` field at offset 0. `Atomic<*mut U>`
/// (`AtomicPtr<U>`) stays refused, since its storage carries provenance.
///
/// `Atomic<T>` "has the same size and bit validity as the underlying type
/// `T`. However, the alignment of this type is always equal to its size"
/// (`library/core/src/sync/atomic.rs:351-354`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). The model's size and alignment
/// are `rustc`'s layout of `Atomic<T>`, which must be sized, inhabited, the
/// size of `T`, and aligned to that size, or the type is refused.
fn atomic_pointee_ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
    let ty::Adt(_, args) = *t.kind() else {
        return Err(format!("unsupported atomic type: {t:?}"));
    };
    let Some(operand) = args.first().and_then(|a| a.as_type()).filter(|_| args.len() == 1) else {
        return Err(format!("unsupported atomic type arguments: {t:?}"));
    };
    if !matches!(operand.kind(), ty::Bool | ty::Int(_) | ty::Uint(_)) {
        return Err(format!(
            "atomic pointee {t:?} is unsupported: only atomics of `bool` and primitive \
             integers are admitted"
        ));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let layout_of = |checked: ty::Ty<'tcx>| {
        tcx.layout_of(typing_env.as_query_input(checked))
            .map_err(|err| format!("failed to compute layout for {checked:?}: {err}"))
    };
    let layout = layout_of(t)?;
    let operand_size = layout_of(operand)?.size;
    if layout.is_unsized()
        || layout.is_uninhabited()
        || layout.size != operand_size
        || layout.size == Size::ZERO
        || layout.align.abi.bytes() != layout.size.bytes()
    {
        return Err(format!(
            "atomic layout (size {}, align {}) of {t:?} is not the size of {operand:?} \
             aligned to that size",
            layout.size.bytes(),
            layout.align.abi.bytes(),
        ));
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("atomic size overflows usize in {t:?}"))?;
    let bytes = ir::Ty::Array {
        elem: Box::new(ir::Ty::Int(IntTy { width: IntWidth::I8, signed: false })),
        len: size,
    };
    // Defining paths, as `types::std_adt_key` prints them, under a distinct
    // prefix so the opaque struct never shares a key with a modeled type.
    let printed = rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(format!("{t:?}"))
    );
    let key = format!("anneal:atomic-pointee:v1:{printed}");
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    ir::StructTy::try_new_synthetic(key, size, align_log2, vec![0], vec![bytes])
        .map(ir::Ty::Struct)
        .map_err(|reason| format!("{reason}: {t:?}"))
}

/// Refuse every `Deref` projection through a pointer or reference to an
/// atomic in `body`, so that no place of type `Atomic<T>` is ever accessed.
pub(super) fn check_body<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Result<()> {
    use mir::visit::Visitor;
    struct AtomicDerefs<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        body: &'a mir::Body<'tcx>,
        found: Option<String>,
    }
    impl<'tcx> Visitor<'tcx> for AtomicDerefs<'_, 'tcx> {
        fn visit_place(
            &mut self,
            place: &mir::Place<'tcx>,
            _context: mir::visit::PlaceContext,
            _location: mir::Location,
        ) {
            for (base, elem) in place.iter_projections() {
                if self.found.is_none()
                    && elem == mir::ProjectionElem::Deref
                    && let Some(pointee) = base.ty(self.body, self.tcx).ty.builtin_deref(true)
                    && is_core_atomic(self.tcx, pointee)
                {
                    self.found = Some(format!(
                        "dereferencing a pointer to {pointee:?} in `{place:?}` is unsupported: \
                         atomics are admitted only as raw-pointer pointees that are never accessed"
                    ));
                }
            }
        }
    }
    let mut derefs = AtomicDerefs { tcx, body, found: None };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        derefs.visit_basic_block_data(block, data);
    }
    derefs.found.map_or(Ok(()), Err)
}

/// Refuse the `core` call to `def_id` with `fn_args`, classified as `op`, if
/// its generic arguments or instantiated signature mention an atomic type,
/// unless it is a pointer cast (`CoreCallOp::PtrCast`), which touches no
/// memory.
pub(super) fn check_core_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
    op: &ir::CoreCallOp,
) -> Result<()> {
    if matches!(op, ir::CoreCallOp::PtrCast { .. }) {
        return Ok(());
    }
    // `mentions_core_atomic` normalizes each type and fails closed, so the
    // signature's types may be passed unnormalized.
    let sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args).skip_norm_wip();
    let sig = tcx.instantiate_bound_regions_with_erased(sig);
    let mentions = fn_args
        .types()
        .chain(sig.inputs().iter().copied())
        .chain(std::iter::once(sig.output()))
        .any(|t| mentions_core_atomic(tcx, t));
    if mentions {
        return Err(format!(
            "core call `{}` is unsupported: only pointer casts may mention an atomic type",
            tcx.def_path_str_with_args(def_id, fn_args)
        ));
    }
    Ok(())
}
