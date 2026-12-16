// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `core::ffi::c_void` as the pointee of a raw pointer, and nowhere else.
//!
//! `c_void` is a one-byte enum (`library/core/src/ffi/mod.rs:43-70`,
//! `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, with the
//! variants' attributes elided here):
//!
//! > // ... The enum used here ensures this and prevents misuse
//! > //     of the "raw" type by only having private variants. We need two
//! > //     variants, because the compiler complains about the repr attribute
//! > //     otherwise and we need at least one variant as otherwise the enum
//! > //     would be uninhabited and at least dereferencing such pointers would
//! > //     be UB.
//! > #[lang = "c_void"]
//! > #[repr(u8)]
//! > pub enum c_void {
//! >     __variant1,
//! >     __variant2,
//! > }
//!
//! It is therefore not a zero-sized type: pointer arithmetic on `*mut c_void`
//! has stride 1, and `ptr::copy::<c_void>(src, dst, n)` copies `n` bytes.
//! Modeling it as `()` would make the stride 0 and the copy a no-op.
//!
//! Capture admits the authenticated sysroot `c_void` only as the direct
//! pointee of a raw pointer (or of a `NonNull`, which capture models as
//! `*mut T`) and lowers it to a synthetic sysroot fieldless enum
//! ([`c_void_pointee_ty`]) whose `u8` discriminants `[0, 1]`, one-byte tag,
//! size, and alignment are checked against `rustc`. The variants are an
//! unstable implementation detail, so a captured body never treats the
//! pointee as a value:
//!
//! - Every other occurrence of `c_void` (the type of a local, argument, or
//!   return place, a reference pointee, an aggregate component, or a
//!   constant) goes through `types::ty_in`, which refuses it. So no `c_void`
//!   value, `&c_void`, or `&mut c_void` exists in a captured body.
//! - [`check_body`] refuses every `Deref` projection through a pointer to
//!   `c_void`, so no place of type `c_void` is read, written, borrowed, or
//!   dropped.
//! - `core_call_op` translates the pointee of the `core` raw-pointer
//!   operations that only compute addresses or copy untyped bytes (`null`,
//!   `null_mut`, `is_null`, `is_aligned`, `add`, `sub`, `offset`, their
//!   `wrapping_` and `byte_` forms, `copy`, `copy_nonoverlapping`, and their
//!   method forms, and `NonNull::new_unchecked`) with
//!   [`address_pointee_ty`], which admits `c_void`. Every other operation,
//!   including the value-decoding `ptr::{read, write, read_unaligned,
//!   write_unaligned, swap}`, translates its pointee by value and so refuses
//!   `c_void`. Pointer casts carry no pointee type and are admitted.
//!
//! Under `--concurrent`, raw-pointer pointees go through `types::ty_in`, so
//! `c_void` stays refused there. Generic family lowering (`family::lower`)
//! does not repeat the checks above, so it refuses every type that mentions
//! `c_void` ([`mentions_core_c_void`]).

use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypingEnv},
};

use super::{
    Result,
    atomic::mentions_ty_where,
    calls::core_def_path,
    types::{enum_tag_repr, std_adt_id, ty, ty_nested},
};
use crate::ir::{self, IntTy, IntWidth};

/// The defining path of `core::ffi::c_void`.
const C_VOID_PATH: &str = "core::ffi::c_void";

/// Whether `t` is the sysroot `core::ffi::c_void`: the `c_void` language item
/// at the defining path `core::ffi::c_void` in the authenticated sysroot
/// `core` crate ([`core_def_path`]). The language item alone does not pin the
/// type, since `--stdlib-crate` admits crate-local language items.
pub(super) fn is_core_c_void(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, args) => {
            args.is_empty()
                && adt.is_enum()
                && tcx.is_lang_item(adt.did(), rustc_hir::LangItem::CVoid)
                && core_def_path(tcx, adt.did()).as_deref() == Some(C_VOID_PATH)
        }
        _ => false,
    }
}

/// Whether `t` mentions the sysroot `c_void` anywhere, failing closed as
/// `atomic::mentions_core_atomic` does.
pub(crate) fn mentions_core_c_void<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    mentions_ty_where(tcx, t, is_core_c_void)
}

/// The error for every use of `c_void` other than as a raw-pointer pointee.
pub(super) fn c_void_by_value_error(t: ty::Ty<'_>) -> String {
    format!(
        "{t:?} is admitted only as the pointee of a raw pointer or `NonNull`: \
         `c_void` values, references, and value-reading pointer operations are unsupported"
    )
}

/// Lower the sysroot `c_void` (which must satisfy [`is_core_c_void`]) to the
/// synthetic sysroot fieldless enum with key `std_adt_id(c_void)`, a `u8`
/// discriminant, a one-byte `u8` tag, and discriminants `[0, 1]`.
///
/// The model's layout of that enum is its tag's (`enum_tag_repr`): size 1
/// and alignment 1. `rustc`'s layout of `c_void` must be sized, inhabited,
/// one byte, and one-byte aligned, with that tag, and its discriminants must
/// be the `u8` values `0` and `1`, or the type is refused.
pub(super) fn c_void_pointee_ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
    let ty::Adt(adt, _) = *t.kind() else {
        return Err(format!("unsupported c_void type: {t:?}"));
    };
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute layout for {t:?}: {err}"))?;
    if layout.is_unsized()
        || layout.is_uninhabited()
        || layout.size.bytes() != 1
        || layout.align.abi.bytes() != 1
    {
        return Err(format!(
            "c_void layout (size {}, align {}) of {t:?} is not one byte with alignment 1",
            layout.size.bytes(),
            layout.align.abi.bytes(),
        ));
    }
    let u8_ty = IntTy { width: IntWidth::I8, signed: false };
    let tag_repr = enum_tag_repr(tcx, t, adt.variants().len())?;
    if tag_repr != ir::EnumTagRepr::Scalar(u8_ty) {
        return Err(format!("unexpected c_void tag representation {tag_repr:?}: {t:?}"));
    }
    let discr_ty = t.discriminant_ty(tcx);
    let discriminants = adt.discriminants(tcx).map(|(_, d)| d.val).collect::<Vec<_>>();
    if !matches!(discr_ty.kind(), ty::Uint(ty::UintTy::U8)) || discriminants != [0, 1] {
        return Err(format!(
            "unexpected c_void discriminants {discriminants:?} of type {discr_ty:?}: {t:?}"
        ));
    }
    ir::EnumTy::try_new(std_adt_id(t), u8_ty, tag_repr, discriminants)
        .map(|ety| ir::Ty::Enum(ety.as_sysroot()))
        .map_err(|reason| format!("{reason}: {t:?}"))
}

/// Translate the pointee type `pt` of a `core` raw-pointer operation that
/// only computes addresses or copies untyped bytes: `c_void` lowers by
/// [`c_void_pointee_ty`], and every other pointee by `types::ty`.
pub(super) fn address_pointee_ty<'tcx>(tcx: TyCtxt<'tcx>, pt: ty::Ty<'tcx>) -> Result<ir::Ty> {
    if is_core_c_void(tcx, pt) { c_void_pointee_ty(tcx, pt) } else { ty(tcx, pt) }
}

/// [`address_pointee_ty`], translating every pointee other than `c_void` by
/// `types::ty_nested`, which refuses a `NonNull` pointee.
pub(super) fn address_pointee_ty_nested<'tcx>(
    tcx: TyCtxt<'tcx>,
    pt: ty::Ty<'tcx>,
) -> Result<ir::Ty> {
    if is_core_c_void(tcx, pt) { c_void_pointee_ty(tcx, pt) } else { ty_nested(tcx, pt) }
}

/// Refuse every `Deref` projection through a pointer to `c_void` in `body`,
/// so that no place of type `c_void` is ever accessed.
pub(super) fn check_body<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Result<()> {
    use mir::visit::Visitor;
    struct CVoidDerefs<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        body: &'a mir::Body<'tcx>,
        found: Option<String>,
    }
    impl<'tcx> Visitor<'tcx> for CVoidDerefs<'_, 'tcx> {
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
                    && is_core_c_void(self.tcx, pointee)
                {
                    self.found = Some(format!(
                        "dereferencing a pointer to {pointee:?} in `{place:?}` is unsupported: \
                         `c_void` is admitted only as a raw-pointer pointee that is never accessed"
                    ));
                }
            }
        }
    }
    let mut derefs = CVoidDerefs { tcx, body, found: None };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        derefs.visit_basic_block_data(block, data);
    }
    derefs.found.map_or(Ok(()), Err)
}
