// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Authenticated sysroot `core`/`alloc` path recognition for call callees.

use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::DefId;

use crate::ir::{IntTy, IntWidth};
pub(crate) use crate::mir_shared::{
    CoreRange, core_def_path, core_or_alloc_def_path, core_range, is_core_manually_drop_adt,
    is_core_maybe_uninit_adt, is_global_allocator, is_nonnull_ptr_ty, sysroot_core_crate,
};

// RUSTC-WORKAROUND(#4367): match the private `Box`/`Unique`/`NonNull` fields
// that the rustc 1.98 `ElaborateBoxDerefs` transmute reaches through.
pub(in crate::extract) fn is_unique_ptr_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::ptr::Unique" | "core::ptr::unique::Unique")
        ),
        _ => false,
    }
}

/// Return `true` when `def` is sysroot `core::option::Option`
/// (`LangItem::Option`, `Target::Enum`), pinned to the authenticated sysroot
/// `core` crate as in [`core_def_path`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L390-L392
pub(in crate::extract) fn is_core_option(tcx: TyCtxt<'_>, def: DefId) -> bool {
    !def.is_local()
        && Some(def.krate) == sysroot_core_crate(tcx)
        && tcx.is_lang_item(def, rustc_hir::LangItem::Option)
}

fn parse_prim_int_name(ty_name: &str) -> Option<IntTy> {
    Some(match ty_name {
        "u8" => IntTy {
            width: IntWidth::I8,
            signed: false,
        },
        "u16" => IntTy {
            width: IntWidth::I16,
            signed: false,
        },
        "u32" => IntTy {
            width: IntWidth::I32,
            signed: false,
        },
        "u64" => IntTy {
            width: IntWidth::I64,
            signed: false,
        },
        "u128" => IntTy {
            width: IntWidth::I128,
            signed: false,
        },
        "usize" => IntTy {
            width: IntWidth::Isize,
            signed: false,
        },
        "i8" => IntTy {
            width: IntWidth::I8,
            signed: true,
        },
        "i16" => IntTy {
            width: IntWidth::I16,
            signed: true,
        },
        "i32" => IntTy {
            width: IntWidth::I32,
            signed: true,
        },
        "i64" => IntTy {
            width: IntWidth::I64,
            signed: true,
        },
        "i128" => IntTy {
            width: IntWidth::I128,
            signed: true,
        },
        "isize" => IntTy {
            width: IntWidth::Isize,
            signed: true,
        },
        _ => return None,
    })
}

pub(in crate::extract) fn parse_core_num_impl_method(path: &str) -> Option<(IntTy, &str)> {
    let rest = path.strip_prefix("core::num::<impl ")?;
    let (ty_name, method) = rest.split_once(">::")?;
    Some((parse_prim_int_name(ty_name)?, method))
}

pub(in crate::extract) fn parse_core_cmp_ord_int_clamp(path: &str) -> Option<IntTy> {
    let ty_name = path
        .strip_prefix("core::cmp::impls::<impl core::cmp::Ord for ")?
        .strip_suffix(">::clamp")?;
    parse_prim_int_name(ty_name)
}

/// Extract a direct zero-sized sysroot `core` `FnDef` callee and its generic
/// args from a MIR `Call` `func` operand.
pub(in crate::extract) fn direct_core_call_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    func: &mir::Operand<'tcx>,
) -> Option<(DefId, ty::GenericArgsRef<'tcx>, String)> {
    let mir::Operand::Constant(const_op) = func else {
        return None;
    };
    if !matches!(
        const_op.const_,
        mir::Const::Val(mir::ConstValue::ZeroSized, _)
    ) {
        return None;
    }
    let ty::FnDef(callee_did, generic_args) = *const_op.const_.ty().kind() else {
        return None;
    };
    let path = core_def_path(tcx, callee_did)?;
    Some((callee_did, generic_args, path))
}
