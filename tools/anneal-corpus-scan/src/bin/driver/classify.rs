// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! MIR local/type classification and box-deref / ptr-metadata exemption passes
//! for `anneal-corpus-scan-driver`.

use std::collections::BTreeSet;

use anneal_corpus_scan::RawFunctionInput;
use rustc_abi::{BackendRepr, FieldIdx, FieldsShape, Primitive, TagEncoding, Variants};
use rustc_hir::{LangItem, def::DefKind};
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir,
    ty::{self, Ty, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::{blk, ctfe};

pub(super) struct ExemptPtrLocals {
    pub promoted_box: BTreeSet<mir::Local>,
    pub fake_meta: BTreeSet<mir::Local>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TyCtx {
    Local,
    Ref { shared: bool, nested: bool },
    RawPtr,
    SliceElem { raw: bool, in_ptr_struct: bool },
    Owned,
    Data,
    PtrOrRefStructField,
}

/// Whether `t` is an admitted fixed-width packed `#[repr(simd)]` struct
/// matching `trusted/rustc-capture`'s `extract::types::simd_ty` (zero trailing
/// padding, integer or `f32`/`f64` lanes, `1 <= lanes <= 32768`, from sysroot
/// `core` or the local crate).
pub(super) fn is_admitted_packed_simd_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> bool {
    let mono = TypingEnv::fully_monomorphized();
    let r = adt.repr();
    if !adt.is_struct()
        || !r.simd()
        || r.scalable()
        || adt.has_dtor(tcx)
        || t.has_unsafe_fields()
        || !t.is_freeze(tcx, mono)
        || !t.is_unpin(tcx, mono)
        || t.has_non_region_param()
        || t.has_non_region_infer()
        || t.has_escaping_bound_vars()
        || t.references_error()
    {
        return false;
    }
    if !adt.did().is_local()
        && !ctfe::core_or_alloc_def_path(tcx, adt.did()).is_some_and(|p| p.starts_with("core::"))
    {
        return false;
    }
    let Ok(layout) = tcx.layout_of(mono.as_query_input(t)) else {
        return false;
    };
    if layout.is_unsized()
        || layout.is_uninhabited()
        || !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0)
        || matches!(layout.backend_repr, BackendRepr::SimdScalableVector { .. })
    {
        return false;
    }
    let variant = adt.non_enum_variant();
    let field_defs: Vec<_> = variant.fields.iter().collect();
    let (elem_raw, count, stride_bytes) = match (&layout.fields, field_defs.as_slice()) {
        (FieldsShape::Arbitrary { offsets, .. }, [single])
            if offsets.len() == 1 && offsets[FieldIdx::ZERO].bytes() == 0 =>
        {
            let Ok(ft) = tcx.try_normalize_erasing_regions(mono, single.ty(tcx, args)) else {
                return false;
            };
            let ty::Array(ae, lc) = *ft.kind() else {
                return false;
            };
            let Some(arr_len) = lc.try_to_target_usize(tcx) else {
                return false;
            };
            let Ok(field_layout) = tcx.layout_of(mono.as_query_input(ft)) else {
                return false;
            };
            let FieldsShape::Array { stride, count } = &field_layout.fields else {
                return false;
            };
            if *count != arr_len {
                return false;
            }
            match layout.backend_repr {
                BackendRepr::SimdVector { count: vec_count, .. } if vec_count == arr_len => {}
                BackendRepr::Memory { sized: true }
                    if adt.repr().packed() && !arr_len.is_power_of_two() => {}
                _ => return false,
            }
            let Ok(norm) = tcx.try_normalize_erasing_regions(mono, ty::Unnormalized::new(ae))
            else {
                return false;
            };
            (norm, arr_len, stride.bytes())
        }
        (FieldsShape::Array { stride, count }, fields) => {
            let Ok(lanes) = usize::try_from(*count) else {
                return false;
            };
            if lanes == 0 || lanes > 32_768 {
                return false;
            }
            let elem_raw = match fields {
                [single] => {
                    let Ok(ft) = tcx.try_normalize_erasing_regions(mono, single.ty(tcx, args))
                    else {
                        return false;
                    };
                    match *ft.kind() {
                        ty::Array(ae, lc) if lc.try_to_target_usize(tcx) == Some(*count) => {
                            let Ok(norm) =
                                tcx.try_normalize_erasing_regions(mono, ty::Unnormalized::new(ae))
                            else {
                                return false;
                            };
                            norm
                        }
                        _ if lanes == 1 => ft,
                        _ => return false,
                    }
                }
                fields if fields.len() == lanes => {
                    let Ok(first) =
                        tcx.try_normalize_erasing_regions(mono, fields[0].ty(tcx, args))
                    else {
                        return false;
                    };
                    for f in &fields[1..] {
                        let Ok(next) = tcx.try_normalize_erasing_regions(mono, f.ty(tcx, args))
                        else {
                            return false;
                        };
                        if next != first {
                            return false;
                        }
                    }
                    first
                }
                _ => return false,
            };
            (elem_raw, *count, stride.bytes())
        }
        _ => return false,
    };
    let Ok(lanes) = usize::try_from(count) else {
        return false;
    };
    if lanes == 0 || lanes > 32_768 {
        return false;
    }
    let (elem_bytes, elem_align_log2): (u64, u32) = match *elem_raw.kind() {
        ty::Int(ty::IntTy::I8) | ty::Uint(ty::UintTy::U8) => (1, 0),
        ty::Int(ty::IntTy::I16) | ty::Uint(ty::UintTy::U16) => (2, 1),
        ty::Int(ty::IntTy::I32) | ty::Uint(ty::UintTy::U32) => (4, 2),
        ty::Int(ty::IntTy::I64 | ty::IntTy::Isize)
        | ty::Uint(ty::UintTy::U64 | ty::UintTy::Usize) => (8, 3),
        ty::Int(ty::IntTy::I128) | ty::Uint(ty::UintTy::U128) => (16, 4),
        ty::Float(ty::FloatTy::F32) => (4, 2),
        ty::Float(ty::FloatTy::F64) => (8, 3),
        _ => return false,
    };
    let Ok(elem_layout) = tcx.layout_of(mono.as_query_input(elem_raw)) else {
        return false;
    };
    if elem_layout.size.bytes() != elem_bytes
        || elem_layout.align.abi.bytes() != (1u64 << elem_align_log2)
        || stride_bytes != elem_bytes
    {
        return false;
    }
    let Some(expected_size) = count.checked_mul(elem_bytes) else {
        return false;
    };
    if layout.size.bytes() != expected_size || expected_size >= (1u64 << 61) {
        return false;
    }
    let align_bytes = layout.align.abi.bytes();
    if !align_bytes.is_power_of_two() {
        return false;
    }
    let align_log2 = align_bytes.trailing_zeros();
    align_log2 >= elem_align_log2 && align_log2 <= 29 && expected_size % (1u64 << align_log2) == 0
}

pub(super) fn is_global_alloc<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    idx: usize,
) -> bool {
    match args.get(idx).and_then(|a| a.as_type()) {
        None => true,
        Some(t) => matches!(
            *t.kind(),
            ty::Adt(a, al) if al.is_empty()
                && ctfe::core_or_alloc_def_path(tcx, a.did()).as_deref() == Some("alloc::alloc::Global")
        ),
    }
}

pub(super) fn is_box_ty<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    let ok = tcx.is_lang_item(adt.did(), LangItem::OwnedBox)
        && ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::boxed::Box")
        && matches!(args.len(), 1 | 2)
        && is_global_alloc(tcx, args, 1);
    ok.then(|| args[0].as_type()).flatten()
}

pub(super) fn is_vec_ty<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    let ok = ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::vec::Vec")
        && matches!(args.len(), 1 | 2)
        && is_global_alloc(tcx, args, 1);
    ok.then(|| args[0].as_type()).flatten()
}

pub(super) fn is_core_opt(tcx: TyCtxt<'_>, did: DefId) -> bool {
    !did.is_local()
        && Some(did.krate) == ctfe::sysroot_core_crate(tcx)
        && tcx.is_lang_item(did, LangItem::Option)
}

pub(super) fn is_core_nonzero(
    tcx: TyCtxt<'_>,
    adt: ty::AdtDef<'_>,
    args: ty::GenericArgsRef<'_>,
) -> bool {
    !adt.did().is_local()
        && args.len() == 1
        && adt.is_struct()
        && matches!(
            ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::num::nonzero::NonZero" | "core::num::NonZero")
        )
        && args[0].as_type().is_some_and(|inner| matches!(inner.kind(), ty::Int(_) | ty::Uint(_)))
}

pub(super) fn is_core_infallible(
    tcx: TyCtxt<'_>,
    adt: ty::AdtDef<'_>,
    args: ty::GenericArgsRef<'_>,
) -> bool {
    !adt.did().is_local()
        && args.is_empty()
        && adt.is_enum()
        && adt.variants().is_empty()
        && ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref()
            == Some("core::convert::Infallible")
}

pub(super) fn is_core_cell_or_unsafe_cell(
    tcx: TyCtxt<'_>,
    adt: ty::AdtDef<'_>,
    args: ty::GenericArgsRef<'_>,
) -> bool {
    !adt.did().is_local()
        && Some(adt.did().krate) == ctfe::sysroot_core_crate(tcx)
        && adt.is_struct()
        && args.len() == 1
        && (tcx.is_lang_item(adt.did(), LangItem::UnsafeCell)
            || ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("core::cell::Cell"))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CoreRangeKind {
    Range,
    To,
    From,
    Inclusive,
    ToInclusive,
    Full,
}

pub(super) fn core_range_kind(tcx: TyCtxt<'_>, did: DefId) -> Option<CoreRangeKind> {
    if did.is_local() || Some(did.krate) != ctfe::sysroot_core_crate(tcx) {
        return None;
    }
    if tcx.is_lang_item(did, LangItem::Range) {
        Some(CoreRangeKind::Range)
    } else if tcx.is_lang_item(did, LangItem::RangeTo) {
        Some(CoreRangeKind::To)
    } else if tcx.is_lang_item(did, LangItem::RangeFrom) {
        Some(CoreRangeKind::From)
    } else {
        match ctfe::core_or_alloc_def_path(tcx, did).as_deref() {
            Some("core::ops::range::RangeInclusive") => Some(CoreRangeKind::Inclusive),
            Some("core::ops::range::RangeToInclusive") => Some(CoreRangeKind::ToInclusive),
            Some("core::ops::range::RangeFull") => Some(CoreRangeKind::Full),
            _ => None,
        }
    }
}

pub(super) fn is_core_result_or_cf(tcx: TyCtxt<'_>, did: DefId) -> bool {
    !did.is_local()
        && matches!(
            ctfe::core_or_alloc_def_path(tcx, did).as_deref(),
            Some("core::result::Result" | "core::ops::control_flow::ControlFlow")
        )
}
pub(super) fn is_core_range(tcx: TyCtxt<'_>, did: DefId) -> bool {
    core_range_kind(tcx, did).is_some()
}

pub(super) fn is_core_fmt_formatter(
    tcx: TyCtxt<'_>,
    adt: ty::AdtDef<'_>,
    args: ty::GenericArgsRef<'_>,
) -> bool {
    !adt.did().is_local()
        && Some(adt.did().krate) == ctfe::sysroot_core_crate(tcx)
        && adt.is_struct()
        && args.len() == 1
        && args[0].as_region().is_some()
        && ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("core::fmt::Formatter")
}

pub(super) fn is_core_fmt_error<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> bool {
    !adt.did().is_local()
        && Some(adt.did().krate) == ctfe::sysroot_core_crate(tcx)
        && adt.is_struct()
        && args.is_empty()
        && !adt.has_dtor(tcx)
        && ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("core::fmt::Error")
        && tcx
            .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
            .is_ok_and(|l| !l.is_unsized() && l.size.bytes() == 0 && l.align.abi.bytes() == 1)
}

fn is_core_fmt_formatter_ty(tcx: TyCtxt<'_>, t: Ty<'_>) -> bool {
    matches!(*t.kind(), ty::Adt(adt, args) if is_core_fmt_formatter(tcx, adt, args))
}

fn is_box_deref_transmute<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    op: &mir::Operand<'tcx>,
    to_ty: Ty<'tcx>,
) -> bool {
    // RUSTC-WORKAROUND(#4367): recover `&*b` from ElaborateBoxDerefs transmute.
    let ty::RawPtr(pointee, mir::Mutability::Not) = *to_ty.kind() else { return false };
    let (mir::Operand::Copy(p) | mir::Operand::Move(p)) = op else { return false };
    let proj = p.projection;
    if proj.len() < 2 {
        return false;
    }
    let (mir::ProjectionElem::Field(f0, u_ty), mir::ProjectionElem::Field(f1, n_ty)) =
        (proj[proj.len() - 2], proj[proj.len() - 1])
    else {
        return false;
    };
    let is_un = matches!(*u_ty.kind(), ty::Adt(a, _) if matches!(ctfe::core_or_alloc_def_path(tcx, a.did()).as_deref(), Some("core::ptr::Unique" | "core::ptr::unique::Unique")));
    let is_nn = matches!(*n_ty.kind(), ty::Adt(a, _) if matches!(ctfe::core_or_alloc_def_path(tcx, a.did()).as_deref(), Some("core::ptr::NonNull" | "core::ptr::non_null::NonNull")));
    if f0.as_usize() != 0 || f1.as_usize() != 0 || !is_un || !is_nn {
        return false;
    }
    let mut pt = mir::PlaceTy::from_ty(body.local_decls[p.local].ty);
    for e in &proj[..proj.len() - 2] {
        if !matches!(e, mir::ProjectionElem::Deref | mir::ProjectionElem::Field(..)) {
            return false;
        }
        pt = pt.projection_ty(tcx, *e);
    }
    is_box_ty(tcx, pt.ty) == Some(pointee)
}

fn op_only_shared_deref_reads(op: &mir::Operand<'_>, lid: mir::Local) -> bool {
    match op {
        mir::Operand::Copy(p) => {
            p.local != lid || matches!(p.projection.as_slice(), [mir::ProjectionElem::Deref])
        }
        mir::Operand::Move(p) => p.local != lid,
        _ => true,
    }
}

fn check_single_use_raw_ptr<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    lid: mir::Local,
    pointee: Ty<'tcx>,
    fake_meta: bool,
) -> bool {
    use mir::{
        Operand as O, ProjectionElem as PE, Rvalue as R, StatementKind as S, TerminatorKind as T,
    };
    let mut saw_def = false;
    for bb in body.basic_blocks.iter() {
        for st in &bb.statements {
            match &st.kind {
                S::Assign(bx) if bx.0.local == lid && bx.0.projection.is_empty() => {
                    let ok = if fake_meta {
                        matches!(&bx.1, R::RawPtr(mir::RawPtrKind::FakeForPtrMetadata, s) if s.local != lid && matches!(s.projection.as_slice(), [PE::Deref]) && matches!(*body.local_decls[s.local].ty.kind(), ty::Ref(_, p, _) | ty::RawPtr(p, _) if p == pointee))
                    } else {
                        matches!(&bx.1, R::Cast(mir::CastKind::Transmute, op, tt) if *tt == body.local_decls[lid].ty && op.place().is_none_or(|p| p.local != lid) && is_box_deref_transmute(tcx, body, op, *tt))
                    };
                    if !ok {
                        return false;
                    }
                    saw_def = true;
                }
                S::Assign(bx) if bx.0.local == lid => return false,
                S::Assign(bx) if fake_meta => {
                    let pm = matches!(&bx.1, R::UnaryOp(mir::UnOp::PtrMetadata, O::Copy(p) | O::Move(p)) if p.local == lid && p.projection.is_empty());
                    if !pm && rvalue_mentions_local(&bx.1, lid) {
                        return false;
                    }
                }
                S::Assign(bx) if !rvalue_ok_for_promoted_box(&bx.1, lid) => return false,
                S::Assign(_)
                | S::StorageLive(_)
                | S::StorageDead(_)
                | S::FakeRead(_)
                | S::AscribeUserType(..)
                | S::Coverage(_)
                | S::ConstEvalCounter
                | S::BackwardIncompatibleDropHint { .. }
                | S::Nop => {}
                S::PlaceMention(p)
                    if p.local != lid
                        || (!fake_meta
                            && (p.projection.is_empty()
                                || matches!(p.projection.as_slice(), [PE::Deref]))) => {}
                _ => return false,
            }
        }
        if let Some(t) = &bb.terminator {
            let t_ok = if fake_meta {
                !terminator_mentions_local(&t.kind, lid)
            } else {
                match &t.kind {
                    T::SwitchInt { discr, .. } => op_only_shared_deref_reads(discr, lid),
                    T::Assert { cond, .. } => op_only_shared_deref_reads(cond, lid),
                    T::Call { func, args, destination, .. } => {
                        destination.local != lid
                            && op_only_shared_deref_reads(func, lid)
                            && args.iter().all(|a| op_only_shared_deref_reads(&a.node, lid))
                    }
                    T::Drop { place, .. } => place.local != lid,
                    T::Goto { .. }
                    | T::FalseEdge { .. }
                    | T::FalseUnwind { .. }
                    | T::Return
                    | T::Unreachable
                    | T::UnwindResume
                    | T::UnwindTerminate(_)
                    | T::CoroutineDrop => true,
                    _ => !terminator_mentions_local(&t.kind, lid),
                }
            };
            if !t_ok {
                return false;
            }
        }
    }
    saw_def
}

fn op_local(o: &mir::Operand<'_>, lid: mir::Local) -> bool {
    o.place().is_some_and(|p| p.local == lid)
}

fn rvalue_mentions_local(rv: &mir::Rvalue<'_>, lid: mir::Local) -> bool {
    use mir::Rvalue as R;
    match rv {
        R::Use(o, _)
        | R::Repeat(o, _)
        | R::Cast(_, o, _)
        | R::UnaryOp(_, o)
        | R::WrapUnsafeBinder(o, _) => op_local(o, lid),
        R::BinaryOp(_, ops) => op_local(&ops.0, lid) || op_local(&ops.1, lid),
        R::Aggregate(_, ops) => ops.iter().any(|o| op_local(o, lid)),
        R::Ref(_, _, p)
        | R::RawPtr(_, p)
        | R::Discriminant(p)
        | R::CopyForDeref(p)
        | R::Reborrow(_, _, p) => p.local == lid,
        R::ThreadLocalRef(_) => false,
    }
}

fn terminator_mentions_local(kind: &mir::TerminatorKind<'_>, lid: mir::Local) -> bool {
    use mir::TerminatorKind as T;
    match kind {
        T::Goto { .. }
        | T::FalseEdge { .. }
        | T::FalseUnwind { .. }
        | T::Return
        | T::Unreachable
        | T::UnwindResume
        | T::UnwindTerminate(_)
        | T::CoroutineDrop => false,
        T::SwitchInt { discr, .. } => op_local(discr, lid),
        T::Assert { cond, .. } => op_local(cond, lid),
        T::Call { func, args, destination, .. } => {
            destination.local == lid
                || op_local(func, lid)
                || args.iter().any(|a| op_local(&a.node, lid))
        }
        T::Drop { place, .. } => place.local == lid,
        _ => true,
    }
}

fn rvalue_ok_for_promoted_box(rv: &mir::Rvalue<'_>, lid: mir::Local) -> bool {
    use mir::Rvalue as R;
    match rv {
        R::UnaryOp(mir::UnOp::PtrMetadata, op) => {
            op.place().is_some_and(|p| p.local == lid && p.projection.is_empty())
                || op_only_shared_deref_reads(op, lid)
        }
        R::Ref(_, bk, p) => {
            p.local != lid
                || (matches!(bk, mir::BorrowKind::Shared)
                    && matches!(p.projection.as_slice(), [mir::ProjectionElem::Deref]))
        }
        R::RawPtr(_, p) | R::Discriminant(p) | R::CopyForDeref(p) | R::Reborrow(_, _, p) => {
            p.local != lid
        }
        R::Use(o, _)
        | R::Repeat(o, _)
        | R::Cast(_, o, _)
        | R::UnaryOp(_, o)
        | R::WrapUnsafeBinder(o, _) => op_only_shared_deref_reads(o, lid),
        R::BinaryOp(_, ops) => {
            op_only_shared_deref_reads(&ops.0, lid) && op_only_shared_deref_reads(&ops.1, lid)
        }
        R::Aggregate(_, ops) => ops.iter().all(|o| op_only_shared_deref_reads(o, lid)),
        R::ThreadLocalRef(_) => true,
    }
}

pub(super) fn collect_exempt_ptr_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
) -> ExemptPtrLocals {
    let (mut promoted_box, mut fake_meta) = (BTreeSet::new(), BTreeSet::new());
    for lid in body.local_decls.indices().skip(body.arg_count + 1) {
        if let ty::RawPtr(pt, mir::Mutability::Not) = *body.local_decls[lid].ty.kind() {
            if is_box_ty(tcx, pt).is_none()
                && is_vec_ty(tcx, pt).is_none()
                && check_single_use_raw_ptr(tcx, body, lid, pt, false)
            {
                promoted_box.insert(lid);
            } else if check_single_use_raw_ptr(tcx, body, lid, pt, true) {
                fake_meta.insert(lid);
            }
        }
    }
    ExemptPtrLocals { promoted_box, fake_meta }
}

pub(super) fn enum_layout_ok<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>, variants_len: usize) -> bool {
    let Ok(layout) = tcx.layout_of(TypingEnv::fully_monomorphized().as_query_input(t)) else {
        return false;
    };
    match &layout.variants {
        Variants::Empty => {
            variants_len == 0
                && layout.is_uninhabited()
                && layout.size.bytes() == 0
                && layout.align.abi.bytes() == 1
        }
        Variants::Single { index } => {
            index.as_usize() == 0
                && layout.size.bytes() == 0
                && layout.align.abi.bytes() == 1
                && variants_len == 1
        }
        Variants::Multiple { tag, tag_encoding: TagEncoding::Direct, tag_field, .. }
            if tag_field.as_usize() == 0 =>
        {
            matches!(
                tag.primitive(),
                Primitive::Int(i, _)
                    if layout.size.bytes() == i.size().bytes()
                        && layout.align.abi.bytes() == layout.size.bytes()
            )
        }
        _ => false,
    }
}

/// Layout admission for Profile v2/v3 `MirTy.adtEnum` enums (payload enums,
/// overaligned fieldless or zero-variant enums, TB-mode `!Freeze` enums, and
/// uninhabited payload enums), mirroring
/// `trusted/rustc-capture/src/extract/types.rs::adt_enum_ty` and
/// `empty_enum_ty`.
pub(super) fn adt_enum_layout_ok<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
) -> bool {
    let mono = TypingEnv::fully_monomorphized();
    if adt.repr().packed() || t.has_unsafe_fields() || !t.is_unpin(tcx, mono) {
        return false;
    }
    let Ok(layout) = tcx.layout_of(mono.as_query_input(t)) else {
        return false;
    };
    let size = layout.size.bytes();
    let align = layout.align.abi.bytes();
    if size >= (1u64 << 61)
        || align == 0
        || align.trailing_zeros() > 29
        || !size.is_multiple_of(align)
    {
        return false;
    }
    let n = adt.variants().len();
    if layout.is_uninhabited() {
        return !adt.has_dtor(tcx)
            && (matches!(layout.variants, Variants::Empty)
                || matches!(layout.variants, Variants::Single { index } if index.as_usize() < n));
    }
    match &layout.variants {
        Variants::Single { index } => {
            index.as_usize() < n
                && (!adt.variants().iter().all(|v| v.fields.is_empty()) || size == 0)
        }
        Variants::Multiple { tag, tag_encoding, tag_field, .. } => {
            matches!(tag.primitive(), Primitive::Int(..) | Primitive::Pointer(_))
                && (matches!(&layout.fields, FieldsShape::Arbitrary { offsets, .. } if offsets.get(*tag_field).is_some())
                    || (matches!(&layout.fields, FieldsShape::Primitive)
                        && tag_field.as_usize() == 0))
                && matches!(tag_encoding, TagEncoding::Direct | TagEncoding::Niche { .. })
        }
        _ => false,
    }
}

fn is_scalar_opt_payload(t: Ty<'_>) -> bool {
    matches!(t.kind(), ty::Bool | ty::Int(_) | ty::Uint(_))
        || matches!(t.kind(), ty::Tuple(ts) if ts.is_empty())
}

pub(super) fn is_core_phantom_data(tcx: TyCtxt<'_>, adt: ty::AdtDef<'_>) -> bool {
    !adt.did().is_local()
        && Some(adt.did().krate) == ctfe::sysroot_core_crate(tcx)
        && adt.is_struct()
        && adt.is_phantom_data()
        && ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref()
            == Some("core::marker::PhantomData")
}

fn walk_has_value_ptr_or_ref(tcx: TyCtxt<'_>, t: Ty<'_>) -> bool {
    let mut walk = t.walk();
    while let Some(arg) = walk.next() {
        if let Some(inner) = arg.as_type() {
            match inner.kind() {
                ty::FnDef(..) | ty::FnPtr(..) => walk.skip_current_subtree(),
                ty::Adt(adt, _) if is_core_phantom_data(tcx, *adt) => {
                    walk.skip_current_subtree();
                }
                ty::Ref(..) | ty::RawPtr(..) => return true,
                _ => {}
            }
        }
    }
    false
}

fn local_enum_lifetime_only_ok(
    tcx: TyCtxt<'_>,
    adt: ty::AdtDef<'_>,
    args: ty::GenericArgsRef<'_>,
) -> bool {
    (args.is_empty() || tcx.as_lang_item(adt.did()).is_none())
        && args.iter().all(|a| a.as_region().is_some())
        && tcx
            .generics_of(adt.did())
            .own_params
            .iter()
            .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
        && tcx.predicates_of(adt.did()).predicates.iter().all(|(clause, _)| {
            matches!(clause.kind().skip_binder(), ty::ClauseKind::RegionOutlives(_))
        })
}

/// Mirror `trusted/rustc-capture/src/extract/types.rs` (`ty_in` +
/// `local_instance_key`) for crate-local struct and enum generic arguments:
/// admits non-generic enums, lifetime-only enums (with at most
/// region-outlives predicates), lifetime-only structs (with empty
/// predicates), and concrete type and/or scalar-const generic instantiations
/// (excluding lang items and non-scalar const values).
pub(super) fn local_adt_generics_ok<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> bool {
    if adt.is_enum() && local_enum_lifetime_only_ok(tcx, adt, args) {
        return true;
    }
    if args.iter().all(|a| a.as_region().is_some()) {
        return adt.is_struct()
            && tcx
                .generics_of(adt.did())
                .own_params
                .iter()
                .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
            && tcx.predicates_of(adt.did()).predicates.is_empty();
    }
    if tcx.as_lang_item(adt.did()).is_some()
        || (args.types().next().is_none() && args.consts().next().is_none())
        || t.has_non_region_param()
        || t.has_non_region_infer()
        || t.has_aliases()
        || t.has_escaping_bound_vars()
        || t.has_placeholders()
        || t.references_error()
    {
        return false;
    }
    for ct in args.consts() {
        let ty::ConstKind::Value(cv) = ct.kind() else {
            return false;
        };
        if !matches!(cv.ty.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_))
            || !matches!(*cv.valtree, ty::ValTreeKind::Leaf(_))
        {
            return false;
        }
    }
    true
}

/// Whether `t` contains a `&`/`&mut` reference or `*const`/`*mut` raw-pointer
/// leaf (transitively through structs, arrays, tuples, or `Option`), mirroring
/// `Trusted.MirSemantics.tyHasPtrOrRefLeafV2` without looping on recursive
/// definitions.
/// Whether `t` mentions any `ty::Closure` anywhere in its type tree.
pub(super) fn mentions_closure(t: Ty<'_>) -> bool {
    t.walk().any(|a| a.as_type().is_some_and(|inner| matches!(inner.kind(), ty::Closure(..))))
}

/// If `t` is a plain closure value `C`, `&C`, or `&mut C`, return the inner
/// closure `DefId`.
pub(super) fn plain_closure_def(t: Ty<'_>) -> Option<DefId> {
    match *t.kind() {
        ty::Closure(def, _) => Some(def),
        ty::Ref(_, pt, _) => match *pt.kind() {
            ty::Closure(def, _) => Some(def),
            _ => None,
        },
        _ => None,
    }
}

/// Mirror `extract/closures.rs::check_static_closure_def`: a plain local
/// (non-coroutine) closure without `#[track_caller]`, nested only in other
/// such closures inside a crate-local function/method with at most lifetime
/// generics and no predicates.
pub(super) fn is_static_closure_def(tcx: TyCtxt<'_>, def: DefId) -> bool {
    const CLOSURE_SYNTHETIC_PARAMS: usize = 3;
    let Some(mut cur) = def.as_local() else {
        return false;
    };
    loop {
        if tcx.def_kind(cur) != DefKind::Closure
            || tcx.is_coroutine(cur.to_def_id())
            || !matches!(
                tcx.type_of(cur).instantiate_identity().skip_norm_wip().kind(),
                ty::Closure(..)
            )
        {
            return false;
        }
        let gens = tcx.generics_of(cur);
        if gens.own_params.len() != CLOSURE_SYNTHETIC_PARAMS
            || gens
                .own_params
                .iter()
                .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Type { .. }))
            || !tcx.predicates_of(cur).predicates.is_empty()
        {
            return false;
        }
        let parent = tcx.local_parent(cur);
        match tcx.def_kind(parent) {
            DefKind::Closure => cur = parent,
            DefKind::Fn | DefKind::AssocFn => {
                let mut g = Some(parent.to_def_id());
                while let Some(gd) = g {
                    let gs = tcx.generics_of(gd);
                    if gs
                        .own_params
                        .iter()
                        .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                        || !tcx.predicates_of(gd).predicates.is_empty()
                    {
                        return false;
                    }
                    g = gs.parent;
                }
                break;
            }
            _ => return false,
        }
    }
    !tcx.codegen_fn_attrs(def).flags.contains(CodegenFnAttrFlags::TRACK_CALLER)
}

/// Returns `(has_ref_leaf, has_raw_ptr_leaf)` transitively through structs,
/// `Cell`/`UnsafeCell`, `ManuallyDrop`, arrays, tuples, `Option`, and closures
/// without looping on recursive definitions or descending into `FnDef`/`FnPtr`.
pub(super) fn ty_ptr_ref_leaves<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    visiting: &mut Vec<DefId>,
    depth: u32,
) -> (bool, bool) {
    if depth > 256 {
        return (false, false);
    }
    let next = depth + 1;
    let fold_iter =
        |iter: &mut dyn Iterator<Item = Ty<'tcx>>, visiting: &mut Vec<DefId>| -> (bool, bool) {
            let (mut r, mut p) = (false, false);
            for elem in iter {
                let (er, ep) = ty_ptr_ref_leaves(tcx, elem, visiting, next);
                r |= er;
                p |= ep;
                if r && p {
                    break;
                }
            }
            (r, p)
        };
    match *t.kind() {
        ty::Ref(..) => (true, false),
        ty::RawPtr(..) => (false, true),
        ty::Array(e, _) => ty_ptr_ref_leaves(tcx, e, visiting, next),
        ty::Tuple(ts) => fold_iter(&mut ts.iter(), visiting),
        ty::Adt(adt, args) if args.len() == 1 && adt.is_enum() && is_core_opt(tcx, adt.did()) => {
            args[0]
                .as_type()
                .map_or((false, false), |inner| ty_ptr_ref_leaves(tcx, inner, visiting, next))
        }
        ty::Adt(adt, args)
            if args.len() == 1
                && adt.is_struct()
                && (is_core_cell_or_unsafe_cell(tcx, adt, args)
                    || is_core_manually_drop(tcx, adt)) =>
        {
            let mono = TypingEnv::fully_monomorphized();
            args[0].as_type().map_or((false, false), |inner| {
                let inner = tcx
                    .try_normalize_erasing_regions(mono, ty::Unnormalized::new(inner))
                    .unwrap_or(inner);
                ty_ptr_ref_leaves(tcx, inner, visiting, next)
            })
        }
        ty::Adt(adt, args) if adt.did().is_local() && adt.is_struct() => {
            if visiting.contains(&adt.did()) {
                return (false, false);
            }
            let mono = TypingEnv::fully_monomorphized();
            visiting.push(adt.did());
            let mut fields = adt.all_fields().map(|f| {
                let raw = f.ty(tcx, args);
                tcx.try_normalize_erasing_regions(mono, raw).unwrap_or_else(|_| raw.skip_norm_wip())
            });
            let res = fold_iter(&mut fields, visiting);
            visiting.pop();
            res
        }
        ty::Closure(_, args) => {
            let mono = TypingEnv::fully_monomorphized();
            let mut upvars = args.as_closure().upvar_tys().iter().map(|u| {
                tcx.try_normalize_erasing_regions(mono, ty::Unnormalized::new(u)).unwrap_or(u)
            });
            fold_iter(&mut upvars, visiting)
        }
        _ => (false, false),
    }
}

pub(super) fn ty_has_ptr_or_ref_leaf<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    visiting: &mut Vec<DefId>,
    depth: u32,
) -> bool {
    let (r, p) = ty_ptr_ref_leaves(tcx, t, visiting, depth);
    r || p
}

/// Mirror `ir::Ty::is_supported_tb_struct` and
/// `Trusted.MirSemantics.isSupportedTbStructTy`: a struct whose direct fields
/// are either heap-handle-free owned data or raw pointers to supported
/// heap-handle-free v2 pointees (`*[E]` requires `is_sized_no_ref(E)`).
fn is_supported_tb_struct_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> bool {
    if !adt.is_struct() {
        return false;
    }
    let mono = TypingEnv::fully_monomorphized();
    let r = adt.repr();
    if r.simd()
        || r.scalable()
        || t.has_unsafe_fields()
        || !t.is_unpin(tcx, mono)
        || !tcx
            .layout_of(mono.as_query_input(t))
            .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized())
    {
        return false;
    }
    adt.all_fields().all(|f| {
        let raw = f.ty(tcx, args);
        let fty =
            tcx.try_normalize_erasing_regions(mono, raw).unwrap_or_else(|_| raw.skip_norm_wip());
        match *fty.kind() {
            ty::RawPtr(pt, _) => match *pt.kind() {
                ty::Slice(elem) => {
                    crate::calls::is_sized_no_ref(tcx, elem, 0)
                        && !crate::calls::has_heap_handle(tcx, elem, &mut Vec::new())
                }
                ty::Str | ty::Ref(..) | ty::RawPtr(..) | ty::Dynamic(..) => false,
                _ => {
                    tcx.layout_of(mono.as_query_input(pt)).is_ok_and(|l| !l.is_unsized())
                        && !crate::calls::has_heap_handle(tcx, pt, &mut Vec::new())
                        && (crate::calls::is_sized_no_ref(tcx, pt, 0)
                            || super::walker::owned_data_info(tcx, mono, pt, &mut Vec::new(), 0).0
                            || super::walker::is_const_plain_data(tcx, pt, &mut Vec::new(), 0))
                }
            },
            _ => {
                super::walker::owned_data_info(tcx, mono, fty, &mut Vec::new(), 0).0
                    && !crate::calls::has_heap_handle(tcx, fty, &mut Vec::new())
            }
        }
    })
}

const B_TB_MIXED_HEAP_RAW: &str = "tb_mixed_heap_handle_raw_ptr";
const B_REF_RAW_PTR_STRUCT: &str = "ty_ref_to_raw_ptr_struct";
const B_NESTED_REF: &str = "ty_nested_ref_or_ref_in_pointee";
const B_PTR_TO_PTR: &str = "ty_ptr_to_ptr";
const B_STRUCT: &str = "ty_struct_packed_simd_unsafecell_ref_fields_drop";
const B_ENUM: &str = "ty_enum_with_payload_or_uninhabited_or_overaligned";

/// Approximates `trusted/rustc-capture`'s type and layout admission gates
/// (`is_supported_v2_local`, `is_owned_data`, `is_sized_no_ref`,
/// `is_supported_v2_data`, `is_option_payload_supported_v2`,
/// `has_heap_handle_tb`/`has_raw_ptr_tb`, `struct_ty`, and `enum_tag_repr`),
/// erring on the conservative side so unsupported MIR types are never
/// miscounted as admitted.
struct TyClassifier<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    rec: &'a mut RawFunctionInput,
    visiting: Vec<DefId>,
    has_heap_handle: bool,
    has_raw_ptr: bool,
    is_sig: bool,
}

impl<'tcx> TyClassifier<'_, 'tcx> {
    fn check(&mut self, t: Ty<'tcx>, ctx: TyCtx, in_handle: bool, depth: u32) {
        if depth > 256 {
            let b = if self.has_heap_handle && self.has_raw_ptr {
                B_TB_MIXED_HEAP_RAW
            } else {
                B_STRUCT
            };
            return blk(self.rec, b);
        }
        let next = depth + 1;
        match *t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Never => {}
            // `f32` and `f64` are admitted as opaque bit patterns; operations
            // that interpret their bits are blocked in `BodyWalker::rvalue`.
            ty::Float(f) if matches!(f.bit_width(), 32 | 64) => {}
            ty::Float(_) => blk(self.rec, "ty_floats"),
            ty::Str => {
                if !matches!(ctx, TyCtx::Ref { .. } | TyCtx::RawPtr) {
                    blk(self.rec, B_STRUCT);
                }
            }
            ty::Slice(e) => match ctx {
                TyCtx::Ref { .. } => self.check(
                    e,
                    TyCtx::SliceElem { raw: false, in_ptr_struct: false },
                    false,
                    next,
                ),
                TyCtx::RawPtr => {
                    self.check(e, TyCtx::SliceElem { raw: true, in_ptr_struct: false }, false, next)
                }
                _ => blk(self.rec, B_STRUCT),
            },
            ty::Array(e, len) => {
                if len.has_param() || len.has_aliases() {
                    blk(self.rec, "ty_param_const_generic");
                }
                if ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true }) {
                    blk(self.rec, B_STRUCT);
                }
                let elem_ctx = if matches!(ctx, TyCtx::Local | TyCtx::PtrOrRefStructField)
                    && matches!(e.kind(), ty::Adt(a, _) if a.did().is_local() && a.is_struct())
                    && ty_has_ptr_or_ref_leaf(self.tcx, e, &mut self.visiting.clone(), 0)
                {
                    TyCtx::PtrOrRefStructField
                } else {
                    TyCtx::Data
                };
                self.check(e, elem_ctx, false, next);
            }
            ty::Tuple(ts) if ts.is_empty() => {}
            ty::Tuple(ts) => {
                let is_overflow_pair = ts.len() == 2
                    && matches!(ts[0].kind(), ty::Int(_) | ty::Uint(_))
                    && ts[1].is_bool();
                let mono = TypingEnv::fully_monomorphized();
                let all_owned = !is_overflow_pair
                    && ts.iter().all(|e| {
                        super::walker::owned_data_info(self.tcx, mono, e, &mut Vec::new(), 0).0
                    });
                if all_owned {
                    if self.tcx.layout_of(mono.as_query_input(t)).is_ok_and(|l| l.is_uninhabited())
                        || ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
                    {
                        blk(self.rec, B_STRUCT);
                    }
                    let fctx = if ctx == TyCtx::Local {
                        TyCtx::Local
                    } else if matches!(
                        ctx,
                        TyCtx::Data
                            | TyCtx::RawPtr
                            | TyCtx::SliceElem { raw: true, .. }
                            | TyCtx::PtrOrRefStructField
                    ) {
                        TyCtx::Data
                    } else {
                        TyCtx::Owned
                    };
                    for e in ts.iter() {
                        self.check(e, fctx, false, next);
                    }
                } else {
                    if ctx != TyCtx::Local {
                        let (has_ref, has_raw) =
                            ty_ptr_ref_leaves(self.tcx, t, &mut self.visiting.clone(), 0);
                        let b = if matches!(
                            ctx,
                            TyCtx::Owned | TyCtx::Data | TyCtx::PtrOrRefStructField
                        ) {
                            B_STRUCT
                        } else if has_ref {
                            B_NESTED_REF
                        } else if has_raw {
                            B_PTR_TO_PTR
                        } else {
                            B_STRUCT
                        };
                        blk(self.rec, b);
                    }
                    for e in ts.iter() {
                        self.check(e, ctx, false, next);
                    }
                }
            }
            ty::Ref(_, pt, m) => {
                if ctx == TyCtx::PtrOrRefStructField {
                    match *pt.kind() {
                        ty::Str => {}
                        ty::Slice(e) => self.check(
                            e,
                            TyCtx::SliceElem { raw: false, in_ptr_struct: false },
                            false,
                            next,
                        ),
                        ty::Ref(..) | ty::RawPtr(..) => {
                            blk(self.rec, B_STRUCT);
                            self.check(
                                pt,
                                TyCtx::Ref { shared: m.is_not(), nested: true },
                                false,
                                next,
                            );
                        }
                        _ => self.check(
                            pt,
                            TyCtx::Ref { shared: m.is_not(), nested: false },
                            false,
                            next,
                        ),
                    }
                    return;
                }
                if ctx != TyCtx::Local {
                    blk(self.rec, if ctx == TyCtx::RawPtr { B_PTR_TO_PTR } else { B_NESTED_REF });
                    self.check(pt, TyCtx::Ref { shared: m.is_not(), nested: true }, false, next);
                    return;
                }
                match *pt.kind() {
                    ty::Str => {}
                    ty::Slice(e) => self.check(
                        e,
                        TyCtx::SliceElem { raw: false, in_ptr_struct: false },
                        false,
                        next,
                    ),
                    ty::Ref(_, ipt, im) => {
                        let ok = !self.is_sig
                            && m.is_not()
                            && match *ipt.kind() {
                                ty::Str | ty::Slice(_) => true,
                                ty::Ref(..) | ty::RawPtr(..) => false,
                                ty::Adt(adt, args)
                                    if is_core_fmt_formatter(self.tcx, adt, args) =>
                                {
                                    false
                                }
                                _ => true,
                            };
                        if !ok {
                            blk(
                                self.rec,
                                if matches!(ipt.kind(), ty::RawPtr(..)) {
                                    B_PTR_TO_PTR
                                } else {
                                    B_NESTED_REF
                                },
                            );
                        }
                        match *ipt.kind() {
                            ty::Str => {}
                            ty::Slice(e) => {
                                self.check(
                                    e,
                                    TyCtx::SliceElem { raw: false, in_ptr_struct: false },
                                    false,
                                    next,
                                );
                            }
                            _ => self.check(
                                ipt,
                                TyCtx::Ref { shared: im.is_not(), nested: true },
                                false,
                                next,
                            ),
                        }
                    }
                    _ => self.check(
                        pt,
                        TyCtx::Ref { shared: m.is_not(), nested: false },
                        false,
                        next,
                    ),
                }
            }
            ty::RawPtr(pt, _) => {
                self.has_raw_ptr = true;
                if ctx != TyCtx::Local && ctx != TyCtx::PtrOrRefStructField {
                    let b = if ctx == TyCtx::Owned && self.has_heap_handle {
                        B_TB_MIXED_HEAP_RAW
                    } else {
                        B_PTR_TO_PTR
                    };
                    blk(self.rec, b);
                }
                match *pt.kind() {
                    ty::Str => {}
                    ty::Slice(e) => self.check(
                        e,
                        TyCtx::SliceElem {
                            raw: true,
                            in_ptr_struct: ctx == TyCtx::PtrOrRefStructField,
                        },
                        false,
                        next,
                    ),
                    ty::Ref(..) | ty::RawPtr(..) => {
                        blk(
                            self.rec,
                            if ctx == TyCtx::PtrOrRefStructField { B_STRUCT } else { B_PTR_TO_PTR },
                        );
                        self.check(pt, TyCtx::RawPtr, false, next);
                    }
                    _ => self.check(pt, TyCtx::RawPtr, false, next),
                }
            }
            ty::Adt(adt, args) => self.check_adt(t, adt, args, ctx, in_handle, next),
            ty::Closure(def, _args) => {
                if !is_static_closure_def(self.tcx, def)
                    || t.has_non_region_param()
                    || t.has_non_region_infer()
                    || t.references_error()
                    || !matches!(ctx, TyCtx::Local | TyCtx::Ref { .. })
                {
                    blk(self.rec, "ty_closure_or_fnptr");
                    return;
                }
                let mono = TypingEnv::fully_monomorphized();
                let t_norm = self
                    .tcx
                    .try_normalize_erasing_regions(mono, ty::Unnormalized::new(t))
                    .unwrap_or(t);
                let ty::Closure(_, norm_args) = *t_norm.kind() else {
                    blk(self.rec, "ty_closure_or_fnptr");
                    return;
                };
                let cargs = norm_args.as_closure();
                let Some(ckind) = cargs.kind_ty().to_opt_closure_kind() else {
                    blk(self.rec, "ty_closure_or_fnptr");
                    return;
                };
                if t_norm.needs_drop(self.tcx, mono)
                    || !t_norm.is_freeze(self.tcx, mono)
                    || !t_norm.is_unpin(self.tcx, mono)
                    || !self
                        .tcx
                        .layout_of(mono.as_query_input(t_norm))
                        .is_ok_and(|l| !l.is_uninhabited())
                {
                    blk(self.rec, "ty_closure_or_fnptr");
                    return;
                }
                let upvars = cargs.upvar_tys();
                if upvars.iter().any(mentions_closure) {
                    blk(self.rec, "ty_closure_or_fnptr");
                    return;
                }
                let (has_ref, has_raw) =
                    ty_ptr_ref_leaves(self.tcx, t_norm, &mut self.visiting.clone(), 0);
                let has_ptr_or_ref = has_ref || has_raw;
                if has_ptr_or_ref {
                    if ckind != ty::ClosureKind::FnOnce {
                        blk(self.rec, "ty_closure_or_fnptr");
                    }
                    if ctx != TyCtx::Local {
                        blk(self.rec, if has_ref { B_NESTED_REF } else { B_REF_RAW_PTR_STRUCT });
                    }
                }
                let fctx = if has_ptr_or_ref { TyCtx::PtrOrRefStructField } else { TyCtx::Owned };
                for upvar in upvars.iter() {
                    let norm_u = self
                        .tcx
                        .try_normalize_erasing_regions(mono, ty::Unnormalized::new(upvar))
                        .unwrap_or(upvar);
                    self.check(norm_u, fctx, false, next);
                }
            }
            ty::FnDef(..) | ty::FnPtr(..) => {
                if t.has_non_region_param() || t.has_aliases() {
                    blk(self.rec, "ty_param_const_generic");
                }
            }
            ty::CoroutineClosure(..) => {
                blk(self.rec, "ty_closure_or_fnptr");
            }
            ty::Coroutine(..) | ty::CoroutineWitness(..) => blk(self.rec, "ty_coroutine_witness"),
            ty::Foreign(_) => blk(self.rec, "ty_foreign_extern_type"),
            ty::Dynamic(..) => {
                blk(self.rec, "ty_dyn_trait_object");
                blk(self.rec, "trait_objects_and_vtables");
            }
            _ => blk(self.rec, "ty_param_const_generic"),
        }
    }

    /// Pointer-free sysroot `MaybeUninit<T>`, mirroring
    /// `trusted/rustc-capture`'s `extract::types::maybe_uninit_ty`: a
    /// transparent, `Drop`-free, concrete, `Freeze` union with an inhabited
    /// layout whose payload `T` is sized, inhabited, free of references and
    /// raw pointers, and Profile v2 data ([`maybe_uninit_payload_ok`]).
    /// Everything else is refused.
    fn check_maybe_uninit(
        &mut self,
        t: Ty<'tcx>,
        adt: ty::AdtDef<'tcx>,
        args: ty::GenericArgsRef<'tcx>,
        ctx: TyCtx,
        next: u32,
    ) {
        let mono = TypingEnv::fully_monomorphized();
        let Some(inner) = args[0].as_type() else {
            blk(self.rec, "ty_union");
            return;
        };
        let inner = self
            .tcx
            .try_normalize_erasing_regions(mono, ty::Unnormalized::new(inner))
            .unwrap_or(inner);
        let inhabited_sized = |x: Ty<'tcx>| {
            self.tcx
                .layout_of(mono.as_query_input(x))
                .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized())
        };
        let ok = adt.repr().transparent()
            && !adt.has_dtor(self.tcx)
            && !t.has_non_region_param()
            && !t.has_non_region_infer()
            && !t.has_aliases()
            && !t.references_error()
            && !t.has_unsafe_fields()
            && t.is_freeze(self.tcx, mono)
            && inhabited_sized(t)
            && inhabited_sized(inner)
            && !walk_has_value_ptr_or_ref(self.tcx, inner)
            && maybe_uninit_payload_ok(self.tcx, inner, &mut self.visiting.clone(), 0)
            && ctx != (TyCtx::SliceElem { raw: true, in_ptr_struct: true });
        if !ok {
            blk(self.rec, "ty_union");
            return;
        }
        self.check(inner, TyCtx::Data, false, next);
    }

    fn check_adt(
        &mut self,
        t: Ty<'tcx>,
        adt: ty::AdtDef<'tcx>,
        args: ty::GenericArgsRef<'tcx>,
        ctx: TyCtx,
        in_handle: bool,
        next: u32,
    ) {
        if args.iter().any(|a| a.as_region().is_none() && (a.has_param() || a.has_aliases())) {
            blk(self.rec, "ty_param_const_generic");
        }
        if adt.is_union() {
            if args.len() == 1 && is_core_maybe_uninit(self.tcx, adt) {
                self.check_maybe_uninit(t, adt, args, ctx, next);
                return;
            }
            if !adt.did().is_local() || args.consts().next().is_some() {
                blk(self.rec, "ty_union");
                return;
            }
            if self.visiting.contains(&adt.did()) {
                blk(self.rec, "ty_union");
                return;
            }
            let mono = TypingEnv::fully_monomorphized();
            let r = adt.repr();
            let layout_ok = self
                .tcx
                .layout_of(mono.as_query_input(t))
                .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized());
            if r.packed()
                || r.simd()
                || r.scalable()
                || adt.has_dtor(self.tcx)
                || t.has_unsafe_fields()
                || !t.is_freeze(self.tcx, mono)
                || !layout_ok
                || adt.non_enum_variant().fields.is_empty()
            {
                blk(self.rec, "ty_union");
                return;
            }
            self.visiting.push(adt.did());
            for f in &adt.non_enum_variant().fields {
                let raw = f.ty(self.tcx, args);
                let fty = self
                    .tcx
                    .try_normalize_erasing_regions(mono, raw)
                    .unwrap_or_else(|_| raw.skip_norm_wip());
                if walk_has_value_ptr_or_ref(self.tcx, fty) {
                    blk(self.rec, "ty_union");
                }
                self.check(fty, TyCtx::Data, false, next);
            }
            self.visiting.pop();
            return;
        }
        let handle_ctx = matches!(
            ctx,
            TyCtx::Local | TyCtx::Owned | TyCtx::Ref { .. } | TyCtx::SliceElem { raw: false, .. }
        );
        if let Some(inner) = is_box_ty(self.tcx, t) {
            self.has_heap_handle = true;
            if !handle_ctx {
                blk(
                    self.rec,
                    if ctx == TyCtx::PtrOrRefStructField { B_STRUCT } else { B_TB_MIXED_HEAP_RAW },
                );
            }
            match *inner.kind() {
                ty::Slice(e) => self.check(e, TyCtx::Owned, false, next),
                ty::Str => blk(self.rec, B_STRUCT),
                _ => self.check(inner, TyCtx::Owned, true, next),
            }
            return;
        }
        if let Some(inner) = is_vec_ty(self.tcx, t) {
            self.has_heap_handle = true;
            if !handle_ctx {
                blk(
                    self.rec,
                    if ctx == TyCtx::PtrOrRefStructField { B_STRUCT } else { B_TB_MIXED_HEAP_RAW },
                );
            }
            self.check(inner, TyCtx::Owned, true, next);
            return;
        }
        if args.len() == 1 && adt.is_enum() && is_core_opt(self.tcx, adt.did()) {
            if let Some(inner) = args[0].as_type() {
                let mono = TypingEnv::fully_monomorphized();
                let inner = self
                    .tcx
                    .try_normalize_erasing_regions(mono, ty::Unnormalized::new(inner))
                    .unwrap_or(inner);
                if is_box_ty(self.tcx, inner).is_some() || is_vec_ty(self.tcx, inner).is_some() {
                    self.check(inner, ctx, false, next);
                    return;
                }
                if is_scalar_opt_payload(inner) {
                    self.check(inner, ctx, false, next);
                    return;
                }
                if super::walker::owned_data_info(self.tcx, mono, inner, &mut Vec::new(), 0).0 {
                    if !adt_enum_layout_ok(self.tcx, t, adt)
                        || ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
                    {
                        blk(self.rec, B_ENUM);
                    }
                    let inner_ctx = if matches!(
                        ctx,
                        TyCtx::RawPtr
                            | TyCtx::SliceElem { raw: true, .. }
                            | TyCtx::Data
                            | TyCtx::PtrOrRefStructField
                    ) {
                        TyCtx::Data
                    } else {
                        TyCtx::Owned
                    };
                    self.check(inner, inner_ctx, false, next);
                    return;
                }
                match ctx {
                    TyCtx::Local => match *inner.kind() {
                        ty::Ref(_, ipt, _) => {
                            if matches!(ipt.kind(), ty::Ref(..)) {
                                blk(self.rec, B_NESTED_REF);
                            } else if is_core_fmt_formatter_ty(self.tcx, ipt) {
                                blk(self.rec, B_ENUM);
                            }
                            self.check(inner, TyCtx::Local, false, next);
                        }
                        ty::RawPtr(..) => self.check(inner, TyCtx::Local, false, next),
                        _ => {
                            blk(self.rec, B_ENUM);
                            self.check(inner, TyCtx::Local, false, next);
                        }
                    },
                    TyCtx::Ref { .. } | TyCtx::RawPtr | TyCtx::SliceElem { .. } => {
                        match *inner.kind() {
                            ty::Ref(..) => {
                                blk(self.rec, B_NESTED_REF);
                                self.check(inner, ctx, false, next);
                            }
                            ty::RawPtr(..) => {
                                blk(self.rec, B_PTR_TO_PTR);
                                self.check(inner, ctx, false, next);
                            }
                            _ => {
                                let (has_ref, has_raw) = ty_ptr_ref_leaves(
                                    self.tcx,
                                    inner,
                                    &mut self.visiting.clone(),
                                    0,
                                );
                                if has_ref {
                                    blk(self.rec, B_NESTED_REF);
                                } else if has_raw {
                                    blk(self.rec, B_PTR_TO_PTR);
                                } else {
                                    blk(self.rec, B_ENUM);
                                }
                                self.check(inner, ctx, false, next);
                            }
                        }
                    }
                    TyCtx::Owned | TyCtx::Data | TyCtx::PtrOrRefStructField => {
                        blk(self.rec, B_ENUM);
                        self.check(inner, ctx, false, next);
                    }
                }
            }
            return;
        }
        if is_core_nonzero(self.tcx, adt, args) || is_core_infallible(self.tcx, adt, args) {
            return;
        }
        if is_core_cell_or_unsafe_cell(self.tcx, adt, args) {
            let mono = TypingEnv::fully_monomorphized();
            let Some(inner) = args[0].as_type() else {
                blk(self.rec, B_STRUCT);
                return;
            };
            let inner = self
                .tcx
                .try_normalize_erasing_regions(mono, ty::Unnormalized::new(inner))
                .unwrap_or(inner);
            let layout_ok = self
                .tcx
                .layout_of(mono.as_query_input(t))
                .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized());
            if !adt.repr().transparent()
                || t.has_unsafe_fields()
                || !t.is_unpin(self.tcx, mono)
                || !layout_ok
                || ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
            {
                blk(self.rec, B_STRUCT);
                return;
            }
            let (has_ref, has_raw) =
                ty_ptr_ref_leaves(self.tcx, inner, &mut self.visiting.clone(), 0);
            if has_ref {
                let b =
                    if matches!(ctx, TyCtx::Ref { .. } | TyCtx::RawPtr | TyCtx::SliceElem { .. }) {
                        B_NESTED_REF
                    } else {
                        B_STRUCT
                    };
                blk(self.rec, b);
            } else if has_raw {
                self.has_raw_ptr = true;
                let tb_ok = matches!(ctx, TyCtx::Ref { nested: false, .. } | TyCtx::RawPtr)
                    && self.tcx.is_lang_item(adt.did(), LangItem::UnsafeCell)
                    && is_supported_tb_struct_ty(self.tcx, t, adt, args);
                if !matches!(ctx, TyCtx::Local | TyCtx::PtrOrRefStructField) && !tb_ok {
                    blk(
                        self.rec,
                        if matches!(ctx, TyCtx::Owned | TyCtx::Data) {
                            B_STRUCT
                        } else {
                            B_REF_RAW_PTR_STRUCT
                        },
                    );
                }
            }
            let fctx = if has_raw {
                TyCtx::PtrOrRefStructField
            } else if matches!(
                ctx,
                TyCtx::Data
                    | TyCtx::RawPtr
                    | TyCtx::SliceElem { raw: true, .. }
                    | TyCtx::PtrOrRefStructField
            ) {
                TyCtx::Data
            } else {
                TyCtx::Owned
            };
            self.check(inner, fctx, false, next);
            return;
        }
        if adt.is_struct() {
            if let Some(rk) = core_range_kind(self.tcx, adt.did()) {
                let mono = TypingEnv::fully_monomorphized();
                if rk == CoreRangeKind::Full {
                    if !args.is_empty()
                        || ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
                    {
                        blk(self.rec, B_STRUCT);
                    }
                    return;
                }
                if args.len() != 1 {
                    blk(self.rec, B_STRUCT);
                    return;
                }
                let Some(idx) = args[0].as_type() else {
                    blk(self.rec, B_STRUCT);
                    return;
                };
                let is_usize = matches!(idx.kind(), ty::Uint(ty::UintTy::Usize));
                if is_usize
                    && matches!(rk, CoreRangeKind::Range | CoreRangeKind::To | CoreRangeKind::From)
                {
                    if ctx != TyCtx::Local {
                        blk(self.rec, B_STRUCT);
                    }
                    return;
                }
                let idx_owned =
                    super::walker::owned_data_info(self.tcx, mono, idx, &mut Vec::new(), 0).0;
                let layout_ok = self
                    .tcx
                    .layout_of(mono.as_query_input(t))
                    .is_ok_and(|l| !l.is_unsized() && !l.is_uninhabited());
                if !idx_owned
                    || !layout_ok
                    || ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
                {
                    blk(self.rec, B_STRUCT);
                }
                let fctx = if matches!(
                    ctx,
                    TyCtx::Data
                        | TyCtx::RawPtr
                        | TyCtx::SliceElem { raw: true, .. }
                        | TyCtx::PtrOrRefStructField
                ) {
                    TyCtx::Data
                } else {
                    TyCtx::Owned
                };
                self.check(idx, fctx, false, next);
                return;
            }
        }
        if is_core_fmt_formatter(self.tcx, adt, args) {
            if !matches!(ctx, TyCtx::Ref { shared: false, nested: false }) {
                blk(self.rec, B_STRUCT);
            }
            return;
        }
        if is_core_fmt_error(self.tcx, t, adt, args) {
            if ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true }) {
                blk(self.rec, B_STRUCT);
            }
            return;
        }
        if !adt.did().is_local()
            && Some(adt.did().krate) == ctfe::sysroot_core_crate(self.tcx)
            && args.is_empty()
            && self.tcx.is_lang_item(adt.did(), LangItem::OrderingEnum)
        {
            return;
        }
        if args.len() == 1 && is_core_phantom_data(self.tcx, adt) {
            let mono = TypingEnv::fully_monomorphized();
            let norm =
                self.tcx.try_normalize_erasing_regions(mono, ty::Unnormalized::new(t)).unwrap_or(t);
            let ok = args[0].as_type().is_some()
                && !adt.has_dtor(self.tcx)
                && adt.non_enum_variant().fields.is_empty()
                && !norm.has_non_region_param()
                && !norm.has_aliases()
                && !norm.has_non_region_infer()
                && !norm.has_placeholders()
                && !norm.has_escaping_bound_vars()
                && !norm.references_error()
                && !norm.has_unsafe_fields()
                && norm.is_freeze(self.tcx, mono)
                && norm.is_unpin(self.tcx, mono)
                && self.tcx.layout_of(mono.as_query_input(norm)).is_ok_and(|l| {
                    !l.is_unsized()
                        && !l.is_uninhabited()
                        && l.size.bytes() == 0
                        && l.align.abi.bytes() == 1
                });
            if !ok {
                blk(self.rec, B_STRUCT);
            }
            return;
        }
        if args.len() == 1 && adt.is_struct() && is_core_manually_drop(self.tcx, adt) {
            let mono = TypingEnv::fully_monomorphized();
            let Some(inner) = args[0].as_type() else {
                blk(self.rec, B_STRUCT);
                return;
            };
            let inner = self
                .tcx
                .try_normalize_erasing_regions(mono, ty::Unnormalized::new(inner))
                .unwrap_or(inner);
            if adt.has_dtor(self.tcx)
                || !adt.repr().transparent()
                || t.has_unsafe_fields()
                || !t.is_freeze(self.tcx, mono)
                || !self
                    .tcx
                    .layout_of(mono.as_query_input(t))
                    .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized())
                || ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
            {
                blk(self.rec, B_STRUCT);
                return;
            }
            let inner_is_ref_or_ptr = matches!(inner.kind(), ty::Ref(..) | ty::RawPtr(..));
            let fctx = match ctx {
                TyCtx::Local if inner_is_ref_or_ptr => TyCtx::Local,
                TyCtx::Data | TyCtx::RawPtr | TyCtx::SliceElem { raw: true, .. } => TyCtx::Data,
                _ => TyCtx::Owned,
            };
            if fctx != TyCtx::Local && walk_has_value_ptr_or_ref(self.tcx, inner) {
                blk(self.rec, B_STRUCT);
            }
            self.check(inner, fctx, false, next);
            return;
        }
        if args.len() == 2 && adt.is_enum() && is_core_result_or_cf(self.tcx, adt.did()) {
            if ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
                || !adt_enum_layout_ok(self.tcx, t, adt)
            {
                blk(self.rec, B_ENUM);
                return;
            }
            let fctx = if matches!(
                ctx,
                TyCtx::Data | TyCtx::RawPtr | TyCtx::SliceElem { raw: true, .. }
            ) {
                TyCtx::Data
            } else {
                TyCtx::Owned
            };
            for arg in args.types() {
                let shared_ref = ctx == TyCtx::Local
                    && matches!(
                        *arg.kind(),
                        ty::Ref(_, pt, mir::Mutability::Not)
                            if !walk_has_value_ptr_or_ref(self.tcx, pt)
                    );
                if shared_ref {
                    self.check(arg, TyCtx::Local, false, next);
                } else {
                    if walk_has_value_ptr_or_ref(self.tcx, arg) {
                        blk(self.rec, B_ENUM);
                    }
                    self.check(arg, fctx, false, next);
                }
            }
            return;
        }
        if is_admitted_packed_simd_ty(self.tcx, t, adt, args) {
            return;
        }
        if adt.is_struct()
            && !adt.did().is_local()
            && Some(adt.did().krate) == ctfe::sysroot_core_crate(self.tcx)
            && let Some(path) = ctfe::core_or_alloc_def_path(self.tcx, adt.did())
            && matches!(
                path.as_str(),
                "core::cell::BorrowRef"
                    | "core::cell::BorrowRefMut"
                    | "core::cell::Ref"
                    | "core::cell::RefMut"
            )
        {
            let is_guard =
                matches!(path.as_str(), "core::cell::BorrowRef" | "core::cell::BorrowRefMut");
            let mono = TypingEnv::fully_monomorphized();
            let layout_ok = self
                .tcx
                .layout_of(mono.as_query_input(t))
                .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized());
            if ctx != TyCtx::Local || !layout_ok || !t.is_unpin(self.tcx, mono) {
                blk(self.rec, B_STRUCT);
                return;
            }
            if is_guard {
                if args.len() != 1 || args[0].as_region().is_none() {
                    blk(self.rec, B_STRUCT);
                }
            } else {
                self.has_raw_ptr = true;
                if args.len() != 2 || args[0].as_region().is_none() {
                    blk(self.rec, B_STRUCT);
                    return;
                }
                if let Some(pt) = args[1].as_type() {
                    match *pt.kind() {
                        ty::Str => {}
                        ty::Slice(e) => self.check(
                            e,
                            TyCtx::SliceElem { raw: true, in_ptr_struct: true },
                            false,
                            next,
                        ),
                        ty::Ref(..) | ty::RawPtr(..) => {
                            blk(self.rec, B_STRUCT);
                            self.check(pt, TyCtx::RawPtr, false, next);
                        }
                        _ => self.check(pt, TyCtx::RawPtr, false, next),
                    }
                } else {
                    blk(self.rec, B_STRUCT);
                }
            }
            return;
        }
        if !adt.did().is_local() {
            blk(self.rec, if adt.is_enum() { B_ENUM } else { B_STRUCT });
            return;
        }
        if adt.is_enum() {
            if !local_adt_generics_ok(self.tcx, t, adt, args)
                || !adt_enum_layout_ok(self.tcx, t, adt)
                || ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
            {
                blk(self.rec, B_ENUM);
                return;
            }
            if adt.variants().iter().all(|v| v.fields.is_empty()) {
                return;
            }
            if in_handle && args.is_empty() && self.visiting.last() == Some(&adt.did()) {
                return;
            }
            if self.visiting.contains(&adt.did()) {
                blk(self.rec, B_ENUM);
                return;
            }
            let mono = TypingEnv::fully_monomorphized();
            let fctx = if matches!(
                ctx,
                TyCtx::Data | TyCtx::RawPtr | TyCtx::SliceElem { raw: true, .. }
            ) {
                TyCtx::Data
            } else {
                TyCtx::Owned
            };
            self.visiting.push(adt.did());
            for f in adt.all_fields() {
                let raw = f.ty(self.tcx, args);
                let fty = self
                    .tcx
                    .try_normalize_erasing_regions(mono, raw)
                    .unwrap_or_else(|_| raw.skip_norm_wip());
                let shared_ref = ctx == TyCtx::Local
                    && matches!(
                        *fty.kind(),
                        ty::Ref(_, pt, mir::Mutability::Not)
                            if !walk_has_value_ptr_or_ref(self.tcx, pt)
                    );
                if shared_ref {
                    self.check(fty, TyCtx::Local, false, next);
                } else {
                    if walk_has_value_ptr_or_ref(self.tcx, fty) {
                        blk(self.rec, B_ENUM);
                    }
                    self.check(fty, fctx, false, next);
                }
            }
            self.visiting.pop();
            return;
        }
        if ctx == (TyCtx::SliceElem { raw: true, in_ptr_struct: true })
            || !local_adt_generics_ok(self.tcx, t, adt, args)
        {
            blk(self.rec, B_STRUCT);
            return;
        }
        if in_handle && args.is_empty() && self.visiting.last() == Some(&adt.did()) {
            return;
        }
        if self.visiting.contains(&adt.did()) {
            blk(self.rec, B_STRUCT);
            return;
        }
        let mono = TypingEnv::fully_monomorphized();
        let r = adt.repr();
        if r.simd()
            || r.scalable()
            || t.has_unsafe_fields()
            || !t.is_unpin(self.tcx, mono)
            || !self.tcx.layout_of(mono.as_query_input(t)).is_ok_and(|l| !l.is_uninhabited())
        {
            blk(self.rec, B_STRUCT);
        }
        let (has_ref, has_raw) = ty_ptr_ref_leaves(self.tcx, t, &mut self.visiting.clone(), 0);
        let has_ptr_or_ref = has_ref || has_raw;
        if has_ptr_or_ref && !matches!(ctx, TyCtx::Local | TyCtx::PtrOrRefStructField) {
            if matches!(ctx, TyCtx::Owned | TyCtx::Data) {
                blk(self.rec, B_STRUCT);
            } else if has_ref {
                blk(self.rec, B_NESTED_REF);
            } else if matches!(ctx, TyCtx::Ref { nested: false, .. } | TyCtx::RawPtr)
                && is_supported_tb_struct_ty(self.tcx, t, adt, args)
            {
                // Admitted under Profile v3 Tree Borrows
                // (`isSupportedTbLocalTy`).
            } else {
                blk(self.rec, B_REF_RAW_PTR_STRUCT);
            }
        }
        let fctx = if has_ptr_or_ref {
            TyCtx::PtrOrRefStructField
        } else if matches!(
            ctx,
            TyCtx::Data
                | TyCtx::RawPtr
                | TyCtx::SliceElem { raw: true, .. }
                | TyCtx::PtrOrRefStructField
        ) {
            TyCtx::Data
        } else {
            TyCtx::Owned
        };
        self.visiting.push(adt.did());
        for f in adt.all_fields() {
            let raw = f.ty(self.tcx, args);
            let fty = self
                .tcx
                .try_normalize_erasing_regions(mono, raw)
                .unwrap_or_else(|_| raw.skip_norm_wip());
            self.check(fty, fctx, false, next);
        }
        self.visiting.pop();
    }
}

pub(super) fn is_core_manually_drop(tcx: TyCtxt<'_>, adt: ty::AdtDef<'_>) -> bool {
    let did = adt.did();
    !did.is_local() && Some(did.krate) == ctfe::sysroot_core_crate(tcx) && adt.is_manually_drop()
}

/// Whether `adt` is sysroot `core::mem::MaybeUninit` (`#[lang =
/// "maybe_uninit"] #[repr(transparent)] pub union MaybeUninit<T> { uninit: (),
/// value: ManuallyDrop<T> }`), mirroring `trusted/rustc-capture`'s
/// `mir_shared::is_core_maybe_uninit_adt`.
pub(super) fn is_core_maybe_uninit(tcx: TyCtxt<'_>, adt: ty::AdtDef<'_>) -> bool {
    let did = adt.did();
    !did.is_local()
        && Some(did.krate) == ctfe::sysroot_core_crate(tcx)
        && adt.is_union()
        && tcx.is_lang_item(did, LangItem::MaybeUninit)
}

/// Whether `t` may be the payload `T` of an admitted pointer-free
/// `MaybeUninit<T>`.
///
/// This is a conservative mirror of `trusted/rustc-capture`'s
/// `extract::types::maybe_uninit_ty`, which requires the lowering of `T` to
/// satisfy `ir::Ty::is_supported_v2_data` without function pointers. That
/// predicate admits scalars, `()`, `Ordering`, `NonZero`, admitted SIMD
/// vectors, arrays, structs, unions, and enums built from such types, but not
/// tuples, `Option`/`Result`, heap handles, references, raw pointers, or
/// function pointers. Anything not recognized here is refused, so the scanner
/// may under-report but never over-report `MaybeUninit` coverage.
fn maybe_uninit_payload_ok<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    visiting: &mut Vec<DefId>,
    depth: u32,
) -> bool {
    if depth > 256 {
        return false;
    }
    let next = depth + 1;
    let mono = TypingEnv::fully_monomorphized();
    let norm = |raw: ty::Unnormalized<'tcx, Ty<'tcx>>| {
        tcx.try_normalize_erasing_regions(mono, raw).unwrap_or_else(|_| raw.skip_norm_wip())
    };
    match *t.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) => true,
        ty::Float(f) => matches!(f.bit_width(), 32 | 64),
        ty::Tuple(ts) => ts.is_empty(),
        ty::Array(e, len) => {
            len.try_to_target_usize(tcx).is_some_and(|n| usize::try_from(n).is_ok())
                && maybe_uninit_payload_ok(tcx, e, visiting, next)
        }
        ty::Adt(adt, args) => {
            if (args.is_empty() && tcx.is_lang_item(adt.did(), LangItem::OrderingEnum))
                || is_core_nonzero(tcx, adt, args)
                || is_core_phantom_data(tcx, adt)
                || is_admitted_packed_simd_ty(tcx, t, adt, args)
            {
                return true;
            }
            if args.len() == 1
                && ((adt.is_struct() && is_core_manually_drop(tcx, adt))
                    || is_core_maybe_uninit(tcx, adt))
            {
                return args[0].as_type().is_some_and(|inner| {
                    maybe_uninit_payload_ok(tcx, norm(ty::Unnormalized::new(inner)), visiting, next)
                });
            }
            if !adt.did().is_local()
                || !local_adt_generics_ok(tcx, t, adt, args)
                || visiting.contains(&adt.did())
            {
                return false;
            }
            visiting.push(adt.did());
            let ok = adt
                .all_fields()
                .all(|f| maybe_uninit_payload_ok(tcx, norm(f.ty(tcx, args)), visiting, next));
            visiting.pop();
            ok
        }
        _ => false,
    }
}

pub(super) fn has_ty_blockers<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> bool {
    let mut rec = RawFunctionInput::default();
    let mut cls = TyClassifier {
        tcx,
        rec: &mut rec,
        visiting: Vec::new(),
        has_heap_handle: false,
        has_raw_ptr: false,
        is_sig: true,
    };
    cls.check(t, TyCtx::Local, false, 0);
    !rec.direct_blockers.is_empty()
}

pub(super) fn classify_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &mir::Body<'tcx>,
    rec: &mut RawFunctionInput,
) -> ExemptPtrLocals {
    let exempt = collect_exempt_ptr_locals(tcx, body);
    let own_closure = (tcx.def_kind(def) == DefKind::Closure).then(|| def.to_def_id());
    let mut cls = TyClassifier {
        tcx,
        rec,
        visiting: Vec::new(),
        has_heap_handle: false,
        has_raw_ptr: false,
        is_sig: false,
    };
    for (lid, decl) in body.local_decls.iter_enumerated() {
        cls.visiting.clear();
        cls.is_sig = lid.as_usize() <= body.arg_count;
        if mentions_closure(decl.ty) {
            let idx = lid.as_usize();
            let plain_ok = match plain_closure_def(decl.ty) {
                Some(_) if idx == 0 => false,
                Some(cdef) if (1..=body.arg_count).contains(&idx) => {
                    idx == 1 && own_closure == Some(cdef)
                }
                Some(_) => true,
                None => false,
            };
            if !plain_ok {
                blk(cls.rec, "ty_closure_or_fnptr");
            }
        }
        if exempt.promoted_box.contains(&lid) {
            cls.has_heap_handle = true;
            if let ty::RawPtr(pt, _) = *decl.ty.kind() {
                cls.check(pt, TyCtx::Ref { shared: true, nested: false }, false, 1);
            }
        } else {
            let prev_raw = cls.has_raw_ptr;
            cls.check(decl.ty, TyCtx::Local, false, 0);
            if exempt.fake_meta.contains(&lid) {
                cls.has_raw_ptr = prev_raw;
            }
        }
    }
    // Profile v3 Tree Borrows (`MirProfileV3Tb` /
    // `bodyMixesHeapHandleAndRawPtrTb`) admits mixed `&T`/`&mut T` +
    // `*const T`/`*mut T` bodies while still refusing `Vec`/`Box` heap handles
    // mixed with non-fake raw-pointer locals so heap-handle layout
    // encapsulation is preserved.
    if cls.has_heap_handle && cls.has_raw_ptr {
        blk(cls.rec, B_TB_MIXED_HEAP_RAW);
    }
    if body.coroutine.is_some() {
        blk(cls.rec, "std_async_futures_pin_waker");
    }
    exempt
}
