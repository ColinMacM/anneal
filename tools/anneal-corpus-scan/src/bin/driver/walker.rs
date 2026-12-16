// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! MIR body, constant, and drop-glue walker for `anneal-corpus-scan-driver`.

use std::collections::BTreeSet;

use anneal_corpus_scan::{RawFunctionInput, UnsafeOpClass as UnsafeCls};
use rustc_abi::{BackendRepr, Endian, FieldsShape, Size, Variants};
use rustc_hir::{LangItem, def_id::DefId};
use rustc_middle::{
    mir::{
        self,
        interpret::{AllocRange, GlobalAlloc, Scalar},
        visit::Visitor as _,
    },
    ty::{self, Mutability, Ty, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::{Span, def_id::LocalDefId};

use crate::{SpanCtx, blk, classify, ctfe, uop};

pub(super) const MAX_WALK_DEPTH: u32 = 256;
const PROV_B: &str = "operand_const_static_fn_vtable_typeid_prov";
const PLACE_B: &str = "proj_subslice_opaquecast_subtype_unwrap_binder";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Read,
    Move,
    Write,
    Ref,
    Addr,
}

pub(super) fn is_ordering_enum(
    tcx: TyCtxt<'_>,
    adt: ty::AdtDef<'_>,
    args: ty::GenericArgsRef<'_>,
) -> bool {
    !adt.did().is_local()
        && Some(adt.did().krate) == ctfe::sysroot_core_crate(tcx)
        && args.is_empty()
        && tcx.is_lang_item(adt.did(), LangItem::OrderingEnum)
}

pub(super) fn is_const_plain_data<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    visiting: &mut Vec<DefId>,
    depth: u32,
) -> bool {
    if depth > MAX_WALK_DEPTH {
        return false;
    }
    let mono = TypingEnv::fully_monomorphized();
    match *t.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) => true,
        ty::Float(f) if matches!(f.bit_width(), 32 | 64) => true,
        ty::FnDef(..) | ty::FnPtr(..) => true,
        ty::Tuple(ts) => ts.is_empty(),
        ty::Array(e, len) => {
            len.try_to_target_usize(tcx).is_some_and(|n| usize::try_from(n).is_ok())
                && is_const_plain_data(tcx, e, visiting, depth + 1)
                && tcx
                    .layout_of(mono.as_query_input(t))
                    .is_ok_and(|l| !l.is_unsized() && usize::try_from(l.size.bytes()).is_ok())
        }
        ty::Adt(adt, args)
            if is_ordering_enum(tcx, adt, args)
                || classify::is_core_nonzero(tcx, adt, args)
                || classify::is_admitted_packed_simd_ty(tcx, t, adt, args) =>
        {
            true
        }
        ty::Adt(adt, args)
            if args.len() == 1
                && adt.is_struct()
                && classify::is_core_manually_drop(tcx, adt)
                && adt.repr().transparent()
                && !adt.has_dtor(tcx)
                && !t.has_unsafe_fields()
                && t.is_freeze(tcx, mono) =>
        {
            let Some(inner) = args[0].as_type() else { return false };
            let Ok(inner) = tcx.try_normalize_erasing_regions(mono, ty::Unnormalized::new(inner))
            else {
                return false;
            };
            tcx.layout_of(mono.as_query_input(t))
                .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized())
                && is_const_plain_data(tcx, inner, visiting, depth + 1)
        }
        ty::Adt(adt, args)
            if adt.did().is_local() && classify::local_adt_generics_ok(tcx, t, adt, args) =>
        {
            if visiting.contains(&adt.did()) {
                return false;
            }
            if adt.is_enum() {
                return !adt.variants().is_empty()
                    && adt.variants().iter().all(|v| v.fields.is_empty())
                    && classify::adt_enum_layout_ok(tcx, t, adt)
                    && tcx.layout_of(mono.as_query_input(t)).is_ok_and(|l| !l.is_uninhabited());
            }
            let repr = adt.repr();
            if !adt.is_struct()
                || repr.simd()
                || repr.scalable()
                || t.has_unsafe_fields()
                || !t.is_freeze(tcx, mono)
            {
                return false;
            }
            let Ok(layout) = tcx.layout_of(mono.as_query_input(t)) else {
                return false;
            };
            let variant = adt.non_enum_variant();
            if layout.is_uninhabited()
                || layout.is_unsized()
                || usize::try_from(layout.size.bytes()).is_err()
                || !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0)
                || !matches!(
                    &layout.fields,
                    FieldsShape::Arbitrary { offsets, .. } if offsets.len() == variant.fields.len()
                )
            {
                return false;
            }
            visiting.push(adt.did());
            let ok = adt.all_fields().all(|f| {
                let Ok(ft) = tcx.try_normalize_erasing_regions(mono, f.ty(tcx, args)) else {
                    return false;
                };
                is_const_plain_data(tcx, ft, visiting, depth + 1)
            });
            visiting.pop();
            ok
        }
        _ => false,
    }
}

fn const_ty_supported<'tcx>(tcx: TyCtxt<'tcx>, raw_ty: Ty<'tcx>) -> bool {
    let mut visiting = Vec::new();
    match *raw_ty.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) => true,
        ty::Float(f) if matches!(f.bit_width(), 32 | 64) => true,
        ty::FnDef(..) | ty::FnPtr(..) => true,
        ty::Tuple(ts) => ts.is_empty(),
        ty::Array(..) | ty::Adt(..) => is_const_plain_data(tcx, raw_ty, &mut visiting, 0),
        ty::Ref(_, pt, m) | ty::RawPtr(pt, m) if m.is_not() => match *pt.kind() {
            ty::Str => matches!(raw_ty.kind(), ty::Ref(..)),
            ty::Slice(e) => matches!(e.kind(), ty::Int(_) | ty::Uint(_)),
            _ => is_const_plain_data(tcx, pt, &mut visiting, 0),
        },
        _ => false,
    }
}

// Unified drop-glue predicate returning `Some(needs_drop_v2)` iff supported.
// When `live_drop` is false (the dropped root has `needs_drop == false` and
// elides to `Goto`), sysroot `ManuallyDrop<T>` suppresses drop glue after
// verifying `T` has no type blockers. Inside a live drop (`live_drop == true`):
// - Outside `Vec`/`Box` (`inside_heap == false`), `ManuallyDrop<T>` fields are
//   skipped by elaborated drop glue, and crate-local user `Drop` impls on
//   structs and inhabited enums are admitted under `-Cpanic=abort`.
// - Inside `Vec`/`Box` (`inside_heap == true`), `Drop` impls and drop-bearing
//   `ManuallyDrop<T>` remain refused fail-closed.
#[allow(clippy::too_many_arguments)]
fn check_drop_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    t: Ty<'tcx>,
    visiting: &mut Vec<DefId>,
    depth: u32,
    live_drop: bool,
    inside_heap: bool,
    panic_abort: bool,
) -> Option<bool> {
    if depth > MAX_WALK_DEPTH {
        return None;
    }
    let next = depth + 1;
    Some(match *t.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Never => false,
        ty::Float(f) if matches!(f.bit_width(), 32 | 64) => false,
        ty::FnDef(..) | ty::FnPtr(..) => false,
        ty::Ref(..) | ty::RawPtr(..) => false,
        ty::Slice(e) => {
            check_drop_ty(tcx, tenv, e, visiting, next, live_drop, inside_heap, panic_abort)?
        }
        ty::Array(e, len) => {
            check_drop_ty(tcx, tenv, e, visiting, next, live_drop, inside_heap, panic_abort)?
                && len.try_to_target_usize(tcx)? != 0
        }
        ty::Tuple(ts) => ts.iter().try_fold(false, |a, e| {
            Some(
                a | check_drop_ty(
                    tcx,
                    tenv,
                    e,
                    visiting,
                    next,
                    live_drop,
                    inside_heap,
                    panic_abort,
                )?,
            )
        })?,
        ty::Adt(adt, args) => {
            if adt.is_manually_drop() {
                if args.len() != 1
                    || !adt.is_struct()
                    || !classify::is_core_manually_drop(tcx, adt)
                    || classify::has_ty_blockers(tcx, t)
                {
                    return None;
                }
                let inner = tcx
                    .try_normalize_erasing_regions(tenv, ty::Unnormalized::new(args[0].as_type()?))
                    .ok()?;
                if live_drop && inside_heap {
                    let inner_needs =
                        check_drop_ty(tcx, tenv, inner, visiting, next, true, true, panic_abort)?;
                    if inner.needs_drop(tcx, tenv) || inner_needs {
                        return None;
                    }
                }
                return Some(false);
            }
            if let Some(inner) = classify::is_box_ty(tcx, t).or_else(|| classify::is_vec_ty(tcx, t))
            {
                let _ =
                    check_drop_ty(tcx, tenv, inner, visiting, next, live_drop, true, panic_abort)?;
                return Some(true);
            }
            if args.len() == 1 && adt.is_enum() && classify::is_core_opt(tcx, adt.did()) {
                return check_drop_ty(
                    tcx,
                    tenv,
                    args[0].as_type()?,
                    visiting,
                    next,
                    live_drop,
                    inside_heap,
                    panic_abort,
                );
            }
            if args.len() == 2 && adt.is_enum() && classify::is_core_result_or_cf(tcx, adt.did()) {
                let a = check_drop_ty(
                    tcx,
                    tenv,
                    args[0].as_type()?,
                    visiting,
                    next,
                    live_drop,
                    inside_heap,
                    panic_abort,
                )?;
                let b = check_drop_ty(
                    tcx,
                    tenv,
                    args[1].as_type()?,
                    visiting,
                    next,
                    live_drop,
                    inside_heap,
                    panic_abort,
                )?;
                return Some(a | b);
            }
            if adt.is_struct() {
                if let Some(rk) = classify::core_range_kind(tcx, adt.did()) {
                    if rk == classify::CoreRangeKind::Full {
                        return args.is_empty().then_some(false);
                    }
                    return (args.len() == 1)
                        .then(|| {
                            check_drop_ty(
                                tcx,
                                tenv,
                                args[0].as_type()?,
                                visiting,
                                next,
                                live_drop,
                                inside_heap,
                                panic_abort,
                            )
                        })
                        .flatten();
                }
            }
            if is_ordering_enum(tcx, adt, args)
                || classify::is_core_nonzero(tcx, adt, args)
                || classify::is_core_infallible(tcx, adt, args)
            {
                return Some(false);
            }
            if classify::is_core_cell_or_unsafe_cell(tcx, adt, args) {
                return check_drop_ty(
                    tcx,
                    tenv,
                    args[0].as_type()?,
                    visiting,
                    next,
                    live_drop,
                    inside_heap,
                    panic_abort,
                );
            }
            if adt.is_union() {
                return (!adt.has_dtor(tcx) && !classify::has_ty_blockers(tcx, t)).then_some(false);
            }
            if adt.did().is_local() && adt.is_enum() {
                if !classify::local_adt_generics_ok(tcx, t, adt, args)
                    || adt.variants().is_empty()
                    || visiting.contains(&adt.did())
                    || !classify::adt_enum_layout_ok(tcx, t, adt)
                {
                    return None;
                }
                let has_dtor = adt.has_dtor(tcx);
                if has_dtor && inside_heap {
                    return None;
                }
                if adt.variants().iter().all(|v| v.fields.is_empty()) {
                    return Some(has_dtor);
                }
                visiting.push(adt.did());
                let any = adt.all_fields().try_fold(has_dtor, |a, f| {
                    let ft = tcx.try_normalize_erasing_regions(tenv, f.ty(tcx, args)).ok()?;
                    Some(
                        a | check_drop_ty(
                            tcx,
                            tenv,
                            ft,
                            visiting,
                            next,
                            live_drop,
                            inside_heap,
                            panic_abort,
                        )?,
                    )
                })?;
                visiting.pop();
                return Some(any);
            }
            if !adt.did().is_local()
                || !adt.is_struct()
                || !classify::local_adt_generics_ok(tcx, t, adt, args)
                || visiting.contains(&adt.did())
            {
                return None;
            }
            let has_dtor = adt.has_dtor(tcx);
            if has_dtor && inside_heap {
                return None;
            }
            visiting.push(adt.did());
            let any = adt.all_fields().try_fold(has_dtor, |a, f| {
                let ft = tcx.try_normalize_erasing_regions(tenv, f.ty(tcx, args)).ok()?;
                Some(
                    a | check_drop_ty(
                        tcx,
                        tenv,
                        ft,
                        visiting,
                        next,
                        live_drop,
                        inside_heap,
                        panic_abort,
                    )?,
                )
            })?;
            visiting.pop();
            any
        }
        _ => return None,
    })
}

pub(super) fn drop_ty_ok<'tcx>(tcx: TyCtxt<'tcx>, tenv: TypingEnv<'tcx>, dt: Ty<'tcx>) -> bool {
    if dt.has_non_region_param() || dt.has_aliases() || dt.references_error() {
        return false;
    }
    let needs = dt.needs_drop(tcx, tenv);
    let panic_abort = tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort;
    check_drop_ty(tcx, tenv, dt, &mut Vec::new(), 0, needs, false, panic_abort) == Some(needs)
        && (needs
            || matches!(
                ty::Instance::resolve_drop_glue(tcx, dt).def,
                ty::InstanceKind::DropGlue(_, None)
            ))
}

fn unsize_ok<'a>(src: Ty<'a>, dst: Ty<'a>) -> bool {
    match (*src.kind(), *dst.kind()) {
        (ty::Ref(_, s, sm), ty::Ref(_, d, dm)) | (ty::RawPtr(s, sm), ty::RawPtr(d, dm)) => {
            !matches!((sm, dm), (Mutability::Not, Mutability::Mut))
                && matches!((*s.kind(), *d.kind()), (ty::Array(e1, _), ty::Slice(e2)) if e1 == e2)
        }
        _ => false,
    }
}

struct BodyWalker<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    tenv: TypingEnv<'tcx>,
    rec: &'a mut RawFunctionInput,
    promoted_box: &'a BTreeSet<mir::Local>,
    promoted: BTreeSet<mir::Local>,
    admit_rust_cleanup: bool,
    live_unwind_cleanup: bool,
}

impl<'a, 'tcx> BodyWalker<'a, 'tcx> {
    fn blk(&mut self, id: &str) {
        blk(self.rec, id);
    }

    fn uop(&mut self, class: UnsafeCls, id: &str, sp: Span) {
        uop(self.rec, class, id, sp);
    }

    fn fail(&mut self, class: UnsafeCls, id: &str, sp: Span) {
        self.blk(id);
        self.uop(class, id, sp);
    }

    fn chk_unwind(&mut self, u: mir::UnwindAction, foreign_call: bool) {
        if let mir::UnwindAction::Cleanup(target) = u {
            let valid_target = self.body.basic_blocks.get(target).is_some_and(|bb| bb.is_cleanup);
            if foreign_call || !self.admit_rust_cleanup || !valid_target {
                self.blk("term_unwind_and_cleanup_blocks");
            }
        }
    }

    fn sized(&self, t: Ty<'tcx>) -> bool {
        t.is_sized(self.tcx, self.tenv)
    }

    fn layout(&self, t: Ty<'tcx>) -> Option<rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>> {
        self.tcx.layout_of(self.tenv.as_query_input(t)).ok()
    }

    fn shared_wide_ref_elem_size(&self, pt: Ty<'tcx>) -> Option<Size> {
        match *pt.kind() {
            ty::Str => Some(Size::from_bytes(1)),
            ty::Slice(elem)
                if transmute_data_ty_ok(self.tcx, self.tenv, elem, &mut Vec::new(), 0) =>
            {
                self.layout(elem).map(|l| l.size)
            }
            _ => None,
        }
    }

    fn transmute_ok(&self, src: Ty<'tcx>, dst: Ty<'tcx>) -> bool {
        if peel_non_null_pointee(self.tcx, dst).is_some() {
            return false;
        }
        if transmute_data_ty_ok(self.tcx, self.tenv, src, &mut Vec::new(), 0)
            && transmute_data_ty_ok(self.tcx, self.tenv, dst, &mut Vec::new(), 0)
        {
            return matches!(
                (self.layout(src), self.layout(dst)),
                (Some(sl), Some(dl)) if sl.size == dl.size
            );
        }
        let src_raw = match *src.kind() {
            ty::RawPtr(pt, m) => Some((pt, m)),
            _ => peel_non_null_pointee(self.tcx, src).map(|pt| (pt, Mutability::Mut)),
        };
        if let (Some((s, sm)), ty::RawPtr(d, dm)) = (src_raw, *dst.kind()) {
            if matches!((sm, dm), (Mutability::Not, Mutability::Mut)) {
                return false;
            }
            return match (*s.kind(), *d.kind()) {
                (ty::Slice(e1), ty::Slice(e2)) => {
                    self.sized(e1)
                        && self.sized(e2)
                        && !is_overflow_pair_ty(e1)
                        && !is_overflow_pair_ty(e2)
                }
                (ty::Slice(e), ty::Str) | (ty::Str, ty::Slice(e)) => {
                    self.sized(e) && !is_overflow_pair_ty(e)
                }
                (ty::Str, ty::Str) => true,
                _ => {
                    self.sized(s)
                        && self.sized(d)
                        && !is_overflow_pair_ty(s)
                        && !is_overflow_pair_ty(d)
                }
            };
        }
        if let (ty::Ref(_, s, Mutability::Not), ty::Ref(_, d, Mutability::Not)) =
            (*src.kind(), *dst.kind())
        {
            return match (self.shared_wide_ref_elem_size(s), self.shared_wide_ref_elem_size(d)) {
                (Some(ss), Some(ds)) => ss == ds,
                (None, None)
                    if transmute_data_ty_ok(self.tcx, self.tenv, s, &mut Vec::new(), 0)
                        && transmute_data_ty_ok(self.tcx, self.tenv, d, &mut Vec::new(), 0) =>
                {
                    matches!(
                        (self.layout(s), self.layout(d)),
                        (Some(sl), Some(dl)) if sl.size == dl.size
                    )
                }
                _ => false,
            };
        }
        self.coerce_shared_struct_pair_ok(src, dst)
    }

    fn coerce_shared_field_pair_ok(
        &self,
        src: Ty<'tcx>,
        dst: Ty<'tcx>,
        depth: u32,
    ) -> Option<bool> {
        if depth > MAX_WALK_DEPTH {
            return None;
        }
        match (*src.kind(), *dst.kind()) {
            (ty::Ref(_, sp, sm), ty::Ref(_, dp, Mutability::Not)) => {
                if self.tcx.erase_and_anonymize_regions(sp)
                    != self.tcx.erase_and_anonymize_regions(dp)
                {
                    return None;
                }
                let pt_ok = match *sp.kind() {
                    ty::Str => sm == Mutability::Not,
                    ty::Ref(..) | ty::RawPtr(..) | ty::Dynamic(..) => false,
                    _ => true,
                };
                pt_ok.then_some(true)
            }
            (ty::Adt(sa, sargs), ty::Adt(da, dargs))
                if sa.did().is_local()
                    && da.did().is_local()
                    && sa.is_struct()
                    && da.is_struct() =>
            {
                if !classify::local_adt_generics_ok(self.tcx, src, sa, sargs)
                    || !classify::local_adt_generics_ok(self.tcx, dst, da, dargs)
                {
                    return None;
                }
                let sl = self.layout(self.tcx.erase_and_anonymize_regions(src))?;
                let dl = self.layout(self.tcx.erase_and_anonymize_regions(dst))?;
                let s_fields = &sa.non_enum_variant().fields;
                let d_fields = &da.non_enum_variant().fields;
                if sl.is_unsized()
                    || dl.is_unsized()
                    || sl.is_uninhabited()
                    || dl.is_uninhabited()
                    || sl.size != dl.size
                    || sl.align.abi != dl.align.abi
                    || s_fields.len() != d_fields.len()
                {
                    return None;
                }
                let (
                    FieldsShape::Arbitrary { offsets: so, .. },
                    FieldsShape::Arbitrary { offsets: do_, .. },
                ) = (&sl.fields, &dl.fields)
                else {
                    return None;
                };
                if so.len() != s_fields.len() || !so.iter().eq(do_.iter()) {
                    return None;
                }
                let mut saw_ref = false;
                for (sf, df) in s_fields.iter().zip(d_fields.iter()) {
                    let sft = self
                        .tcx
                        .try_normalize_erasing_regions(self.tenv, sf.ty(self.tcx, sargs))
                        .ok()?;
                    let dft = self
                        .tcx
                        .try_normalize_erasing_regions(self.tenv, df.ty(self.tcx, dargs))
                        .ok()?;
                    saw_ref |= self.coerce_shared_field_pair_ok(sft, dft, depth + 1)?;
                }
                Some(saw_ref)
            }
            _ => {
                let same = self.tcx.erase_and_anonymize_regions(src)
                    == self.tcx.erase_and_anonymize_regions(dst);
                (same && transmute_data_ty_ok(self.tcx, self.tenv, src, &mut Vec::new(), 0))
                    .then_some(false)
            }
        }
    }

    fn coerce_shared_struct_pair_ok(&self, src: Ty<'tcx>, dst: Ty<'tcx>) -> bool {
        let is_local_struct =
            |t: Ty<'tcx>| matches!(t.kind(), ty::Adt(a, _) if a.did().is_local() && a.is_struct());
        is_local_struct(src)
            && is_local_struct(dst)
            && self.coerce_shared_field_pair_ok(src, dst, 0) == Some(true)
    }

    fn reborrow_ok(&self, src: Ty<'tcx>, dst: Ty<'tcx>, mutability: Mutability) -> bool {
        let is_local_struct =
            |t: Ty<'tcx>| matches!(t.kind(), ty::Adt(a, _) if a.did().is_local() && a.is_struct());
        if !is_local_struct(src) || !is_local_struct(dst) {
            return false;
        }
        let src_erased = self.tcx.erase_and_anonymize_regions(src);
        let dst_erased = self.tcx.erase_and_anonymize_regions(dst);
        let same_layout = matches!(
            (self.layout(src_erased), self.layout(dst_erased)),
            (Some(sl), Some(dl))
                if !sl.is_unsized()
                    && !dl.is_unsized()
                    && sl.size == dl.size
                    && sl.align.abi == dl.align.abi
        );
        if !same_layout {
            return false;
        }
        match mutability {
            Mutability::Mut => src_erased == dst_erased,
            Mutability::Not => {
                src_erased == dst_erased
                    || (transmute_data_ty_ok(self.tcx, self.tenv, src, &mut Vec::new(), 0)
                        && transmute_data_ty_ok(self.tcx, self.tenv, dst, &mut Vec::new(), 0))
                    || self.coerce_shared_struct_pair_ok(src, dst)
            }
        }
    }

    fn ptr_to_ptr_ok(&self, src: Ty<'tcx>, dst: Ty<'tcx>) -> bool {
        match (*src.kind(), *dst.kind()) {
            (ty::RawPtr(_, Mutability::Not), ty::RawPtr(_, Mutability::Mut)) => false,
            (ty::RawPtr(s, _), ty::RawPtr(d, _)) => match (*s.kind(), *d.kind()) {
                (ty::Slice(e1), ty::Slice(e2)) => self.sized(e1) && self.sized(e2),
                (ty::Slice(e), ty::Str) | (ty::Str, ty::Slice(e)) => self.sized(e),
                (ty::Str, ty::Str) => true,
                (ty::Str, _) => self.sized(d),
                (ty::Slice(e), _) => self.sized(e) && self.sized(d),
                _ => self.sized(s) && self.sized(d),
            },
            _ => false,
        }
    }

    fn drop_glue_ok(&self, dropped: &mir::Place<'tcx>) -> bool {
        let base = self.body.local_decls[dropped.local].ty;
        let place_ok = match dropped.projection.as_slice() {
            [] => true,
            [mir::ProjectionElem::Deref] => matches!(
                *base.kind(),
                ty::Ref(_, pt, Mutability::Mut)
                    if classify::is_vec_ty(self.tcx, pt).is_some()
                        || classify::is_box_ty(self.tcx, pt).is_some()
            ),
            _ => false,
        };
        let dt = dropped.ty(&self.body.local_decls, self.tcx).ty;
        place_ok && drop_ty_ok(self.tcx, self.tenv, dt)
    }

    fn opt_downcast_inner(&self, cur: Ty<'tcx>, var: usize) -> Option<Ty<'tcx>> {
        match *cur.kind() {
            ty::Adt(a, al) if var == 1 && classify::is_core_opt(self.tcx, a.did()) => {
                al.first().and_then(|g| g.as_type())
            }
            _ => None,
        }
    }

    fn adt_enum_downcast_ok(&self, cur: Ty<'tcx>, var: usize) -> bool {
        match *cur.kind() {
            ty::Adt(a, al)
                if a.is_enum()
                    && !classify::is_core_opt(self.tcx, a.did())
                    && ((a.did().is_local()
                        && classify::local_adt_generics_ok(self.tcx, cur, a, al))
                        || (al.len() == 2
                            && classify::is_core_result_or_cf(self.tcx, a.did()))) =>
            {
                var < a.variants().len() && classify::adt_enum_layout_ok(self.tcx, cur, a)
            }
            _ => false,
        }
    }

    fn place(&mut self, p: &mir::Place<'tcx>, sp: Span, role: Role) {
        use mir::ProjectionElem as PE;
        let mut cur = self.body.local_decls[p.local].ty;
        if role == Role::Move && !p.projection.is_empty() {
            let proj = p.projection.as_slice();
            let tup = matches!(proj, [PE::Field(..)]) && matches!(*cur.kind(), ty::Tuple(..));
            let field_dc = proj.iter().all(|e| matches!(e, PE::Field(..) | PE::Downcast(..)));
            let tup_nested = proj.len() >= 2
                && matches!(proj.first(), Some(PE::Field(..)))
                && field_dc
                && proj[1..].iter().any(|e| matches!(e, PE::Downcast(..)))
                && matches!(*cur.kind(), ty::Tuple(..));
            let opt = self.opt_downcast_inner(cur, 1).is_some()
                && !self.promoted.contains(&p.local)
                && matches!(proj, [PE::Downcast(_, v), PE::Field(f, _)] if v.as_usize() == 1 && f.as_usize() == 0);
            let adt_enum_move = !self.promoted.contains(&p.local)
                && matches!(proj, [PE::Downcast(_, v), PE::Field(f, _)]
                    if f.as_usize() == 0
                        && self.adt_enum_downcast_ok(cur, v.as_usize())
                        && matches!(*cur.kind(), ty::Adt(a, _) if a.variant(*v).fields.len() == 1));
            let field_chain = matches!(proj.first(), Some(PE::Field(..)))
                && field_dc
                && has_v2_layout(self.tcx, self.tenv, cur);
            if !tup && !tup_nested && !opt && !adt_enum_move && !field_chain {
                self.blk(PLACE_B);
            }
        }
        let promoted_ref = self.promoted_box.contains(&p.local);
        let (mut saw_deref, mut saw_slice, mut saw_dc, mut saw_opt_dc) =
            (false, false, false, false);
        for (i, e) in p.projection.iter().enumerate() {
            match e {
                PE::Deref => {
                    let deref = match *cur.kind() {
                        ty::Ref(_, pt, m) | ty::RawPtr(pt, m) => Some((pt, m)),
                        _ => None,
                    };
                    let after_subslice =
                        p.projection[i + 1..].iter().find(|e| !matches!(e, PE::Subslice { .. }));
                    if i != 0
                        || saw_dc
                        || (role == Role::Write && !deref.is_some_and(|(_, m)| m.is_mut()))
                        || (!matches!(role, Role::Ref | Role::Addr)
                            && !matches!(after_subslice, Some(PE::Index(_)))
                            && !deref.is_some_and(|(pt, _)| self.sized(pt)))
                    {
                        self.blk(PLACE_B);
                    }
                    saw_deref = true;
                    saw_slice = deref.is_some_and(|(pt, _)| !self.sized(pt));
                    if !promoted_ref && cur.is_raw_ptr() {
                        self.uop(UnsafeCls::RawPtrDeref, "ty_raw_ptr_single_level", sp);
                    }
                }
                PE::Field(f, _) if saw_dc => {
                    if saw_opt_dc && f.as_usize() != 0 {
                        self.blk(PLACE_B);
                    }
                    saw_dc = false;
                    saw_opt_dc = false;
                }
                PE::Field(..) if matches!(cur.kind(), ty::Adt(a, _) if a.is_union()) => {
                    if let ty::Adt(a, _) = *cur.kind()
                        && !a.did().is_local()
                    {
                        self.fail(UnsafeCls::UnionFieldAccess, "ty_union", sp);
                    }
                }
                PE::Field(..) => {}
                PE::Index(idx) => {
                    if saw_dc
                        || self.body.local_decls[idx].ty != self.tcx.types.usize
                        || !matches!(*cur.kind(), ty::Array(..) | ty::Slice(..))
                    {
                        self.blk(PLACE_B);
                    }
                }
                PE::ConstantIndex { offset, min_length, from_end } => {
                    let cidx_ok = match *cur.kind() {
                        ty::Array(_, c) => c.try_to_target_usize(self.tcx).is_some_and(|l| {
                            l >= min_length
                                && if from_end { offset > 0 && offset <= l } else { offset < l }
                        }),
                        _ => false,
                    };
                    if saw_dc || !cidx_ok {
                        self.blk(PLACE_B);
                    }
                }
                PE::Subslice { from, to, from_end } => {
                    let sub_ok = match *cur.kind() {
                        ty::Array(_, c) => c.try_to_target_usize(self.tcx).is_some_and(|l| {
                            if from_end {
                                from.checked_add(to).is_some_and(|sum| sum <= l)
                            } else {
                                from <= to && to <= l
                            }
                        }),
                        ty::Slice(_) => {
                            saw_deref
                                && if from_end {
                                    from.checked_add(to).is_some()
                                } else {
                                    from <= to
                                }
                        }
                        _ => false,
                    };
                    if saw_dc || !sub_ok {
                        self.blk(PLACE_B);
                    }
                }
                PE::Downcast(_, v) => {
                    let inner = self.opt_downcast_inner(cur, v.as_usize());
                    if inner.is_some() {
                        let bad_mem =
                            (saw_deref || self.promoted.contains(&p.local) || role == Role::Ref)
                                && (saw_slice
                                    || inner.is_some_and(|it| {
                                        it.is_bool()
                                            || it.is_unit()
                                            || classify::is_vec_ty(self.tcx, it).is_some_and(|ev| {
                                                !self.layout(ev).is_some_and(|l| {
                                                    !l.is_unsized() && l.size > Size::ZERO
                                                })
                                            })
                                    }));
                        if role == Role::Addr
                            || saw_dc
                            || (saw_deref && role == Role::Write)
                            || bad_mem
                        {
                            self.blk(PLACE_B);
                        }
                        saw_dc = true;
                        saw_opt_dc = true;
                    } else if self.adt_enum_downcast_ok(cur, v.as_usize()) {
                        if role == Role::Addr
                            || saw_dc
                            || saw_slice
                            || (saw_deref && role == Role::Write)
                        {
                            self.blk(PLACE_B);
                        }
                        saw_dc = true;
                        saw_opt_dc = false;
                    } else {
                        self.blk(PLACE_B);
                        saw_dc = true;
                        saw_opt_dc = false;
                    }
                }
                PE::OpaqueCast(_) | PE::UnwrapUnsafeBinder(_) => self.blk(PLACE_B),
                #[allow(unreachable_patterns)]
                _ => self.blk(PLACE_B),
            }
            cur = mir::PlaceTy::from_ty(cur).projection_ty(self.tcx, e).ty;
        }
        if saw_dc {
            self.blk(PLACE_B);
        }
    }

    fn record_static_mut_alloc(&mut self, aid: mir::interpret::AllocId, sp: Span) {
        let mut seen = BTreeSet::new();
        let mut stack = vec![aid];
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            match self.tcx.try_get_global_alloc(cur) {
                Some(GlobalAlloc::Static(d))
                    if self.tcx.is_mutable_static(d) || self.tcx.is_foreign_item(d) =>
                {
                    self.uop(UnsafeCls::StaticMutThreadLocal, "item_statics_and_static_mut", sp);
                    break;
                }
                Some(GlobalAlloc::Memory(ca)) => {
                    for prov in ca.inner().provenance().ptrs().values() {
                        stack.push(prov.alloc_id());
                    }
                }
                _ => {}
            }
        }
    }

    fn rodata_range_prov_free(
        &self,
        ca: mir::interpret::ConstAllocation<'tcx>,
        offset: Size,
        len: u64,
        require_le: bool,
    ) -> bool {
        if require_le && self.tcx.data_layout.endian != Endian::Little {
            return false;
        }
        let inner = ca.inner();
        let Some(end) = offset.bytes().checked_add(len) else {
            return false;
        };
        if inner.mutability != Mutability::Not || end > inner.size().bytes() {
            return false;
        }
        let range = AllocRange { start: offset, size: Size::from_bytes(len) };
        inner.provenance().range_empty(range, &self.tcx)
    }

    fn decode_scalar_const_bits(
        &self,
        l: rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>,
        cv: mir::ConstValue,
    ) -> Option<u128> {
        let bits = l.size.bits();
        if bits == 0 || !bits.is_multiple_of(8) || bits > 128 {
            return None;
        }
        match cv {
            mir::ConstValue::Scalar(Scalar::Int(si)) => {
                (si.size() == l.size).then(|| si.to_bits_unchecked())
            }
            mir::ConstValue::Indirect { alloc_id, offset } => {
                if l.is_unsized()
                    || !matches!(
                        l.backend_repr,
                        BackendRepr::Scalar(rustc_abi::Scalar::Initialized { .. })
                    )
                {
                    return None;
                }
                let Some(GlobalAlloc::Memory(ca)) = self.tcx.try_get_global_alloc(alloc_id) else {
                    return None;
                };
                if !self.rodata_range_prov_free(ca, offset, l.size.bytes(), true) {
                    return None;
                }
                let range = AllocRange { start: offset, size: l.size };
                let Ok(Scalar::Int(si)) = ca.inner().read_scalar(&self.tcx, range, false) else {
                    return None;
                };
                (si.size() == l.size).then(|| si.to_bits_unchecked())
            }
            _ => None,
        }
    }

    fn decode_rodata_bytes_ok(
        &self,
        l: rustc_abi::TyAndLayout<'tcx, Ty<'tcx>>,
        allow_zero_sized: bool,
        cv: mir::ConstValue,
    ) -> bool {
        if l.is_unsized() || usize::try_from(l.size.bytes()).is_err() {
            return false;
        }
        match cv {
            mir::ConstValue::ZeroSized => allow_zero_sized && l.size == Size::ZERO,
            mir::ConstValue::Scalar(Scalar::Int(si)) => {
                self.tcx.data_layout.endian == Endian::Little && si.size() == l.size
            }
            mir::ConstValue::Indirect { alloc_id, offset } => {
                let Some(GlobalAlloc::Memory(ca)) = self.tcx.try_get_global_alloc(alloc_id) else {
                    return false;
                };
                usize::try_from(offset.bytes()).is_ok()
                    && self.rodata_range_prov_free(ca, offset, l.size.bytes(), true)
            }
            _ => false,
        }
    }

    fn decode_rodata_ref_ok(&self, raw_ty: Ty<'tcx>, cv: mir::ConstValue) -> bool {
        let pt = raw_ty.builtin_deref(true).unwrap_or(raw_ty);
        match cv {
            mir::ConstValue::Slice { alloc_id, meta } => {
                let Ok(n) = usize::try_from(meta) else {
                    return false;
                };
                let Some(GlobalAlloc::Memory(ca)) = self.tcx.try_get_global_alloc(alloc_id) else {
                    return false;
                };
                let inner = ca.inner();
                if !self.rodata_range_prov_free(ca, Size::ZERO, inner.size().bytes(), true) {
                    return false;
                }
                match *pt.kind() {
                    ty::Str if matches!(raw_ty.kind(), ty::Ref(..)) => {
                        let max_bytes = 1usize << 63;
                        inner.len() < max_bytes
                            && inner.align.bytes().trailing_zeros() <= 29
                            && n < max_bytes
                            && n <= inner.len()
                            && (0..n).all(|i| inner.init_mask().get(Size::from_bytes(i)))
                            && std::str::from_utf8(
                                inner.inspect_with_uninit_and_ptr_outside_interpreter(0..n),
                            )
                            .is_ok()
                    }
                    ty::Slice(e) => self.layout(e).is_some_and(|l| {
                        !l.is_unsized()
                            && usize::try_from(l.size.bytes())
                                .ok()
                                .and_then(|esz| n.checked_mul(esz))
                                .is_some_and(|sb| sb <= inner.len())
                            && inner.align.bytes() >= l.align.abi.bytes()
                    }),
                    _ => false,
                }
            }
            mir::ConstValue::Scalar(Scalar::Ptr(p, _)) => {
                let (prov, off) = p.prov_and_relative_offset();
                let Ok(off_bytes) = usize::try_from(off.bytes()) else {
                    return false;
                };
                let Some(GlobalAlloc::Memory(ca)) = self.tcx.try_get_global_alloc(prov.alloc_id())
                else {
                    return false;
                };
                let inner = ca.inner();
                if !self.rodata_range_prov_free(ca, Size::ZERO, inner.size().bytes(), true) {
                    return false;
                }
                self.layout(pt).is_some_and(|l| {
                    let ab = l.align.abi.bytes();
                    !l.is_unsized()
                        && ab > 0
                        && usize::try_from(l.size.bytes())
                            .ok()
                            .and_then(|sz| off_bytes.checked_add(sz))
                            .is_some_and(|end| end <= inner.len())
                        && inner.align.bytes() >= ab
                        && off.bytes().is_multiple_of(ab)
                })
            }
            mir::ConstValue::Scalar(Scalar::Int(si)) => {
                if si.size().bytes() != 8 {
                    return false;
                }
                let addr = si.to_bits_unchecked();
                if addr == 0 {
                    return false;
                }
                match *pt.kind() {
                    ty::Str => matches!(raw_ty.kind(), ty::Ref(..)),
                    ty::Slice(e) => self.layout(e).is_some_and(|l| {
                        let ab = l.align.abi.bytes();
                        !l.is_unsized() && ab > 0 && addr.is_multiple_of(u128::from(ab))
                    }),
                    _ => self.layout(pt).is_some_and(|l| {
                        let ab = l.align.abi.bytes();
                        !l.is_unsized()
                            && l.size == Size::ZERO
                            && ab > 0
                            && addr.is_multiple_of(u128::from(ab))
                    }),
                }
            }
            _ => false,
        }
    }

    fn const_val_ok(&self, raw_ty: Ty<'tcx>, cv: mir::ConstValue) -> bool {
        match *raw_ty.kind() {
            ty::Tuple(ts) if ts.is_empty() => matches!(cv, mir::ConstValue::ZeroSized),
            ty::FnDef(..) => matches!(cv, mir::ConstValue::ZeroSized),
            ty::FnPtr(..) => {
                if let mir::ConstValue::Scalar(Scalar::Ptr(p, _)) = cv {
                    let (prov, off) = p.prov_and_relative_offset();
                    return off == Size::ZERO
                        && matches!(
                            self.tcx.try_get_global_alloc(prov.alloc_id()),
                            Some(GlobalAlloc::Function { instance })
                                if matches!(instance.def, ty::InstanceKind::Item(_))
                                    && crate::calls::reifiable_fn_callee_ok(
                                        self.tcx,
                                        self.tenv,
                                        instance.def_id(),
                                        instance.args,
                                    )
                                    .is_some()
                        );
                }
                let Some(l) = self.layout(raw_ty) else { return false };
                self.decode_scalar_const_bits(l, cv).is_some_and(|b| b != 0)
            }
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) => {
                let Some(l) = self.layout(raw_ty) else { return false };
                let Some(bits) = self.decode_scalar_const_bits(l, cv) else {
                    return false;
                };
                match *raw_ty.kind() {
                    ty::Bool => bits <= 1,
                    ty::Char => u32::try_from(bits).ok().and_then(char::from_u32).is_some(),
                    _ => true,
                }
            }
            ty::Array(..) => {
                self.layout(raw_ty).is_some_and(|l| self.decode_rodata_bytes_ok(l, true, cv))
            }
            ty::Adt(adt, args) if is_ordering_enum(self.tcx, adt, args) => {
                let Some(l) = self.layout(raw_ty) else { return false };
                self.decode_scalar_const_bits(l, cv).is_some_and(|b| matches!(b, 0 | 1 | 0xff))
            }
            ty::Adt(adt, _) if adt.is_enum() => {
                let Some(l) = self.layout(raw_ty) else { return false };
                if l.is_uninhabited() {
                    false
                } else if l.size == Size::ZERO {
                    matches!(cv, mir::ConstValue::ZeroSized)
                } else if classify::enum_layout_ok(self.tcx, raw_ty, adt.variants().len()) {
                    self.decode_scalar_const_bits(l, cv).is_some()
                } else {
                    self.decode_rodata_bytes_ok(l, false, cv)
                }
            }
            ty::Adt(adt, args) if classify::is_core_nonzero(self.tcx, adt, args) => {
                let Some(l) = self.layout(raw_ty) else { return false };
                self.decode_scalar_const_bits(l, cv).is_some_and(|b| b != 0)
            }
            ty::Adt(adt, _) if adt.is_struct() => {
                let Some(l) = self.layout(raw_ty) else { return false };
                if l.size == Size::ZERO {
                    matches!(cv, mir::ConstValue::ZeroSized)
                } else {
                    self.decode_rodata_bytes_ok(l, false, cv)
                }
            }
            ty::Ref(..) | ty::RawPtr(..) => self.decode_rodata_ref_ok(raw_ty, cv),
            _ => false,
        }
    }

    fn operand(&mut self, op: &mir::Operand<'tcx>, sp: Span) {
        let c = match op {
            mir::Operand::Copy(p) => return self.place(p, sp, Role::Read),
            mir::Operand::Move(p) => return self.place(p, sp, Role::Move),
            mir::Operand::RuntimeChecks(_) => return,
            mir::Operand::Constant(c) => c,
            #[allow(unreachable_patterns)]
            _ => return self.blk("operand_runtime_checks"),
        };
        if c.const_.has_non_region_param() || c.const_.has_aliases() {
            return self.blk("ty_param_const_generic");
        }
        let raw_ty = c.const_.ty();
        let cv = match c.const_ {
            mir::Const::Val(cv, _) => cv,
            mir::Const::Unevaluated(uv, _) => {
                match self.tcx.const_eval_resolve(self.tenv, uv, sp) {
                    Ok(cv) => cv,
                    Err(_) => return self.blk(PROV_B),
                }
            }
            mir::Const::Ty(_, ct) => match ct.kind() {
                ty::ConstKind::Value(v) => self.tcx.valtree_to_const_val(v),
                _ => return self.blk(PROV_B),
            },
            #[allow(unreachable_patterns)]
            _ => return self.blk(PROV_B),
        };
        match cv {
            mir::ConstValue::Scalar(Scalar::Ptr(p, _)) => {
                let (prov, off) = p.prov_and_relative_offset();
                self.record_static_mut_alloc(prov.alloc_id(), sp);
                if matches!(raw_ty.kind(), ty::FnPtr(..))
                    && off == Size::ZERO
                    && let Some(GlobalAlloc::Function { instance }) =
                        self.tcx.try_get_global_alloc(prov.alloc_id())
                    && matches!(instance.def, ty::InstanceKind::Item(_))
                    && let Some((local, _)) = crate::calls::reifiable_fn_callee_ok(
                        self.tcx,
                        self.tenv,
                        instance.def_id(),
                        instance.args,
                    )
                {
                    self.rec.callees.insert(local.local_def_index.as_u32());
                }
            }
            mir::ConstValue::Indirect { alloc_id, .. }
            | mir::ConstValue::Slice { alloc_id, .. } => {
                self.record_static_mut_alloc(alloc_id, sp);
            }
            mir::ConstValue::ZeroSized | mir::ConstValue::Scalar(Scalar::Int(_)) => {}
            #[allow(unreachable_patterns)]
            _ => return self.blk(PROV_B),
        }
        if matches!(raw_ty.kind(), ty::Float(f) if !matches!(f.bit_width(), 32 | 64)) {
            self.blk("ty_floats");
        }
        if !const_ty_supported(self.tcx, raw_ty) || !self.const_val_ok(raw_ty, cv) {
            self.blk(PROV_B);
        }
    }

    fn cast(
        &mut self,
        lhs: Option<&mir::Place<'tcx>>,
        kind: &mir::CastKind,
        op: &mir::Operand<'tcx>,
        to_ty: Ty<'tcx>,
        sp: Span,
    ) {
        use UnsafeCls::TransmutePtrIntCast as UnsafeTransmute;
        use mir::CastKind as K;
        use rustc_middle::ty::adjustment::PointerCoercion as PC;
        // RUSTC-WORKAROUND(#4367): skip BoxAsRef promoted deref transmute,
        // checking the peeled prefix matches extract.rs.
        let skip = matches!(kind, K::Transmute)
            && lhs.is_some_and(|l| l.projection.is_empty() && self.promoted_box.contains(&l.local));
        if skip {
            if let mir::Operand::Copy(p) | mir::Operand::Move(p) = op
                && p.projection.len() >= 2
            {
                let pre = &p.projection[..p.projection.len() - 2];
                let bad_pre = pre.iter().enumerate().any(|(i, e)| {
                    !matches!(e, mir::ProjectionElem::Field(..))
                        && !(i == 0 && matches!(e, mir::ProjectionElem::Deref))
                }) || (matches!(op, mir::Operand::Move(_)) && !pre.is_empty());
                if bad_pre {
                    self.blk(PLACE_B);
                }
            }
        } else {
            self.operand(op, sp);
        }
        let src_ty = op.ty(&self.body.local_decls, self.tcx);
        match kind {
            K::IntToInt => {}
            K::Transmute if skip => {}
            K::PtrToPtr => {
                self.uop(UnsafeTransmute, "cast_ptr_to_ptr", sp);
                if !self.ptr_to_ptr_ok(src_ty, to_ty) {
                    self.blk("cast_transmute_and_box_as_raw_ptr");
                }
            }
            K::PointerWithExposedProvenance => {
                if !src_ty.is_integral()
                    || !to_ty.builtin_deref(true).is_some_and(|pt| self.sized(pt))
                {
                    self.blk("cast_transmute_and_box_as_raw_ptr");
                }
                self.uop(UnsafeTransmute, "cast_pointer_with_exposed_provenance", sp);
            }
            K::PointerExposeProvenance => {
                if !src_ty.is_raw_ptr()
                    || !src_ty.builtin_deref(true).is_some_and(|pt| self.sized(pt))
                    || !to_ty.is_integral()
                {
                    self.blk("cast_transmute_and_box_as_raw_ptr");
                }
                self.uop(UnsafeTransmute, "cast_pointer_expose_provenance", sp);
            }
            K::Transmute => {
                if self.transmute_ok(src_ty, to_ty) {
                    self.uop(UnsafeTransmute, "cast_transmute_int_float_bits_v2", sp);
                } else {
                    self.fail(UnsafeTransmute, "cast_transmute_and_box_as_raw_ptr", sp);
                }
            }
            K::FloatToInt | K::FloatToFloat | K::IntToFloat => self.blk("cast_float_numeric"),
            K::PointerCoercion(PC::Unsize, _) => {
                if to_ty.builtin_deref(true).is_some_and(|t| matches!(t.kind(), ty::Dynamic(..))) {
                    self.blk("cast_fnptr_and_coercions");
                    self.blk("trait_objects_and_vtables");
                } else if !unsize_ok(src_ty, to_ty) {
                    self.blk("cast_fnptr_and_coercions");
                }
            }
            K::PointerCoercion(PC::ReifyFnPointer(_), _) => {
                let src_norm = self
                    .tcx
                    .try_normalize_erasing_regions(self.tenv, ty::Unnormalized::new(src_ty))
                    .unwrap_or(src_ty);
                let dst_norm = self
                    .tcx
                    .try_normalize_erasing_regions(self.tenv, ty::Unnormalized::new(to_ty))
                    .unwrap_or(to_ty);
                let ok = match (*src_norm.kind(), *dst_norm.kind()) {
                    (ty::FnDef(cdid, gargs), ty::FnPtr(_, dst_hdr)) => {
                        let dst_abi = crate::calls::admitted_fn_ptr_abi(
                            self.tcx,
                            dst_hdr.abi(),
                            dst_hdr.c_variadic(),
                        );
                        match (
                            dst_abi,
                            crate::calls::reifiable_fn_callee_ok(self.tcx, self.tenv, cdid, gargs),
                        ) {
                            (Some(da), Some((local, ca))) if da == ca => {
                                self.rec.callees.insert(local.local_def_index.as_u32());
                                true
                            }
                            _ => false,
                        }
                    }
                    _ => false,
                };
                if !ok {
                    self.fail(UnsafeTransmute, "cast_fnptr_and_coercions", sp);
                }
            }
            K::PointerCoercion(PC::UnsafeFnPointer, _) => {
                let src_norm = self
                    .tcx
                    .try_normalize_erasing_regions(self.tenv, ty::Unnormalized::new(src_ty))
                    .unwrap_or(src_ty);
                let dst_norm = self
                    .tcx
                    .try_normalize_erasing_regions(self.tenv, ty::Unnormalized::new(to_ty))
                    .unwrap_or(to_ty);
                let ok = match (*src_norm.kind(), *dst_norm.kind()) {
                    (ty::FnPtr(ss, sh), ty::FnPtr(ds, dh)) => {
                        let sa =
                            crate::calls::admitted_fn_ptr_abi(self.tcx, sh.abi(), sh.c_variadic());
                        let da =
                            crate::calls::admitted_fn_ptr_abi(self.tcx, dh.abi(), dh.c_variadic());
                        sa.is_some()
                            && sa == da
                            && sh.safety().is_safe()
                            && dh.safety().is_unsafe()
                            && self.tcx.erase_and_anonymize_regions(ss)
                                == self.tcx.erase_and_anonymize_regions(ds)
                    }
                    _ => false,
                };
                if !ok {
                    self.fail(UnsafeTransmute, "cast_fnptr_and_coercions", sp);
                }
            }
            K::FnPtrToPtr | K::PointerCoercion(PC::ClosureFnPointer(..), _) => {
                self.fail(UnsafeTransmute, "cast_fnptr_and_coercions", sp);
            }
            K::Subtype => {
                let src_erased = self.tcx.erase_and_anonymize_regions(src_ty);
                let dst_erased = self.tcx.erase_and_anonymize_regions(to_ty);
                let same_layout = matches!(
                    (self.layout(src_erased), self.layout(dst_erased)),
                    (Some(sl), Some(dl))
                        if !sl.is_unsized()
                            && !dl.is_unsized()
                            && sl.size == dl.size
                            && sl.align.abi == dl.align.abi
                );
                if src_erased != dst_erased || !same_layout {
                    self.blk("cast_fnptr_and_coercions");
                }
            }
            K::PointerCoercion(..) => self.blk("cast_fnptr_and_coercions"),
            #[allow(unreachable_patterns)]
            _ => self.blk("cast_fnptr_and_coercions"),
        }
    }

    fn rvalue(&mut self, lhs: Option<&mir::Place<'tcx>>, rv: &mir::Rvalue<'tcx>, sp: Span) {
        use mir::Rvalue as RV;
        const AGG_B: &str = "rvalue_aggregate_closure_coroutine_rawptr_union_enum";
        match rv {
            RV::Use(op, _) => self.operand(op, sp),
            RV::UnaryOp(op, opnd) => {
                self.operand(opnd, sp);
                // IEEE-754 `UnOp::Neg` on `f32`/`f64` is admitted in Profile
                // v2; any other float unary op or float width stays blocked on
                // `ty_floats`.
                let op_ty = opnd.ty(&self.body.local_decls, self.tcx);
                if op_ty.is_floating_point()
                    && !(*op == mir::UnOp::Neg
                        && matches!(op_ty.kind(), ty::Float(f) if matches!(f.bit_width(), 32 | 64)))
                {
                    self.blk("ty_floats");
                }
            }
            RV::Repeat(op, c) => {
                self.operand(op, sp);
                if c.try_to_target_usize(self.tcx).is_none() {
                    self.blk("ty_param_const_generic");
                }
            }
            RV::Ref(_, bk, p) => {
                if !matches!(bk, mir::BorrowKind::Shared | mir::BorrowKind::Mut { .. }) {
                    self.blk("rvalue_len_copy_for_deref_wrap_binder_reborrow_shallow_box");
                }
                self.place(p, sp, Role::Ref);
            }
            RV::RawPtr(rk, p) => {
                self.place(p, sp, Role::Addr);
                if !matches!(rk, mir::RawPtrKind::FakeForPtrMetadata) {
                    self.uop(UnsafeCls::RawPtrDeref, "rvalue_raw_ptr_address_of_and_fake_meta", sp);
                }
            }
            RV::Discriminant(p) => self.place(p, sp, Role::Read),
            RV::ThreadLocalRef(_) => {
                self.fail(UnsafeCls::StaticMutThreadLocal, "rvalue_thread_local_ref", sp);
            }
            RV::Cast(k, op, to_ty) => self.cast(lhs, k, op, *to_ty, sp),
            RV::BinaryOp(op, ops) => {
                use mir::BinOp as BO;
                self.operand(&ops.0, sp);
                self.operand(&ops.1, sp);
                let lt = ops.0.ty(&self.body.local_decls, self.tcx);
                let rt = ops.1.ty(&self.body.local_decls, self.tcx);
                // IEEE-754 comparisons (`Eq`/`Ne`/`Lt`/`Le`/`Gt`/`Ge`) on
                // same-width `f32`/`f64` are admitted in Profile v2; float
                // arithmetic and other widths stay blocked on `ty_floats`.
                let is_admitted_float_cmp =
                    matches!(op, BO::Eq | BO::Ne | BO::Lt | BO::Le | BO::Gt | BO::Ge)
                        && lt == rt
                        && matches!(lt.kind(), ty::Float(f) if matches!(f.bit_width(), 32 | 64));
                if (lt.is_floating_point() || rt.is_floating_point()) && !is_admitted_float_cmp {
                    self.blk("ty_floats");
                }
                match op {
                    BO::Offset => {
                        if !lt.is_raw_ptr()
                            || !lt.builtin_deref(true).is_some_and(|pt| self.sized(pt))
                            || (rt != self.tcx.types.isize && rt != self.tcx.types.usize)
                        {
                            self.blk("core_ptr_unsupported_pointee");
                        }
                        self.uop(UnsafeCls::RawPtrDeref, "binop_offset", sp);
                    }
                    BO::Eq | BO::Ne | BO::Lt | BO::Le | BO::Gt | BO::Ge | BO::Cmp
                        if lt.is_raw_ptr() =>
                    {
                        self.blk("core_ptr_ops_unmodeled")
                    }
                    _ => {}
                }
            }
            RV::Aggregate(kind, ops) => {
                for op in ops.iter() {
                    self.operand(op, sp);
                }
                match &**kind {
                    mir::AggregateKind::Tuple | mir::AggregateKind::Array(_) => {}
                    mir::AggregateKind::Adt(did, var, args, _, active) => {
                        let adt = self.tcx.adt_def(*did);
                        if adt.is_union() || active.is_some() {
                            let union_ok = did.is_local()
                                && adt.is_union()
                                && active.is_some()
                                && var.as_usize() == 0
                                && ops.len() == 1;
                            if !union_ok {
                                return self.fail(UnsafeCls::UnionFieldAccess, AGG_B, sp);
                            }
                            return;
                        }
                        let adt_ty = ty::Ty::new_adt(self.tcx, adt, args);
                        let ok = (did.is_local() && adt.is_struct() && var.as_usize() == 0)
                            || (did.is_local()
                                && adt.is_enum()
                                && classify::local_adt_generics_ok(self.tcx, adt_ty, adt, args)
                                && adt
                                    .variants()
                                    .get(*var)
                                    .is_some_and(|v| v.fields.len() == ops.len()))
                            || (args.len() == 2
                                && adt.is_enum()
                                && classify::is_core_result_or_cf(self.tcx, *did)
                                && adt
                                    .variants()
                                    .get(*var)
                                    .is_some_and(|v| v.fields.len() == ops.len()))
                            || (var.as_usize() == 0
                                && classify::core_range_kind(self.tcx, *did).is_some_and(|rk| {
                                    match rk {
                                        classify::CoreRangeKind::Full => {
                                            args.is_empty() && ops.is_empty()
                                        }
                                        _ => args.len() == 1,
                                    }
                                }))
                            || (args.len() == 1
                                && classify::is_core_opt(self.tcx, *did)
                                && matches!((var.as_usize(), ops.len()), (0, 0) | (1, 1)))
                            || (args.is_empty()
                                && ops.is_empty()
                                && is_ordering_enum(self.tcx, adt, args));
                        if !ok {
                            self.blk(AGG_B);
                        }
                    }
                    mir::AggregateKind::Closure(def, args) => {
                        let mono = TypingEnv::fully_monomorphized();
                        let closure_raw = ty::Ty::new_closure(self.tcx, *def, args);
                        let norm = self
                            .tcx
                            .try_normalize_erasing_regions(mono, ty::Unnormalized::new(closure_raw))
                            .unwrap_or(closure_raw);
                        let ok = classify::is_static_closure_def(self.tcx, *def)
                            && !norm.has_non_region_param()
                            && !norm.has_non_region_infer()
                            && !norm.references_error()
                            && !norm.needs_drop(self.tcx, mono)
                            && norm.is_freeze(self.tcx, mono)
                            && norm.is_unpin(self.tcx, mono)
                            && !args
                                .as_closure()
                                .upvar_tys()
                                .iter()
                                .any(classify::mentions_closure);
                        if !ok {
                            self.blk(AGG_B);
                        }
                    }
                    mir::AggregateKind::RawPtr(pt, mutbl) if ops.len() == 2 => {
                        let data_ty = ops[rustc_abi::FieldIdx::from_u32(0)].ty(self.body, self.tcx);
                        let data_ok = match *data_ty.kind() {
                            ty::RawPtr(dpt, dmut) => {
                                self.sized(dpt)
                                    && !(dmut == mir::Mutability::Not
                                        && *mutbl == mir::Mutability::Mut)
                            }
                            _ => false,
                        };
                        let pt_ok = match *pt.kind() {
                            ty::Slice(elem) => self.sized(elem),
                            ty::Str => true,
                            _ => self.sized(*pt),
                        };
                        if !data_ok || !pt_ok {
                            self.blk(AGG_B);
                        }
                    }
                    _ => self.blk(AGG_B),
                }
            }
            RV::Reborrow(target_ty, mutability, p) => {
                self.place(p, sp, Role::Read);
                let src_ty = p.ty(&self.body.local_decls, self.tcx).ty;
                if !self.reborrow_ok(src_ty, *target_ty, *mutability) {
                    self.blk("rvalue_len_copy_for_deref_wrap_binder_reborrow_shallow_box");
                }
            }
            RV::CopyForDeref(p) => {
                self.place(p, sp, Role::Read);
                self.blk("rvalue_len_copy_for_deref_wrap_binder_reborrow_shallow_box");
            }
            RV::WrapUnsafeBinder(op, _) => {
                self.operand(op, sp);
                self.blk("rvalue_len_copy_for_deref_wrap_binder_reborrow_shallow_box");
            }
            #[allow(unreachable_patterns)]
            _ => self.blk("rvalue_len_copy_for_deref_wrap_binder_reborrow_shallow_box"),
        }
    }

    fn stmt(&mut self, st: &mir::Statement<'tcx>) {
        use mir::StatementKind as SK;
        let sp = st.source_info.span;
        match &st.kind {
            SK::Assign(bx) => {
                self.place(&bx.0, sp, Role::Write);
                self.rvalue(Some(&bx.0), &bx.1, sp);
            }
            SK::StorageLive(_)
            | SK::StorageDead(_)
            | SK::Nop
            | SK::FakeRead(_)
            | SK::AscribeUserType(..)
            | SK::Coverage(_)
            | SK::ConstEvalCounter
            | SK::BackwardIncompatibleDropHint { .. } => {}
            SK::PlaceMention(p) => {
                if p.projection.is_empty() && !self.sized(self.body.local_decls[p.local].ty) {
                    self.blk(PLACE_B);
                }
                self.place(p, sp, Role::Read);
            }
            SK::SetDiscriminant { place, variant_index } => {
                self.place(place, sp, Role::Write);
                let place_ty = place.ty(&self.body.local_decls, self.tcx).ty;
                let ok = match *place_ty.kind() {
                    ty::Adt(adt, _) if adt.is_enum() => {
                        variant_index.as_usize() < adt.variants().len()
                    }
                    _ => false,
                };
                if !ok {
                    self.blk("stmt_set_discriminant");
                }
            }
            SK::Intrinsic(intr) => {
                self.uop(UnsafeCls::RawPtrDeref, "stmt_intrinsic", sp);
                match &**intr {
                    mir::NonDivergingIntrinsic::Assume(cond) => {
                        self.operand(cond, sp);
                        if !cond.ty(&self.body.local_decls, self.tcx).is_bool() {
                            self.blk("stmt_intrinsic");
                        }
                    }
                    mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                        self.operand(&cno.src, sp);
                        self.operand(&cno.dst, sp);
                        self.operand(&cno.count, sp);
                        let src_ty = cno.src.ty(&self.body.local_decls, self.tcx);
                        let dst_ty = cno.dst.ty(&self.body.local_decls, self.tcx);
                        let count_ty = cno.count.ty(&self.body.local_decls, self.tcx);
                        let ok = match (*src_ty.kind(), *dst_ty.kind()) {
                            (
                                ty::RawPtr(s_pt, Mutability::Not),
                                ty::RawPtr(d_pt, Mutability::Mut),
                            ) => {
                                matches!(count_ty.kind(), ty::Uint(ty::UintTy::Usize))
                                    && self.sized(s_pt)
                                    && self.sized(d_pt)
                                    && has_v2_layout(self.tcx, self.tenv, s_pt)
                                    && has_v2_layout(self.tcx, self.tenv, d_pt)
                            }
                            _ => false,
                        };
                        if !ok {
                            self.blk("stmt_intrinsic");
                        }
                    }
                }
            }
            #[allow(unreachable_patterns)]
            _ => self.blk("stmt_fake_read_ascribe_coverage_counter_drop_hint"),
        }
    }

    fn term(&mut self, term: &mir::Terminator<'tcx>, in_cleanup: bool) {
        use mir::TerminatorKind as TK;
        let sp = term.source_info.span;
        match &term.kind {
            TK::Goto { .. } | TK::FalseEdge { .. } | TK::FalseUnwind { .. } | TK::Unreachable => {}
            TK::Return => {
                if in_cleanup {
                    self.blk("term_unwind_and_cleanup_blocks");
                }
            }
            TK::SwitchInt { discr, .. } => self.operand(discr, sp),
            TK::Assert { cond, msg, unwind, .. } => {
                use mir::{AssertKind as AK, BinOp as BO};
                self.operand(cond, sp);
                self.chk_unwind(*unwind, false);
                match &**msg {
                    AK::BoundsCheck { .. }
                    | AK::OverflowNeg(_)
                    | AK::DivisionByZero(_)
                    | AK::RemainderByZero(_)
                    | AK::MisalignedPointerDereference { .. }
                    | AK::NullPointerDereference => {}
                    AK::Overflow(op, ..) if !matches!(op, BO::Offset) => {}
                    _ => self.blk("crate_tainted_errors_and_mir_phase"),
                }
            }
            TK::Call { func, args, destination, unwind, call_source, .. } => {
                let foreign_call = match func {
                    mir::Operand::Constant(c) => match *c.const_.ty().kind() {
                        ty::FnDef(did, _) => self.tcx.is_foreign_item(did),
                        _ => false,
                    },
                    _ => false,
                };
                match func {
                    mir::Operand::Copy(p) => self.place(p, sp, Role::Read),
                    mir::Operand::Move(p) => self.place(p, sp, Role::Move),
                    mir::Operand::Constant(c) if matches!(c.const_.ty().kind(), ty::FnPtr(..)) => {
                        self.operand(func, sp);
                    }
                    _ => {}
                }
                self.place(destination, sp, Role::Write);
                for a in args {
                    self.operand(&a.node, sp);
                }
                self.chk_unwind(*unwind, foreign_call);
                if matches!(call_source, mir::CallSource::Use) {
                    self.blk("term_call_source_use");
                }
                crate::calls::walk_call(self.tcx, self.body, self.tenv, self.rec, term);
            }
            TK::Drop { place, unwind, drop, async_fut, .. } => {
                self.place(place, sp, Role::Write);
                self.chk_unwind(*unwind, false);
                if drop.is_some() || async_fut.is_some() || !self.drop_glue_ok(place) {
                    self.blk("term_drop_user_impl_manually_drop_async");
                }
            }
            TK::TailCall { .. } => {
                self.blk("term_tail_call_false_edge_false_unwind");
            }
            TK::UnwindResume | TK::UnwindTerminate(_) => {
                if !(in_cleanup && self.live_unwind_cleanup) {
                    self.blk("term_unwind_and_cleanup_blocks");
                }
            }
            TK::Yield { .. } | TK::CoroutineDrop => self.blk("term_yield_coroutine_drop"),
            TK::InlineAsm { .. } => self.fail(UnsafeCls::InlineAsm, "term_inline_asm", sp),
            #[allow(unreachable_patterns)]
            _ => self.blk("term_tail_call_false_edge_false_unwind"),
        }
    }
}

fn is_overflow_pair(ts: &[Ty<'_>]) -> bool {
    ts.len() == 2 && matches!(ts[0].kind(), ty::Int(_) | ty::Uint(_)) && ts[1].is_bool()
}

fn is_overflow_pair_ty(t: Ty<'_>) -> bool {
    matches!(*t.kind(), ty::Tuple(ts) if is_overflow_pair(ts))
}

fn peel_non_null_pointee<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    if !adt.did().is_local()
        && args.len() == 1
        && matches!(
            ctfe::core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::ptr::NonNull" | "core::ptr::non_null::NonNull")
        )
    {
        args[0].as_type()
    } else {
        None
    }
}

/// Mirrors `ir::Ty::is_transmute_data_v2` and
/// `Trusted.MirSemantics.isTransmuteDataTyV2`.
fn transmute_data_ty_ok<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    t: Ty<'tcx>,
    visiting: &mut Vec<DefId>,
    depth: u32,
) -> bool {
    if depth > MAX_WALK_DEPTH || t.has_non_region_param() || t.has_aliases() || t.references_error()
    {
        return false;
    }
    let next = depth + 1;
    let mono = TypingEnv::fully_monomorphized();
    match *t.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Never => true,
        ty::Float(f) if matches!(f.bit_width(), 32 | 64) => true,
        ty::FnDef(..) | ty::FnPtr(..) => true,
        ty::Tuple(ts) if ts.is_empty() => true,
        ty::Tuple(ts) if is_overflow_pair(ts) => false,
        ty::Tuple(ts) => {
            ts.iter().all(|e| transmute_data_ty_ok(tcx, tenv, e, visiting, next))
                && t.is_sized(tcx, tenv)
                && tcx.layout_of(tenv.as_query_input(t)).is_ok_and(|l| !l.is_uninhabited())
        }
        ty::Array(elem, len) => {
            len.try_to_target_usize(tcx).and_then(|n| usize::try_from(n).ok()).is_some()
                && elem.is_sized(tcx, tenv)
                && transmute_data_ty_ok(tcx, tenv, elem, visiting, next)
        }
        ty::Adt(adt, args) => {
            if classify::is_box_ty(tcx, t).is_some()
                || classify::is_vec_ty(tcx, t).is_some()
                || peel_non_null_pointee(tcx, t).is_some()
            {
                return false;
            }
            if is_ordering_enum(tcx, adt, args) {
                return true;
            }
            let cpath = (!adt.did().is_local())
                .then(|| ctfe::core_or_alloc_def_path(tcx, adt.did()))
                .flatten();
            if args.len() == 1
                && adt.is_struct()
                && matches!(
                    cpath.as_deref(),
                    Some("core::num::nonzero::NonZero" | "core::num::NonZero")
                )
            {
                return args[0]
                    .as_type()
                    .is_some_and(|inner| matches!(inner.kind(), ty::Int(_) | ty::Uint(_)));
            }
            if args.is_empty()
                && adt.is_enum()
                && adt.variants().is_empty()
                && cpath.as_deref() == Some("core::convert::Infallible")
            {
                return true;
            }
            if args.len() == 1 && adt.is_enum() && classify::is_core_opt(tcx, adt.did()) {
                let Some(inner) = args[0].as_type() else { return false };
                return transmute_data_ty_ok(tcx, tenv, inner, visiting, next);
            }
            // Pointer-free `MaybeUninit<T>` lowers to a
            // function-pointer-free union `[(), ManuallyDrop<T>]`, which
            // `is_transmute_data_v2` admits when `T` is transmute data
            // (e.g. `[u8; N] <-> [MaybeUninit<u8>; N]`).
            if args.len() == 1 && classify::is_core_maybe_uninit(tcx, adt) {
                let Some(inner) = args[0].as_type() else { return false };
                return !classify::has_ty_blockers(tcx, t)
                    && transmute_data_ty_ok(tcx, tenv, inner, visiting, next);
            }
            if args.len() == 2
                && adt.is_enum()
                && matches!(
                    cpath.as_deref(),
                    Some("core::result::Result" | "core::ops::control_flow::ControlFlow")
                )
            {
                let (Some(a), Some(b)) = (args[0].as_type(), args[1].as_type()) else {
                    return false;
                };
                return transmute_data_ty_ok(tcx, tenv, a, visiting, next)
                    && transmute_data_ty_ok(tcx, tenv, b, visiting, next)
                    && tcx.layout_of(mono.as_query_input(t)).is_ok_and(|l| !l.is_uninhabited());
            }
            if classify::is_admitted_packed_simd_ty(tcx, t, adt, args) {
                return true;
            }
            if !adt.did().is_local()
                || !classify::local_adt_generics_ok(tcx, t, adt, args)
                || adt.is_union()
                || visiting.contains(&adt.did())
            {
                return false;
            }
            if adt.is_enum() {
                if adt.variants().is_empty() {
                    return !adt.has_dtor(tcx) && classify::enum_layout_ok(tcx, t, 0);
                }
                if adt.variants().iter().all(|v| v.fields.is_empty()) {
                    return classify::enum_layout_ok(tcx, t, adt.variants().len());
                }
                visiting.push(adt.did());
                let ok = adt.all_fields().all(|f| {
                    let Ok(ft) = tcx.try_normalize_erasing_regions(mono, f.ty(tcx, args)) else {
                        return false;
                    };
                    transmute_data_ty_ok(tcx, tenv, ft, visiting, next)
                }) && tcx
                    .layout_of(mono.as_query_input(t))
                    .is_ok_and(|l| !l.is_uninhabited());
                visiting.pop();
                return ok;
            }
            let r = adt.repr();
            if !adt.is_struct()
                || r.packed()
                || r.simd()
                || r.scalable()
                || t.has_unsafe_fields()
                || !t.is_freeze(tcx, mono)
                || !tcx.layout_of(mono.as_query_input(t)).is_ok_and(|l| !l.is_uninhabited())
            {
                return false;
            }
            visiting.push(adt.did());
            let ok = adt.all_fields().all(|f| {
                let Ok(ft) = tcx.try_normalize_erasing_regions(mono, f.ty(tcx, args)) else {
                    return false;
                };
                transmute_data_ty_ok(tcx, tenv, ft, visiting, next)
            });
            visiting.pop();
            ok
        }
        _ => false,
    }
}

// Mirrors `ir::Ty::is_owned_data` and `extract::types::tuple_ty`'s
// non-primitive predicate, returning `(is_owned_data, is_non_primitive)`.
pub(super) fn owned_data_info<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    t: Ty<'tcx>,
    visiting: &mut Vec<DefId>,
    depth: u32,
) -> (bool, bool) {
    if depth > MAX_WALK_DEPTH || t.has_non_region_param() || t.has_aliases() || t.references_error()
    {
        return (false, false);
    }
    let next = depth + 1;
    let mono = TypingEnv::fully_monomorphized();
    match *t.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Never => (true, false),
        ty::Float(f) if matches!(f.bit_width(), 32 | 64) => (true, false),
        ty::FnDef(..) | ty::FnPtr(..) => (true, false),
        ty::Tuple(ts) if ts.is_empty() => (true, false),
        ty::Tuple(ts) if is_overflow_pair(ts) => (false, false),
        ty::Tuple(ts) => {
            for elem in ts.iter() {
                if !owned_data_info(tcx, tenv, elem, visiting, next).0 {
                    return (false, false);
                }
            }
            let ok = t.is_sized(tcx, tenv)
                && tcx.layout_of(tenv.as_query_input(t)).is_ok_and(|l| !l.is_uninhabited());
            (ok, ok)
        }
        ty::Array(elem, len) => {
            let ok = len.try_to_target_usize(tcx).and_then(|n| usize::try_from(n).ok()).is_some()
                && elem.is_sized(tcx, tenv)
                && owned_data_info(tcx, tenv, elem, visiting, next).0;
            (ok, ok)
        }
        ty::Adt(adt, args) => {
            if let Some(inner) = classify::is_box_ty(tcx, t) {
                let inner = match *inner.kind() {
                    ty::Slice(e) => {
                        let ok = owned_data_info(tcx, tenv, e, visiting, next).0;
                        return (ok, ok);
                    }
                    _ => inner,
                };
                if let ty::Adt(ia, iargs) = *inner.kind()
                    && ia.did().is_local()
                    && iargs.is_empty()
                    && visiting.last() == Some(&ia.did())
                {
                    return (true, true);
                }
                let ok = owned_data_info(tcx, tenv, inner, visiting, next).0;
                return (ok, ok);
            }
            if let Some(inner) = classify::is_vec_ty(tcx, t) {
                if let ty::Adt(ia, iargs) = *inner.kind()
                    && ia.did().is_local()
                    && iargs.is_empty()
                    && visiting.last() == Some(&ia.did())
                {
                    return (true, true);
                }
                let ok = owned_data_info(tcx, tenv, inner, visiting, next).0;
                return (ok, ok);
            }
            if is_ordering_enum(tcx, adt, args)
                || classify::is_core_nonzero(tcx, adt, args)
                || classify::is_core_infallible(tcx, adt, args)
            {
                return (true, false);
            }
            if classify::is_core_cell_or_unsafe_cell(tcx, adt, args) {
                let Some(inner) = args[0].as_type() else { return (false, false) };
                let Ok(inner) =
                    tcx.try_normalize_erasing_regions(mono, ty::Unnormalized::new(inner))
                else {
                    return (false, false);
                };
                let ok = adt.repr().transparent()
                    && !t.has_unsafe_fields()
                    && t.is_unpin(tcx, mono)
                    && tcx
                        .layout_of(mono.as_query_input(t))
                        .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized())
                    && !classify::ty_ptr_ref_leaves(tcx, inner, &mut Vec::new(), 0).0
                    && owned_data_info(tcx, tenv, inner, visiting, next).0;
                return (ok, ok);
            }
            if args.len() == 1 && adt.is_struct() && classify::is_core_manually_drop(tcx, adt) {
                let Some(inner) = args[0].as_type() else { return (false, false) };
                let Ok(inner) =
                    tcx.try_normalize_erasing_regions(mono, ty::Unnormalized::new(inner))
                else {
                    return (false, false);
                };
                let ok = adt.repr().transparent()
                    && !adt.has_dtor(tcx)
                    && !t.has_unsafe_fields()
                    && t.is_freeze(tcx, mono)
                    && tcx
                        .layout_of(mono.as_query_input(t))
                        .is_ok_and(|l| !l.is_uninhabited() && !l.is_unsized())
                    && owned_data_info(tcx, tenv, inner, visiting, next).0;
                return (ok, ok);
            }
            let cpath = (!adt.did().is_local())
                .then(|| ctfe::core_or_alloc_def_path(tcx, adt.did()))
                .flatten();
            if args.is_empty()
                && adt.is_enum()
                && adt.variants().is_empty()
                && cpath.as_deref() == Some("core::convert::Infallible")
            {
                return (true, false);
            }
            if classify::is_admitted_packed_simd_ty(tcx, t, adt, args) {
                return (true, false);
            }
            if classify::is_core_fmt_error(tcx, t, adt, args) {
                return (true, true);
            }
            if args.len() == 1 && adt.is_enum() && classify::is_core_opt(tcx, adt.did()) {
                let Some(inner) = args[0].as_type() else { return (false, false) };
                if classify::is_box_ty(tcx, inner).is_some()
                    || classify::is_vec_ty(tcx, inner).is_some()
                {
                    let ok = owned_data_info(tcx, tenv, inner, visiting, next).0;
                    return (ok, ok);
                }
                if matches!(*inner.kind(), ty::Bool | ty::Int(_) | ty::Uint(_))
                    || matches!(*inner.kind(), ty::Tuple(ts) if ts.is_empty())
                {
                    return (true, false);
                }
                let ok = owned_data_info(tcx, tenv, inner, visiting, next).0;
                return (ok, ok);
            }
            if args.len() == 2
                && adt.is_enum()
                && matches!(
                    cpath.as_deref(),
                    Some("core::result::Result" | "core::ops::control_flow::ControlFlow")
                )
            {
                let (Some(a), Some(b)) = (args[0].as_type(), args[1].as_type()) else {
                    return (false, false);
                };
                let ok = owned_data_info(tcx, tenv, a, visiting, next).0
                    && owned_data_info(tcx, tenv, b, visiting, next).0
                    && classify::adt_enum_layout_ok(tcx, t, adt);
                return (ok, ok);
            }
            if adt.is_struct() {
                if let Some(rk) = classify::core_range_kind(tcx, adt.did()) {
                    if rk == classify::CoreRangeKind::Full {
                        let ok = args.is_empty()
                            && tcx
                                .layout_of(mono.as_query_input(t))
                                .is_ok_and(|l| !l.is_unsized() && !l.is_uninhabited());
                        return (ok, ok);
                    }
                    if args.len() != 1 {
                        return (false, false);
                    }
                    let Some(idx) = args[0].as_type() else { return (false, false) };
                    if matches!(idx.kind(), ty::Uint(ty::UintTy::Usize))
                        && matches!(
                            rk,
                            classify::CoreRangeKind::Range
                                | classify::CoreRangeKind::To
                                | classify::CoreRangeKind::From
                        )
                    {
                        return (false, false);
                    }
                    let ok = owned_data_info(tcx, tenv, idx, visiting, next).0
                        && tcx
                            .layout_of(mono.as_query_input(t))
                            .is_ok_and(|l| !l.is_unsized() && !l.is_uninhabited());
                    return (ok, ok);
                }
            }
            if !adt.did().is_local()
                || !classify::local_adt_generics_ok(tcx, t, adt, args)
                || adt.is_union()
                || visiting.contains(&adt.did())
            {
                return (false, false);
            }
            if adt.is_enum() {
                if adt.variants().is_empty() {
                    if adt.has_dtor(tcx) {
                        return (false, false);
                    }
                    if classify::enum_layout_ok(tcx, t, 0) {
                        return (true, false);
                    }
                    let ok = classify::adt_enum_layout_ok(tcx, t, adt);
                    return (ok, ok);
                }
                let fieldless = adt.variants().iter().all(|v| v.fields.is_empty());
                if fieldless {
                    let ok = classify::enum_layout_ok(tcx, t, adt.variants().len())
                        || classify::adt_enum_layout_ok(tcx, t, adt);
                    return (ok, ok);
                }
                if !classify::adt_enum_layout_ok(tcx, t, adt) {
                    return (false, false);
                }
                visiting.push(adt.did());
                let ok = adt.all_fields().all(|f| {
                    let Ok(ft) = tcx.try_normalize_erasing_regions(mono, f.ty(tcx, args)) else {
                        return false;
                    };
                    owned_data_info(tcx, tenv, ft, visiting, next).0
                });
                visiting.pop();
                return (ok, ok);
            }
            let r = adt.repr();
            if !adt.is_struct()
                || r.simd()
                || r.scalable()
                || t.has_unsafe_fields()
                || !t.is_unpin(tcx, mono)
                || !tcx.layout_of(mono.as_query_input(t)).is_ok_and(|l| !l.is_uninhabited())
            {
                return (false, false);
            }
            visiting.push(adt.did());
            let ok = adt.all_fields().all(|f| {
                let Ok(ft) = tcx.try_normalize_erasing_regions(mono, f.ty(tcx, args)) else {
                    return false;
                };
                owned_data_info(tcx, tenv, ft, visiting, next).0
            });
            visiting.pop();
            (ok, ok)
        }
        _ => (false, false),
    }
}

fn is_tuple_struct_v2<'tcx>(tcx: TyCtxt<'tcx>, tenv: TypingEnv<'tcx>, t: Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Tuple(ts) if !ts.is_empty())
        && owned_data_info(tcx, tenv, t, &mut Vec::new(), 0).1
}

fn has_v2_layout<'tcx>(tcx: TyCtxt<'tcx>, tenv: TypingEnv<'tcx>, t: Ty<'tcx>) -> bool {
    let tuple_ok = match *t.kind() {
        ty::Tuple(ts) => ts.is_empty() || is_tuple_struct_v2(tcx, tenv, t),
        _ => true,
    };
    tuple_ok
        && !matches!(
            *t.kind(),
            ty::Adt(a, args)
                if classify::core_range_kind(tcx, a.did())
                    == Some(classify::CoreRangeKind::Range)
                    && args.len() == 1
                    && args[0]
                        .as_type()
                        .is_some_and(|x| matches!(x.kind(), ty::Uint(ty::UintTy::Usize)))
        )
        && t.is_sized(tcx, tenv)
        && tcx.layout_of(tenv.as_query_input(t)).is_ok()
}

struct PromoScan<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    tenv: TypingEnv<'tcx>,
    promoted: BTreeSet<mir::Local>,
}

impl<'tcx> mir::visit::Visitor<'tcx> for PromoScan<'_, 'tcx> {
    fn visit_rvalue(&mut self, rv: &mir::Rvalue<'tcx>, loc: mir::Location) {
        if let mir::Rvalue::Ref(_, _, p) | mir::Rvalue::RawPtr(_, p) = rv
            && !matches!(p.projection.first(), Some(mir::ProjectionElem::Deref))
        {
            self.promoted.insert(p.local);
        }
        self.super_rvalue(rv, loc);
    }

    fn visit_operand(&mut self, op: &mir::Operand<'tcx>, loc: mir::Location) {
        if let mir::Operand::Move(p) = op
            && matches!(p.projection.first(), Some(mir::ProjectionElem::Field(..)))
            && has_v2_layout(self.tcx, self.tenv, self.body.local_decls[p.local].ty)
        {
            self.promoted.insert(p.local);
        }
        self.super_operand(op, loc);
    }

    fn visit_terminator(&mut self, term: &mir::Terminator<'tcx>, loc: mir::Location) {
        if let mir::TerminatorKind::Drop { place: p, .. } = &term.kind
            && !p.projection.is_empty()
            && !matches!(p.projection.first(), Some(mir::ProjectionElem::Deref))
        {
            let lty = self.body.local_decls[p.local].ty;
            let unlowered_tup = matches!(*lty.kind(), ty::Tuple(ts) if !ts.is_empty() && !is_overflow_pair(ts))
                && !is_tuple_struct_v2(self.tcx, self.tenv, lty);
            if !(matches!(p.projection.first(), Some(mir::ProjectionElem::Field(..)))
                && unlowered_tup)
            {
                self.promoted.insert(p.local);
            }
        }
        self.super_terminator(term, loc);
    }
}

pub(super) fn walk_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &mir::Body<'tcx>,
    rec: &mut RawFunctionInput,
    ctx: &SpanCtx,
    exempt: &classify::ExemptPtrLocals,
) {
    let tenv = TypingEnv::post_analysis(tcx, def.to_def_id());
    let abi_is_rust = matches!(tcx.def_kind(def), rustc_hir::def::DefKind::Closure)
        || tcx.fn_sig(def).instantiate_identity().skip_binder().abi() == rustc_abi::ExternAbi::Rust;
    let live_unwind_cleanup = abi_is_rust && tcx.sess.panic_strategy().unwinds();
    let elide_dead_cleanup =
        abi_is_rust && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort;
    let mut ps = PromoScan { tcx, body, tenv, promoted: BTreeSet::new() };
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if !data.is_cleanup || live_unwind_cleanup {
            ps.visit_basic_block_data(bb, data);
        }
    }
    let mut w = BodyWalker {
        tcx,
        body,
        tenv,
        rec,
        promoted_box: &exempt.promoted_box,
        promoted: ps.promoted,
        admit_rust_cleanup: abi_is_rust,
        live_unwind_cleanup,
    };
    for (idx, bb) in body.basic_blocks.iter_enumerated() {
        if bb.is_cleanup {
            if idx == mir::START_BLOCK || !abi_is_rust {
                w.blk("term_unwind_and_cleanup_blocks");
                continue;
            }
            if elide_dead_cleanup {
                continue;
            }
        }
        for st in &bb.statements {
            ctx.add(tcx, w.rec, st.source_info.span);
            w.stmt(st);
        }
        if let Some(term) = &bb.terminator {
            ctx.add(tcx, w.rec, term.source_info.span);
            w.term(term, bb.is_cleanup);
        }
    }
}
