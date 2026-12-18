// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use rustc_middle::{mir, ty::TyCtxt};

use super::{RawTerminator, Result, calls::PanicFormatErasure, types::ty_nested};
use crate::ir;

/// `Place` has a local plus projections. This adapter preserves the compiler
/// local index without renumbering and translates `Deref`, `Field`,
/// `ConstantIndex`, `Subslice`, `Downcast`, and `Index` projections 1:1,
/// refusing every other `ProjectionElem`. Which projection sequences are
/// admitted where (at most one leading `Deref`, `Field` only on tuples,
/// structs, overflow pairs, and ranges) is checked by `ir::Body::try_new`.
/// `Field(FieldIdx, T)` records "A field (e.g., `f` in `_1.f`)" with its
/// type `T`, which `ir::Body::try_new` checks against the projected type.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1182-L1201
pub(super) fn place<'tcx>(tcx: TyCtxt<'tcx>, place: &mir::Place<'tcx>) -> Result<ir::Place> {
    let mut projection = Vec::with_capacity(place.projection.len());
    for elem in place.projection.iter() {
        match elem {
            mir::ProjectionElem::Deref => projection.push(ir::PlaceElem::Deref),
            mir::ProjectionElem::Field(idx, field_ty) => projection.push(ir::PlaceElem::Field {
                index: idx.as_usize(),
                ty: ty_nested(tcx, field_ty)?,
            }),
            mir::ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                let offset_usize = usize::try_from(offset).map_err(|_| {
                    format!("ConstantIndex offset {offset} overflows usize in `{place:?}`")
                })?;
                let min_len_usize = usize::try_from(min_length).map_err(|_| {
                    format!("ConstantIndex min_length {min_length} overflows usize in `{place:?}`")
                })?;
                projection.push(ir::PlaceElem::ConstantIndex {
                    offset: offset_usize,
                    min_length: min_len_usize,
                    from_end,
                });
            }
            mir::ProjectionElem::Subslice { from, to, from_end } => {
                let from_usize = usize::try_from(from).map_err(|_| {
                    format!("Subslice from {from} overflows usize in `{place:?}`")
                })?;
                let to_usize = usize::try_from(to).map_err(|_| {
                    format!("Subslice to {to} overflows usize in `{place:?}`")
                })?;
                projection.push(ir::PlaceElem::Subslice {
                    from: from_usize,
                    to: to_usize,
                    from_end,
                });
            }
            mir::ProjectionElem::Downcast(_, variant) => {
                projection.push(ir::PlaceElem::Downcast { variant_idx: variant.as_usize() });
            }
            // `Index(V)` is an "Index into a slice/array"; for `x[i]` on a
            // reference, "The `x[i]` is turned into a `Deref` followed by an
            // `Index`". `ir::Body::try_new` checks that `V` is a `usize` local
            // and that the indexed place is an array or dereferenced slice.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1203-L1216
            mir::ProjectionElem::Index(local) => {
                projection.push(ir::PlaceElem::Index { local: local.as_u32() })
            }
            // `OpaqueCast` is analysis-only: `PostAnalysisNormalize` removes
            // it before `MirPhase::Runtime(RuntimePhase::Initial)`, MIR
            // validation rejects it in runtime MIR, and Miri/const-eval ICEs
            // on it ("OpaqueCast({ty}) encountered after borrowck").
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/post_analysis_normalize.rs#L42-L57
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/validate.rs#L864-L871
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/projection.rs#L411-L413
            mir::ProjectionElem::OpaqueCast(target) => {
                return Err(format!(
                    "unsupported place projection `OpaqueCast({target:?})` in `{place:?}`: \
                     analysis-only projection removed by PostAnalysisNormalize before \
                     Runtime(PostCleanup)"
                ));
            }
            // `UnwrapUnsafeBinder` requires `#![feature(unsafe_binders)]`
            // (marked `incomplete` upstream) and operates on
            // `ty::UnsafeBinder`, whose validity invariant is unimplemented
            // in `rustc_const_eval` (`ty::UnsafeBinder(_)` hits an
            // unimplemented panic at `validity.rs:994`).
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1276-L1278
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_feature/src/unstable.rs#L753-L754
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/validity.rs#L994
            mir::ProjectionElem::UnwrapUnsafeBinder(inner) => {
                return Err(format!(
                    "unsupported place projection `UnwrapUnsafeBinder({inner:?})` in \
                     `{place:?}`: #![feature(unsafe_binders)] is incomplete and unvalidated \
                     in rustc_const_eval"
                ));
            }
        }
    }
    Ok(ir::Place { local: place.local.as_u32(), projection })
}

pub(super) fn local(place: &mir::Place<'_>) -> Result<u32> {
    if !place.projection.is_empty() {
        return Err(format!("place projections are unsupported: {place:?}"));
    }
    Ok(place.local.as_u32())
}

/// Which locals of `body` a statement, terminator, or debuginfo entry
/// mentions. `Visitor::visit_local` sees every mention, including storage
/// markers (`NonUseContext::StorageLive`/`StorageDead`), `PlaceMention`,
/// `Drop` places, `Index` projection operands, and debuginfo places
/// (`NonUseContext::VarDebugInfo`); local declarations themselves are not
/// mentions.
///
/// Panic-formatting exemption (`erasure`): blocks in `erasure.erased_blocks`
/// lower to empty `Terminator::Unsupported` blocks and locals in
/// `erasure.erased_locals` have no non-storage use outside them, so this skips
/// erased-local storage markers, erased-local `VarDebugInfo`, and erased-block
/// bodies except storage markers of non-erased locals (preserving fail-closed
/// refusal for unrelated dead locals whose scopes touch an erased block).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/visit.rs#L439-L459
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/visit.rs#L930-L939
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/visit.rs#L1072-L1091
pub(super) fn mentioned_locals(body: &mir::Body<'_>, erasure: &PanicFormatErasure) -> Vec<bool> {
    use mir::visit::Visitor;
    struct Mentions<'a> {
        mentioned: Vec<bool>,
        erased_locals: &'a [bool],
    }
    impl<'tcx> Visitor<'tcx> for Mentions<'_> {
        fn visit_local(
            &mut self,
            local: mir::Local,
            context: mir::visit::PlaceContext,
            _location: mir::Location,
        ) {
            if matches!(
                context,
                mir::visit::PlaceContext::NonUse(mir::visit::NonUseContext::VarDebugInfo)
            ) && self.erased_locals[local.as_usize()]
            {
                return;
            }
            self.mentioned[local.as_usize()] = true;
        }
    }
    let mut mentions = Mentions {
        mentioned: vec![false; body.local_decls.len()],
        erased_locals: &erasure.erased_locals,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if erasure.erased_blocks[block.as_usize()] {
            for stmt in &data.statements {
                if let mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l) =
                    stmt.kind
                    && !erasure.erased_locals[l.as_usize()]
                {
                    mentions.mentioned[l.as_usize()] = true;
                }
            }
            continue;
        }
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            if erasure.is_erased_storage_stmt(&stmt.kind) {
                continue;
            }
            mentions.visit_statement(stmt, mir::Location { block, statement_index });
        }
        if let Some(term) = &data.terminator {
            mentions.visit_terminator(
                term,
                mir::Location { block, statement_index: data.statements.len() },
            );
        }
    }
    for dbg in &body.var_debug_info {
        mentions.visit_var_debug_info(dbg);
    }
    mentions.mentioned
}

/// Promote non-argument locals `_raw : *const P` (never `_0`, arguments, or
/// `*mut P`) whose only assignments are `try_peel_box_raw_ptr_transmute`
/// (`CastKind::BoxAsRawPtr` with matching pointee `P`) and whose only uses are
/// shared `Deref` projection reads, `UnOp::PtrMetadata`, or storage/mention
/// markers (`StorageLive`, `StorageDead`, `PlaceMention`) to `&P`
/// (`MirTy::Ref { Mutability::Shared, .. }`) via `CastKind::BoxAsRef`.
///
/// Locals escaped to calls, returned, stored in aggregates, cast/offset,
/// copied/retagged by value, or `&mut`/`&raw`-borrowed remain `.rawPtr` with
/// `CastKind::BoxAsRawPtr`. Such a body mixes the `Box` (which counts as a
/// reference, `ir::Ty::has_ref_v2`) with a raw-pointer local, so capture
/// refuses it.
///
/// The promoted temporary is the one `ElaborateBoxDerefs` substitutes for the
/// box in a `*b` place (`elaborate_box_derefs.rs:83`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`: `place.local = ptr_local;`),
/// so it denotes the same shared access to the boxed value as `&*b` in the
/// source program. `Trusted.MirSemantics.evalCastKindV2` checks the reference
/// validity of the boxed value when it evaluates the `BoxAsRef` cast.
// RUSTC-WORKAROUND(#4367): recover `&*b` from the raw-pointer temporary that
// rustc 1.98's `ElaborateBoxDerefs` introduces.
pub(super) fn promote_box_as_ref(
    arg_count: usize,
    local_tys: &mut [ir::Ty],
    blocks: &mut [(Vec<ir::Statement>, RawTerminator, bool)],
) {
    fn operand_mentions_local(op: &ir::Operand, lid: u32) -> bool {
        match op {
            ir::Operand::Copy { local } | ir::Operand::Move { local } => *local == lid,
            ir::Operand::CopyPlace { place } | ir::Operand::MovePlace { place } => {
                place.local == lid
            }
            ir::Operand::Constant { .. } => false,
        }
    }

    fn operand_only_shared_deref_reads(op: &ir::Operand, lid: u32) -> bool {
        match op {
            ir::Operand::Copy { local } | ir::Operand::Move { local } => *local != lid,
            ir::Operand::CopyPlace { place } => {
                place.local != lid || matches!(place.projection.as_slice(), [ir::PlaceElem::Deref])
            }
            ir::Operand::MovePlace { place } => place.local != lid,
            ir::Operand::Constant { .. } => true,
        }
    }

    fn rvalue_uses_safe_for_ref_promo(rv: &ir::Rvalue, lid: u32) -> bool {
        match rv {
            ir::Rvalue::Unary { op: ir::UnOp::PtrMetadata, operand } => {
                matches!(
                    operand,
                    ir::Operand::Copy { local } | ir::Operand::Move { local } if *local == lid
                ) || operand_only_shared_deref_reads(operand, lid)
            }
            ir::Rvalue::Ref { mutability, place } => {
                place.local != lid
                    || (*mutability == ir::Mutability::Shared
                        && matches!(place.projection.as_slice(), [ir::PlaceElem::Deref]))
            }
            ir::Rvalue::AddressOf { place, .. } | ir::Rvalue::FakeAddressOf { place } => {
                place.local != lid
            }
            ir::Rvalue::Discriminant { place } => place.local != lid,
            ir::Rvalue::Use { operand, .. }
            | ir::Rvalue::UseRetag { operand }
            | ir::Rvalue::Unary { operand, .. }
            | ir::Rvalue::Cast { operand, .. }
            | ir::Rvalue::AggregateRangeTo { end: operand, .. }
            | ir::Rvalue::AggregateRangeFrom { start: operand, .. } => {
                operand_only_shared_deref_reads(operand, lid)
            }
            ir::Rvalue::Binary { left, right, .. } => {
                operand_only_shared_deref_reads(left, lid)
                    && operand_only_shared_deref_reads(right, lid)
            }
            ir::Rvalue::AggregateTuple { fields }
            | ir::Rvalue::AggregateArray { elems: fields, .. }
            | ir::Rvalue::AggregateStruct { fields, .. }
            | ir::Rvalue::AggregateAdtEnum { fields, .. } => {
                fields.iter().all(|f| operand_only_shared_deref_reads(f, lid))
            }
            ir::Rvalue::Repeat { operand, .. } => operand_only_shared_deref_reads(operand, lid),
            ir::Rvalue::AggregateRange { start, end, .. } => {
                operand_only_shared_deref_reads(start, lid)
                    && operand_only_shared_deref_reads(end, lid)
            }
            ir::Rvalue::AggregateOption { payload, .. } => {
                payload.as_deref().is_none_or(|p| operand_only_shared_deref_reads(p, lid))
            }
            ir::Rvalue::AggregateUnion { val, .. } => operand_only_shared_deref_reads(val, lid),
            ir::Rvalue::AggregateRawPtr { data_ptr, meta, .. } => {
                operand_only_shared_deref_reads(data_ptr, lid)
                    && operand_only_shared_deref_reads(meta, lid)
            }
            ir::Rvalue::ReifyFnPtr { operand, .. } => operand_only_shared_deref_reads(operand, lid),
            ir::Rvalue::AggregateOrdering { .. } => true,
        }
    }

    if arg_count >= local_tys.len() {
        return;
    }
    for (lid_usize, local_ty) in local_tys.iter_mut().enumerate().skip(arg_count + 1) {
        let raw_ty = local_ty.clone();
        let ir::Ty::RawPtr { mutability: ir::Mutability::Shared, pointee } = local_ty else {
            continue;
        };
        let lid = lid_usize as u32;
        let mut saw_box_cast = false;
        let mut eligible = true;

        'scan: for (statements, terminator, _) in blocks.iter() {
            for stmt in statements {
                match stmt {
                    ir::Statement::Assign { local, value } if *local == lid => match value {
                        ir::Rvalue::Cast { cast_kind: ir::CastKind::BoxAsRawPtr, operand, ty }
                            if *ty == raw_ty && !operand_mentions_local(operand, lid) =>
                        {
                            saw_box_cast = true;
                        }
                        _ => {
                            eligible = false;
                            break 'scan;
                        }
                    },
                    ir::Statement::Assign { value, .. } => {
                        if !rvalue_uses_safe_for_ref_promo(value, lid) {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    ir::Statement::AssignPlace { place, value } => {
                        if place.local == lid || !rvalue_uses_safe_for_ref_promo(value, lid) {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    // A mention reads its place, so it is admitted on the same
                    // terms as a copy operand.
                    ir::Statement::PlaceMentionPlace { place } => {
                        if place.local == lid
                            && !matches!(place.projection.as_slice(), [ir::PlaceElem::Deref])
                        {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    ir::Statement::IntrinsicAssume { cond } => {
                        if !operand_only_shared_deref_reads(cond, lid) {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    ir::Statement::IntrinsicCopyNonoverlapping {
                        src, dst, count, ..
                    } => {
                        if !operand_only_shared_deref_reads(src, lid)
                            || !operand_only_shared_deref_reads(dst, lid)
                            || !operand_only_shared_deref_reads(count, lid)
                        {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    ir::Statement::SetDiscriminant { place, .. } => {
                        if place.local == lid {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    ir::Statement::StorageLive { .. }
                    | ir::Statement::StorageDead { .. }
                    | ir::Statement::PlaceMention { .. }
                    | ir::Statement::Nop => {}
                }
            }
            let term_ok = match terminator {
                RawTerminator::LocalCall { args, dst, .. }
                | RawTerminator::InstanceCall { args, dst, .. }
                | RawTerminator::LocalCallNe { args, dst, .. }
                | RawTerminator::LocalCallVia { args, dst, .. } => {
                    *dst != lid && args.iter().all(|a| operand_only_shared_deref_reads(a, lid))
                }
                RawTerminator::Resolved(terminator) => match terminator {
                    ir::Terminator::SwitchInt { operand, .. } => {
                        operand_only_shared_deref_reads(operand, lid)
                    }
                    ir::Terminator::Assert { cond, .. } => {
                        operand_only_shared_deref_reads(cond, lid)
                    }
                    ir::Terminator::CoreCall { args, dst, .. }
                    | ir::Terminator::OsSync { args, dst, .. } => {
                        dst.local != lid
                            && args.iter().all(|a| operand_only_shared_deref_reads(a, lid))
                    }
                    ir::Terminator::Call { args, dst, .. }
                    | ir::Terminator::CallNe { args, dst, .. }
                    | ir::Terminator::CallVia { args, dst, .. }
                    | ir::Terminator::SysrootCall { args, dst, .. }
                    | ir::Terminator::VtableCall { args, dst, .. } => {
                        *dst != lid && args.iter().all(|a| operand_only_shared_deref_reads(a, lid))
                    }
                    ir::Terminator::CallIndirect { func, args, dst, .. } => {
                        *dst != lid
                            && operand_only_shared_deref_reads(func, lid)
                            && args.iter().all(|a| operand_only_shared_deref_reads(a, lid))
                    }
                    ir::Terminator::Drop { place, .. } => place.local != lid,
                    ir::Terminator::Goto { .. }
                    | ir::Terminator::Ret
                    | ir::Terminator::UnwindResume
                    | ir::Terminator::Unreachable
                    | ir::Terminator::Unsupported => true,
                },
            };
            if !term_ok {
                eligible = false;
                break 'scan;
            }
        }

        if saw_box_cast && eligible {
            let ref_ty =
                ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee: pointee.clone() };
            *local_ty = ref_ty.clone();
            for (statements, _, _) in blocks.iter_mut() {
                for stmt in statements {
                    if let ir::Statement::Assign { local, value } = stmt
                        && *local == lid
                        && let ir::Rvalue::Cast { cast_kind, ty, .. } = value
                    {
                        *cast_kind = ir::CastKind::BoxAsRef;
                        *ty = ref_ty.clone();
                    }
                }
            }
        }
    }
}

pub(super) fn mir_place_mentions_local(place: &mir::Place<'_>, lid: usize) -> bool {
    place.local.as_usize() == lid
        || place.projection.iter().any(|elem| match elem {
            mir::ProjectionElem::Index(v) => v.as_usize() == lid,
            _ => false,
        })
}

pub(super) fn mir_operand_mentions_local(op: &mir::Operand<'_>, lid: usize) -> bool {
    match op {
        mir::Operand::Copy(p) | mir::Operand::Move(p) => mir_place_mentions_local(p, lid),
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => false,
    }
}

pub(super) fn mir_rvalue_mentions_local(rv: &mir::Rvalue<'_>, lid: usize) -> bool {
    match rv {
        mir::Rvalue::Use(op, _)
        | mir::Rvalue::Repeat(op, _)
        | mir::Rvalue::Cast(_, op, _)
        | mir::Rvalue::UnaryOp(_, op)
        | mir::Rvalue::WrapUnsafeBinder(op, _) => mir_operand_mentions_local(op, lid),
        mir::Rvalue::BinaryOp(_, ops) => {
            mir_operand_mentions_local(&ops.0, lid) || mir_operand_mentions_local(&ops.1, lid)
        }
        mir::Rvalue::Ref(_, _, p)
        | mir::Rvalue::RawPtr(_, p)
        | mir::Rvalue::Discriminant(p)
        | mir::Rvalue::CopyForDeref(p)
        | mir::Rvalue::Reborrow(_, _, p) => mir_place_mentions_local(p, lid),
        mir::Rvalue::Aggregate(_, ops) => ops.iter().any(|op| mir_operand_mentions_local(op, lid)),
        mir::Rvalue::ThreadLocalRef(_) => false,
    }
}

pub(super) fn mir_terminator_mentions_local(term: &mir::TerminatorKind<'_>, lid: usize) -> bool {
    match term {
        mir::TerminatorKind::Goto { .. }
        | mir::TerminatorKind::FalseEdge { .. }
        | mir::TerminatorKind::FalseUnwind { .. }
        | mir::TerminatorKind::Return
        | mir::TerminatorKind::Unreachable
        | mir::TerminatorKind::UnwindResume
        | mir::TerminatorKind::UnwindTerminate(_)
        | mir::TerminatorKind::CoroutineDrop => false,
        mir::TerminatorKind::SwitchInt { discr, .. } => mir_operand_mentions_local(discr, lid),
        mir::TerminatorKind::Assert { cond, .. } => mir_operand_mentions_local(cond, lid),
        mir::TerminatorKind::Drop { place, .. } => mir_place_mentions_local(place, lid),
        mir::TerminatorKind::Call { func, args, destination, .. } => {
            mir_operand_mentions_local(func, lid)
                || args.iter().any(|a| mir_operand_mentions_local(&a.node, lid))
                || mir_place_mentions_local(destination, lid)
        }
        mir::TerminatorKind::TailCall { func, args, .. } => {
            mir_operand_mentions_local(func, lid)
                || args.iter().any(|a| mir_operand_mentions_local(&a.node, lid))
        }
        mir::TerminatorKind::Yield { value, resume_arg, .. } => {
            mir_operand_mentions_local(value, lid) || mir_place_mentions_local(resume_arg, lid)
        }
        mir::TerminatorKind::InlineAsm { operands, .. } => operands.iter().any(|op| match op {
            mir::InlineAsmOperand::In { value, .. } => mir_operand_mentions_local(value, lid),
            mir::InlineAsmOperand::Out { place, .. } => {
                place.as_ref().is_some_and(|p| mir_place_mentions_local(p, lid))
            }
            mir::InlineAsmOperand::InOut { in_value, out_place, .. } => {
                mir_operand_mentions_local(in_value, lid)
                    || out_place.as_ref().is_some_and(|p| mir_place_mentions_local(p, lid))
            }
            mir::InlineAsmOperand::Const { .. }
            | mir::InlineAsmOperand::SymFn { .. }
            | mir::InlineAsmOperand::SymStatic { .. }
            | mir::InlineAsmOperand::Label { .. } => false,
        }),
    }
}

/// Pre-lowering scan of `mir::Body` identifying `*const` temporaries written
/// exclusively by `Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, (*base))`
/// and read exclusively by `UnOp::PtrMetadata`, mirroring
/// `Trusted.MirSemantics.isFakePtrMetadataLocalV2`. Blocks in `erased_blocks`
/// are skipped because they lower to empty `Terminator::Unsupported` blocks
/// and never reach the lowered IR; `ir::Body::try_new` independently re-checks
/// the lowered `ir::Block`s.
pub(super) fn collect_mir_fake_ptr_metadata_locals(
    body: &mir::Body<'_>,
    local_tys: &[ir::Ty],
    erased_blocks: &[bool],
) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for (lid, lty) in local_tys.iter().enumerate() {
        if lid <= body.arg_count
            || !matches!(lty, ir::Ty::RawPtr { mutability: ir::Mutability::Shared, .. })
        {
            continue;
        }
        let mut saw_fake_assign = false;
        let mut valid = true;
        'blocks: for (bb, block) in body.basic_blocks.iter_enumerated() {
            if erased_blocks[bb.as_usize()] {
                continue;
            }
            for stmt in &block.statements {
                match &stmt.kind {
                    mir::StatementKind::Assign(assign) => {
                        let (dst, rv) = &**assign;
                        if mir_place_mentions_local(dst, lid) {
                            let ok = dst.local.as_usize() == lid
                                && dst.projection.is_empty()
                                && match rv {
                                    mir::Rvalue::RawPtr(
                                        mir::RawPtrKind::FakeForPtrMetadata,
                                        src,
                                    ) => {
                                        let base_idx = src.local.as_usize();
                                        base_idx != lid
                                            && src.projection.as_ref()
                                                == [mir::ProjectionElem::Deref]
                                            && match local_tys.get(base_idx) {
                                                Some(
                                                    ir::Ty::Ref { pointee: pt, .. }
                                                    | ir::Ty::RawPtr { pointee: pt, .. },
                                                ) => {
                                                    !pt.has_overflow_pair_v2()
                                                        && *lty
                                                            == ir::Ty::RawPtr {
                                                                mutability: ir::Mutability::Shared,
                                                                pointee: pt.clone(),
                                                            }
                                                }
                                                _ => false,
                                            }
                                    }
                                    _ => false,
                                };
                            if !ok {
                                valid = false;
                                break 'blocks;
                            }
                            saw_fake_assign = true;
                        } else if mir_rvalue_mentions_local(rv, lid) {
                            let ok = match rv {
                                mir::Rvalue::UnaryOp(
                                    mir::UnOp::PtrMetadata,
                                    mir::Operand::Copy(p) | mir::Operand::Move(p),
                                ) => p.local.as_usize() == lid && p.projection.is_empty(),
                                _ => false,
                            };
                            if !ok {
                                valid = false;
                                break 'blocks;
                            }
                        }
                    }
                    mir::StatementKind::StorageLive(_)
                    | mir::StatementKind::StorageDead(_)
                    | mir::StatementKind::Nop
                    | mir::StatementKind::FakeRead(_)
                    | mir::StatementKind::AscribeUserType(..)
                    | mir::StatementKind::ConstEvalCounter
                    | mir::StatementKind::Coverage(_)
                    | mir::StatementKind::BackwardIncompatibleDropHint { .. } => {}
                    mir::StatementKind::PlaceMention(p) => {
                        if mir_place_mentions_local(p, lid) {
                            valid = false;
                            break 'blocks;
                        }
                    }
                    mir::StatementKind::Intrinsic(intrinsic) => {
                        let mentions = match &**intrinsic {
                            mir::NonDivergingIntrinsic::Assume(cond) => {
                                mir_operand_mentions_local(cond, lid)
                            }
                            mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                                mir_operand_mentions_local(&cno.src, lid)
                                    || mir_operand_mentions_local(&cno.dst, lid)
                                    || mir_operand_mentions_local(&cno.count, lid)
                            }
                        };
                        if mentions {
                            valid = false;
                            break 'blocks;
                        }
                    }
                    _ => {
                        valid = false;
                        break 'blocks;
                    }
                }
            }
            if let Some(term) = &block.terminator
                && mir_terminator_mentions_local(&term.kind, lid)
            {
                valid = false;
                break 'blocks;
            }
        }
        if saw_fake_assign && valid {
            out.insert(lid);
        }
    }
    out
}
