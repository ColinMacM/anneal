// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture-time lowering and sysroot MIR verification for
//! `core::cell::Ref::map_split` and `core::cell::RefMut::map_split`.
//!
//! Under `--experimental-tree-borrows` (`AliasingMode::TreeBorrowsV3`) and
//! `-Cpanic=abort` (without a crate-local `#[panic_handler]`), both methods
//! lower to existing IR primitives (`CellGet`, `SwitchInt`, `PanicAbort`,
//! `Binary`, `CellReplace`, `Rvalue::Ref`, `Rvalue::AddressOf`,
//! `CastKind::PtrToPtr`, `AggregateStruct`, `AggregateTuple`, and a direct
//! `LocalCall`/`InstanceCall` of the static closure or crate-local `FnDef`
//! callback), matching the pinned `core` `instance_mir` step-for-step:
//!
//! - `Ref::map_split(orig, f)`: derives `&*orig` from `orig.value`
//!   (`NonNull<T>`), calls `f(&*orig) -> (a, b)`, reads `orig.borrow.borrow`
//!   (`&Cell<isize>`), aborts via `PanicAbort` if `borrow == isize::MAX`,
//!   writes `borrow + 1` via `CellReplace`, and builds `(Ref { value:
//!   NonNull::from(a), borrow: clone }, Ref { value: NonNull::from(b),
//!   borrow: orig.borrow })`.
//! - `RefMut::map_split(mut orig, f)`: reads `orig.borrow.borrow` FIRST,
//!   aborts via `PanicAbort` if `borrow == isize::MIN`, writes `borrow - 1`
//!   via `CellReplace`, clones `orig.borrow`, derives `&mut *orig` from
//!   `orig.value`, calls `f(&mut *orig) -> (a, b)`, and builds the paired
//!   `RefMut` values `(clone, orig.borrow)` with `PhantomData` markers.
//!
//! Upstream (`library/core/src/cell.rs:1776-1786, 1994-2007`, `rust-lang/rust`
//! `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).

use rustc_abi::{ExternAbi, FieldIdx};
use rustc_hir::def::DefKind;
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir,
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::def_id::DefId;
use rustc_target::spec::PanicStrategy;

use crate::{
    ctfe,
    extract::{
        RawTerminator, Result,
        calls::{admit_core_panicking_abort, core_def_path, is_nonnull_ptr_ty, sysroot_core_crate},
        closures::{
            ClosureTemps, check_static_closure_def, erase, mentions_closure, plain_closure_def,
        },
        drops::{UnwindMode, unwind_action},
        generics::{
            canonical_def_path, generic_call_instance, instance_slot, is_uninstantiated_callable,
        },
        places::local,
        rvalues::operand,
        tb_meta::is_sysroot_cell,
        types::{current_aliasing_mode, ty},
    },
    ir::{self, IntTy, IntWidth},
};

const REF_MAP_SPLIT_PATH: &str = "core::cell::Ref::<'b, T>::map_split";
const REF_MUT_MAP_SPLIT_PATH: &str = "core::cell::RefMut::<'b, T>::map_split";
const PANIC_MSG_REF_MAX: &str = "assertion failed: borrow != BorrowCounter::MAX";
const PANIC_MSG_REF_MUT_MIN: &str = "assertion failed: borrow != BorrowCounter::MIN";
const ISIZE_64_MAX_BITS: u128 = 0x7fff_ffff_ffff_ffff;
const ISIZE_64_MIN_BITS: u128 = 0x8000_0000_0000_0000;

/// Return `Some(false)` for `core::cell::Ref::map_split`, `Some(true)` for
/// `core::cell::RefMut::map_split`, or `None` for any other path.
pub(in crate::extract) fn is_cell_map_split_path(path: &str) -> Option<bool> {
    match path {
        REF_MAP_SPLIT_PATH => Some(false),
        REF_MUT_MAP_SPLIT_PATH => Some(true),
        _ => None,
    }
}

/// Whether a returning `TerminatorKind::Call` that passes a static closure
/// targets sysroot `core::cell::{Ref, RefMut}::map_split` (whose closure
/// argument is lowered directly by [`lower_cell_map_split_call`]).
///
/// Called from `extract::closures::check_closure_escapes` so that passing a
/// by-value static closure `F` into `Ref::map_split` / `RefMut::map_split` is
/// admitted while every other external closure call stays refused.
pub(in crate::extract) fn is_admitted_cell_map_split_closure_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
) -> bool {
    let mir::Operand::Constant(const_op) = func else {
        return false;
    };
    if !matches!(const_op.const_, mir::Const::Val(mir::ConstValue::ZeroSized, _)) {
        return false;
    }
    let ty::FnDef(callee_did, generic_args) = *const_op.const_.ty().kind() else {
        return false;
    };
    let Some(path) = core_def_path(tcx, callee_did) else {
        return false;
    };
    if is_cell_map_split_path(&path).is_none() || args.len() != 2 || generic_args.len() != 5 {
        return false;
    }
    // `orig` (`args[0]`) and type args `T, U, V` (`generic_args[1..4]`) may
    // not mention any closure; only `args[1]` (`f`) and `generic_args[4]` (`F`)
    // may carry the by-value static closure.
    if mentions_closure(args[0].node.ty(local_decls, tcx)) {
        return false;
    }
    for ga in generic_args.iter().take(4) {
        if ga.as_type().is_some_and(mentions_closure) {
            return false;
        }
    }
    let f_ty = args[1].node.ty(local_decls, tcx);
    if !matches!(*f_ty.kind(), ty::Closure(..)) {
        return false;
    }
    let Some(closure_def) = plain_closure_def(f_ty) else {
        return false;
    };
    if check_static_closure_def(tcx, closure_def).is_err() {
        return false;
    }
    let Some(ga_f) = generic_args[4].as_type() else {
        return false;
    };
    plain_closure_def(ga_f) == Some(closure_def)
}

fn operand_local<'tcx>(op: &mir::Operand<'tcx>) -> Option<mir::Local> {
    match op {
        mir::Operand::Copy(p) | mir::Operand::Move(p) if p.projection.is_empty() => Some(p.local),
        _ => None,
    }
}

fn is_storage_or_nop(stmt: &mir::StatementKind<'_>) -> bool {
    matches!(
        stmt,
        mir::StatementKind::Nop
            | mir::StatementKind::StorageLive(_)
            | mir::StatementKind::StorageDead(_)
    )
}

fn eval_const_str_bytes<'tcx>(tcx: TyCtxt<'tcx>, op: &mir::Operand<'tcx>) -> Option<Vec<u8>> {
    let ir::Operand::Constant {
        lit: ir::ConstLit::RodataRef { bytes, offset_bytes, slice_len: Some(len), .. },
        ..
    } = operand(tcx, TypingEnv::fully_monomorphized(), op).ok()?
    else {
        return None;
    };
    let end = offset_bytes.checked_add(len)?;
    let slice = bytes.get(offset_bytes..end)?;
    slice
        .iter()
        .map(|b| match b {
            ir::RodataByte::Init { byte } => Some(*byte),
            ir::RodataByte::Uninit => None,
        })
        .collect()
}

fn verify_panic_block<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    bb: mir::BasicBlock,
    expected_msg: &str,
    label: &str,
) -> Result<()> {
    let data = &body.basic_blocks[bb];
    if data.is_cleanup {
        return Err(format!("{label}: panic block {bb:?} is unexpectedly cleanup"));
    }
    for stmt in &data.statements {
        if !is_storage_or_nop(&stmt.kind) {
            return Err(format!("{label}: unexpected statement in panic block {bb:?}: {stmt:?}"));
        }
    }
    let Some(term) = data.terminator.as_ref() else {
        return Err(format!("{label}: panic block {bb:?} missing terminator"));
    };
    let mir::TerminatorKind::Call { func: mir::Operand::Constant(c), args, target: None, .. } =
        &term.kind
    else {
        return Err(format!(
            "{label}: panic block {bb:?} terminator is not a diverging panic call"
        ));
    };
    let ty::FnDef(did, _) = *c.const_.ty().kind() else {
        return Err(format!("{label}: panic block {bb:?} callee is not FnDef"));
    };
    if core_def_path(tcx, did).as_deref() != Some("core::panicking::panic") || args.len() != 1 {
        return Err(format!("{label}: panic block {bb:?} does not call core::panicking::panic"));
    }
    let Some(bytes) = eval_const_str_bytes(tcx, &args[0].node) else {
        return Err(format!("{label}: panic block {bb:?} message is not a readable &str constant"));
    };
    if bytes.as_slice() != expected_msg.as_bytes() {
        return Err(format!(
            "{label}: panic message {:?} disagrees with expected {expected_msg:?}",
            String::from_utf8_lossy(&bytes)
        ));
    }
    Ok(())
}

/// Verify that sysroot `core::cell::Ref::map_split` (`is_mut == false`) or
/// `core::cell::RefMut::map_split` (`is_mut == true`) has the exact non-cleanup
/// `instance_mir` control flow and operations lowered by
/// [`lower_cell_map_split_call`].
fn verify_sysroot_cell_map_split_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    is_mut: bool,
) -> Result<()> {
    let label = if is_mut { "core::cell::RefMut::map_split" } else { "core::cell::Ref::map_split" };
    if did.is_local() || Some(did.krate) != sysroot_core_crate(tcx) {
        return Err(format!("{label}: callee is outside sysroot core"));
    }
    if tcx.data_layout.pointer_size().bits() != 64 {
        return Err(format!("{label}: requires 64-bit pointer width"));
    }
    let body = tcx.instance_mir(ty::InstanceKind::Item(did));
    if body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.arg_count != 2
    {
        return Err(format!("{label}: unexpected sysroot MIR body header"));
    }

    let orig_local = mir::Local::from_u32(1);
    let f_local = mir::Local::from_u32(2);
    let ret_local = mir::RETURN_PLACE;
    let is_cell_ref_proj = |src: &mir::Place<'tcx>| {
        src.local == orig_local
            && matches!(
                src.projection.as_slice(),
                [mir::ProjectionElem::Field(f1, _), mir::ProjectionElem::Field(f2, _)]
                    if f1.as_usize() == 1 && f2.as_usize() == 0
            )
    };
    let is_orig_field = |src: &mir::Place<'tcx>, idx: usize| {
        src.local == orig_local
            && matches!(src.projection.as_slice(), [mir::ProjectionElem::Field(f, _)] if f.as_usize() == idx)
    };
    let is_unsafe_cell_raw = |rv: &mir::Rvalue<'tcx>, cell_refs: &[mir::Local]| {
        matches!(
            rv,
            mir::Rvalue::RawPtr(_, src)
                if cell_refs.contains(&src.local)
                    && matches!(
                        src.projection.as_slice(),
                        [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                            if f.as_usize() == 0
                    )
        )
    };
    let is_mut_isize_cast = |rv: &mir::Rvalue<'tcx>, raw_ucs: &[mir::Local]| {
        matches!(
            rv,
            mir::Rvalue::Cast(mir::CastKind::PtrToPtr, op, cast_ty)
                if operand_local(op).is_some_and(|l| raw_ucs.contains(&l))
                    && matches!(
                        cast_ty.kind(),
                        ty::RawPtr(inner, rustc_ast::Mutability::Mut)
                            if matches!(inner.kind(), ty::Int(ty::IntTy::Isize))
                    )
        )
    };
    let is_const_bool_assign = |rv: &mir::Rvalue<'tcx>| {
        matches!(
            rv,
            mir::Rvalue::Use(mir::Operand::Constant(c), _) if c.const_.ty().is_bool()
        )
    };

    if !is_mut {
        // 1. Entry block `bb0`: `&(*(_1.0))` and
        // `FnOnce::call_once(move _2, (ref,)) -> bb_post`.
        let bb0 = &body.basic_blocks[mir::START_BLOCK];
        if bb0.is_cleanup {
            return Err(format!("{label}: entry block is unexpectedly cleanup"));
        }
        let mut nn_locals = Vec::new();
        let mut ptr_locals = Vec::new();
        let mut ref_locals = Vec::new();
        let mut tuple_local = None;
        for stmt in &bb0.statements {
            if is_storage_or_nop(&stmt.kind) {
                continue;
            }
            let mir::StatementKind::Assign(assign) = &stmt.kind else {
                return Err(format!("{label}: unexpected bb0 statement {stmt:?}"));
            };
            let (dst, rv) = &**assign;
            if !dst.projection.is_empty() {
                return Err(format!("{label}: unexpected projected assign in bb0: {stmt:?}"));
            }
            if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv
                && is_orig_field(src, 0)
            {
                nn_locals.push(dst.local);
            } else if let mir::Rvalue::Cast(mir::CastKind::Transmute, op, cast_ty) = rv
                && operand_local(op).is_some_and(|l| nn_locals.contains(&l))
                && matches!(cast_ty.kind(), ty::RawPtr(_, rustc_ast::Mutability::Not))
            {
                ptr_locals.push(dst.local);
            } else if let mir::Rvalue::Ref(_, mir::BorrowKind::Shared, src) = rv
                && ptr_locals.contains(&src.local)
                && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
            {
                ref_locals.push(dst.local);
            } else if let mir::Rvalue::Aggregate(kind, ops) = rv
                && matches!(**kind, mir::AggregateKind::Tuple)
                && ops.len() == 1
                && operand_local(&ops[FieldIdx::from_u32(0)])
                    .is_some_and(|l| ref_locals.contains(&l))
            {
                tuple_local = Some(dst.local);
            } else {
                return Err(format!("{label}: unexpected bb0 assign {stmt:?}"));
            }
        }
        let Some(bb0_term) = bb0.terminator.as_ref() else {
            return Err(format!("{label}: bb0 missing terminator"));
        };
        let mir::TerminatorKind::Call {
            func: mir::Operand::Constant(call_c),
            args: call_args,
            destination: call_dst,
            target: Some(bb_post),
            ..
        } = &bb0_term.kind
        else {
            return Err(format!("{label}: bb0 terminator is not FnOnce::call_once call"));
        };
        let ty::FnDef(call_did, _) = *call_c.const_.ty().kind() else {
            return Err(format!("{label}: bb0 call callee is not FnDef"));
        };
        if core_def_path(tcx, call_did).as_deref() != Some("core::ops::function::FnOnce::call_once")
            || !call_dst.projection.is_empty()
            || call_args.len() != 2
            || operand_local(&call_args[0].node) != Some(f_local)
            || operand_local(&call_args[1].node) != tuple_local
            || tuple_local.is_none()
        {
            return Err(format!(
                "{label}: bb0 call_once shape disagrees with expected Ref::map_split"
            ));
        }
        let ab_local = call_dst.local;

        // 2. `bb_post`: project `(_5.0, _5.1)`, read `Cell<isize>`,
        // `SwitchInt(isize::MAX)`.
        let post_data = &body.basic_blocks[*bb_post];
        if post_data.is_cleanup {
            return Err(format!("{label}: post-call block is unexpectedly cleanup"));
        }
        let mut a_local = None;
        let mut b_local = None;
        let mut cell_refs = Vec::new();
        let mut raw_ucs = Vec::new();
        let mut raw_ptrs = Vec::new();
        let mut cur_local = None;
        for stmt in &post_data.statements {
            if is_storage_or_nop(&stmt.kind) {
                continue;
            }
            let mir::StatementKind::Assign(assign) = &stmt.kind else {
                return Err(format!("{label}: unexpected post-call statement {stmt:?}"));
            };
            let (dst, rv) = &**assign;
            if !dst.projection.is_empty() {
                return Err(format!("{label}: unexpected projected assign in post-call: {stmt:?}"));
            }
            if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv
                && src.local == ab_local
                && matches!(src.projection.as_slice(), [mir::ProjectionElem::Field(f, _)] if f.as_usize() == 0)
            {
                a_local = Some(dst.local);
            } else if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) =
                rv
                && src.local == ab_local
                && matches!(src.projection.as_slice(), [mir::ProjectionElem::Field(f, _)] if f.as_usize() == 1)
            {
                b_local = Some(dst.local);
            } else if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) =
                rv
                && is_cell_ref_proj(src)
            {
                cell_refs.push(dst.local);
            } else if is_unsafe_cell_raw(rv, &cell_refs) {
                raw_ucs.push(dst.local);
            } else if is_mut_isize_cast(rv, &raw_ucs) {
                raw_ptrs.push(dst.local);
            } else if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) =
                rv
                && raw_ptrs.contains(&src.local)
                && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
            {
                cur_local = Some(dst.local);
            } else {
                return Err(format!("{label}: unexpected post-call assign {stmt:?}"));
            }
        }
        if a_local.is_none() || b_local.is_none() || cur_local.is_none() {
            return Err(format!("{label}: post-call block missing split projection or cell load"));
        }
        let Some(post_term) = post_data.terminator.as_ref() else {
            return Err(format!("{label}: post-call block missing terminator"));
        };
        let mir::TerminatorKind::SwitchInt { discr, targets } = &post_term.kind else {
            return Err(format!("{label}: post-call terminator is not SwitchInt"));
        };
        let branches: Vec<(u128, mir::BasicBlock)> = targets.iter().collect();
        if operand_local(discr) != cur_local
            || branches.len() != 1
            || branches[0].0 != ISIZE_64_MAX_BITS
        {
            return Err(format!("{label}: post-call SwitchInt does not check BorrowCounter::MAX"));
        }
        let bb_panic = branches[0].1;
        let bb_update = targets.otherwise();
        verify_panic_block(tcx, body, bb_panic, PANIC_MSG_REF_MAX, label)?;

        // 3. `bb_update`: `Add(cur, 1)`, write back cell, build
        // `(Ref<U>, Ref<V>)`, `Return`.
        let upd_data = &body.basic_blocks[bb_update];
        if upd_data.is_cleanup {
            return Err(format!("{label}: update block is unexpectedly cleanup"));
        }
        let mut next_local = None;
        let mut wrote_back = false;
        let mut borrow_clones = Vec::new();
        let mut borrow_origs = Vec::new();
        let mut raw_a = Vec::new();
        let mut raw_b = Vec::new();
        let mut nn_a = Vec::new();
        let mut nn_b = Vec::new();
        let mut ref_a = Vec::new();
        let mut ref_b = Vec::new();
        let mut built_ret = false;
        for stmt in &upd_data.statements {
            if is_storage_or_nop(&stmt.kind) {
                continue;
            }
            let mir::StatementKind::Assign(assign) = &stmt.kind else {
                return Err(format!("{label}: unexpected update statement {stmt:?}"));
            };
            let (dst, rv) = &**assign;
            if raw_ptrs.contains(&dst.local)
                && matches!(dst.projection.as_slice(), [mir::ProjectionElem::Deref])
                && let mir::Rvalue::Use(op, _) = rv
                && operand_local(op) == next_local
                && next_local.is_some()
            {
                wrote_back = true;
                continue;
            }
            if !dst.projection.is_empty() {
                return Err(format!("{label}: unexpected projected assign in update: {stmt:?}"));
            }
            if let mir::Rvalue::BinaryOp(mir::BinOp::Add, ops) = rv
                && operand_local(&ops.0) == cur_local
                && let mir::Operand::Constant(c) = &ops.1
                && c.const_
                    .try_eval_scalar_int(tcx, TypingEnv::fully_monomorphized())
                    .is_some_and(|si| si.to_bits_unchecked() == 1)
                && matches!(c.const_.ty().kind(), ty::Int(ty::IntTy::Isize))
            {
                next_local = Some(dst.local);
            } else if is_unsafe_cell_raw(rv, &cell_refs) {
                raw_ucs.push(dst.local);
            } else if is_mut_isize_cast(rv, &raw_ucs) {
                raw_ptrs.push(dst.local);
            } else if let mir::Rvalue::Use(mir::Operand::Copy(src), _) = rv
                && is_orig_field(src, 1)
            {
                borrow_clones.push(dst.local);
            } else if let mir::Rvalue::Use(mir::Operand::Move(src), _) = rv
                && is_orig_field(src, 1)
            {
                borrow_origs.push(dst.local);
            } else if let mir::Rvalue::RawPtr(mir::RawPtrKind::Const, src) = rv
                && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
                && Some(src.local) == a_local
            {
                raw_a.push(dst.local);
            } else if let mir::Rvalue::RawPtr(mir::RawPtrKind::Const, src) = rv
                && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
                && Some(src.local) == b_local
            {
                raw_b.push(dst.local);
            } else if let mir::Rvalue::Cast(mir::CastKind::Transmute, op, cast_ty) = rv
                && is_nonnull_ptr_ty(tcx, *cast_ty)
                && operand_local(op).is_some_and(|l| raw_a.contains(&l))
            {
                nn_a.push(dst.local);
            } else if let mir::Rvalue::Cast(mir::CastKind::Transmute, op, cast_ty) = rv
                && is_nonnull_ptr_ty(tcx, *cast_ty)
                && operand_local(op).is_some_and(|l| raw_b.contains(&l))
            {
                nn_b.push(dst.local);
            } else if let mir::Rvalue::Aggregate(kind, ops) = rv
                && let mir::AggregateKind::Adt(adt_did, _, _, _, _) = **kind
                && core_def_path(tcx, adt_did).as_deref() == Some("core::cell::Ref")
                && ops.len() == 2
            {
                let f0 = operand_local(&ops[FieldIdx::from_u32(0)]);
                let f1 = operand_local(&ops[FieldIdx::from_u32(1)]);
                if f0.is_some_and(|l| nn_a.contains(&l))
                    && f1.is_some_and(|l| borrow_clones.contains(&l))
                {
                    ref_a.push(dst.local);
                } else if f0.is_some_and(|l| nn_b.contains(&l))
                    && f1.is_some_and(|l| borrow_origs.contains(&l))
                {
                    ref_b.push(dst.local);
                } else {
                    return Err(format!("{label}: unexpected Ref aggregate in update: {stmt:?}"));
                }
            } else if dst.local == ret_local
                && let mir::Rvalue::Aggregate(kind, ops) = rv
                && matches!(**kind, mir::AggregateKind::Tuple)
                && ops.len() == 2
                && operand_local(&ops[FieldIdx::from_u32(0)]).is_some_and(|l| ref_a.contains(&l))
                && operand_local(&ops[FieldIdx::from_u32(1)]).is_some_and(|l| ref_b.contains(&l))
            {
                built_ret = true;
            } else {
                return Err(format!("{label}: unexpected update assign {stmt:?}"));
            }
        }
        if !wrote_back
            || !built_ret
            || !matches!(
                upd_data.terminator.as_ref().map(|t| &t.kind),
                Some(mir::TerminatorKind::Return)
            )
        {
            return Err(format!(
                "{label}: update block did not match expected writeback and return"
            ));
        }
        return Ok(());
    }

    // `RefMut::map_split`:
    // 1. Entry block `bb0`: read `Cell<isize>`, `SwitchInt(isize::MIN)`.
    let bb0 = &body.basic_blocks[mir::START_BLOCK];
    if bb0.is_cleanup {
        return Err(format!("{label}: entry block is unexpectedly cleanup"));
    }
    let mut cell_refs = Vec::new();
    let mut raw_ucs = Vec::new();
    let mut raw_ptrs = Vec::new();
    let mut cur_local = None;
    for stmt in &bb0.statements {
        if is_storage_or_nop(&stmt.kind) {
            continue;
        }
        let mir::StatementKind::Assign(assign) = &stmt.kind else {
            return Err(format!("{label}: unexpected bb0 statement {stmt:?}"));
        };
        let (dst, rv) = &**assign;
        if !dst.projection.is_empty() {
            return Err(format!("{label}: unexpected projected assign in bb0: {stmt:?}"));
        }
        if is_const_bool_assign(rv) {
            // Drop flag initialization for `f`.
            continue;
        } else if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv
            && is_cell_ref_proj(src)
        {
            cell_refs.push(dst.local);
        } else if is_unsafe_cell_raw(rv, &cell_refs) {
            raw_ucs.push(dst.local);
        } else if is_mut_isize_cast(rv, &raw_ucs) {
            raw_ptrs.push(dst.local);
        } else if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv
            && raw_ptrs.contains(&src.local)
            && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
        {
            cur_local = Some(dst.local);
        } else {
            return Err(format!("{label}: unexpected bb0 assign {stmt:?}"));
        }
    }
    if cur_local.is_none() {
        return Err(format!("{label}: bb0 missing cell load"));
    }
    let Some(bb0_term) = bb0.terminator.as_ref() else {
        return Err(format!("{label}: bb0 missing terminator"));
    };
    let mir::TerminatorKind::SwitchInt { discr, targets } = &bb0_term.kind else {
        return Err(format!("{label}: bb0 terminator is not SwitchInt"));
    };
    let branches: Vec<(u128, mir::BasicBlock)> = targets.iter().collect();
    if operand_local(discr) != cur_local
        || branches.len() != 1
        || branches[0].0 != ISIZE_64_MIN_BITS
    {
        return Err(format!("{label}: bb0 SwitchInt does not check BorrowCounter::MIN"));
    }
    let bb_panic = branches[0].1;
    let bb_update = targets.otherwise();
    verify_panic_block(tcx, body, bb_panic, PANIC_MSG_REF_MUT_MIN, label)?;

    // 2. `bb_update`: `Sub(cur, 1)`, write back cell, clone `BorrowRefMut`,
    //    `&mut (*(_1.0))`, `FnOnce::call_once(move f, (ref_mut,)) -> bb_post`.
    let upd_data = &body.basic_blocks[bb_update];
    if upd_data.is_cleanup {
        return Err(format!("{label}: update block is unexpectedly cleanup"));
    }
    let mut next_local = None;
    let mut wrote_back = false;
    let mut borrow_clones = Vec::new();
    let mut f_copies = vec![f_local];
    let mut nn_locals = Vec::new();
    let mut ptr_locals = Vec::new();
    let mut ref_locals = Vec::new();
    let mut tuple_local = None;
    for stmt in &upd_data.statements {
        if is_storage_or_nop(&stmt.kind) {
            continue;
        }
        let mir::StatementKind::Assign(assign) = &stmt.kind else {
            return Err(format!("{label}: unexpected update statement {stmt:?}"));
        };
        let (dst, rv) = &**assign;
        if raw_ptrs.contains(&dst.local)
            && matches!(dst.projection.as_slice(), [mir::ProjectionElem::Deref])
            && let mir::Rvalue::Use(op, _) = rv
            && operand_local(op) == next_local
            && next_local.is_some()
        {
            wrote_back = true;
            continue;
        }
        if !dst.projection.is_empty() {
            return Err(format!("{label}: unexpected projected assign in update: {stmt:?}"));
        }
        if is_const_bool_assign(rv) {
            continue;
        } else if let mir::Rvalue::BinaryOp(mir::BinOp::Sub, ops) = rv
            && operand_local(&ops.0) == cur_local
            && let mir::Operand::Constant(c) = &ops.1
            && c.const_
                .try_eval_scalar_int(tcx, TypingEnv::fully_monomorphized())
                .is_some_and(|si| si.to_bits_unchecked() == 1)
            && matches!(c.const_.ty().kind(), ty::Int(ty::IntTy::Isize))
        {
            next_local = Some(dst.local);
        } else if is_unsafe_cell_raw(rv, &cell_refs) {
            raw_ucs.push(dst.local);
        } else if is_mut_isize_cast(rv, &raw_ucs) {
            raw_ptrs.push(dst.local);
        } else if let mir::Rvalue::Use(mir::Operand::Copy(src), _) = rv
            && is_orig_field(src, 1)
        {
            borrow_clones.push(dst.local);
        } else if let mir::Rvalue::Use(op, _) = rv
            && operand_local(op).is_some_and(|l| f_copies.contains(&l))
        {
            f_copies.push(dst.local);
        } else if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv
            && is_orig_field(src, 0)
        {
            nn_locals.push(dst.local);
        } else if let mir::Rvalue::Cast(mir::CastKind::Transmute, op, cast_ty) = rv
            && operand_local(op).is_some_and(|l| nn_locals.contains(&l))
            && matches!(cast_ty.kind(), ty::RawPtr(_, rustc_ast::Mutability::Mut))
        {
            ptr_locals.push(dst.local);
        } else if let mir::Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, src) = rv
            && ptr_locals.contains(&src.local)
            && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
        {
            ref_locals.push(dst.local);
        } else if let mir::Rvalue::Aggregate(kind, ops) = rv
            && matches!(**kind, mir::AggregateKind::Tuple)
            && ops.len() == 1
            && operand_local(&ops[FieldIdx::from_u32(0)]).is_some_and(|l| ref_locals.contains(&l))
        {
            tuple_local = Some(dst.local);
        } else {
            return Err(format!("{label}: unexpected update assign {stmt:?}"));
        }
    }
    if !wrote_back || borrow_clones.is_empty() || tuple_local.is_none() {
        return Err(format!("{label}: update block missing writeback, borrow clone, or arg tuple"));
    }
    let Some(upd_term) = upd_data.terminator.as_ref() else {
        return Err(format!("{label}: update block missing terminator"));
    };
    let mir::TerminatorKind::Call {
        func: mir::Operand::Constant(call_c),
        args: call_args,
        destination: call_dst,
        target: Some(bb_post),
        ..
    } = &upd_term.kind
    else {
        return Err(format!("{label}: update terminator is not FnOnce::call_once call"));
    };
    let ty::FnDef(call_did, _) = *call_c.const_.ty().kind() else {
        return Err(format!("{label}: update call callee is not FnDef"));
    };
    if core_def_path(tcx, call_did).as_deref() != Some("core::ops::function::FnOnce::call_once")
        || !call_dst.projection.is_empty()
        || call_args.len() != 2
        || !operand_local(&call_args[0].node).is_some_and(|l| f_copies.contains(&l))
        || operand_local(&call_args[1].node) != tuple_local
    {
        return Err(format!("{label}: update call_once shape disagrees with RefMut::map_split"));
    }
    let ab_local = call_dst.local;

    // 3. `bb_post`: project `(_7.0, _7.1)`, build `(RefMut<U>, RefMut<V>)`,
    // `Return`.
    let post_data = &body.basic_blocks[*bb_post];
    if post_data.is_cleanup {
        return Err(format!("{label}: post-call block is unexpectedly cleanup"));
    }
    let mut a_local = None;
    let mut b_local = None;
    let mut borrow_origs = Vec::new();
    let mut raw_a = Vec::new();
    let mut raw_b = Vec::new();
    let mut nn_a = Vec::new();
    let mut nn_b = Vec::new();
    let mut ref_a = Vec::new();
    let mut ref_b = Vec::new();
    let mut built_ret = false;
    for stmt in &post_data.statements {
        if is_storage_or_nop(&stmt.kind) {
            continue;
        }
        let mir::StatementKind::Assign(assign) = &stmt.kind else {
            return Err(format!("{label}: unexpected post-call statement {stmt:?}"));
        };
        let (dst, rv) = &**assign;
        if !dst.projection.is_empty() {
            return Err(format!("{label}: unexpected projected assign in post-call: {stmt:?}"));
        }
        if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv
            && src.local == ab_local
            && matches!(src.projection.as_slice(), [mir::ProjectionElem::Field(f, _)] if f.as_usize() == 0)
        {
            a_local = Some(dst.local);
        } else if let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) = rv
            && src.local == ab_local
            && matches!(src.projection.as_slice(), [mir::ProjectionElem::Field(f, _)] if f.as_usize() == 1)
        {
            b_local = Some(dst.local);
        } else if let mir::Rvalue::Use(op, _) = rv
            && operand_local(op).is_some_and(|l| borrow_clones.contains(&l))
        {
            borrow_clones.push(dst.local);
        } else if let mir::Rvalue::Use(mir::Operand::Move(src), _) = rv
            && is_orig_field(src, 1)
        {
            borrow_origs.push(dst.local);
        } else if let mir::Rvalue::RawPtr(mir::RawPtrKind::Mut, src) = rv
            && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
            && Some(src.local) == a_local
        {
            raw_a.push(dst.local);
        } else if let mir::Rvalue::RawPtr(mir::RawPtrKind::Mut, src) = rv
            && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
            && Some(src.local) == b_local
        {
            raw_b.push(dst.local);
        } else if let mir::Rvalue::Cast(mir::CastKind::Transmute, op, cast_ty) = rv
            && is_nonnull_ptr_ty(tcx, *cast_ty)
            && operand_local(op).is_some_and(|l| raw_a.contains(&l))
        {
            nn_a.push(dst.local);
        } else if let mir::Rvalue::Cast(mir::CastKind::Transmute, op, cast_ty) = rv
            && is_nonnull_ptr_ty(tcx, *cast_ty)
            && operand_local(op).is_some_and(|l| raw_b.contains(&l))
        {
            nn_b.push(dst.local);
        } else if let mir::Rvalue::Aggregate(kind, ops) = rv
            && let mir::AggregateKind::Adt(adt_did, _, _, _, _) = **kind
            && core_def_path(tcx, adt_did).as_deref() == Some("core::cell::RefMut")
            && ops.len() == 3
            && matches!(
                ops[FieldIdx::from_u32(2)],
                mir::Operand::Constant(ref c)
                    if matches!(c.const_, mir::Const::Val(mir::ConstValue::ZeroSized, _))
                        && matches!(c.const_.ty().kind(), ty::Adt(p, _) if p.is_phantom_data())
            )
        {
            let f0 = operand_local(&ops[FieldIdx::from_u32(0)]);
            let f1 = operand_local(&ops[FieldIdx::from_u32(1)]);
            if f0.is_some_and(|l| nn_a.contains(&l))
                && f1.is_some_and(|l| borrow_clones.contains(&l))
            {
                ref_a.push(dst.local);
            } else if f0.is_some_and(|l| nn_b.contains(&l))
                && f1.is_some_and(|l| borrow_origs.contains(&l))
            {
                ref_b.push(dst.local);
            } else {
                return Err(format!("{label}: unexpected RefMut aggregate in post-call: {stmt:?}"));
            }
        } else if dst.local == ret_local
            && let mir::Rvalue::Aggregate(kind, ops) = rv
            && matches!(**kind, mir::AggregateKind::Tuple)
            && ops.len() == 2
            && operand_local(&ops[FieldIdx::from_u32(0)]).is_some_and(|l| ref_a.contains(&l))
            && operand_local(&ops[FieldIdx::from_u32(1)]).is_some_and(|l| ref_b.contains(&l))
        {
            built_ret = true;
        } else {
            return Err(format!("{label}: unexpected post-call assign {stmt:?}"));
        }
    }
    if !built_ret
        || !matches!(
            post_data.terminator.as_ref().map(|t| &t.kind),
            Some(mir::TerminatorKind::Return)
        )
    {
        return Err(format!("{label}: post-call block did not match expected return construction"));
    }
    Ok(())
}

/// Verified field raw types extracted from sysroot `core::cell::Ref<'_, T>` or
/// `core::cell::RefMut<'_, T>`.
struct CellRefFields<'tcx> {
    non_null_raw: ty::Ty<'tcx>,
    borrow_raw: ty::Ty<'tcx>,
    cell_ref_raw: ty::Ty<'tcx>,
}

fn verify_cell_ref_adt<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    expected_pointee: ty::Ty<'tcx>,
    is_mut: bool,
    label: &str,
) -> Result<CellRefFields<'tcx>> {
    let expected_ref_path = if is_mut { "core::cell::RefMut" } else { "core::cell::Ref" };
    let expected_guard_path =
        if is_mut { "core::cell::BorrowRefMut" } else { "core::cell::BorrowRef" };
    let expected_field_count = if is_mut { 3 } else { 2 };
    let norm = erase(tcx, typing_env, raw_ty)?;
    let ty::Adt(adt, args) = *norm.kind() else {
        return Err(format!("{label}: expected `{expected_ref_path}`, got {norm:?}"));
    };
    if core_def_path(tcx, adt.did()).as_deref() != Some(expected_ref_path)
        || args.len() != 2
        || args[0].as_region().is_none()
        || args[1].as_type().map(|t| erase(tcx, typing_env, t)).transpose()?
            != Some(expected_pointee)
    {
        return Err(format!(
            "{label}: `{norm:?}` disagrees with `{expected_ref_path}<{expected_pointee:?}>`"
        ));
    }
    let variant = adt.non_enum_variant();
    if variant.fields.len() != expected_field_count {
        return Err(format!("{label}: unexpected field count on `{norm:?}`"));
    }
    let field0 = &variant.fields[FieldIdx::from_u32(0)];
    let field1 = &variant.fields[FieldIdx::from_u32(1)];
    if field0.name.as_str() != "value" || field1.name.as_str() != "borrow" {
        return Err(format!("{label}: unexpected field names on `{norm:?}`"));
    }
    let norm_field = |raw: ty::Unnormalized<'tcx, ty::Ty<'tcx>>| -> Result<ty::Ty<'tcx>> {
        tcx.try_normalize_erasing_regions(typing_env, raw)
            .map_err(|_| format!("{label}: unnormalizable field type on `{norm:?}`"))
    };
    let non_null_raw = norm_field(field0.ty(tcx, args))?;
    if !is_nonnull_ptr_ty(tcx, non_null_raw) {
        return Err(format!("{label}: `{norm:?}` field 0 is not NonNull"));
    }
    let borrow_raw = norm_field(field1.ty(tcx, args))?;
    let ty::Adt(borrow_adt, borrow_args) = *borrow_raw.kind() else {
        return Err(format!("{label}: `{norm:?}` field 1 is not `{expected_guard_path}`"));
    };
    if core_def_path(tcx, borrow_adt.did()).as_deref() != Some(expected_guard_path)
        || borrow_adt.non_enum_variant().fields.len() != 1
    {
        return Err(format!("{label}: unexpected guard struct `{borrow_raw:?}`"));
    }
    let guard_f0 = &borrow_adt.non_enum_variant().fields[FieldIdx::from_u32(0)];
    if guard_f0.name.as_str() != "borrow" {
        return Err(format!("{label}: unexpected guard field name on `{borrow_raw:?}`"));
    }
    let cell_ref_raw = norm_field(guard_f0.ty(tcx, borrow_args))?;
    if !matches!(
        *cell_ref_raw.kind(),
        ty::Ref(_, pt, rustc_ast::Mutability::Not)
            if is_sysroot_cell(tcx, pt)
                && matches!(
                    pt.kind(),
                    ty::Adt(_, cargs)
                        if cargs
                            .first()
                            .and_then(|a| a.as_type())
                            .is_some_and(|inner| matches!(inner.kind(), ty::Int(ty::IntTy::Isize)))
                )
    ) {
        return Err(format!("{label}: guard field is not `&Cell<isize>`: {cell_ref_raw:?}"));
    }
    if is_mut {
        let field2 = &variant.fields[FieldIdx::from_u32(2)];
        let marker_raw = norm_field(field2.ty(tcx, args))?;
        if field2.name.as_str() != "marker"
            || !matches!(marker_raw.kind(), ty::Adt(m_adt, _) if m_adt.is_phantom_data())
        {
            return Err(format!("{label}: unexpected RefMut marker field `{marker_raw:?}`"));
        }
    }
    Ok(CellRefFields { non_null_raw, borrow_raw, cell_ref_raw })
}

enum MapSplitCallback<'tcx> {
    ClosureDirect {
        callee: rustc_span::def_id::LocalDefId,
        f_ir: ir::Ty,
        f_raw: ty::Ty<'tcx>,
    },
    ClosureBorrow {
        callee: rustc_span::def_id::LocalDefId,
        mutability: ir::Mutability,
        f_ir: ir::Ty,
        f_raw: ty::Ty<'tcx>,
        body_env_ir: ir::Ty,
        body_env_raw: ty::Ty<'tcx>,
    },
    LocalFn(rustc_span::def_id::LocalDefId),
    InstanceFn(ty::Instance<'tcx>),
}

fn resolve_map_split_callback<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    f_ty: ty::Ty<'tcx>,
    val_ref_raw: ty::Ty<'tcx>,
    ab_raw: ty::Ty<'tcx>,
    label: &str,
) -> Result<MapSplitCallback<'tcx>> {
    let f_norm = erase(tcx, typing_env, f_ty)?;
    if f_norm.has_non_region_param() || f_norm.has_non_region_infer() || f_norm.references_error() {
        return Err(format!("{label}: generic callback `{f_norm:?}` is unsupported"));
    }
    match *f_norm.kind() {
        ty::Closure(closure_def, closure_args) => {
            let local_def = check_static_closure_def(tcx, closure_def)?;
            let cpath = canonical_def_path(tcx, closure_def);
            let Some(closure_kind) = closure_args.as_closure().kind_ty().to_opt_closure_kind()
            else {
                return Err(format!("{label}: closure `{cpath}` has no inferred kind"));
            };
            let Some(fn_once_trait) = tcx.lang_items().fn_once_trait() else {
                return Err(format!("{label}: missing FnOnce lang item"));
            };
            let call_once_did = tcx
                .associated_item_def_ids(fn_once_trait)
                .iter()
                .copied()
                .find(|&id| tcx.item_name(id).as_str() == "call_once")
                .ok_or_else(|| format!("{label}: missing FnOnce::call_once item"))?;
            let tupled_in = ty::Ty::new_tup(tcx, &[val_ref_raw]);
            let call_once_args = tcx.mk_args(&[f_norm.into(), tupled_in.into()]);
            match (
                closure_kind,
                ty::Instance::try_resolve(tcx, typing_env, call_once_did, call_once_args),
            ) {
                (
                    ty::ClosureKind::FnOnce,
                    Ok(Some(ty::Instance {
                        def: ty::InstanceKind::Item(resolved),
                        args: resolved_args,
                    })),
                ) if resolved == closure_def
                    && erase(
                        tcx,
                        typing_env,
                        ty::Ty::new_closure(tcx, resolved, resolved_args),
                    )? == f_norm => {}
                (
                    ty::ClosureKind::Fn | ty::ClosureKind::FnMut,
                    Ok(Some(ty::Instance {
                        def: ty::InstanceKind::ClosureOnceShim { call_once, track_caller },
                        args: resolved_args,
                    })),
                ) => {
                    if call_once != call_once_did || track_caller {
                        return Err(format!(
                            "{label}: unsupported ClosureOnceShim for `{cpath}` \
                             (track_caller={track_caller})"
                        ));
                    }
                    if f_norm.needs_drop(tcx, typing_env) {
                        return Err(format!(
                            "{label}: ClosureOnceShim for `{cpath}` with drop glue is unsupported"
                        ));
                    }
                    if resolved_args.len() != 2
                        || erase(tcx, typing_env, resolved_args.type_at(0))? != f_norm
                        || erase(tcx, typing_env, resolved_args.type_at(1))?
                            != erase(tcx, typing_env, tupled_in)?
                    {
                        return Err(format!(
                            "{label}: ClosureOnceShim arguments for `{cpath}` disagree with call"
                        ));
                    }
                }
                (_, other) => {
                    return Err(format!(
                        "{label}: FnOnce::call_once for closure `{cpath}` resolved unexpectedly: \
                         {other:?}"
                    ));
                }
            }
            let sig = tcx.instantiate_bound_regions_with_erased(closure_args.as_closure().sig());
            if sig.abi() != ExternAbi::RustCall || sig.c_variadic() || sig.safety().is_unsafe() {
                return Err(format!("{label}: closure `{cpath}` has unexpected signature {sig:?}"));
            }
            let [sig_tupled] = sig.inputs() else {
                return Err(format!("{label}: closure `{cpath}` inputs are not tupled: {sig:?}"));
            };
            if erase(tcx, typing_env, *sig_tupled)? != erase(tcx, typing_env, tupled_in)?
                || erase(tcx, typing_env, sig.output())? != erase(tcx, typing_env, ab_raw)?
            {
                return Err(format!(
                    "{label}: closure `{cpath}` signature {sig:?} disagrees with expected \
                     ({val_ref_raw:?}) -> {ab_raw:?}"
                ));
            }
            let f_ir = ty(tcx, f_norm)?;
            match closure_kind {
                ty::ClosureKind::FnOnce => {
                    Ok(MapSplitCallback::ClosureDirect { callee: local_def, f_ir, f_raw: f_norm })
                }
                ty::ClosureKind::Fn | ty::ClosureKind::FnMut => {
                    let readonly_fn_mut = closure_kind == ty::ClosureKind::FnMut
                        && f_ir.is_shared_ref_struct_or_enum()
                        && current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3
                        && super::super::closures::closure_fn_mut_body_is_readonly(
                            tcx, local_def,
                        )?;
                    let (effective_kind, mutability) =
                        if closure_kind == ty::ClosureKind::Fn || readonly_fn_mut {
                            (ty::ClosureKind::Fn, ir::Mutability::Shared)
                        } else {
                            (ty::ClosureKind::FnMut, ir::Mutability::Mut)
                        };
                    let body_env_raw =
                        tcx.closure_env_ty(f_norm, effective_kind, tcx.lifetimes.re_erased);
                    let body_env_ir = ty(tcx, body_env_raw)?;
                    if !body_env_ir.is_supported_v2_local() {
                        return Err(format!(
                            "{label}: closure `{cpath}` shim environment type {body_env_ir:?} \
                             is unsupported"
                        ));
                    }
                    Ok(MapSplitCallback::ClosureBorrow {
                        callee: local_def,
                        mutability,
                        f_ir,
                        f_raw: f_norm,
                        body_env_ir,
                        body_env_raw,
                    })
                }
            }
        }
        ty::FnDef(fn_did, fn_args) => {
            let fpath = canonical_def_path(tcx, fn_did);
            let Some(local_fn) = fn_did.as_local() else {
                return Err(format!("{label}: external callback `{fpath}` is unsupported"));
            };
            if !matches!(tcx.def_kind(fn_did), DefKind::Fn | DefKind::AssocFn) {
                return Err(format!("{label}: callback `{fpath}` is not a function"));
            }
            if ctfe::def_requires_caller_location(tcx, fn_did)
                || tcx.codegen_fn_attrs(fn_did).flags.contains(CodegenFnAttrFlags::TRACK_CALLER)
            {
                return Err(format!("{label}: #[track_caller] callback `{fpath}` is unsupported"));
            }
            let bound_sig = tcx.fn_sig(fn_did).instantiate(tcx, fn_args);
            let norm_sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| format!("{label}: unnormalizable signature on `{fpath}`"))?;
            let sig = tcx.instantiate_bound_regions_with_erased(norm_sig);
            if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.safety().is_unsafe() {
                return Err(format!(
                    "{label}: unsafe, variadic, or non-Rust ABI callback `{fpath}` is unsupported"
                ));
            }
            if sig.inputs().len() != 1
                || erase(tcx, typing_env, sig.inputs()[0])? != erase(tcx, typing_env, val_ref_raw)?
                || erase(tcx, typing_env, sig.output())? != erase(tcx, typing_env, ab_raw)?
            {
                return Err(format!(
                    "{label}: callback `{fpath}` signature {sig:?} disagrees with expected \
                     ({val_ref_raw:?}) -> {ab_raw:?}"
                ));
            }
            if !is_uninstantiated_callable(tcx, fn_did) {
                let inst = generic_call_instance(tcx, fn_did, fn_args, &fpath)?;
                Ok(MapSplitCallback::InstanceFn(inst))
            } else {
                Ok(MapSplitCallback::LocalFn(local_fn))
            }
        }
        _ => Err(format!(
            "{label}: callback type `{f_norm:?}` is unsupported (only static closures and \
             crate-local function items are supported)"
        )),
    }
}

fn build_panic_str_operand(msg: &str) -> ir::Operand {
    ir::Operand::Constant {
        ty: ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee: Box::new(ir::Ty::Str) },
        lit: ir::ConstLit::RodataRef {
            bytes: msg.as_bytes().iter().map(|&byte| ir::RodataByte::Init { byte }).collect(),
            align_log2: 0,
            offset_bytes: 0,
            slice_len: Some(msg.len()),
        },
    }
}

/// Lower a returning call to authenticated sysroot `core::cell::Ref::map_split`
/// or `core::cell::RefMut::map_split`, or return `Ok(None)` for any other
/// callee.
#[allow(clippy::too_many_arguments)]
pub(in crate::extract) fn lower_cell_map_split_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
    destination: mir::Place<'tcx>,
    target_bb: u32,
    unwind: mir::UnwindAction,
    unwind_mode: UnwindMode<'_>,
    instances: &mut Vec<ty::Instance<'tcx>>,
    temps: &mut ClosureTemps<'tcx>,
) -> Result<Option<RawTerminator>> {
    let Some(path) = core_def_path(tcx, callee_did) else {
        return Ok(None);
    };
    let Some(is_mut) = is_cell_map_split_path(&path) else {
        return Ok(None);
    };
    let label = if is_mut { "core::cell::RefMut::map_split" } else { "core::cell::Ref::map_split" };
    if current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3 {
        return Err(format!(
            "{label} requires experimental Profile v3 Tree Borrows (--experimental-tree-borrows)"
        ));
    }
    if tcx.sess.panic_strategy() != PanicStrategy::Abort || !admit_core_panicking_abort(tcx) {
        return Err(format!(
            "{label} requires -Cpanic=abort without a crate-local #[panic_handler]"
        ));
    }
    verify_sysroot_cell_map_split_mir(tcx, callee_did, is_mut)?;
    let unwind_ir = unwind_action(unwind, "call", unwind_mode)?;
    let dst_local = local(&destination)?;
    if generic_args.len() != 5 || args.len() != 2 {
        return Err(format!("{label}: unexpected generic or value argument count"));
    }
    let Some(t_raw) = generic_args[1].as_type() else {
        return Err(format!("{label}: missing T type argument"));
    };
    let Some(u_raw) = generic_args[2].as_type() else {
        return Err(format!("{label}: missing U type argument"));
    };
    let Some(v_raw) = generic_args[3].as_type() else {
        return Err(format!("{label}: missing V type argument"));
    };
    let Some(f_raw) = generic_args[4].as_type() else {
        return Err(format!("{label}: missing F type argument"));
    };
    let t_ty = erase(tcx, typing_env, t_raw)?;
    let u_ty = erase(tcx, typing_env, u_raw)?;
    let v_ty = erase(tcx, typing_env, v_raw)?;
    let f_ty = erase(tcx, typing_env, f_raw)?;
    for checked in [t_ty, u_ty, v_ty, f_ty] {
        if checked.has_non_region_param()
            || checked.has_non_region_infer()
            || checked.references_error()
        {
            return Err(format!("{label}: uninstantiated or erroneous type {checked:?}"));
        }
    }

    let orig_raw_ty = erase(tcx, typing_env, args[0].node.ty(body, tcx))?;
    let f_arg_raw_ty = erase(tcx, typing_env, args[1].node.ty(body, tcx))?;
    if f_arg_raw_ty != f_ty {
        return Err(format!(
            "{label}: callback operand type {f_arg_raw_ty:?} disagrees with generic F {f_ty:?}"
        ));
    }
    let orig_fields = verify_cell_ref_adt(tcx, typing_env, orig_raw_ty, t_ty, is_mut, label)?;

    let dst_raw_ty = erase(tcx, typing_env, body.local_decls[destination.local].ty)?;
    let ty::Tuple(dst_elems) = *dst_raw_ty.kind() else {
        return Err(format!("{label}: destination type {dst_raw_ty:?} is not a 2-tuple"));
    };
    if dst_elems.len() != 2 {
        return Err(format!("{label}: destination tuple {dst_raw_ty:?} must have 2 elements"));
    }
    let ref_u_raw = erase(tcx, typing_env, dst_elems[0])?;
    let ref_v_raw = erase(tcx, typing_env, dst_elems[1])?;
    let u_fields = verify_cell_ref_adt(tcx, typing_env, ref_u_raw, u_ty, is_mut, label)?;
    let v_fields = verify_cell_ref_adt(tcx, typing_env, ref_v_raw, v_ty, is_mut, label)?;

    let ref_mutability =
        if is_mut { rustc_ast::Mutability::Mut } else { rustc_ast::Mutability::Not };
    let ir_mutability = if is_mut { ir::Mutability::Mut } else { ir::Mutability::Shared };
    let val_ref_raw = ty::Ty::new_ref(tcx, tcx.lifetimes.re_erased, t_ty, ref_mutability);
    let a_ref_raw = ty::Ty::new_ref(tcx, tcx.lifetimes.re_erased, u_ty, ref_mutability);
    let b_ref_raw = ty::Ty::new_ref(tcx, tcx.lifetimes.re_erased, v_ty, ref_mutability);
    let ab_raw = ty::Ty::new_tup(tcx, &[a_ref_raw, b_ref_raw]);

    let callback = resolve_map_split_callback(tcx, typing_env, f_ty, val_ref_raw, ab_raw, label)?;

    let orig_ir = ty(tcx, orig_raw_ty)?;
    let val_ptr_ir = ty(tcx, orig_fields.non_null_raw)?;
    let val_ref_ir = ty(tcx, val_ref_raw)?;
    let borrow_ir = ty(tcx, orig_fields.borrow_raw)?;
    let cell_ref_ir = ty(tcx, orig_fields.cell_ref_raw)?;
    let a_ref_ir = ty(tcx, a_ref_raw)?;
    let b_ref_ir = ty(tcx, b_ref_raw)?;
    let ab_ir = ty(tcx, ab_raw)?;
    let a_nn_ir = ty(tcx, u_fields.non_null_raw)?;
    let b_nn_ir = ty(tcx, v_fields.non_null_raw)?;
    let ref_u_ir = ty(tcx, ref_u_raw)?;
    let ref_v_ir = ty(tcx, ref_v_raw)?;
    let isize_ty = ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: true });

    let orig_arg_ir = operand(tcx, typing_env, &args[0].node)?;
    let f_arg_ir = operand(tcx, typing_env, &args[1].node)?;

    // Allocate temporaries (passing `raw_ty` for every reference/struct/tuple
    // local so `tb_meta` extracts exact Tree Borrows local and struct-field
    // freeze facts).
    let orig_local = temps.push_uninit_with_raw(orig_ir, Some(orig_raw_ty))?;
    let val_ptr_local =
        temps.push_uninit_with_raw(val_ptr_ir.clone(), Some(orig_fields.non_null_raw))?;
    let val_ref_local = temps.push_uninit_with_raw(val_ref_ir, Some(val_ref_raw))?;
    let ab_local = temps.push_uninit_with_raw(ab_ir, Some(ab_raw))?;
    let cell_ref_local =
        temps.push_uninit_with_raw(cell_ref_ir.clone(), Some(orig_fields.cell_ref_raw))?;
    let cur_local = temps.push_uninit(isize_ty.clone())?;
    let next_local = temps.push_uninit(isize_ty.clone())?;
    let old_local = temps.push_uninit(isize_ty.clone())?;
    let never_local = temps.push_uninit(ir::Ty::Never)?;
    let borrow_clone_local =
        temps.push_uninit_with_raw(borrow_ir.clone(), Some(orig_fields.borrow_raw))?;
    let orig_borrow_local =
        temps.push_uninit_with_raw(borrow_ir.clone(), Some(orig_fields.borrow_raw))?;
    let a_local = temps.push_uninit_with_raw(a_ref_ir.clone(), Some(a_ref_raw))?;
    let b_local = temps.push_uninit_with_raw(b_ref_ir.clone(), Some(b_ref_raw))?;
    let a_nn_local = temps.push_uninit_with_raw(a_nn_ir.clone(), Some(u_fields.non_null_raw))?;
    let b_nn_local = temps.push_uninit_with_raw(b_nn_ir.clone(), Some(v_fields.non_null_raw))?;
    let ref_a_local = temps.push_uninit_with_raw(ref_u_ir.clone(), Some(ref_u_raw))?;
    let ref_b_local = temps.push_uninit_with_raw(ref_v_ir.clone(), Some(ref_v_raw))?;

    let (a_const_local, b_const_local) = if !is_mut {
        let a_const_ir = ir::Ty::RawPtr {
            mutability: ir::Mutability::Shared,
            pointee: Box::new(match &a_nn_ir {
                ir::Ty::RawPtr { pointee, .. } => (**pointee).clone(),
                other => {
                    return Err(format!("{label}: NonNull<U> did not lower to RawPtr: {other:?}"));
                }
            }),
        };
        let b_const_ir = ir::Ty::RawPtr {
            mutability: ir::Mutability::Shared,
            pointee: Box::new(match &b_nn_ir {
                ir::Ty::RawPtr { pointee, .. } => (**pointee).clone(),
                other => {
                    return Err(format!("{label}: NonNull<V> did not lower to RawPtr: {other:?}"));
                }
            }),
        };
        (Some(temps.push_uninit(a_const_ir)?), Some(temps.push_uninit(b_const_ir)?))
    } else {
        (None, None)
    };

    // Prepare callback prelude statements (storing `f` in `orig`'s block so `f`
    // is moved at call entry regardless of `Ref` vs `RefMut` ordering) and the
    // callback terminator builder.
    let mut entry_prelude = vec![ir::Statement::Assign {
        local: orig_local,
        value: ir::Rvalue::Use { operand: orig_arg_ir, with_retag: false },
    }];
    let (cb_borrow_stmt, cb_term_builder): (
        Option<ir::Statement>,
        Box<dyn FnOnce(u32, &mut Vec<ty::Instance<'tcx>>) -> RawTerminator>,
    ) = match callback {
        MapSplitCallback::ClosureDirect { callee, f_ir, f_raw } => {
            let f_local = temps.push_uninit_with_raw(f_ir, Some(f_raw))?;
            entry_prelude.push(ir::Statement::Assign {
                local: f_local,
                value: ir::Rvalue::Use { operand: f_arg_ir, with_retag: false },
            });
            (
                None,
                Box::new(move |after_bb, _instances| RawTerminator::LocalCall {
                    callee,
                    args: vec![
                        ir::Operand::Move { local: f_local },
                        ir::Operand::Move { local: val_ref_local },
                    ],
                    dst: ab_local,
                    target: Some(after_bb),
                    unwind: unwind_ir,
                }),
            )
        }
        MapSplitCallback::ClosureBorrow {
            callee,
            mutability,
            f_ir,
            f_raw,
            body_env_ir,
            body_env_raw,
        } => {
            let f_local = temps.push_uninit_with_raw(f_ir, Some(f_raw))?;
            let f_ref_local = temps.push_uninit_with_raw(body_env_ir, Some(body_env_raw))?;
            entry_prelude.push(ir::Statement::Assign {
                local: f_local,
                value: ir::Rvalue::Use { operand: f_arg_ir, with_retag: false },
            });
            let borrow_stmt = ir::Statement::Assign {
                local: f_ref_local,
                value: ir::Rvalue::Ref {
                    mutability,
                    place: ir::Place { local: f_local, projection: Vec::new() },
                },
            };
            (
                Some(borrow_stmt),
                Box::new(move |after_bb, _instances| RawTerminator::LocalCall {
                    callee,
                    args: vec![
                        ir::Operand::Move { local: f_ref_local },
                        ir::Operand::Move { local: val_ref_local },
                    ],
                    dst: ab_local,
                    target: Some(after_bb),
                    unwind: unwind_ir,
                }),
            )
        }
        MapSplitCallback::LocalFn(callee) => (
            None,
            Box::new(move |after_bb, _instances| RawTerminator::LocalCall {
                callee,
                args: vec![ir::Operand::Move { local: val_ref_local }],
                dst: ab_local,
                target: Some(after_bb),
                unwind: unwind_ir,
            }),
        ),
        MapSplitCallback::InstanceFn(inst) => (
            None,
            Box::new(move |after_bb, instances| RawTerminator::InstanceCall {
                slot: instance_slot(instances, inst),
                args: vec![ir::Operand::Move { local: val_ref_local }],
                dst: ab_local,
                target: Some(after_bb),
                unwind: unwind_ir,
            }),
        ),
    };

    // Common helper statement builders.
    let read_cell_ref_stmt = || ir::Statement::Assign {
        local: cell_ref_local,
        value: ir::Rvalue::Use {
            operand: ir::Operand::CopyPlace {
                place: ir::Place {
                    local: orig_local,
                    projection: vec![
                        ir::PlaceElem::Field { index: 1, ty: borrow_ir.clone() },
                        ir::PlaceElem::Field { index: 0, ty: cell_ref_ir.clone() },
                    ],
                },
            },
            with_retag: false,
        },
    };
    let derive_val_ref_stmts = || {
        vec![
            ir::Statement::Assign {
                local: val_ptr_local,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::CopyPlace {
                        place: ir::Place {
                            local: orig_local,
                            projection: vec![ir::PlaceElem::Field {
                                index: 0,
                                ty: val_ptr_ir.clone(),
                            }],
                        },
                    },
                    with_retag: false,
                },
            },
            ir::Statement::Assign {
                local: val_ref_local,
                value: ir::Rvalue::Ref {
                    mutability: ir_mutability,
                    place: ir::Place {
                        local: val_ptr_local,
                        projection: vec![ir::PlaceElem::Deref],
                    },
                },
            },
        ]
    };
    let build_ret_stmts = |include_borrow_clone: bool| {
        let mut stmts = Vec::new();
        if include_borrow_clone {
            stmts.push(ir::Statement::Assign {
                local: borrow_clone_local,
                value: ir::Rvalue::AggregateStruct {
                    ty: borrow_ir.clone(),
                    fields: vec![ir::Operand::Copy { local: cell_ref_local }],
                },
            });
        }
        stmts.push(ir::Statement::Assign {
            local: a_local,
            value: ir::Rvalue::Use {
                operand: ir::Operand::MovePlace {
                    place: ir::Place {
                        local: ab_local,
                        projection: vec![ir::PlaceElem::Field { index: 0, ty: a_ref_ir.clone() }],
                    },
                },
                with_retag: false,
            },
        });
        stmts.push(ir::Statement::Assign {
            local: b_local,
            value: ir::Rvalue::Use {
                operand: ir::Operand::MovePlace {
                    place: ir::Place {
                        local: ab_local,
                        projection: vec![ir::PlaceElem::Field { index: 1, ty: b_ref_ir.clone() }],
                    },
                },
                with_retag: false,
            },
        });
        if is_mut {
            stmts.push(ir::Statement::Assign {
                local: a_nn_local,
                value: ir::Rvalue::AddressOf {
                    mutability: ir::Mutability::Mut,
                    place: ir::Place { local: a_local, projection: vec![ir::PlaceElem::Deref] },
                },
            });
            stmts.push(ir::Statement::Assign {
                local: b_nn_local,
                value: ir::Rvalue::AddressOf {
                    mutability: ir::Mutability::Mut,
                    place: ir::Place { local: b_local, projection: vec![ir::PlaceElem::Deref] },
                },
            });
        } else {
            let ac = a_const_local.expect("Ref::map_split a_const_local");
            let bc = b_const_local.expect("Ref::map_split b_const_local");
            stmts.push(ir::Statement::Assign {
                local: ac,
                value: ir::Rvalue::AddressOf {
                    mutability: ir::Mutability::Shared,
                    place: ir::Place { local: a_local, projection: vec![ir::PlaceElem::Deref] },
                },
            });
            stmts.push(ir::Statement::Assign {
                local: a_nn_local,
                value: ir::Rvalue::Cast {
                    cast_kind: ir::CastKind::PtrToPtr,
                    operand: ir::Operand::Move { local: ac },
                    ty: a_nn_ir.clone(),
                },
            });
            stmts.push(ir::Statement::Assign {
                local: bc,
                value: ir::Rvalue::AddressOf {
                    mutability: ir::Mutability::Shared,
                    place: ir::Place { local: b_local, projection: vec![ir::PlaceElem::Deref] },
                },
            });
            stmts.push(ir::Statement::Assign {
                local: b_nn_local,
                value: ir::Rvalue::Cast {
                    cast_kind: ir::CastKind::PtrToPtr,
                    operand: ir::Operand::Move { local: bc },
                    ty: b_nn_ir.clone(),
                },
            });
        }
        stmts.push(ir::Statement::Assign {
            local: orig_borrow_local,
            value: ir::Rvalue::Use {
                operand: ir::Operand::CopyPlace {
                    place: ir::Place {
                        local: orig_local,
                        projection: vec![ir::PlaceElem::Field { index: 1, ty: borrow_ir.clone() }],
                    },
                },
                with_retag: false,
            },
        });
        let unit_const =
            || ir::Operand::Constant { ty: ir::Ty::Unit, lit: ir::ConstLit::ZeroSized };
        let mut fields_a = vec![
            ir::Operand::Move { local: a_nn_local },
            ir::Operand::Move { local: borrow_clone_local },
        ];
        let mut fields_b = vec![
            ir::Operand::Move { local: b_nn_local },
            ir::Operand::Move { local: orig_borrow_local },
        ];
        if is_mut {
            fields_a.push(unit_const());
            fields_b.push(unit_const());
        }
        stmts.push(ir::Statement::Assign {
            local: ref_a_local,
            value: ir::Rvalue::AggregateStruct { ty: ref_u_ir.clone(), fields: fields_a },
        });
        stmts.push(ir::Statement::Assign {
            local: ref_b_local,
            value: ir::Rvalue::AggregateStruct { ty: ref_v_ir.clone(), fields: fields_b },
        });
        stmts.push(ir::Statement::Assign {
            local: dst_local,
            value: ir::Rvalue::AggregateTuple {
                fields: vec![
                    ir::Operand::Move { local: ref_a_local },
                    ir::Operand::Move { local: ref_b_local },
                ],
            },
        });
        stmts
    };

    let panic_msg = if is_mut { PANIC_MSG_REF_MUT_MIN } else { PANIC_MSG_REF_MAX };
    // Stage the `&str` constant in a local so `tbCoreRecvFacts` resolves its
    // receiver facts (`isFreeze = true`) even when `tmeta.localFacts` is
    // non-empty for `&Cell<isize>` locals in the same body.
    let panic_str_local = temps.push_uninit(ir::Ty::Ref {
        mutability: ir::Mutability::Shared,
        pointee: Box::new(ir::Ty::Str),
    })?;
    let bb_panic = temps.push_block(
        vec![ir::Statement::Assign {
            local: panic_str_local,
            value: ir::Rvalue::Use {
                operand: build_panic_str_operand(panic_msg),
                with_retag: false,
            },
        }],
        RawTerminator::Resolved(ir::Terminator::CoreCall {
            op: ir::CoreCallOp::PanicAbort,
            args: vec![ir::Operand::Move { local: panic_str_local }],
            dst: ir::Place { local: never_local, projection: Vec::new() },
            target: None,
            unwind: ir::UnwindAction::Unreachable,
        }),
    )?;

    if !is_mut {
        // `Ref::map_split`:
        // entry -> call f(&*orig) -> bb_get -> bb_check ->
        //   (panic | bb_inc -> bb_ret -> target_bb)
        let bb_get = temps.reserve_block()?;
        let bb_check = temps.reserve_block()?;
        let bb_inc = temps.reserve_block()?;
        let bb_ret = temps.reserve_block()?;

        temps.set_block(
            bb_get,
            vec![read_cell_ref_stmt()],
            RawTerminator::Resolved(ir::Terminator::CoreCall {
                op: ir::CoreCallOp::CellGet { inner: isize_ty.clone() },
                args: vec![ir::Operand::Copy { local: cell_ref_local }],
                dst: ir::Place { local: cur_local, projection: Vec::new() },
                target: Some(bb_check),
                unwind: unwind_ir,
            }),
        );
        temps.set_block(
            bb_check,
            Vec::new(),
            RawTerminator::Resolved(ir::Terminator::SwitchInt {
                operand: ir::Operand::Copy { local: cur_local },
                targets: vec![(ISIZE_64_MAX_BITS, bb_panic)],
                otherwise: bb_inc,
            }),
        );
        temps.set_block(
            bb_inc,
            vec![ir::Statement::Assign {
                local: next_local,
                value: ir::Rvalue::Binary {
                    op: ir::BinOp::Add,
                    left: ir::Operand::Copy { local: cur_local },
                    right: ir::Operand::Constant {
                        ty: isize_ty.clone(),
                        lit: ir::ConstLit::Scalar { bits: 1 },
                    },
                },
            }],
            RawTerminator::Resolved(ir::Terminator::CoreCall {
                op: ir::CoreCallOp::CellReplace { inner: isize_ty },
                args: vec![
                    ir::Operand::Copy { local: cell_ref_local },
                    ir::Operand::Move { local: next_local },
                ],
                dst: ir::Place { local: old_local, projection: Vec::new() },
                target: Some(bb_ret),
                unwind: unwind_ir,
            }),
        );
        temps.set_block(
            bb_ret,
            build_ret_stmts(true),
            RawTerminator::Resolved(ir::Terminator::Goto { block: target_bb }),
        );

        entry_prelude.extend(derive_val_ref_stmts());
        if let Some(s) = cb_borrow_stmt {
            entry_prelude.push(s);
        }
        temps.push_prelude_stmts(entry_prelude);
        Ok(Some(cb_term_builder(bb_get, instances)))
    } else {
        // `RefMut::map_split`:
        // entry (CellGet) -> bb_check ->
        //   (panic | bb_dec (CellReplace) -> bb_call_f -> bb_ret -> target_bb)
        let bb_check = temps.reserve_block()?;
        let bb_dec = temps.reserve_block()?;
        let bb_call_f = temps.reserve_block()?;
        let bb_ret = temps.reserve_block()?;

        temps.set_block(
            bb_check,
            Vec::new(),
            RawTerminator::Resolved(ir::Terminator::SwitchInt {
                operand: ir::Operand::Copy { local: cur_local },
                targets: vec![(ISIZE_64_MIN_BITS, bb_panic)],
                otherwise: bb_dec,
            }),
        );
        temps.set_block(
            bb_dec,
            vec![ir::Statement::Assign {
                local: next_local,
                value: ir::Rvalue::Binary {
                    op: ir::BinOp::Sub,
                    left: ir::Operand::Copy { local: cur_local },
                    right: ir::Operand::Constant {
                        ty: isize_ty.clone(),
                        lit: ir::ConstLit::Scalar { bits: 1 },
                    },
                },
            }],
            RawTerminator::Resolved(ir::Terminator::CoreCall {
                op: ir::CoreCallOp::CellReplace { inner: isize_ty.clone() },
                args: vec![
                    ir::Operand::Copy { local: cell_ref_local },
                    ir::Operand::Move { local: next_local },
                ],
                dst: ir::Place { local: old_local, projection: Vec::new() },
                target: Some(bb_call_f),
                unwind: unwind_ir,
            }),
        );
        let mut call_f_stmts = vec![ir::Statement::Assign {
            local: borrow_clone_local,
            value: ir::Rvalue::AggregateStruct {
                ty: borrow_ir.clone(),
                fields: vec![ir::Operand::Copy { local: cell_ref_local }],
            },
        }];
        call_f_stmts.extend(derive_val_ref_stmts());
        if let Some(s) = cb_borrow_stmt {
            call_f_stmts.push(s);
        }
        temps.set_block(bb_call_f, call_f_stmts, cb_term_builder(bb_ret, instances));
        temps.set_block(
            bb_ret,
            build_ret_stmts(false),
            RawTerminator::Resolved(ir::Terminator::Goto { block: target_bb }),
        );

        entry_prelude.push(read_cell_ref_stmt());
        temps.push_prelude_stmts(entry_prelude);
        Ok(Some(RawTerminator::Resolved(ir::Terminator::CoreCall {
            op: ir::CoreCallOp::CellGet { inner: isize_ty },
            args: vec![ir::Operand::Copy { local: cell_ref_local }],
            dst: ir::Place { local: cur_local, projection: Vec::new() },
            target: Some(bb_check),
            unwind: unwind_ir,
        })))
    }
}
