// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture-time lowering of static, non-escaping closures to existing IR.
//!
//! A closure expression has a unique, unnameable type whose value holds only
//! its captured variables (upvars), and calling it runs the one body that
//! the closure's definition owns. When every call of a closure resolves at
//! compile time to that body, and the closure value stays within the body
//! that builds it or monomorphized crate-local generic callees, the closure
//! needs no new IR:
//!
//! - its type lowers to a synthetic struct of its upvar types, with
//!   `rustc`'s verified layout ([`closure_ty`]), admitting owned-data upvars
//!   for all closure kinds and 1-level borrowed-reference / raw-pointer
//!   upvars for `FnOnce` closures;
//! - building it lowers to a struct aggregate of the upvar operands
//!   ([`closure_aggregate`]);
//! - each `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once` call whose
//!   `Self` type is the closure lowers to a direct call of the closure body
//!   (including cross-trait `Fn`-via-`FnMut` reborrows and drop-free
//!   `ClosureOnceShim` adapters), with the tupled argument untupled exactly
//!   as `rustc` and Miri do for the `rust-call` ABI ([`closure_call`]);
//! - the closure body is captured as an ordinary callee whose signature is
//!   the untupled one ([`closure_body_signature`]).
//!
//! Every other closure use fails closed ([`check_closure_escapes`]).

use std::collections::{BTreeMap, BTreeSet, HashSet};

use rustc_abi::{ExternAbi, FieldIdx, FieldsShape, Variants};
use rustc_hir::def::{CtorKind, CtorOf, DefKind};
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir,
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::def_id::{DefId, LocalDefId};

use super::{
    RawTerminator, Result,
    calls::local_trait_impl_callee,
    drops::{UnwindMode, unwind_action},
    generics::{
        LocalCallTarget, generic_call_instance, instance_slot, is_uninstantiated_callable,
        item_identity,
    },
    places::{
        local, mir_operand_mentions_local, mir_place_mentions_local, mir_rvalue_mentions_local,
        mir_terminator_mentions_local, place,
    },
    rvalues::operand,
    types::{RecVisit, current_aliasing_mode, ty_in},
};
use crate::{ctfe, ir};

/// The number of synthetic type parameters that `generics_of` gives a
/// closure: "The args are: closure_kind, closure_signature, upvars."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/collect/generics_of.rs#L322-L346
const CLOSURE_SYNTHETIC_PARAMS: usize = 3;

/// Whether `t` mentions a closure type anywhere, including inside references,
/// aggregates, and generic arguments.
pub(crate) fn mentions_closure(t: ty::Ty<'_>) -> bool {
    t.walk().any(|arg| arg.as_type().is_some_and(|inner| matches!(inner.kind(), ty::Closure(..))))
}

/// Admit `def` as a static closure: a plain (non-coroutine) closure defined
/// in the local crate, nested only in other such closures inside a
/// crate-local function or method that [`is_uninstantiated_callable`]
/// admits (no non-lifetime generics and no predicates), and without
/// `#[track_caller]`.
///
/// `generics_of` gives a closure its parent's parameters plus exactly
/// [`CLOSURE_SYNTHETIC_PARAMS`] synthetic type parameters, whose arguments are
/// fixed by type checking; with a non-generic parent the closure therefore
/// has exactly one type, and its MIR body exactly one instantiation. A
/// closure inside a constant, static, or generic function is refused.
pub(crate) fn check_plain_closure_def(
    tcx: TyCtxt<'_>,
    def: DefId,
) -> Result<(LocalDefId, LocalDefId)> {
    let path = super::generics::canonical_def_path(tcx, def);
    let Some(local) = def.as_local() else {
        return Err(format!("closure `{path}` is defined outside the local crate"));
    };
    let mut cur = local;
    let enclosing_fn = loop {
        if tcx.def_kind(cur) != DefKind::Closure
            || tcx.is_coroutine(cur.to_def_id())
            || !matches!(
                tcx.type_of(cur).instantiate_identity().skip_norm_wip().kind(),
                ty::Closure(..)
            )
        {
            return Err(format!("`{path}` is not a plain closure"));
        }
        let gens = tcx.generics_of(cur);
        if gens.own_params.len() != CLOSURE_SYNTHETIC_PARAMS
            || gens
                .own_params
                .iter()
                .any(|param| !matches!(param.kind, ty::GenericParamDefKind::Type { .. }))
            || !tcx.predicates_of(cur).predicates.is_empty()
        {
            return Err(format!("closure `{path}` has unexpected generics"));
        }
        let parent = tcx.local_parent(cur);
        match tcx.def_kind(parent) {
            DefKind::Closure => cur = parent,
            DefKind::Fn | DefKind::AssocFn => break parent,
            other => {
                return Err(format!(
                    "closures outside functions (`{path}` in a {other:?}) are unsupported"
                ));
            }
        }
    };
    if tcx.codegen_fn_attrs(def).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!("#[track_caller] closure `{path}` is unsupported"));
    }
    Ok((local, enclosing_fn))
}

pub(crate) fn check_static_closure_def(tcx: TyCtxt<'_>, def: DefId) -> Result<LocalDefId> {
    let (local, parent) = check_plain_closure_def(tcx, def)?;
    if !is_uninstantiated_callable(tcx, parent.to_def_id()) {
        let path = super::generics::canonical_def_path(tcx, def);
        return Err(format!("closures in generic functions (`{path}`) are unsupported"));
    }
    Ok(local)
}

/// Translate the closure type `t` (`ty::Closure(def, args)`) to a synthetic
/// struct of its upvar types.
///
/// `rustc` lays a closure out as a `repr(Rust)` struct of its upvars
/// (`univariant(upvar_tys, StructKind::AlwaysSized)`), and
/// `FieldsShape::Arbitrary` stores "Offsets for the first byte of each field,
/// ordered to match the source definition order". Field `k` of the struct is
/// therefore upvar `k`, which the closure body reads as `(*_1).k` (or
/// `_1.k` for a by-value environment). Size, alignment, and offsets come
/// from `tcx.layout_of`, and each upvar's model layout must agree with
/// `rustc`'s. Owned-data upvars lower via [`ir::StructTy::try_new_synthetic`]
/// for all closure kinds (`Fn`, `FnMut`, `FnOnce`); 1-level borrowed-reference
/// and raw-pointer upvars lower via
/// [`ir::StructTy::try_new_synthetic_ptr_or_ref`] for `FnOnce` closures (whose
/// body takes `_1: C` by value, matching `Ref::map_split`-style borrowing
/// closures). Borrowing `Fn`/`FnMut` closures (which would require `&C` or
/// `&mut C` to a pointer-bearing struct, outside Profile v2), interior-mutable
/// (`!Freeze`), `!Unpin`, closure-capturing, and drop-glue closures stay
/// refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/layout.rs#L565
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
pub(super) fn closure_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    def: DefId,
    _args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let (local_def, parent_fn) = check_plain_closure_def(tcx, def)?;
    if t.has_non_region_param() || t.has_non_region_infer() || t.references_error() {
        return Err(format!("generic or erroneous closure type {t:?} is unsupported"));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let t = erase(tcx, typing_env, t)?;
    let ty::Closure(_, args) = *t.kind() else {
        return Err(format!("closure type {t:?} normalized to non-closure"));
    };
    let closure_args = args.as_closure();
    let Some(closure_kind) = closure_args.kind_ty().to_opt_closure_kind() else {
        return Err(format!("closure type {t:?} has no inferred kind"));
    };
    // The model has no drop glue for closures; a closure that owns a value
    // with drop glue (such as a captured `Vec`) stays refused.
    if t.needs_drop(tcx, typing_env) {
        return Err(format!("closures with drop glue are unsupported: {t:?}"));
    }
    // Require `Freeze` and `Unpin` unconditionally so synthetic closure
    // structs and `ClosureTemps` references (`&C` / `&mut C`) never introduce
    // unmodeled interior mutability or `!Unpin` invariants.
    if !t.is_freeze(tcx, typing_env) {
        return Err(format!("interior-mutable closures are unsupported: {t:?}"));
    }
    if !t.is_unpin(tcx, typing_env) {
        return Err(format!("!Unpin closures are unsupported: {t:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute closure layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() {
        return Err(format!("uninhabited closures are unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected closure variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected closure field layout: {t:?}"));
    };
    let upvars = closure_args.upvar_tys();
    if offsets.len() != upvars.len() {
        return Err(format!("closure layout field count disagrees with {t:?}"));
    }
    let mut fields = Vec::with_capacity(upvars.len());
    let mut field_offsets = Vec::with_capacity(upvars.len());
    for (index, upvar) in upvars.iter().enumerate() {
        if mentions_closure(upvar) {
            return Err(format!("closures capturing closures are unsupported: {t:?}"));
        }
        let field_ty = ty_in(tcx, upvar, visiting)?;
        if !field_ty.rec_ty_wf(None) {
            return Err(format!(
                "a recursive occurrence inside closure upvar {index} of {t:?} is unsupported"
            ));
        }
        if !field_ty.is_owned_data()
            && !field_ty.is_ptr_or_ref_struct_field_v2()
            && !field_ty.is_ref_enum_field_v2()
        {
            return Err(format!(
                "closure upvar {index} of type {upvar:?} is outside Profile v2 struct fields: \
                 {t:?}"
            ));
        }
        let (field_size, field_align_log2) = field_ty
            .v2_layout()
            .ok_or_else(|| format!("closure upvar {index} in {t:?} lacks layout"))?;
        let upvar_layout = tcx
            .layout_of(typing_env.as_query_input(upvar))
            .map_err(|err| format!("failed to compute layout for {upvar:?}: {err}"))?;
        if upvar_layout.size.bytes() != field_size as u64
            || upvar_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!(
                "closure upvar {index} model layout disagrees with rustc in {t:?}"
            ));
        }
        let offset = usize::try_from(offsets[FieldIdx::from_usize(index)].bytes())
            .map_err(|_| format!("closure upvar offset overflows usize in {t:?}"))?;
        fields.push(field_ty);
        field_offsets.push(offset);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("closure size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let key = if is_uninstantiated_callable(tcx, parent_fn.to_def_id()) {
        format!("anneal:closure:v1:{}", item_identity(tcx, def))
    } else {
        let gens = tcx.generics_of(def);
        let parent_args = tcx.mk_args(&args[..gens.parent_count.min(args.len())]);
        format!(
            "anneal:closure:v1:rust-path-v1::{}",
            crate::mir_shared::canonical_def_path_with_args(tcx, def, parent_args)
        )
    };
    let all_owned = fields.iter().all(ir::Ty::is_owned_data);
    let sty = if all_owned {
        ir::StructTy::try_new_synthetic(key, size, align_log2, field_offsets, fields)
    } else {
        ir::StructTy::try_new_synthetic_ptr_or_ref(key, size, align_log2, field_offsets, fields)
    }
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    let struct_ty = ir::Ty::Struct(sty);
    if !struct_ty.is_owned_data()
        && !struct_ty.is_ptr_or_ref_struct_v2()
        && !struct_ty.is_shared_ref_struct_or_enum()
    {
        return Err(format!(
            "closure upvars mix unsupported reference, raw-pointer, or heap-handle fields: {t:?}"
        ));
    }
    // Profile v2 forbids references to pointer-bearing structs
    // (`&StructWithRef` / `&mut StructWithRef`). `Fn` and `FnMut` closure
    // bodies take `_1: &C` or `&mut C`, so by-reference / raw-pointer upvars
    // are admitted only when `closure_kind == FnOnce` (where `_1: C` is passed
    // by value).
    let allowed_env = struct_ty.is_owned_data()
        || closure_kind == ty::ClosureKind::FnOnce
        || (closure_kind == ty::ClosureKind::Fn && struct_ty.is_shared_ref_struct_or_enum())
        || (closure_kind == ty::ClosureKind::FnMut
            && struct_ty.is_shared_ref_struct_or_enum()
            && current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3
            && closure_fn_mut_body_is_readonly(tcx, local_def)?)
        || (closure_kind == ty::ClosureKind::FnMut
            && struct_ty.is_mut_ref_only_struct_v2()
            && current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3);
    if !allowed_env {
        return Err(format!(
            "by-reference or raw-pointer upvars are unsupported for {closure_kind:?} closures \
             (only FnOnce closures take the environment by value): {t:?}"
        ));
    }
    Ok(struct_ty)
}

pub(crate) fn closure_env_is_readonly(body: &mir::Body<'_>) -> bool {
    if body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.arg_count < 1
    {
        return false;
    }
    let env = 1usize;
    let place_is_deref_of_env = |p: &mir::Place<'_>| -> bool {
        p.local.as_usize() == env
            && matches!(p.projection.first(), Some(mir::ProjectionElem::Deref))
            && p.projection
                .iter()
                .all(|e| !matches!(e, mir::ProjectionElem::Index(v) if v.as_usize() == env))
    };
    let operand_readonly = |op: &mir::Operand<'_>| -> bool {
        match op {
            mir::Operand::Copy(p) => {
                !mir_place_mentions_local(p, env) || place_is_deref_of_env(p)
            }
            mir::Operand::Move(p) => !mir_place_mentions_local(p, env),
            mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => true,
        }
    };
    let rvalue_readonly = |rv: &mir::Rvalue<'_>| -> bool {
        match rv {
            mir::Rvalue::Use(op, _)
            | mir::Rvalue::Repeat(op, _)
            | mir::Rvalue::Cast(_, op, _)
            | mir::Rvalue::UnaryOp(_, op)
            | mir::Rvalue::WrapUnsafeBinder(op, _) => operand_readonly(op),
            mir::Rvalue::BinaryOp(_, pair) => {
                operand_readonly(&pair.0) && operand_readonly(&pair.1)
            }
            mir::Rvalue::Aggregate(_, ops) => ops.iter().all(operand_readonly),
            mir::Rvalue::Ref(_, borrow_kind, p) => {
                !mir_place_mentions_local(p, env)
                    || (matches!(borrow_kind, mir::BorrowKind::Shared) && place_is_deref_of_env(p))
            }
            mir::Rvalue::Discriminant(p) | mir::Rvalue::CopyForDeref(p) => {
                !mir_place_mentions_local(p, env) || place_is_deref_of_env(p)
            }
            mir::Rvalue::RawPtr(_, p) | mir::Rvalue::Reborrow(_, _, p) => {
                !mir_place_mentions_local(p, env)
            }
            mir::Rvalue::ThreadLocalRef(_) => true,
        }
    };

    for block in body.basic_blocks.iter() {
        for stmt in &block.statements {
            let ok = match &stmt.kind {
                mir::StatementKind::Assign(assign) => {
                    !mir_place_mentions_local(&assign.0, env) && rvalue_readonly(&assign.1)
                }
                mir::StatementKind::SetDiscriminant { place, .. } => {
                    !mir_place_mentions_local(place, env)
                }
                mir::StatementKind::PlaceMention(p) => {
                    !mir_place_mentions_local(p, env) || place_is_deref_of_env(p)
                }
                mir::StatementKind::StorageLive(_)
                | mir::StatementKind::StorageDead(_)
                | mir::StatementKind::Nop
                | mir::StatementKind::FakeRead(_)
                | mir::StatementKind::AscribeUserType(..)
                | mir::StatementKind::Coverage(_)
                | mir::StatementKind::ConstEvalCounter
                | mir::StatementKind::BackwardIncompatibleDropHint { .. } => true,
                mir::StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                    mir::NonDivergingIntrinsic::Assume(cond) => operand_readonly(cond),
                    mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                        !mir_operand_mentions_local(&cno.src, env)
                            && !mir_operand_mentions_local(&cno.dst, env)
                            && !mir_operand_mentions_local(&cno.count, env)
                    }
                },
                #[allow(unreachable_patterns)]
                _ => false,
            };
            if !ok {
                return false;
            }
        }
        if let Some(term) = &block.terminator {
            let ok = match &term.kind {
                mir::TerminatorKind::Goto { .. }
                | mir::TerminatorKind::FalseEdge { .. }
                | mir::TerminatorKind::FalseUnwind { .. }
                | mir::TerminatorKind::Return
                | mir::TerminatorKind::Unreachable
                | mir::TerminatorKind::UnwindResume
                | mir::TerminatorKind::UnwindTerminate(_)
                | mir::TerminatorKind::CoroutineDrop => true,
                mir::TerminatorKind::SwitchInt { discr, .. } => operand_readonly(discr),
                mir::TerminatorKind::Assert { cond, .. } => operand_readonly(cond),
                mir::TerminatorKind::Call { func, args, destination, .. } => {
                    operand_readonly(func)
                        && args.iter().all(|a| operand_readonly(&a.node))
                        && !mir_place_mentions_local(destination, env)
                }
                mir::TerminatorKind::TailCall { func, args, .. } => {
                    operand_readonly(func) && args.iter().all(|a| operand_readonly(&a.node))
                }
                mir::TerminatorKind::Drop { place, .. } => !mir_place_mentions_local(place, env),
                mir::TerminatorKind::Yield { .. } | mir::TerminatorKind::InlineAsm { .. } => false,
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

pub(crate) fn closure_fn_mut_body_is_readonly<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def: LocalDefId,
) -> Result<bool> {
    let steal = tcx.mir_drops_elaborated_and_const_checked(local_def);
    if steal.is_stolen() {
        return Err(format!(
            "Runtime(PostCleanup) MIR for FnMut closure `{}` was already stolen",
            super::generics::canonical_def_path(tcx, local_def)
        ));
    }
    let body = steal.borrow();
    Ok(closure_env_is_readonly(&body))
}

pub(super) fn is_readonly_shared_ref_fn_mut_closure_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &mir::Body<'tcx>,
    local_tys: &[ir::Ty],
    aliasing_mode: ir::AliasingMode,
) -> Result<bool> {
    if aliasing_mode == ir::AliasingMode::TreeBorrowsV3 {
        return Ok(false);
    }
    let Some(ir::Ty::Ref { mutability: ir::Mutability::Mut, pointee }) = local_tys.get(1) else {
        return Ok(false);
    };
    if !pointee.is_shared_ref_struct_or_enum() {
        return Ok(false);
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let c_ty = erase(tcx, typing_env, tcx.type_of(def).instantiate_identity().skip_norm_wip())?;
    let ty::Closure(_, c_args) = *c_ty.kind() else {
        return Ok(false);
    };
    if c_args.as_closure().kind_ty().to_opt_closure_kind() != Some(ty::ClosureKind::FnMut) {
        return Ok(false);
    }
    Ok(closure_env_is_readonly(body))
}

pub(super) fn collect_readonly_closure_mut_ref_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    local_tys: &[ir::Ty],
    erased_blocks: &[bool],
    aliasing_mode: ir::AliasingMode,
) -> Result<BTreeSet<usize>> {
    if aliasing_mode == ir::AliasingMode::TreeBorrowsV3 {
        return Ok(BTreeSet::new());
    }
    let mut candidate_tmps: BTreeMap<usize, ty::Ty<'tcx>> = BTreeMap::new();
    for (local, decl) in body.local_decls.iter_enumerated() {
        let idx = local.as_usize();
        if idx <= body.arg_count {
            continue;
        }
        let Some(ir::Ty::Ref { mutability: ir::Mutability::Mut, pointee }) = local_tys.get(idx)
        else {
            continue;
        };
        if !pointee.is_shared_ref_struct_or_enum() {
            continue;
        }
        let norm_ty = erase(tcx, typing_env, decl.ty)?;
        let ty::Ref(_, c_ty, rustc_ast::Mutability::Mut) = *norm_ty.kind() else {
            continue;
        };
        let ty::Closure(c_def, c_args) = *c_ty.kind() else {
            continue;
        };
        let Ok(local_c_def) = check_static_closure_def(tcx, c_def) else {
            continue;
        };
        let Some(kind) = c_args.as_closure().kind_ty().to_opt_closure_kind() else {
            continue;
        };
        let is_readonly = match kind {
            ty::ClosureKind::Fn => true,
            ty::ClosureKind::FnMut => closure_fn_mut_body_is_readonly(tcx, local_c_def)?,
            ty::ClosureKind::FnOnce => false,
        };
        if is_readonly {
            candidate_tmps.insert(idx, c_ty);
        }
    }
    if candidate_tmps.is_empty() {
        return Ok(BTreeSet::new());
    }

    let mut verified_tmps: Vec<(usize, Vec<(mir::BasicBlock, usize, usize)>)> = Vec::new();
    for (&tmp_idx, &closure_ty) in &candidate_tmps {
        let mut assigns: Vec<(mir::BasicBlock, usize, usize)> = Vec::new();
        let mut valid = true;

        'blocks: for (bb, block) in body.basic_blocks.iter_enumerated() {
            if erased_blocks[bb.as_usize()] {
                continue;
            }
            let mut block_assign: Option<(usize, usize)> = None;
            for (stmt_idx, stmt) in block.statements.iter().enumerate() {
                match &stmt.kind {
                    mir::StatementKind::Assign(assign) => {
                        if assign.0.local.as_usize() == tmp_idx {
                            if !assign.0.projection.is_empty() || block_assign.is_some() {
                                valid = false;
                                break 'blocks;
                            }
                            let mir::Rvalue::Ref(
                                _,
                                mir::BorrowKind::Mut { .. },
                                target_place,
                            ) = &assign.1
                            else {
                                valid = false;
                                break 'blocks;
                            };
                            let target_idx = target_place.local.as_usize();
                            if !target_place.projection.is_empty()
                                || target_idx == tmp_idx
                                || erase(tcx, typing_env, body.local_decls[target_place.local].ty)?
                                    != closure_ty
                            {
                                valid = false;
                                break 'blocks;
                            }
                            block_assign = Some((stmt_idx, target_idx));
                        } else {
                            if mir_place_mentions_local(&assign.0, tmp_idx)
                                || mir_rvalue_mentions_local(&assign.1, tmp_idx)
                            {
                                valid = false;
                                break 'blocks;
                            }
                            if let Some((_, target_idx)) = block_assign
                                && (mir_place_mentions_local(&assign.0, target_idx)
                                    || mir_rvalue_mentions_local(&assign.1, target_idx))
                            {
                                valid = false;
                                break 'blocks;
                            }
                        }
                    }
                    mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l) => {
                        if let Some((_, target_idx)) = block_assign
                            && (l.as_usize() == tmp_idx || l.as_usize() == target_idx)
                        {
                            valid = false;
                            break 'blocks;
                        }
                    }
                    mir::StatementKind::Nop
                    | mir::StatementKind::FakeRead(_)
                    | mir::StatementKind::AscribeUserType(..)
                    | mir::StatementKind::Coverage(_)
                    | mir::StatementKind::ConstEvalCounter
                    | mir::StatementKind::BackwardIncompatibleDropHint { .. } => {}
                    mir::StatementKind::PlaceMention(p)
                    | mir::StatementKind::SetDiscriminant { place: p, .. } => {
                        if mir_place_mentions_local(p, tmp_idx)
                            || block_assign.is_some_and(|(_, target_idx)| {
                                mir_place_mentions_local(p, target_idx)
                            })
                        {
                            valid = false;
                            break 'blocks;
                        }
                    }
                    mir::StatementKind::Intrinsic(intrinsic) => {
                        let mentions = |lid: usize| match &**intrinsic {
                            mir::NonDivergingIntrinsic::Assume(cond) => {
                                mir_operand_mentions_local(cond, lid)
                            }
                            mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                                mir_operand_mentions_local(&cno.src, lid)
                                    || mir_operand_mentions_local(&cno.dst, lid)
                                    || mir_operand_mentions_local(&cno.count, lid)
                            }
                        };
                        if mentions(tmp_idx)
                            || block_assign.is_some_and(|(_, target_idx)| mentions(target_idx))
                        {
                            valid = false;
                            break 'blocks;
                        }
                    }
                    #[allow(unreachable_patterns)]
                    _ => {
                        valid = false;
                        break 'blocks;
                    }
                }
            }
            match (block_assign, &block.terminator) {
                (
                    Some((assign_idx, target_idx)),
                    Some(mir::Terminator {
                        kind:
                            mir::TerminatorKind::Call {
                                func,
                                args,
                                destination,
                                target: Some(_),
                                ..
                            },
                        ..
                    }),
                ) => {
                    let call_ok = match func {
                        mir::Operand::Constant(const_op) => {
                            if let ty::FnDef(callee_did, generic_args) =
                                *const_op.const_.ty().kind()
                                && let Some((ty::ClosureKind::FnMut, call_c_ty)) =
                                    fn_trait_call_on_closure(tcx, callee_did, generic_args)
                                && erase(tcx, typing_env, call_c_ty)? == closure_ty
                                && args.len() == 2
                                && matches!(
                                    &args[0].node,
                                    mir::Operand::Move(env_p) | mir::Operand::Copy(env_p)
                                        if env_p.local.as_usize() == tmp_idx
                                            && env_p.projection.is_empty()
                                )
                                && !mir_operand_mentions_local(&args[1].node, tmp_idx)
                                && !mir_operand_mentions_local(&args[1].node, target_idx)
                                && !mir_place_mentions_local(destination, tmp_idx)
                                && !mir_place_mentions_local(destination, target_idx)
                            {
                                true
                            } else {
                                false
                            }
                        }
                        _ => false,
                    };
                    if !call_ok {
                        valid = false;
                        break 'blocks;
                    }
                    assigns.push((bb, assign_idx, target_idx));
                }
                (Some(_), _) => {
                    valid = false;
                    break 'blocks;
                }
                (None, Some(term)) => {
                    if mir_terminator_mentions_local(&term.kind, tmp_idx) {
                        valid = false;
                        break 'blocks;
                    }
                }
                (None, None) => {}
            }
        }

        if valid && !assigns.is_empty() {
            verified_tmps.push((tmp_idx, assigns));
        }
    }

    if verified_tmps.is_empty() {
        return Ok(BTreeSet::new());
    }

    let verified_borrow_stmts: HashSet<(mir::BasicBlock, usize)> = verified_tmps
        .iter()
        .flat_map(|(_, assigns)| assigns.iter().map(|&(bb, stmt_idx, _)| (bb, stmt_idx)))
        .collect();
    let mut disqualified_targets: HashSet<usize> = HashSet::new();
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[bb.as_usize()] {
            continue;
        }
        for (stmt_idx, stmt) in block.statements.iter().enumerate() {
            if let mir::StatementKind::Assign(assign) = &stmt.kind
                && matches!(
                    assign.1,
                    mir::Rvalue::Ref(..)
                        | mir::Rvalue::RawPtr(..)
                        | mir::Rvalue::Reborrow(..)
                )
                && !verified_borrow_stmts.contains(&(bb, stmt_idx))
            {
                let p = match &assign.1 {
                    mir::Rvalue::Ref(_, _, p)
                    | mir::Rvalue::RawPtr(_, p)
                    | mir::Rvalue::Reborrow(_, _, p) => p,
                    _ => unreachable!(),
                };
                disqualified_targets.insert(p.local.as_usize());
            }
        }
    }

    let mut promoted = BTreeSet::new();
    for (tmp_idx, assigns) in verified_tmps {
        if assigns.iter().all(|&(_, _, target_idx)| !disqualified_targets.contains(&target_idx)) {
            promoted.insert(tmp_idx);
        }
    }
    Ok(promoted)
}

/// Translate `Rvalue::Aggregate(AggregateKind::Closure(def, args), upvars)`
/// to the struct aggregate of [`closure_ty`], whose operands are the upvar
/// values in field order.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1546-L1563
pub(super) fn closure_aggregate<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    ops: &[mir::Operand<'tcx>],
    mut fn_ptrs: Option<&mut super::FnPtrCollector<'_, 'tcx>>,
) -> Result<ir::Rvalue> {
    let closure_raw = ty::Ty::new_closure(tcx, def, args);
    let struct_ir = super::types::ty(tcx, closure_raw)?;
    let ir::Ty::Struct(sty) = &struct_ir else {
        return Err(format!("closure {closure_raw:?} did not lower to a struct"));
    };
    if sty.fields().len() != ops.len() {
        return Err(format!("closure aggregate operand count disagrees with {closure_raw:?}"));
    }
    // `closure_ty` has refused upvar types that mention a closure, so no
    // operand here holds one.
    let mut fields = Vec::with_capacity(ops.len());
    for op in ops {
        fields.push(super::rvalues::operand_with_fn_ptrs(
            tcx,
            typing_env,
            op,
            fn_ptrs.as_deref_mut(),
        )?);
    }
    Ok(ir::Rvalue::AggregateStruct { ty: struct_ir, fields })
}

/// A call of a static closure's body: the closure definition and the
/// untupled argument list (environment first).
pub(super) struct ClosureCall<'tcx> {
    pub(super) callee: crate::extract::generics::LocalCallTarget<'tcx>,
    pub(super) args: Vec<ir::Operand>,
}

/// Locals appended after a MIR body's own locals to hold untupled closure
/// Appended locals, current-block prelude statements, and synthesized
/// continuation basic blocks created when lowering untupled closure calls or
/// elaborated drop glue.
///
/// A captured `Call` takes only unprojected locals and constants as operands
/// (`Trusted.MirSemantics.moveDefinitelyDisjoint`), so the field operand
/// `move t.k` of an untupled argument is first moved into a fresh local
/// `_m`, which the call then moves. The fresh locals have no storage
/// markers, so they are live for the whole call frame, like `rustc`'s own
/// always-live temporaries (`always_storage_live_locals`), and the original
/// locals and basic blocks keep their indices.
pub(super) struct ClosureTemps<'tcx> {
    first: usize,
    tys: Vec<ir::Ty>,
    raw_tys: Vec<Option<ty::Ty<'tcx>>>,
    prelude: Vec<ir::Statement>,
    first_block: usize,
    extra_blocks: Vec<(Vec<ir::Statement>, RawTerminator, bool)>,
    promoted_readonly_mut_refs: BTreeSet<usize>,
}

impl<'tcx> ClosureTemps<'tcx> {
    /// No temporaries or extra blocks yet, for a body with `first` locals and
    /// `first_block` basic blocks.
    pub(super) fn new(first: usize, first_block: usize) -> Self {
        Self {
            first,
            tys: Vec::new(),
            raw_tys: Vec::new(),
            prelude: Vec::new(),
            first_block,
            extra_blocks: Vec::new(),
            promoted_readonly_mut_refs: BTreeSet::new(),
        }
    }

    pub(super) fn set_promoted_readonly_mut_refs(&mut self, locals: BTreeSet<usize>) {
        self.promoted_readonly_mut_refs = locals;
    }

    pub(super) fn is_promoted_readonly_mut_ref(&self, local: usize) -> bool {
        self.promoted_readonly_mut_refs.contains(&local)
    }

    /// Append a local of type `ty` assigned from `rvalue` just before the call
    /// being lowered, and return its index.
    fn push_rvalue(&mut self, ty: ir::Ty, rvalue: ir::Rvalue) -> Result<u32> {
        let local = self.push_uninit_with_raw(ty, None)?;
        self.prelude.push(ir::Statement::Assign { local, value: rvalue });
        Ok(local)
    }

    /// Append a local of type `ty` assigned from `value` just before the call
    /// being lowered, and return its index.
    fn push(&mut self, ty: ir::Ty, value: ir::Operand) -> Result<u32> {
        self.push_rvalue(ty, ir::Rvalue::Use { operand: value, with_retag: false })
    }

    /// Append a reference local of type `ty` created by borrowing `place` just
    /// before the call being lowered, and return its index.
    pub(super) fn push_ref(
        &mut self,
        ty: ir::Ty,
        mutability: ir::Mutability,
        place: ir::Place,
    ) -> Result<u32> {
        self.push_rvalue(ty, ir::Rvalue::Ref { mutability, place })
    }

    /// Append a local of type `ty` (recording optional `raw_ty` for Tree
    /// Borrows metadata) that no prelude statement assigns, and return its
    /// index.
    pub(super) fn push_uninit_with_raw(
        &mut self,
        ty: ir::Ty,
        raw_ty: Option<ty::Ty<'tcx>>,
    ) -> Result<u32> {
        let local = u32::try_from(self.first + self.tys.len())
            .map_err(|_| "too many locals for lowered closure/drop temporaries".to_owned())?;
        self.tys.push(ty);
        self.raw_tys.push(raw_ty);
        Ok(local)
    }

    /// Append a local of type `ty` that no prelude statement assigns, and
    /// return its index.
    pub(super) fn push_uninit(&mut self, ty: ir::Ty) -> Result<u32> {
        self.push_uninit_with_raw(ty, None)
    }

    /// Append statements to the prelude of the block currently being lowered.
    pub(super) fn push_prelude_stmts(&mut self, stmts: impl IntoIterator<Item = ir::Statement>) {
        self.prelude.extend(stmts);
    }

    /// Reserve a new synthesized basic block appended after the compiler's
    /// basic blocks, returning its block index.
    pub(super) fn reserve_block_with_cleanup(&mut self, cleanup: bool) -> Result<u32> {
        let id = u32::try_from(self.first_block + self.extra_blocks.len())
            .map_err(|_| "too many basic blocks for lowered drop glue".to_owned())?;
        self.extra_blocks.push((
            Vec::new(),
            RawTerminator::Resolved(ir::Terminator::Unreachable),
            cleanup,
        ));
        Ok(id)
    }

    pub(super) fn reserve_block(&mut self) -> Result<u32> {
        self.reserve_block_with_cleanup(false)
    }

    /// Populate a previously reserved synthesized basic block.
    pub(super) fn set_block_with_cleanup(
        &mut self,
        block_id: u32,
        stmts: Vec<ir::Statement>,
        term: RawTerminator,
        cleanup: bool,
    ) {
        let slot = (block_id as usize)
            .checked_sub(self.first_block)
            .expect("synthesized block id below first_block");
        self.extra_blocks[slot] = (stmts, term, cleanup);
    }

    pub(super) fn set_block(
        &mut self,
        block_id: u32,
        stmts: Vec<ir::Statement>,
        term: RawTerminator,
    ) {
        self.set_block_with_cleanup(block_id, stmts, term, false);
    }

    /// Append a complete synthesized basic block and return its block index.
    pub(super) fn push_block_with_cleanup(
        &mut self,
        stmts: Vec<ir::Statement>,
        term: RawTerminator,
        cleanup: bool,
    ) -> Result<u32> {
        let id = self.reserve_block_with_cleanup(cleanup)?;
        self.set_block_with_cleanup(id, stmts, term, cleanup);
        Ok(id)
    }

    pub(super) fn push_block(
        &mut self,
        stmts: Vec<ir::Statement>,
        term: RawTerminator,
    ) -> Result<u32> {
        self.push_block_with_cleanup(stmts, term, false)
    }

    /// Assignments to append to the block whose terminator was just lowered.
    pub(super) fn take_prelude(&mut self) -> Vec<ir::Statement> {
        std::mem::take(&mut self.prelude)
    }

    /// Consume the builder into its appended local IR types, optional raw
    /// `rustc` types (for Tree Borrows metadata), and synthesized basic blocks.
    pub(super) fn into_parts(
        self,
    ) -> (Vec<ir::Ty>, Vec<Option<ty::Ty<'tcx>>>, Vec<(Vec<ir::Statement>, RawTerminator, bool)>)
    {
        (self.tys, self.raw_tys, self.extra_blocks)
    }
}

/// If `callee_did` is `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once`
/// of a closure type, the closure type and the trait's closure kind.
fn fn_trait_call_on_closure<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
) -> Option<(ty::ClosureKind, ty::Ty<'tcx>)> {
    let trait_did = tcx.trait_of_assoc(callee_did)?;
    let kind = tcx.fn_trait_kind_from_def_id(trait_did)?;
    let self_ty = generic_args.types().next()?;
    matches!(self_ty.kind(), ty::Closure(..)).then_some((kind, self_ty))
}

/// Lower a call `<C as Fn*<Args>>::call*(env, args)` whose `Self` type `C` is
/// a closure to a direct call of the closure's body, or return `None` when
/// the callee is not such a call.
///
/// Upstream `Instance::resolve_closure` (`needs_fn_once_adapter_shim`) admits
/// six `(closure_kind, trait_kind)` pairs:
///
/// - Same-kind calls (`(Fn, Fn)`, `(FnMut, FnMut)`, `(FnOnce, FnOnce)`)
///   resolve to `InstanceKind::Item(closure_def)` with `closure_args`. The
///   caller's `env` operand already has the body's `_1` type (`&C`, `&mut C`,
///   or `C`), so it is passed directly.
/// - `(Fn, FnMut)` resolves to `InstanceKind::Item(closure_def)` with
///   `closure_args`, while the caller passes `env: &mut C` and the body
///   expects `_1: &C`. Capture moves `env` into a fresh local `_m_mut: &mut C`
///   and emits a shared reborrow `_m_ref: &C = &(*_m_mut)` in [`ClosureTemps`]
///   before untupling `args`, passing `move _m_ref`.
/// - `(Fn, FnOnce)` and `(FnMut, FnOnce)` resolve to
///   `InstanceKind::ClosureOnceShim { call_once, track_caller: false }` whose
///   `args` are `[C, TupledInputs]`. Upstream `build_call_shim` borrows `self`
///   by reference, invokes the closure body, and drops `self`. Because
///   `closure_ty` requires `!C.needs_drop`, the post-call drop is a no-op;
///   capture moves `env: C` into a fresh local `_m_env: C` and borrows it
///   (`&C` for `Fn`, `&mut C` for `FnMut`) into `_m_ref` in [`ClosureTemps`],
///   passing `move _m_ref`.
///
/// Invalid kind pairs (`(FnMut, Fn)`, `(FnOnce, Fn)`, `(FnOnce, FnMut)`),
/// `track_caller: true` shims, drop-glue shims, and adapters that would form
/// an unsupported `&C`/`&mut C` local (such as a reference to a pointer-bearing
/// struct) stay refused fail-closed.
///
/// Calls through the `Fn*` traits use the `rust-call` ABI, whose last
/// argument is a tuple of the closure's parameters, while the closure body
/// takes them as separate locals after the environment (its `spread_arg` is
/// `None`). Miri's `init_fn_call` untuples a `rust-call` caller's last
/// argument into its fields (`fn_arg_project_field` keeps `Copy` arguments
/// as copies and in-place `Move` arguments in place), and codegen's
/// `fn_abi` splits it the same way. Capture admits the tuple operand only as
/// `move t` of a fresh tuple temporary ([`check_fresh_tuple_temp`]): `t` is
/// built by one whole-local `Aggregate` (or, for `()`, any assignment) in the
/// call's own block and is otherwise mentioned only by storage markers,
/// debug info, and this call. No pointer to `t` or its fields can exist, and
/// `t` is not the call's destination, so the in-place argument protection
/// and move disjointness that `Trusted.MirSemantics` applies to call
/// operands cannot be observed for `t`. Its fields `t.0, t.1, ...` are then
/// moved into fresh locals ([`ClosureTemps`]) that the call moves, which
/// passes exactly the values Miri passes. A `()` constant (which must
/// evaluate to the zero-sized unit constant) and a fresh `()` temporary pass
/// no operands. `copy t`, a projected `t`, any other constant tuple, and a
/// tuple local with any other use are refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/instance.rs#L305-L325
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L704-L716
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L755-L779
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L912-L939
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/shim.rs#L99-L109
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L661-L683
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L62-L71
pub(super) fn closure_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    destination: mir::Place<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
    temps: &mut ClosureTemps<'tcx>,
) -> Result<Option<ClosureCall<'tcx>>> {
    enum EnvAdapter {
        Direct,
        ReborrowMutToShared,
        BorrowOwnedToRef(ir::Mutability),
    }

    let Some((trait_kind, closure_ty)) = fn_trait_call_on_closure(tcx, callee_did, generic_args)
    else {
        return Ok(None);
    };
    let ty::Closure(closure_def, closure_args) = *closure_ty.kind() else {
        return Ok(None);
    };
    let (local, parent_fn) = check_plain_closure_def(tcx, closure_def)?;
    let path = super::generics::canonical_def_path(tcx, closure_def);
    let Some(closure_kind) = closure_args.as_closure().kind_ty().to_opt_closure_kind() else {
        return Err(format!("closure `{path}` has no inferred kind"));
    };
    let [env, tupled] = args else {
        return Err(format!("call of closure `{path}` has {} arguments, expected 2", args.len()));
    };
    let tupled_ty = tupled.node.ty(body, tcx);
    let ty::Tuple(elems) = *tupled_ty.kind() else {
        return Err(format!("closure `{path}` argument is not a tuple: {tupled_ty:?}"));
    };
    let adapter = match (closure_kind, trait_kind) {
        (ty::ClosureKind::Fn, ty::ClosureKind::Fn)
        | (ty::ClosureKind::FnMut, ty::ClosureKind::FnMut)
        | (ty::ClosureKind::FnOnce, ty::ClosureKind::FnOnce) => EnvAdapter::Direct,
        (ty::ClosureKind::Fn, ty::ClosureKind::FnMut) => EnvAdapter::ReborrowMutToShared,
        (ty::ClosureKind::Fn, ty::ClosureKind::FnOnce) => {
            EnvAdapter::BorrowOwnedToRef(ir::Mutability::Shared)
        }
        (ty::ClosureKind::FnMut, ty::ClosureKind::FnOnce) => {
            EnvAdapter::BorrowOwnedToRef(ir::Mutability::Mut)
        }
        (ty::ClosureKind::FnMut | ty::ClosureKind::FnOnce, _) => {
            return Err(format!(
                "calling {closure_kind:?} closure `{path}` through {trait_kind:?} is unsupported"
            ));
        }
    };
    match (&adapter, ty::Instance::try_resolve(tcx, typing_env, callee_did, generic_args)) {
        (
            EnvAdapter::Direct | EnvAdapter::ReborrowMutToShared,
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), args: resolved_args })),
        ) if resolved == closure_def
            && erase(tcx, typing_env, ty::Ty::new_closure(tcx, resolved, resolved_args))?
                == erase(tcx, typing_env, closure_ty)? => {}
        (
            EnvAdapter::BorrowOwnedToRef(_),
            Ok(Some(ty::Instance {
                def: ty::InstanceKind::ClosureOnceShim { call_once, track_caller },
                args: resolved_args,
            })),
        ) => {
            if call_once != callee_did || track_caller {
                return Err(format!(
                    "unsupported ClosureOnceShim for `{path}` (track_caller={track_caller})"
                ));
            }
            if closure_ty.needs_drop(tcx, typing_env) {
                return Err(format!("ClosureOnceShim for `{path}` with drop glue is unsupported"));
            }
            if resolved_args.len() != 2
                || erase(tcx, typing_env, resolved_args.type_at(0))?
                    != erase(tcx, typing_env, closure_ty)?
                || erase(tcx, typing_env, resolved_args.type_at(1))?
                    != erase(tcx, typing_env, tupled_ty)?
            {
                return Err(format!(
                    "ClosureOnceShim arguments for `{path}` disagree with call site"
                ));
            }
        }
        (_, other) => {
            return Err(format!(
                "call of closure `{path}` does not resolve to its body: {other:?}"
            ));
        }
    }
    let env_ty = env.node.ty(body, tcx);
    let expected_caller_env = tcx.closure_env_ty(closure_ty, trait_kind, tcx.lifetimes.re_erased);
    if erase(tcx, typing_env, env_ty)? != erase(tcx, typing_env, expected_caller_env)? {
        return Err(format!(
            "closure `{path}` environment operand has type {env_ty:?}, expected \
             {expected_caller_env:?}"
        ));
    }
    let closure_ir = super::types::ty(tcx, closure_ty)?;
    let is_readonly_shared_ref_fn_mut = closure_kind == ty::ClosureKind::FnMut
        && closure_ir.is_shared_ref_struct_or_enum()
        && current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3
        && closure_fn_mut_body_is_readonly(tcx, local)?;
    let env_promoted = matches!(
        &env.node,
        mir::Operand::Move(p) | mir::Operand::Copy(p)
            if p.projection.is_empty() && temps.is_promoted_readonly_mut_ref(p.local.as_usize())
    );
    let mut lowered = Vec::with_capacity(1 + elems.len());
    let env_op = operand(tcx, typing_env, &env.node)?;
    match adapter {
        EnvAdapter::Direct => {
            if is_readonly_shared_ref_fn_mut && !env_promoted {
                return Err(format!(
                    "call of read-only shared-ref FnMut closure `{path}` requires a promoted \
                     exclusive local borrow"
                ));
            }
            lowered.push(env_op);
        }
        EnvAdapter::ReborrowMutToShared => {
            if env_promoted {
                lowered.push(env_op);
            } else {
                let expected_body_env =
                    tcx.closure_env_ty(closure_ty, closure_kind, tcx.lifetimes.re_erased);
                let caller_env_ir = super::types::ty(tcx, expected_caller_env)?;
                let body_env_ir = super::types::ty(tcx, expected_body_env)?;
                if !caller_env_ir.is_supported_v2_local() || !body_env_ir.is_supported_v2_local() {
                    return Err(format!(
                        "closure `{path}` reborrow environment type {caller_env_ir:?} -> \
                         {body_env_ir:?} is unsupported"
                    ));
                }
                let env_mut = temps.push(caller_env_ir, env_op)?;
                let env_ref = temps.push_ref(
                    body_env_ir,
                    ir::Mutability::Shared,
                    ir::Place { local: env_mut, projection: vec![ir::PlaceElem::Deref] },
                )?;
                lowered.push(ir::Operand::Move { local: env_ref });
            }
        }
        EnvAdapter::BorrowOwnedToRef(mutability) => {
            let (effective_kind, effective_mut) = if is_readonly_shared_ref_fn_mut {
                (ty::ClosureKind::Fn, ir::Mutability::Shared)
            } else {
                (closure_kind, mutability)
            };
            let expected_body_env =
                tcx.closure_env_ty(closure_ty, effective_kind, tcx.lifetimes.re_erased);
            let caller_env_ir = super::types::ty(tcx, expected_caller_env)?;
            let body_env_ir = super::types::ty(tcx, expected_body_env)?;
            if !body_env_ir.is_supported_v2_local() {
                return Err(format!(
                    "closure `{path}` shim environment type {body_env_ir:?} is unsupported"
                ));
            }
            let env_val = temps.push(caller_env_ir, env_op)?;
            let env_ref = temps.push_ref(
                body_env_ir,
                effective_mut,
                ir::Place { local: env_val, projection: Vec::new() },
            )?;
            lowered.push(ir::Operand::Move { local: env_ref });
        }
    }
    untuple_rust_call_args(
        tcx,
        typing_env,
        body,
        term,
        destination,
        &tupled.node,
        elems,
        &format!("closure `{path}`"),
        temps,
        &mut lowered,
    )?;
    let callee = if is_uninstantiated_callable(tcx, parent_fn.to_def_id()) {
        crate::extract::generics::LocalCallTarget::Def(local)
    } else {
        crate::extract::generics::LocalCallTarget::Instance(ty::Instance {
            def: ty::InstanceKind::Item(closure_def),
            args: closure_args,
        })
    };
    Ok(Some(ClosureCall { callee, args: lowered }))
}

fn untuple_rust_call_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    destination: mir::Place<'tcx>,
    tupled: &mir::Operand<'tcx>,
    elems: &'tcx ty::List<ty::Ty<'tcx>>,
    label: &str,
    temps: &mut ClosureTemps<'tcx>,
    out: &mut Vec<ir::Operand>,
) -> Result<()> {
    match tupled {
        mir::Operand::Move(p) => {
            check_fresh_tuple_temp(body, term, destination, *p, elems.is_empty())
                .map_err(|reason| format!("{label} argument tuple: {reason}"))?;
            for (index, elem) in elems.iter().enumerate() {
                let field = tcx.mk_place_field(*p, FieldIdx::from_usize(index), elem);
                let value = ir::Operand::MovePlace { place: place(tcx, &field)? };
                let local = temps.push(super::types::ty(tcx, elem)?, value)?;
                out.push(ir::Operand::Move { local });
            }
        }
        mir::Operand::Constant(_) if elems.is_empty() => {
            if !matches!(
                operand(tcx, typing_env, tupled)?,
                ir::Operand::Constant { ty: ir::Ty::Unit, lit: ir::ConstLit::ZeroSized }
            ) {
                return Err(format!("{label} argument constant is not `()`"));
            }
        }
        mir::Operand::Copy(_) | mir::Operand::Constant(_) => {
            return Err(format!("{label} argument tuple must be moved from a fresh temporary"));
        }
        mir::Operand::RuntimeChecks(_) => {
            return Err(format!("{label} called with a runtime-checks operand"));
        }
    }
    Ok(())
}

/// Lower a returning `FnOnce::call_once` call `<F as FnOnce<Args>>::call_once(fn_val, args)`
/// whose `Self` type `F` is a concrete crate-local `ty::FnDef` (such as a
/// tuple-struct constructor passed to `Result::map(Position)` or a crate-local
/// function/method passed to a monomorphized combinator).
#[allow(clippy::too_many_arguments)]
pub(super) fn fn_def_fn_trait_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    destination: mir::Place<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
    target_bb: u32,
    unwind: mir::UnwindAction,
    unwind_mode: UnwindMode<'_>,
    instances: &mut Vec<ty::Instance<'tcx>>,
    temps: &mut ClosureTemps<'tcx>,
) -> Result<Option<RawTerminator>> {
    let Some(trait_did) = tcx.trait_of_assoc(callee_did) else {
        return Ok(None);
    };
    let Some(trait_kind) = tcx.fn_trait_kind_from_def_id(trait_did) else {
        return Ok(None);
    };
    let Some(self_ty) = generic_args.types().next() else {
        return Ok(None);
    };
    let ty::FnDef(fn_did, fn_args) = *self_ty.kind() else {
        return Ok(None);
    };
    let path = super::generics::canonical_def_path(tcx, fn_did);
    if trait_kind != ty::ClosureKind::FnOnce {
        return Err(format!(
            "calling fn item `{path}` through {trait_kind:?} is unsupported \
             (only FnOnce is admitted)"
        ));
    }
    if fn_args.has_non_region_param()
        || fn_args.has_non_region_infer()
        || fn_args.references_error()
    {
        return Err(format!("fn item `{path}` has non-concrete generic arguments"));
    }
    let [fn_op, tupled] = args else {
        return Err(format!(
            "FnOnce call of fn item `{path}` has {} arguments, expected 2",
            args.len()
        ));
    };
    let tupled_ty = tupled.node.ty(body, tcx);
    let ty::Tuple(elems) = *tupled_ty.kind() else {
        return Err(format!("fn item `{path}` argument is not a tuple: {tupled_ty:?}"));
    };
    match ty::Instance::try_resolve(tcx, typing_env, callee_did, generic_args) {
        Ok(Some(ty::Instance {
            def: ty::InstanceKind::FnPtrShim(shim_def, shim_ty),
            args: resolved_args,
        })) if shim_def == callee_did
            && resolved_args.len() == 2
            && erase(tcx, typing_env, shim_ty)? == erase(tcx, typing_env, self_ty)?
            && erase(tcx, typing_env, resolved_args.type_at(0))?
                == erase(tcx, typing_env, self_ty)?
            && erase(tcx, typing_env, resolved_args.type_at(1))?
                == erase(tcx, typing_env, tupled_ty)? => {}
        other => {
            return Err(format!(
                "FnOnce call of fn item `{path}` did not resolve to expected FnPtrShim: {other:?}"
            ));
        }
    }
    let fn_op_ty = fn_op.node.ty(body, tcx);
    if erase(tcx, typing_env, fn_op_ty)? != erase(tcx, typing_env, self_ty)? {
        return Err(format!(
            "fn item `{path}` receiver operand has type {fn_op_ty:?}, expected {self_ty:?}"
        ));
    }
    let bound_sig = tcx.fn_sig(fn_did).instantiate(tcx, fn_args);
    let norm_sig = tcx
        .try_normalize_erasing_regions(typing_env, bound_sig)
        .map_err(|_| format!("unnormalizable signature on fn item `{path}`"))?;
    let sig = tcx.instantiate_bound_regions_with_erased(norm_sig);
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.safety().is_unsafe() {
        return Err(format!(
            "unsafe, variadic, or non-Rust ABI fn-item FnOnce call `{path}` is unsupported"
        ));
    }
    let dst_local = local(&destination)?;
    let dst_ty = body.local_decls[destination.local].ty;
    if sig.inputs().len() != elems.len()
        || erase(tcx, typing_env, sig.output())? != erase(tcx, typing_env, dst_ty)?
    {
        return Err(format!(
            "fn item `{path}` signature {sig:?} disagrees with call arguments/destination"
        ));
    }
    for (inp, elem) in sig.inputs().iter().zip(elems.iter()) {
        if erase(tcx, typing_env, *inp)? != erase(tcx, typing_env, elem)? {
            return Err(format!(
                "fn item `{path}` parameter type {inp:?} disagrees with tuple element {elem:?}"
            ));
        }
    }

    let fn_op_ir = operand(tcx, typing_env, &fn_op.node)?;
    let _ = temps.push(super::types::ty(tcx, fn_op_ty)?, fn_op_ir)?;

    let mut untupled = Vec::with_capacity(elems.len());
    untuple_rust_call_args(
        tcx,
        typing_env,
        body,
        term,
        destination,
        &tupled.node,
        elems,
        &format!("fn item `{path}`"),
        temps,
        &mut untupled,
    )?;

    match tcx.def_kind(fn_did) {
        DefKind::Ctor(CtorOf::Struct, CtorKind::Fn) => {
            if !fn_did.is_local() {
                return Err(format!(
                    "external struct constructor fn item `{path}` is unsupported"
                ));
            }
            let struct_did = tcx.parent(fn_did);
            if !struct_did.is_local()
                || tcx.def_kind(struct_did) != DefKind::Struct
                || !tcx.adt_def(struct_did).is_struct()
                || tcx.adt_def(struct_did).non_enum_variant().fields.len() != untupled.len()
            {
                return Err(format!(
                    "struct constructor fn item `{path}` does not match a local tuple struct"
                ));
            }
            let struct_raw = ty::Ty::new_adt(tcx, tcx.adt_def(struct_did), fn_args);
            if erase(tcx, typing_env, struct_raw)? != erase(tcx, typing_env, dst_ty)? {
                return Err(format!(
                    "struct constructor `{path}` result {struct_raw:?} disagrees with \
                     destination {dst_ty:?}"
                ));
            }
            let struct_ir = super::types::ty(tcx, struct_raw)?;
            temps.push_prelude_stmts([ir::Statement::Assign {
                local: dst_local,
                value: ir::Rvalue::AggregateStruct {
                    ty: struct_ir,
                    fields: untupled,
                },
            }]);
            Ok(Some(RawTerminator::Resolved(ir::Terminator::Goto {
                block: target_bb,
            })))
        }
        DefKind::Fn | DefKind::AssocFn => {
            if tcx.is_foreign_item(fn_did) {
                return Err(format!("foreign fn item `{path}` in FnOnce call is unsupported"));
            }
            let check_not_track_caller = |did: DefId| -> Result<()> {
                if ctfe::def_requires_caller_location(tcx, did)
                    || tcx.codegen_fn_attrs(did).flags.contains(CodegenFnAttrFlags::TRACK_CALLER)
                {
                    return Err(format!(
                        "#[track_caller] fn-item FnOnce call `{}` is unsupported",
                        super::generics::canonical_def_path(tcx, did)
                    ));
                }
                Ok(())
            };
            check_not_track_caller(fn_did)?;
            let unwind_ir = unwind_action(unwind, "call", unwind_mode)?;
            if let Some(target) = local_trait_impl_callee(tcx, typing_env, fn_did, fn_args)? {
                return Ok(Some(match target {
                    LocalCallTarget::Def(callee) => {
                        check_not_track_caller(callee.to_def_id())?;
                        RawTerminator::LocalCall {
                            callee,
                            args: untupled,
                            dst: dst_local,
                            target: Some(target_bb),
                            unwind: unwind_ir,
                        }
                    }
                    LocalCallTarget::Instance(instance) => {
                        check_not_track_caller(instance.def_id())?;
                        RawTerminator::InstanceCall {
                            slot: instance_slot(instances, instance),
                            args: untupled,
                            dst: dst_local,
                            target: Some(target_bb),
                            unwind: unwind_ir,
                        }
                    }
                }));
            }
            let Some(local_fn) = fn_did.as_local() else {
                return Err(format!("external fn item `{path}` in FnOnce call is unsupported"));
            };
            if !is_uninstantiated_callable(tcx, fn_did) {
                let instance = generic_call_instance(tcx, fn_did, fn_args, &path)?;
                check_not_track_caller(instance.def_id())?;
                return Ok(Some(RawTerminator::InstanceCall {
                    slot: instance_slot(instances, instance),
                    args: untupled,
                    dst: dst_local,
                    target: Some(target_bb),
                    unwind: unwind_ir,
                }));
            }
            Ok(Some(RawTerminator::LocalCall {
                callee: local_fn,
                args: untupled,
                dst: dst_local,
                target: Some(target_bb),
                unwind: unwind_ir,
            }))
        }
        other => Err(format!(
            "FnOnce call of fn item `{path}` of kind {other:?} is unsupported"
        )),
    }
}

pub(super) fn erase<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> Result<ty::Ty<'tcx>> {
    tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
        .map_err(|_| format!("unnormalizable type {t:?}"))
}

/// Check that the argument tuple `tuple` of the closure call `term` (whose
/// destination is `destination`) is a fresh temporary: an unprojected
/// non-argument local, not the destination, assigned exactly once by a
/// whole-local `Aggregate(Tuple, ..)` (any rvalue when `is_unit`) in the
/// call's own block after its storage markers there, and otherwise mentioned
/// only by storage markers, debug info, and the call's `move`. The call is
/// located by identity, so a terminator that is not in `body` is refused.
pub(crate) fn check_fresh_tuple_temp<'tcx>(
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    destination: mir::Place<'tcx>,
    tuple: mir::Place<'tcx>,
    is_unit: bool,
) -> Result<()> {
    use mir::visit::{MutatingUseContext, NonMutatingUseContext, NonUseContext, PlaceContext};
    let t = tuple.local;
    if !tuple.projection.is_empty() || t.as_usize() <= body.arg_count || t == destination.local {
        return Err(format!("{tuple:?} is not a fresh temporary"));
    }
    let Some((call_bb, call_block)) = body.basic_blocks.iter_enumerated().find(|(_, block)| {
        block.terminator.as_ref().is_some_and(|tm| std::ptr::eq(&tm.kind, term))
    }) else {
        return Err("call terminator not found in its body".into());
    };
    let call_loc = body.terminator_loc(call_bb);
    let Some(assign_index) = call_block.statements.iter().rposition(|stmt| {
        matches!(&stmt.kind, mir::StatementKind::Assign(assign)
            if assign.0 == mir::Place::from(t)
                && (is_unit
                    || matches!(&assign.1, mir::Rvalue::Aggregate(kind, _)
                        if matches!(**kind, mir::AggregateKind::Tuple))))
    }) else {
        return Err(format!("{tuple:?} is not built in the call's block"));
    };
    let assign_loc = mir::Location { block: call_bb, statement_index: assign_index };
    struct Uses {
        local: mir::Local,
        uses: Vec<(mir::Location, PlaceContext)>,
    }
    impl<'tcx> mir::visit::Visitor<'tcx> for Uses {
        fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, loc: mir::Location) {
            if local == self.local {
                self.uses.push((loc, ctx));
            }
        }
    }
    let mut uses = Uses { local: t, uses: Vec::new() };
    mir::visit::Visitor::visit_body(&mut uses, body);
    let (mut stores, mut moves) = (0, 0);
    for (loc, ctx) in uses.uses {
        match ctx {
            PlaceContext::NonUse(NonUseContext::VarDebugInfo) => {}
            PlaceContext::NonUse(NonUseContext::StorageLive | NonUseContext::StorageDead)
                if loc.block != call_bb || loc.statement_index < assign_index => {}
            PlaceContext::MutatingUse(MutatingUseContext::Store) if loc == assign_loc => {
                stores += 1
            }
            PlaceContext::NonMutatingUse(NonMutatingUseContext::Move) if loc == call_loc => {
                moves += 1
            }
            other => {
                return Err(format!("{tuple:?} has another use ({other:?} at {loc:?})"));
            }
        }
    }
    if stores != 1 || moves != 1 {
        return Err(format!("{tuple:?} is not assigned and moved exactly once"));
    }
    Ok(())
}

/// The signature under which the static closure `def`'s MIR `body` is
/// captured: `fn(env, p_1, ..., p_n) -> R` with the Rust ABI, where the
/// closure's own signature is `extern "rust-call" fn((p_1, ..., p_n)) -> R`
/// and `env` is `closure_env_ty` of its kind (`&C`, `&mut C`, or `C`).
///
/// `rustc` builds a closure body with the environment as local `_1` and one
/// local per parameter (`spread_arg` is `None`, which `body_inner` already
/// requires), and [`closure_call`] passes exactly these operands, so the
/// captured body is called as an ordinary Rust-ABI function. Each argument
/// local and the return local are checked against this signature. Closures
/// are never `unsafe` to call.
pub(super) fn closure_body_signature<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    instance: Option<ty::Instance<'tcx>>,
    body: &mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> Result<ty::FnSig<'tcx>> {
    let (_, parent_fn) = check_plain_closure_def(tcx, def.to_def_id())?;
    let path = super::generics::canonical_def_path(tcx, def);
    let raw_closure_ty = match instance {
        None => {
            if !is_uninstantiated_callable(tcx, parent_fn.to_def_id()) {
                return Err(format!("closures in generic functions (`{path}`) are unsupported"));
            }
            tcx.type_of(def).instantiate_identity().skip_norm_wip()
        }
        Some(inst) => ty::Ty::new_closure(tcx, def.to_def_id(), inst.args),
    };
    let closure_ty = erase(tcx, typing_env, raw_closure_ty)?;
    let ty::Closure(closure_def, closure_args) = *closure_ty.kind() else {
        return Err(format!("closure `{path}` has non-closure type {closure_ty:?}"));
    };
    if closure_def != def.to_def_id()
        || closure_ty.has_non_region_param()
        || closure_ty.has_non_region_infer()
        || closure_ty.references_error()
    {
        return Err(format!("closure `{path}` has unexpected type {closure_ty:?}"));
    }
    let closure_args = closure_args.as_closure();
    let Some(kind) = closure_args.kind_ty().to_opt_closure_kind() else {
        return Err(format!("closure `{path}` has no inferred kind"));
    };
    let sig = tcx.instantiate_bound_regions_with_erased(closure_args.sig());
    if sig.abi() != ExternAbi::RustCall || sig.c_variadic() || sig.safety().is_unsafe() {
        return Err(format!("closure `{path}` has an unexpected signature {sig:?}"));
    }
    let [tupled] = sig.inputs() else {
        return Err(format!("closure `{path}` signature is not tupled: {sig:?}"));
    };
    let ty::Tuple(params) = *erase(tcx, typing_env, *tupled)?.kind() else {
        return Err(format!("closure `{path}` signature is not tupled: {sig:?}"));
    };
    let env_ty = tcx.closure_env_ty(closure_ty, kind, tcx.lifetimes.re_erased);
    let output = erase(tcx, typing_env, sig.output())?;
    if body.arg_count != 1 + params.len() {
        return Err(format!(
            "closure `{path}` body has {} arguments, expected {}",
            body.arg_count,
            1 + params.len()
        ));
    }
    let expected = std::iter::once(output).chain(std::iter::once(env_ty)).chain(params.iter());
    for (index, expected_ty) in expected.enumerate() {
        let local_ty = erase(tcx, typing_env, body.local_decls[mir::Local::from_usize(index)].ty)?;
        if local_ty != erase(tcx, typing_env, expected_ty)? {
            return Err(format!(
                "closure `{path}` local _{index} has type {local_ty:?}, expected {expected_ty:?}"
            ));
        }
    }
    Ok(tcx.mk_fn_sig_safe_rust_abi(std::iter::once(env_ty).chain(params.iter()), output))
}

/// If `t` is a plain closure value `C`, `&C`, or `&mut C`, return the inner
/// closure `DefId`. Any type that embeds a closure inside another wrapper
/// (tuple, struct, array, `Option`, raw pointer, nested ref) returns `None`.
pub(crate) fn plain_closure_def(t: ty::Ty<'_>) -> Option<DefId> {
    match *t.kind() {
        ty::Closure(def, _) => Some(def),
        ty::Ref(_, pointee, _) => match *pointee.kind() {
            ty::Closure(def, _) => Some(def),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a returning `TerminatorKind::Call` that passes or instantiates a
/// closure type targets a monomorphized crate-local generic function or trait
/// impl method whose body capture itself extracts and audits.
fn is_admitted_generic_closure_call<'tcx>(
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
    if crate::mir_shared::core_or_alloc_def_path(tcx, callee_did).is_some()
        && !crate::mir_shared::is_admitted_core_combinator(tcx, callee_did)
    {
        return false;
    }
    for arg in args {
        let arg_ty = arg.node.ty(local_decls, tcx);
        if mentions_closure(arg_ty) {
            let Some(closure_def) = plain_closure_def(arg_ty) else {
                return false;
            };
            if check_static_closure_def(tcx, closure_def).is_err() {
                return false;
            }
        }
    }
    for ga in generic_args.iter() {
        let Some(arg_ty) = ga.as_type() else {
            continue;
        };
        if mentions_closure(arg_ty) {
            let Some(closure_def) = plain_closure_def(arg_ty) else {
                return false;
            };
            if check_static_closure_def(tcx, closure_def).is_err() {
                return false;
            }
        }
    }
    let path = super::generics::canonical_def_path(tcx, callee_did);
    let Ok(inst) = crate::mono::resolve_concrete_instance(tcx, callee_did, generic_args, &path)
    else {
        return false;
    };
    matches!(inst.def, ty::InstanceKind::Item(resolved) if !is_uninstantiated_callable(tcx, resolved))
}

/// Refuse every use of a closure value in `body` other than the forms that
/// [`closure_ty`], [`closure_aggregate`], and [`closure_call`] lower, so a
/// closure never escapes into uncaptured or dynamic code and every call of it
/// is a lowered static call.
///
/// - A local whose type mentions a closure must have type `C`, `&C`, or
///   `&mut C` for a closure type `C`. The return local never may, and an
///   argument local only may when `body` is that closure's own body (its
///   environment `_1`) or a monomorphized crate-local generic instance
///   (`instance.is_some()`) receiving a static closure. This refuses returning
///   a closure, storing it inside any other aggregate, array, `Option`, or
///   pointer, and taking a raw pointer to it.
/// - Only `Use`, `Ref`, and the closure's own aggregate may read a closure
///   value; every other rvalue (casts, including `ClosureFnPointer` and
///   unsizing to `dyn Fn*`, aggregates, operators, discriminants, and raw
///   borrows) whose operands or places mention a closure is refused.
/// - A call whose callee arguments or operands mention a closure must be
///   either a returning `Fn*` trait call on a closure type (which
///   [`closure_call`] lowers or refuses) or a returning call to a
///   monomorphized crate-local generic function / trait impl method
///   ([`is_admitted_generic_closure_call`]); its destination may never
///   mention a closure. Passing a closure to external functions, diverging
///   calls, tail calls, or indirect calls stays refused.
pub(super) fn check_closure_escapes<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    instance: Option<ty::Instance<'tcx>>,
    body: &mir::Body<'tcx>,
) -> Result<()> {
    let own_closure = (tcx.def_kind(def) == DefKind::Closure).then_some(def);
    for (local, decl) in body.local_decls.iter_enumerated() {
        if !mentions_closure(decl.ty) {
            continue;
        }
        let Some(closure_def) = plain_closure_def(decl.ty) else {
            return Err(format!(
                "local {local:?} of type {:?} holds a closure inside another type",
                decl.ty
            ));
        };
        let index = local.as_usize();
        if index == 0 {
            return Err(format!("returning a closure ({:?}) is unsupported", decl.ty));
        }
        if (1..=body.arg_count).contains(&index) {
            let is_own_env = index == 1 && own_closure == Some(closure_def);
            let is_mono_param = instance.is_some()
                && check_plain_closure_def(tcx, closure_def).is_ok()
                && !decl.ty.has_non_region_param();
            if !is_own_env && !is_mono_param {
                return Err(format!(
                    "passing a closure ({:?}) as an argument is unsupported",
                    decl.ty
                ));
            }
        }
    }
    let local_decls = &body.local_decls;
    let place_mentions = |p: &mir::Place<'tcx>| mentions_closure(p.ty(local_decls, tcx).ty);
    let operand_mentions = |op: &mir::Operand<'tcx>| mentions_closure(op.ty(local_decls, tcx));
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        for stmt in &block.statements {
            match &stmt.kind {
                mir::StatementKind::Assign(assign) => {
                    let escapes = match &assign.1 {
                        mir::Rvalue::Use(..) | mir::Rvalue::Ref(..) => false,
                        mir::Rvalue::Aggregate(kind, ops) => match &**kind {
                            // `closure_ty` refuses closure-typed upvars.
                            mir::AggregateKind::Closure(..) => false,
                            _ => ops.iter().any(operand_mentions),
                        },
                        mir::Rvalue::Repeat(op, _)
                        | mir::Rvalue::Cast(_, op, _)
                        | mir::Rvalue::UnaryOp(_, op)
                        | mir::Rvalue::WrapUnsafeBinder(op, _) => operand_mentions(op),
                        mir::Rvalue::BinaryOp(_, pair) => {
                            operand_mentions(&pair.0) || operand_mentions(&pair.1)
                        }
                        mir::Rvalue::RawPtr(_, p)
                        | mir::Rvalue::Discriminant(p)
                        | mir::Rvalue::CopyForDeref(p)
                        | mir::Rvalue::Reborrow(_, _, p) => place_mentions(p),
                        mir::Rvalue::ThreadLocalRef(_) => false,
                    };
                    if escapes {
                        return Err(format!("{bb:?}: closure value escapes through {:?}", assign.1));
                    }
                }
                mir::StatementKind::Intrinsic(intrinsic) => {
                    let escapes = match &**intrinsic {
                        mir::NonDivergingIntrinsic::Assume(cond) => operand_mentions(cond),
                        mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                            operand_mentions(&cno.src)
                                || operand_mentions(&cno.dst)
                                || operand_mentions(&cno.count)
                        }
                    };
                    if escapes {
                        return Err(format!(
                            "{bb:?}: closure value escapes through {intrinsic:?}"
                        ));
                    }
                }
                _ => {}
            }
        }
        let Some(term) = &block.terminator else {
            continue;
        };
        match &term.kind {
            mir::TerminatorKind::Call { func, args, destination, target, .. } => {
                let func_ty = func.ty(local_decls, tcx);
                let dest_mentions = place_mentions(destination);
                if target.is_some()
                    && !dest_mentions
                    && let ty::FnDef(callee_did, generic_args) = *func_ty.kind()
                    && fn_trait_call_on_closure(tcx, callee_did, generic_args).is_some()
                {
                    continue;
                }
                if target.is_some()
                    && !dest_mentions
                    && is_admitted_generic_closure_call(tcx, local_decls, func, args)
                {
                    continue;
                }
                if target.is_some()
                    && !dest_mentions
                    && super::calls::is_admitted_cell_map_split_closure_call(
                        tcx,
                        local_decls,
                        func,
                        args,
                    )
                {
                    continue;
                }
                if dest_mentions
                    || mentions_closure(func_ty)
                    || args.iter().any(|arg| operand_mentions(&arg.node))
                {
                    return Err(format!(
                        "{bb:?}: closure value escapes into a call of {func_ty:?}"
                    ));
                }
            }
            mir::TerminatorKind::TailCall { func, args, .. } => {
                let func_ty = func.ty(local_decls, tcx);
                if mentions_closure(func_ty) || args.iter().any(|arg| operand_mentions(&arg.node)) {
                    return Err(format!(
                        "{bb:?}: closure value escapes into a call of {func_ty:?}"
                    ));
                }
            }
            _ => continue,
        }
    }
    Ok(())
}
