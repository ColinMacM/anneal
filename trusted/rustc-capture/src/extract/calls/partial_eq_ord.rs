// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Recognition of crate-local `PartialEq`/`PartialOrd` calls that forward
//! through references or use provided default methods.

use std::collections::{BTreeMap, BTreeSet};

use rustc_ast::Mutability;
use rustc_hir::def::DefKind;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::generics::{
    LocalCallTarget, generic_call_instance, is_uninstantiated_callable, item_identity,
};
use crate::extract::types::ty;
use crate::extract::{Result, codegen_attrs_for_def};
use crate::ir;

use super::{
    check_call_source, core_def_path, is_arg_local_operand, is_sysroot_pure_noop_stmt,
    sysroot_core_crate, verify_sysroot_ref_forwarding_shape,
};

/// The crate-local code that `<&A as PartialEq<&A>>::{eq, ne}` runs
/// ([`ref_forwarded_local_partial_eq`]).
pub(in crate::extract) enum RefForwardedPartialEq<'tcx> {
    /// A crate-local `eq`, or an overriding crate-local `ne`.
    Call(LocalCallTarget<'tcx>),
    /// The provided `ne`, executed as the crate-local `eq` item or
    /// monomorphic instance and negated ([`default_partial_eq_ne`]).
    Ne(LocalCallTarget<'tcx>),
}

/// Recognize `core::cmp::PartialEq::{eq, ne}` on `&A` against `&A`, where `A`
/// is a crate-local type, and return the crate-local code that the call runs.
///
/// Sysroot `core` implements the trait for shared references by forwarding
/// through one dereference (`library/core/src/cmp.rs`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// > "fn eq(&self, other: &&B) -> bool {
/// >     PartialEq::eq(*self, *other)
/// > }"
///
/// and likewise for `ne`. [`verify_sysroot_ref_forwarding_shape`] checks that
/// the resolved impl's `instance_mir` is exactly that call followed by
/// `return`. Capture keeps the call itself, with its arguments, as
/// `ir::Terminator::CallVia` with `ir::CallVia::RefPartialEq`, whose model
/// (`Trusted.MirSemantics.evalCallViaV2`) executes that body: it reads `*a`
/// and `*b` and calls the crate-local method found here. That method must
/// resolve like an intra-crate callee ([`local_trait_impl_callee`]: an
/// uninstantiated `eq`/overriding `ne` method or a concrete monomorphic
/// instance of a generic impl method) or be the provided `ne`
/// ([`default_partial_eq_ne`]), whose `eq` the model calls and negates. Any
/// other reference comparison on a crate-local type is refused.
/// Recursively verify that `raw_ty` belongs to the capture-verified structural
/// `PartialEq` fragment (`ir::Ty::is_structural_array_eq_elem`) and that every
/// crate-local struct or fieldless enum reachable inside `raw_ty` has a
/// `<T as PartialEq>::eq` MIR body that computes exact structural equality
/// with zero side effects, panics, or unverified calls.
pub(crate) fn verify_structural_partial_eq_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
) -> Result<ir::Ty> {
    let mut visiting = Vec::new();
    verify_structural_partial_eq_inner(tcx, typing_env, raw_ty, &mut visiting)
}

fn verify_structural_partial_eq_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    visiting: &mut Vec<DefId>,
) -> Result<ir::Ty> {
    let norm_ty = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(raw_ty))
        .map_err(|_| format!("unnormalizable structural PartialEq type `{raw_ty:?}`"))?;
    if norm_ty.has_non_region_param() {
        return Err(format!(
            "open generic type `{norm_ty:?}` is unsupported in structural PartialEq verification"
        ));
    }
    let ir_ty = ty(tcx, norm_ty)?;
    if ir_ty.is_array_eq_elem_supported() {
        return Ok(ir_ty);
    }
    if !ir_ty.is_structural_array_eq_elem() {
        return Err(format!(
            "type `{norm_ty:?}` ({ir_ty:?}) is outside the structural PartialEq fragment"
        ));
    }
    match *norm_ty.kind() {
        ty::Array(elem_raw, _) => {
            verify_structural_partial_eq_inner(tcx, typing_env, elem_raw, visiting)?;
            Ok(ir_ty)
        }
        ty::Adt(adt, adt_args) => {
            if !adt.did().is_local() {
                return Err(format!(
                    "non-local ADT `{norm_ty:?}` is unsupported in structural PartialEq"
                ));
            }
            if !adt_args.iter().all(|a| a.as_region().is_some()) {
                return Err(format!(
                    "generic ADT `{norm_ty:?}` is unsupported in structural PartialEq"
                ));
            }
            if visiting.contains(&adt.did()) {
                return Err(format!("recursive ADT `{norm_ty:?}` in structural PartialEq"));
            }
            let Some(peq_trait) = tcx.lang_items().get(rustc_hir::LangItem::PartialEq) else {
                return Err("missing PartialEq lang item".into());
            };
            let eq_did = tcx
                .associated_item_def_ids(peq_trait)
                .iter()
                .copied()
                .find(|did| tcx.item_name(*did) == rustc_span::sym::eq)
                .filter(|did| {
                    core_def_path(tcx, *did).as_deref() == Some("core::cmp::PartialEq::eq")
                })
                .ok_or("core::cmp::PartialEq::eq is missing")?;
            let eq_args = tcx.mk_args(&[norm_ty.into(), norm_ty.into()]);
            let inst = ty::Instance::try_resolve(tcx, typing_env, eq_did, eq_args)
                .map_err(|_| format!("failed to resolve PartialEq::eq for `{norm_ty:?}`"))?
                .ok_or_else(|| format!("unresolvable PartialEq::eq for `{norm_ty:?}`"))?;
            let ty::InstanceKind::Item(impl_did) = inst.def else {
                return Err(format!(
                    "non-item PartialEq::eq instance for `{norm_ty:?}`: {:?}",
                    inst.def
                ));
            };
            let Some(impl_local) = impl_did.as_local() else {
                return Err(format!(
                    "non-local PartialEq::eq impl for `{norm_ty:?}`: `{}`",
                    tcx.def_path_str(impl_did)
                ));
            };
            if !matches!(tcx.def_kind(impl_did), DefKind::AssocFn)
                || tcx.intrinsic(impl_did).is_some()
                || !inst.args.iter().all(|a| a.as_region().is_some())
            {
                return Err(format!(
                    "unsupported PartialEq::eq impl `{}` for `{norm_ty:?}`",
                    tcx.def_path_str(impl_did)
                ));
            }
            codegen_attrs_for_def(tcx, impl_did, false)?;
            let steal = tcx.mir_drops_elaborated_and_const_checked(impl_local);
            if steal.is_stolen() {
                return Err(format!(
                    "MIR for `{}` was already stolen during structural PartialEq check",
                    tcx.def_path_str(impl_did)
                ));
            }
            visiting.push(adt.did());
            let body = steal.borrow();
            let res = if matches!(ir_ty, ir::Ty::AdtEnum(_)) {
                verify_derived_adt_enum_partial_eq(
                    tcx,
                    typing_env,
                    norm_ty,
                    adt,
                    adt_args,
                    impl_did,
                    &body,
                    visiting,
                )
            } else {
                verify_structural_partial_eq_mir(
                    tcx,
                    typing_env,
                    norm_ty,
                    adt,
                    adt_args,
                    &ir_ty,
                    &body,
                    visiting,
                )
            };
            visiting.pop();
            res?;
            Ok(ir_ty)
        }
        _ => Err(format!("unsupported structural PartialEq type `{norm_ty:?}`")),
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_derived_adt_enum_partial_eq<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    adt_ty: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    adt_args: ty::GenericArgsRef<'tcx>,
    impl_did: DefId,
    body: &mir::Body<'tcx>,
    visiting: &mut Vec<DefId>,
) -> Result<()> {
    let context = format!("structural AdtEnum PartialEq::eq for `{adt_ty:?}`");
    if !adt.is_enum()
        || !tcx.impl_of_assoc(impl_did).is_some_and(|i| tcx.is_automatically_derived(i))
    {
        return Err(format!("{context}: requires automatically derived PartialEq on enum"));
    }
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.iter().any(|bb| bb.is_cleanup)
    {
        return Err(format!("{context}: unexpected MIR body shape"));
    }
    for variant in adt.variants() {
        for f in &variant.fields {
            let fraw = tcx
                .try_normalize_erasing_regions(typing_env, f.ty(tcx, adt_args))
                .map_err(|_| format!("{context}: unnormalizable field `{}`", f.name))?;
            verify_structural_partial_eq_inner(tcx, typing_env, fraw, visiting)?;
        }
    }
    for bb in body.basic_blocks.iter() {
        if let Some(term) = &bb.terminator {
            match &term.kind {
                mir::TerminatorKind::Goto { .. }
                | mir::TerminatorKind::SwitchInt { .. }
                | mir::TerminatorKind::Return
                | mir::TerminatorKind::Unreachable => {}
                mir::TerminatorKind::Call {
                    func: mir::Operand::Constant(c),
                    target: Some(_),
                    unwind,
                    ..
                } if !matches!(unwind, mir::UnwindAction::Cleanup(_)) => {
                    let ty::FnDef(call_did, _) = *c.const_.ty().kind() else {
                        return Err(format!("{context}: non-FnDef call in derived PartialEq"));
                    };
                    let is_peq_eq = core_def_path(tcx, call_did).as_deref()
                        == Some("core::cmp::PartialEq::eq")
                        || tcx
                            .opt_associated_item(call_did)
                            .and_then(|item| item.trait_item_def_id())
                            .and_then(|tid| core_def_path(tcx, tid))
                            .as_deref()
                            == Some("core::cmp::PartialEq::eq");
                    if !is_peq_eq {
                        return Err(format!(
                            "{context}: unexpected call `{}` in derived PartialEq",
                            tcx.def_path_str(call_did)
                        ));
                    }
                }
                other => {
                    return Err(format!("{context}: unexpected terminator `{other:?}`"));
                }
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EqAbsVal {
    SelfRef(u32),
    FieldRef { arg: u32, field: usize },
    FieldVal { arg: u32, field: usize },
    Discr(u32),
    FieldEq(usize),
    ConstBool(bool),
}

#[allow(clippy::too_many_arguments)]
fn verify_structural_partial_eq_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    adt_ty: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    adt_args: ty::GenericArgsRef<'tcx>,
    ir_ty: &ir::Ty,
    body: &mir::Body<'tcx>,
    visiting: &mut Vec<DefId>,
) -> Result<()> {
    let context = format!("structural PartialEq::eq for `{adt_ty:?}`");
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.local_decls.len() < 3
    {
        return Err(format!("{context}: unexpected MIR body shape"));
    }
    let expected_arg = ir::Ty::Ref {
        mutability: ir::Mutability::Shared,
        pointee: Box::new(ir_ty.clone()),
    };
    if ty(tcx, body.local_decls[mir::RETURN_PLACE].ty)? != ir::Ty::Bool
        || ty(tcx, body.local_decls[mir::Local::from_usize(1)].ty)? != expected_arg
        || ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty)? != expected_arg
    {
        return Err(format!("{context}: signature local types disagree"));
    }

    let is_fieldless_enum = matches!(ir_ty, ir::Ty::Enum(_));
    let (field_raw_tys, field_ir_tys): (Vec<ty::Ty<'tcx>>, Vec<ir::Ty>) = if is_fieldless_enum {
        (Vec::new(), Vec::new())
    } else if adt.is_struct() {
        let variant = adt.non_enum_variant();
        let mut raws = Vec::with_capacity(variant.fields.len());
        let mut irs = Vec::with_capacity(variant.fields.len());
        for f in &variant.fields {
            let fraw = tcx
                .try_normalize_erasing_regions(typing_env, f.ty(tcx, adt_args))
                .map_err(|_| format!("{context}: unnormalizable field `{}`", f.name))?;
            let fir = verify_structural_partial_eq_inner(tcx, typing_env, fraw, visiting)?;
            raws.push(fraw);
            irs.push(fir);
        }
        (raws, irs)
    } else {
        return Err(format!("{context}: expected struct or fieldless enum"));
    };

    let num_preds: usize = if is_fieldless_enum {
        if adt.variants().len() <= 1 { 0 } else { 1 }
    } else {
        field_raw_tys.len()
    };
    if num_preds > 64 {
        return Err(format!("{context}: too many fields ({num_preds} > 64)"));
    }

    let mut init_env: BTreeMap<usize, bool> = BTreeMap::new();
    if !is_fieldless_enum {
        for (idx, fir) in field_ir_tys.iter().enumerate() {
            if *fir == ir::Ty::Unit {
                init_env.insert(idx, true);
            }
        }
    }

    let eval_op = |op: &mir::Operand<'tcx>,
                   locals: &BTreeMap<u32, EqAbsVal>|
     -> Option<EqAbsVal> {
        match op {
            mir::Operand::Copy(p) | mir::Operand::Move(p) => {
                let lid = p.local.as_u32();
                match p.projection.as_slice() {
                    [] if lid == 1 || lid == 2 => Some(EqAbsVal::SelfRef(lid)),
                    [] => locals.get(&lid).copied(),
                    [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                        if !is_fieldless_enum && matches!(lid, 1 | 2) =>
                    {
                        let fidx = f.as_usize();
                        (fidx < num_preds).then_some(EqAbsVal::FieldVal { arg: lid, field: fidx })
                    }
                    [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                        if !is_fieldless_enum =>
                    {
                        match locals.get(&lid) {
                            Some(EqAbsVal::SelfRef(arg)) => {
                                let fidx = f.as_usize();
                                (fidx < num_preds)
                                    .then_some(EqAbsVal::FieldVal { arg: *arg, field: fidx })
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            mir::Operand::Constant(c) => match c.const_ {
                mir::Const::Val(val, cty) if cty == tcx.types.bool => {
                    let bits = val.try_to_scalar_int()?.to_bits_unchecked();
                    match bits {
                        0 => Some(EqAbsVal::ConstBool(false)),
                        1 => Some(EqAbsVal::ConstBool(true)),
                        _ => None,
                    }
                }
                _ => None,
            },
            mir::Operand::RuntimeChecks(_) => None,
        }
    };

    const MAX_PATHS: usize = 256;
    let mut worklist: Vec<(
        mir::BasicBlock,
        BTreeSet<mir::BasicBlock>,
        BTreeMap<usize, bool>,
        BTreeMap<u32, EqAbsVal>,
    )> = vec![(mir::START_BLOCK, BTreeSet::new(), init_env, BTreeMap::new())];
    let mut paths_checked = 0usize;

    while let Some((bb, mut visited_bbs, env, mut locals)) = worklist.pop() {
        if !visited_bbs.insert(bb) {
            return Err(format!("{context}: cycle detected in PartialEq::eq CFG"));
        }
        let data = &body.basic_blocks[bb];
        if data.is_cleanup {
            return Err(format!("{context}: reachable cleanup block in PartialEq::eq"));
        }
        for stmt in &data.statements {
            match &stmt.kind {
                mir::StatementKind::Nop => {}
                mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                    if l.as_u32() > 2 =>
                {
                    locals.remove(&l.as_u32());
                }
                mir::StatementKind::PlaceMention(p)
                    if p.local.as_u32() > 2 || matches!(p.local.as_u32(), 1 | 2) => {}
                mir::StatementKind::Assign(assign) => {
                    let (dst, rv) = &**assign;
                    let dst_id = dst.local.as_u32();
                    if !dst.projection.is_empty() || matches!(dst_id, 1 | 2) {
                        return Err(format!("{context}: unexpected assignment target {dst:?}"));
                    }
                    let val = match rv {
                        mir::Rvalue::Use(op, _) => eval_op(op, &locals).ok_or_else(|| {
                            format!("{context}: unrecognized Use operand {op:?}")
                        })?,
                        mir::Rvalue::Ref(_, mir::BorrowKind::Shared, p) => {
                            let lid = p.local.as_u32();
                            match p.projection.as_slice() {
                                [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                                    if !is_fieldless_enum && matches!(lid, 1 | 2) =>
                                {
                                    let fidx = f.as_usize();
                                    if fidx >= num_preds {
                                        return Err(format!("{context}: field index out of bounds"));
                                    }
                                    EqAbsVal::FieldRef { arg: lid, field: fidx }
                                }
                                [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                                    if !is_fieldless_enum =>
                                {
                                    match locals.get(&lid) {
                                        Some(EqAbsVal::SelfRef(arg)) if f.as_usize() < num_preds => {
                                            EqAbsVal::FieldRef { arg: *arg, field: f.as_usize() }
                                        }
                                        _ => {
                                            return Err(format!(
                                                "{context}: unexpected field ref {p:?}"
                                            ));
                                        }
                                    }
                                }
                                [mir::ProjectionElem::Deref] if matches!(lid, 1 | 2) => {
                                    EqAbsVal::SelfRef(lid)
                                }
                                [mir::ProjectionElem::Deref] => match locals.get(&lid) {
                                    Some(&v @ (EqAbsVal::FieldRef { .. } | EqAbsVal::SelfRef(_))) => {
                                        v
                                    }
                                    _ => {
                                        return Err(format!(
                                            "{context}: unexpected deref reborrow {p:?}"
                                        ));
                                    }
                                },
                                _ => {
                                    return Err(format!("{context}: unexpected Ref rvalue {p:?}"));
                                }
                            }
                        }
                        mir::Rvalue::Discriminant(p) if is_fieldless_enum => {
                            let lid = p.local.as_u32();
                            if matches!(p.projection.as_slice(), [mir::ProjectionElem::Deref]) {
                                let arg = if matches!(lid, 1 | 2) {
                                    lid
                                } else if let Some(EqAbsVal::SelfRef(a)) = locals.get(&lid) {
                                    *a
                                } else {
                                    return Err(format!("{context}: unexpected Discriminant {p:?}"));
                                };
                                EqAbsVal::Discr(arg)
                            } else {
                                return Err(format!("{context}: unexpected Discriminant {p:?}"));
                            }
                        }
                        mir::Rvalue::BinaryOp(mir::BinOp::Eq, ops) => {
                            match (eval_op(&ops.0, &locals), eval_op(&ops.1, &locals)) {
                                (
                                    Some(EqAbsVal::FieldVal { arg: a1, field: f1 }),
                                    Some(EqAbsVal::FieldVal { arg: a2, field: f2 }),
                                ) if !is_fieldless_enum
                                    && f1 == f2
                                    && ((a1 == 1 && a2 == 2) || (a1 == 2 && a2 == 1))
                                    && matches!(
                                        field_ir_tys[f1],
                                        ir::Ty::Bool
                                            | ir::Ty::Int(_)
                                            | ir::Ty::Float { .. }
                                            | ir::Ty::Char
                                    ) =>
                                {
                                    env.get(&f1)
                                        .copied()
                                        .map_or(EqAbsVal::FieldEq(f1), EqAbsVal::ConstBool)
                                }
                                (Some(EqAbsVal::Discr(a1)), Some(EqAbsVal::Discr(a2)))
                                    if is_fieldless_enum
                                        && num_preds == 1
                                        && ((a1 == 1 && a2 == 2) || (a1 == 2 && a2 == 1)) =>
                                {
                                    env.get(&0)
                                        .copied()
                                        .map_or(EqAbsVal::FieldEq(0), EqAbsVal::ConstBool)
                                }
                                other => {
                                    return Err(format!(
                                        "{context}: unexpected BinOp::Eq operands {other:?}"
                                    ));
                                }
                            }
                        }
                        other => {
                            return Err(format!("{context}: unexpected rvalue {other:?}"));
                        }
                    };
                    locals.insert(dst_id, val);
                }
                other => {
                    return Err(format!("{context}: unexpected statement {other:?}"));
                }
            }
        }

        let Some(term) = data.terminator.as_ref() else {
            return Err(format!("{context}: missing terminator"));
        };
        match &term.kind {
            mir::TerminatorKind::Goto { target } => {
                worklist.push((*target, visited_bbs, env, locals));
            }
            mir::TerminatorKind::SwitchInt { discr, targets } => {
                let branches: Vec<(u128, mir::BasicBlock)> = targets.iter().collect();
                let (false_bb, true_bb) = match branches.as_slice() {
                    [(0, f_bb)] => (*f_bb, targets.otherwise()),
                    [(1, t_bb)] => (targets.otherwise(), *t_bb),
                    _ => {
                        return Err(format!(
                            "{context}: unexpected SwitchInt targets {branches:?}"
                        ));
                    }
                };
                match eval_op(discr, &locals) {
                    Some(EqAbsVal::ConstBool(false)) => {
                        worklist.push((false_bb, visited_bbs, env, locals));
                    }
                    Some(EqAbsVal::ConstBool(true)) => {
                        worklist.push((true_bb, visited_bbs, env, locals));
                    }
                    Some(EqAbsVal::FieldEq(fidx)) => {
                        let mut env_f = env.clone();
                        env_f.insert(fidx, false);
                        worklist.push((false_bb, visited_bbs.clone(), env_f, locals.clone()));
                        let mut env_t = env;
                        env_t.insert(fidx, true);
                        worklist.push((true_bb, visited_bbs, env_t, locals));
                    }
                    other => {
                        return Err(format!(
                            "{context}: unexpected SwitchInt discriminant {other:?}"
                        ));
                    }
                }
            }
            mir::TerminatorKind::Call {
                func: mir::Operand::Constant(c),
                args,
                destination,
                target: Some(next_bb),
                unwind,
                call_source,
                ..
            } if !is_fieldless_enum => {
                check_call_source(*call_source)?;
                if matches!(unwind, mir::UnwindAction::Cleanup(_)) {
                    return Err(format!("{context}: cleanup unwind on field PartialEq call"));
                }
                let dst_id = destination.local.as_u32();
                if !destination.projection.is_empty() || matches!(dst_id, 1 | 2) {
                    return Err(format!("{context}: unexpected call destination {destination:?}"));
                }
                let ty::FnDef(call_did, call_args) = *c.const_.ty().kind() else {
                    return Err(format!("{context}: non-FnDef call in PartialEq::eq"));
                };
                let is_peq_eq = core_def_path(tcx, call_did).as_deref()
                    == Some("core::cmp::PartialEq::eq")
                    || tcx
                        .opt_associated_item(call_did)
                        .and_then(|item| item.trait_item_def_id())
                        .and_then(|tid| core_def_path(tcx, tid))
                        .as_deref()
                        == Some("core::cmp::PartialEq::eq");
                if !is_peq_eq || args.len() != 2 {
                    return Err(format!(
                        "{context}: unexpected call `{}` in PartialEq::eq",
                        tcx.def_path_str(call_did)
                    ));
                }
                let (
                    Some(EqAbsVal::FieldRef { arg: 1, field: f1 }),
                    Some(EqAbsVal::FieldRef { arg: 2, field: f2 }),
                ) = (eval_op(&args[0].node, &locals), eval_op(&args[1].node, &locals))
                else {
                    return Err(format!("{context}: unexpected field PartialEq call args"));
                };
                if f1 != f2 || f1 >= num_preds {
                    return Err(format!("{context}: mismatched field indices ({f1}, {f2})"));
                }
                let expected_fraw = field_raw_tys[f1];
                if core_def_path(tcx, call_did).as_deref() == Some("core::cmp::PartialEq::eq") {
                    let norm_a0 = call_args.first().and_then(|a| a.as_type()).and_then(|t| {
                        tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
                            .ok()
                    });
                    let norm_a1 = call_args.get(1).and_then(|a| a.as_type()).and_then(|t| {
                        tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
                            .ok()
                    });
                    if norm_a0 != Some(expected_fraw) || norm_a1 != Some(expected_fraw) {
                        return Err(format!(
                            "{context}: field PartialEq args disagree with field {f1} type"
                        ));
                    }
                }
                let res_val =
                    env.get(&f1).copied().map_or(EqAbsVal::FieldEq(f1), EqAbsVal::ConstBool);
                locals.insert(dst_id, res_val);
                worklist.push((*next_bb, visited_bbs, env, locals));
            }
            mir::TerminatorKind::Return => {
                paths_checked += 1;
                if paths_checked > MAX_PATHS {
                    return Err(format!("{context}: exceeded path budget ({MAX_PATHS})"));
                }
                match locals.get(&0).copied() {
                    Some(EqAbsVal::ConstBool(true)) => {
                        if !(0..num_preds).all(|i| env.get(&i) == Some(&true)) {
                            return Err(format!(
                                "{context}: returns true without checking all fields"
                            ));
                        }
                    }
                    Some(EqAbsVal::ConstBool(false)) => {
                        if !env.values().any(|&v| !v) {
                            return Err(format!(
                                "{context}: returns false when no field compared false"
                            ));
                        }
                    }
                    Some(EqAbsVal::FieldEq(j)) => {
                        if !(0..num_preds).all(|i| i == j || env.get(&i) == Some(&true)) {
                            return Err(format!(
                                "{context}: returns field {j} eq without checking other fields"
                            ));
                        }
                    }
                    other => {
                        return Err(format!("{context}: unexpected return value {other:?}"));
                    }
                }
            }
            other => {
                return Err(format!("{context}: unexpected terminator {other:?}"));
            }
        }
    }

    if paths_checked == 0 {
        return Err(format!("{context}: no return paths verified"));
    }
    Ok(())
}

pub(in crate::extract) fn local_option_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    clone_did: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(LocalCallTarget<'tcx>, ir::Ty, ir::Ty)>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(clone_trait) = tcx.lang_items().get(rustc_hir::LangItem::Clone) else {
        return Ok(None);
    };
    if core_def_path(tcx, clone_did).as_deref() != Some("core::clone::Clone::clone")
        || clone_trait.is_local()
        || clone_trait.krate != core_crate
        || tcx.parent(clone_did) != clone_trait
    {
        return Ok(None);
    }
    let Some(self_raw) = fn_args.first().and_then(|a| a.as_type()) else {
        return Ok(None);
    };
    let ty::Adt(opt_adt, opt_args) = *self_raw.kind() else {
        return Ok(None);
    };
    if tcx.lang_items().option_type() != Some(opt_adt.did()) || opt_args.len() != 1 {
        return Ok(None);
    }
    let Some(inner_raw) = opt_args[0].as_type() else {
        return Ok(None);
    };
    let ty::Adt(inner_adt, _) = *inner_raw.kind() else {
        return Ok(None);
    };
    if !inner_adt.did().is_local() || inner_adt.variants().is_empty() {
        return Ok(None);
    }
    let context = format!("`Option<{inner_raw:?}>::clone`");
    let impl_method_did = match ty::Instance::try_resolve(tcx, typing_env, clone_did, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), .. })) => d,
        _ => return Err(format!("{context} does not resolve to an item")),
    };
    if impl_method_did.is_local() || impl_method_did.krate != core_crate {
        return Err(format!("{context} does not resolve to sysroot core"));
    }
    let Some(impl_did) = tcx.impl_of_assoc(impl_method_did) else {
        return Err(format!("{context}: resolved method lacks parent impl"));
    };
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(clone_did)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != clone_trait
        || tcx.intrinsic(impl_method_did).is_some()
    {
        return Err(format!("{context}: resolved method does not implement Clone"));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let opt_ty = ty(tcx, self_raw)?;
    let inner_ty = ty(tcx, inner_raw)?;
    if opt_ty.adt_option_payload() != Some(&inner_ty) {
        return Ok(None);
    }
    let inner_args = tcx.mk_args(&[inner_raw.into()]);
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, clone_did, inner_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), .. })) => d,
        _ => return Err(format!("{context}: `{inner_raw:?}::clone` does not resolve to an item")),
    };
    let Some(local) = resolved.as_local() else {
        return Err(format!("{context}: `{inner_raw:?}::clone` is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!("{context}: `{inner_raw:?}::clone` is not a method"));
    }
    let target = if !is_uninstantiated_callable(tcx, resolved) {
        let path = item_identity(tcx, resolved);
        LocalCallTarget::Instance(generic_call_instance(tcx, clone_did, inner_args, &path)?)
    } else {
        LocalCallTarget::Def(local)
    };
    Ok(Some((target, opt_ty, inner_ty)))
}

pub(in crate::extract) fn local_option_partial_eq<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(LocalCallTarget<'tcx>, ir::Ty, ir::Ty, bool)>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(peq_trait) = tcx.lang_items().get(rustc_hir::LangItem::PartialEq) else {
        return Ok(None);
    };
    let is_ne = match core_def_path(tcx, def_id).as_deref() {
        Some("core::cmp::PartialEq::eq") => false,
        Some("core::cmp::PartialEq::ne") => true,
        _ => return Ok(None),
    };
    if peq_trait.is_local() || peq_trait.krate != core_crate || tcx.parent(def_id) != peq_trait {
        return Ok(None);
    }
    let (Some(self_raw), Some(rhs_raw)) =
        (fn_args.first().and_then(|a| a.as_type()), fn_args.get(1).and_then(|a| a.as_type()))
    else {
        return Ok(None);
    };
    if self_raw != rhs_raw {
        return Ok(None);
    }
    let ty::Adt(opt_adt, opt_args) = *self_raw.kind() else {
        return Ok(None);
    };
    if tcx.lang_items().option_type() != Some(opt_adt.did()) || opt_args.len() != 1 {
        return Ok(None);
    }
    let Some(inner_raw) = opt_args[0].as_type() else {
        return Ok(None);
    };
    let ty::Adt(inner_adt, _) = *inner_raw.kind() else {
        return Ok(None);
    };
    if !inner_adt.did().is_local() || inner_adt.variants().is_empty() {
        return Ok(None);
    }
    let method_name = if is_ne { "ne" } else { "eq" };
    let context = format!("`Option<{inner_raw:?}>::{method_name}`");
    let resolved_opt = match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), .. })) => d,
        _ => return Err(format!("{context} does not resolve to an item")),
    };
    if resolved_opt.is_local() || resolved_opt.krate != core_crate {
        return Err(format!("{context} does not resolve to sysroot core"));
    }
    if !(is_ne && resolved_opt == def_id) {
        let Some(impl_did) = tcx.impl_of_assoc(resolved_opt) else {
            return Err(format!("{context}: resolved method lacks parent impl"));
        };
        if tcx.associated_item(resolved_opt).trait_item_def_id() != Some(def_id)
            || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != peq_trait
            || tcx.intrinsic(resolved_opt).is_some()
        {
            return Err(format!("{context}: resolved method does not implement PartialEq"));
        }
        codegen_attrs_for_def(tcx, resolved_opt, false)?;
    }
    let opt_ty = ty(tcx, self_raw)?;
    let inner_ty = ty(tcx, inner_raw)?;
    if opt_ty.adt_option_payload() != Some(&inner_ty) {
        return Ok(None);
    }
    let eq_did = if is_ne {
        tcx.associated_item_def_ids(peq_trait)
            .iter()
            .copied()
            .find(|did| tcx.item_name(*did) == rustc_span::sym::eq)
            .filter(|did| core_def_path(tcx, *did).as_deref() == Some("core::cmp::PartialEq::eq"))
            .ok_or("core::cmp::PartialEq::eq is missing")?
    } else {
        def_id
    };
    let inner_args = tcx.mk_args(&[inner_raw.into(), inner_raw.into()]);
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, eq_did, inner_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), .. })) => d,
        _ => return Err(format!("{context}: `{inner_raw:?}::eq` does not resolve to an item")),
    };
    let Some(local) = resolved.as_local() else {
        return Err(format!("{context}: `{inner_raw:?}::eq` is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!("{context}: `{inner_raw:?}::eq` is not a method"));
    }
    let target = if !is_uninstantiated_callable(tcx, resolved) {
        let path = item_identity(tcx, resolved);
        LocalCallTarget::Instance(generic_call_instance(tcx, eq_did, inner_args, &path)?)
    } else {
        LocalCallTarget::Def(local)
    };
    Ok(Some((target, opt_ty, inner_ty, is_ne)))
}

pub(in crate::extract) fn ref_forwarded_local_partial_eq<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<RefForwardedPartialEq<'tcx>>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(peq_trait) = tcx.lang_items().get(rustc_hir::LangItem::PartialEq) else {
        return Ok(None);
    };
    let is_ne = match core_def_path(tcx, def_id).as_deref() {
        Some("core::cmp::PartialEq::eq") => false,
        Some("core::cmp::PartialEq::ne") => true,
        _ => return Ok(None),
    };
    if peq_trait.is_local() || peq_trait.krate != core_crate || tcx.parent(def_id) != peq_trait {
        return Ok(None);
    }
    let (Some(self_raw), Some(rhs_raw)) =
        (fn_args.first().and_then(|a| a.as_type()), fn_args.get(1).and_then(|a| a.as_type()))
    else {
        return Ok(None);
    };
    let (ty::Ref(_, pointee, Mutability::Not), ty::Ref(_, rhs_pointee, Mutability::Not)) =
        (*self_raw.kind(), *rhs_raw.kind())
    else {
        return Ok(None);
    };
    let ty::Adt(adt, _) = *pointee.kind() else {
        return Ok(None);
    };
    if !adt.did().is_local() {
        return Ok(None);
    }
    let method_name = if is_ne { "ne" } else { "eq" };
    let context = format!("PartialEq::{method_name} on &{pointee:?}");
    // Zero-variant enums lower to `ir::Ty::Never`, which `RefPartialEq` does
    // not admit (matching `default_partial_eq_ne` and `ir/body.rs`).
    if pointee != rhs_pointee || adt.variants().is_empty() {
        return Err(format!("{context} against &{rhs_pointee:?} is unsupported"));
    }
    let (impl_method_did, impl_args) =
        match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), args })) => {
                (resolved, args)
            }
            _ => return Err(format!("{context} does not resolve to an item")),
        };
    if impl_method_did.is_local() || impl_method_did.krate != core_crate {
        return Err(format!("{context} does not resolve to sysroot core"));
    }
    let Some(impl_did) = tcx.impl_of_assoc(impl_method_did) else {
        return Err(format!("{context}: resolved method lacks parent impl"));
    };
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(def_id)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != peq_trait
        || tcx.intrinsic(impl_method_did).is_some()
    {
        return Err(format!("{context}: resolved method does not implement PartialEq"));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let inner_args = verify_sysroot_ref_forwarding_shape(
        tcx,
        typing_env,
        impl_method_did,
        impl_args,
        def_id,
        &context,
    )?;
    if inner_args.first().and_then(|a| a.as_type()) != Some(pointee)
        || inner_args.get(1).and_then(|a| a.as_type()) != Some(pointee)
    {
        return Err(format!("{context}: forwarded to unexpected arguments {inner_args:?}"));
    }
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, def_id, inner_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) => resolved,
        _ => return Err(format!("{context}: forwarded call does not resolve to an item")),
    };
    if is_ne && resolved == def_id {
        return default_partial_eq_ne(tcx, typing_env, def_id, inner_args)?
            .map(|eq| Some(RefForwardedPartialEq::Ne(eq)))
            .ok_or_else(|| format!("{context}: provided ne is unsupported"));
    }
    let Some(local) = resolved.as_local() else {
        return Err(format!("{context}: forwarded call is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!("{context}: forwarded call is not a method"));
    }
    if !is_uninstantiated_callable(tcx, resolved) {
        let path = item_identity(tcx, resolved);
        let instance = generic_call_instance(tcx, def_id, inner_args, &path)?;
        return Ok(Some(RefForwardedPartialEq::Call(LocalCallTarget::Instance(instance))));
    }
    Ok(Some(RefForwardedPartialEq::Call(LocalCallTarget::Def(local))))
}

/// Recognize `core::cmp::PartialEq::ne` on a crate-local admitted enum,
/// struct, payload enum, or self-recursive type whose `PartialEq` impl does
/// not override `ne`, returning that impl's `eq` item or monomorphic instance.
///
/// The provided method's body is `!self.eq(other)`, so the call executes the
/// impl's `eq` and negates the result; `Trusted.MirAst.TerminatorKind.callNe`
/// models exactly that. `Instance::try_resolve` "is used to find the precise
/// code that will run for a trait method invocation, if known"; both `ne`
/// (to its provided body) and `eq` (to a crate-local function item) must
/// resolve, and `eq` must satisfy the same restrictions as an intra-crate
/// callee ([`local_trait_impl_callee`]: either an uninstantiated method or a
/// concrete monomorphic instance of a generic impl method). A call that
/// resolves to an overriding crate-local `ne` is captured as an ordinary call
/// by [`local_trait_impl_callee`] instead.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L257-L265
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L476
pub(in crate::extract) fn default_partial_eq_ne<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<LocalCallTarget<'tcx>>> {
    if core_def_path(tcx, def_id).as_deref() != Some("core::cmp::PartialEq::ne") {
        return Ok(None);
    }
    let (Some(self_raw), Some(rhs_raw)) =
        (fn_args.first().and_then(|a| a.as_type()), fn_args.get(1).and_then(|a| a.as_type()))
    else {
        return Ok(None);
    };
    let ty::Adt(adt, _) = *self_raw.kind() else {
        return Ok(None);
    };
    if !adt.did().is_local() {
        return Ok(None);
    }
    if self_raw != rhs_raw
        || !matches!(
            ty(tcx, self_raw)?,
            ir::Ty::Enum(_) | ir::Ty::Struct(_) | ir::Ty::AdtEnum(_) | ir::Ty::RecAdt { .. }
        )
    {
        return Err(format!("PartialEq::ne between {self_raw:?} and {rhs_raw:?} is unsupported"));
    }
    // The call must execute the provided `ne` itself, not an override.
    if !matches!(
        ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args),
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) if resolved == def_id
    ) {
        return Err(format!("PartialEq::ne on {self_raw:?} does not resolve to its default body"));
    }
    let eq_did = tcx
        .associated_item_def_ids(tcx.parent(def_id))
        .iter()
        .copied()
        .find(|did| tcx.item_name(*did) == rustc_span::sym::eq)
        .filter(|did| core_def_path(tcx, *did).as_deref() == Some("core::cmp::PartialEq::eq"))
        .ok_or("core::cmp::PartialEq::eq is missing")?;
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, eq_did, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) => resolved,
        _ => return Err(format!("PartialEq::eq on {self_raw:?} does not resolve to an item")),
    };
    let Some(local) = resolved.as_local() else {
        return Err(format!("PartialEq::eq on {self_raw:?} is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!("PartialEq::eq on {self_raw:?} is not a method"));
    }
    if !is_uninstantiated_callable(tcx, resolved) {
        let path = item_identity(tcx, resolved);
        let instance = generic_call_instance(tcx, eq_did, fn_args, &path)?;
        return Ok(Some(LocalCallTarget::Instance(instance)));
    }
    Ok(Some(LocalCallTarget::Def(local)))
}

/// Recognize `PartialOrd`'s provided `lt`, `le`, `gt`, or `ge` on a
/// crate-local admitted enum, struct, payload enum, or self-recursive type
/// `A` (`Self = Rhs = A`) whose `PartialOrd` impl does not override the
/// method, returning that impl's `partial_cmp` target and the method's
/// `(greater, or_equal)` ([`ir::CallVia::PartialOrd`]).
///
/// The provided bodies are
/// `self.partial_cmp(other).is_some_and(Ordering::is_*)`, so the call
/// executes the impl's `partial_cmp` and maps its result to a `bool`, which
/// `Trusted.MirAst.CallVia.partialOrd` models. As for
/// [`default_partial_eq_ne`], both the provided method (to its own body) and
/// `partial_cmp` (to a crate-local function item) must resolve, and
/// `partial_cmp` must satisfy the restrictions on an intra-crate callee
/// ([`local_trait_impl_callee`]: either an uninstantiated method or a
/// concrete monomorphic instance of a generic impl method). A call that
/// resolves to an overriding crate-local method is captured as an ordinary
/// call by [`local_trait_impl_callee`] instead.
/// [`verify_provided_partial_ord_mir`] checks the provided body.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L1410-L1466
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L476
pub(crate) fn default_partial_ord<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(LocalCallTarget<'tcx>, bool, bool)>> {
    let (greater, or_equal, cmp_op) = match core_def_path(tcx, def_id).as_deref() {
        Some("core::cmp::PartialOrd::lt") => (false, false, mir::BinOp::Lt),
        Some("core::cmp::PartialOrd::le") => (false, true, mir::BinOp::Le),
        Some("core::cmp::PartialOrd::gt") => (true, false, mir::BinOp::Gt),
        Some("core::cmp::PartialOrd::ge") => (true, true, mir::BinOp::Ge),
        _ => return Ok(None),
    };
    let (Some(self_raw), Some(rhs_raw)) =
        (fn_args.first().and_then(|a| a.as_type()), fn_args.get(1).and_then(|a| a.as_type()))
    else {
        return Ok(None);
    };
    let ty::Adt(adt, _) = *self_raw.kind() else {
        return Ok(None);
    };
    if !adt.did().is_local() {
        return Ok(None);
    }
    let context = format!("PartialOrd comparison on {self_raw:?}");
    if self_raw != rhs_raw
        || !matches!(
            ty(tcx, self_raw)?,
            ir::Ty::Enum(_) | ir::Ty::Struct(_) | ir::Ty::AdtEnum(_) | ir::Ty::RecAdt { .. }
        )
    {
        return Err(format!("PartialOrd between {self_raw:?} and {rhs_raw:?} is unsupported"));
    }
    // The call must execute the provided method itself, not an override.
    if !matches!(
        ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args),
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) if resolved == def_id
    ) {
        return Err(format!("{context} does not resolve to its default body"));
    }
    let cmp_did = tcx
        .associated_item_def_ids(tcx.parent(def_id))
        .iter()
        .copied()
        .find(|did| tcx.item_name(*did) == rustc_span::sym::partial_cmp)
        .filter(|did| {
            core_def_path(tcx, *did).as_deref() == Some("core::cmp::PartialOrd::partial_cmp")
        })
        .ok_or("core::cmp::PartialOrd::partial_cmp is missing")?;
    verify_provided_partial_ord_mir(tcx, typing_env, def_id, fn_args, cmp_did, cmp_op, &context)?;
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, cmp_did, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) => resolved,
        _ => return Err(format!("{context}: partial_cmp does not resolve to an item")),
    };
    let Some(local) = resolved.as_local() else {
        return Err(format!("{context}: partial_cmp is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!("{context}: partial_cmp is not a method"));
    }
    if !is_uninstantiated_callable(tcx, resolved) {
        let path = item_identity(tcx, resolved);
        let instance = generic_call_instance(tcx, cmp_did, fn_args, &path)?;
        return Ok(Some((LocalCallTarget::Instance(instance), greater, or_equal)));
    }
    Ok(Some((LocalCallTarget::Def(local), greater, or_equal)))
}

/// Verify that sysroot `core`'s `instance_mir` of `PartialOrd`'s provided
/// `method_did` (one of `lt`, `le`, `gt`, `ge`) is
/// `self.partial_cmp(other).is_some_and(Ordering::is_*)` with
/// `Option::is_some_and` and `Ordering::is_*` inlined, as the pinned `core`
/// ships it (`library/core/src/cmp.rs:481-540,1410-1466`,
/// `library/core/src/option.rs:658-663`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// ```text
/// bb0: r = <Self as PartialOrd<Rhs>>::partial_cmp(_1, _2) -> bb1
/// bb1: d = discriminant(r); switchInt(d) -> [0: none, 1: some, otherwise: bb3]
/// none: _0 = const false; goto -> ret
/// some: x = ((r as Some).0); y = discriminant(x); _0 = cmp_op(y, const 0_i8);
///       goto -> ret
/// bb3: unreachable
/// ret: return
/// ```
///
/// `partial_cmp` must be `cmp_did` with the generic arguments `fn_args`.
pub(in crate::extract) fn verify_provided_partial_ord_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    method_did: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
    cmp_did: DefId,
    cmp_op: mir::BinOp,
    context: &str,
) -> Result<()> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(method_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 6
    {
        return Err(format!("{context}: unexpected provided PartialOrd MIR shape"));
    }
    let shape_err = |what: &str| format!("{context}: provided PartialOrd MIR {what}");
    let block = |bb: mir::BasicBlock| -> Result<&mir::BasicBlockData<'tcx>> {
        let data = &body.basic_blocks[bb];
        if data.is_cleanup {
            return Err(shape_err("has a cleanup block"));
        }
        Ok(data)
    };
    // The statements of a block other than `Nop` and storage markers of
    // temporaries.
    let effects = |data: &'tcx mir::BasicBlockData<'tcx>| -> Vec<&'tcx mir::StatementKind<'tcx>> {
        data.statements
            .iter()
            .map(|stmt| &stmt.kind)
            .filter(|kind| !is_sysroot_pure_noop_stmt(kind))
            .collect()
    };
    let terminator =
        |data: &'tcx mir::BasicBlockData<'tcx>| -> Result<&'tcx mir::TerminatorKind<'tcx>> {
            data.terminator
                .as_ref()
                .map(|t| &t.kind)
                .ok_or_else(|| shape_err("lacks a terminator"))
        };
    let temp = |place: &mir::Place<'_>| -> Option<mir::Local> {
        (place.projection.is_empty() && place.local.as_u32() > 2).then_some(place.local)
    };
    let reads_temp = |op: &mir::Operand<'_>, local: mir::Local| match op {
        mir::Operand::Copy(place) | mir::Operand::Move(place) => temp(place) == Some(local),
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => false,
    };
    let is_const = |op: &mir::Operand<'tcx>, expected: ty::Ty<'tcx>, bits: u128| match op {
        mir::Operand::Constant(c) => match c.const_ {
            mir::Const::Val(value, cty) => {
                cty == expected
                    && value.try_to_scalar_int().is_some_and(|s| s.to_bits_unchecked() == bits)
            }
            _ => false,
        },
        mir::Operand::Copy(_) | mir::Operand::Move(_) | mir::Operand::RuntimeChecks(_) => false,
    };

    // bb0: `r = <Self as PartialOrd<Rhs>>::partial_cmp(_1, _2) -> b1`.
    let entry = block(mir::START_BLOCK)?;
    if !effects(entry).is_empty() {
        return Err(shape_err("computes before calling partial_cmp"));
    }
    let mir::TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(b1),
        unwind,
        call_source,
        ..
    } = terminator(entry)?
    else {
        return Err(shape_err("does not start with a returning call"));
    };
    check_call_source(*call_source)?;
    if matches!(unwind, mir::UnwindAction::Cleanup(_)) {
        return Err(shape_err("has a cleanup unwind"));
    }
    let Some(r) = temp(destination) else {
        return Err(shape_err("calls partial_cmp into an unexpected place"));
    };
    if args.len() != 2
        || !is_arg_local_operand(&args[0].node, 1)
        || !is_arg_local_operand(&args[1].node, 2)
    {
        return Err(shape_err("calls partial_cmp with unexpected arguments"));
    }
    let mir::Operand::Constant(const_op) = func else {
        return Err(shape_err("calls indirectly"));
    };
    let ty::FnDef(callee, poly_args) = *const_op.const_.ty().kind() else {
        return Err(shape_err("calls a non-FnDef"));
    };
    let call_args = tcx
        .try_normalize_erasing_regions(
            typing_env,
            ty::EarlyBinder::bind(poly_args).instantiate(tcx, fn_args),
        )
        .map_err(|_| shape_err("has partial_cmp arguments that do not normalize"))?;
    if callee != cmp_did || call_args != fn_args {
        return Err(shape_err("calls something other than partial_cmp(self, other)"));
    }

    // b1: `d = discriminant(r); switchInt(d) -> [0: none, 1: some, otherwise]`.
    let switch = block(*b1)?;
    let [mir::StatementKind::Assign(assign)] = effects(switch)[..] else {
        return Err(shape_err("does not read the Option discriminant once"));
    };
    let (d_place, rv) = &**assign;
    let (Some(d), mir::Rvalue::Discriminant(r_place)) = (temp(d_place), rv) else {
        return Err(shape_err("does not read the Option discriminant"));
    };
    if temp(r_place) != Some(r) {
        return Err(shape_err("reads another discriminant"));
    }
    let mir::TerminatorKind::SwitchInt { discr, targets } = terminator(switch)? else {
        return Err(shape_err("does not switch on the Option discriminant"));
    };
    let arms: Vec<(u128, mir::BasicBlock)> = targets.iter().collect();
    let [(0, none_bb), (1, some_bb)] = arms[..] else {
        return Err(shape_err("switches on unexpected values"));
    };
    if !reads_temp(discr, d) {
        return Err(shape_err("switches on another value"));
    }

    // otherwise: `unreachable`.
    let other = block(targets.otherwise())?;
    if !effects(other).is_empty()
        || !matches!(terminator(other)?, mir::TerminatorKind::Unreachable)
    {
        return Err(shape_err("has a reachable otherwise arm"));
    }

    // none: `_0 = const false; goto -> ret`.
    let none = block(none_bb)?;
    let [mir::StatementKind::Assign(assign)] = effects(none)[..] else {
        return Err(shape_err("None arm does not assign once"));
    };
    let (dst, rv) = &**assign;
    let mir::Rvalue::Use(value, _) = rv else {
        return Err(shape_err("None arm does not assign a constant"));
    };
    if dst.local != mir::RETURN_PLACE
        || !dst.projection.is_empty()
        || !is_const(value, tcx.types.bool, 0)
    {
        return Err(shape_err("None arm does not return false"));
    }
    let mir::TerminatorKind::Goto { target: ret_bb } = terminator(none)? else {
        return Err(shape_err("None arm does not continue"));
    };

    // some: `x = ((r as Some).0); y = discriminant(x); _0 = cmp_op(y, 0_i8)`.
    let some = block(some_bb)?;
    let [
        mir::StatementKind::Assign(read_some),
        mir::StatementKind::Assign(read_discr),
        mir::StatementKind::Assign(compare),
    ] = effects(some)[..]
    else {
        return Err(shape_err("Some arm has an unexpected shape"));
    };
    let (x_place, rv) = &**read_some;
    let (Some(x), mir::Rvalue::Use(mir::Operand::Copy(payload) | mir::Operand::Move(payload), _)) =
        (temp(x_place), rv)
    else {
        return Err(shape_err("Some arm does not read the payload"));
    };
    let is_some_payload = payload.local == r
        && matches!(
            payload.projection.as_slice(),
            [mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _)]
                if variant.as_u32() == 1 && field.as_u32() == 0
        );
    if !is_some_payload {
        return Err(shape_err("Some arm reads another place"));
    }
    let (y_place, rv) = &**read_discr;
    let (Some(y), mir::Rvalue::Discriminant(x_read)) = (temp(y_place), rv) else {
        return Err(shape_err("Some arm does not read the Ordering discriminant"));
    };
    if temp(x_read) != Some(x) {
        return Err(shape_err("Some arm reads another discriminant"));
    }
    let (dst, rv) = &**compare;
    let mir::Rvalue::BinaryOp(op, operands) = rv else {
        return Err(shape_err("Some arm does not compare"));
    };
    if dst.local != mir::RETURN_PLACE
        || !dst.projection.is_empty()
        || *op != cmp_op
        || !reads_temp(&operands.0, y)
        || !is_const(&operands.1, tcx.types.i8, 0)
    {
        return Err(shape_err("Some arm does not compare the Ordering with zero"));
    }
    if !matches!(terminator(some)?, mir::TerminatorKind::Goto { target } if *target == *ret_bb) {
        return Err(shape_err("Some arm does not join the None arm"));
    }

    // ret: `return`.
    let ret = block(*ret_bb)?;
    if !effects(ret).is_empty() || !matches!(terminator(ret)?, mir::TerminatorKind::Return) {
        return Err(shape_err("does not return"));
    }
    Ok(())
}
