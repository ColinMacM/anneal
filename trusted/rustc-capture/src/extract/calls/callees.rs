// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Collection of crate-local callee identities from MIR call terminators.

use std::collections::BTreeSet;

use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};

use crate::extract::generics::{instance_identity, item_identity};

/// Collect intra-crate static callable identities from a `ty::FnDef` operand
/// type for Tarjan SCC condensation. External (`!is_local()`) or non-`FnDef`
/// types insert nothing.
///
/// Matches the pinned `rustc` representation:
/// - `TyKind::FnDef(I::FunctionId, I::GenericArgs)` holds "the anonymous type
///   of a function declaration/definition" where "each function has a unique
///   type" paired with its generic arguments:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L156-L168
/// - `Instance::try_resolve` "resolves a `(def_id, args)` pair to an
///   (optional) instance" ("returns `Ok(None)` if we cannot resolve `Instance`
///   to a specific instance"):
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L502
/// - The resolved `Instance` pairs `def: InstanceKind<'tcx>` and
///   `args: GenericArgsRef<'tcx>`, with `Instance::def_id` delegating to
///   `InstanceKind::def_id`:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L33-L36
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L239-L262
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L466-L469
/// - Monomorphized callee identities use `tcx.def_path_str_with_args` with
///   trimming and visible-path shortcuts disabled, matching
///   `instance_path`/`item_identity`:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2195-L2209
pub(in crate::extract) fn collect_local_callee_identities<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    out: &mut BTreeSet<String>,
) {
    let ty::FnDef(def_id, args) = *raw_ty.kind() else {
        return;
    };
    if !args.has_non_region_param()
        && !args.has_non_region_infer()
        && !args.references_error()
        && let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, args)
    {
        // A `FnOnce` call on a `Fn`/`FnMut` closure resolves to a
        // `ClosureOnceShim` whose `def_id()` is `core::ops::FnOnce::call_once`
        // (non-local) while `args[0]` carries the local closure type; record
        // the closure body's `item_identity` so sharding sees the callee edge.
        if let ty::InstanceKind::ClosureOnceShim { .. } = inst.def {
            if let Some(self_ty) = inst.args.first().and_then(|arg| arg.as_type())
                && let ty::Closure(closure_def, _) = *self_ty.kind()
                && closure_def.is_local()
            {
                out.insert(item_identity(tcx, closure_def));
            }
            return;
        }
        if !inst.def_id().is_local()
            && !crate::mir_shared::is_admitted_core_combinator(tcx, inst.def_id())
        {
            return;
        }
        if matches!(tcx.def_kind(inst.def_id()), rustc_hir::def::DefKind::Closure) {
            out.insert(item_identity(tcx, inst.def_id()));
            return;
        }
        let lifetime_only = inst
            .args
            .iter()
            .all(|arg| matches!(arg.kind(), ty::GenericArgKind::Lifetime(_)));
        if lifetime_only {
            // Uninstantiated capture (`body_inner` with `instance: None`)
            // admits local defs whose generics are purely lifetimes under
            // `item_identity` (named `'a`), whereas explicit `--instantiate`
            // captures record `instance_identity` (erased `'_`). Emit the
            // item identity unconditionally and also the instance identity
            // when lifetime args are present so either form matches.
            out.insert(item_identity(tcx, inst.def_id()));
            if !inst.args.is_empty() {
                out.insert(instance_identity(tcx, inst));
            }
        } else {
            out.insert(instance_identity(tcx, inst));
        }
        return;
    }
    if def_id.is_local()
        && args.iter().all(|arg| matches!(arg.kind(), ty::GenericArgKind::Lifetime(_)))
    {
        out.insert(item_identity(tcx, def_id));
    }
}

pub(in crate::extract) fn collect_operand_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    op: &mir::Operand<'tcx>,
    out: &mut BTreeSet<String>,
) {
    collect_local_callee_identities(tcx, typing_env, op.ty(body, tcx), out);
}

/// Sharded captures permute `Captured.program.bodies` into canonical
/// callee-first Tarjan-SCC order while keeping `Program.entryDefId = 0`, so
/// sharded crates must identify verified items by `Body.identity`.
///
/// Exhaustive MIR call-site matching follows pinned `rust-lang/rust`
/// (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
/// - `StatementKind::Assign`: "Assign statements roughly correspond to an
///   assignment in Rust proper (`x = ...`)":
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L305-L335
/// - `Rvalue::{Use, Repeat, Cast, BinaryOp, UnaryOp, Aggregate,
///   WrapUnsafeBinder}` cover operand-bearing right-hand sides;
///   reference/discriminant/layout rvalues hold `Place`/`DefId` values rather
///   than `Operand` function items:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1488
/// - `TerminatorKind::Call { func, args, .. }`: "evaluates the `func` operand
///   and the arguments, and starts execution of the referred to function";
///   `SwitchInt { discr, .. }`, `TailCall { func, args, .. }`,
///   `Assert { cond, .. }`, and `Yield { value, .. }` carry direct operands,
///   while `Drop`, `InlineAsm` (rejected by `extract::terminator`; any
///   `InlineAsmOperand::SymFn` symbol is not a direct MIR `Call` edge), and
///   control-flow-only terminators are skipped:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L692-L981
///
/// Callee edges are purely SCC-partitioning and topological-ordering hints;
/// indirect `fn()` calls or unmodeled aggregates cannot alter
/// `ProgramVerified` theorem meaning because every captured body is verified.
pub(in crate::extract) fn collect_block_callees<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    block: &mir::BasicBlockData<'tcx>,
    out: &mut BTreeSet<String>,
) {
    for stmt in &block.statements {
        match &stmt.kind {
            mir::StatementKind::Assign(assign) => match &assign.1 {
                mir::Rvalue::Use(op, _)
                | mir::Rvalue::Repeat(op, _)
                | mir::Rvalue::UnaryOp(_, op)
                | mir::Rvalue::Cast(_, op, _)
                | mir::Rvalue::WrapUnsafeBinder(op, _) => {
                    collect_operand_callee(tcx, typing_env, body, op, out);
                }
                mir::Rvalue::BinaryOp(_, pair) => {
                    collect_operand_callee(tcx, typing_env, body, &pair.0, out);
                    collect_operand_callee(tcx, typing_env, body, &pair.1, out);
                }
                mir::Rvalue::Aggregate(_, ops) => {
                    for op in ops {
                        collect_operand_callee(tcx, typing_env, body, op, out);
                    }
                }
                mir::Rvalue::Ref(..)
                | mir::Rvalue::ThreadLocalRef(..)
                | mir::Rvalue::RawPtr(..)
                | mir::Rvalue::Discriminant(..)
                | mir::Rvalue::CopyForDeref(..)
                | mir::Rvalue::Reborrow(..) => {}
            },
            mir::StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                mir::NonDivergingIntrinsic::Assume(cond) => {
                    collect_operand_callee(tcx, typing_env, body, cond, out);
                }
                mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                    collect_operand_callee(tcx, typing_env, body, &cno.src, out);
                    collect_operand_callee(tcx, typing_env, body, &cno.dst, out);
                    collect_operand_callee(tcx, typing_env, body, &cno.count, out);
                }
            },
            _ => {}
        }
    }
    if let Some(term) = &block.terminator {
        match &term.kind {
            mir::TerminatorKind::Call { func, args, .. }
            | mir::TerminatorKind::TailCall { func, args, .. } => {
                collect_operand_callee(tcx, typing_env, body, func, out);
                for arg in args {
                    collect_operand_callee(tcx, typing_env, body, &arg.node, out);
                }
            }
            mir::TerminatorKind::SwitchInt { discr, .. } => {
                collect_operand_callee(tcx, typing_env, body, discr, out);
            }
            mir::TerminatorKind::Assert { cond, .. } => {
                collect_operand_callee(tcx, typing_env, body, cond, out);
            }
            mir::TerminatorKind::Yield { value, .. } => {
                collect_operand_callee(tcx, typing_env, body, value, out);
            }
            mir::TerminatorKind::Goto { .. }
            | mir::TerminatorKind::UnwindResume
            | mir::TerminatorKind::UnwindTerminate(..)
            | mir::TerminatorKind::Return
            | mir::TerminatorKind::Unreachable
            | mir::TerminatorKind::Drop { .. }
            | mir::TerminatorKind::CoroutineDrop
            | mir::TerminatorKind::FalseEdge { .. }
            | mir::TerminatorKind::FalseUnwind { .. }
            | mir::TerminatorKind::InlineAsm { .. } => {}
        }
    }
}
