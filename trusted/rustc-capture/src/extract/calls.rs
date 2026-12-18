// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

mod box_clone;
mod callees;
mod cell_map_split;
mod core_ops;
mod core_paths;
mod non_null;
mod panic_format;
mod partial_eq_ord;
mod sysroot_num;
mod sysroot_traits;

use rustc_abi::ExternAbi;
use rustc_hir::def::DefKind;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::ctfe;
use crate::ir;

use super::atomic::check_core_call;
use super::closures::{ClosureTemps, closure_call, fn_def_fn_trait_call};
use super::drops::{
    UnwindMode, check_drop_glue_tree, elaborate_drop, lower_validated_drop_terminator,
    map_unwind_terminate_reason, model_needs_drop_ignoring_manually_drop, unwind_action,
    unwind_terminate_terminator, verify_sysroot_mem_drop_mir,
};
use super::generics::{
    LocalCallTarget, canonical_def_path, generic_call_instance, instance_slot,
    is_uninstantiated_callable, item_identity,
};
use super::places::{local, place};
use super::rvalues::{bin_op, operand, operand_with_fn_ptrs};
use super::types::{current_aliasing_mode, ty};
use super::{CalleeRef, FnPtrCollector, RawTerminator, Result};

pub(super) use self::box_clone::*;
pub(super) use self::callees::*;
pub(super) use self::cell_map_split::*;
pub(super) use self::core_ops::*;
pub(crate) use self::core_paths::*;
pub(crate) use self::non_null::check_non_null_rvalue;
pub(super) use self::non_null::*;
pub(crate) use self::panic_format::{PanicFormatErasure, compute_panic_format_erasure};
pub(crate) use self::partial_eq_ord::{default_partial_ord, verify_structural_partial_eq_ty};
pub(super) use self::partial_eq_ord::*;
pub(super) use self::sysroot_num::*;
pub(crate) use self::sysroot_traits::verify_sysroot_ref_forwarding_shape;
pub(super) use self::sysroot_traits::*;

// RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
/// Fail closed on `TerminatorKind::Call` with `CallSource::Use` before any
/// future `Call` lowering can run.
///
/// Under `#![feature(ergonomic_clones)]`, `rustc_codegen_ssa` runs
/// `optimize_use_clone` after `Runtime(PostCleanup)` capture (`"Replace
/// `clone` calls that come from `use` statements with direct copies if
/// possible."`), which can rewrite `CallSource::Use` calls on `&T` (`T: Copy`)
/// to bitwise copies even when `<T as Clone>::clone` is non-trivial, diverging
/// from captured MIR and Miri.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L217-L224
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L350-L407
pub(super) fn check_call_source(call_source: mir::CallSource) -> Result<()> {
    match call_source {
        mir::CallSource::Use => Err(
            "CallSource::Use call terminators are unsupported: post-capture \
             optimize_use_clone may rewrite Clone::clone to a bitwise copy \
             for Copy types, diverging from captured MIR"
                .into(),
        ),
        mir::CallSource::Normal
        | mir::CallSource::OverloadedOperator
        | mir::CallSource::MatchCmp
        | mir::CallSource::Misc => Ok(()),
    }
}

/// Classify a direct call to a crate-local futex declaration as an
/// [`ir::FutexEff`] under `--concurrent` (`AliasingMode::ConcurrentV2`).
///
/// A callee is recognized by its definition path alone: it must be a
/// crate-local foreign item whose path is, or ends at a `::` boundary in,
/// `sys::futex::futex_wait` or `sys::futex::futex_wake`. Any other callee,
/// and every callee outside `--concurrent`, returns `Ok(None)` and takes the
/// ordinary call paths, which refuse a foreign call unless it is explicitly
/// stubbed.
///
/// A recognized callee must then be a non-generic, non-variadic
/// `extern "Rust"` declaration whose signature is exactly
/// `futex_wait(&Atomic<u32>, u32, Option<u64>) -> bool` or
/// `futex_wake(&Atomic<u32>) -> bool` ([`ir::FutexEff::arg_tys`]). A
/// recognized callee with any other signature is an error rather than
/// `Ok(None)`, so that an explicit stub cannot stand in for a futex
/// declaration whose shape the model does not describe.
fn os_sync_futex_eff<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    callee_did: DefId,
) -> Result<Option<ir::FutexEff>> {
    if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
        || !callee_did.is_local()
        || !tcx.is_foreign_item(callee_did)
    {
        return Ok(None);
    }
    let path = canonical_def_path(tcx, callee_did);
    let Some(eff) = futex_eff_for_path(&path) else {
        return Ok(None);
    };
    if !matches!(tcx.def_kind(callee_did), DefKind::Fn) {
        return Err(format!("futex declaration `{path}` is not a function"));
    }
    if !tcx.generics_of(callee_did).own_params.is_empty() {
        return Err(format!("generic futex declaration `{path}` is unsupported"));
    }
    let bound_sig = tcx.fn_sig(callee_did).instantiate_identity();
    let normalized_sig = tcx
        .try_normalize_erasing_regions(typing_env, bound_sig)
        .map_err(|_| format!("failed to normalize futex declaration signature for `{path}`"))?;
    let sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() {
        return Err(format!(
            "futex declaration `{path}` must be a non-variadic `extern \"Rust\"` function, got \
             ABI {:?}",
            sig.abi()
        ));
    }
    let arg_tys = sig.inputs().iter().map(|input| ty(tcx, *input)).collect::<Result<Vec<_>>>()?;
    let ret_ty = ty(tcx, sig.output())?;
    let expected = eff.arg_tys();
    if arg_tys != expected || ret_ty != ir::Ty::Bool {
        return Err(format!(
            "futex declaration `{path}` has signature {arg_tys:?} -> {ret_ty:?}, expected \
             {expected:?} -> Bool"
        ));
    }
    Ok(Some(eff))
}

/// Map a canonical definition path to the futex effect it names, matching
/// `sys::futex::futex_wait` and `sys::futex::futex_wake` either exactly or as
/// a suffix that starts at a `::` path-segment boundary.
pub(super) fn futex_eff_for_path(path: &str) -> Option<ir::FutexEff> {
    [
        ("sys::futex::futex_wait", ir::FutexEff::FutexWait),
        ("sys::futex::futex_wake", ir::FutexEff::FutexWake),
    ]
    .into_iter()
    .find(|(suffix, _)| {
        path.strip_suffix(suffix).is_some_and(|prefix| prefix.is_empty() || prefix.ends_with("::"))
    })
    .map(|(_, eff)| eff)
}

/// Whether the current crate has no crate-local `#[panic_handler]` so
/// admitted diverging `core::panicking::*` calls can lower to
/// [`ir::CoreCallOp::PanicAbort`].
///
/// Under `-Cpanic=abort`, `panic`, `panic_nounwind`, and literal-message
/// `panic_fmt` lower to `PanicAbort`. Under `-Cpanic=unwind`, only unwinding
/// panic entry points (`panic` and literal-message `panic_fmt`) lower to
/// `PanicAbort` so they follow their `unwind` edge; `panic_nounwind` stays
/// `Terminator::Unsupported` (because its MIR unwind edge is `Unreachable`,
/// which must not be misclassified as UB).
pub(super) fn admit_core_panicking_abort(tcx: TyCtxt<'_>) -> bool {
    !tcx.lang_items().iter().any(|(lang_item, def)| {
        def.is_local() && matches!(lang_item, rustc_hir::LangItem::PanicImpl)
    })
}

/// Whether `path` is an admitted diverging `core::panicking::*` call for the
/// current crate's panic strategy.
pub(super) fn is_admitted_panicking_call_path(tcx: TyCtxt<'_>, path: &str) -> bool {
    match path {
        "core::panicking::panic" => true,
        "core::panicking::panic_nounwind" => {
            tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
        }
        _ => false,
    }
}

/// Whether a diverging call is `core::hint::unreachable_unchecked()`, which
/// [`terminator`] lowers to `ir::Terminator::Unreachable`: "Reaching this
/// function is *Undefined Behavior*."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/hint.rs
///
/// The lowering needs no panic-strategy gate. The callee takes no operands
/// and never returns, so the lowering drops only the callee's own behavior,
/// and Lean's `.fault .undefined` permits any behavior there.
///
/// The callee must be the sysroot `core` function, with no generic arguments
/// and no operands, so that no other diverging call is lowered as undefined
/// behavior.
pub(super) fn is_unreachable_unchecked_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    func: &mir::Operand<'tcx>,
    arg_count: usize,
) -> bool {
    let Some((_, generic_args, path)) = direct_core_call_callee(tcx, func) else {
        return false;
    };
    path == "core::hint::unreachable_unchecked" && generic_args.is_empty() && arg_count == 0
}

/// `SwitchInt` evaluates its operand and selects an explicit or otherwise edge.
/// `Assert` "Evaluates the operand, which must have type `bool`. If it is not
/// equal to `expected`, initiates a panic." Its condition, expected value,
/// message kind, target, and [`unwind_action`] are preserved without
/// normalization.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L853-L870
/// `Unreachable` is retained because "Executing this terminator is UB."
/// Diverging calls (`TerminatorKind::Call { target: None, .. }`, e.g.
/// `zx_process_exit -> !` or `_start -> !`) never return to a continuation
/// block (`target` is "Where to go after this call returns. If none, the
/// call necessarily diverges."). Under `-Cpanic=abort` without a crate-local
/// `#[panic_handler]`, calls to `core::panicking::{panic, panic_nounwind}`
/// carrying a shared `&str` operand lower 1:1 to `ir::Terminator::CoreCall`
/// (`CoreCallOp::PanicAbort`) with that operand. A diverging
/// `core::hint::unreachable_unchecked()` call lowers to
/// `ir::Terminator::Unreachable` under either panic strategy
/// ([`is_unreachable_unchecked_call`]). Every other diverging call
/// (after [`check_call_source`], including `core::panicking::panic_fmt`)
/// lowers to `ir::Terminator::Unsupported`
/// (`Trusted.MirAst.TerminatorKind.unsupported`), which steps fail-closed to
/// `.fault .unsupported` in `Trusted.MirSemantics` if reachable while
/// permitting verified functions whose diverging guard branches are proved
/// unreachable.
/// Returning calls (`target: Some(_)`) without cleanup unwinds admit four
/// callee classes: intra-crate calls ([`RawTerminator::LocalCall`], direct or
/// dispatched to a crate-local impl by [`local_trait_impl_callee`]),
/// the provided `PartialEq::ne` on crate-local types
/// ([`default_partial_eq_ne`], [`RawTerminator::LocalCallNe`], Profile v2),
/// the closed [`ir::CoreCallOp`] table (Profile v2), and audited `core::num`
/// sysroot calls ([`verify_sysroot_num_call`], both profiles). A sysroot
/// `core` callee in the `CoreCallOp` table always lowers to `CoreCall`.
/// `Drop` is admitted in Profile v2 for unprojected locals and `*r`
/// dereferences (`r: &mut Vec<T>` or `&mut Box<P>`) whose drop glue contains
/// only `Vec`, `Box` (`Global` allocator), structs/tuples/arrays, and `Option`
/// over admitted owned data, with no user `Drop` impls, `ManuallyDrop`, or
/// self-recursive structs ([`check_drop_glue_tree`]). Under `-Cpanic=abort`, a
/// `Drop` of a struct whose whole drop glue is its crate-local `Drop::drop`
/// instead lowers to the call of that function
/// ([`direct_user_drop_callee`]).
/// `FalseEdge { real_target, .. }` and `FalseUnwind { real_target, .. }` are
/// operationally unconditional jumps to `real_target` ("At runtime this is
/// semantically just a goto"; `CleanupPostBorrowck` lowers both to `Goto`), so
/// capture lowers them to [`ir::Terminator::Goto`]. Indirect calls, other
/// generic or external callees, unwinds, tail calls, assembly, and other
/// terminators stay refused at capture time. `TerminatorKind::Call` runs
/// [`check_call_source`] first so `CallSource::Use` fails closed even for
/// diverging calls.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L918-L950
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs#L67-L74
///
/// Profile v2-only `Assert`s, `Drop`, the provided `ne`, and all `CoreCall`s
/// (both returning ops and diverging `PanicAbort`) select Profile v2;
/// `capture::collect` refuses both Profile v2 and `Assert`-bearing Profile v1
/// bodies under `--stdlib-crate`, where language items such as the `panic_*`
/// family would otherwise shape captured behavior. Admitting other returning
/// calls also widens what `capture.rs` must check under `--stdlib-crate` and
/// what metadata-only emission must evaluate (callee `required_consts`);
/// update `check_stdlib_capability` and the emission note in `capture::run`
/// first.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L692-L740
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L800-L821
/// Resolve a `FnDef` or `GlobalAlloc::Function` target being reified into a
/// callable function pointer (`Rvalue::ReifyFnPtr` or `ConstLit::FnPtr`).
///
/// Admits only crate-local `Fn`/`AssocFn` items (or monomorphic instances /
/// local trait impl methods) with an admitted non-variadic non-unwinding ABI
/// (`extern "Rust"`, `extern "C"`, or Linux `extern "system"`), no
/// `#[track_caller]` attribute, and direct `InstanceKind::Item` resolution
/// (refusing shims, foreign items, constructors, and external functions).
pub(super) fn resolve_reifiable_fn_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
    instances: &mut Vec<ty::Instance<'tcx>>,
) -> Result<(CalleeRef, ir::AbiKind)> {
    let check_item = |def_id: DefId, args: ty::GenericArgsRef<'tcx>| -> Result<ir::AbiKind> {
        let path = canonical_def_path(tcx, def_id);
        if tcx.is_foreign_item(def_id) {
            return Err(format!(
                "reifying foreign function `{path}` into a fn pointer is unsupported"
            ));
        }
        if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            return Err(format!(
                "reifying non-function item `{path}` ({:?}) into a fn pointer is unsupported",
                tcx.def_kind(def_id)
            ));
        }
        if tcx.codegen_fn_attrs(def_id).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
            return Err(format!(
                "reifying #[track_caller] function `{path}` into a fn pointer is unsupported"
            ));
        }
        let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, args);
        let norm_sig = tcx
            .try_normalize_erasing_regions(typing_env, bound_sig)
            .map_err(|_| format!("failed to normalize reified function signature for `{path}`"))?;
        let sig = tcx.instantiate_bound_regions_with_erased(norm_sig);
        super::admitted_fn_ptr_abi(tcx, sig.abi(), sig.c_variadic()).map_err(|reason| {
            format!("reifying function `{path}` into a fn pointer is unsupported: {reason}")
        })
    };

    if let Some(callee) = local_trait_impl_callee(tcx, typing_env, callee_did, generic_args)? {
        return match callee {
            LocalCallTarget::Def(local_callee) => {
                let abi = check_item(
                    local_callee.to_def_id(),
                    ty::GenericArgs::identity_for_item(tcx, local_callee.to_def_id()),
                )?;
                Ok((CalleeRef::Local(local_callee), abi))
            }
            LocalCallTarget::Instance(instance) => {
                if !matches!(instance.def, ty::InstanceKind::Item(_)) {
                    return Err(format!(
                        "reifying shim instance `{instance:?}` into a fn pointer is unsupported"
                    ));
                }
                let abi = check_item(instance.def_id(), instance.args)?;
                Ok((CalleeRef::Instance(instance_slot(instances, instance)), abi))
            }
        };
    }

    let path = canonical_def_path(tcx, callee_did);
    let Some(local_callee) = callee_did.as_local() else {
        return Err(format!(
            "reifying external function `{path}` into a fn pointer is unsupported"
        ));
    };
    if !is_uninstantiated_callable(tcx, callee_did) {
        let instance = generic_call_instance(tcx, callee_did, generic_args, &path)?;
        if !matches!(instance.def, ty::InstanceKind::Item(_)) {
            return Err(format!(
                "reifying shim instance `{instance:?}` into a fn pointer is unsupported"
            ));
        }
        let abi = check_item(instance.def_id(), instance.args)?;
        return Ok((CalleeRef::Instance(instance_slot(instances, instance)), abi));
    }
    let abi = check_item(callee_did, ty::GenericArgs::identity_for_item(tcx, callee_did))?;
    Ok((CalleeRef::Local(local_callee), abi))
}

pub(super) fn terminator<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    cur_bb: mir::BasicBlock,
    in_cleanup: bool,
    term: &mir::TerminatorKind<'tcx>,
    instances: &mut Vec<ty::Instance<'tcx>>,
    fn_ptr_refs: &mut Vec<CalleeRef>,
    unwind_mode: UnwindMode<'_>,
    closure_temps: &mut ClosureTemps<'tcx>,
) -> Result<RawTerminator> {
    let local_decls = &body.local_decls;
    Ok(match term {
        mir::TerminatorKind::Goto { target }
        | mir::TerminatorKind::FalseEdge {
            real_target: target,
            ..
        }
        | mir::TerminatorKind::FalseUnwind {
            real_target: target,
            ..
        } => RawTerminator::Resolved(ir::Terminator::Goto {
            block: target.as_u32(),
        }),
        mir::TerminatorKind::SwitchInt { discr, targets } => {
            RawTerminator::Resolved(ir::Terminator::SwitchInt {
                operand: operand(tcx, typing_env, discr)?,
                targets: targets
                    .iter()
                    .map(|(value, block)| (value, block.as_u32()))
                    .collect(),
                otherwise: targets.otherwise().as_u32(),
            })
        }
        mir::TerminatorKind::Assert {
            cond,
            expected,
            msg,
            target,
            unwind,
        } => {
            let unwind = unwind_action(*unwind, "assert", unwind_mode)?;
            let msg_ir = match &**msg {
                mir::AssertMessage::Overflow(op, ..) => ir::AssertKind::Overflow {
                    op: bin_op(*op)?,
                },
                mir::AssertMessage::OverflowNeg(..) => ir::AssertKind::OverflowNeg,
                mir::AssertMessage::DivisionByZero(..) => ir::AssertKind::DivByZero,
                mir::AssertMessage::RemainderByZero(..) => ir::AssertKind::RemByZero,
                mir::AssertMessage::BoundsCheck { .. } => ir::AssertKind::BoundsCheck,
                mir::AssertMessage::MisalignedPointerDereference { .. } => {
                    ir::AssertKind::MisalignedPtrDeref
                }
                mir::AssertMessage::NullPointerDereference => ir::AssertKind::NullPtrDeref,
                other => return Err(format!("unsupported assert message: {other:?}")),
            };
            RawTerminator::Resolved(ir::Terminator::Assert {
                cond: operand(tcx, typing_env, cond)?,
                expected: *expected,
                msg: msg_ir,
                target: target.as_u32(),
                unwind,
            })
        }
        mir::TerminatorKind::Return => RawTerminator::Resolved(ir::Terminator::Ret),
        mir::TerminatorKind::Unreachable => RawTerminator::Resolved(ir::Terminator::Unreachable),
        mir::TerminatorKind::UnwindResume => {
            if !in_cleanup {
                return Err("UnwindResume terminator in non-cleanup block is unsupported".into());
            }
            RawTerminator::Resolved(ir::Terminator::UnwindResume)
        }
        mir::TerminatorKind::UnwindTerminate(reason) => {
            if !in_cleanup {
                return Err("UnwindTerminate terminator in non-cleanup block is unsupported".into());
            }
            RawTerminator::Resolved(unwind_terminate_terminator(
                cur_bb.as_u32(),
                map_unwind_terminate_reason(*reason),
            ))
        }
        mir::TerminatorKind::Call {
            func,
            args,
            destination,
            target,
            unwind,
            call_source,
            fn_span: _,
        } => {
            check_call_source(*call_source)?;
            let Some(target_bb) = target else {
                if admit_core_panicking_abort(tcx)
                    && destination.projection.is_empty()
                    && body.local_decls[destination.local].ty.is_never()
                    && args.len() == 1
                    && let Ok(uw) = unwind_action(*unwind, "call", unwind_mode)
                    && let Some((_, generic_args, path)) = direct_core_call_callee(tcx, func)
                    && generic_args.is_empty()
                    && is_admitted_panicking_call_path(tcx, &path)
                    && matches!(
                        ty(tcx, args[0].node.ty(body, tcx)),
                        Ok(ir::Ty::Ref {
                            mutability: ir::Mutability::Shared,
                            pointee,
                        }) if *pointee == ir::Ty::Str
                    )
                    && let Ok(msg_arg) = operand(tcx, typing_env, &args[0].node)
                {
                    return Ok(RawTerminator::Resolved(ir::Terminator::CoreCall {
                        op: ir::CoreCallOp::PanicAbort,
                        args: vec![msg_arg],
                        dst: place(tcx, destination)?,
                        target: None,
                        unwind: uw,
                    }));
                }
                ctfe::check_diverging_call_no_location(tcx, typing_env, body, func, args)?;
                if is_unreachable_unchecked_call(tcx, func, args.len()) {
                    return Ok(RawTerminator::Resolved(ir::Terminator::Unreachable));
                }
                return Ok(RawTerminator::Resolved(ir::Terminator::Unsupported));
            };
            let func_raw_ty = func.ty(body, tcx);
            let func_norm_ty = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(func_raw_ty))
                .unwrap_or(func_raw_ty);
            if let ty::FnPtr(_sig_tys, hdr) = *func_norm_ty.kind() {
                let abi =
                    super::admitted_fn_ptr_abi(tcx, hdr.abi(), hdr.c_variadic()).map_err(
                        |reason| {
                            format!(
                                "indirect call with unsupported ABI ({func_norm_ty:?}): {reason}"
                            )
                        },
                    )?;
                let mut fn_ptrs = FnPtrCollector { instances, fn_ptr_refs };
                let func_ir = operand_with_fn_ptrs(tcx, typing_env, func, Some(&mut fn_ptrs))?;
                let args_ir = args
                    .iter()
                    .map(|spanned| {
                        operand_with_fn_ptrs(tcx, typing_env, &spanned.node, Some(&mut fn_ptrs))
                    })
                    .collect::<Result<Vec<_>>>()?;
                return Ok(RawTerminator::Resolved(ir::Terminator::CallIndirect {
                    abi,
                    func: func_ir,
                    args: args_ir,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "indirect call", unwind_mode)?,
                }));
            }
            let mir::Operand::Constant(const_op) = func else {
                return Err(format!("indirect calls are unsupported: {func:?}"));
            };
            if !matches!(
                const_op.const_,
                mir::Const::Val(mir::ConstValue::ZeroSized, _)
            ) {
                return Err(format!("non-zero-sized call callee is unsupported: {func:?}"));
            }
            let ty::FnDef(callee_did, generic_args) = *const_op.const_.ty().kind() else {
                return Err(format!(
                    "calls through non-FnDef values are unsupported: {:?}",
                    const_op.const_.ty()
                ));
            };
            // Foreign items with unwinding ABIs (such as `ForeignMod`
            // `extern "C-unwind"` / `extern "system-unwind"` declarations, or
            // any future unwinding foreign ABI) can still unwind under
            // `-Cpanic=abort` (`rustc_middle::ty::layout::fn_can_unwind`
            // returns `true` for foreign unwinding ABIs), so
            // `AbortUnwindingCalls` retains live `UnwindAction::Cleanup` edges
            // on calls to them. Pass `UnwindMode::RefuseCleanup` for all
            // `tcx.is_foreign_item` callees so live `Cleanup` edges on foreign
            // calls fail closed immediately while admitted `extern "Rust"`,
            // `extern "C"`, and `extern "system"` foreign stubs (whose `unwind`
            // is `Unreachable` under `-Cpanic=abort`) stay admitted.
            let call_unwind_mode = if tcx.is_foreign_item(callee_did) {
                UnwindMode::RefuseCleanup
            } else {
                unwind_mode
            };
            // A `Fn*` trait call on a static closure is a direct call of the
            // closure body with its argument tuple untupled.
            if let Some(call) = closure_call(
                tcx,
                typing_env,
                body,
                term,
                *destination,
                callee_did,
                generic_args,
                args,
                closure_temps,
            )? {
                let unwind = unwind_action(*unwind, "call", call_unwind_mode)?;
                return Ok(match call.callee {
                    LocalCallTarget::Def(callee) => RawTerminator::LocalCall {
                        callee,
                        args: call.args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind,
                    },
                    LocalCallTarget::Instance(inst) => RawTerminator::InstanceCall {
                        slot: instance_slot(instances, inst),
                        args: call.args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind,
                    },
                });
            }
            // A `FnOnce::call_once` call on a concrete crate-local `ty::FnDef`
            // (e.g. a tuple struct constructor `Position` or local function
            // passed into `Result::map`) lowers directly with untupled args.
            if let Some(term) = fn_def_fn_trait_call(
                tcx,
                typing_env,
                body,
                term,
                *destination,
                callee_did,
                generic_args,
                args,
                target_bb.as_u32(),
                *unwind,
                call_unwind_mode,
                instances,
                closure_temps,
            )? {
                return Ok(term);
            }
            // Sysroot `core::mem::drop::<T>(x)` moves `x` into a fresh local
            // and runs `T`'s drop glue (`bb0: drop(_1) -> bb1; bb1: return`),
            // verified against `tcx.instance_mir`.
            if core_def_path(tcx, callee_did).as_deref() == Some("core::mem::drop")
                && generic_args.len() == 1
                && args.len() == 1
                && let Some(arg_raw_ty) = generic_args[0].as_type()
            {
                verify_sysroot_mem_drop_mir(tcx, callee_did)?;
                let unwind_ir = unwind_action(*unwind, "call", call_unwind_mode)?;
                let dst_local = local(destination)?;
                let dst_ty = ty(tcx, body.local_decls[destination.local].ty)?;
                if dst_ty != ir::Ty::Unit {
                    return Err(format!(
                        "core::mem::drop destination type {dst_ty:?} must be ()"
                    ));
                }
                let dropped_ty = tcx
                    .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(arg_raw_ty))
                    .map_err(|_| {
                        format!("core::mem::drop of unnormalizable type {arg_raw_ty:?} is unsupported")
                    })?;
                if dropped_ty.has_non_region_param()
                    || dropped_ty.has_non_region_infer()
                    || dropped_ty.references_error()
                {
                    return Err(format!(
                        "core::mem::drop of generic type {dropped_ty:?} is unsupported"
                    ));
                }
                let model_ty = ty(tcx, dropped_ty)?;
                let arg_ir = {
                    let mut fn_ptrs = FnPtrCollector { instances, fn_ptr_refs };
                    operand_with_fn_ptrs(tcx, typing_env, &args[0].node, Some(&mut fn_ptrs))?
                };
                let tmp = closure_temps.push_uninit_with_raw(model_ty, Some(dropped_ty))?;
                let mut prelude = vec![
                    ir::Statement::Assign {
                        local: tmp,
                        value: ir::Rvalue::Use { operand: arg_ir, with_retag: false },
                    },
                    ir::Statement::Assign {
                        local: dst_local,
                        value: ir::Rvalue::Use {
                            operand: ir::Operand::Constant {
                                ty: ir::Ty::Unit,
                                lit: ir::ConstLit::ZeroSized,
                            },
                            with_retag: false,
                        },
                    },
                ];
                let (drop_stmts, drop_term) = elaborate_drop(
                    tcx,
                    typing_env,
                    body,
                    ir::Place { local: tmp, projection: Vec::new() },
                    dropped_ty,
                    target_bb.as_u32(),
                    unwind_ir,
                    in_cleanup,
                    instances,
                    closure_temps,
                    0,
                )?;
                prelude.extend(drop_stmts);
                closure_temps.push_prelude_stmts(prelude);
                return Ok(drop_term);
            }
            // Sysroot `core::cell::{Ref, RefMut}::map_split` lowers under
            // `--experimental-tree-borrows` and `-Cpanic=abort` after
            // verifying `tcx.instance_mir`.
            if let Some(map_split_term) = lower_cell_map_split_call(
                tcx,
                typing_env,
                body,
                callee_did,
                generic_args,
                args,
                *destination,
                target_bb.as_u32(),
                *unwind,
                call_unwind_mode,
                instances,
                closure_temps,
            )? {
                return Ok(map_split_term);
            }
            let args = {
                let mut fn_ptrs = FnPtrCollector { instances, fn_ptr_refs };
                args.iter()
                    .map(|spanned| {
                        operand_with_fn_ptrs(tcx, typing_env, &spanned.node, Some(&mut fn_ptrs))
                    })
                    .collect::<Result<Vec<_>>>()?
            };
            if let Some(eff) = os_sync_futex_eff(tcx, typing_env, callee_did)? {
                return Ok(RawTerminator::Resolved(ir::Terminator::OsSync {
                    eff,
                    args,
                    dst: place(tcx, destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }));
            }
            if let Some(callee) =
                local_trait_impl_callee(tcx, typing_env, callee_did, generic_args)?
            {
                match callee {
                    LocalCallTarget::Def(callee) => RawTerminator::LocalCall {
                        callee,
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                    },
                    LocalCallTarget::Instance(instance) => RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                    },
                }
            } else if let Some(eq_callee) =
                default_partial_eq_ne(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallNe {
                    eq_callee: callee_ref(instances, eq_callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }
            } else if let Some((callee, greater, or_equal)) =
                default_partial_ord(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::PartialOrd { greater, or_equal },
                    callee: callee_ref(instances, callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }
            } else if let Some(forwarded) =
                ref_forwarded_local_partial_eq(tcx, typing_env, callee_did, generic_args)?
            {
                let (callee, negate) = match forwarded {
                    RefForwardedPartialEq::Call(callee) => (callee, false),
                    RefForwardedPartialEq::Ne(eq_callee) => (eq_callee, true),
                };
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::RefPartialEq { negate },
                    callee: callee_ref(instances, callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }
            } else if let Some((callee, pointee)) =
                local_box_clone(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::BoxClone { pointee },
                    callee: callee_ref(instances, callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }
            } else if let Some((callee, opt_ty, inner)) =
                local_option_clone(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::OptionClone { opt_ty, inner },
                    callee: callee_ref(instances, callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }
            } else if let Some((callee, opt_ty, inner, negate)) =
                local_option_partial_eq(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::OptionPartialEq { opt_ty, inner, negate },
                    callee: callee_ref(instances, callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }
            } else if let Some((trait_id, slot_idx)) =
                virtual_trait_call(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::Resolved(ir::Terminator::VtableCall {
                    trait_id,
                    slot_idx,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                })
            } else if crate::mir_shared::is_admitted_core_combinator(tcx, callee_did) {
                let path = canonical_def_path(tcx, callee_did);
                let instance = crate::mono::resolve_concrete_instance(
                    tcx,
                    callee_did,
                    generic_args,
                    &path,
                )?;
                RawTerminator::InstanceCall {
                    slot: instance_slot(instances, instance),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }
            } else if let Some(path) = core_or_alloc_def_path(tcx, callee_did) {
                // `core_or_alloc_def_path` pins the callee to the authenticated
                // sysroot `core` or `alloc`, so neither a crate-local
                // `mod core` nor a local crate built with `--crate-name core`
                // reaches this branch. The closed Profile v2 `CoreCallOp`
                // table takes precedence;
                // remaining `core::num` arithmetic goes through the shared
                // sysroot path (both profiles), where `verify_sysroot_num_call`
                // re-checks the callee's `instance_mir` shape.
                match core_call_op(tcx, typing_env, callee_did, generic_args).and_then(|op| {
                    if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2 {
                        check_core_call(tcx, callee_did, generic_args, &op)?;
                    }
                    Ok(op)
                }) {
                    Ok(op) => {
                        let unwind = unwind_action(*unwind, "call", call_unwind_mode)?;
                        RawTerminator::Resolved(ir::Terminator::CoreCall {
                            op,
                            args,
                            dst: place(tcx, destination)?,
                            target: Some(target_bb.as_u32()),
                            unwind,
                        })
                    }
                    Err(core_err) => {
                        if parse_sysroot_num_path(&path).is_none() {
                            return Err(core_err);
                        }
                        if !generic_args.is_empty() {
                            return Err(format!(
                                "sysroot numeric function `{path}` unexpectedly instantiated"
                            ));
                        }
                        let op = verify_sysroot_num_call(tcx, callee_did, &path)?;
                        RawTerminator::Resolved(ir::Terminator::SysrootCall {
                            op,
                            args,
                            dst: local(destination)?,
                            target: Some(target_bb.as_u32()),
                            unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                        })
                    }
                }
            } else {
                let path = canonical_def_path(tcx, callee_did);
                let Some(local_callee) = callee_did.as_local() else {
                    return Err(format!("calls to external function `{path}` are unsupported"));
                };
                if !is_uninstantiated_callable(tcx, callee_did) {
                    let instance = generic_call_instance(tcx, callee_did, generic_args, &path)?;
                    return Ok(RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                    });
                }
                RawTerminator::LocalCall {
                    callee: local_callee,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_unwind_mode)?,
                }
            }
        }
        mir::TerminatorKind::Drop {
            place: dropped,
            target,
            unwind,
            replace: _,
            drop,
            async_fut,
        } => {
            // `drop` and `async_fut` exist only "for async drop".
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L784-L787
            if drop.is_some() || async_fut.is_some() {
                return Err("async drop terminators are unsupported".into());
            }
            let unwind_ir = unwind_action(*unwind, "drop", unwind_mode)?;
            // After drop elaboration, "`Drop` terminators are a complete nop
            // for types that have no drop glue. For other types, `Drop`
            // terminators behave exactly like a call to
            // `core::mem::drop_glue` with a reference to the given place."
            // The `replace` flag "should only be used for diagnostic purposes,
            // and does not have any operational meaning." Upstream's required
            // `RemoveUnneededDrops` pass rewrites `!ty.needs_drop(...)` `Drop`
            // terminators to `Goto { target }`, `codegen_drop_terminator`
            // emits a direct branch to `target` when `resolve_drop_glue` is
            // `DropGlue(_, None)`, and Miri's `eval_terminator` jumps directly
            // to `target` without running drop glue. Elaboration has already
            // resolved drop flags: a place that is not maybe-initialized
            // becomes `DropStyle::Dead` (the `Drop` is replaced by a `Goto`),
            // and a maybe-uninitialized one is guarded by an explicit boolean
            // flag local and `SwitchInt`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L742-L760
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/elaborate_drops.rs#L187-L192
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/remove_unneeded_drops.rs#L16-L33
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/block.rs#L595-L612
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/step.rs#L599-L617
            let raw_dropped_ty = dropped.ty(local_decls, tcx).ty;
            let dropped_ty = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(raw_dropped_ty))
                .map_err(|_| {
                    format!("Drop of unnormalizable type {raw_dropped_ty:?} is unsupported")
                })?;
            if dropped_ty.has_non_region_param()
                || dropped_ty.has_non_region_infer()
                || dropped_ty.references_error()
            {
                return Err(format!("Drop of generic type {dropped_ty:?} is unsupported"));
            }
            // If `needs_drop` "returns `false`, then `ty` definitely has no
            // destructor (i.e., no drop glue)". Cross-check that drop glue
            // resolution for such a type is the empty `DropGlue(_, None)` shim,
            // validate `dropped_ty` through `ty`, and verify that the model's
            // drop-glue predicate (with `ManuallyDrop<T>` suppressing drop glue
            // on the elided path) agrees with `rustc`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L1288-L1290
            let needs_drop = dropped_ty.needs_drop(tcx, typing_env);
            let model_ty = ty(tcx, dropped_ty)?;
            if needs_drop {
                // Fast path: pure modeled drop glue (`Vec`/`Box`/composites
                // with no user `Drop` and no `ManuallyDrop<drop-bearing>`).
                if check_drop_glue_tree(tcx, typing_env, dropped_ty, &mut Vec::new()).is_ok() {
                    // A live `Terminator::Drop` runs Lean's `tyNeedsDropV2` /
                    // `dropGlueV2` on `model_ty`, so `needs_drop_v2()` must
                    // must agree with `rustc`.
                    if !model_ty.needs_drop_v2() {
                        return Err(format!(
                            "Drop of {dropped_ty:?}: rustc `needs_drop` is true, but the \
                             model's drop-glue predicate disagrees"
                        ));
                    }
                    let place_ir = place(tcx, dropped)?;
                    return Ok(RawTerminator::Resolved(lower_validated_drop_terminator(
                        true, place_ir, *target, unwind_ir,
                    )));
                }
                // Elaborate user `Drop::drop` impls (crate-local or sysroot
                // `core::cell::{BorrowRef, BorrowRefMut}`), recursive/field
                // glue (structs, tuples, arrays, enums), and composite
                // `ManuallyDrop<drop-bearing>` beside live siblings.
                let place_ir = place(tcx, dropped)?;
                let (drop_stmts, drop_term) = elaborate_drop(
                    tcx,
                    typing_env,
                    body,
                    place_ir,
                    dropped_ty,
                    target.as_u32(),
                    unwind_ir,
                    in_cleanup,
                    instances,
                    closure_temps,
                    0,
                )?;
                closure_temps.push_prelude_stmts(drop_stmts);
                return Ok(drop_term);
            } else {
                if !matches!(
                    ty::Instance::resolve_drop_glue(tcx, dropped_ty).def,
                    ty::InstanceKind::DropGlue(_, None)
                ) {
                    return Err(format!(
                        "Drop of {dropped_ty:?}: `needs_drop` is false but drop glue is not empty"
                    ));
                }
                if model_needs_drop_ignoring_manually_drop(
                    tcx,
                    typing_env,
                    dropped_ty,
                    &mut Vec::new(),
                )? {
                    return Err(format!(
                        "Drop of {dropped_ty:?}: rustc `needs_drop` is false, but the \
                         model's drop-glue predicate disagrees"
                    ));
                }
            }
            let place_ir = place(tcx, dropped)?;
            RawTerminator::Resolved(lower_validated_drop_terminator(
                needs_drop, place_ir, *target, unwind_ir,
            ))
        }
        other => return Err(format!("unsupported terminator: {other:?}")),
    })
}

fn callee_ref<'tcx>(
    instances: &mut Vec<ty::Instance<'tcx>>,
    target: LocalCallTarget<'tcx>,
) -> CalleeRef {
    match target {
        LocalCallTarget::Def(callee) => CalleeRef::Local(callee),
        LocalCallTarget::Instance(instance) => {
            CalleeRef::Instance(instance_slot(instances, instance))
        }
    }
}

/// Resolve a trait method call that dispatches to a crate-local impl item,
/// such as `<Pair as PartialEq>::eq` for `a == b`, or return `None` when the
/// call does not resolve to a different crate-local item.
///
/// `Instance::try_resolve` "is used to find the precise code that will run
/// for a trait method invocation, if known". The resolved item must satisfy
/// the same restrictions as a direct intra-crate callee (either an
/// uninstantiated method or a concrete monomorphic instance of a generic
/// impl method; `#[track_caller]` is admitted because the callee body is
/// itself captured and cannot observe `caller_location`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L476
pub(super) fn local_trait_impl_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<LocalCallTarget<'tcx>>> {
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. }))
            if resolved != def_id =>
        {
            resolved
        }
        _ => return Ok(None),
    };
    let Some(local) = resolved.as_local() else {
        return Ok(None);
    };
    let path = item_identity(tcx, resolved);
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!(
            "calls to generic or monomorphized functions (`{path}`) are unsupported"
        ));
    }
    // A generic impl item (a generic method, or one of a generic impl) runs
    // as the monomorphic instance the call resolves to.
    if !is_uninstantiated_callable(tcx, resolved) {
        let instance = generic_call_instance(tcx, def_id, fn_args, &path)?;
        return Ok(Some(LocalCallTarget::Instance(instance)));
    }
    Ok(Some(LocalCallTarget::Def(local)))
}

/// Resolve a trait method call that dispatches dynamically through a
/// `&dyn Trait` / `&mut dyn Trait` vtable, returning
/// `Some((trait_id, slot_idx))` when `Instance::try_resolve` yields
/// `InstanceKind::Virtual(trait_item_id, slot_idx)`.
///
/// Upstream `InstanceKind::Virtual(DefId, usize)` models "Dynamic dispatch to
/// `<dyn Trait as Trait>::fn`" ("Calls to `Virtual` instances must be
/// codegen'd as virtual calls through the vtable"), where `slot_idx` equals
/// `tcx.first_method_vtable_slot(trait_ref) + offset` and indexes directly
/// into the full `tcx.vtable_entries(trait_ref)` slice, including the leading
/// `COMMON_VTABLE_ENTRIES` (`MetadataDropInPlace`, `MetadataSize`,
/// `MetadataAlign` at slots `0`, `1`, `2`), as interpreted in
/// `rustc_const_eval` (`vtable_entries.get(idx)` yielding
/// `ty::VtblEntry::Method(fn_inst)`).
///
/// Refuses non-local, non-method, generic (non-lifetime), `#[track_caller]`,
/// unnormalizable, `unsafe`, variadic, or non-Rust-ABI virtual calls before
/// emitting `slot_idx`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L109-L117
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/vtable.rs#L45-L51
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/instance.rs#L251-L260
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L695-L750
fn virtual_trait_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(u32, usize)>> {
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
        Ok(Some(ty::Instance {
            def: ty::InstanceKind::Virtual(trait_item_id, slot_idx),
            args: rcvr_args,
        })) => (trait_item_id, slot_idx, rcvr_args),
        _ => return Ok(None),
    };
    let (trait_item_id, slot_idx, rcvr_args) = resolved;
    let path = canonical_def_path(tcx, trait_item_id);
    if !trait_item_id.is_local() {
        return Err(format!("non-local virtual trait call `{path}` is unsupported"));
    }
    if !matches!(tcx.def_kind(trait_item_id), DefKind::AssocFn) {
        return Err(format!("virtual call to non-method `{path}` is unsupported"));
    }
    let gens = tcx.generics_of(trait_item_id);
    if gens
        .own_params
        .iter()
        .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime))
    {
        return Err(format!(
            "virtual call to generic trait method `{path}` is unsupported"
        ));
    }
    if ctfe::def_requires_caller_location(tcx, def_id)
        || ctfe::def_requires_caller_location(tcx, trait_item_id)
        || tcx
            .codegen_fn_attrs(trait_item_id)
            .flags
            .contains(CodegenFnAttrFlags::TRACK_CALLER)
    {
        return Err(format!(
            "virtual call to #[track_caller] trait method `{path}` is unsupported"
        ));
    }
    let bound_sig = tcx.fn_sig(trait_item_id).instantiate(tcx, rcvr_args);
    let Ok(norm_sig) = tcx.try_normalize_erasing_regions(typing_env, bound_sig) else {
        return Err(format!(
            "failed to normalize virtual trait method signature `{path}`"
        ));
    };
    let sig = tcx.instantiate_bound_regions_with_erased(norm_sig);
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.safety().is_unsafe() {
        return Err(format!(
            "unsafe, variadic, or non-Rust ABI virtual trait method `{path}` is unsupported"
        ));
    }
    let Some(self_ty) = rcvr_args.first().and_then(|a| a.as_type()) else {
        return Err(format!("missing virtual receiver type for `{path}`"));
    };
    let ir::Ty::DynTrait { trait_id } = ty(tcx, self_ty)? else {
        return Err(format!(
            "virtual receiver {self_ty:?} is not dyn Trait in `{path}`"
        ));
    };
    Ok(Some((trait_id, slot_idx)))
}
