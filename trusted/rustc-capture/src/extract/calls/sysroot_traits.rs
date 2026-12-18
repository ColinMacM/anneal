// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verification of sysroot `Default`, `PartialEq`, and `Ord` impl calls
//! whose MIR is checked against the captured sysroot body.

use std::collections::BTreeMap;

use rustc_abi::ExternAbi;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::rvalues::{decode_scalar_bits, eval_mir_const};
use crate::extract::types::ty;
use crate::extract::{Result, codegen_attrs_for_def};
use crate::ir::{self, IntTy};

use super::{check_call_source, core_def_path, is_sysroot_pure_noop_stmt, sysroot_core_crate};

/// Check that a sysroot `core` method's `instance_mir` is a single non-cleanup
/// block returning the constant scalar `expected_bits` of `expected_ret_ty`
/// with `expected_arg_count` arguments and no side effects.
///
/// Used to verify primitive `<T as Default>::default`
/// (`library/core/src/default.rs:150-181`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) and `<() as PartialEq>::{eq,ne}`
/// (`library/core/src/cmp.rs:1887-1896`, same pin).
pub(in crate::extract) fn verify_sysroot_const_return_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    method_did: DefId,
    expected_arg_count: usize,
    expected_ret_ty: &ir::Ty,
    expected_bits: u128,
    context: &str,
) -> Result<()> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(method_did));
    if body.arg_count != expected_arg_count
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 1
        || body.local_decls.len() <= expected_arg_count
    {
        return Err(format!("{context}: unexpected sysroot MIR body shape"));
    }
    if ty(tcx, body.local_decls[mir::RETURN_PLACE].ty)? != *expected_ret_ty {
        return Err(format!(
            "{context}: sysroot MIR return local type disagrees with {expected_ret_ty:?}"
        ));
    }
    let width = match expected_ret_ty {
        ir::Ty::Bool => 8,
        ir::Ty::Int(ity) => ity.width.bits(),
        _ => return Err(format!("{context}: unexpected constant return type {expected_ret_ty:?}")),
    };
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: entry block is unexpectedly cleanup"));
    }
    let mut saw_assign = false;
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if (l.as_usize()) > expected_arg_count => {}
            mir::StatementKind::Assign(assign) => {
                let (dst, rv) = &**assign;
                if !dst.projection.is_empty() || dst.local != mir::RETURN_PLACE {
                    return Err(format!("{context}: unexpected assignment target {dst:?}"));
                }
                if saw_assign {
                    return Err(format!("{context}: multiple assignments to _0 in sysroot MIR"));
                }
                let mir::Rvalue::Use(mir::Operand::Constant(const_op), _) = rv else {
                    return Err(format!(
                        "{context}: expected constant Use assignment to _0, got {rv:?}"
                    ));
                };
                let raw_ty = const_op.const_.ty();
                if ty(tcx, raw_ty)? != *expected_ret_ty {
                    return Err(format!(
                        "{context}: constant type {raw_ty:?} disagrees with {expected_ret_ty:?}"
                    ));
                }
                let cv = eval_mir_const(tcx, typing_env, const_op.const_, const_op.span)?;
                let bits = decode_scalar_bits(tcx, typing_env, cv, raw_ty, width)?;
                if bits != expected_bits {
                    return Err(format!(
                        "{context}: constant return bits {bits:#x} disagree with expected {expected_bits:#x}"
                    ));
                }
                saw_assign = true;
            }
            other => {
                return Err(format!("{context}: unexpected statement {other:?} in sysroot MIR"));
            }
        }
    }
    if !saw_assign {
        return Err(format!("{context}: missing assignment to _0 in sysroot MIR"));
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing terminator in sysroot MIR"));
    };
    if !matches!(term.kind, mir::TerminatorKind::Return) {
        return Err(format!(
            "{context}: expected Return terminator in sysroot MIR, got {:?}",
            term.kind
        ));
    }
    Ok(())
}

/// Resolve a `mir::Operand` to arg index `1` or `2` if it reads `(*_arg)`
/// directly or reads a tracked temporary previously loaded from `(*_arg)`.
pub(in crate::extract) fn deref_arg_source(op: &mir::Operand<'_>, temps: &BTreeMap<u32, u32>) -> Option<u32> {
    let place = match op {
        mir::Operand::Copy(p) | mir::Operand::Move(p) => p,
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => return None,
    };
    match place.projection.as_slice() {
        [mir::ProjectionElem::Deref] => {
            let idx = place.local.as_u32();
            matches!(idx, 1 | 2).then_some(idx)
        }
        [] => temps.get(&place.local.as_u32()).copied(),
        _ => None,
    }
}

/// Verify that sysroot `core`'s `<int as PartialEq>::{eq, ne}` `instance_mir`
/// (`library/core/src/cmp.rs:1872-1900`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) computes `*self == *other` or
/// `*self != *other` in a single non-cleanup block.
pub(in crate::extract) fn verify_sysroot_int_partial_eq_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    method_did: DefId,
    ity: IntTy,
    is_ne: bool,
    context: &str,
) -> Result<()> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(method_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 1
        || body.local_decls.len() < 3
    {
        return Err(format!("{context}: unexpected primitive PartialEq MIR shape"));
    }
    let expected_arg = ir::Ty::Ref {
        mutability: ir::Mutability::Shared,
        pointee: Box::new(ir::Ty::Int(ity)),
    };
    if ty(tcx, body.local_decls[mir::RETURN_PLACE].ty)? != ir::Ty::Bool
        || ty(tcx, body.local_decls[mir::Local::from_usize(1)].ty)? != expected_arg
        || ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty)? != expected_arg
    {
        return Err(format!("{context}: primitive PartialEq local types disagree"));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: primitive PartialEq entry block is cleanup"));
    }
    let expected_op = if is_ne { mir::BinOp::Ne } else { mir::BinOp::Eq };
    let mut temps: BTreeMap<u32, u32> = BTreeMap::new();
    let mut saw_cmp = false;
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) if l.as_u32() > 2 => {
                temps.remove(&l.as_u32());
            }
            mir::StatementKind::StorageDead(l) if l.as_u32() > 2 => {
                temps.remove(&l.as_u32());
            }
            mir::StatementKind::Assign(assign) => {
                let (dst, rv) = &**assign;
                if !dst.projection.is_empty() {
                    return Err(format!("{context}: unexpected projected assignment {dst:?}"));
                }
                let dst_id = dst.local.as_u32();
                if dst_id == 0 {
                    if saw_cmp {
                        return Err(format!("{context}: multiple assignments to _0"));
                    }
                    let mir::Rvalue::BinaryOp(op, ops) = rv else {
                        return Err(format!(
                            "{context}: expected binary comparison into _0, got {rv:?}"
                        ));
                    };
                    if *op != expected_op
                        || deref_arg_source(&ops.0, &temps) != Some(1)
                        || deref_arg_source(&ops.1, &temps) != Some(2)
                    {
                        return Err(format!(
                            "{context}: unexpected comparison operands in primitive PartialEq MIR"
                        ));
                    }
                    saw_cmp = true;
                } else if dst_id > 2 {
                    let mir::Rvalue::Use(opnd, _) = rv else {
                        return Err(format!("{context}: unexpected temp rvalue {rv:?}"));
                    };
                    let Some(src_arg) = deref_arg_source(opnd, &temps) else {
                        return Err(format!("{context}: unexpected temp source {opnd:?}"));
                    };
                    temps.insert(dst_id, src_arg);
                } else {
                    return Err(format!("{context}: unexpected assignment to argument _{dst_id}"));
                }
            }
            other => {
                return Err(format!("{context}: unexpected statement {other:?}"));
            }
        }
    }
    if !saw_cmp {
        return Err(format!("{context}: missing comparison assignment to _0"));
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing terminator"));
    };
    if !matches!(term.kind, mir::TerminatorKind::Return) {
        return Err(format!("{context}: expected Return terminator, got {:?}", term.kind));
    }
    Ok(())
}

/// Verify that sysroot `core`'s `<int as Ord>::cmp` `instance_mir`
/// (`library/core/src/cmp.rs:2008-2012,2080`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) computes
/// `three_way_compare(*self, *other)` (`mir::BinOp::Cmp`) in a single
/// non-cleanup block.
pub(in crate::extract) fn verify_sysroot_int_ord_cmp_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    method_did: DefId,
    ity: IntTy,
    context: &str,
) -> Result<()> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(method_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 1
        || body.local_decls.len() < 3
    {
        return Err(format!("{context}: unexpected primitive Ord::cmp MIR shape"));
    }
    let expected_arg = ir::Ty::Ref {
        mutability: ir::Mutability::Shared,
        pointee: Box::new(ir::Ty::Int(ity)),
    };
    if ty(tcx, body.local_decls[mir::RETURN_PLACE].ty)? != ir::Ty::Ordering
        || ty(tcx, body.local_decls[mir::Local::from_usize(1)].ty)? != expected_arg
        || ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty)? != expected_arg
    {
        return Err(format!("{context}: primitive Ord::cmp local types disagree"));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: primitive Ord::cmp entry block is cleanup"));
    }
    let mut temps: BTreeMap<u32, u32> = BTreeMap::new();
    let mut saw_cmp = false;
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) if l.as_u32() > 2 => {
                temps.remove(&l.as_u32());
            }
            mir::StatementKind::StorageDead(l) if l.as_u32() > 2 => {
                temps.remove(&l.as_u32());
            }
            mir::StatementKind::Assign(assign) => {
                let (dst, rv) = &**assign;
                if !dst.projection.is_empty() {
                    return Err(format!("{context}: unexpected projected assignment {dst:?}"));
                }
                let dst_id = dst.local.as_u32();
                if dst_id == 0 {
                    if saw_cmp {
                        return Err(format!("{context}: multiple assignments to _0"));
                    }
                    let mir::Rvalue::BinaryOp(op, ops) = rv else {
                        return Err(format!(
                            "{context}: expected binary comparison into _0, got {rv:?}"
                        ));
                    };
                    if *op != mir::BinOp::Cmp
                        || deref_arg_source(&ops.0, &temps) != Some(1)
                        || deref_arg_source(&ops.1, &temps) != Some(2)
                    {
                        return Err(format!(
                            "{context}: unexpected comparison operands in primitive Ord::cmp MIR"
                        ));
                    }
                    saw_cmp = true;
                } else if dst_id > 2 {
                    let mir::Rvalue::Use(opnd, _) = rv else {
                        return Err(format!("{context}: unexpected temp rvalue {rv:?}"));
                    };
                    let Some(src_arg) = deref_arg_source(opnd, &temps) else {
                        return Err(format!("{context}: unexpected temp source {opnd:?}"));
                    };
                    temps.insert(dst_id, src_arg);
                } else {
                    return Err(format!("{context}: unexpected assignment to argument _{dst_id}"));
                }
            }
            other => {
                return Err(format!("{context}: unexpected statement {other:?}"));
            }
        }
    }
    if !saw_cmp {
        return Err(format!("{context}: missing comparison assignment to _0"));
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing terminator"));
    };
    if !matches!(term.kind, mir::TerminatorKind::Return) {
        return Err(format!("{context}: expected Return terminator, got {:?}", term.kind));
    }
    Ok(())
}

/// Recognize and verify `<int as core::cmp::Ord>::cmp` for primitive integers
/// (`i8..=i128`, `isize`, `u8..=u128`, `usize`) strictly by diagnostic item
/// `DefId` (`sym::Ord` / `sym::ord_cmp_method`), sysroot `core` provenance,
/// resolved impl, and `tcx.instance_mir`. Non-integer types (including `bool`,
/// `char`, `()`, `&T`) and non-`core` impls fail closed.
///
/// `library/core/src/cmp.rs:980-1000,2008-2012,2080`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > #[rustc_diagnostic_item = "Ord"]
/// > pub const trait Ord:
/// >     [const] Eq + [const] PartialOrd<Self> + PointeeSized
/// > {
/// >     #[rustc_diagnostic_item = "ord_cmp_method"]
/// >     fn cmp(&self, other: &Self) -> Ordering;
/// > }
/// > impl const Ord for $t {
/// >     fn cmp(&self, other: &Self) -> Ordering {
/// >         crate::intrinsics::three_way_compare(*self, *other)
/// >     }
/// > }
pub(in crate::extract) fn try_verify_sysroot_ord_cmp_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(ord_trait) = tcx.get_diagnostic_item(rustc_span::sym::Ord) else {
        return Ok(None);
    };
    let Some(ord_cmp) = tcx.get_diagnostic_item(rustc_span::sym::ord_cmp_method) else {
        return Ok(None);
    };
    if ord_trait.is_local()
        || ord_trait.krate != core_crate
        || ord_cmp.is_local()
        || ord_cmp.krate != core_crate
    {
        return Ok(None);
    }
    let is_ord_cmp = def_id == ord_cmp
        || tcx
            .opt_associated_item(def_id)
            .and_then(|item| item.trait_item_def_id())
            == Some(ord_cmp);
    if !is_ord_cmp {
        return Ok(None);
    }
    let context = "core::cmp::Ord::cmp";
    let inst = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args)
        .map_err(|err| format!("{context}: failed to resolve Ord::cmp impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable Ord::cmp impl"))?;
    let ty::InstanceKind::Item(impl_method_did) = inst.def else {
        return Err(format!("{context}: unexpected non-item Ord::cmp instance {:?}", inst.def));
    };
    if impl_method_did.is_local() || impl_method_did.krate != core_crate {
        return Err(format!(
            "external call to non-core/non-alloc def `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let impl_did = tcx
        .impl_of_assoc(impl_method_did)
        .ok_or_else(|| format!("{context}: resolved Ord::cmp method lacks parent impl"))?;
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(ord_cmp)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != ord_trait
    {
        return Err(format!("{context}: resolved method does not implement core::cmp::Ord"));
    }
    if tcx.intrinsic(impl_method_did).is_some()
        || tcx.generics_of(impl_method_did).count() != 0
        || !tcx.predicates_of(impl_method_did).predicates.is_empty()
        || !inst.args.is_empty()
    {
        return Err(format!(
            "{context}: generic or intrinsic Ord::cmp impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let bound_sig = tcx.fn_sig(impl_method_did).instantiate_identity();
    let sig = tcx
        .try_normalize_erasing_regions(typing_env, bound_sig)
        .map_err(|_| format!("{context}: failed to normalize Ord::cmp signature"))?
        .skip_binder();
    if sig.abi() != ExternAbi::Rust
        || sig.c_variadic()
        || sig.inputs().len() != 2
        || ty(tcx, sig.output())? != ir::Ty::Ordering
    {
        return Err(format!("{context}: unexpected Ord::cmp signature {sig:?}"));
    }
    let in0 = ty(tcx, sig.inputs()[0])?;
    let in1 = ty(tcx, sig.inputs()[1])?;
    let (
        ir::Ty::Ref {
            mutability: ir::Mutability::Shared,
            pointee: pt0,
        },
        ir::Ty::Ref {
            mutability: ir::Mutability::Shared,
            pointee: pt1,
        },
    ) = (&in0, &in1)
    else {
        return Err(format!("unsupported Ord::cmp types ({in0:?}, {in1:?})"));
    };
    let (ir::Ty::Int(ity0), ir::Ty::Int(ity1)) = (&**pt0, &**pt1) else {
        return Err(format!("unsupported Ord::cmp types ({pt0:?}, {pt1:?})"));
    };
    if ity0 != ity1 {
        return Err(format!("unsupported Ord::cmp types ({pt0:?}, {pt1:?})"));
    }
    verify_sysroot_int_ord_cmp_mir(tcx, impl_method_did, *ity0, context)?;
    Ok(Some(ir::CoreCallOp::RefIntOrdCmp { int_ty: *ity0 }))
}

/// Recognize and authenticate `core::fmt::Formatter::<'a>::write_str(&mut self,
/// data: &str) -> Result<(), core::fmt::Error>` strictly by sysroot `core`
/// provenance, parent inherent impl on `core::fmt::Formatter`, method name
/// `write_str`, non-generic/predicate-free signature, and Rust ABI.
///
/// `library/core/src/fmt/mod.rs:2098-2100`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > impl<'a> Formatter<'a> {
/// >     pub fn write_str(&mut self, data: &str) -> Result {
/// >         self.buf.write_str(data)
/// >     }
/// > }
pub(in crate::extract) fn try_verify_sysroot_fmt_write_str_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    if def_id.is_local() || def_id.krate != core_crate {
        return Ok(None);
    }
    let Some(assoc) = tcx.opt_associated_item(def_id) else {
        return Ok(None);
    };
    if !assoc.is_fn() || assoc.name().as_str() != "write_str" {
        return Ok(None);
    }
    let Some(impl_did) = tcx.impl_of_assoc(def_id) else {
        return Ok(None);
    };
    // Inherent impl on `core::fmt::Formatter` only (reject trait impls such as
    // `<Formatter as fmt::Write>::write_str` unless resolved separately).
    if tcx.impl_opt_trait_ref(impl_did).is_some() {
        return Ok(None);
    }
    let self_ty = tcx.type_of(impl_did).skip_binder();
    let ty::Adt(self_adt, _) = *self_ty.kind() else {
        return Ok(None);
    };
    if core_def_path(tcx, self_adt.did()).as_deref() != Some("core::fmt::Formatter") {
        return Ok(None);
    }
    let context = "core::fmt::Formatter::write_str";
    if tcx.intrinsic(def_id).is_some()
        || !fn_args.iter().all(|a| a.as_region().is_some())
        || !tcx.predicates_of(def_id).predicates.is_empty()
        || !tcx.predicates_of(impl_did).predicates.is_empty()
    {
        return Err(format!(
            "{context}: unexpected generics, predicates, or intrinsic on `{}`",
            tcx.def_path_str(def_id)
        ));
    }
    codegen_attrs_for_def(tcx, def_id, false)?;
    let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
    let sig = tcx
        .try_normalize_erasing_regions(typing_env, bound_sig)
        .map_err(|_| format!("{context}: failed to normalize Formatter::write_str signature"))?
        .skip_binder();
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.inputs().len() != 2 {
        return Err(format!("{context}: unexpected Formatter::write_str signature {sig:?}"));
    }
    let in0 = ty(tcx, sig.inputs()[0])?;
    let in1 = ty(tcx, sig.inputs()[1])?;
    let out = ty(tcx, sig.output())?;
    let expected_in0 = ir::Ty::Ref {
        mutability: ir::Mutability::Mut,
        pointee: Box::new(ir::Ty::FmtFormatter),
    };
    let expected_in1 = ir::Ty::Ref {
        mutability: ir::Mutability::Shared,
        pointee: Box::new(ir::Ty::Str),
    };
    let out_ok = out.adt_result_payloads().is_some_and(|(ok, err)| {
        *ok == ir::Ty::Unit
            && matches!(
                err,
                ir::Ty::Struct(sty)
                    if sty.fields().is_empty()
                        && sty.layout().size() == 0
                        && sty.layout().align_log2() == 0
            )
    });
    if in0 != expected_in0 || in1 != expected_in1 || !out_ok {
        return Err(format!(
            "{context}: unexpected Formatter::write_str types ({in0:?}, {in1:?}) -> {out:?}"
        ));
    }
    Ok(Some(ir::CoreCallOp::FmtWriteStr))
}

fn is_fmt_result_ty(ty: &ir::Ty) -> bool {
    ty.adt_result_payloads().is_some_and(|(ok, err)| {
        *ok == ir::Ty::Unit
            && matches!(
                err,
                ir::Ty::Struct(sty)
                    if sty.fields().is_empty()
                        && sty.layout().size() == 0
                        && sty.layout().align_log2() == 0
            )
    })
}

fn is_fmt_builder_ty(ty: &ir::Ty) -> bool {
    matches!(
        ty,
        ir::Ty::Struct(sty)
            if sty.fields().is_empty()
                && sty.layout().size() == 0
                && sty.layout().align_log2() == 0
    )
}

fn is_fmt_debug_builder_adt_path(path: Option<&str>) -> bool {
    matches!(
        path,
        Some(
            "core::fmt::builders::DebugStruct"
                | "core::fmt::builders::DebugTuple"
                | "core::fmt::builders::DebugList"
                | "core::fmt::builders::DebugSet"
                | "core::fmt::builders::DebugMap"
                | "core::fmt::DebugStruct"
                | "core::fmt::DebugTuple"
                | "core::fmt::DebugList"
                | "core::fmt::DebugSet"
                | "core::fmt::DebugMap"
        )
    )
}

/// Recognize and verify authenticated `core::fmt::Debug` formatting calls:
/// - `Formatter::debug_{struct,tuple}_field{1..5}_finish` → `FmtDebugCall`
/// - `Formatter::debug_{struct,tuple,list,set,map}` → `FmtBuilderNew`
/// - `Debug{Struct,Tuple,List,Set,Map}::{field,entry,key,value}` → `FmtBuilderStep`
/// - `Debug{Struct,Tuple,List,Set,Map}::{finish,finish_non_exhaustive}` → `FmtDebugCall`
/// - sysroot `<T as core::fmt::Debug>::fmt` → `FmtDebugCall`
pub(in crate::extract) fn try_verify_sysroot_fmt_debug_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    if def_id.is_local() || def_id.krate != core_crate {
        return Ok(None);
    }
    let Some(assoc) = tcx.opt_associated_item(def_id) else {
        return Ok(None);
    };
    if !assoc.is_fn() {
        return Ok(None);
    }
    let method_sym = assoc.name();
    let method_name = method_sym.as_str();

    // Case 1: sysroot `<T as core::fmt::Debug>::fmt` (trait method or sysroot impl)
    let is_debug_trait_fmt = method_name == "fmt"
        && (tcx
            .trait_of_assoc(def_id)
            .and_then(|td| core_def_path(tcx, td))
            .as_deref()
            == Some("core::fmt::Debug")
            || tcx
                .impl_of_assoc(def_id)
                .and_then(|id| tcx.impl_opt_trait_ref(id))
                .and_then(|tr| core_def_path(tcx, tr.skip_binder().def_id))
                .as_deref()
                == Some("core::fmt::Debug"));
    if is_debug_trait_fmt {
        if tcx.intrinsic(def_id).is_some() {
            return Ok(None);
        }
        codegen_attrs_for_def(tcx, def_id, false)?;
        let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
        let sig = tcx
            .try_normalize_erasing_regions(typing_env, bound_sig)
            .map_err(|_| "core::fmt::Debug::fmt: failed to normalize signature".to_owned())?
            .skip_binder();
        if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.inputs().len() != 2 {
            return Ok(None);
        }
        let in0 = ty(tcx, sig.inputs()[0])?;
        let in1 = ty(tcx, sig.inputs()[1])?;
        let out = ty(tcx, sig.output())?;
        if matches!(
            in0,
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                ..
            }
        ) && in1
            == (ir::Ty::Ref {
                mutability: ir::Mutability::Mut,
                pointee: Box::new(ir::Ty::FmtFormatter),
            })
            && is_fmt_result_ty(&out)
        {
            return Ok(Some(ir::CoreCallOp::FmtDebugCall));
        }
        return Ok(None);
    }

    // Case 2: inherent impl on `core::fmt::Formatter` or `core::fmt::Debug*` builders
    let Some(impl_did) = tcx.impl_of_assoc(def_id) else {
        return Ok(None);
    };
    if tcx.impl_opt_trait_ref(impl_did).is_some() {
        return Ok(None);
    }
    let self_ty = tcx.type_of(impl_did).skip_binder();
    let ty::Adt(self_adt, _) = *self_ty.kind() else {
        return Ok(None);
    };
    let self_path = core_def_path(tcx, self_adt.did());
    let candidate_op = if self_path.as_deref() == Some("core::fmt::Formatter") {
        match method_name {
            "debug_struct_field1_finish"
            | "debug_struct_field2_finish"
            | "debug_struct_field3_finish"
            | "debug_struct_field4_finish"
            | "debug_struct_field5_finish"
            | "debug_struct_fields_finish"
            | "debug_tuple_field1_finish"
            | "debug_tuple_field2_finish"
            | "debug_tuple_field3_finish"
            | "debug_tuple_field4_finish"
            | "debug_tuple_field5_finish"
            | "debug_tuple_fields_finish" => ir::CoreCallOp::FmtDebugCall,
            "debug_struct" | "debug_tuple" | "debug_list" | "debug_set" | "debug_map" => {
                ir::CoreCallOp::FmtBuilderNew
            }
            _ => return Ok(None),
        }
    } else if is_fmt_debug_builder_adt_path(self_path.as_deref()) {
        match method_name {
            "field" | "entry" | "key" | "value" => ir::CoreCallOp::FmtBuilderStep,
            "finish" | "finish_non_exhaustive" => ir::CoreCallOp::FmtDebugCall,
            _ => return Ok(None),
        }
    } else {
        return Ok(None);
    };

    if tcx.intrinsic(def_id).is_some() || !fn_args.iter().all(|a| a.as_region().is_some()) {
        return Ok(None);
    }
    codegen_attrs_for_def(tcx, def_id, false)?;
    let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
    let sig = tcx
        .try_normalize_erasing_regions(typing_env, bound_sig)
        .map_err(|_| {
            format!(
                "{}: failed to normalize signature",
                tcx.def_path_str(def_id)
            )
        })?
        .skip_binder();
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.inputs().is_empty() {
        return Ok(None);
    }
    let ins: Vec<ir::Ty> = sig
        .inputs()
        .iter()
        .map(|&t| ty(tcx, t))
        .collect::<Result<Vec<_>>>()?;
    let out = ty(tcx, sig.output())?;
    let valid = match &candidate_op {
        ir::CoreCallOp::FmtDebugCall => {
            is_fmt_result_ty(&out)
                && ins.iter().all(|a| {
                    matches!(
                        a,
                        ir::Ty::Ref {
                            mutability: ir::Mutability::Mut,
                            pointee,
                        } if **pointee == ir::Ty::FmtFormatter || is_fmt_builder_ty(pointee)
                    ) || matches!(
                        a,
                        ir::Ty::Ref {
                            mutability: ir::Mutability::Shared,
                            ..
                        }
                    )
                })
        }
        ir::CoreCallOp::FmtBuilderNew => {
            is_fmt_builder_ty(&out)
                && matches!(
                    ins.first(),
                    Some(ir::Ty::Ref {
                        mutability: ir::Mutability::Mut,
                        pointee,
                    }) if **pointee == ir::Ty::FmtFormatter
                )
                && ins[1..].iter().all(|a| {
                    matches!(
                        a,
                        ir::Ty::Ref {
                            mutability: ir::Mutability::Shared,
                            pointee,
                        } if **pointee == ir::Ty::Str
                    )
                })
        }
        ir::CoreCallOp::FmtBuilderStep => {
            ins.first() == Some(&out)
                && matches!(
                    ins.first(),
                    Some(ir::Ty::Ref {
                        mutability: ir::Mutability::Mut,
                        pointee,
                    }) if is_fmt_builder_ty(pointee)
                )
                && ins[1..].iter().all(|a| {
                    matches!(
                        a,
                        ir::Ty::Ref {
                            mutability: ir::Mutability::Shared,
                            ..
                        }
                    )
                })
        }
        _ => false,
    };
    if valid {
        Ok(Some(candidate_op))
    } else {
        Ok(None)
    }
}

/// Recognize and verify `<T as core::default::Default>::default` for primitive
/// integers and `bool` strictly by diagnostic item `DefId` (`sym::Default` /
/// `sym::default_fn`), sysroot `core` provenance, resolved impl, and
/// `tcx.instance_mir`. User `impl Default` and non-primitive types fail closed.
///
/// `library/core/src/default.rs:104-181`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > #[rustc_diagnostic_item = "Default"]
/// > pub const trait Default: Sized {
/// >     #[rustc_diagnostic_item = "default_fn"]
/// >     fn default() -> Self;
/// > }
/// > default_impl! { bool, false, "Returns the default value of `false`" }
/// > default_impl! { usize, 0, "Returns the default value of `0`" }
pub(in crate::extract) fn try_verify_sysroot_default_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(default_trait) = tcx.get_diagnostic_item(rustc_span::sym::Default) else {
        return Ok(None);
    };
    let Some(default_fn) = tcx.get_diagnostic_item(rustc_span::sym::default_fn) else {
        return Ok(None);
    };
    if default_trait.is_local()
        || default_trait.krate != core_crate
        || default_fn.is_local()
        || default_fn.krate != core_crate
    {
        return Ok(None);
    }
    let is_default_method = def_id == default_fn
        || tcx
            .opt_associated_item(def_id)
            .and_then(|item| item.trait_item_def_id())
            == Some(default_fn);
    if !is_default_method {
        return Ok(None);
    }
    let context = "core::default::Default::default";
    let inst = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args)
        .map_err(|err| format!("{context}: failed to resolve Default impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable Default impl"))?;
    let ty::InstanceKind::Item(impl_method_did) = inst.def else {
        return Err(format!("{context}: unexpected non-item Default instance {:?}", inst.def));
    };
    if impl_method_did.is_local() || impl_method_did.krate != core_crate {
        return Err(format!(
            "{context}: non-core Default impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let impl_did = tcx
        .impl_of_assoc(impl_method_did)
        .ok_or_else(|| format!("{context}: resolved Default method lacks parent impl"))?;
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(default_fn)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != default_trait
    {
        return Err(format!("{context}: resolved method does not implement core::default::Default"));
    }
    if tcx.intrinsic(impl_method_did).is_some()
        || tcx.generics_of(impl_method_did).count() != 0
        || !tcx.predicates_of(impl_method_did).predicates.is_empty()
        || !inst.args.is_empty()
    {
        return Err(format!(
            "{context}: generic or intrinsic Default impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let sig = tcx.fn_sig(impl_method_did).instantiate_identity().skip_binder();
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || !sig.inputs().is_empty() {
        return Err(format!("{context}: unexpected Default signature {sig:?}"));
    }
    let out_ty = ty(tcx, sig.output())?;
    if !matches!(out_ty, ir::Ty::Int(_) | ir::Ty::Bool) {
        return Err(format!("{context}: unsupported Default type {out_ty:?}"));
    }
    verify_sysroot_const_return_mir(tcx, typing_env, impl_method_did, 0, &out_ty, 0, context)?;
    Ok(Some(ir::CoreCallOp::DefaultVal { ty: out_ty }))
}

/// Recognize and verify `<() as PartialEq>::{eq, ne}` and forwarding
/// `<&int as PartialEq<&int>>::{eq, ne}` strictly by `LangItem::PartialEq`,
/// diagnostic items `sym::cmp_partialeq_{eq,ne}`, sysroot `core` provenance,
/// resolved impl(s), and `tcx.instance_mir`.
///
/// `library/core/src/cmp.rs:240-266,1872-1900,2117-2129`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > impl const PartialEq for () {
/// >     fn eq(&self, _other: &()) -> bool { true }
/// >     fn ne(&self, _other: &()) -> bool { false }
/// > }
/// > impl<A: PointeeSized, B: PointeeSized> const PartialEq<&B> for &A
/// > where A: [const] PartialEq<B> {
/// >     fn eq(&self, other: &&B) -> bool { PartialEq::eq(*self, *other) }
/// >     fn ne(&self, other: &&B) -> bool { PartialEq::ne(*self, *other) }
/// > }
pub(in crate::extract) fn try_verify_sysroot_partial_eq_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(peq_trait) = tcx.lang_items().get(rustc_hir::LangItem::PartialEq) else {
        return Ok(None);
    };
    let Some(peq_eq) = tcx.get_diagnostic_item(rustc_span::sym::cmp_partialeq_eq) else {
        return Ok(None);
    };
    let Some(peq_ne) = tcx.get_diagnostic_item(rustc_span::sym::cmp_partialeq_ne) else {
        return Ok(None);
    };
    if peq_trait.is_local()
        || peq_trait.krate != core_crate
        || peq_eq.is_local()
        || peq_eq.krate != core_crate
        || peq_ne.is_local()
        || peq_ne.krate != core_crate
    {
        return Ok(None);
    }
    let trait_item_did = if def_id == peq_eq || def_id == peq_ne {
        def_id
    } else if let Some(tid) = tcx
        .opt_associated_item(def_id)
        .and_then(|item| item.trait_item_def_id())
        && (tid == peq_eq || tid == peq_ne)
    {
        tid
    } else {
        return Ok(None);
    };
    let is_ne = trait_item_did == peq_ne;
    // Preserve the existing structural `[T; N]` `ArrayEq` handler below.
    if !is_ne
        && def_id == peq_eq
        && fn_args
            .first()
            .and_then(|a| a.as_type())
            .is_some_and(|t| matches!(t.kind(), ty::Array(..)))
    {
        return Ok(None);
    }
    // Preserve the existing structural primitive/array `PartialEq::ne`
    // handler below for every receiver other than `&A` and `()`.
    if is_ne
        && def_id == peq_ne
        && fn_args
            .first()
            .and_then(|a| a.as_type())
            .is_some_and(|t| !matches!(t.kind(), ty::Ref(..)) && !t.is_unit())
    {
        return Ok(None);
    }
    let method_name = if is_ne { "ne" } else { "eq" };
    let context = if is_ne {
        "core::cmp::PartialEq::ne"
    } else {
        "core::cmp::PartialEq::eq"
    };
    let inst = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args)
        .map_err(|err| format!("{context}: failed to resolve PartialEq impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable PartialEq impl"))?;
    let ty::InstanceKind::Item(impl_method_did) = inst.def else {
        return Err(format!("{context}: unexpected non-item PartialEq instance {:?}", inst.def));
    };
    if impl_method_did.is_local() || impl_method_did.krate != core_crate {
        return Err(format!(
            "external call to non-core/non-alloc def `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let impl_did = tcx
        .impl_of_assoc(impl_method_did)
        .ok_or_else(|| format!("{context}: resolved PartialEq method lacks parent impl"))?;
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(trait_item_did)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != peq_trait
    {
        return Err(format!("{context}: resolved method does not implement core::cmp::PartialEq"));
    }
    if tcx.intrinsic(impl_method_did).is_some() {
        return Err(format!("{context}: unexpected intrinsic PartialEq impl"));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let bound_sig = tcx.fn_sig(impl_method_did).instantiate(tcx, inst.args);
    let sig = tcx
        .try_normalize_erasing_regions(typing_env, bound_sig)
        .map_err(|_| format!("{context}: failed to normalize PartialEq signature"))?
        .skip_binder();
    if sig.abi() != ExternAbi::Rust
        || sig.c_variadic()
        || sig.inputs().len() != 2
        || ty(tcx, sig.output())? != ir::Ty::Bool
    {
        return Err(format!("{context}: unexpected PartialEq signature {sig:?}"));
    }
    let in0 = ty(tcx, sig.inputs()[0])?;
    let in1 = ty(tcx, sig.inputs()[1])?;
    match (&in0, &in1) {
        (
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pt0,
            },
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pt1,
            },
        ) if **pt0 == ir::Ty::Unit && **pt1 == ir::Ty::Unit => {
            if !inst.args.is_empty()
                || tcx.generics_of(impl_method_did).count() != 0
                || !tcx.predicates_of(impl_method_did).predicates.is_empty()
            {
                return Err(format!("{context}: unexpected generic unit PartialEq impl"));
            }
            let expected_bits = if is_ne { 0 } else { 1 };
            verify_sysroot_const_return_mir(
                tcx,
                typing_env,
                impl_method_did,
                2,
                &ir::Ty::Bool,
                expected_bits,
                context,
            )?;
            Ok(Some(ir::CoreCallOp::UnitPartialEq { is_ne }))
        }
        (
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pt0,
            },
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pt1,
            },
        ) => {
            if matches!((&**pt0, &**pt1), (ir::Ty::AdtEnum(_), ir::Ty::AdtEnum(_)))
                && pt0 == pt1
                && let ty::Ref(_, r0, _) = sig.inputs()[0].kind()
                && let ty::Ref(_, r1, _) = sig.inputs()[1].kind()
                && r0 == r1
                && let ty::Adt(adt_def, adt_args) = r0.kind()
                && tcx.is_lang_item(adt_def.did(), rustc_hir::LangItem::Option)
                && let Some(elem_raw) = adt_args.first().and_then(|a| a.as_type())
                && let Ok(elem_ty) = ty(tcx, elem_raw)
                && elem_ty.is_array_eq_elem_supported()
            {
                return Ok(Some(ir::CoreCallOp::OptionPartialEq {
                    opt_ty: (**pt0).clone(),
                    elem: elem_ty,
                    is_ne,
                }));
            }
            let (
                ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: inner0,
                },
                ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: inner1,
                },
            ) = (&**pt0, &**pt1)
            else {
                return Err(format!(
                    "unsupported PartialEq::{method_name} types ({pt0:?}, {pt1:?})"
                ));
            };
            let (ir::Ty::Int(ity0), ir::Ty::Int(ity1)) = (&**inner0, &**inner1) else {
                if inner0 == inner1 && inner0.is_array_eq_elem_supported() {
                    return Ok(Some(ir::CoreCallOp::RefValPartialEq {
                        ty: (**inner0).clone(),
                        is_ne,
                    }));
                }
                if let (ir::Ty::Slice { elem: e0 }, ir::Ty::Slice { elem: e1 }) =
                    (&**inner0, &**inner1)
                    && e0 == e1
                    && e0.is_array_eq_elem_supported()
                {
                    let inner_args = verify_sysroot_ref_forwarding_shape(
                        tcx,
                        typing_env,
                        impl_method_did,
                        inst.args,
                        trait_item_did,
                        context,
                    )?;
                    let inner_inst =
                        ty::Instance::try_resolve(tcx, typing_env, trait_item_did, inner_args)
                            .map_err(|err| {
                                format!("{context}: failed to resolve inner PartialEq: {err:?}")
                            })?
                            .ok_or_else(|| format!("{context}: unresolvable inner PartialEq"))?;
                    let ty::InstanceKind::Item(inner_method_did) = inner_inst.def else {
                        return Err(format!(
                            "{context}: unexpected non-item inner PartialEq instance"
                        ));
                    };
                    if inner_method_did.is_local() || inner_method_did.krate != core_crate {
                        return Err(format!(
                            "{context}: inner PartialEq impl `{}` is outside sysroot core",
                            tcx.def_path_str(inner_method_did)
                        ));
                    }
                    return Ok(Some(ir::CoreCallOp::RefSlicePartialEq {
                        elem: (**e0).clone(),
                        is_ne,
                    }));
                }
                return Err(format!(
                    "unsupported PartialEq::{method_name} types ({pt0:?}, {pt1:?})"
                ));
            };
            if ity0 != ity1 {
                return Err(format!(
                    "unsupported PartialEq::{method_name} types ({pt0:?}, {pt1:?})"
                ));
            }
            verify_sysroot_ref_forwarding_partial_eq_mir(
                tcx,
                typing_env,
                impl_method_did,
                inst.args,
                peq_trait,
                trait_item_did,
                *ity0,
                is_ne,
                context,
            )?;
            Ok(Some(ir::CoreCallOp::RefIntPartialEq {
                int_ty: *ity0,
                is_ne,
            }))
        }
        _ => Err(format!(
            "unsupported PartialEq::{method_name} types ({in0:?}, {in1:?})"
        )),
    }
}

/// Verify that sysroot `core`'s forwarding `impl<A, B> PartialEq<&B> for &A`
/// `instance_mir` forwards `(*_1, *_2)` directly to `expected_trait_method`
/// and that the resolved inner `<int as PartialEq>::{eq, ne}` passes
/// [`verify_sysroot_int_partial_eq_mir`].
#[allow(clippy::too_many_arguments)]
pub(in crate::extract) fn verify_sysroot_ref_forwarding_partial_eq_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    impl_method_did: DefId,
    impl_args: ty::GenericArgsRef<'tcx>,
    peq_trait: DefId,
    expected_trait_method: DefId,
    ity: IntTy,
    is_ne: bool,
    context: &str,
) -> Result<()> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Err(format!("{context}: sysroot core unavailable"));
    };
    let inner_args = verify_sysroot_ref_forwarding_shape(
        tcx,
        typing_env,
        impl_method_did,
        impl_args,
        expected_trait_method,
        context,
    )?;
    let inner_inst = ty::Instance::try_resolve(tcx, typing_env, expected_trait_method, inner_args)
        .map_err(|err| format!("{context}: failed to resolve inner PartialEq: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable inner PartialEq"))?;
    let ty::InstanceKind::Item(inner_method_did) = inner_inst.def else {
        return Err(format!("{context}: unexpected non-item inner PartialEq instance"));
    };
    if inner_method_did.is_local() || inner_method_did.krate != core_crate {
        return Err(format!(
            "{context}: inner PartialEq impl `{}` is outside sysroot core",
            tcx.def_path_str(inner_method_did)
        ));
    }
    let inner_impl_did = tcx
        .impl_of_assoc(inner_method_did)
        .ok_or_else(|| format!("{context}: inner PartialEq lacks parent impl"))?;
    if tcx.associated_item(inner_method_did).trait_item_def_id() != Some(expected_trait_method)
        || tcx.impl_trait_header(inner_impl_did).trait_ref.skip_binder().def_id != peq_trait
        || tcx.intrinsic(inner_method_did).is_some()
        || tcx.generics_of(inner_method_did).count() != 0
        || !tcx.predicates_of(inner_method_did).predicates.is_empty()
        || !inner_inst.args.is_empty()
    {
        return Err(format!("{context}: unexpected inner PartialEq impl shape"));
    }
    codegen_attrs_for_def(tcx, inner_method_did, false)?;
    verify_sysroot_int_partial_eq_mir(tcx, inner_method_did, ity, is_ne, context)
}

/// Verify that sysroot `core`'s forwarding `impl<A, B> PartialEq<&B> for &A`
/// `instance_mir` is exactly a call of `expected_trait_method` with
/// `copy (*_1)` and `copy (*_2)` into `_0`, followed by `return`, and return
/// the forwarded call's generic arguments instantiated with `impl_args`.
pub(crate) fn verify_sysroot_ref_forwarding_shape<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    impl_method_did: DefId,
    impl_args: ty::GenericArgsRef<'tcx>,
    expected_trait_method: DefId,
    context: &str,
) -> Result<ty::GenericArgsRef<'tcx>> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(impl_method_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 2
        || body.local_decls.len() < 3
    {
        return Err(format!("{context}: unexpected forwarding PartialEq MIR shape"));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: forwarding PartialEq entry block is cleanup"));
    }
    let mut temps: BTreeMap<u32, u32> = BTreeMap::new();
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if l.as_u32() > 2 =>
            {
                temps.remove(&l.as_u32());
            }
            mir::StatementKind::Assign(assign) => {
                let (dst, rv) = &**assign;
                let dst_id = dst.local.as_u32();
                if !dst.projection.is_empty() || dst_id <= 2 {
                    return Err(format!("{context}: unexpected forwarding assignment {dst:?}"));
                }
                let mir::Rvalue::Use(opnd, _) = rv else {
                    return Err(format!("{context}: unexpected forwarding temp rvalue {rv:?}"));
                };
                let Some(src_arg) = deref_arg_source(opnd, &temps) else {
                    return Err(format!("{context}: unexpected forwarding temp source {opnd:?}"));
                };
                temps.insert(dst_id, src_arg);
            }
            other => {
                return Err(format!("{context}: unexpected forwarding statement {other:?}"));
            }
        }
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing forwarding terminator"));
    };
    let mir::TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(ret_bb_idx),
        unwind,
        call_source,
        ..
    } = &term.kind
    else {
        return Err(format!(
            "{context}: expected forwarding Call terminator, got {:?}",
            term.kind
        ));
    };
    check_call_source(*call_source)?;
    if matches!(unwind, mir::UnwindAction::Cleanup(_)) {
        return Err(format!("{context}: unexpected cleanup unwind in forwarding PartialEq"));
    }
    if !destination.projection.is_empty() || destination.local != mir::RETURN_PLACE {
        return Err(format!("{context}: forwarding Call destination is not _0"));
    }
    if args.len() != 2
        || deref_arg_source(&args[0].node, &temps) != Some(1)
        || deref_arg_source(&args[1].node, &temps) != Some(2)
    {
        return Err(format!("{context}: forwarding Call arguments do not match (*_1, *_2)"));
    }
    let mir::Operand::Constant(const_op) = func else {
        return Err(format!("{context}: indirect call in forwarding PartialEq"));
    };
    let ty::FnDef(inner_fn_did, inner_poly_args) = *const_op.const_.ty().kind() else {
        return Err(format!("{context}: non-FnDef call in forwarding PartialEq"));
    };
    if inner_fn_did != expected_trait_method {
        return Err(format!(
            "{context}: forwarding PartialEq calls unexpected def `{}`",
            tcx.def_path_str(inner_fn_did)
        ));
    }
    let ret_bb = &body.basic_blocks[*ret_bb_idx];
    if *ret_bb_idx == mir::START_BLOCK || ret_bb.is_cleanup {
        return Err(format!("{context}: unexpected forwarding return block"));
    }
    for stmt in &ret_bb.statements {
        if !is_sysroot_pure_noop_stmt(&stmt.kind) {
            return Err(format!(
                "{context}: unexpected statement {:?} in forwarding return block",
                stmt.kind
            ));
        }
    }
    if !matches!(
        ret_bb.terminator.as_ref().map(|t| &t.kind),
        Some(mir::TerminatorKind::Return)
    ) {
        return Err(format!("{context}: forwarding return block does not Return"));
    }
    // Instantiate the forwarded call's generic arguments.
    tcx.try_normalize_erasing_regions(
        typing_env,
        ty::EarlyBinder::bind(inner_poly_args).instantiate(tcx, impl_args),
    )
    .map_err(|_| format!("{context}: failed to normalize inner PartialEq args"))
}
