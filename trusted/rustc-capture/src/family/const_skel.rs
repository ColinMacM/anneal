// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure generic `required_consts` lowering into `0`-TCB
//! `Anneal.Generics.ConstSkel` assertion skeletons
//! (`HypClass::ConstAssertion`).
//!
//! Lowers crate-local unit-typed generic `mir::Const::Unevaluated` entries
//! (inline `const { assert!(...); }` blocks and `StaticAssert`-style
//! associated `const ASSERT: ()` items, together with acyclic crate-local
//! `const fn` helpers) from `tcx.mir_for_ctfe` into [`ConstAssertionHyp`].
//! Panic-dominated branches collapse to [`FamilySkelTerm::PanicFail`], while
//! every unmodeled constant, loop, recursive helper, trait call, non-unit
//! constant, `#[track_caller]` helper, or side-effecting/unmodeled operation
//! fails closed.
//!
//! Upstream `mir_for_ctfe`, `required_consts`, MIR rvalue/terminator syntax,
//! and `core::mem::{size_of, align_of}` contracts follow pinned
//! `rust-lang/rust` (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L211-L271
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1488
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/mod.rs#L373-L932

use rustc_hir::def::DefKind;
use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::def_id::DefId;

use super::{
    hypotheses::{
        ConstAssertionHyp, FamilySkelBinOp, FamilySkelBlock, FamilySkelExpr, FamilySkelFn,
        FamilySkelOperand, FamilySkelPlace, FamilySkelProgram, FamilySkelProj, FamilySkelStmt,
        FamilySkelTerm, FamilySkelUnOp, FamilySkelVal,
    },
    ir::{ConstParamKind, FamilyConstVal, FamilyTy},
    lower::{
        LoweringCtx, check_local_def_not_shadowing_external_crate, check_open_size_of_family_ty,
        ensure_reconstructible_family_ty, extract_closed_ty,
    },
};
use crate::{
    ctfe,
    ir::{self, IntTy, IntWidth},
    mir_shared::{canonical_def_path, core_def_path},
};

const MAX_SKEL_FNS: usize = 16;
const MAX_SKEL_BLOCKS: usize = 256;
const MAX_SKEL_LOCALS: usize = 256;

/// Lower one generic `required_consts` entry into a [`ConstAssertionHyp`],
/// returning `(def_id, erased_args, hyp)` so `lower_operand` can lower
/// matching unit-typed constant operands to `ConstLit::ZeroSized`.
pub(super) fn lower_generic_required_const<'tcx>(
    ctx: &mut LoweringCtx<'tcx>,
    constant: mir::Const<'tcx>,
) -> Result<(DefId, ty::GenericArgsRef<'tcx>, ConstAssertionHyp), String> {
    let tcx = ctx.tcx;
    let mir::Const::Unevaluated(uv, raw_cty) = constant else {
        return Err(format!(
            "non-unevaluated generic required const `{constant:?}` is unsupported"
        ));
    };
    if uv.promoted.is_some() {
        return Err(format!("promoted generic required const `{constant:?}` is unsupported"));
    }
    let norm_cty = ctx.normalize_ty(raw_cty)?;
    if !norm_cty.is_unit() {
        return Err(format!(
            "non-unit generic required const `{constant:?}` of type `{norm_cty:?}` is unsupported"
        ));
    }
    let Some(local_def) = uv.def.as_local() else {
        return Err(format!(
            "external generic required const `{}` is unsupported",
            canonical_def_path(tcx, uv.def)
        ));
    };
    check_local_def_not_shadowing_external_crate(tcx, local_def, "generic required const")?;
    if tcx.opt_associated_item(uv.def).is_some_and(|item| {
        item.container == ty::AssocContainer::Trait || item.trait_item_def_id().is_some()
    }) {
        return Err(format!(
            "trait associated const `{}` is unsupported in generic family capture",
            canonical_def_path(tcx, uv.def)
        ));
    }
    if !tcx.is_mir_available(uv.def) {
        return Err(format!(
            "CTFE MIR is unavailable for generic required const `{}`",
            canonical_def_path(tcx, uv.def)
        ));
    }
    if ctfe::def_requires_caller_location(tcx, uv.def) {
        return Err(format!(
            "#[track_caller] generic required const `{}` is unsupported",
            canonical_def_path(tcx, uv.def)
        ));
    }

    let erased_args = tcx.erase_and_anonymize_regions(uv.args);
    let mut builder =
        SkelBuilder { ctx, fns: Vec::new(), fn_index: Vec::new(), visiting: Vec::new() };
    let (entry_fn, max_depth) = builder.lower_const_body(uv.def, uv.args, true)?;
    let max_blocks = builder.fns.iter().map(|f| f.blocks.len()).max().unwrap_or(1);
    let fuel = u32::try_from((max_blocks + max_depth + 4).clamp(16, 128)).unwrap_or(64);
    let hyp = ConstAssertionHyp {
        def_path: canonical_def_path(tcx, uv.def),
        fuel,
        program: FamilySkelProgram { ptr_bits: 64, fns: builder.fns, entry_fn },
    };
    Ok((uv.def, erased_args, hyp))
}

struct SkelBuilder<'a, 'tcx> {
    ctx: &'a mut LoweringCtx<'tcx>,
    fns: Vec<FamilySkelFn>,
    fn_index: Vec<((DefId, ty::GenericArgsRef<'tcx>), usize)>,
    visiting: Vec<(DefId, ty::GenericArgsRef<'tcx>)>,
}

impl<'a, 'tcx> SkelBuilder<'a, 'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.ctx.tcx
    }

    fn inst_and_norm_ty(
        &self,
        raw: ty::Ty<'tcx>,
        subst_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<ty::Ty<'tcx>, String> {
        let inst = ty::EarlyBinder::bind(raw).instantiate(self.tcx(), subst_args);
        self.tcx()
            .try_normalize_erasing_regions(self.ctx.typing_env, inst)
            .map_err(|_| format!("unnormalizable type `{raw:?}` in const skeleton"))
    }

    fn lower_const_body(
        &mut self,
        def_id: DefId,
        subst_args: ty::GenericArgsRef<'tcx>,
        is_root: bool,
    ) -> Result<(usize, usize), String> {
        let tcx = self.tcx();
        let def_path = canonical_def_path(tcx, def_id);
        let erased_subst = tcx.erase_and_anonymize_regions(subst_args);

        if self.visiting.iter().any(|(d, a)| *d == def_id && *a == erased_subst) {
            return Err(format!("recursive const helper `{def_path}` is unsupported"));
        }
        if !is_root
            && let Some(&(_, existing_idx)) =
                self.fn_index.iter().find(|((d, a), _)| *d == def_id && *a == erased_subst)
        {
            return Ok((existing_idx, 1));
        }
        if self.fns.len() >= MAX_SKEL_FNS {
            return Err(format!("const skeleton exceeded {MAX_SKEL_FNS} helper functions"));
        }

        let body = tcx.mir_for_ctfe(def_id);
        if body.tainted_by_errors.is_some() || body.coroutine.is_some() || body.spread_arg.is_some()
        {
            return Err(format!("unsupported CTFE MIR body kind for `{def_path}`"));
        }
        if body.basic_blocks.len() > MAX_SKEL_BLOCKS || body.local_decls.len() > MAX_SKEL_LOCALS {
            return Err(format!("CTFE MIR body `{def_path}` exceeds const-skeleton size limits"));
        }
        if is_root {
            if body.arg_count != 0 {
                return Err(format!("root required const `{def_path}` must take 0 arguments"));
            }
            let ret_ty = self.inst_and_norm_ty(body.return_ty(), subst_args)?;
            if !ret_ty.is_unit() {
                return Err(format!(
                    "root required const `{def_path}` has non-unit return type `{ret_ty:?}`"
                ));
            }
        }

        // Audit any closed required_consts inside this CTFE body and fail
        // closed on nested generic required_consts.
        let mono_env = TypingEnv::fully_monomorphized();
        if let Some(reqs) = body.required_consts.as_deref() {
            for req in reqs {
                if let mir::Const::Ty(_, ct) = req.const_
                    && matches!(ct.kind(), ty::ConstKind::Param(_))
                {
                    continue;
                }
                let raw_inst = ty::EarlyBinder::bind(req.const_).instantiate(tcx, subst_args);
                let inst_const = tcx
                    .try_normalize_erasing_regions(self.ctx.typing_env, raw_inst)
                    .unwrap_or_else(|_| raw_inst.skip_norm_wip());
                if inst_const.has_non_region_param() {
                    return Err(format!(
                        "nested generic required const `{inst_const:?}` in `{def_path}` is \
                         unsupported"
                    ));
                }
                let mono_const = tcx
                    .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(inst_const))
                    .map_err(|_| {
                        format!(
                            "unnormalizable nested required const `{inst_const:?}` in `{def_path}`"
                        )
                    })?;
                let _ = ctfe::eval_mir_const_audited(tcx, mono_env, mono_const, req.span)?;
            }
        }

        let is_cleanup = classify_cleanup_blocks(body, &def_path)?;
        let is_panic_sink =
            classify_panic_sink_blocks(tcx, self.ctx.typing_env, body, subst_args, &is_cleanup)?;
        check_acyclic_and_clean_unwinds(body, &is_cleanup, &is_panic_sink, &def_path)?;

        let my_fn_idx = self.fns.len();
        self.fns.push(FamilySkelFn {
            arg_count: body.arg_count,
            local_count: body.local_decls.len(),
            blocks: Vec::new(),
        });
        self.fn_index.push(((def_id, erased_subst), my_fn_idx));
        self.visiting.push((def_id, erased_subst));

        let mut max_child_depth = 0usize;
        let blocks_res = (|| -> Result<Vec<FamilySkelBlock>, String> {
            let mut blocks = Vec::with_capacity(body.basic_blocks.len());
            for (bb, data) in body.basic_blocks.iter_enumerated() {
                let bb_idx = bb.as_usize();
                if is_cleanup[bb_idx] || is_panic_sink[bb_idx] {
                    blocks.push(FamilySkelBlock {
                        stmts: Vec::new(),
                        term: FamilySkelTerm::PanicFail,
                    });
                    continue;
                }

                let mut stmts = Vec::new();
                for stmt in &data.statements {
                    match &stmt.kind {
                        mir::StatementKind::StorageLive(_)
                        | mir::StatementKind::StorageDead(_)
                        | mir::StatementKind::Nop
                        | mir::StatementKind::ConstEvalCounter
                        | mir::StatementKind::FakeRead(_)
                        | mir::StatementKind::PlaceMention(_) => {}
                        mir::StatementKind::Assign(assign) => {
                            let place = &assign.0;
                            let rvalue = &assign.1;
                            if !place.projection.is_empty() {
                                return Err(format!(
                                    "projected assignment `{place:?}` in const `{def_path}` is \
                                     unsupported"
                                ));
                            }
                            let expr = self.lower_rvalue(body, rvalue, subst_args)?;
                            stmts.push(FamilySkelStmt::Assign {
                                dst_local: place.local.as_u32(),
                                expr,
                            });
                        }
                        other => {
                            return Err(format!(
                                "unsupported statement `{other:?}` in const `{def_path}`"
                            ));
                        }
                    }
                }

                let term_data = data
                    .terminator
                    .as_ref()
                    .ok_or_else(|| format!("missing terminator in `{def_path}` {bb:?}"))?;
                let term = match &term_data.kind {
                    mir::TerminatorKind::Goto { target } => FamilySkelTerm::Goto(target.as_u32()),
                    mir::TerminatorKind::Return => FamilySkelTerm::Return,
                    mir::TerminatorKind::Unreachable => FamilySkelTerm::PanicFail,
                    mir::TerminatorKind::SwitchInt { discr, targets } => {
                        let discr_ty =
                            self.inst_and_norm_ty(discr.ty(&body.local_decls, tcx), subst_args)?;
                        let discr_signed = match *discr_ty.kind() {
                            ty::Bool => None,
                            ty::Uint(u) => Some((classify_uint_width(u)?, false)),
                            ty::Int(i) => Some((classify_int_width(i)?, true)),
                            _ => {
                                return Err(format!(
                                    "unsupported SwitchInt discriminant type `{discr_ty:?}` in \
                                     const `{def_path}`"
                                ));
                            }
                        };
                        let lowered_discr = self.lower_operand(discr, subst_args)?;
                        let branches = targets
                            .iter()
                            .map(|(bits, tgt)| {
                                let val = match discr_signed {
                                    Some((width, true)) => {
                                        let shift = 128 - width.bits();
                                        FamilyConstVal::Signed(((bits as i128) << shift) >> shift)
                                    }
                                    _ => FamilyConstVal::Unsigned(bits),
                                };
                                (val, tgt.as_u32())
                            })
                            .collect();
                        FamilySkelTerm::SwitchInt {
                            discr: lowered_discr,
                            branches,
                            otherwise: targets.otherwise().as_u32(),
                        }
                    }
                    mir::TerminatorKind::Assert { cond, expected, target, unwind, .. } => {
                        if !is_clean_unwind(*unwind, &is_cleanup) {
                            return Err(format!(
                                "unsupported Assert unwind `{unwind:?}` in const `{def_path}`"
                            ));
                        }
                        FamilySkelTerm::Assert {
                            cond: self.lower_operand(cond, subst_args)?,
                            expected: *expected,
                            target: target.as_u32(),
                        }
                    }
                    mir::TerminatorKind::Call {
                        func,
                        args,
                        destination,
                        target,
                        unwind,
                        call_source,
                        ..
                    } => {
                        if matches!(call_source, mir::CallSource::Use) {
                            return Err(format!(
                                "CallSource::Use in const `{def_path}` is unsupported"
                            ));
                        }
                        if !is_clean_unwind(*unwind, &is_cleanup) {
                            return Err(format!(
                                "unsupported Call unwind `{unwind:?}` in const `{def_path}`"
                            ));
                        }
                        let Some(next_bb) = *target else {
                            return Err(format!(
                                "unrecognized diverging call `{func:?}` in const `{def_path}`"
                            ));
                        };
                        if !destination.projection.is_empty() {
                            return Err(format!(
                                "projected call destination `{destination:?}` in const \
                                 `{def_path}` is unsupported"
                            ));
                        }
                        let (callee_did, callee_args) = extract_fn_def_callee(
                            tcx,
                            self.ctx.typing_env,
                            func,
                            subst_args,
                            &def_path,
                        )?;
                        if tcx.opt_associated_item(callee_did).is_some_and(|item| {
                            item.container == ty::AssocContainer::Trait
                                || item.trait_item_def_id().is_some()
                        }) {
                            return Err(format!(
                                "trait-method call `{}` in const `{def_path}` is unsupported",
                                canonical_def_path(tcx, callee_did)
                            ));
                        }
                        if ctfe::def_requires_caller_location(tcx, callee_did) {
                            return Err(format!(
                                "#[track_caller] call `{}` in const `{def_path}` is unsupported",
                                canonical_def_path(tcx, callee_did)
                            ));
                        }

                        let mut lowered_args = Vec::with_capacity(args.len());
                        for arg in args.iter() {
                            lowered_args.push(self.lower_operand(&arg.node, subst_args)?);
                        }
                        let dst_local = destination.local.as_u32();

                        if let Some(core_path) = core_def_path(tcx, callee_did) {
                            let expr = self.lower_core_skel_call(
                                &core_path,
                                callee_args,
                                lowered_args,
                                &def_path,
                            )?;
                            stmts.push(FamilySkelStmt::Assign { dst_local, expr });
                            FamilySkelTerm::Goto(next_bb.as_u32())
                        } else {
                            let Some(callee_local) = callee_did.as_local() else {
                                return Err(format!(
                                    "external call `{}` in const `{def_path}` is unsupported",
                                    canonical_def_path(tcx, callee_did)
                                ));
                            };
                            check_local_def_not_shadowing_external_crate(
                                tcx,
                                callee_local,
                                "const helper",
                            )?;
                            if !matches!(tcx.def_kind(callee_did), DefKind::Fn | DefKind::AssocFn)
                                || tcx.intrinsic(callee_did).is_some()
                                || !tcx.is_const_fn(callee_did)
                                || !tcx.is_mir_available(callee_did)
                            {
                                return Err(format!(
                                    "unsupported local call `{}` in const `{def_path}`",
                                    canonical_def_path(tcx, callee_did)
                                ));
                            }
                            let (fn_idx, child_depth) =
                                self.lower_const_body(callee_did, callee_args, false)?;
                            max_child_depth = max_child_depth.max(child_depth);
                            FamilySkelTerm::Call {
                                fn_idx,
                                args: lowered_args,
                                dst_local,
                                target: next_bb.as_u32(),
                            }
                        }
                    }
                    other => {
                        return Err(format!(
                            "unsupported terminator `{other:?}` in const `{def_path}`"
                        ));
                    }
                };
                blocks.push(FamilySkelBlock { stmts, term });
            }
            Ok(blocks)
        })();

        self.visiting.pop();
        self.fns[my_fn_idx].blocks = blocks_res?;
        Ok((my_fn_idx, max_child_depth + 1))
    }

    fn skel_arg_ty(
        &self,
        callee_args: ty::GenericArgsRef<'tcx>,
        idx: usize,
        path: &str,
    ) -> Result<ty::Ty<'tcx>, String> {
        let raw = callee_args
            .get(idx)
            .and_then(|a| a.as_type())
            .ok_or_else(|| format!("missing type argument {idx} in `{path}`"))?;
        self.ctx.normalize_ty(raw)
    }

    fn lower_core_skel_call(
        &mut self,
        path: &str,
        callee_args: ty::GenericArgsRef<'tcx>,
        lowered_args: Vec<FamilySkelOperand>,
        owner_path: &str,
    ) -> Result<FamilySkelExpr, String> {
        match path {
            "core::mem::size_of" | "core::mem::align_of" => {
                if !lowered_args.is_empty() {
                    return Err(format!(
                        "unexpected arguments to `{path}` in const `{owner_path}`"
                    ));
                }
                let raw = self.skel_arg_ty(callee_args, 0, path)?;
                let fty = self.lower_layout_query_ty(raw, path)?;
                Ok(if path == "core::mem::size_of" {
                    FamilySkelExpr::SizeOf(fty)
                } else {
                    FamilySkelExpr::AlignOf(fty)
                })
            }
            "core::num::nonzero::NonZero::<T>::new_unchecked"
            | "core::num::NonZero::<T>::new_unchecked" => {
                let [opnd]: [FamilySkelOperand; 1] = lowered_args
                    .try_into()
                    .map_err(|_| format!("unexpected arg count for `{path}`"))?;
                let inner = self.skel_arg_ty(callee_args, 0, path)?;
                let ty::Uint(u) = *inner.kind() else {
                    return Err(format!(
                        "unsupported signed/non-int NonZero `{inner:?}` in `{path}`"
                    ));
                };
                Ok(FamilySkelExpr::MkNonZero { width: classify_uint_width(u)?, opnd })
            }
            "core::num::nonzero::NonZero::<T>::get" | "core::num::NonZero::<T>::get" => {
                let [opnd]: [FamilySkelOperand; 1] = lowered_args
                    .try_into()
                    .map_err(|_| format!("unexpected arg count for `{path}`"))?;
                let inner = self.skel_arg_ty(callee_args, 0, path)?;
                if !matches!(inner.kind(), ty::Uint(_)) {
                    return Err(format!(
                        "unsupported signed/non-int NonZero `{inner:?}` in `{path}`"
                    ));
                }
                Ok(FamilySkelExpr::NonZeroGet(opnd))
            }
            "core::option::Option::<T>::unwrap" => {
                let [opnd]: [FamilySkelOperand; 1] = lowered_args
                    .try_into()
                    .map_err(|_| format!("unexpected arg count for `{path}`"))?;
                let inner = self.skel_arg_ty(callee_args, 0, path)?;
                let _ = classify_int_ty(inner)?;
                Ok(FamilySkelExpr::OptionUnwrap(opnd))
            }
            _ => {
                if let Some((signed, op)) = parse_const_skel_num_method(path) {
                    let [lhs, rhs]: [FamilySkelOperand; 2] = lowered_args
                        .try_into()
                        .map_err(|_| format!("unexpected arg count for `{path}`"))?;
                    if signed
                        && matches!(
                            op,
                            FamilySkelBinOp::DivCeil
                                | FamilySkelBinOp::NextMultipleOf
                                | FamilySkelBinOp::IsMultipleOf
                        )
                    {
                        return Err(format!(
                            "signed `{path}` is unsupported in const `{owner_path}`"
                        ));
                    }
                    return Ok(FamilySkelExpr::BinOp { op, lhs, rhs });
                }
                Err(format!("unsupported sysroot call `{path}` in const `{owner_path}`"))
            }
        }
    }

    fn lower_layout_query_ty(&mut self, raw: ty::Ty<'tcx>, path: &str) -> Result<FamilyTy, String> {
        let tcx = self.tcx();
        let fty = self.ctx.lower_ty(raw)?;
        if !raw.has_non_region_param() {
            let closed = extract_closed_ty(tcx, raw)?;
            if !closed.is_sized()
                || !closed.is_supported_v2_local()
                || closed.has_overflow_pair_v2()
            {
                return Err(format!("unsupported `{path}` type `{closed:?}` in const skeleton"));
            }
            let (size, align_log2) = closed
                .v2_layout()
                .ok_or_else(|| format!("closed `{path}` type `{raw:?}` lacks v2 layout"))?;
            if size > isize::MAX as usize {
                return Err(format!("closed `{path}` size {size} exceeds isize::MAX"));
            }
            let layout = tcx
                .layout_of(TypingEnv::fully_monomorphized().as_query_input(raw))
                .map_err(|err| format!("failed to compute layout for `{raw:?}`: {err}"))?;
            if layout.is_unsized()
                || layout.size.bytes() != size as u64
                || layout.align.abi.bytes().trailing_zeros() != align_log2
            {
                return Err(format!(
                    "closed `{path}::<{raw:?}>` model layout disagrees with rustc"
                ));
            }
        } else {
            check_open_size_of_family_ty(&fty)?;
            ensure_reconstructible_family_ty(tcx, &fty)?;
            if !self.ctx.size_of_tys.contains(&fty) {
                self.ctx.size_of_tys.push(fty.clone());
            }
        }
        Ok(fty)
    }

    fn lower_rvalue(
        &mut self,
        body: &mir::Body<'tcx>,
        rvalue: &mir::Rvalue<'tcx>,
        subst_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<FamilySkelExpr, String> {
        let tcx = self.tcx();
        Ok(match rvalue {
            mir::Rvalue::Use(op, _) => FamilySkelExpr::Use(self.lower_operand(op, subst_args)?),
            mir::Rvalue::BinaryOp(op, values) => {
                let skel_op = match *op {
                    mir::BinOp::Add | mir::BinOp::AddUnchecked => FamilySkelBinOp::Add,
                    mir::BinOp::Sub | mir::BinOp::SubUnchecked => FamilySkelBinOp::Sub,
                    mir::BinOp::Mul | mir::BinOp::MulUnchecked => FamilySkelBinOp::Mul,
                    mir::BinOp::Div => FamilySkelBinOp::Div,
                    mir::BinOp::Rem => FamilySkelBinOp::Rem,
                    mir::BinOp::AddWithOverflow => FamilySkelBinOp::AddWithOverflow,
                    mir::BinOp::SubWithOverflow => FamilySkelBinOp::SubWithOverflow,
                    mir::BinOp::MulWithOverflow => FamilySkelBinOp::MulWithOverflow,
                    mir::BinOp::Eq => FamilySkelBinOp::Eq,
                    mir::BinOp::Ne => FamilySkelBinOp::Ne,
                    mir::BinOp::Lt => FamilySkelBinOp::Lt,
                    mir::BinOp::Le => FamilySkelBinOp::Le,
                    mir::BinOp::Gt => FamilySkelBinOp::Gt,
                    mir::BinOp::Ge => FamilySkelBinOp::Ge,
                    other => {
                        return Err(format!("unsupported binary op `{other:?}` in const skeleton"));
                    }
                };
                FamilySkelExpr::BinOp {
                    op: skel_op,
                    lhs: self.lower_operand(&values.0, subst_args)?,
                    rhs: self.lower_operand(&values.1, subst_args)?,
                }
            }
            mir::Rvalue::UnaryOp(op, opnd) => {
                let opnd_ty = self.inst_and_norm_ty(opnd.ty(&body.local_decls, tcx), subst_args)?;
                let skel_op = match (*op, opnd_ty.kind()) {
                    (mir::UnOp::Not, ty::Bool) => FamilySkelUnOp::Not,
                    (mir::UnOp::Neg, ty::Int(_)) => FamilySkelUnOp::Neg,
                    _ => {
                        return Err(format!(
                            "unsupported unary op `{op:?}` on `{opnd_ty:?}` in const skeleton"
                        ));
                    }
                };
                FamilySkelExpr::UnOp { op: skel_op, opnd: self.lower_operand(opnd, subst_args)? }
            }
            mir::Rvalue::Cast(mir::CastKind::IntToInt, opnd, target_ty) => {
                let norm_ty = self.inst_and_norm_ty(*target_ty, subst_args)?;
                let ity = classify_int_ty(norm_ty)?;
                FamilySkelExpr::CastInt {
                    width: ity.width,
                    signed: ity.signed,
                    opnd: self.lower_operand(opnd, subst_args)?,
                }
            }
            mir::Rvalue::Discriminant(place) => {
                FamilySkelExpr::Discriminant(lower_skel_place(place)?)
            }
            mir::Rvalue::Aggregate(agg_kind, ops) => {
                let mut fields = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    fields.push(self.lower_operand(op, subst_args)?);
                }
                match &**agg_kind {
                    mir::AggregateKind::Tuple => FamilySkelExpr::MkStruct(fields),
                    mir::AggregateKind::Adt(adt_did, variant_idx, adt_args, _, active_field) => {
                        if active_field.is_some() {
                            return Err("union aggregate is unsupported in const skeleton".into());
                        }
                        if tcx.lang_items().option_type() == Some(*adt_did) {
                            let raw_inner =
                                adt_args.first().and_then(|a| a.as_type()).ok_or_else(|| {
                                    "missing Option payload type in const skeleton".to_owned()
                                })?;
                            let inner_ty = self.inst_and_norm_ty(raw_inner, subst_args)?;
                            let ity = classify_int_ty(inner_ty)?;
                            match (variant_idx.as_usize(), fields.len()) {
                                (0, 0) => FamilySkelExpr::MkOptionNone {
                                    width: ity.width,
                                    signed: ity.signed,
                                },
                                (1, 1) => FamilySkelExpr::MkOptionSome {
                                    width: ity.width,
                                    signed: ity.signed,
                                    opnd: fields.pop().unwrap(),
                                },
                                _ => {
                                    return Err(
                                        "unexpected Option aggregate shape in const skeleton"
                                            .into(),
                                    );
                                }
                            }
                        } else if adt_did.is_local() {
                            let adt = tcx.adt_def(*adt_did);
                            if adt.is_struct() && variant_idx.as_usize() == 0 {
                                FamilySkelExpr::MkStruct(fields)
                            } else if adt.is_enum() {
                                FamilySkelExpr::MkEnum { variant: variant_idx.as_usize(), fields }
                            } else {
                                return Err(format!(
                                    "unsupported local ADT aggregate `{adt_did:?}` in const \
                                     skeleton"
                                ));
                            }
                        } else {
                            return Err(format!(
                                "external ADT aggregate `{}` is unsupported in const skeleton",
                                canonical_def_path(tcx, *adt_did)
                            ));
                        }
                    }
                    other => {
                        return Err(format!("unsupported aggregate `{other:?}` in const skeleton"));
                    }
                }
            }
            other => return Err(format!("unsupported rvalue `{other:?}` in const skeleton")),
        })
    }

    fn lower_operand(
        &self,
        op: &mir::Operand<'tcx>,
        subst_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<FamilySkelOperand, String> {
        let tcx = self.tcx();
        match op {
            mir::Operand::Copy(p) | mir::Operand::Move(p) => {
                Ok(FamilySkelOperand::Place(lower_skel_place(p)?))
            }
            mir::Operand::Constant(constant) => {
                let raw_inst = ty::EarlyBinder::bind(constant.const_).instantiate(tcx, subst_args);
                let inst_const = tcx
                    .try_normalize_erasing_regions(self.ctx.typing_env, raw_inst)
                    .unwrap_or_else(|_| raw_inst.skip_norm_wip());
                if let mir::Const::Ty(_, ct) = inst_const {
                    let norm_ct = tcx
                        .try_normalize_erasing_regions(
                            self.ctx.typing_env,
                            ty::Unnormalized::new(ct),
                        )
                        .map_err(|_| format!("unnormalizable const `{ct:?}` in const skeleton"))?;
                    if let ty::ConstKind::Param(p) = norm_ct.kind() {
                        let &(slot, kind) =
                            self.ctx.const_index_to_slot.get(&p.index).ok_or_else(|| {
                                format!("unmapped const parameter `{p:?}` in const skeleton")
                            })?;
                        if matches!(kind, ConstParamKind::Char) {
                            return Err(
                                "char const parameter is unsupported in const skeleton".into()
                            );
                        }
                        return Ok(FamilySkelOperand::ConstParam { slot, kind });
                    }
                }
                if inst_const.has_non_region_param() {
                    return Err(format!(
                        "generic constant operand `{inst_const:?}` is unsupported in const \
                         skeleton"
                    ));
                }
                let mono_env = TypingEnv::fully_monomorphized();
                let raw_ty = tcx
                    .try_normalize_erasing_regions(
                        mono_env,
                        ty::EarlyBinder::bind(constant.const_.ty()).instantiate(tcx, subst_args),
                    )
                    .map_err(|_| {
                        format!(
                            "unnormalizable constant type `{:?}` in const skeleton",
                            constant.const_.ty()
                        )
                    })?;
                let mono_const = tcx
                    .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(inst_const))
                    .map_err(|_| {
                        format!("unnormalizable constant `{inst_const:?}` in const skeleton")
                    })?;
                let cval = ctfe::eval_mir_const_audited(tcx, mono_env, mono_const, constant.span)?;
                let val = decode_skel_const_val(tcx, raw_ty, cval)?;
                Ok(FamilySkelOperand::ConstVal(val))
            }
            other => Err(format!("unsupported operand `{other:?}` in const skeleton")),
        }
    }
}

fn lower_skel_place(place: &mir::Place<'_>) -> Result<FamilySkelPlace, String> {
    let mut projs = Vec::new();
    let elems = place.projection.as_slice();
    let mut idx = 0;
    while idx < elems.len() {
        match elems[idx] {
            mir::ProjectionElem::Field(field_idx, _) => {
                projs.push(FamilySkelProj::Field(field_idx.as_usize()));
                idx += 1;
            }
            mir::ProjectionElem::Downcast(_, variant) => {
                let Some(mir::ProjectionElem::Field(field_idx, _)) = elems.get(idx + 1) else {
                    return Err(format!(
                        "downcast without following field projection in `{place:?}` is \
                         unsupported in const skeleton"
                    ));
                };
                projs.push(FamilySkelProj::DowncastField {
                    variant: variant.as_usize(),
                    idx: field_idx.as_usize(),
                });
                idx += 2;
            }
            other => {
                return Err(format!(
                    "unsupported place projection `{other:?}` in `{place:?}` in const skeleton"
                ));
            }
        }
    }
    Ok(FamilySkelPlace { local_id: place.local.as_u32(), projs })
}

fn classify_int_width(i: ty::IntTy) -> Result<IntWidth, String> {
    Ok(match i {
        ty::IntTy::Isize => IntWidth::Isize,
        ty::IntTy::I8 => IntWidth::I8,
        ty::IntTy::I16 => IntWidth::I16,
        ty::IntTy::I32 => IntWidth::I32,
        ty::IntTy::I64 => IntWidth::I64,
        ty::IntTy::I128 => IntWidth::I128,
        #[allow(unreachable_patterns)]
        other => return Err(format!("unsupported signed int width `{other:?}`")),
    })
}

fn classify_uint_width(u: ty::UintTy) -> Result<IntWidth, String> {
    Ok(match u {
        ty::UintTy::Usize => IntWidth::Isize,
        ty::UintTy::U8 => IntWidth::I8,
        ty::UintTy::U16 => IntWidth::I16,
        ty::UintTy::U32 => IntWidth::I32,
        ty::UintTy::U64 => IntWidth::I64,
        ty::UintTy::U128 => IntWidth::I128,
        #[allow(unreachable_patterns)]
        other => return Err(format!("unsupported unsigned int width `{other:?}`")),
    })
}

fn classify_int_ty(ty: ty::Ty<'_>) -> Result<IntTy, String> {
    match *ty.kind() {
        ty::Int(i) => Ok(IntTy { width: classify_int_width(i)?, signed: true }),
        ty::Uint(u) => Ok(IntTy { width: classify_uint_width(u)?, signed: false }),
        _ => Err(format!("non-integer type `{ty:?}` in const skeleton")),
    }
}

fn decode_skel_const_val<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    cval: mir::ConstValue,
) -> Result<FamilySkelVal, String> {
    if ty.is_unit() {
        return match cval {
            mir::ConstValue::ZeroSized => Ok(FamilySkelVal::Unit),
            _ => Err("unit constant in const skeleton lacks ZeroSized value".into()),
        };
    }
    match *ty.kind() {
        ty::Bool => {
            let si = cval
                .try_to_scalar_int()
                .ok_or_else(|| "non-scalar bool constant in const skeleton".to_owned())?;
            let bits = si.to_bits_unchecked();
            if si.size().bits() != 8 || bits > 1 {
                return Err(format!("invalid bool scalar bits {bits} in const skeleton"));
            }
            Ok(FamilySkelVal::Bool(bits != 0))
        }
        ty::Int(i) => {
            let width = classify_int_width(i)?;
            let si = cval
                .try_to_scalar_int()
                .ok_or_else(|| format!("non-scalar signed int constant `{ty:?}`"))?;
            if si.size().bits() != u64::from(width.bits()) {
                return Err(format!("scalar size mismatch for `{ty:?}` in const skeleton"));
            }
            let bits = si.to_bits_unchecked();
            let shift = 128 - width.bits();
            let val = FamilyConstVal::Signed(((bits as i128) << shift) >> shift);
            Ok(FamilySkelVal::IntVal { width, signed: true, val })
        }
        ty::Uint(u) => {
            let width = classify_uint_width(u)?;
            let si = cval
                .try_to_scalar_int()
                .ok_or_else(|| format!("non-scalar unsigned int constant `{ty:?}`"))?;
            if si.size().bits() != u64::from(width.bits()) {
                return Err(format!("scalar size mismatch for `{ty:?}` in const skeleton"));
            }
            let bits = si.to_bits_unchecked();
            Ok(FamilySkelVal::IntVal { width, signed: false, val: FamilyConstVal::Unsigned(bits) })
        }
        ty::Adt(adt, args)
            if matches!(
                core_def_path(tcx, adt.did()).as_deref(),
                Some("core::num::nonzero::NonZero" | "core::num::NonZero")
            ) =>
        {
            let inner = args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| "missing NonZero inner type in const skeleton".to_owned())?;
            let ty::Uint(u) = *inner.kind() else {
                return Err(format!("signed/non-uint NonZero `{ty:?}` in const skeleton"));
            };
            let width = classify_uint_width(u)?;
            let si = cval
                .try_to_scalar_int()
                .ok_or_else(|| format!("non-scalar NonZero constant `{ty:?}`"))?;
            let bits = si.to_bits_unchecked();
            if si.size().bits() != u64::from(width.bits()) || bits == 0 {
                return Err(format!("invalid NonZero scalar bits {bits} in const skeleton"));
            }
            Ok(FamilySkelVal::NonZero { width, val: bits })
        }
        _ => Err(format!("unsupported constant value type `{ty:?}` in const skeleton")),
    }
}

fn parse_const_skel_num_method(path: &str) -> Option<(bool, FamilySkelBinOp)> {
    let rest = path.strip_prefix("core::num::<impl ")?;
    let (ty_name, method) = rest.split_once(">::")?;
    let signed = match ty_name {
        "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => true,
        "u8" | "u16" | "u32" | "u64" | "u128" | "usize" => false,
        _ => return None,
    };
    let op = match method {
        "wrapping_add" => FamilySkelBinOp::WrappingAdd,
        "wrapping_sub" => FamilySkelBinOp::WrappingSub,
        "wrapping_mul" => FamilySkelBinOp::WrappingMul,
        "checked_add" => FamilySkelBinOp::CheckedAdd,
        "checked_sub" => FamilySkelBinOp::CheckedSub,
        "checked_mul" => FamilySkelBinOp::CheckedMul,
        "div_ceil" => FamilySkelBinOp::DivCeil,
        "next_multiple_of" => FamilySkelBinOp::NextMultipleOf,
        "is_multiple_of" => FamilySkelBinOp::IsMultipleOf,
        _ => return None,
    };
    Some((signed, op))
}

fn extract_fn_def_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    func: &mir::Operand<'tcx>,
    subst_args: ty::GenericArgsRef<'tcx>,
    owner_path: &str,
) -> Result<(DefId, ty::GenericArgsRef<'tcx>), String> {
    let mir::Operand::Constant(func_const) = func else {
        return Err(format!("indirect call `{func:?}` in const `{owner_path}` is unsupported"));
    };
    if !matches!(func_const.const_, mir::Const::Val(mir::ConstValue::ZeroSized, _)) {
        return Err(format!("non-zero-sized callee in const `{owner_path}` is unsupported"));
    }
    let ty::FnDef(callee_did, raw_args) = *func_const.const_.ty().kind() else {
        return Err(format!(
            "unsupported call target `{}` in const `{owner_path}`",
            func_const.const_.ty()
        ));
    };
    let raw_inst = ty::EarlyBinder::bind(raw_args).instantiate(tcx, subst_args);
    let inst_args = tcx
        .try_normalize_erasing_regions(typing_env, raw_inst)
        .map_err(|_| format!("unnormalizable call arguments in const `{owner_path}`"))?;
    Ok((callee_did, inst_args))
}

fn is_clean_unwind(unwind: mir::UnwindAction, is_cleanup: &[bool]) -> bool {
    match unwind {
        mir::UnwindAction::Continue
        | mir::UnwindAction::Unreachable
        | mir::UnwindAction::Terminate(_) => true,
        mir::UnwindAction::Cleanup(bb) => is_cleanup.get(bb.as_usize()).copied().unwrap_or(false),
    }
}

fn classify_cleanup_blocks(body: &mir::Body<'_>, def_path: &str) -> Result<Vec<bool>, String> {
    let mut is_cleanup = vec![false; body.basic_blocks.len()];
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if !data.is_cleanup {
            continue;
        }
        for stmt in &data.statements {
            if !matches!(
                stmt.kind,
                mir::StatementKind::StorageLive(_)
                    | mir::StatementKind::StorageDead(_)
                    | mir::StatementKind::Nop
                    | mir::StatementKind::ConstEvalCounter
                    | mir::StatementKind::FakeRead(_)
                    | mir::StatementKind::PlaceMention(_)
            ) {
                return Err(format!(
                    "non-trivial cleanup statement `{:?}` in const `{def_path}` {bb:?}",
                    stmt.kind
                ));
            }
        }
        let Some(term) = &data.terminator else {
            return Err(format!("missing terminator in cleanup block `{def_path}` {bb:?}"));
        };
        if !matches!(
            term.kind,
            mir::TerminatorKind::UnwindResume | mir::TerminatorKind::UnwindTerminate(_)
        ) {
            return Err(format!(
                "non-trivial cleanup terminator `{:?}` in const `{def_path}` {bb:?}",
                term.kind
            ));
        }
        is_cleanup[bb.as_usize()] = true;
    }
    Ok(is_cleanup)
}

fn audit_panic_sink_block<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    data: &mir::BasicBlockData<'tcx>,
    subst_args: ty::GenericArgsRef<'tcx>,
) -> bool {
    let mono_env = TypingEnv::fully_monomorphized();
    let audit_op = |op: &mir::Operand<'tcx>| -> bool {
        let mir::Operand::Constant(c) = op else {
            return true;
        };
        let raw_inst = ty::EarlyBinder::bind(c.const_).instantiate(tcx, subst_args);
        let inst = tcx
            .try_normalize_erasing_regions(typing_env, raw_inst)
            .unwrap_or_else(|_| raw_inst.skip_norm_wip());
        if inst.has_non_region_param() {
            return false;
        }
        let Ok(mono_const) =
            tcx.try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(inst))
        else {
            return false;
        };
        ctfe::eval_mir_const_audited(tcx, mono_env, mono_const, c.span).is_ok()
    };

    for stmt in &data.statements {
        match &stmt.kind {
            mir::StatementKind::StorageLive(_)
            | mir::StatementKind::StorageDead(_)
            | mir::StatementKind::Nop
            | mir::StatementKind::ConstEvalCounter
            | mir::StatementKind::FakeRead(_)
            | mir::StatementKind::PlaceMention(_) => {}
            mir::StatementKind::Assign(assign) => match &assign.1 {
                mir::Rvalue::Use(op, _) | mir::Rvalue::Cast(_, op, _) => {
                    if !audit_op(op) {
                        return false;
                    }
                }
                mir::Rvalue::Ref(..) | mir::Rvalue::RawPtr(..) => {}
                mir::Rvalue::Aggregate(_, ops) => {
                    if !ops.iter().all(audit_op) {
                        return false;
                    }
                }
                _ => return false,
            },
            _ => return false,
        }
    }
    if let Some(term) = &data.terminator
        && let mir::TerminatorKind::Call { args, .. } = &term.kind
    {
        return args.iter().all(|a| audit_op(&a.node));
    }
    true
}

fn classify_panic_sink_blocks<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    subst_args: ty::GenericArgsRef<'tcx>,
    is_cleanup: &[bool],
) -> Result<Vec<bool>, String> {
    let mut is_panic = vec![false; body.basic_blocks.len()];

    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let idx = bb.as_usize();
        if is_cleanup[idx] {
            continue;
        }
        let Some(term) = &data.terminator else {
            continue;
        };
        match &term.kind {
            mir::TerminatorKind::Unreachable => {
                if audit_panic_sink_block(tcx, typing_env, data, subst_args) {
                    is_panic[idx] = true;
                }
            }
            mir::TerminatorKind::Call { func, target: None, unwind, .. } => {
                if is_clean_unwind(*unwind, is_cleanup)
                    && let mir::Operand::Constant(fc) = func
                    && matches!(fc.const_, mir::Const::Val(mir::ConstValue::ZeroSized, _))
                    && let ty::FnDef(did, _) = *fc.const_.ty().kind()
                    && matches!(
                        core_def_path(tcx, did).as_deref(),
                        Some(
                            "core::panicking::panic"
                                | "core::panicking::panic_explicit"
                                | "core::panicking::panic_fmt"
                                | "core::panicking::panic_display"
                                | "core::panicking::panic_nounwind"
                                | "core::panicking::const_panic_fmt"
                                | "core::panicking::assert_failed"
                        )
                    )
                    && audit_panic_sink_block(tcx, typing_env, data, subst_args)
                {
                    is_panic[idx] = true;
                }
            }
            _ => {}
        }
    }

    // Backward fixed point across `core::fmt::*` formatting setup blocks and
    // unconditional `Goto`s leading strictly into panic sinks.
    let mut changed = true;
    while changed {
        changed = false;
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            let idx = bb.as_usize();
            if is_cleanup[idx] || is_panic[idx] {
                continue;
            }
            let Some(term) = &data.terminator else {
                continue;
            };
            let leads_to_panic = match &term.kind {
                mir::TerminatorKind::Goto { target } => {
                    is_panic[target.as_usize()]
                        && audit_panic_sink_block(tcx, typing_env, data, subst_args)
                }
                mir::TerminatorKind::Call { func, target: Some(next), unwind, .. } => {
                    if is_panic[next.as_usize()]
                        && is_clean_unwind(*unwind, is_cleanup)
                        && let mir::Operand::Constant(fc) = func
                        && matches!(fc.const_, mir::Const::Val(mir::ConstValue::ZeroSized, _))
                        && let ty::FnDef(did, _) = *fc.const_.ty().kind()
                        && core_def_path(tcx, did)
                            .as_deref()
                            .is_some_and(|p| p.starts_with("core::fmt::"))
                        && audit_panic_sink_block(tcx, typing_env, data, subst_args)
                    {
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if leads_to_panic {
                is_panic[idx] = true;
                changed = true;
            }
        }
    }

    Ok(is_panic)
}

fn check_acyclic_and_clean_unwinds(
    body: &mir::Body<'_>,
    is_cleanup: &[bool],
    is_panic: &[bool],
    def_path: &str,
) -> Result<(), String> {
    // 0 = unvisited, 1 = visiting (on stack), 2 = finished.
    let mut state = vec![0u8; body.basic_blocks.len()];
    fn dfs(
        body: &mir::Body<'_>,
        is_cleanup: &[bool],
        is_panic: &[bool],
        def_path: &str,
        bb: usize,
        state: &mut [u8],
    ) -> Result<(), String> {
        if bb >= body.basic_blocks.len() || is_cleanup[bb] || is_panic[bb] {
            return Ok(());
        }
        match state[bb] {
            1 => {
                return Err(format!("loop or cycle in const `{def_path}` CFG is unsupported"));
            }
            2 => return Ok(()),
            _ => {}
        }
        state[bb] = 1;
        let data = &body.basic_blocks[mir::BasicBlock::from_usize(bb)];
        if let Some(term) = &data.terminator {
            match &term.kind {
                mir::TerminatorKind::Goto { target } => {
                    dfs(body, is_cleanup, is_panic, def_path, target.as_usize(), state)?;
                }
                mir::TerminatorKind::SwitchInt { targets, .. } => {
                    for (_, tgt) in targets.iter() {
                        dfs(body, is_cleanup, is_panic, def_path, tgt.as_usize(), state)?;
                    }
                    dfs(
                        body,
                        is_cleanup,
                        is_panic,
                        def_path,
                        targets.otherwise().as_usize(),
                        state,
                    )?;
                }
                mir::TerminatorKind::Assert { target, .. } => {
                    dfs(body, is_cleanup, is_panic, def_path, target.as_usize(), state)?;
                }
                mir::TerminatorKind::Call { target: Some(next), .. } => {
                    dfs(body, is_cleanup, is_panic, def_path, next.as_usize(), state)?;
                }
                mir::TerminatorKind::Return
                | mir::TerminatorKind::Unreachable
                | mir::TerminatorKind::Call { target: None, .. } => {}
                _ => {}
            }
        }
        state[bb] = 2;
        Ok(())
    }
    dfs(body, is_cleanup, is_panic, def_path, 0, &mut state)
}
