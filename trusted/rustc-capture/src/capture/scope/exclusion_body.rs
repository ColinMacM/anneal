// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--exclude-trait` disjointness checks of unsizing casts, drops,
//! constants, and MIR bodies against the [`ExclusionIndex`].

use std::collections::{BTreeSet, HashSet};

use rustc_middle::mir;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::visit::Visitor as MirVisitor;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv, VtblEntry};
use rustc_span::def_id::DefId;

use crate::extract;

use super::ExclusionIndex;

impl ExclusionIndex {
    /// Check a `PointerCoercion::Unsize` coercion (`source_ty -> target_ty`)
    /// for any `dyn` target naming an excluded trait (or a subtrait of one),
    /// and for any vtable method entry (`VtblEntry::Method(instance)`) in
    /// `tcx.vtable_entries` that resolves into `excluded_defs`.
    ///
    /// Upstream `vtable_entries` returns `&'tcx [VtblEntry<'tcx>]` covering
    /// "all methods of the trait, including those of its supertraits".
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L1559-L1562
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/vtable.rs#L13-L25
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1220-L1245
    pub(in crate::capture) fn check_unsize_cast<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        source_ty: ty::Ty<'tcx>,
        target_ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        self.check_ty_mentions(tcx, typing_env, source_ty, context)?;
        self.check_ty_mentions(tcx, typing_env, target_ty, context)?;
        if source_ty.has_non_region_param()
            || target_ty.has_non_region_param()
            || source_ty.has_non_region_infer()
            || target_ty.has_non_region_infer()
            || source_ty.references_error()
            || target_ty.references_error()
        {
            return Ok(());
        }
        let (src_tail, dst_tail) = match (source_ty.kind(), target_ty.kind()) {
            (
                &ty::Ref(_, src_pt, _),
                &ty::Ref(_, dst_pt, _) | &ty::RawPtr(dst_pt, _),
            )
            | (&ty::RawPtr(src_pt, _), &ty::RawPtr(dst_pt, _)) => {
                tcx.struct_lockstep_tails_for_codegen(src_pt, dst_pt, typing_env)
            }
            _ => (source_ty, target_ty),
        };
        if let ty::Dynamic(preds, ..) = *dst_tail.kind()
            && !src_tail.is_trait()
            && let Some(principal) = preds.principal()
        {
            self.check_trait_or_supertraits(tcx, principal.def_id(), context)?;
            let trait_ref =
                tcx.instantiate_bound_regions_with_erased(principal.with_self_ty(tcx, src_tail));
            for entry in tcx.vtable_entries(trait_ref) {
                if let VtblEntry::Method(instance) = *entry {
                    self.check_def_id(tcx, instance.def_id(), context)?;
                }
            }
        }
        Ok(())
    }

    pub(in crate::capture) fn check_drop_ty<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        drop_ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        self.check_ty_mentions(tcx, typing_env, drop_ty, context)?;
        for arg in drop_ty.walk() {
            if let Some(nested) = arg.as_type()
                && let ty::Adt(adt, _) = *nested.kind()
                && let Some(dtor) = adt.destructor(tcx)
            {
                self.check_def_id(tcx, dtor.did, context)?;
            }
        }
        Ok(())
    }

    pub(in crate::capture) fn check_const_alloc<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        alloc_id: AllocId,
        seen: &mut BTreeSet<AllocId>,
        context: &str,
    ) -> extract::Result<()> {
        if !seen.insert(alloc_id) {
            return Ok(());
        }
        match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Static(def_id) => self.check_def_id(tcx, def_id, context),
            GlobalAlloc::Function { instance, .. } => {
                self.check_def_id(tcx, instance.def_id(), context)
            }
            GlobalAlloc::VTable(vtable_ty, dyn_ty) => {
                if let Some(principal_did) = dyn_ty.principal_def_id() {
                    self.check_trait_or_supertraits(tcx, principal_did, context)?;
                }
                if let Some(principal) = dyn_ty.principal() {
                    let trait_ref = tcx.instantiate_bound_regions_with_erased(
                        principal.with_self_ty(tcx, vtable_ty),
                    );
                    for entry in tcx.vtable_entries(trait_ref) {
                        if let VtblEntry::Method(instance) = *entry {
                            self.check_def_id(tcx, instance.def_id(), context)?;
                        }
                    }
                }
                Ok(())
            }
            GlobalAlloc::Memory(alloc) => {
                for &prov in alloc.inner().provenance().ptrs().values() {
                    self.check_const_alloc(tcx, prov.alloc_id(), seen, context)?;
                }
                Ok(())
            }
            GlobalAlloc::TypeId { .. } => Ok(()),
        }
    }

    /// Check a MIR constant operand, including any promoted MIR body referenced
    /// by `Const::Unevaluated { promoted: Some(p), .. }` via `tcx.promoted_mir`
    /// ("This function returns all promoteds in the specified body.").
    /// `promoted_mir` steals only `tcx.mir_promoted(def).1`, never the main
    /// `Runtime(PostCleanup)` body.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L741-L750
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L821-L838
    pub(in crate::capture) fn check_mir_const<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        constant: mir::Const<'tcx>,
        seen_promoted: &mut HashSet<(DefId, mir::Promoted)>,
        context: &str,
    ) -> extract::Result<()> {
        self.check_ty_mentions(tcx, typing_env, constant.ty(), context)?;
        match constant {
            mir::Const::Unevaluated(uv, _) => {
                self.check_def_id(tcx, uv.def, context)?;
                if let Some(promoted) = uv.promoted
                    && seen_promoted.insert((uv.def, promoted))
                {
                    let promoteds = tcx.promoted_mir(uv.def);
                    let Some(promoted_body) = promoteds.get(promoted) else {
                        return Err(format!(
                            "{context} references missing promoted `{promoted:?}` in `{}`",
                            tcx.def_path_str(uv.def)
                        ));
                    };
                    self.check_body_disjoint_inner(
                        tcx,
                        typing_env,
                        promoted_body,
                        seen_promoted,
                    )
                    .map_err(|reason| {
                        format!(
                            "{context} (promoted `{promoted:?}` of `{}`): {reason}",
                            tcx.def_path_str(uv.def)
                        )
                    })?;
                }
            }
            mir::Const::Val(val, _) => {
                let mut seen = BTreeSet::new();
                match val {
                    mir::ConstValue::Scalar(Scalar::Ptr(ptr, _)) => {
                        self.check_const_alloc(tcx, ptr.provenance.alloc_id(), &mut seen, context)?;
                    }
                    mir::ConstValue::Indirect { alloc_id, .. }
                    | mir::ConstValue::Slice { alloc_id, .. } => {
                        self.check_const_alloc(tcx, alloc_id, &mut seen, context)?;
                    }
                    mir::ConstValue::ZeroSized | mir::ConstValue::Scalar(Scalar::Int(_)) => {}
                }
            }
            mir::Const::Ty(..) => {}
        }
        Ok(())
    }

    /// Inspect a `Runtime(PostCleanup)` or CTFE MIR body for any reference to
    /// an excluded trait or excluded local definition (direct calls, fn-item
    /// constants, `ReifyFnPointer`/`ClosureFnPointer`/`Unsize` coercions,
    /// `required_consts`, promoted bodies, local/constant types, and global
    /// allocations).
    pub(in crate::capture) fn check_body_disjoint<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        body: &mir::Body<'tcx>,
    ) -> extract::Result<()> {
        if self.excluded_traits.is_empty() {
            return Ok(());
        }
        let mut seen_promoted = HashSet::new();
        self.check_body_disjoint_inner(tcx, typing_env, body, &mut seen_promoted)
    }

    pub(in crate::capture) fn check_body_disjoint_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        body: &mir::Body<'tcx>,
        seen_promoted: &mut HashSet<(DefId, mir::Promoted)>,
    ) -> extract::Result<()> {
        for decl in body.local_decls.iter() {
            self.check_ty_mentions(tcx, typing_env, decl.ty, "MIR local declaration")?;
        }
        if let Some(req_consts) = body.required_consts.as_deref() {
            for const_op in req_consts {
                self.check_mir_const(
                    tcx,
                    typing_env,
                    const_op.const_,
                    seen_promoted,
                    "MIR required_consts",
                )?;
            }
        }
        struct DisjointVisitor<'a, 'tcx> {
            index: &'a ExclusionIndex,
            tcx: TyCtxt<'tcx>,
            typing_env: TypingEnv<'tcx>,
            body: &'a mir::Body<'tcx>,
            seen_promoted: &'a mut HashSet<(DefId, mir::Promoted)>,
            violation: Option<String>,
        }
        impl<'tcx> DisjointVisitor<'_, 'tcx> {
            fn record(&mut self, res: extract::Result<()>) {
                if self.violation.is_none()
                    && let Err(msg) = res
                {
                    self.violation = Some(msg);
                }
            }
        }
        impl<'tcx> MirVisitor<'tcx> for DisjointVisitor<'_, 'tcx> {
            fn visit_terminator(
                &mut self,
                terminator: &mir::Terminator<'tcx>,
                location: mir::Location,
            ) {
                if self.violation.is_some() {
                    return;
                }
                match &terminator.kind {
                    mir::TerminatorKind::Call { func, .. }
                    | mir::TerminatorKind::TailCall { func, .. } => {
                        let fn_ty = func.ty(self.body, self.tcx);
                        let res = self.index.check_fn_ty(
                            self.tcx,
                            self.typing_env,
                            fn_ty,
                            "direct call",
                        );
                        self.record(res);
                    }
                    mir::TerminatorKind::Drop { place, .. } => {
                        let drop_ty = place.ty(self.body, self.tcx).ty;
                        let res = self.index.check_drop_ty(
                            self.tcx,
                            self.typing_env,
                            drop_ty,
                            "drop terminator",
                        );
                        self.record(res);
                    }
                    mir::TerminatorKind::InlineAsm { operands, .. } => {
                        for op in operands {
                            if let mir::InlineAsmOperand::SymFn { value } = op {
                                let res = self.index.check_fn_ty(
                                    self.tcx,
                                    self.typing_env,
                                    value.const_.ty(),
                                    "inline asm sym fn",
                                );
                                self.record(res);
                            }
                        }
                    }
                    _ => {}
                }
                self.super_terminator(terminator, location);
            }

            fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
                if self.violation.is_some() {
                    return;
                }
                match rvalue {
                    mir::Rvalue::Cast(
                        mir::CastKind::PointerCoercion(PointerCoercion::Unsize, _),
                        operand,
                        target_ty,
                    ) => {
                        let source_ty = operand.ty(self.body, self.tcx);
                        let res = self.index.check_unsize_cast(
                            self.tcx,
                            self.typing_env,
                            source_ty,
                            *target_ty,
                            "Unsize coercion",
                        );
                        self.record(res);
                    }
                    mir::Rvalue::Cast(
                        mir::CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _),
                        operand,
                        _,
                    ) => {
                        let fn_ty = operand.ty(self.body, self.tcx);
                        let res = self.index.check_fn_ty(
                            self.tcx,
                            self.typing_env,
                            fn_ty,
                            "reify-to-fn-ptr cast",
                        );
                        self.record(res);
                    }
                    mir::Rvalue::Cast(
                        mir::CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_), _),
                        operand,
                        _,
                    ) => {
                        let closure_ty = operand.ty(self.body, self.tcx);
                        let res = self.index.check_fn_ty(
                            self.tcx,
                            self.typing_env,
                            closure_ty,
                            "closure-to-fn-ptr cast",
                        );
                        self.record(res);
                    }
                    _ => {}
                }
                self.super_rvalue(rvalue, location);
            }

            fn visit_const_operand(
                &mut self,
                constant: &mir::ConstOperand<'tcx>,
                location: mir::Location,
            ) {
                if self.violation.is_some() {
                    return;
                }
                let res = self.index.check_mir_const(
                    self.tcx,
                    self.typing_env,
                    constant.const_,
                    self.seen_promoted,
                    "MIR constant",
                );
                self.record(res);
                self.super_const_operand(constant, location);
            }
        }
        let mut visitor = DisjointVisitor {
            index: self,
            tcx,
            typing_env,
            body,
            seen_promoted,
            violation: None,
        };
        visitor.visit_body(body);
        if let Some(msg) = visitor.violation {
            return Err(msg);
        }
        Ok(())
    }

    /// Inspect `tcx.optimized_mir(def).mentioned_items` after all
    /// `Runtime(PostCleanup)` bodies have been extracted so `optimized_mir`
    /// never steals a body prematurely.
    ///
    /// `rustc_mir_transform::mentioned_items::MentionedItems` runs inside
    /// `inner_optimized_mir` ("Before doing anything, remember which items are
    /// being mentioned so that the set of items visited does not depend on the
    /// optimization level") and populates `Body::mentioned_items` with
    /// `MentionedItem::{Fn, Drop, UnsizeCast, Closure}`. Keep the match
    /// exhaustive and fail closed if `mentioned_items` is `None`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L189-L202
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L273-L285
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L802-L805
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/mentioned_items.rs#L35-L120
    ///
    /// For an `instance` of a generic `def`, each mentioned item is first
    /// instantiated with the instance's arguments, as `rustc`'s
    /// monomorphization collector does with `mentioned_items`, so the checks
    /// see the concrete types the instance runs with.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1355-L1362
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L691-L702
    pub(in crate::capture) fn check_mentioned_items<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def: DefId,
        instance: Option<ty::Instance<'tcx>>,
        typing_env: TypingEnv<'tcx>,
    ) -> extract::Result<()> {
        if self.excluded_traits.is_empty() {
            return Ok(());
        }
        let opt_body = tcx.optimized_mir(def);
        let Some(mentioned) = opt_body.mentioned_items.as_deref() else {
            return Err("MIR mentioned_items unavailable for exclusion disjointness check".into());
        };
        let concrete = |t: ty::Ty<'tcx>| -> extract::Result<ty::Ty<'tcx>> {
            match instance {
                None => Ok(t),
                Some(instance) => instance
                    .try_instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        typing_env,
                        ty::EarlyBinder::bind(t),
                    )
                    .map_err(|_| {
                        format!(
                            "failed to instantiate MIR mentioned item `{t}` for `{}`",
                            tcx.def_path_str_with_args(instance.def_id(), instance.args)
                        )
                    }),
            }
        };
        for item in mentioned {
            match item.node {
                mir::MentionedItem::Fn(fn_ty) => {
                    self.check_fn_ty(tcx, typing_env, concrete(fn_ty)?, "MIR mentioned_items::Fn")?;
                }
                mir::MentionedItem::Drop(drop_ty) => {
                    self.check_drop_ty(
                        tcx,
                        typing_env,
                        concrete(drop_ty)?,
                        "MIR mentioned_items::Drop",
                    )?;
                }
                mir::MentionedItem::UnsizeCast { source_ty, target_ty } => {
                    self.check_unsize_cast(
                        tcx,
                        typing_env,
                        concrete(source_ty)?,
                        concrete(target_ty)?,
                        "MIR mentioned_items::UnsizeCast",
                    )?;
                }
                mir::MentionedItem::Closure(closure_ty) => {
                    self.check_fn_ty(
                        tcx,
                        typing_env,
                        concrete(closure_ty)?,
                        "MIR mentioned_items::Closure",
                    )?;
                }
            }
        }
        Ok(())
    }
}
