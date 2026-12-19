// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Member-independent MIR family lowering.
//!
//! Lowers crate-local generic bodies (without trait-method calls or unmodeled
//! const assertions) once from `tcx.mir_drops_elaborated_and_const_checked`
//! into [`FamilyBody`], enforcing every member-independent lowering invariant:
//!
//! - `.useRetag` whenever `WithRetag::Yes` on parameter-mentioning operands;
//! - fail-closed refusal of `Rvalue::CopyForDeref` (matching concrete capture
//!   and `Trusted/MirAst/Rvalues.lean`);
//! - `Drop` retained on parameter-mentioning places;
//! - `core::mem::size_of::<T>()` never folded (lowered to
//!   [`FamilyCoreCallOp::MemSizeOf`]);
//! - pure generic `required_consts` (`const { assert!(...) }`) lowered into
//!   `0`-TCB `ConstSkel` skeletons under [`HypClass::ConstAssertion`];
//! - fail-closed rejection of trait-method calls, unmodeled generic const
//!   assertions, and member-dependent lowering decisions.
//!
//! Upstream `Runtime(PostCleanup)` MIR, `Generics`,
//! `Rvalue::Use`/`CopyForDeref`, `Instance::try_resolve`,
//! `def_path_str_with_args`, `TargetDataLayout`, and `Allocation` provenance
//! contracts follow pinned `rust-lang/rust`
//! (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L211-L271
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L112-L121
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1488
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L502
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2191-L2210
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L597-L615
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/allocation.rs#L698-L737

use std::collections::{BTreeMap, BTreeSet};

use rustc_abi::{ExternAbi, FieldsShape};
use rustc_ast::Mutability as AstMutability;
use rustc_hir::def::DefKind;
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir::{self, visit::Visitor as MirVisitor},
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::{
    Span,
    def_id::{DefId, LocalDefId},
};
use rustc_target::spec::PanicStrategy;

use super::{
    const_skel::lower_generic_required_const,
    hypotheses::{
        BuiltinHyp, ClassifiedPredicate, FamilySkelExpr, FamilySkelStmt, HypClass,
        PredicateDisposition, classify_predicates,
    },
    ir::{
        CalleeSlot, CalleeSlotKind, ConstParamKind, ConstParamSlot, EnumLayoutSlot, FamilyArrayLen,
        FamilyBlock, FamilyBody, FamilyCallVia, FamilyConst, FamilyConstBinOp, FamilyConstExpr,
        FamilyConstUnOp, FamilyConstVal, FamilyCoreCallOp, FamilyEnumKind, FamilyFnTraitKind,
        FamilyEnumLayoutVal, FamilyGenArgs, FamilyGenericArg, FamilyOperand, FamilyPlace,
        FamilyPlaceElem, FamilyRvalue, FamilySchema, FamilyStatement, FamilyStructLayoutVal,
        FamilyTerminator, FamilyTy, LayoutSlot, LayoutSlotTarget, StructReprKind, TyParamSlot,
    },
};
use crate::{
    capture::{finalize_session_ctfe_audit, verify_session_crate_admission},
    ctfe,
    extract::{
        UnwindMode, compute_panic_format_erasure, mentions_core_atomic,
        ty as extract_any_closed_ty, ty_nested as extract_any_closed_nested_ty,
        validate_dead_cleanup_blocks, validate_unwind_cleanup_blocks,
    },
    ir::{self, ConstLit, IntTy, IntWidth, StructTy},
    mir_shared::{
        canonical_def_path, check_nested_mut_ref_copies, check_non_null_rvalue, codegen_attrs,
        core_def_path, core_or_alloc_def_path, decode_rodata_ref_lit, decode_scalar_bits, enum_id,
        find_shadowed_impl_header_component, find_shadowed_local_def_in_args, instance_path,
        is_core_range, is_global_allocator, is_nonnull_ptr_ty, is_uninstantiated_callable,
        local_adt_instance_key, local_def_shadowed_external_crate, struct_id,
    },
    tripwires,
};

/// `extract::ty` for a closed type in family lowering, refusing atomics (see
/// [`refuse_atomic`]) once `extract::ty` has admitted the type.
pub(super) fn extract_closed_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Result<ir::Ty, String> {
    let lowered = extract_any_closed_ty(tcx, t)?;
    refuse_atomic(tcx, t)?;
    Ok(lowered)
}

/// `extract::ty_nested` for a closed type in family lowering, refusing
/// atomics (see [`refuse_atomic`]) once `extract::ty_nested` has admitted
/// the type.
fn extract_closed_nested_ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty, String> {
    let lowered = extract_any_closed_nested_ty(tcx, t)?;
    refuse_atomic(tcx, t)?;
    Ok(lowered)
}

/// Refuse a closed type that mentions `core::sync::atomic::Atomic<T>`, even
/// in a field of a struct or enum. Concrete capture admits an atomic as a
/// raw-pointer pointee only together with its refusal of every deref of, and
/// every `core` call other than a pointer cast on, such a pointer
/// (`extract::atomic`). Family lowering does not repeat those checks, so it
/// admits no atomic at all.
fn refuse_atomic<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<(), String> {
    if mentions_core_atomic(tcx, t) {
        return Err(format!("atomic types are unsupported in generic family capture: {t:?}"));
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FamilyFnCallPlan {
    tuple_local: usize,
    assign_stmt_idx: Option<usize>,
    fresh_arg_locals: Vec<u32>,
    arg_tys: Vec<FamilyTy>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CalleeDedupeKey {
    Closed(String),
    OpenFamily { def_id: u32, callee_args: Vec<FamilyGenericArg> },
    TraitMethod {
        method_def_path: String,
        is_local_trait: bool,
        method_args: Vec<FamilyGenericArg>,
    },
    CoreCombinator {
        path: String,
        combinator_args: Vec<FamilyGenericArg>,
    },
    FnTraitCall {
        fn_kind: FamilyFnTraitKind,
        self_slot: usize,
        env_ty: FamilyTy,
        arg_tys: Vec<FamilyTy>,
        ret_ty: FamilyTy,
    },
}

pub(super) struct LoweringCtx<'tcx> {
    pub(super) tcx: TyCtxt<'tcx>,
    pub(super) typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    def_path: String,
    tys: Vec<TyParamSlot>,
    consts: Vec<ConstParamSlot>,
    ty_index_to_slot: BTreeMap<u32, usize>,
    pub(super) const_index_to_slot: BTreeMap<u32, (usize, ConstParamKind)>,
    layouts: Vec<LayoutSlot>,
    layout_adt_dids: Vec<Option<DefId>>,
    enum_layouts: Vec<EnumLayoutSlot>,
    enum_layout_dids: Vec<DefId>,
    callees: Vec<CalleeSlot>,
    callee_dedupe: Vec<(CalleeDedupeKey, usize)>,
    callee_identity_owner: BTreeMap<String, LocalDefId>,
    called_traits: std::collections::HashSet<DefId>,
    closed_local_callees: Vec<LocalDefId>,
    closed_instance_callees: Vec<ty::Instance<'tcx>>,
    dropped_tys: Vec<FamilyTy>,
    pub(super) size_of_tys: Vec<FamilyTy>,
    slice_is_empty_elems: Vec<FamilyTy>,
    slice_split_at_elems: Vec<FamilyTy>,
    mem_replace_tys: Vec<FamilyTy>,
    mem_zeroed_tys: Vec<FamilyTy>,
    size_of_val_tys: Vec<FamilyTy>,
    pointee_layout_tys: Vec<FamilyTy>,
    raw_ptr_pointee_tys: Vec<FamilyTy>,
    ptr_cast_src_tys: Vec<FamilyTy>,
    ptr_cast_dst_tys: Vec<FamilyTy>,
    address_of_base_tys: Vec<FamilyTy>,
    lowered_unit_consts: Vec<(DefId, ty::GenericArgsRef<'tcx>)>,
    visiting_adt_tys: Vec<ty::Ty<'tcx>>,
    cleanup_blocks: Option<Vec<bool>>,
    elide_dead_cleanup_blocks: bool,
    fn_call_plans: BTreeMap<mir::BasicBlock, FamilyFnCallPlan>,
    extra_local_tys: Vec<FamilyTy>,
    block_prelude_stmts: BTreeMap<mir::BasicBlock, Vec<FamilyStatement>>,
}

impl<'tcx> LoweringCtx<'tcx> {
    fn new(tcx: TyCtxt<'tcx>, local: LocalDefId) -> Result<Self, String> {
        let def_id = local.to_def_id();
        let def_path = canonical_def_path(tcx, def_id);
        let typing_env = TypingEnv::non_body_analysis(tcx, def_id);

        let param_owner = if tcx.def_kind(def_id) == DefKind::Closure {
            let (_, parent_fn) = crate::extract::check_plain_closure_def(tcx, def_id)?;
            parent_fn.to_def_id()
        } else {
            def_id
        };
        let mut raw_params = Vec::new();
        collect_params_in_order(tcx, param_owner, &mut raw_params);

        let mut tys = Vec::new();
        let mut consts = Vec::new();
        let mut ty_index_to_slot = BTreeMap::new();
        let mut const_index_to_slot = BTreeMap::new();

        for param in raw_params {
            match &param.kind {
                ty::GenericParamDefKind::Lifetime => {}
                ty::GenericParamDefKind::Type { .. } => {
                    let slot = tys.len();
                    ty_index_to_slot.insert(param.index, slot);
                    tys.push(TyParamSlot {
                        slot,
                        rust_index: param.index,
                        name: param.name.as_str().to_owned(),
                    });
                }
                ty::GenericParamDefKind::Const { .. } => {
                    let cty = tcx
                        .try_normalize_erasing_regions(
                            typing_env,
                            tcx.type_of(param.def_id).instantiate_identity(),
                        )
                        .map_err(|_| {
                            format!(
                                "unnormalizable const parameter `{}` type in `{def_path}`",
                                param.name
                            )
                        })?;
                    let kind = classify_const_param_ty(cty).ok_or_else(|| {
                        format!(
                            "unsupported const parameter `{}` type `{cty:?}` in `{def_path}`",
                            param.name
                        )
                    })?;
                    let slot = consts.len();
                    const_index_to_slot.insert(param.index, (slot, kind));
                    consts.push(ConstParamSlot {
                        slot,
                        rust_index: param.index,
                        name: param.name.as_str().to_owned(),
                        kind,
                    });
                }
                #[allow(unreachable_patterns)]
                other => {
                    return Err(format!(
                        "unsupported generic parameter `{}` kind `{other:?}` in `{def_path}`",
                        param.name
                    ));
                }
            }
        }

        Ok(Self {
            tcx,
            typing_env,
            def_id,
            def_path,
            tys,
            consts,
            ty_index_to_slot,
            const_index_to_slot,
            layouts: Vec::new(),
            layout_adt_dids: Vec::new(),
            enum_layouts: Vec::new(),
            enum_layout_dids: Vec::new(),
            callees: Vec::new(),
            callee_dedupe: Vec::new(),
            callee_identity_owner: BTreeMap::new(),
            called_traits: std::collections::HashSet::new(),
            closed_local_callees: Vec::new(),
            closed_instance_callees: Vec::new(),
            dropped_tys: Vec::new(),
            size_of_tys: Vec::new(),
            slice_is_empty_elems: Vec::new(),
            slice_split_at_elems: Vec::new(),
            mem_replace_tys: Vec::new(),
            mem_zeroed_tys: Vec::new(),
            size_of_val_tys: Vec::new(),
            pointee_layout_tys: Vec::new(),
            raw_ptr_pointee_tys: Vec::new(),
            ptr_cast_src_tys: Vec::new(),
            ptr_cast_dst_tys: Vec::new(),
            address_of_base_tys: Vec::new(),
            lowered_unit_consts: Vec::new(),
            visiting_adt_tys: Vec::new(),
            cleanup_blocks: None,
            elide_dead_cleanup_blocks: false,
            fn_call_plans: BTreeMap::new(),
            extra_local_tys: Vec::new(),
            block_prelude_stmts: BTreeMap::new(),
        })
    }

    fn unwind_mode(&self) -> UnwindMode<'_> {
        match (self.elide_dead_cleanup_blocks, self.cleanup_blocks.as_deref()) {
            (true, Some(blocks)) => UnwindMode::EraseDeadCleanup(blocks),
            (false, Some(blocks)) => UnwindMode::LiveCleanup(blocks),
            _ => UnwindMode::RefuseCleanup,
        }
    }

    pub(super) fn normalize_ty(&self, t: ty::Ty<'tcx>) -> Result<ty::Ty<'tcx>, String> {
        self.tcx
            .try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(t))
            .map_err(|_| format!("unnormalizable generic type `{t:?}` in `{}`", self.def_path))
    }

    pub(super) fn ensure_reconstructible_ty(&self, fty: &FamilyTy) -> Result<(), String> {
        ensure_reconstructible_family_ty(self.tcx, &self.layouts, &self.enum_layouts, fty)
    }

    fn try_eval_param_independent_promoted(
        &self,
        constant: mir::Const<'tcx>,
        span: Span,
    ) -> Result<Option<(ty::Ty<'tcx>, mir::ConstValue)>, String> {
        let mir::Const::Unevaluated(uv, raw_cty) = constant else {
            return Ok(None);
        };
        let Some(promoted) = uv.promoted else {
            return Ok(None);
        };
        let Ok(norm_ty) = self.normalize_ty(raw_cty) else {
            return Ok(None);
        };
        if norm_ty.has_non_region_param()
            || norm_ty.has_non_region_infer()
            || norm_ty.references_error()
            || norm_ty.has_escaping_bound_vars()
        {
            return Ok(None);
        }
        if !uv.def.is_local() && !self.tcx.is_mir_available(uv.def) {
            return Ok(None);
        }
        let promoteds = self.tcx.promoted_mir(uv.def);
        if promoteds.get(promoted).is_none() {
            return Ok(None);
        }
        let mut checker = PromotedParamIndependenceChecker {
            tcx: self.tcx,
            typing_env: TypingEnv::non_body_analysis(self.tcx, uv.def),
            owner_def: uv.def,
            erased_owner_identity_args: self
                .tcx
                .erase_and_anonymize_regions(ty::GenericArgs::identity_for_item(self.tcx, uv.def)),
            seen_promoteds: BTreeSet::from([promoted]),
            pending_promoteds: vec![promoted],
            failed: false,
        };
        while let Some(p) = checker.pending_promoteds.pop() {
            let Some(pbody) = promoteds.get(p) else {
                return Ok(None);
            };
            if pbody.tainted_by_errors.is_some() || pbody.coroutine.is_some() {
                return Ok(None);
            }
            let Some(req_consts) = pbody.required_consts.as_deref() else {
                return Ok(None);
            };
            for decl in pbody.local_decls.iter() {
                checker.check_ty(decl.ty);
            }
            for (bb, data) in pbody.basic_blocks.iter_enumerated() {
                checker.visit_basic_block_data(bb, data);
            }
            for req in req_consts {
                checker.visit_const_operand(req, mir::Location::START);
            }
            if checker.failed {
                return Ok(None);
            }
        }
        let norm_const = mir::Const::Unevaluated(uv, norm_ty);
        let cval =
            ctfe::eval_param_independent_promoted_audited(self.tcx, self.def_id, norm_const, span)?;
        Ok(Some((norm_ty, cval)))
    }

    /// Lower a top-level local, argument, return, `Drop`, `size_of`, or
    /// predicate type, admitting a top-level (closed or open)
    /// `core::ptr::NonNull<T>` (matching concrete `extract::types::ty`) while
    /// refusing `NonNull<T>` in every nested position via
    /// [`Self::lower_nested_ty`].
    pub(super) fn lower_ty(&mut self, raw: ty::Ty<'tcx>) -> Result<FamilyTy, String> {
        self.lower_ty_inner(raw, true)
    }

    /// Lower a nested type component (pointee, slice/array/tuple element,
    /// `Box`/`Vec` argument, generic struct argument/field, place field, cast
    /// target, etc.), where `core::ptr::NonNull<T>` is refused fail-closed to
    /// match concrete `extract::types::ty_in`.
    fn lower_nested_ty(&mut self, raw: ty::Ty<'tcx>) -> Result<FamilyTy, String> {
        self.lower_ty_inner(raw, false)
    }

    fn lower_ty_inner(
        &mut self,
        raw: ty::Ty<'tcx>,
        allow_top_level_non_null: bool,
    ) -> Result<FamilyTy, String> {
        let t = self.normalize_ty(raw)?;
        if !t.has_non_region_param() {
            let closed = if allow_top_level_non_null {
                extract_closed_ty(self.tcx, t)?
            } else {
                extract_closed_nested_ty(self.tcx, t)?
            };
            return Ok(FamilyTy::Concrete(closed));
        }
        match *t.kind() {
            ty::Param(p) => {
                let &slot = self.ty_index_to_slot.get(&p.index).ok_or_else(|| {
                    format!("unmapped type parameter `{p:?}` in `{}`", self.def_path)
                })?;
                Ok(FamilyTy::Param(slot))
            }
            ty::Ref(_, pointee, mutability) => Ok(FamilyTy::Ref {
                mutability: ir_mutability(mutability)?,
                pointee: Box::new(self.lower_nested_ty(pointee)?),
            }),
            ty::RawPtr(pointee, mutability) => Ok(FamilyTy::RawPtr {
                mutability: ir_mutability(mutability)?,
                pointee: Box::new(self.lower_nested_ty(pointee)?),
            }),
            ty::Slice(elem) => Ok(FamilyTy::Slice(Box::new(self.lower_nested_ty(elem)?))),
            ty::Array(elem, len) => Ok(FamilyTy::Array {
                elem: Box::new(self.lower_nested_ty(elem)?),
                len: self.lower_array_len(len)?,
            }),
            ty::Tuple(elems) => {
                let mut fields = Vec::with_capacity(elems.len());
                let mut all_owned_data = !elems.is_empty();
                let mut all_guaranteed_ref_or_ptr = !elems.is_empty();
                let mut any_guaranteed_mut_ref_or_raw_ptr = false;
                for elem in elems {
                    let norm_elem = self.normalize_ty(elem)?;
                    match *norm_elem.kind() {
                        ty::Ref(_, _, rustc_ast::Mutability::Not) => {}
                        ty::Ref(_, _, rustc_ast::Mutability::Mut) | ty::RawPtr(..) => {
                            any_guaranteed_mut_ref_or_raw_ptr = true;
                        }
                        _ => {
                            all_guaranteed_ref_or_ptr = false;
                        }
                    }
                    let fty = self.lower_nested_ty(norm_elem)?;
                    if check_owned_data_family_ty(&fty, "generic tuple element").is_err() {
                        all_owned_data = false;
                    }
                    fields.push(fty);
                }
                if all_guaranteed_ref_or_ptr
                    || any_guaranteed_mut_ref_or_raw_ptr
                    || (!all_owned_data && fields.iter().any(is_definitely_not_owned_data_family_ty)
                        && !(fields.iter().all(|f| check_shared_ref_tuple_elem_family_ty(f).is_ok())
                            && fields.iter().any(family_ty_guaranteed_has_ref)
                            && fields.iter().any(family_ty_guaranteed_not_ref)))
                {
                    return Ok(FamilyTy::Tuple(fields));
                }
                let guaranteed_not_overflow_pair = fields.len() != 2
                    || (fields[1] != FamilyTy::Concrete(ir::Ty::Bool)
                        && !matches!(fields[1], FamilyTy::Param(_)))
                    || matches!(
                        fields[0],
                        FamilyTy::Struct { .. }
                            | FamilyTy::Array { .. }
                            | FamilyTy::AdtEnum { .. }
                            | FamilyTy::Ref { .. }
                    );
                let is_mixed_shared_ref_tuple = !all_owned_data
                    && !fields.is_empty()
                    && fields.iter().all(|f| check_shared_ref_tuple_elem_family_ty(f).is_ok())
                    && fields.iter().any(family_ty_guaranteed_has_ref)
                    && fields.iter().any(family_ty_guaranteed_not_ref);
                if (all_owned_data || is_mixed_shared_ref_tuple) && guaranteed_not_overflow_pair {
                    let layout_slot = if let Some(existing) = self.layouts.iter().find(|entry| {
                        entry.target == LayoutSlotTarget::SyntheticTuple && entry.fields == fields
                    }) {
                        existing.slot
                    } else {
                        let slot = self.layouts.len();
                        self.layout_adt_dids.push(None);
                        self.layouts.push(LayoutSlot {
                            slot,
                            target: LayoutSlotTarget::SyntheticTuple,
                            repr: StructReprKind::ReprRust,
                            generic_args: Vec::new(),
                            fields: fields.clone(),
                        });
                        slot
                    };
                    return Ok(FamilyTy::Struct { layout_slot, fields });
                }
                Err(format!(
                    "member-dependent generic tuple `{t:?}` is unsupported in family capture"
                ))
            }
            ty::Adt(adt, args) => {
                if is_nonnull_ptr_ty(self.tcx, t) {
                    if !allow_top_level_non_null {
                        return Err(format!(
                            "nested `core::ptr::NonNull` type `{t:?}` is unsupported in family \
                             capture"
                        ));
                    }
                    let Some(pointee) =
                        args.first().and_then(|a| a.as_type()).filter(|_| args.len() == 1)
                    else {
                        return Err(format!("unsupported NonNull type arguments: {t:?}"));
                    };
                    if !adt.repr().transparent() {
                        return Err(format!("NonNull is not #[repr(transparent)]: {t:?}"));
                    }
                    return Ok(FamilyTy::RawPtr {
                        mutability: ir::Mutability::Mut,
                        pointee: Box::new(self.lower_nested_ty(pointee)?),
                    });
                }
                self.lower_generic_adt(t, adt, args)
            }
            ty::Closure(closure_def, closure_args) => {
                self.lower_generic_closure(t, closure_def, closure_args)
            }
            _ => Err(format!(
                "unsupported generic type `{t:?}` in family lowering of `{}`",
                self.def_path
            )),
        }
    }

    fn lower_generic_closure(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        closure_def: DefId,
        closure_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<FamilyTy, String> {
        let (closure_local, parent_fn) =
            crate::extract::check_plain_closure_def(self.tcx, closure_def)?;
        check_local_def_not_shadowing_external_crate(
            self.tcx,
            closure_local,
            "generic closure",
        )?;
        let closure_path = canonical_def_path(self.tcx, closure_def);
        check_unique_local_callable_path(self.tcx, closure_local, &closure_path)?;
        let closure_kind = closure_args
            .as_closure()
            .kind_ty()
            .to_opt_closure_kind()
            .ok_or_else(|| format!("generic closure `{closure_path}` has no inferred kind"))?;
        let gens = self.tcx.generics_of(closure_def);
        let parent_args =
            self.tcx.mk_args(&closure_args[..gens.parent_count.min(closure_args.len())]);
        let arg_templates =
            self.lower_generic_args(parent_fn.to_def_id(), parent_args, &closure_path)?;

        let mut fields = Vec::new();
        let mut all_owned = true;
        let mut all_shared_ref = true;
        let mut all_mut_ref_only = true;
        for upvar in closure_args.as_closure().upvar_tys() {
            if crate::extract::mentions_closure(upvar) {
                return Err(format!("generic closure `{closure_path}` captures another closure"));
            }
            let upvar_norm = self.normalize_ty(upvar)?;
            if !upvar_norm.has_non_region_param() {
                let mono_env = TypingEnv::fully_monomorphized();
                if upvar_norm.needs_drop(self.tcx, mono_env)
                    || !upvar_norm.is_freeze(self.tcx, mono_env)
                    || !upvar_norm.is_unpin(self.tcx, mono_env)
                {
                    return Err(format!(
                        "generic closure `{closure_path}` upvar `{upvar_norm:?}` has drop glue, \
                         interior mutability, or is !Unpin"
                    ));
                }
            }
            let field_fty = self.lower_nested_ty(upvar_norm)?;
            if check_owned_data_family_ty(&field_fty, "closure upvar").is_err() {
                all_owned = false;
            }
            if check_closure_shared_ref_upvar_family_ty(&field_fty).is_err() {
                all_shared_ref = false;
            }
            if check_closure_mut_ref_upvar_family_ty(&field_fty).is_err() {
                all_mut_ref_only = false;
            }
            fields.push(field_fty);
        }
        let allowed_env = all_owned
            || closure_kind == ty::ClosureKind::FnOnce
            || (closure_kind == ty::ClosureKind::Fn && all_shared_ref)
            || (closure_kind == ty::ClosureKind::FnMut
                && all_shared_ref
                && crate::extract::closure_fn_mut_body_is_readonly(self.tcx, closure_local)?)
            || (closure_kind == ty::ClosureKind::FnMut && all_mut_ref_only);
        if !allowed_env {
            return Err(format!(
                "by-reference or raw-pointer upvars are unsupported for {closure_kind:?} \
                 generic closure `{closure_path}`"
            ));
        }

        let target = LayoutSlotTarget::LocalClosure { def_path: closure_path };
        let layout_slot = if let Some(existing) = self
            .layouts
            .iter()
            .find(|entry| entry.target == target && entry.generic_args == arg_templates)
        {
            existing.slot
        } else {
            let slot = self.layouts.len();
            self.layout_adt_dids.push(Some(closure_def));
            self.layouts.push(LayoutSlot {
                slot,
                target,
                repr: StructReprKind::ReprRust,
                generic_args: arg_templates,
                fields: fields.clone(),
            });
            slot
        };
        let _ = raw_ty;
        Ok(FamilyTy::Struct { layout_slot, fields })
    }

    fn lower_generic_adt(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        adt: ty::AdtDef<'tcx>,
        args: ty::GenericArgsRef<'tcx>,
    ) -> Result<FamilyTy, String> {
        if self.tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OwnedBox)
            && is_sysroot_alloc_path(self.tcx, adt.did(), "alloc::boxed::Box")
            && matches!(args.len(), 1 | 2)
            && args.get(1).is_none_or(|a| {
                a.as_type().is_some_and(|alloc_ty| is_global_allocator(self.tcx, alloc_ty))
            })
        {
            let pointee = args[0]
                .as_type()
                .ok_or_else(|| format!("missing Box type argument in `{raw_ty:?}`"))?;
            return Ok(FamilyTy::Box(Box::new(self.lower_nested_ty(pointee)?)));
        }

        if is_sysroot_alloc_path(self.tcx, adt.did(), "alloc::vec::Vec")
            && matches!(args.len(), 1 | 2)
            && args.get(1).is_none_or(|a| {
                a.as_type().is_some_and(|alloc_ty| is_global_allocator(self.tcx, alloc_ty))
            })
        {
            let vec_probe_args = if let Some(&alloc_arg) = args.get(1) {
                self.tcx.mk_args(&[self.tcx.types.u8.into(), alloc_arg])
            } else {
                self.tcx.mk_args(&[self.tcx.types.u8.into()])
            };
            let vec_probe = ty::Ty::new_adt(self.tcx, adt, vec_probe_args);
            let _ = extract_closed_nested_ty(self.tcx, vec_probe)?;
            let elem = args[0]
                .as_type()
                .ok_or_else(|| format!("missing Vec type argument in `{raw_ty:?}`"))?;
            return Ok(FamilyTy::Vec(Box::new(self.lower_nested_ty(elem)?)));
        }

        // `Option<T>` lowers to `MirTy.option` vs `MirTy.adtEnum` depending on
        // `T`'s layout and niche eligibility, and `Range<T>` switches between
        // `MirTy.range*` (`usize`) and `MirTy.struct_` (`T != usize`). Both
        // are member-dependent lowering decisions; fail closed when `T` has
        // generic parameters.
        if crate::extract::types::is_core_phantom_data_adt(self.tcx, adt)
            && args.len() == 1
            && args[0].as_type().is_some()
            && !adt.has_dtor(self.tcx)
            && adt.non_enum_variant().fields.is_empty()
        {
            return Ok(FamilyTy::Concrete(ir::Ty::Unit));
        }
        if crate::extract::types::is_core_assert_param_is_eq_adt(self.tcx, adt)
            && args.len() == 1
            && args[0].as_type().is_some()
            && !adt.has_dtor(self.tcx)
            && adt.non_enum_variant().fields.len() == 1
        {
            return Ok(FamilyTy::Concrete(ir::Ty::Unit));
        }

        if is_core_range(self.tcx, adt.did()) {
            return Err(format!(
                "member-dependent generic sysroot type `{raw_ty:?}` is unsupported in family capture"
            ));
        }

        if args.len() == 2
            && adt.is_enum()
            && is_sysroot_core_path(self.tcx, adt.did(), "core::result::Result")
        {
            return self.lower_generic_payload_enum(raw_ty, adt, args, FamilyEnumKind::CoreResult);
        }
        if args.len() == 2
            && adt.is_enum()
            && is_sysroot_core_path(self.tcx, adt.did(), "core::ops::control_flow::ControlFlow")
        {
            return self.lower_generic_payload_enum(
                raw_ty,
                adt,
                args,
                FamilyEnumKind::CoreControlFlow,
            );
        }
        if self.tcx.lang_items().option_type() == Some(adt.did())
            || is_sysroot_core_path(self.tcx, adt.did(), "core::option::Option")
        {
            if args.len() == 1
                && let Some(inner_raw) = args[0].as_type()
            {
                let inner = self.lower_nested_ty(inner_raw)?;
                if matches!(
                    inner,
                    FamilyTy::Ref { .. }
                        | FamilyTy::RawPtr { .. }
                        | FamilyTy::Box(_)
                        | FamilyTy::Vec(_)
                ) {
                    return Ok(FamilyTy::Option(Box::new(inner)));
                }
                if matches!(
                    inner,
                    FamilyTy::Struct { .. } | FamilyTy::Array { .. } | FamilyTy::AdtEnum { .. }
                ) && (check_owned_data_family_ty(&inner, "generic Option payload").is_ok()
                    || check_shared_ref_field_family_ty(&inner, "generic Option payload").is_ok())
                {
                    return self.lower_generic_payload_enum(
                        raw_ty,
                        adt,
                        args,
                        FamilyEnumKind::CoreOption,
                    );
                }
            }
            return Err(format!(
                "member-dependent generic sysroot type `{raw_ty:?}` is unsupported in family capture"
            ));
        }

        let Some(adt_local) = adt.did().as_local() else {
            return Err(format!(
                "unsupported generic external ADT `{raw_ty:?}` in `{}`",
                self.def_path
            ));
        };
        if adt.is_enum() {
            check_local_def_not_shadowing_external_crate(self.tcx, adt_local, "generic ADT")?;
            check_args_not_shadowing_external_crate(
                self.tcx,
                args,
                &format!("generic ADT `{raw_ty:?}`"),
            )?;
            let eid = enum_id(self.tcx, adt.did());
            let adt_path = canonical_def_path(self.tcx, adt.did());
            return self.lower_generic_payload_enum(
                raw_ty,
                adt,
                args,
                FamilyEnumKind::Local { enum_id: eid, def_path: adt_path },
            );
        }
        check_local_def_not_shadowing_external_crate(self.tcx, adt_local, "generic struct")?;
        check_args_not_shadowing_external_crate(
            self.tcx,
            args,
            &format!("generic struct `{raw_ty:?}`"),
        )?;
        if !adt.is_struct() {
            return Err(format!(
                "unsupported generic non-struct ADT `{raw_ty:?}` in `{}`",
                self.def_path
            ));
        }
        if adt.has_dtor(self.tcx) || raw_ty.has_unsafe_fields() {
            return Err(format!(
                "generic struct `{raw_ty:?}` with Drop or unsafe fields is unsupported"
            ));
        }
        if adt_is_recursive(self.tcx, adt.did())
            || self.visiting_adt_tys.contains(&raw_ty)
            || self.visiting_adt_tys.len() >= 32
        {
            return Err(format!("recursive generic struct `{raw_ty:?}` is unsupported"));
        }

        let repr_kind = classify_struct_repr(adt, raw_ty)?;

        // Lower generic arguments before recording `raw_ty` as active so nested
        // non-recursive instantiations like `Wrapper<Wrapper<T>>` succeed while
        // direct, mutual, and polymorphic recursion stay fail-closed.
        let mut adt_params = Vec::new();
        collect_params_in_order(self.tcx, adt.did(), &mut adt_params);
        if adt_params.len() != args.len() {
            return Err(format!(
                "generic argument count mismatch for `{raw_ty:?}`: expected {}, got {}",
                adt_params.len(),
                args.len()
            ));
        }
        let mut arg_templates = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            match arg.kind() {
                ty::GenericArgKind::Lifetime(_) => {
                    arg_templates.push(FamilyGenericArg::LifetimeErased)
                }
                ty::GenericArgKind::Type(t) => {
                    let norm_t = self.normalize_ty(t)?;
                    if !norm_t.has_non_region_param()
                        && let ty::Adt(inner_adt, inner_args) = *norm_t.kind()
                        && inner_adt.did().is_local()
                        && inner_adt.is_enum()
                        && inner_adt.variants().is_empty()
                        && inner_args.is_empty()
                    {
                        arg_templates.push(FamilyGenericArg::LocalZeroVariantEnum {
                            def_path: canonical_def_path(self.tcx, inner_adt.did()),
                        });
                    } else if let ty::Adt(inner_adt, inner_args) = *norm_t.kind()
                        && inner_adt.is_enum()
                        && let Some(core_kind) = match core_def_path(self.tcx, inner_adt.did()).as_deref() {
                            Some("core::result::Result") if inner_args.len() == 2 => {
                                Some(FamilyEnumKind::CoreResult)
                            }
                            Some("core::ops::control_flow::ControlFlow") if inner_args.len() == 2 => {
                                Some(FamilyEnumKind::CoreControlFlow)
                            }
                            Some("core::option::Option") if inner_args.len() == 1 => {
                                Some(FamilyEnumKind::CoreOption)
                            }
                            _ => None,
                        }
                    {
                        let nested = self.lower_generic_args(
                            inner_adt.did(),
                            inner_args,
                            &format!("{norm_t:?}"),
                        )?;
                        arg_templates.push(FamilyGenericArg::CoreEnum {
                            kind: core_kind,
                            args: nested,
                        });
                    } else {
                        let fty = self.lower_nested_ty(norm_t)?;
                        self.ensure_reconstructible_ty(&fty)?;
                        arg_templates.push(FamilyGenericArg::Type(fty));
                    }
                }
                ty::GenericArgKind::Const(ct) => {
                    let param_def = adt_params[idx];
                    let expected_ty = self
                        .tcx
                        .try_normalize_erasing_regions(
                            self.typing_env,
                            self.tcx.type_of(param_def.def_id).instantiate(self.tcx, args),
                        )
                        .map_err(|_| {
                            format!(
                                "unnormalizable const parameter `{}` type in `{raw_ty:?}`",
                                param_def.name
                            )
                        })?;
                    let expected_kind = classify_const_param_ty(expected_ty).ok_or_else(|| {
                        format!(
                            "unsupported const parameter `{}` type `{expected_ty:?}` in `{raw_ty:?}`",
                            param_def.name
                        )
                    })?;
                    let (fconst, kind) = self.lower_const_generic_arg(ct, expected_kind)?;
                    arg_templates.push(FamilyGenericArg::Const(fconst, kind));
                }
                #[allow(unreachable_patterns)]
                other => {
                    return Err(format!(
                        "unsupported generic argument `{other:?}` in `{raw_ty:?}`"
                    ));
                }
            }
        }

        // Every generic type and const parameter of `adt` is captured in
        // `arg_templates` above, included in `LayoutSlot` deduplication, and
        // hashed into `local_adt_instance_key` during
        // `extract_closed_gen_args`, so unused/marker parameters (such as
        // `Tagged<T, const N: usize>` or `Flagged<T, const B: bool>`) receive
        // distinct nominal `StructLayout.id`s matching concrete capture
        // verbatim.

        self.visiting_adt_tys.push(raw_ty);
        let res = (|| {
            let sid = struct_id(self.tcx, adt.did());
            let mut fields = Vec::with_capacity(adt.non_enum_variant().fields.len());
            for field in adt.non_enum_variant().fields.iter() {
                let fty_raw = self
                    .tcx
                    .try_normalize_erasing_regions(self.typing_env, field.ty(self.tcx, args))
                    .map_err(|_| format!("unnormalizable field in `{raw_ty:?}`"))?;
                if crate::extract::types::has_disallowed_shared_ref_adt_ptr_or_ref(
                    self.tcx, fty_raw,
                ) {
                    return Err(format!(
                        "generic struct field type `{fty_raw:?}` in `{raw_ty:?}` contains a \
                         disallowed reference, raw pointer, or UnsafeCell"
                    ));
                }
                if !fty_raw.has_non_region_param()
                    && !fty_raw.is_freeze(self.tcx, TypingEnv::fully_monomorphized())
                {
                    return Err(format!(
                        "interior-mutable field `{fty_raw:?}` in `{raw_ty:?}` is unsupported"
                    ));
                }
                let fty = self.lower_nested_ty(fty_raw)?;
                if mentions_rec_binder_id(&fty, sid) {
                    return Err(format!("recursive generic struct `{raw_ty:?}` is unsupported"));
                }
                fields.push(fty);
            }
            check_family_adt_fields_owned_or_shared_ref(
                &fields,
                &format!("generic struct `{raw_ty:?}` field"),
            )?;

            let adt_path = canonical_def_path(self.tcx, adt.did());
            if find_local_struct_by_path(self.tcx, &adt_path)? != Some(adt_local) {
                return Err(format!(
                    "crate-local struct path `{adt_path}` did not uniquely resolve to \
                     {adt_local:?}"
                ));
            }
            if find_local_struct_by_id(self.tcx, sid)? != Some(adt_local) {
                return Err(format!(
                    "crate-local struct id {sid} for `{adt_path}` collided with another struct"
                ));
            }
            let target =
                LayoutSlotTarget::LocalStruct { struct_id: sid, def_path: adt_path.clone() };
            if let Some(conflict) = self.layouts.iter().find(|entry| {
                self.layout_adt_dids[entry.slot] != Some(adt.did())
                    && matches!(
                        &entry.target,
                        LayoutSlotTarget::LocalStruct { struct_id, def_path }
                            if *def_path == adt_path || *struct_id == sid
                    )
            }) {
                return Err(format!(
                    "ambiguous generic struct layout slot: distinct definitions {:?} and {:?} \
                     share path `{adt_path}` or struct id {sid}",
                    self.layout_adt_dids[conflict.slot],
                    adt.did()
                ));
            }
            let layout_slot = if let Some(existing) = self.layouts.iter().find(|entry| {
                self.layout_adt_dids[entry.slot] == Some(adt.did())
                    && entry.target == target
                    && entry.repr == repr_kind
                    && entry.generic_args == arg_templates
                    && entry.fields == fields
            }) {
                existing.slot
            } else {
                let slot = self.layouts.len();
                self.layout_adt_dids.push(Some(adt.did()));
                self.layouts.push(LayoutSlot {
                    slot,
                    target,
                    repr: repr_kind,
                    generic_args: arg_templates,
                    fields: fields.clone(),
                });
                slot
            };

            Ok(FamilyTy::Struct { layout_slot, fields })
        })();
        self.visiting_adt_tys.pop();
        res
    }

    fn lower_generic_args(
        &mut self,
        target_did: DefId,
        args: ty::GenericArgsRef<'tcx>,
        context: &str,
    ) -> Result<Vec<FamilyGenericArg>, String> {
        let mut target_params = Vec::new();
        collect_params_in_order(self.tcx, target_did, &mut target_params);
        if target_params.len() != args.len() {
            return Err(format!(
                "generic argument count mismatch for `{context}`: expected {}, got {}",
                target_params.len(),
                args.len()
            ));
        }
        let mut arg_templates = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            match arg.kind() {
                ty::GenericArgKind::Lifetime(_) => {
                    arg_templates.push(FamilyGenericArg::LifetimeErased)
                }
                ty::GenericArgKind::Type(t) => {
                    let norm_t = self.normalize_ty(t)?;
                    if !norm_t.has_non_region_param()
                        && let ty::Adt(inner_adt, inner_args) = *norm_t.kind()
                        && inner_adt.did().is_local()
                        && inner_adt.is_enum()
                        && inner_adt.variants().is_empty()
                        && inner_args.is_empty()
                    {
                        arg_templates.push(FamilyGenericArg::LocalZeroVariantEnum {
                            def_path: canonical_def_path(self.tcx, inner_adt.did()),
                        });
                    } else if let ty::Adt(inner_adt, inner_args) = *norm_t.kind()
                        && inner_adt.is_enum()
                        && let Some(core_kind) = match core_def_path(self.tcx, inner_adt.did()).as_deref() {
                            Some("core::result::Result") if inner_args.len() == 2 => {
                                Some(FamilyEnumKind::CoreResult)
                            }
                            Some("core::ops::control_flow::ControlFlow") if inner_args.len() == 2 => {
                                Some(FamilyEnumKind::CoreControlFlow)
                            }
                            Some("core::option::Option") if inner_args.len() == 1 => {
                                Some(FamilyEnumKind::CoreOption)
                            }
                            _ => None,
                        }
                    {
                        let nested = self.lower_generic_args(
                            inner_adt.did(),
                            inner_args,
                            &format!("{norm_t:?}"),
                        )?;
                        arg_templates.push(FamilyGenericArg::CoreEnum {
                            kind: core_kind,
                            args: nested,
                        });
                    } else {
                        let fty = self.lower_nested_ty(norm_t)?;
                        self.ensure_reconstructible_ty(&fty)?;
                        arg_templates.push(FamilyGenericArg::Type(fty));
                    }
                }
                ty::GenericArgKind::Const(ct) => {
                    let param_def = target_params[idx];
                    let expected_ty = self
                        .tcx
                        .try_normalize_erasing_regions(
                            self.typing_env,
                            self.tcx.type_of(param_def.def_id).instantiate(self.tcx, args),
                        )
                        .map_err(|_| {
                            format!(
                                "unnormalizable const parameter `{}` type in `{context}`",
                                param_def.name
                            )
                        })?;
                    let expected_kind = classify_const_param_ty(expected_ty).ok_or_else(|| {
                        format!(
                            "unsupported const parameter `{}` type `{expected_ty:?}` in \
                             `{context}`",
                            param_def.name
                        )
                    })?;
                    let (fconst, kind) = self.lower_const_generic_arg(ct, expected_kind)?;
                    arg_templates.push(FamilyGenericArg::Const(fconst, kind));
                }
                #[allow(unreachable_patterns)]
                other => {
                    return Err(format!(
                        "unsupported generic argument `{other:?}` in `{context}`"
                    ));
                }
            }
        }
        Ok(arg_templates)
    }

    fn lower_generic_payload_enum(
        &mut self,
        raw_ty: ty::Ty<'tcx>,
        adt: ty::AdtDef<'tcx>,
        args: ty::GenericArgsRef<'tcx>,
        kind: FamilyEnumKind,
    ) -> Result<FamilyTy, String> {
        if adt.has_dtor(self.tcx) || raw_ty.has_unsafe_fields() {
            return Err(format!(
                "generic enum `{raw_ty:?}` with Drop or unsafe fields is unsupported"
            ));
        }
        let repr = adt.repr();
        if repr.packed() || repr.simd() || repr.scalable() {
            return Err(format!(
                "packed, simd, or scalable generic enum `{raw_ty:?}` is unsupported"
            ));
        }
        if adt_is_recursive(self.tcx, adt.did())
            || self.visiting_adt_tys.contains(&raw_ty)
            || self.visiting_adt_tys.len() >= 32
        {
            return Err(format!("recursive generic enum `{raw_ty:?}` is unsupported"));
        }

        let arg_templates = self.lower_generic_args(adt.did(), args, &format!("{raw_ty:?}"))?;
        if let Some(existing) = self.enum_layouts.iter().find(|entry| {
            self.enum_layout_dids[entry.slot] == adt.did()
                && entry.kind == kind
                && entry.generic_args == arg_templates
        }) {
            return Ok(FamilyTy::AdtEnum {
                enum_layout_slot: existing.slot,
                variants: existing.variants.clone(),
            });
        }

        self.visiting_adt_tys.push(raw_ty);
        let res = (|| {
            let enum_layout_slot = self.enum_layouts.len();
            let mut variant_fields_all = Vec::with_capacity(adt.variants().len());
            for variant in adt.variants() {
                let mut vfields = Vec::with_capacity(variant.fields.len());
                for field in &variant.fields {
                    let fty_raw = self
                        .tcx
                        .try_normalize_erasing_regions(self.typing_env, field.ty(self.tcx, args))
                        .map_err(|_| format!("unnormalizable variant field in `{raw_ty:?}`"))?;
                    if crate::extract::types::has_disallowed_shared_ref_adt_ptr_or_ref(
                        self.tcx, fty_raw,
                    ) {
                        return Err(format!(
                            "generic enum variant field `{fty_raw:?}` in `{raw_ty:?}` contains a \
                             disallowed reference, raw pointer, or UnsafeCell"
                        ));
                    }
                    if !fty_raw.has_non_region_param()
                        && !fty_raw.is_freeze(self.tcx, TypingEnv::fully_monomorphized())
                    {
                        return Err(format!(
                            "interior-mutable variant field `{fty_raw:?}` in `{raw_ty:?}` is unsupported"
                        ));
                    }
                    let fty = self.lower_nested_ty(fty_raw)?;
                    vfields.push(fty);
                }
                variant_fields_all.push(vfields);
            }
            let all_fields_flat: Vec<FamilyTy> =
                variant_fields_all.iter().flatten().cloned().collect();
            check_family_adt_fields_owned_or_shared_ref(
                &all_fields_flat,
                &format!("generic enum `{raw_ty:?}` field"),
            )?;

            let mut variants = Vec::with_capacity(variant_fields_all.len());
            for (vidx, vfields) in variant_fields_all.into_iter().enumerate() {
                let vslot = self.layouts.len();
                self.layout_adt_dids.push(None);
                self.layouts.push(LayoutSlot {
                    slot: vslot,
                    target: LayoutSlotTarget::EnumVariant { enum_layout_slot, variant_idx: vidx },
                    repr: StructReprKind::ReprRust,
                    generic_args: Vec::new(),
                    fields: vfields.clone(),
                });
                variants.push(FamilyTy::Struct { layout_slot: vslot, fields: vfields });
            }

            self.enum_layout_dids.push(adt.did());
            self.enum_layouts.push(EnumLayoutSlot {
                slot: enum_layout_slot,
                kind,
                generic_args: arg_templates,
                variants: variants.clone(),
            });
            Ok(FamilyTy::AdtEnum { enum_layout_slot, variants })
        })();
        self.visiting_adt_tys.pop();
        res
    }

    fn lower_array_len(&self, ct: ty::Const<'tcx>) -> Result<FamilyArrayLen, String> {
        let ct = self
            .tcx
            .try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(ct))
            .map_err(|_| format!("unnormalizable array length `{ct:?}`"))?;
        let usize_kind = ConstParamKind::Int(IntTy { width: IntWidth::Isize, signed: false });
        match ct.kind() {
            ty::ConstKind::Param(p) => {
                let &(slot, kind) = self.const_index_to_slot.get(&p.index).ok_or_else(|| {
                    format!("unmapped const parameter `{p:?}` in `{}`", self.def_path)
                })?;
                if kind != usize_kind {
                    return Err(format!("array length parameter `{}` must be `usize`", p.name));
                }
                Ok(FamilyArrayLen::ConstParam(slot))
            }
            ty::ConstKind::Unevaluated(uv) if ct.has_non_region_param() => {
                let expr = self.lower_unevaluated_const_expr(uv, usize_kind)?;
                Ok(FamilyArrayLen::Expr(Box::new(expr)))
            }
            _ => {
                let len = ct
                    .try_to_target_usize(self.tcx)
                    .ok_or_else(|| format!("unevaluated array length `{ct:?}`"))?;
                let len_usize = usize::try_from(len)
                    .map_err(|_| format!("array length {len} overflows usize"))?;
                Ok(FamilyArrayLen::Concrete(len_usize))
            }
        }
    }

    /// Lower a pure straight-line unevaluated generic const expression
    /// (`tcx.mir_for_ctfe(uv.def)`, e.g. `N + 1`, `N * M`, `2 * N - 1`,
    /// `(N as u64) + 1`) into a [`FamilyConstExpr`] over `GenArgs.consts`.
    /// Any loop, branch, function call, raw pointer, or unmodeled operation
    /// fails closed.
    fn lower_unevaluated_const_expr(
        &self,
        uv: ty::UnevaluatedConst<'tcx>,
        expected_kind: ConstParamKind,
    ) -> Result<FamilyConstExpr, String> {
        let tcx = self.tcx;
        let Some(local_def) = uv.def.as_local() else {
            return Err(format!(
                "external unevaluated generic const `{}` is unsupported",
                canonical_def_path(tcx, uv.def)
            ));
        };
        check_local_def_not_shadowing_external_crate(tcx, local_def, "generic const expr")?;
        if !tcx.is_mir_available(uv.def) {
            return Err(format!(
                "CTFE MIR is unavailable for generic const expr `{}`",
                canonical_def_path(tcx, uv.def)
            ));
        }
        if ctfe::def_requires_caller_location(tcx, uv.def) {
            return Err(format!(
                "#[track_caller] generic const expr `{}` is unsupported",
                canonical_def_path(tcx, uv.def)
            ));
        }

        // Map callee-local const parameter indices through `uv.args` into our
        // caller's `const_index_to_slot` (or concrete `FamilyConstVal`).
        #[derive(Clone)]
        enum SubConst {
            Slot(usize, ConstParamKind),
            Lit(FamilyConstVal, ConstParamKind),
        }
        let mut callee_params = Vec::new();
        collect_params_in_order(tcx, uv.def, &mut callee_params);
        let mut param_map: BTreeMap<u32, SubConst> = BTreeMap::new();
        for (idx, arg) in uv.args.iter().enumerate() {
            if let Some(c) = arg.as_const() {
                let c = tcx
                    .try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(c))
                    .map_err(|_| format!("unnormalizable const arg `{c:?}` in const expr"))?;
                let Some(param_def) = callee_params.get(idx) else {
                    continue;
                };
                let c_ty = self.normalize_ty(
                    tcx.type_of(param_def.def_id).instantiate(tcx, uv.args).skip_normalization(),
                )?;
                let Some(ck) = classify_const_param_ty(c_ty) else {
                    continue;
                };
                match c.kind() {
                    ty::ConstKind::Param(p) => {
                        let &(slot, kind) = self.const_index_to_slot.get(&p.index).ok_or_else(
                            || {
                                format!(
                                    "unmapped const parameter `{p:?}` in const expr `{}`",
                                    canonical_def_path(tcx, uv.def)
                                )
                            },
                        )?;
                        param_map.insert(idx as u32, SubConst::Slot(slot, kind));
                    }
                    _ if !c.has_non_region_param() => {
                        let val = extract_const_val(tcx, c, ck)?;
                        param_map.insert(idx as u32, SubConst::Lit(val, ck));
                    }
                    _ => {
                        return Err(format!(
                            "nested unevaluated const arg `{c:?}` in generic const expr `{}`",
                            canonical_def_path(tcx, uv.def)
                        ));
                    }
                }
            }
        }

        let body = tcx.mir_for_ctfe(uv.def);
        if body.tainted_by_errors.is_some() || body.coroutine.is_some() {
            return Err(format!(
                "tainted or coroutine CTFE MIR in generic const expr `{}`",
                canonical_def_path(tcx, uv.def)
            ));
        }

        #[derive(Clone)]
        enum SymVal {
            Expr(FamilyConstExpr),
            CheckedPair(FamilyConstExpr),
            AssertCond,
        }

        let subst_ty = |raw: ty::Ty<'tcx>| -> Result<ty::Ty<'tcx>, String> {
            let instantiated =
                ty::EarlyBinder::bind(raw).instantiate(tcx, uv.args).skip_normalization();
            self.normalize_ty(instantiated)
        };

        let read_operand = |op: &mir::Operand<'tcx>,
                            env: &BTreeMap<usize, SymVal>|
         -> Result<FamilyConstExpr, String> {
            match op {
                mir::Operand::Copy(p) | mir::Operand::Move(p) => {
                    let lid = p.local.as_usize();
                    let val = env.get(&lid).ok_or_else(|| {
                        format!(
                            "uninitialized local _{lid} in generic const expr `{}`",
                            canonical_def_path(tcx, uv.def)
                        )
                    })?;
                    match (p.projection.as_slice(), val) {
                        ([], SymVal::Expr(e)) => Ok(e.clone()),
                        ([mir::ProjectionElem::Field(fi, _)], SymVal::CheckedPair(e))
                            if fi.as_usize() == 0 =>
                        {
                            Ok(e.clone())
                        }
                        _ => Err(format!(
                            "unsupported place `{p:?}` in generic const expr `{}`",
                            canonical_def_path(tcx, uv.def)
                        )),
                    }
                }
                mir::Operand::Constant(c) => {
                    let raw_ty = subst_ty(c.const_.ty())?;
                    let kind = classify_const_param_ty(raw_ty).ok_or_else(|| {
                        format!("non-scalar const `{c:?}` of type `{raw_ty:?}` in const expr")
                    })?;
                    match c.const_ {
                        mir::Const::Ty(_, ct) => match ct.kind() {
                            ty::ConstKind::Param(p) => match param_map.get(&p.index) {
                                Some(SubConst::Slot(slot, k)) => {
                                    Ok(FamilyConstExpr::ConstParam { slot: *slot, kind: *k })
                                }
                                Some(SubConst::Lit(val, k)) => {
                                    Ok(FamilyConstExpr::Lit { val: *val, kind: *k })
                                }
                                None => Err(format!(
                                    "unmapped const param `{p:?}` in generic const expr `{}`",
                                    canonical_def_path(tcx, uv.def)
                                )),
                            },
                            _ if !ct.has_non_region_param() => {
                                let val = extract_const_val(tcx, ct, kind)?;
                                Ok(FamilyConstExpr::Lit { val, kind })
                            }
                            _ => Err(format!(
                                "nested unevaluated const `{ct:?}` in generic const expr"
                            )),
                        },
                        mir::Const::Val(cv, _) => {
                            let mono_env = TypingEnv::fully_monomorphized();
                            let ir_ty = kind.to_ir_ty();
                            let lit = decode_closed_const_lit(tcx, mono_env, cv, raw_ty, &ir_ty)?;
                            let ConstLit::Scalar { bits } = lit else {
                                return Err("non-scalar literal in generic const expr".to_owned());
                            };
                            let val = match kind {
                                ConstParamKind::Int(ity) if ity.signed => {
                                    let w = ity.width.bits();
                                    let s = if w == 128 {
                                        bits as i128
                                    } else {
                                        let sh = 128 - w;
                                        ((bits << sh) as i128) >> sh
                                    };
                                    FamilyConstVal::Signed(s)
                                }
                                _ => FamilyConstVal::Unsigned(bits),
                            };
                            Ok(FamilyConstExpr::Lit { val, kind })
                        }
                        mir::Const::Unevaluated(inner_uv, _) => {
                            let inner = ty::EarlyBinder::bind(inner_uv.shrink())
                                .instantiate(tcx, uv.args)
                                .skip_normalization();
                            self.lower_unevaluated_const_expr(inner, kind)
                        }
                    }
                }
                other => Err(format!("unsupported operand `{other:?}` in generic const expr")),
            }
        };

        let mut env: BTreeMap<usize, SymVal> = BTreeMap::new();
        let mut visited: BTreeSet<mir::BasicBlock> = BTreeSet::new();
        let mut cur = mir::START_BLOCK;
        loop {
            if !visited.insert(cur) {
                return Err(format!(
                    "loop in generic const expr `{}` is unsupported",
                    canonical_def_path(tcx, uv.def)
                ));
            }
            let bb_data = &body.basic_blocks[cur];
            for stmt in &bb_data.statements {
                match &stmt.kind {
                    mir::StatementKind::StorageLive(_)
                    | mir::StatementKind::StorageDead(_)
                    | mir::StatementKind::Nop
                    | mir::StatementKind::FakeRead(_)
                    | mir::StatementKind::PlaceMention(_) => {}
                    mir::StatementKind::Assign(assign) => {
                        let (place, rvalue) = &**assign;
                        if !place.projection.is_empty() {
                            return Err(format!(
                                "projected assignment `{place:?}` in generic const expr `{}`",
                                canonical_def_path(tcx, uv.def)
                            ));
                        }
                        let dst = place.local.as_usize();
                        let dst_ty = subst_ty(body.local_decls[place.local].ty)?;
                        let sym = match rvalue {
                            mir::Rvalue::Use(op, _) => {
                                if let mir::Operand::Copy(p) | mir::Operand::Move(p) = op
                                    && matches!(
                                        p.projection.as_slice(),
                                        [mir::ProjectionElem::Field(fi, _)] if fi.as_usize() == 1
                                    )
                                    && matches!(
                                        env.get(&p.local.as_usize()),
                                        Some(SymVal::CheckedPair(_))
                                    )
                                {
                                    SymVal::AssertCond
                                } else {
                                    SymVal::Expr(read_operand(op, &env)?)
                                }
                            }
                            mir::Rvalue::UnaryOp(unop, op) => {
                                let inner = read_operand(op, &env)?;
                                let kind = classify_const_param_ty(dst_ty).ok_or_else(|| {
                                    format!("non-scalar unary result `{dst_ty:?}` in const expr")
                                })?;
                                let fop = match unop {
                                    mir::UnOp::Neg => FamilyConstUnOp::Neg,
                                    mir::UnOp::Not => FamilyConstUnOp::Not,
                                    other => {
                                        return Err(format!(
                                            "unsupported unary op `{other:?}` in generic const expr"
                                        ));
                                    }
                                };
                                SymVal::Expr(FamilyConstExpr::Unary {
                                    op: fop,
                                    operand: Box::new(inner),
                                    kind,
                                })
                            }
                            mir::Rvalue::BinaryOp(binop, pair) => {
                                let (lhs, rhs) = &**pair;
                                let l = read_operand(lhs, &env)?;
                                let r = read_operand(rhs, &env)?;
                                match binop {
                                    mir::BinOp::AddWithOverflow
                                    | mir::BinOp::SubWithOverflow
                                    | mir::BinOp::MulWithOverflow => {
                                        let fop = match binop {
                                            mir::BinOp::AddWithOverflow => FamilyConstBinOp::Add,
                                            mir::BinOp::SubWithOverflow => FamilyConstBinOp::Sub,
                                            mir::BinOp::MulWithOverflow => FamilyConstBinOp::Mul,
                                            _ => unreachable!(),
                                        };
                                        let kind = l.kind();
                                        SymVal::CheckedPair(FamilyConstExpr::Binary {
                                            op: fop,
                                            lhs: Box::new(l),
                                            rhs: Box::new(r),
                                            kind,
                                        })
                                    }
                                    mir::BinOp::Eq | mir::BinOp::Ne | mir::BinOp::Lt => {
                                        // Divisor-zero / shift-overflow assertion predicate.
                                        SymVal::AssertCond
                                    }
                                    _ => {
                                        let fop = match binop {
                                            mir::BinOp::Add | mir::BinOp::AddUnchecked => {
                                                FamilyConstBinOp::Add
                                            }
                                            mir::BinOp::Sub | mir::BinOp::SubUnchecked => {
                                                FamilyConstBinOp::Sub
                                            }
                                            mir::BinOp::Mul | mir::BinOp::MulUnchecked => {
                                                FamilyConstBinOp::Mul
                                            }
                                            mir::BinOp::Div => FamilyConstBinOp::Div,
                                            mir::BinOp::Rem => FamilyConstBinOp::Rem,
                                            mir::BinOp::BitAnd => FamilyConstBinOp::BitAnd,
                                            mir::BinOp::BitOr => FamilyConstBinOp::BitOr,
                                            mir::BinOp::BitXor => FamilyConstBinOp::BitXor,
                                            mir::BinOp::Shl | mir::BinOp::ShlUnchecked => {
                                                FamilyConstBinOp::Shl
                                            }
                                            mir::BinOp::Shr | mir::BinOp::ShrUnchecked => {
                                                FamilyConstBinOp::Shr
                                            }
                                            other => {
                                                return Err(format!(
                                                    "unsupported binary op `{other:?}` in generic \
                                                     const expr"
                                                ));
                                            }
                                        };
                                        let kind = classify_const_param_ty(dst_ty).ok_or_else(
                                            || {
                                                format!(
                                                    "non-scalar binary result `{dst_ty:?}` in \
                                                     const expr"
                                                )
                                            },
                                        )?;
                                        SymVal::Expr(FamilyConstExpr::Binary {
                                            op: fop,
                                            lhs: Box::new(l),
                                            rhs: Box::new(r),
                                            kind,
                                        })
                                    }
                                }
                            }
                            mir::Rvalue::Cast(mir::CastKind::IntToInt, op, raw_to) => {
                                let inner = read_operand(op, &env)?;
                                let to_ty = subst_ty(*raw_to)?;
                                let to = classify_const_param_ty(to_ty).ok_or_else(|| {
                                    format!("unsupported cast target `{to_ty:?}` in const expr")
                                })?;
                                let from = inner.kind();
                                SymVal::Expr(FamilyConstExpr::Cast {
                                    operand: Box::new(inner),
                                    from,
                                    to,
                                })
                            }
                            other => {
                                return Err(format!(
                                    "unsupported rvalue `{other:?}` in generic const expr `{}`",
                                    canonical_def_path(tcx, uv.def)
                                ));
                            }
                        };
                        env.insert(dst, sym);
                    }
                    other => {
                        return Err(format!(
                            "unsupported statement `{other:?}` in generic const expr `{}`",
                            canonical_def_path(tcx, uv.def)
                        ));
                    }
                }
            }
            match &bb_data.terminator().kind {
                mir::TerminatorKind::Goto { target } => {
                    cur = *target;
                }
                mir::TerminatorKind::Assert { cond, target, .. } => {
                    // Only permit compiler-inserted arithmetic overflow /
                    // division-by-zero / shift-overflow assertions whose
                    // condition came from a tracked checked op or predicate.
                    let cond_ok = match cond {
                        mir::Operand::Copy(p) | mir::Operand::Move(p) => match p.projection.as_slice()
                        {
                            [] => matches!(env.get(&p.local.as_usize()), Some(SymVal::AssertCond)),
                            [mir::ProjectionElem::Field(fi, _)] if fi.as_usize() == 1 => matches!(
                                env.get(&p.local.as_usize()),
                                Some(SymVal::CheckedPair(_))
                            ),
                            _ => false,
                        },
                        _ => false,
                    };
                    if !cond_ok {
                        return Err(format!(
                            "unsupported assert condition `{cond:?}` in generic const expr `{}`",
                            canonical_def_path(tcx, uv.def)
                        ));
                    }
                    cur = *target;
                }
                mir::TerminatorKind::Return => break,
                other => {
                    return Err(format!(
                        "unsupported terminator `{other:?}` in generic const expr `{}`",
                        canonical_def_path(tcx, uv.def)
                    ));
                }
            }
        }

        let Some(SymVal::Expr(result)) = env.remove(&0) else {
            return Err(format!(
                "generic const expr `{}` did not produce a scalar return expression",
                canonical_def_path(tcx, uv.def)
            ));
        };
        if result.kind() != expected_kind {
            return Err(format!(
                "generic const expr `{}` kind `{:?}` disagrees with expected `{expected_kind:?}`",
                canonical_def_path(tcx, uv.def),
                result.kind()
            ));
        }
        Ok(result)
    }

    fn lower_const_generic_arg(
        &self,
        ct: ty::Const<'tcx>,
        expected_kind: ConstParamKind,
    ) -> Result<(FamilyConst, ConstParamKind), String> {
        let ct = self
            .tcx
            .try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(ct))
            .map_err(|_| format!("unnormalizable const generic arg `{ct:?}`"))?;
        match ct.kind() {
            ty::ConstKind::Param(p) => {
                let &(slot, kind) = self.const_index_to_slot.get(&p.index).ok_or_else(|| {
                    format!("unmapped const parameter `{p:?}` in `{}`", self.def_path)
                })?;
                if kind != expected_kind {
                    return Err(format!(
                        "const parameter `{}` kind `{kind:?}` disagrees with declared ADT \
                         parameter kind `{expected_kind:?}`",
                        p.name
                    ));
                }
                Ok((FamilyConst::ConstParam { slot, kind }, kind))
            }
            ty::ConstKind::Unevaluated(uv) if ct.has_non_region_param() => {
                let expr = self.lower_unevaluated_const_expr(uv, expected_kind)?;
                Ok((FamilyConst::Expr { expr: Box::new(expr), kind: expected_kind }, expected_kind))
            }
            _ => {
                if ct.has_non_region_param() {
                    return Err(format!(
                        "unevaluated generic const generic arg `{ct:?}` is unsupported in family \
                         capture"
                    ));
                }
                if let ty::ConstKind::Value(cv) = ct.kind()
                    && !matches!(*cv.valtree, ty::ValTreeKind::Leaf(_))
                {
                    return Err(format!(
                        "non-scalar const generic arg `{ct:?}` is unsupported in family capture"
                    ));
                }
                let val = extract_const_val(self.tcx, ct, expected_kind)?;
                let lit = expected_kind.encode_const_lit(val)?;
                Ok((FamilyConst::Concrete(lit), expected_kind))
            }
        }
    }

    fn lower_place(
        &mut self,
        local_decls: &mir::LocalDecls<'tcx>,
        place: &mir::Place<'tcx>,
    ) -> Result<FamilyPlace, String> {
        let _ = local_decls;
        let mut projection = Vec::with_capacity(place.projection.len());
        for elem in place.projection.iter() {
            match elem {
                mir::ProjectionElem::Deref => projection.push(FamilyPlaceElem::Deref),
                mir::ProjectionElem::Field(idx, fty) => projection.push(FamilyPlaceElem::Field {
                    index: idx.as_usize(),
                    ty: self.lower_nested_ty(fty)?,
                }),
                mir::ProjectionElem::ConstantIndex { offset, min_length, from_end } => projection
                    .push(FamilyPlaceElem::ConstantIndex {
                        offset: usize::try_from(offset).map_err(|_| {
                            format!("ConstantIndex offset {offset} overflows usize")
                        })?,
                        min_length: usize::try_from(min_length).map_err(|_| {
                            format!("ConstantIndex min_length {min_length} overflows usize")
                        })?,
                        from_end,
                    }),
                mir::ProjectionElem::Downcast(_, variant) => {
                    projection.push(FamilyPlaceElem::Downcast { variant_idx: variant.as_usize() })
                }
                mir::ProjectionElem::Index(local) => {
                    projection.push(FamilyPlaceElem::Index { local: local.as_u32() })
                }
                mir::ProjectionElem::OpaqueCast(target) => {
                    return Err(format!(
                        "unsupported place projection `OpaqueCast({target:?})` in `{place:?}`"
                    ));
                }
                mir::ProjectionElem::UnwrapUnsafeBinder(inner) => {
                    return Err(format!(
                        "unsupported place projection `UnwrapUnsafeBinder({inner:?})` in \
                         `{place:?}`"
                    ));
                }
                mir::ProjectionElem::Subslice { .. } => {
                    return Err(format!(
                        "unsupported place projection `Subslice` in family capture `{place:?}`"
                    ));
                }
            }
        }
        Ok(FamilyPlace { local: place.local.as_u32(), projection })
    }

    fn lower_operand(
        &mut self,
        local_decls: &mir::LocalDecls<'tcx>,
        op: &mir::Operand<'tcx>,
    ) -> Result<FamilyOperand, String> {
        match op {
            mir::Operand::Copy(p) => {
                let fp = self.lower_place(local_decls, p)?;
                if fp.projection.is_empty() {
                    Ok(FamilyOperand::Copy { local: fp.local })
                } else {
                    Ok(FamilyOperand::CopyPlace { place: fp })
                }
            }
            mir::Operand::Move(p) => {
                let fp = self.lower_place(local_decls, p)?;
                if fp.projection.is_empty() {
                    Ok(FamilyOperand::Move { local: fp.local })
                } else {
                    Ok(FamilyOperand::MovePlace { place: fp })
                }
            }
            mir::Operand::Constant(constant) => {
                if let mir::Const::Ty(_, ct) = constant.const_
                    && let ty::ConstKind::Param(param) = ct.kind()
                {
                    let &(slot, kind) =
                        self.const_index_to_slot.get(&param.index).ok_or_else(|| {
                            format!(
                                "unmapped const parameter operand `{param:?}` in `{}`",
                                self.def_path
                            )
                        })?;
                    return Ok(FamilyOperand::Constant {
                        ty: FamilyTy::Concrete(kind.to_ir_ty()),
                        val: FamilyConst::ConstParam { slot, kind },
                    });
                }
                if let mir::Const::Unevaluated(uv, raw_cty) = constant.const_
                    && uv.promoted.is_none()
                    && let Ok(norm_cty) = self.normalize_ty(raw_cty)
                    && norm_cty.is_unit()
                {
                    let erased = self.tcx.erase_and_anonymize_regions(uv.args);
                    if self.lowered_unit_consts.iter().any(|(d, a)| *d == uv.def && *a == erased) {
                        return Ok(FamilyOperand::Constant {
                            ty: FamilyTy::Concrete(ir::Ty::Unit),
                            val: FamilyConst::Concrete(ConstLit::ZeroSized),
                        });
                    }
                }
                if let mir::Const::Val(mir::ConstValue::ZeroSized, raw_ty) = constant.const_ {
                    let norm_ty = self.normalize_ty(raw_ty)?;
                    if let ty::Adt(adt, _) = *norm_ty.kind() {
                        if crate::extract::types::is_core_phantom_data_adt(self.tcx, adt)
                            || crate::extract::types::is_core_assert_param_is_eq_adt(self.tcx, adt)
                        {
                            return Ok(FamilyOperand::Constant {
                                ty: FamilyTy::Concrete(ir::Ty::Unit),
                                val: FamilyConst::Concrete(ConstLit::ZeroSized),
                            });
                        }
                        if adt.did().is_local() && adt.is_struct() {
                            let fty = self.lower_nested_ty(norm_ty)?;
                            return Ok(FamilyOperand::Constant {
                                ty: fty,
                                val: FamilyConst::Concrete(ConstLit::ZeroSized),
                            });
                        }
                    }
                }
                if let mir::Const::Val(mir::ConstValue::ZeroSized, raw_cty) = constant.const_
                    && let Ok(norm_cty) = self.normalize_ty(raw_cty)
                    && matches!(*norm_cty.kind(), ty::Closure(..))
                {
                    let fty = self.lower_nested_ty(norm_cty)?;
                    return Ok(FamilyOperand::Constant {
                        ty: fty,
                        val: FamilyConst::Concrete(ConstLit::ZeroSized),
                    });
                }
                if constant.const_.has_non_region_param() {
                    if let Some((raw_ty, cval)) =
                        self.try_eval_param_independent_promoted(constant.const_, constant.span)?
                    {
                        let mono_env = TypingEnv::fully_monomorphized();
                        let ty_ir = extract_closed_nested_ty(self.tcx, raw_ty)?;
                        let lit =
                            decode_closed_const_lit(self.tcx, mono_env, cval, raw_ty, &ty_ir)?;
                        ir::validate_constant(&ty_ir, &lit)?;
                        return Ok(FamilyOperand::Constant {
                            ty: FamilyTy::Concrete(ty_ir),
                            val: FamilyConst::Concrete(lit),
                        });
                    }
                    if let mir::Const::Unevaluated(uv, raw_cty) = constant.const_
                        && uv.promoted.is_none()
                        && let Ok(norm_cty) = self.normalize_ty(raw_cty)
                        && let Some(kind) = classify_const_param_ty(norm_cty)
                    {
                        let expr = self.lower_unevaluated_const_expr(uv.shrink(), kind)?;
                        let fty = self.lower_nested_ty(norm_cty)?;
                        return Ok(FamilyOperand::Constant {
                            ty: fty,
                            val: FamilyConst::Expr { expr: Box::new(expr), kind },
                        });
                    }
                    return Err(format!(
                        "unevaluated generic constant operand `{constant:?}` is unsupported"
                    ));
                }
                let mono_env = TypingEnv::fully_monomorphized();
                let raw_ty = self.normalize_ty(constant.const_.ty())?;
                let ty_ir = extract_closed_nested_ty(self.tcx, raw_ty)?;
                let cval = ctfe::eval_mir_const_audited(
                    self.tcx,
                    mono_env,
                    constant.const_,
                    constant.span,
                )?;
                let lit = decode_closed_const_lit(self.tcx, mono_env, cval, raw_ty, &ty_ir)?;
                ir::validate_constant(&ty_ir, &lit)?;
                Ok(FamilyOperand::Constant {
                    ty: FamilyTy::Concrete(ty_ir),
                    val: FamilyConst::Concrete(lit),
                })
            }
            other => Err(format!("unsupported operand `{other:?}`")),
        }
    }

    fn lower_rvalue(
        &mut self,
        local_decls: &mir::LocalDecls<'tcx>,
        value: &mir::Rvalue<'tcx>,
    ) -> Result<FamilyRvalue, String> {
        check_non_null_rvalue(self.tcx, value)?;
        Ok(match value {
            // Emit `.useRetag` whenever `WithRetag::Yes` on param operands;
            // concrete non-param operands match concrete capture.
            mir::Rvalue::Use(op, with_retag) => {
                let raw_ty = self.normalize_ty(op.ty(local_decls, self.tcx))?;
                let operand = self.lower_operand(local_decls, op)?;
                if with_retag.yes() {
                    if raw_ty.has_non_region_param() {
                        FamilyRvalue::UseRetag { operand }
                    } else {
                        let ty_ir = extract_closed_ty(self.tcx, raw_ty)?;
                        if !ty_ir.is_retag_noop() {
                            FamilyRvalue::UseRetag { operand }
                        } else {
                            FamilyRvalue::Use { operand, with_retag: true }
                        }
                    }
                } else {
                    FamilyRvalue::Use { operand, with_retag: false }
                }
            }
            // Fail closed on `CopyForDeref` to match concrete capture
            // (`extract/rvalues.rs`) and `Trusted/MirAst/Rvalues.lean`.
            mir::Rvalue::CopyForDeref(_) => {
                return Err("unsupported rvalue `CopyForDeref` in family capture".into());
            }
            mir::Rvalue::BinaryOp(op, values) => FamilyRvalue::Binary {
                op: translate_bin_op(*op)?,
                left: self.lower_operand(local_decls, &values.0)?,
                right: self.lower_operand(local_decls, &values.1)?,
            },
            mir::Rvalue::UnaryOp(op, opnd) => FamilyRvalue::Unary {
                op: translate_un_op(*op)?,
                operand: self.lower_operand(local_decls, opnd)?,
            },
            mir::Rvalue::Cast(kind, opnd, target_ty) => {
                let norm_target = self.normalize_ty(*target_ty)?;
                FamilyRvalue::Cast {
                    cast_kind: translate_cast_kind(*kind)?,
                    operand: self.lower_operand(local_decls, opnd)?,
                    ty: self.lower_nested_ty(norm_target)?,
                }
            }
            mir::Rvalue::Discriminant(p) => {
                FamilyRvalue::Discriminant { place: self.lower_place(local_decls, p)? }
            }
            mir::Rvalue::Ref(_, borrow_kind, p) => {
                let mutability = match borrow_kind {
                    mir::BorrowKind::Shared => ir::Mutability::Shared,
                    mir::BorrowKind::Mut { .. } => ir::Mutability::Mut,
                    mir::BorrowKind::Fake(_) => {
                        return Err(format!("unsupported fake borrow: {borrow_kind:?}"));
                    }
                    #[allow(unreachable_patterns)]
                    other => {
                        return Err(format!(
                            "unsupported borrow kind `{other:?}` in family capture"
                        ));
                    }
                };
                FamilyRvalue::Ref { mutability, place: self.lower_place(local_decls, p)? }
            }
            mir::Rvalue::RawPtr(raw_kind, p) => match raw_kind {
                mir::RawPtrKind::Const | mir::RawPtrKind::Mut => {
                    let mutability = if matches!(raw_kind, mir::RawPtrKind::Mut) {
                        ir::Mutability::Mut
                    } else {
                        ir::Mutability::Shared
                    };
                    let place = self.lower_place(local_decls, p)?;
                    if place
                        .projection
                        .iter()
                        .any(|elem| matches!(elem, FamilyPlaceElem::Downcast { .. }))
                    {
                        return Err("unsupported downcast projection in Rvalue::AddressOf".into());
                    }
                    let pointee_fty = self.lower_nested_ty(p.ty(local_decls, self.tcx).ty)?;
                    if matches!(pointee_fty, FamilyTy::Concrete(ir::Ty::OverflowPair(_))) {
                        return Err(
                            "Rvalue::AddressOf on overflow-pair place is unsupported in family \
                             capture"
                                .into(),
                        );
                    }
                    let base_fty = self.lower_nested_ty(local_decls[p.local].ty)?;
                    match place.projection.as_slice() {
                        [FamilyPlaceElem::Deref] => match &base_fty {
                            FamilyTy::Concrete(ir::Ty::RawPtr { mutability: src_mut, .. })
                            | FamilyTy::RawPtr { mutability: src_mut, .. } => {
                                if mutability == ir::Mutability::Mut
                                    && *src_mut == ir::Mutability::Shared
                                {
                                    return Err(
                                        "cannot take `&raw mut` through a `*const` raw pointer"
                                            .into(),
                                    );
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "Rvalue::AddressOf through non-raw-pointer `{base_fty:?}` is \
                                     unsupported in family capture"
                                ));
                            }
                        },
                        [FamilyPlaceElem::Deref, ..] => {
                            let (src_mut, deref_pointee) = match &base_fty {
                                FamilyTy::Concrete(ir::Ty::RawPtr { mutability, pointee }) => {
                                    (*mutability, FamilyTy::Concrete((**pointee).clone()))
                                }
                                FamilyTy::RawPtr { mutability, pointee } => {
                                    (*mutability, (**pointee).clone())
                                }
                                _ => {
                                    return Err(format!(
                                        "Rvalue::AddressOf through non-raw-pointer `{base_fty:?}` \
                                         is unsupported in family capture"
                                    ));
                                }
                            };
                            if mutability == ir::Mutability::Mut
                                && src_mut == ir::Mutability::Shared
                            {
                                return Err(
                                    "cannot take `&raw mut` through a `*const` raw pointer".into(),
                                );
                            }
                            let checked_ty = match &deref_pointee {
                                FamilyTy::Slice(elem) => (**elem).clone(),
                                FamilyTy::Concrete(ir::Ty::Slice { elem }) => {
                                    FamilyTy::Concrete((**elem).clone())
                                }
                                other => other.clone(),
                            };
                            if check_address_of_base_ty(&checked_ty)?
                                && !self.address_of_base_tys.contains(&checked_ty)
                            {
                                self.address_of_base_tys.push(checked_ty);
                            }
                        }
                        _ => {
                            if check_address_of_base_ty(&base_fty)?
                                && !self.address_of_base_tys.contains(&base_fty)
                            {
                                self.address_of_base_tys.push(base_fty);
                            }
                        }
                    }
                    FamilyRvalue::AddressOf { mutability, place }
                }
                mir::RawPtrKind::FakeForPtrMetadata => {
                    FamilyRvalue::FakeAddressOf { place: self.lower_place(local_decls, p)? }
                }
                #[allow(unreachable_patterns)]
                other => {
                    return Err(format!(
                        "unsupported raw pointer kind `{other:?}` in family capture"
                    ));
                }
            },
            mir::Rvalue::Repeat(op, count) => {
                let elem_ty = self.lower_nested_ty(op.ty(local_decls, self.tcx))?;
                FamilyRvalue::Repeat {
                    operand: self.lower_operand(local_decls, op)?,
                    elem_ty,
                    count: self.lower_array_len(*count)?,
                }
            }
            mir::Rvalue::Aggregate(agg_kind, ops) => match &**agg_kind {
                mir::AggregateKind::Array(elem_ty) => {
                    let elem_ir = self.lower_nested_ty(*elem_ty)?;
                    let mut elems = Vec::with_capacity(ops.len());
                    for op in ops.iter() {
                        elems.push(self.lower_operand(local_decls, op)?);
                    }
                    FamilyRvalue::AggregateArray { elem_ty: elem_ir, elems }
                }
                mir::AggregateKind::Tuple => {
                    let mut fields = Vec::with_capacity(ops.len());
                    let mut elem_tys = Vec::with_capacity(ops.len());
                    for op in ops.iter() {
                        elem_tys.push(op.ty(local_decls, self.tcx));
                        fields.push(self.lower_operand(local_decls, op)?);
                    }
                    let tuple_raw = self.normalize_ty(ty::Ty::new_tup(self.tcx, &elem_tys))?;
                    if !tuple_raw.has_non_region_param() {
                        match extract_closed_nested_ty(self.tcx, tuple_raw)? {
                            ty_ir @ ir::Ty::Struct(_) => FamilyRvalue::AggregateStruct {
                                ty: FamilyTy::Concrete(ty_ir),
                                fields,
                            },
                            _ => FamilyRvalue::AggregateTuple { fields },
                        }
                    } else {
                        match self.lower_nested_ty(tuple_raw)? {
                            ty @ FamilyTy::Struct { .. } => {
                                FamilyRvalue::AggregateStruct { ty, fields }
                            }
                            _ => FamilyRvalue::AggregateTuple { fields },
                        }
                    }
                }
                mir::AggregateKind::Adt(adt_did, variant, _, _, None)
                    if crate::extract::types::is_core_phantom_data_adt(
                        self.tcx,
                        self.tcx.adt_def(*adt_did),
                    ) && variant.as_usize() == 0
                        && ops.is_empty() =>
                {
                    FamilyRvalue::AggregateTuple { fields: Vec::new() }
                }
                mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                    if self.tcx.adt_def(*adt_did).is_enum() =>
                {
                    let adt = self.tcx.adt_def(*adt_did);
                    let enum_raw = ty::Ty::new_adt(self.tcx, adt, substs);
                    let enum_fty = self.lower_nested_ty(enum_raw)?;
                    let mut fields = Vec::with_capacity(ops.len());
                    for op in ops.iter() {
                        fields.push(self.lower_operand(local_decls, op)?);
                    }
                    match enum_fty {
                        FamilyTy::Option(inner_ty) => match (variant.as_usize(), fields.len()) {
                            (0, 0) => FamilyRvalue::AggregateOption {
                                variant_idx: 0,
                                inner_ty: *inner_ty,
                                payload: None,
                            },
                            (1, 1) => FamilyRvalue::AggregateOption {
                                variant_idx: 1,
                                inner_ty: *inner_ty,
                                payload: Some(Box::new(fields.into_iter().next().unwrap())),
                            },
                            _ => return Err(format!("unsupported Option aggregate: {value:?}")),
                        },
                        FamilyTy::Concrete(ir::Ty::Option { elem }) => {
                            match (variant.as_usize(), fields.len()) {
                                (0, 0) => FamilyRvalue::AggregateOption {
                                    variant_idx: 0,
                                    inner_ty: FamilyTy::Concrete(*elem),
                                    payload: None,
                                },
                                (1, 1) => FamilyRvalue::AggregateOption {
                                    variant_idx: 1,
                                    inner_ty: FamilyTy::Concrete(*elem),
                                    payload: Some(Box::new(fields.into_iter().next().unwrap())),
                                },
                                _ => {
                                    return Err(format!("unsupported Option aggregate: {value:?}"));
                                }
                            }
                        }
                        other => FamilyRvalue::AggregateAdtEnum {
                            ty: other,
                            variant_idx: variant.as_usize(),
                            fields,
                        },
                    }
                }
                mir::AggregateKind::Closure(closure_def, closure_args) => {
                    let closure_raw = ty::Ty::new_closure(self.tcx, *closure_def, closure_args);
                    let closure_fty = self.lower_nested_ty(closure_raw)?;
                    let FamilyTy::Struct { fields: expected_fields, .. } = &closure_fty else {
                        return Err(format!("closure `{closure_raw:?}` did not lower to a struct"));
                    };
                    if expected_fields.len() != ops.len() {
                        return Err(format!(
                            "closure aggregate operand count disagrees with `{closure_raw:?}`"
                        ));
                    }
                    let mut fields = Vec::with_capacity(ops.len());
                    for op in ops.iter() {
                        fields.push(self.lower_operand(local_decls, op)?);
                    }
                    FamilyRvalue::AggregateStruct { ty: closure_fty, fields }
                }
                mir::AggregateKind::Adt(adt_did, variant, substs, _, active_field)
                    if adt_did.is_local() && self.tcx.adt_def(*adt_did).is_struct() =>
                {
                    if variant.as_usize() != 0 || active_field.is_some() {
                        return Err(format!("unsupported struct aggregate: {value:?}"));
                    }
                    let struct_raw = ty::Ty::new_adt(self.tcx, self.tcx.adt_def(*adt_did), substs);
                    let struct_fty = self.lower_nested_ty(struct_raw)?;
                    let mut fields = Vec::with_capacity(ops.len());
                    for op in ops.iter() {
                        fields.push(self.lower_operand(local_decls, op)?);
                    }
                    FamilyRvalue::AggregateStruct { ty: struct_fty, fields }
                }
                _ => return Err(format!("unsupported aggregate rvalue `{value:?}`")),
            },
            other => return Err(format!("unsupported rvalue `{other:?}`")),
        })
    }

    fn lower_statement(
        &mut self,
        local_decls: &mir::LocalDecls<'tcx>,
        stmt: &mir::StatementKind<'tcx>,
    ) -> Result<FamilyStatement, String> {
        Ok(match stmt {
            mir::StatementKind::Assign(assign) => {
                let p = self.lower_place(local_decls, &assign.0)?;
                let rv = self.lower_rvalue(local_decls, &assign.1)?;
                if p.projection.is_empty() {
                    FamilyStatement::Assign { local: p.local, value: rv }
                } else {
                    FamilyStatement::AssignPlace { place: p, value: rv }
                }
            }
            mir::StatementKind::StorageLive(local) => {
                FamilyStatement::StorageLive { local: local.as_u32() }
            }
            mir::StatementKind::StorageDead(local) => {
                FamilyStatement::StorageDead { local: local.as_u32() }
            }
            mir::StatementKind::PlaceMention(mention) => {
                if mention.projection.is_empty() {
                    FamilyStatement::PlaceMention { local: mention.local.as_u32() }
                } else {
                    FamilyStatement::PlaceMentionPlace {
                        place: self.lower_place(local_decls, mention)?,
                    }
                }
            }
            mir::StatementKind::Nop => FamilyStatement::Nop,
            other => return Err(format!("unsupported statement `{other:?}`")),
        })
    }

    fn lower_terminator(
        &mut self,
        body: &mir::Body<'tcx>,
        cur_bb: mir::BasicBlock,
        in_cleanup: bool,
        term: &mir::TerminatorKind<'tcx>,
    ) -> Result<FamilyTerminator, String> {
        let local_decls = &body.local_decls;
        Ok(match term {
            mir::TerminatorKind::Goto { target } => {
                FamilyTerminator::Goto { block: target.as_u32() }
            }
            mir::TerminatorKind::Return => {
                if in_cleanup {
                    return Err(
                        "Return terminator in cleanup block is unsupported in family capture"
                            .into(),
                    );
                }
                FamilyTerminator::Ret
            }
            mir::TerminatorKind::Unreachable => FamilyTerminator::Unreachable,
            mir::TerminatorKind::UnwindResume => {
                if !in_cleanup {
                    return Err(
                        "UnwindResume terminator in non-cleanup block is unsupported in family \
                         capture"
                            .into(),
                    );
                }
                FamilyTerminator::UnwindResume
            }
            mir::TerminatorKind::UnwindTerminate(reason) => {
                if !in_cleanup {
                    return Err(
                        "UnwindTerminate terminator in non-cleanup block is unsupported in family \
                         capture"
                            .into(),
                    );
                }
                let reason_ir = translate_unwind_terminate_reason(*reason, "unwind terminate")?;
                FamilyTerminator::Assert {
                    cond: FamilyOperand::Constant {
                        ty: FamilyTy::Concrete(ir::Ty::Bool),
                        val: FamilyConst::Concrete(ConstLit::Scalar { bits: 0 }),
                    },
                    expected: true,
                    msg: ir::AssertKind::BoundsCheck,
                    target: cur_bb.as_u32(),
                    unwind: ir::UnwindAction::Terminate { reason: reason_ir },
                }
            }
            mir::TerminatorKind::SwitchInt { discr, targets } => FamilyTerminator::SwitchInt {
                operand: self.lower_operand(local_decls, discr)?,
                targets: targets.iter().map(|(val, bb)| (val, bb.as_u32())).collect(),
                otherwise: targets.otherwise().as_u32(),
            },
            mir::TerminatorKind::Assert { cond, expected, msg, target, unwind } => {
                FamilyTerminator::Assert {
                    cond: self.lower_operand(local_decls, cond)?,
                    expected: *expected,
                    msg: translate_assert_msg(msg)?,
                    target: target.as_u32(),
                    unwind: translate_unwind(*unwind, "assert", self.unwind_mode())?,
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
                if drop.is_some() || async_fut.is_some() {
                    return Err("async drop terminators are unsupported".into());
                }
                if !dropped.projection.is_empty() {
                    return Err("projected Drop place is unsupported in family capture".into());
                }
                let unwind_ir = translate_unwind(*unwind, "drop", self.unwind_mode())?;
                let dropped_ty = self.normalize_ty(dropped.ty(local_decls, self.tcx).ty)?;
                // Retain Drop on parameter-mentioning places, validating
                // structural support (refusing custom Drop/ManuallyDrop).
                let lowered_drop = self.lower_ty(dropped_ty)?;
                if dropped_ty.has_non_region_param() {
                    validate_generic_drop_type(
                        self.tcx,
                        self.typing_env,
                        dropped_ty,
                        &mut Vec::new(),
                    )?;
                } else {
                    let mono_env = TypingEnv::fully_monomorphized();
                    let needs_drop = dropped_ty.needs_drop(self.tcx, mono_env);
                    let model_ty = extract_closed_ty(self.tcx, dropped_ty)?;
                    if needs_drop {
                        validate_generic_drop_type(
                            self.tcx,
                            mono_env,
                            dropped_ty,
                            &mut Vec::new(),
                        )?;
                    } else if !matches!(
                        ty::Instance::resolve_drop_glue(self.tcx, dropped_ty).def,
                        ty::InstanceKind::DropGlue(_, None)
                    ) {
                        return Err(format!(
                            "Drop of {dropped_ty:?}: `needs_drop` is false but drop glue is non-empty"
                        ));
                    }
                    if model_ty.needs_drop_v2() != needs_drop {
                        return Err(format!(
                            "Drop of {dropped_ty:?}: rustc `needs_drop` disagrees with model"
                        ));
                    }
                }
                self.dropped_tys.push(lowered_drop);
                FamilyTerminator::Drop {
                    place: self.lower_place(local_decls, dropped)?,
                    target: target.as_u32(),
                    unwind: unwind_ir,
                }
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
                // RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls.
                if matches!(call_source, mir::CallSource::Use) {
                    return Err("CallSource::Use is unsupported in family capture".into());
                }
                if target.is_none() {
                    if admit_core_panicking_abort(self.tcx)
                        && destination.projection.is_empty()
                        && local_decls[destination.local].ty.is_never()
                        && args.len() == 1
                        && let Ok(uw) = translate_unwind(*unwind, "call", self.unwind_mode())
                        && let mir::Operand::Constant(func_const) = func
                        && matches!(
                            func_const.const_,
                            mir::Const::Val(mir::ConstValue::ZeroSized, _)
                        )
                        && let ty::FnDef(callee_did, fn_args) = *func_const.const_.ty().kind()
                        && fn_args.is_empty()
                        && matches!(
                            core_def_path(self.tcx, callee_did).as_deref(),
                            Some("core::panicking::panic" | "core::panicking::panic_nounwind")
                        )
                        && let Ok(ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }) =
                            extract_closed_nested_ty(
                                self.tcx,
                                args[0].node.ty(local_decls, self.tcx),
                            )
                        && *pointee == ir::Ty::Str
                    {
                        let msg_arg = self.lower_operand(local_decls, &args[0].node)?;
                        return Ok(FamilyTerminator::CoreCall {
                            op: FamilyCoreCallOp::PanicAbort,
                            args: vec![msg_arg],
                            dst: self.lower_place(local_decls, destination)?,
                            target: None,
                            unwind: uw,
                        });
                    }
                    if func.has_non_region_param()
                        || func.ty(local_decls, self.tcx).has_non_region_param()
                        || args.iter().any(|a| {
                            a.node.has_non_region_param()
                                || a.node.ty(local_decls, self.tcx).has_non_region_param()
                        })
                    {
                        return Err("diverging call with generic parameters is unsupported in \
                             family capture"
                            .into());
                    }
                    ctfe::check_diverging_call_no_location(
                        self.tcx,
                        self.typing_env,
                        body,
                        func,
                        args,
                    )?;
                    // A diverging `core::hint::unreachable_unchecked()` call
                    // is immediate undefined behavior, exactly like MIR
                    // `Unreachable`; this matches
                    // `extract::calls::is_unreachable_unchecked_call`.
                    if args.is_empty()
                        && let mir::Operand::Constant(func_const) = func
                        && matches!(
                            func_const.const_,
                            mir::Const::Val(mir::ConstValue::ZeroSized, _)
                        )
                        && let ty::FnDef(callee_did, fn_args) = *func_const.const_.ty().kind()
                        && fn_args.is_empty()
                        && core_def_path(self.tcx, callee_did).as_deref()
                            == Some("core::hint::unreachable_unchecked")
                    {
                        return Ok(FamilyTerminator::Unreachable);
                    }
                    return Ok(FamilyTerminator::Unsupported);
                }
                let mir::Operand::Constant(func_const) = func else {
                    return Err("indirect function calls are unsupported in family capture".into());
                };
                if !matches!(func_const.const_, mir::Const::Val(mir::ConstValue::ZeroSized, _)) {
                    return Err(
                        "non-zero-sized call callee is unsupported in family capture".into()
                    );
                }
                let ty::FnDef(mut callee_did, mut fn_args) = *func_const.const_.ty().kind() else {
                    return Err(format!(
                        "unsupported call target `{}` in family capture",
                        func_const.const_.ty()
                    ));
                };

                let mut lowered_args = Vec::with_capacity(args.len());
                for arg in args.iter() {
                    lowered_args.push(self.lower_operand(local_decls, &arg.node)?);
                }
                let unwind_ir = translate_unwind(*unwind, "call", self.unwind_mode())?;

                let assoc_item = self.tcx.opt_associated_item(callee_did);
                let is_trait_decl_method =
                    assoc_item.is_some_and(|item| item.container == ty::AssocContainer::Trait);
                let is_trait_method = assoc_item.is_some_and(|item| {
                    item.container == ty::AssocContainer::Trait
                        || item.trait_item_def_id().is_some()
                });
                if let Some(trait_did) = self.tcx.trait_of_assoc(callee_did)
                    && let Some(trait_kind) = self.tcx.fn_trait_kind_from_def_id(trait_did)
                    && core_or_alloc_def_path(self.tcx, callee_did).is_some()
                    && let Some(target_bb) = target
                {
                    let self_raw = self.normalize_ty(
                        fn_args
                            .first()
                            .and_then(|a| a.as_type())
                            .ok_or_else(|| "Fn* call missing Self type argument".to_owned())?,
                    )?;
                    if !destination.projection.is_empty() {
                        return Err(
                            "projected destination on Fn* call is unsupported in family capture"
                                .into(),
                        );
                    }
                    let plan = self.fn_call_plans.get(&cur_bb).cloned().ok_or_else(|| {
                        format!("{cur_bb:?}: missing untupling plan for Fn* call on `{self_raw:?}`")
                    })?;
                    let env_op = self.lower_operand(local_decls, &args[0].node)?;
                    let mut untupled_args = Vec::with_capacity(1 + plan.fresh_arg_locals.len());
                    match *self_raw.kind() {
                        ty::Param(p) => {
                            let &self_slot = self.ty_index_to_slot.get(&p.index).ok_or_else(
                                || format!("unmapped Fn* receiver type parameter `{p:?}`"),
                            )?;
                            let env_ty = self.lower_ty(args[0].node.ty(local_decls, self.tcx))?;
                            let ret_ty = self.lower_ty(destination.ty(local_decls, self.tcx).ty)?;
                            let fn_kind = match trait_kind {
                                ty::ClosureKind::Fn => FamilyFnTraitKind::Fn,
                                ty::ClosureKind::FnMut => FamilyFnTraitKind::FnMut,
                                ty::ClosureKind::FnOnce => FamilyFnTraitKind::FnOnce,
                            };
                            untupled_args.push(env_op);
                            for &m in &plan.fresh_arg_locals {
                                untupled_args.push(FamilyOperand::Move { local: m });
                            }
                            let dedupe_key = CalleeDedupeKey::FnTraitCall {
                                fn_kind,
                                self_slot,
                                env_ty: env_ty.clone(),
                                arg_tys: plan.arg_tys.clone(),
                                ret_ty: ret_ty.clone(),
                            };
                            let callee_slot = if let Some((_, slot)) =
                                self.callee_dedupe.iter().find(|(k, _)| *k == dedupe_key)
                            {
                                *slot
                            } else {
                                let slot = self.callees.len();
                                self.callee_dedupe.push((dedupe_key, slot));
                                self.callees.push(CalleeSlot {
                                    slot,
                                    def_path: canonical_def_path(self.tcx, callee_did),
                                    kind: CalleeSlotKind::FnTraitCall {
                                        fn_kind,
                                        self_slot,
                                        env_ty,
                                        arg_tys: plan.arg_tys,
                                        ret_ty,
                                    },
                                });
                                slot
                            };
                            return Ok(FamilyTerminator::Call {
                                callee_slot,
                                args: untupled_args,
                                dst: destination.local.as_u32(),
                                target: Some(target_bb.as_u32()),
                                unwind: unwind_ir,
                            });
                        }
                        ty::Closure(closure_def, closure_args) => {
                            let (closure_local, parent_fn) =
                                crate::extract::check_plain_closure_def(self.tcx, closure_def)?;
                            let closure_path = canonical_def_path(self.tcx, closure_def);
                            check_local_def_not_shadowing_external_crate(
                                self.tcx,
                                closure_local,
                                "generic closure callee",
                            )?;
                            check_unique_local_callable_path(
                                self.tcx,
                                closure_local,
                                &closure_path,
                            )?;
                            untupled_args.push(env_op);
                            for &m in &plan.fresh_arg_locals {
                                untupled_args.push(FamilyOperand::Move { local: m });
                            }
                            let (dedupe_key, slot_kind) = if !closure_args.has_non_region_param() {
                                if !self.closed_local_callees.contains(&closure_local) {
                                    self.closed_local_callees.push(closure_local);
                                }
                                let env_ty = self.lower_ty(args[0].node.ty(local_decls, self.tcx))?;
                                let ret_ty =
                                    self.lower_ty(destination.ty(local_decls, self.tcx).ty)?;
                                let mut param_tys = Vec::with_capacity(1 + plan.arg_tys.len());
                                param_tys.push(env_ty);
                                param_tys.extend(plan.arg_tys.iter().cloned());
                                let expected_identity = format!("rust-path-v1::{closure_path}");
                                (
                                    CalleeDedupeKey::Closed(expected_identity.clone()),
                                    CalleeSlotKind::Closed {
                                        expected_identity,
                                        param_tys,
                                        ret_ty,
                                    },
                                )
                            } else {
                                let gens = self.tcx.generics_of(closure_def);
                                let parent_args = self.tcx.mk_args(
                                    &closure_args[..gens.parent_count.min(closure_args.len())],
                                );
                                let callee_args = self.lower_generic_args(
                                    parent_fn.to_def_id(),
                                    parent_args,
                                    &closure_path,
                                )?;
                                let callee_slug = super::lean_emit::lean_ident(&closure_path);
                                (
                                    CalleeDedupeKey::OpenFamily {
                                        def_id: closure_local.local_def_index.as_u32(),
                                        callee_args: callee_args.clone(),
                                    },
                                    CalleeSlotKind::OpenFamily { callee_slug, callee_args },
                                )
                            };
                            let callee_slot = if let Some((_, slot)) =
                                self.callee_dedupe.iter().find(|(k, _)| *k == dedupe_key)
                            {
                                *slot
                            } else {
                                let slot = self.callees.len();
                                self.callee_dedupe.push((dedupe_key, slot));
                                self.callees.push(CalleeSlot {
                                    slot,
                                    def_path: closure_path,
                                    kind: slot_kind,
                                });
                                slot
                            };
                            return Ok(FamilyTerminator::Call {
                                callee_slot,
                                args: untupled_args,
                                dst: destination.local.as_u32(),
                                target: Some(target_bb.as_u32()),
                                unwind: unwind_ir,
                            });
                        }
                        _ => {
                            return Err(format!(
                                "unsupported Fn* call receiver `{self_raw:?}` in family capture"
                            ));
                        }
                    }
                }
                let mut call_via: Option<FamilyCallVia> = None;
                let mut call_ne = false;
                if let Some(core_path) = core_or_alloc_def_path(self.tcx, callee_did) {
                    if let Ok(op) = self.lower_core_call(callee_did, &core_path, fn_args) {
                        if !destination.projection.is_empty() {
                            return Err(
                                "projected destination on core call is unsupported in family \
                                 capture"
                                    .into(),
                            );
                        }
                        let dst = self.lower_place(local_decls, destination)?;
                        return Ok(FamilyTerminator::CoreCall {
                            op,
                            args: lowered_args,
                            dst,
                            target: target.map(|bb| bb.as_u32()),
                            unwind: unwind_ir,
                        });
                    } else if is_trait_method {
                        let self_is_bare_param = fn_args
                            .first()
                            .and_then(|a| a.as_type())
                            .is_some_and(|t| matches!(t.kind(), ty::Param(_)));
                        if !self_is_bare_param
                            && let Some((via, impl_did, impl_args)) =
                                self.resolve_family_ref_partial_eq(&core_path, callee_did, fn_args)?
                        {
                            call_via = Some(via);
                            callee_did = impl_did;
                            fn_args = impl_args;
                        } else if !self_is_bare_param
                            && matches!(
                                core_path.as_str(),
                                "core::clone::Clone::clone"
                                    | "core::cmp::PartialEq::eq"
                                    | "core::cmp::PartialEq::ne"
                                    | "core::cmp::PartialOrd::lt"
                                    | "core::cmp::PartialOrd::le"
                                    | "core::cmp::PartialOrd::gt"
                                    | "core::cmp::PartialOrd::ge"
                            )
                            && let Ok(Some(inst)) = ty::Instance::try_resolve(
                                self.tcx,
                                self.typing_env,
                                callee_did,
                                fn_args,
                            )
                            && let ty::InstanceKind::Item(impl_did) = inst.def
                            && impl_did.is_local()
                        {
                            callee_did = impl_did;
                            fn_args = inst.args;
                        } else if !self_is_bare_param
                            && let Some((eq_impl_did, eq_impl_args)) =
                                self.resolve_family_default_partial_eq_ne(
                                    &core_path,
                                    callee_did,
                                    fn_args,
                                )?
                        {
                            call_ne = true;
                            callee_did = eq_impl_did;
                            fn_args = eq_impl_args;
                        } else if !self_is_bare_param
                            && let Some((via, impl_did, impl_args)) =
                                self.resolve_family_option_clone(&core_path, callee_did, fn_args)?
                        {
                            call_via = Some(via);
                            callee_did = impl_did;
                            fn_args = impl_args;
                        } else if !self_is_bare_param
                            && let Some((via, impl_did, impl_args)) =
                                self.resolve_family_option_partial_eq(
                                    &core_path,
                                    callee_did,
                                    fn_args,
                                )?
                        {
                            call_via = Some(via);
                            callee_did = impl_did;
                            fn_args = impl_args;
                        } else if !fn_args.has_non_region_param()
                            && matches!(
                                core_path.as_str(),
                                "core::cmp::PartialOrd::lt"
                                    | "core::cmp::PartialOrd::le"
                                    | "core::cmp::PartialOrd::gt"
                                    | "core::cmp::PartialOrd::ge"
                            )
                            && let Some((target_callee, greater, or_equal)) =
                                crate::extract::calls::default_partial_ord(
                                    self.tcx,
                                    TypingEnv::fully_monomorphized(),
                                    callee_did,
                                    fn_args,
                                )?
                        {
                            call_via = Some(FamilyCallVia::PartialOrd { greater, or_equal });
                            match target_callee {
                                crate::extract::generics::LocalCallTarget::Def(local) => {
                                    callee_did = local.to_def_id();
                                    fn_args = ty::GenericArgs::empty();
                                }
                                crate::extract::generics::LocalCallTarget::Instance(inst) => {
                                    callee_did = inst.def_id();
                                    fn_args = inst.args;
                                }
                            }
                        } else if is_trait_decl_method
                            && (self_is_bare_param
                                || (core_path.as_str() == "core::clone::Clone::clone"
                                    && fn_args
                                        .first()
                                        .and_then(|a| a.as_type())
                                        .is_some_and(|t| {
                                            matches!(
                                                *t.kind(),
                                                ty::Array(elem, _)
                                                    if matches!(elem.kind(), ty::Param(_))
                                            )
                                        })))
                            && is_allowlisted_core_trait_method(core_path.as_str(), fn_args)
                        {
                            let Some(trait_did) = self.tcx.trait_of_assoc(callee_did) else {
                                return Err(format!(
                                    "sysroot trait method `{core_path}` lacks parent trait in \
                                     family capture"
                                ));
                            };
                            return self.lower_trait_method_call(
                                callee_did,
                                trait_did,
                                fn_args,
                                Some(core_path.as_str()),
                                destination,
                                lowered_args,
                                target.map(|bb| bb.as_u32()),
                                unwind_ir,
                            );
                        } else if (crate::mir_shared::is_admitted_core_combinator(
                            self.tcx, callee_did,
                        ) || core_path.as_str()
                            == "core::ops::try_trait::FromResidual::from_residual")
                            && let Some(target_bb) = target
                        {
                            return self.lower_core_combinator_call(
                                callee_did,
                                core_path,
                                fn_args,
                                local_decls,
                                args,
                                lowered_args,
                                destination,
                                target_bb.as_u32(),
                                unwind_ir,
                            );
                        } else {
                            return Err(self
                                .lower_core_call(callee_did, &core_path, fn_args)
                                .unwrap_err());
                        }
                    } else if crate::mir_shared::is_admitted_core_combinator(self.tcx, callee_did)
                        && let Some(target_bb) = target
                    {
                        return self.lower_core_combinator_call(
                            callee_did,
                            core_path,
                            fn_args,
                            local_decls,
                            args,
                            lowered_args,
                            destination,
                            target_bb.as_u32(),
                            unwind_ir,
                        );
                    } else {
                        return Err(self
                            .lower_core_call(callee_did, &core_path, fn_args)
                            .unwrap_err());
                    }
                } else if is_trait_decl_method {
                    let path = canonical_def_path(self.tcx, callee_did);
                    let Some(trait_did) = self.tcx.trait_of_assoc(callee_did) else {
                        return Err(format!(
                            "trait-method call `{path}` lacks parent trait in family capture"
                        ));
                    };
                    let Some(trait_local) = trait_did.as_local() else {
                        return Err(format!(
                            "external trait-method call `{path}` is unsupported in family capture"
                        ));
                    };
                    check_local_def_not_shadowing_external_crate(
                        self.tcx,
                        trait_local,
                        "local trait callee",
                    )?;
                    if self.tcx.trait_def(trait_did).safety != rustc_hir::Safety::Safe {
                        return Err(format!(
                            "unsafe trait-method call `{path}` is unsupported in family capture"
                        ));
                    }
                    match ty::Instance::try_resolve(self.tcx, self.typing_env, callee_did, fn_args)
                    {
                        Ok(Some(inst)) => match inst.def {
                            ty::InstanceKind::Item(impl_did)
                                if impl_did.is_local() && impl_did != callee_did =>
                            {
                                callee_did = impl_did;
                                fn_args = inst.args;
                            }
                            ty::InstanceKind::Item(impl_did)
                                if impl_did == callee_did && !fn_args.has_non_region_param() =>
                            {
                                // Concrete call resolving to a crate-local trait's default method body.
                            }
                            ty::InstanceKind::Item(_) => {
                                return self.lower_trait_method_call(
                                    callee_did,
                                    trait_did,
                                    fn_args,
                                    None,
                                    destination,
                                    lowered_args,
                                    target.map(|bb| bb.as_u32()),
                                    unwind_ir,
                                );
                            }
                            other => {
                                return Err(format!(
                                    "virtual or non-item trait-method call `{path}` ({other:?}) \
                                     is unsupported in family capture"
                                ));
                            }
                        },
                        Ok(None) | Err(_) => {
                            return self.lower_trait_method_call(
                                callee_did,
                                trait_did,
                                fn_args,
                                None,
                                destination,
                                lowered_args,
                                target.map(|bb| bb.as_u32()),
                                unwind_ir,
                            );
                        }
                    }
                }

                let path = canonical_def_path(self.tcx, callee_did);
                let Some(callee_local) = callee_did.as_local() else {
                    return Err(format!(
                        "calls to external function `{path}` are unsupported in family capture"
                    ));
                };
                check_local_def_not_shadowing_external_crate(
                    self.tcx,
                    callee_local,
                    "local callee",
                )?;
                check_unique_local_callable_path(self.tcx, callee_local, &path)?;
                if self.tcx.is_foreign_item(callee_did)
                    || !matches!(self.tcx.def_kind(callee_did), DefKind::Fn | DefKind::AssocFn)
                {
                    return Err(format!(
                        "calls to foreign or non-function callee `{path}` ({:?}) are unsupported \
                         in family capture",
                        self.tcx.def_kind(callee_did)
                    ));
                }
                if self.tcx.intrinsic(callee_did).is_some() {
                    return Err(format!(
                        "calls to intrinsic `{path}` are unsupported in family capture"
                    ));
                }
                if !self.tcx.is_mir_available(callee_did) {
                    return Err(format!(
                        "MIR is unavailable for local callee `{path}` in family capture"
                    ));
                }
                codegen_attrs(self.tcx, callee_local)?;
                if ctfe::def_requires_caller_location(self.tcx, callee_did) {
                    return Err(format!(
                        "#[track_caller] callee `{path}` is unsupported in family capture"
                    ));
                }
                if !destination.projection.is_empty() {
                    return Err("projected destination on local call is unsupported".into());
                }

                let is_non_generic = is_uninstantiated_callable(self.tcx, callee_did)
                    && self.tcx.generics_of(callee_did).count() == 0
                    && self.tcx.predicates_of(callee_did).instantiate_identity(self.tcx).is_empty()
                    && !fn_args.has_non_region_param();

                let (dedupe_key, slot_kind) = if is_non_generic {
                    let callee_sig_binder = self.tcx.fn_sig(callee_did).instantiate_identity();
                    let callee_sig_norm = self
                        .tcx
                        .try_normalize_erasing_regions(
                            TypingEnv::fully_monomorphized(),
                            callee_sig_binder,
                        )
                        .map_err(|_| {
                            format!("failed to normalize local callee `{path}` signature")
                        })?;
                    let callee_sig =
                        self.tcx.instantiate_bound_regions_with_erased(callee_sig_norm);
                    if callee_sig.abi() != ExternAbi::Rust || callee_sig.c_variadic() {
                        return Err(format!(
                            "only non-variadic `extern \"Rust\"` local callees are admitted in \
                             family capture (`{path}` has {:?}, c_variadic={})",
                            callee_sig.abi(),
                            callee_sig.c_variadic()
                        ));
                    }
                    if callee_sig.safety().is_unsafe() {
                        return Err(format!(
                            "intra-crate calls to `unsafe fn` `{path}` are unsupported in family \
                             capture (bodyCallAdmittedV2 requires !isUnsafe)"
                        ));
                    }
                    if !self.closed_local_callees.contains(&callee_local) {
                        self.closed_local_callees.push(callee_local);
                    }
                    let mut param_tys = Vec::with_capacity(callee_sig.inputs().len());
                    for &input_ty in callee_sig.inputs() {
                        param_tys.push(self.lower_ty(input_ty)?);
                    }
                    let ret_ty = self.lower_ty(callee_sig.output())?;
                    let expected_identity = format!("rust-path-v1::{path}");
                    (
                        CalleeDedupeKey::Closed(expected_identity.clone()),
                        CalleeSlotKind::Closed { expected_identity, param_tys, ret_ty },
                    )
                } else if !fn_args.has_non_region_param() {
                    let inst = crate::mono::resolve_concrete_instance(
                        self.tcx,
                        callee_did,
                        fn_args,
                        &path,
                    )?;
                    let callee_sig_binder =
                        self.tcx.fn_sig(callee_did).instantiate(self.tcx, fn_args);
                    let callee_sig_norm = self
                        .tcx
                        .try_normalize_erasing_regions(
                            TypingEnv::fully_monomorphized(),
                            callee_sig_binder,
                        )
                        .map_err(|_| {
                            format!("failed to normalize closed generic callee `{path}` signature")
                        })?;
                    let callee_sig =
                        self.tcx.instantiate_bound_regions_with_erased(callee_sig_norm);
                    if callee_sig.abi() != ExternAbi::Rust || callee_sig.c_variadic() {
                        return Err(format!(
                            "only non-variadic `extern \"Rust\"` local callees are admitted in \
                             family capture (`{path}` has {:?}, c_variadic={})",
                            callee_sig.abi(),
                            callee_sig.c_variadic()
                        ));
                    }
                    if callee_sig.safety().is_unsafe() {
                        return Err(format!(
                            "intra-crate calls to `unsafe fn` `{path}` are unsupported in family \
                             capture (bodyCallAdmittedV2 requires !isUnsafe)"
                        ));
                    }
                    if !self.closed_instance_callees.contains(&inst) {
                        self.closed_instance_callees.push(inst);
                    }
                    let mut param_tys = Vec::with_capacity(callee_sig.inputs().len());
                    for &input_ty in callee_sig.inputs() {
                        param_tys.push(self.lower_ty(input_ty)?);
                    }
                    let ret_ty = self.lower_ty(callee_sig.output())?;
                    let expected_identity =
                        format!("rust-path-v1::{}", instance_path(self.tcx, inst));
                    (
                        CalleeDedupeKey::Closed(expected_identity.clone()),
                        CalleeSlotKind::Closed { expected_identity, param_tys, ret_ty },
                    )
                } else {
                    if let Some((shadow_local, shadow_name)) =
                        find_shadowed_local_def_in_args(self.tcx, fn_args)
                    {
                        return Err(format!(
                            "open callee `{path}` generic args shadow external crate \
                             `{shadow_name}` via {shadow_local:?}"
                        ));
                    }
                    let callee_sig_binder =
                        self.tcx.fn_sig(callee_did).instantiate(self.tcx, fn_args);
                    let callee_sig_norm = self
                        .tcx
                        .try_normalize_erasing_regions(self.typing_env, callee_sig_binder)
                        .map_err(|_| {
                            format!("failed to normalize open generic callee `{path}` signature")
                        })?;
                    let callee_sig =
                        self.tcx.instantiate_bound_regions_with_erased(callee_sig_norm);
                    if callee_sig.abi() != ExternAbi::Rust || callee_sig.c_variadic() {
                        return Err(format!(
                            "only non-variadic `extern \"Rust\"` local callees are admitted in \
                             family capture (`{path}` has {:?}, c_variadic={})",
                            callee_sig.abi(),
                            callee_sig.c_variadic()
                        ));
                    }
                    if callee_sig.safety().is_unsafe() {
                        return Err(format!(
                            "intra-crate calls to `unsafe fn` `{path}` are unsupported in family \
                             capture (bodyCallAdmittedV2 requires !isUnsafe)"
                        ));
                    }
                    let callee_args = self.lower_generic_args(callee_did, fn_args, &path)?;
                    let callee_slug = super::lean_emit::lean_ident(&path);
                    let callee_key = callee_local.local_def_index.as_u32();
                    (
                        CalleeDedupeKey::OpenFamily {
                            def_id: callee_key,
                            callee_args: callee_args.clone(),
                        },
                        CalleeSlotKind::OpenFamily { callee_slug, callee_args },
                    )
                };

                let callee_slot = if let Some((_, slot)) =
                    self.callee_dedupe.iter().find(|(k, _)| *k == dedupe_key)
                {
                    *slot
                } else {
                    if let CalleeSlotKind::Closed { expected_identity, .. } = &slot_kind
                        && let Some(&prev_local) = self.callee_identity_owner.get(expected_identity)
                        && prev_local != callee_local
                    {
                        return Err(format!(
                            "ambiguous local callee identity `{expected_identity}` shared by \
                             distinct definitions {prev_local:?} and {callee_local:?}"
                        ));
                    }
                    let slot = self.callees.len();
                    if let CalleeSlotKind::Closed { expected_identity, .. } = &slot_kind {
                        self.callee_identity_owner.insert(expected_identity.clone(), callee_local);
                    }
                    self.callee_dedupe.push((dedupe_key, slot));
                    self.callees.push(CalleeSlot { slot, def_path: path, kind: slot_kind });
                    slot
                };
                if let Some(via) = call_via {
                    FamilyTerminator::CallVia {
                        via,
                        callee_slot,
                        args: lowered_args,
                        dst: destination.local.as_u32(),
                        target: target.map(|bb| bb.as_u32()),
                        unwind: unwind_ir,
                    }
                } else if call_ne {
                    FamilyTerminator::CallNe {
                        callee_slot,
                        args: lowered_args,
                        dst: destination.local.as_u32(),
                        target: target.map(|bb| bb.as_u32()),
                        unwind: unwind_ir,
                    }
                } else {
                    FamilyTerminator::Call {
                        callee_slot,
                        args: lowered_args,
                        dst: destination.local.as_u32(),
                        target: target.map(|bb| bb.as_u32()),
                        unwind: unwind_ir,
                    }
                }
            }
            other => return Err(format!("unsupported terminator `{other:?}`")),
        })
    }

    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    fn lower_core_combinator_call(
        &mut self,
        callee_did: DefId,
        core_path: String,
        fn_args: ty::GenericArgsRef<'tcx>,
        local_decls: &mir::LocalDecls<'tcx>,
        args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
        lowered_args: Vec<FamilyOperand>,
        destination: &mir::Place<'tcx>,
        target_bb: u32,
        unwind_ir: ir::UnwindAction,
    ) -> Result<FamilyTerminator, String> {
        if !destination.projection.is_empty() {
            return Err(
                "projected destination on core combinator call is unsupported in family capture"
                    .into(),
            );
        }
        if let Some((shadow_local, shadow_name)) = find_shadowed_local_def_in_args(self.tcx, fn_args)
        {
            return Err(format!(
                "core combinator `{core_path}` generic args shadow external crate `{shadow_name}` \
                 via {shadow_local:?}"
            ));
        }
        let (dedupe_key, slot_kind) = if !fn_args.has_non_region_param() {
            let inst = crate::mono::resolve_concrete_instance(
                self.tcx,
                callee_did,
                fn_args,
                &core_path,
            )?;
            if !self.closed_instance_callees.contains(&inst) {
                self.closed_instance_callees.push(inst);
            }
            let ret_ty = self.lower_ty(destination.ty(local_decls, self.tcx).ty)?;
            let mut param_tys = Vec::with_capacity(args.len());
            for arg in args.iter() {
                param_tys.push(self.lower_ty(arg.node.ty(local_decls, self.tcx))?);
            }
            let expected_identity = format!("rust-path-v1::{}", instance_path(self.tcx, inst));
            (
                CalleeDedupeKey::Closed(expected_identity.clone()),
                CalleeSlotKind::Closed { expected_identity, param_tys, ret_ty },
            )
        } else {
            let combinator_args = self.lower_generic_args(callee_did, fn_args, &core_path)?;
            let ret_ty = self.lower_ty(destination.ty(local_decls, self.tcx).ty)?;
            let mut arg_tys = Vec::with_capacity(args.len());
            for arg in args.iter() {
                arg_tys.push(self.lower_ty(arg.node.ty(local_decls, self.tcx))?);
            }
            (
                CalleeDedupeKey::CoreCombinator {
                    path: core_path.clone(),
                    combinator_args: combinator_args.clone(),
                },
                CalleeSlotKind::CoreCombinator { combinator_args, ret_ty, arg_tys },
            )
        };
        let callee_slot =
            if let Some((_, slot)) = self.callee_dedupe.iter().find(|(k, _)| *k == dedupe_key) {
                *slot
            } else {
                let slot = self.callees.len();
                self.callee_dedupe.push((dedupe_key, slot));
                self.callees.push(CalleeSlot { slot, def_path: core_path, kind: slot_kind });
                slot
            };
        Ok(FamilyTerminator::Call {
            callee_slot,
            args: lowered_args,
            dst: destination.local.as_u32(),
            target: Some(target_bb),
            unwind: unwind_ir,
        })
    }

    fn lower_trait_method_call(
        &mut self,
        callee_did: DefId,
        trait_did: DefId,
        fn_args: ty::GenericArgsRef<'tcx>,
        core_method_path: Option<&str>,
        destination: &mir::Place<'tcx>,
        lowered_args: Vec<FamilyOperand>,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    ) -> Result<FamilyTerminator, String> {
        let is_local_trait = core_method_path.is_none();
        let method_def_path = match core_method_path {
            Some(p) => p.to_owned(),
            None => canonical_def_path(self.tcx, callee_did),
        };
        let trait_def_path = if is_local_trait {
            let Some(trait_local) = trait_did.as_local() else {
                return Err(format!(
                    "external trait-method call `{method_def_path}` is unsupported in family \
                     capture"
                ));
            };
            check_local_def_not_shadowing_external_crate(
                self.tcx,
                trait_local,
                "local trait callee",
            )?;
            let Some(callee_local) = callee_did.as_local() else {
                return Err(format!(
                    "non-local trait-method call `{method_def_path}` is unsupported in family \
                     capture"
                ));
            };
            check_local_def_not_shadowing_external_crate(
                self.tcx,
                callee_local,
                "local trait method callee",
            )?;
            check_unique_local_callable_path(self.tcx, callee_local, &method_def_path)?;
            canonical_def_path(self.tcx, trait_did)
        } else {
            let Some(core_trait_path) = core_def_path(self.tcx, trait_did) else {
                return Err(format!(
                    "non-core trait-method call `{method_def_path}` is unsupported in family \
                     capture"
                ));
            };
            core_trait_path
        };

        if self.tcx.trait_def(trait_did).safety != rustc_hir::Safety::Safe {
            return Err(format!(
                "unsafe trait-method call `{method_def_path}` is unsupported in family capture"
            ));
        }
        if !fn_args.has_non_region_param() {
            return Err(format!(
                "unresolved closed trait-method call `{method_def_path}` is unsupported in family \
                 capture"
            ));
        }
        if self.tcx.is_foreign_item(callee_did)
            || !matches!(self.tcx.def_kind(callee_did), DefKind::AssocFn)
        {
            return Err(format!(
                "non-method trait callee `{method_def_path}` ({:?}) is unsupported in family \
                 capture",
                self.tcx.def_kind(callee_did)
            ));
        }
        if self.tcx.intrinsic(callee_did).is_some() {
            return Err(format!(
                "intrinsic trait method `{method_def_path}` is unsupported in family capture"
            ));
        }
        if ctfe::def_requires_caller_location(self.tcx, callee_did) {
            return Err(format!(
                "#[track_caller] trait method `{method_def_path}` is unsupported in family capture"
            ));
        }
        if !destination.projection.is_empty() {
            return Err("projected destination on trait-method call is unsupported".into());
        }
        if target.is_none() {
            return Err(format!(
                "diverging trait-method call `{method_def_path}` is unsupported in family capture"
            ));
        }
        if let Some((shadow_local, shadow_name)) =
            find_shadowed_local_def_in_args(self.tcx, fn_args)
        {
            return Err(format!(
                "trait-method call `{method_def_path}` generic args shadow external crate \
                 `{shadow_name}` via {shadow_local:?}"
            ));
        }

        let callee_sig_binder = self.tcx.fn_sig(callee_did).instantiate(self.tcx, fn_args);
        let callee_sig_norm = self
            .tcx
            .try_normalize_erasing_regions(self.typing_env, callee_sig_binder)
            .map_err(|_| {
                format!("failed to normalize trait-method `{method_def_path}` signature")
            })?;
        let callee_sig = self.tcx.instantiate_bound_regions_with_erased(callee_sig_norm);
        if callee_sig.abi() != ExternAbi::Rust || callee_sig.c_variadic() {
            return Err(format!(
                "only non-variadic `extern \"Rust\"` trait methods are admitted in family \
                 capture (`{method_def_path}` has {:?}, c_variadic={})",
                callee_sig.abi(),
                callee_sig.c_variadic()
            ));
        }
        if callee_sig.safety().is_unsafe() {
            return Err(format!(
                "calls to `unsafe fn` trait method `{method_def_path}` are unsupported in family \
                 capture"
            ));
        }

        let method_args = self.lower_generic_args(callee_did, fn_args, &method_def_path)?;
        let mut param_tys = Vec::with_capacity(callee_sig.inputs().len());
        for &in_ty in callee_sig.inputs() {
            param_tys.push(self.lower_ty(in_ty)?);
        }
        if param_tys.len() != lowered_args.len() {
            return Err(format!(
                "trait-method call `{method_def_path}` argument count mismatch: signature has {}, \
                 call site has {}",
                param_tys.len(),
                lowered_args.len()
            ));
        }
        let ret_ty = self.lower_ty(callee_sig.output())?;

        self.called_traits.insert(trait_did);

        let dedupe_key = CalleeDedupeKey::TraitMethod {
            method_def_path: method_def_path.clone(),
            is_local_trait,
            method_args: method_args.clone(),
        };
        let callee_slot = if let Some((_, slot)) =
            self.callee_dedupe.iter().find(|(k, _)| *k == dedupe_key)
        {
            *slot
        } else {
            let slot = self.callees.len();
            self.callee_dedupe.push((dedupe_key, slot));
            self.callees.push(CalleeSlot {
                slot,
                def_path: method_def_path,
                kind: CalleeSlotKind::TraitMethod {
                    trait_def_path,
                    is_local_trait,
                    method_args,
                    param_tys,
                    ret_ty,
                },
            });
            slot
        };

        Ok(FamilyTerminator::Call {
            callee_slot,
            args: lowered_args,
            dst: destination.local.as_u32(),
            target,
            unwind,
        })
    }

    fn resolve_family_ref_partial_eq(
        &mut self,
        core_path: &str,
        callee_did: DefId,
        fn_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<Option<(FamilyCallVia, DefId, ty::GenericArgsRef<'tcx>)>, String> {
        let is_ne = match core_path {
            "core::cmp::PartialEq::eq" => false,
            "core::cmp::PartialEq::ne" => true,
            _ => return Ok(None),
        };
        let Some(core_crate) = crate::mir_shared::sysroot_core_crate(self.tcx) else {
            return Ok(None);
        };
        let Some(peq_trait) = self.tcx.lang_items().get(rustc_hir::LangItem::PartialEq) else {
            return Ok(None);
        };
        if peq_trait.is_local()
            || peq_trait.krate != core_crate
            || self.tcx.parent(callee_did) != peq_trait
            || fn_args.len() != 2
        {
            return Ok(None);
        }
        let (Some(a0), Some(a1)) = (fn_args[0].as_type(), fn_args[1].as_type()) else {
            return Ok(None);
        };
        let a0 = self.normalize_ty(a0)?;
        let a1 = self.normalize_ty(a1)?;
        let (
            ty::Ref(_, pointee, AstMutability::Not),
            ty::Ref(_, rhs_pointee, AstMutability::Not),
        ) = (*a0.kind(), *a1.kind())
        else {
            return Ok(None);
        };
        let ty::Adt(adt, _) = *pointee.kind() else {
            return Ok(None);
        };
        if !adt.did().is_local() {
            return Ok(None);
        }
        let context = format!(
            "family PartialEq::{} on &{pointee:?}",
            if is_ne { "ne" } else { "eq" }
        );
        if pointee != rhs_pointee || adt.variants().is_empty() {
            return Err(format!("{context} against &{rhs_pointee:?} is unsupported"));
        }
        let norm_fn_args = self.tcx.mk_args(&[a0.into(), a1.into()]);
        let (impl_method_did, impl_args) =
            match ty::Instance::try_resolve(self.tcx, self.typing_env, callee_did, norm_fn_args) {
                Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), args })) => (d, args),
                _ => return Err(format!("{context} does not resolve to an item")),
            };
        if impl_method_did.is_local() || impl_method_did.krate != core_crate {
            return Err(format!("{context} does not resolve to sysroot core"));
        }
        let Some(impl_did) = self.tcx.impl_of_assoc(impl_method_did) else {
            return Err(format!("{context}: resolved method lacks parent impl"));
        };
        if self.tcx.associated_item(impl_method_did).trait_item_def_id() != Some(callee_did)
            || self.tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != peq_trait
            || self.tcx.intrinsic(impl_method_did).is_some()
        {
            return Err(format!("{context}: resolved method does not implement PartialEq"));
        }
        crate::extract::codegen_attrs_for_def(self.tcx, impl_method_did, false)?;
        let inner_args = crate::extract::calls::verify_sysroot_ref_forwarding_shape(
            self.tcx,
            self.typing_env,
            impl_method_did,
            impl_args,
            callee_did,
            &context,
        )?;
        if inner_args.first().and_then(|a| a.as_type()) != Some(pointee)
            || inner_args.get(1).and_then(|a| a.as_type()) != Some(pointee)
        {
            return Err(format!("{context}: forwarded to unexpected arguments {inner_args:?}"));
        }
        let inst = match ty::Instance::try_resolve(self.tcx, self.typing_env, callee_did, inner_args)
        {
            Ok(Some(inst)) => inst,
            _ => return Err(format!("{context}: forwarded call does not resolve")),
        };
        let ty::InstanceKind::Item(resolved) = inst.def else {
            return Err(format!("{context}: forwarded call is not an item"));
        };
        if is_ne && resolved == callee_did {
            let eq_did = self
                .tcx
                .associated_item_def_ids(peq_trait)
                .iter()
                .copied()
                .find(|did| self.tcx.item_name(*did) == rustc_span::sym::eq)
                .filter(|did| {
                    core_def_path(self.tcx, *did).as_deref() == Some("core::cmp::PartialEq::eq")
                })
                .ok_or("core::cmp::PartialEq::eq is missing")?;
            let eq_inst =
                match ty::Instance::try_resolve(self.tcx, self.typing_env, eq_did, inner_args) {
                    Ok(Some(i)) => i,
                    _ => return Err(format!("{context}: PartialEq::eq does not resolve")),
                };
            let ty::InstanceKind::Item(eq_impl) = eq_inst.def else {
                return Err(format!("{context}: PartialEq::eq is not an item"));
            };
            if !eq_impl.is_local() {
                return Err(format!("{context}: PartialEq::eq is not crate-local"));
            }
            return Ok(Some((
                FamilyCallVia::RefPartialEq { negate: true },
                eq_impl,
                eq_inst.args,
            )));
        }
        if !resolved.is_local() {
            return Err(format!("{context}: forwarded call is not crate-local"));
        }
        Ok(Some((FamilyCallVia::RefPartialEq { negate: false }, resolved, inst.args)))
    }

    fn resolve_family_default_partial_eq_ne(
        &mut self,
        core_path: &str,
        callee_did: DefId,
        fn_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<Option<(DefId, ty::GenericArgsRef<'tcx>)>, String> {
        if core_path != "core::cmp::PartialEq::ne" || fn_args.len() != 2 {
            return Ok(None);
        }
        let (Some(a0), Some(a1)) = (fn_args[0].as_type(), fn_args[1].as_type()) else {
            return Ok(None);
        };
        let self_raw = self.normalize_ty(a0)?;
        let rhs_raw = self.normalize_ty(a1)?;
        let ty::Adt(adt, _) = *self_raw.kind() else {
            return Ok(None);
        };
        if !adt.did().is_local() {
            return Ok(None);
        }
        if self_raw != rhs_raw || adt.variants().is_empty() {
            return Err(format!(
                "family PartialEq::ne between `{self_raw:?}` and `{rhs_raw:?}` is unsupported"
            ));
        }
        let norm_args = self.tcx.mk_args(&[self_raw.into(), rhs_raw.into()]);
        if !matches!(
            ty::Instance::try_resolve(self.tcx, self.typing_env, callee_did, norm_args),
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. }))
                if resolved == callee_did
        ) {
            return Ok(None);
        }
        let eq_did = self
            .tcx
            .associated_item_def_ids(self.tcx.parent(callee_did))
            .iter()
            .copied()
            .find(|did| self.tcx.item_name(*did) == rustc_span::sym::eq)
            .filter(|did| {
                core_def_path(self.tcx, *did).as_deref() == Some("core::cmp::PartialEq::eq")
            })
            .ok_or("core::cmp::PartialEq::eq is missing")?;
        let eq_inst = match ty::Instance::try_resolve(self.tcx, self.typing_env, eq_did, norm_args)
        {
            Ok(Some(i)) => i,
            _ => {
                return Err(format!(
                    "family PartialEq::eq on `{self_raw:?}` does not resolve to an item"
                ));
            }
        };
        let ty::InstanceKind::Item(eq_impl) = eq_inst.def else {
            return Err(format!("family PartialEq::eq on `{self_raw:?}` is not an item"));
        };
        if !eq_impl.is_local() {
            return Err(format!(
                "family PartialEq::eq on `{self_raw:?}` is not a crate-local function"
            ));
        }
        Ok(Some((eq_impl, eq_inst.args)))
    }

    fn resolve_family_option_clone(
        &mut self,
        core_path: &str,
        callee_did: DefId,
        fn_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<Option<(FamilyCallVia, DefId, ty::GenericArgsRef<'tcx>)>, String> {
        if core_path != "core::clone::Clone::clone" || fn_args.len() != 1 {
            return Ok(None);
        }
        let Some(core_crate) = crate::mir_shared::sysroot_core_crate(self.tcx) else {
            return Ok(None);
        };
        let Some(clone_trait) = self.tcx.lang_items().get(rustc_hir::LangItem::Clone) else {
            return Ok(None);
        };
        if clone_trait.is_local()
            || clone_trait.krate != core_crate
            || self.tcx.parent(callee_did) != clone_trait
        {
            return Ok(None);
        }
        let Some(a0) = fn_args[0].as_type() else {
            return Ok(None);
        };
        let self_raw = self.normalize_ty(a0)?;
        let ty::Adt(opt_adt, opt_args) = *self_raw.kind() else {
            return Ok(None);
        };
        if self.tcx.lang_items().option_type() != Some(opt_adt.did()) || opt_args.len() != 1 {
            return Ok(None);
        }
        let Some(inner_arg) = opt_args[0].as_type() else {
            return Ok(None);
        };
        let inner_raw = self.normalize_ty(inner_arg)?;
        let ty::Adt(inner_adt, _) = *inner_raw.kind() else {
            return Ok(None);
        };
        if !inner_adt.did().is_local() || inner_adt.variants().is_empty() {
            return Ok(None);
        }
        let context = format!("family `Option<{inner_raw:?}>::clone`");
        let norm_fn_args = self.tcx.mk_args(&[self_raw.into()]);
        let impl_method_did =
            match ty::Instance::try_resolve(self.tcx, self.typing_env, callee_did, norm_fn_args) {
                Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), .. })) => d,
                _ => return Err(format!("{context} does not resolve to an item")),
            };
        if impl_method_did.is_local() || impl_method_did.krate != core_crate {
            return Err(format!("{context} does not resolve to sysroot core"));
        }
        let Some(impl_did) = self.tcx.impl_of_assoc(impl_method_did) else {
            return Err(format!("{context}: resolved method lacks parent impl"));
        };
        if self.tcx.associated_item(impl_method_did).trait_item_def_id() != Some(callee_did)
            || self.tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != clone_trait
            || self.tcx.intrinsic(impl_method_did).is_some()
        {
            return Err(format!("{context}: resolved method does not implement Clone"));
        }
        crate::extract::codegen_attrs_for_def(self.tcx, impl_method_did, false)?;
        let opt_ty = self.lower_nested_ty(self_raw)?;
        let inner = self.lower_nested_ty(inner_raw)?;
        if !is_family_adt_option_of(&opt_ty, &inner) {
            return Ok(None);
        }
        let inner_fn_args = self.tcx.mk_args(&[inner_raw.into()]);
        let inner_inst =
            match ty::Instance::try_resolve(self.tcx, self.typing_env, callee_did, inner_fn_args) {
                Ok(Some(i)) => i,
                _ => return Err(format!("{context}: `{inner_raw:?}::clone` does not resolve")),
            };
        let ty::InstanceKind::Item(inner_impl) = inner_inst.def else {
            return Err(format!("{context}: `{inner_raw:?}::clone` is not an item"));
        };
        if !inner_impl.is_local() {
            return Err(format!("{context}: `{inner_raw:?}::clone` is not crate-local"));
        }
        Ok(Some((FamilyCallVia::OptionClone { opt_ty, inner }, inner_impl, inner_inst.args)))
    }

    fn resolve_family_option_partial_eq(
        &mut self,
        core_path: &str,
        callee_did: DefId,
        fn_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<Option<(FamilyCallVia, DefId, ty::GenericArgsRef<'tcx>)>, String> {
        let is_ne = match core_path {
            "core::cmp::PartialEq::eq" => false,
            "core::cmp::PartialEq::ne" => true,
            _ => return Ok(None),
        };
        let Some(core_crate) = crate::mir_shared::sysroot_core_crate(self.tcx) else {
            return Ok(None);
        };
        let Some(peq_trait) = self.tcx.lang_items().get(rustc_hir::LangItem::PartialEq) else {
            return Ok(None);
        };
        if peq_trait.is_local()
            || peq_trait.krate != core_crate
            || self.tcx.parent(callee_did) != peq_trait
            || fn_args.len() != 2
        {
            return Ok(None);
        }
        let (Some(a0), Some(a1)) = (fn_args[0].as_type(), fn_args[1].as_type()) else {
            return Ok(None);
        };
        let self_raw = self.normalize_ty(a0)?;
        let rhs_raw = self.normalize_ty(a1)?;
        if self_raw != rhs_raw {
            return Ok(None);
        }
        let ty::Adt(opt_adt, opt_args) = *self_raw.kind() else {
            return Ok(None);
        };
        if self.tcx.lang_items().option_type() != Some(opt_adt.did()) || opt_args.len() != 1 {
            return Ok(None);
        }
        let Some(inner_arg) = opt_args[0].as_type() else {
            return Ok(None);
        };
        let inner_raw = self.normalize_ty(inner_arg)?;
        let ty::Adt(inner_adt, _) = *inner_raw.kind() else {
            return Ok(None);
        };
        if !inner_adt.did().is_local() || inner_adt.variants().is_empty() {
            return Ok(None);
        }
        let context = format!(
            "family `Option<{inner_raw:?}>::{}`",
            if is_ne { "ne" } else { "eq" }
        );
        let norm_fn_args = self.tcx.mk_args(&[self_raw.into(), rhs_raw.into()]);
        let resolved_opt =
            match ty::Instance::try_resolve(self.tcx, self.typing_env, callee_did, norm_fn_args) {
                Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), .. })) => d,
                _ => return Err(format!("{context} does not resolve to an item")),
            };
        if resolved_opt.is_local() || resolved_opt.krate != core_crate {
            return Err(format!("{context} does not resolve to sysroot core"));
        }
        if !(is_ne && resolved_opt == callee_did) {
            let Some(impl_did) = self.tcx.impl_of_assoc(resolved_opt) else {
                return Err(format!("{context}: resolved method lacks parent impl"));
            };
            if self.tcx.associated_item(resolved_opt).trait_item_def_id() != Some(callee_did)
                || self.tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != peq_trait
                || self.tcx.intrinsic(resolved_opt).is_some()
            {
                return Err(format!("{context}: resolved method does not implement PartialEq"));
            }
            crate::extract::codegen_attrs_for_def(self.tcx, resolved_opt, false)?;
        }
        let opt_ty = self.lower_nested_ty(self_raw)?;
        let inner = self.lower_nested_ty(inner_raw)?;
        if !is_family_adt_option_of(&opt_ty, &inner) {
            return Ok(None);
        }
        let eq_did = if is_ne {
            self.tcx
                .associated_item_def_ids(peq_trait)
                .iter()
                .copied()
                .find(|did| self.tcx.item_name(*did) == rustc_span::sym::eq)
                .filter(|did| {
                    core_def_path(self.tcx, *did).as_deref() == Some("core::cmp::PartialEq::eq")
                })
                .ok_or("core::cmp::PartialEq::eq is missing")?
        } else {
            callee_did
        };
        let inner_fn_args = self.tcx.mk_args(&[inner_raw.into(), inner_raw.into()]);
        let inner_inst =
            match ty::Instance::try_resolve(self.tcx, self.typing_env, eq_did, inner_fn_args) {
                Ok(Some(i)) => i,
                _ => return Err(format!("{context}: `{inner_raw:?}::eq` does not resolve")),
            };
        let ty::InstanceKind::Item(inner_impl) = inner_inst.def else {
            return Err(format!("{context}: `{inner_raw:?}::eq` is not an item"));
        };
        if !inner_impl.is_local() {
            return Err(format!("{context}: `{inner_raw:?}::eq` is not crate-local"));
        }
        Ok(Some((
            FamilyCallVia::OptionPartialEq { opt_ty, inner, negate: is_ne },
            inner_impl,
            inner_inst.args,
        )))
    }

    fn lower_core_call(
        &mut self,
        callee_did: DefId,
        path: &str,
        fn_args: ty::GenericArgsRef<'tcx>,
    ) -> Result<FamilyCoreCallOp, String> {
        let arg_ty = |i: usize| -> Result<ty::Ty<'tcx>, String> {
            fn_args
                .get(i)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument {i} in `{path}`"))
        };
        if let Some((ity, method)) = crate::extract::calls::parse_core_num_impl_method(path) {
            return match method {
                "checked_add" => Ok(FamilyCoreCallOp::NumCheckedAdd(ity)),
                "checked_sub" => Ok(FamilyCoreCallOp::NumCheckedSub(ity)),
                "checked_mul" => Ok(FamilyCoreCallOp::NumCheckedMul(ity)),
                _ => Err(format!("unsupported sysroot call `{path}` in family capture")),
            };
        }
        // Authenticated `core::fmt::Debug` / `Formatter` / `Debug*` builder calls.
        if let Some(core_crate) = crate::mir_shared::sysroot_core_crate(self.tcx)
            && !callee_did.is_local()
            && callee_did.krate == core_crate
            && let Some(assoc) = self.tcx.opt_associated_item(callee_did)
            && assoc.is_fn()
        {
            let method_sym = assoc.name();
            let method_name = method_sym.as_str();
            let is_debug_fmt = method_name == "fmt"
                && (self
                    .tcx
                    .trait_of_assoc(callee_did)
                    .and_then(|td| core_def_path(self.tcx, td))
                    .as_deref()
                    == Some("core::fmt::Debug")
                    || self
                        .tcx
                        .impl_of_assoc(callee_did)
                        .and_then(|id| self.tcx.impl_opt_trait_ref(id))
                        .and_then(|tr| core_def_path(self.tcx, tr.skip_binder().def_id))
                        .as_deref()
                        == Some("core::fmt::Debug"));
            if is_debug_fmt {
                return Ok(FamilyCoreCallOp::FmtDebugCall);
            }
            if let Some(impl_did) = self.tcx.impl_of_assoc(callee_did)
                && self.tcx.impl_opt_trait_ref(impl_did).is_none()
                && let ty::Adt(self_adt, _) = *self.tcx.type_of(impl_did).skip_binder().kind()
            {
                let self_path = core_def_path(self.tcx, self_adt.did());
                if self_path.as_deref() == Some("core::fmt::Formatter") {
                    match method_name {
                        "write_str" => return Ok(FamilyCoreCallOp::FmtWriteStr),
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
                        | "debug_tuple_fields_finish" => {
                            return Ok(FamilyCoreCallOp::FmtDebugCall);
                        }
                        "debug_struct" | "debug_tuple" | "debug_list" | "debug_set"
                        | "debug_map" => {
                            return Ok(FamilyCoreCallOp::FmtBuilderNew);
                        }
                        _ => {}
                    }
                } else if matches!(
                    self_path.as_deref(),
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
                ) {
                    match method_name {
                        "field" | "entry" | "key" | "value" => {
                            return Ok(FamilyCoreCallOp::FmtBuilderStep);
                        }
                        "finish" | "finish_non_exhaustive" => {
                            return Ok(FamilyCoreCallOp::FmtDebugCall);
                        }
                        _ => {}
                    }
                }
            }
        }
        match path {
            "core::option::Option::<T>::is_some" => {
                let inner = self.lower_nested_ty(self.normalize_ty(arg_ty(0)?)?)?;
                Ok(FamilyCoreCallOp::OptionIsSome { inner })
            }
            "core::option::Option::<T>::is_none" => {
                let inner = self.lower_nested_ty(self.normalize_ty(arg_ty(0)?)?)?;
                Ok(FamilyCoreCallOp::OptionIsNone { inner })
            }
            "core::option::Option::<T>::ok_or" => {
                let ok_raw = self.normalize_ty(arg_ty(0)?)?;
                let err_raw = self.normalize_ty(arg_ty(1)?)?;
                Ok(FamilyCoreCallOp::OptionOkOr {
                    ok: self.lower_nested_ty(ok_raw)?,
                    err: self.lower_nested_ty(err_raw)?,
                })
            }
            "core::slice::<impl [T]>::get" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let elem = self.lower_nested_ty(raw)?;
                Ok(FamilyCoreCallOp::SliceGet { elem })
            }
            "core::cmp::min"
            | "core::cmp::max"
            | "core::cmp::Ord::min"
            | "core::cmp::Ord::max" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                if raw.has_non_region_param() {
                    return Err(format!(
                        "unsupported `{path}` on generic type `{raw:?}` in family capture"
                    ));
                }
                let closed = extract_closed_ty(self.tcx, raw)?;
                match &closed {
                    ir::Ty::Int(ity) => Ok(if path.ends_with("::min") {
                        FamilyCoreCallOp::CmpMin(*ity)
                    } else {
                        FamilyCoreCallOp::CmpMax(*ity)
                    }),
                    ir::Ty::Struct(sty)
                        if matches!(sty.fields(), [ir::Ty::Int(_)])
                            && self
                                .tcx
                                .get_diagnostic_item(rustc_span::sym::Ord)
                                .and_then(|ord_trait| {
                                    self.tcx
                                        .associated_items(ord_trait)
                                        .in_definition_order()
                                        .find(|it| it.name().as_str() == "cmp")
                                        .map(|it| it.def_id)
                                })
                                .and_then(|cmp_did| {
                                    ty::Instance::try_resolve(
                                        self.tcx,
                                        TypingEnv::fully_monomorphized(),
                                        cmp_did,
                                        self.tcx.mk_args(&[raw.into()]),
                                    )
                                    .ok()
                                    .flatten()
                                })
                                .and_then(|inst| self.tcx.impl_of_assoc(inst.def_id()))
                                .is_some_and(|impl_did| {
                                    self.tcx.is_automatically_derived(impl_did)
                                }) =>
                    {
                        let ir::Ty::Int(ity) = sty.fields()[0] else { unreachable!() };
                        Ok(if path.ends_with("::min") {
                            FamilyCoreCallOp::CmpMin(ity)
                        } else {
                            FamilyCoreCallOp::CmpMax(ity)
                        })
                    }
                    other => Err(format!(
                        "unsupported `{path}` integer type `{other:?}` in family capture"
                    )),
                }
            }
            p if p == "core::convert::From::from"
                || p == "core::convert::Into::into"
                || p == "core::convert::<impl core::convert::From<T> for T>::from"
                || p == "core::convert::<impl core::convert::Into<U> for T>::into"
                || p == "<T as core::convert::Into<U>>::into"
                || p.starts_with("core::convert::num::<impl core::convert::From<") =>
            {
                if fn_args.has_non_region_param() {
                    return Err(format!(
                        "unsupported `{path}` with generic parameters in family capture"
                    ));
                }
                let resolved_path = if self.tcx.trait_of_assoc(callee_did).is_some() {
                    let Ok(Some(inst)) = ty::Instance::try_resolve(
                        self.tcx,
                        TypingEnv::fully_monomorphized(),
                        callee_did,
                        fn_args,
                    ) else {
                        return Err(format!("unresolvable `{path}` in family capture"));
                    };
                    core_or_alloc_def_path(self.tcx, inst.def_id())
                        .ok_or_else(|| format!("non-core `{path}` impl in family capture"))?
                } else {
                    path.to_owned()
                };
                if !(resolved_path.starts_with("core::convert::num::<impl core::convert::From<")
                    || resolved_path == "core::convert::<impl core::convert::From<T> for T>::from"
                    || resolved_path == "core::convert::<impl core::convert::Into<U> for T>::into"
                    || resolved_path == "<T as core::convert::Into<U>>::into")
                {
                    return Err(format!(
                        "unsupported `{path}` resolved to `{resolved_path}` in family capture"
                    ));
                }
                let sig = self.tcx.instantiate_bound_regions_with_erased(
                    self.tcx.normalize_erasing_regions(
                        TypingEnv::fully_monomorphized(),
                        self.tcx.fn_sig(callee_did).instantiate(self.tcx, fn_args),
                    ),
                );
                let [src_raw] = sig.inputs() else {
                    return Err(format!("unexpected arity in `{path}`"));
                };
                let src_ir = extract_closed_ty(self.tcx, *src_raw)?;
                let dst_ir = extract_closed_ty(self.tcx, sig.output())?;
                match (src_ir, dst_ir) {
                    (ir::Ty::Int(src), ir::Ty::Int(dst)) => {
                        Ok(FamilyCoreCallOp::IntFromInt { src, dst })
                    }
                    (ir::Ty::Bool, ir::Ty::Int(dst)) => Ok(FamilyCoreCallOp::IntFromBool { dst }),
                    (src, dst) => {
                        Err(format!("unsupported `{path}` ({src:?} -> {dst:?}) in family capture"))
                    }
                }
            }
            // Never fold `core::mem::size_of::<T>()`; keep `MemSizeOf`.
            "core::mem::size_of" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let fty = self.lower_ty(raw)?;
                if !raw.has_non_region_param() {
                    let closed = extract_closed_ty(self.tcx, raw)?;
                    if !closed.is_sized() || !closed.is_supported_v2_local() {
                        return Err(format!("unsupported core::mem::size_of type {closed:?}"));
                    }
                    let (size, align_log2) = closed
                        .v2_layout()
                        .ok_or_else(|| format!("closed size_of::<{raw:?}> lacks v2 layout"))?;
                    if size > isize::MAX as usize {
                        return Err(format!(
                            "closed size_of::<{raw:?}> size {size} exceeds isize::MAX"
                        ));
                    }
                    let layout = self
                        .tcx
                        .layout_of(TypingEnv::fully_monomorphized().as_query_input(raw))
                        .map_err(|err| format!("failed to compute layout for `{raw:?}`: {err}"))?;
                    if layout.size.bytes() != size as u64
                        || layout.align.abi.bytes().trailing_zeros() != align_log2
                    {
                        return Err(format!(
                            "closed size_of::<{raw:?}> model layout disagrees with rustc"
                        ));
                    }
                } else {
                    check_open_size_of_family_ty(&fty)?;
                    self.ensure_reconstructible_ty(&fty)?;
                    if !self.size_of_tys.contains(&fty) {
                        self.size_of_tys.push(fty.clone());
                    }
                }
                Ok(FamilyCoreCallOp::MemSizeOf(fty))
            }
            "core::mem::zeroed" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                if is_nonnull_ptr_ty(self.tcx, raw) {
                    return Err(format!("unsupported `{path}` type `{raw:?}`: null NonNull"));
                }
                let fty = self.lower_nested_ty(raw)?;
                if !raw.has_non_region_param() {
                    let closed = extract_closed_nested_ty(self.tcx, raw)?;
                    if !closed.is_sized()
                        || !closed.is_supported_v2_local()
                        || closed.has_heap_handle_v2()
                        || closed.has_overflow_pair_v2()
                    {
                        return Err(format!("unsupported core::mem::zeroed type {closed:?}"));
                    }
                    let (size, _) = closed
                        .v2_layout()
                        .ok_or_else(|| format!("closed zeroed::<{raw:?}> lacks v2 layout"))?;
                    if size > isize::MAX as usize {
                        return Err(format!(
                            "closed zeroed::<{raw:?}> size {size} exceeds isize::MAX"
                        ));
                    }
                    let layout = self
                        .tcx
                        .layout_of(TypingEnv::fully_monomorphized().as_query_input(raw))
                        .map_err(|err| format!("failed to compute layout for `{raw:?}`: {err}"))?;
                    if layout.is_unsized() || layout.size.bytes() != size as u64 {
                        return Err(format!(
                            "closed zeroed::<{raw:?}> model layout disagrees with rustc"
                        ));
                    }
                } else {
                    check_open_mem_zeroed_family_ty(&fty)?;
                    self.ensure_reconstructible_ty(&fty)?;
                    if !self.mem_zeroed_tys.contains(&fty) {
                        self.mem_zeroed_tys.push(fty.clone());
                    }
                }
                Ok(FamilyCoreCallOp::MemZeroed(fty))
            }
            "core::mem::size_of_val" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let fty = self.lower_nested_ty(raw)?;
                if !raw.has_non_region_param() {
                    let pt_ir = extract_closed_nested_ty(self.tcx, raw)?;
                    validate_closed_size_of_val_pointee(
                        self.tcx,
                        TypingEnv::fully_monomorphized(),
                        raw,
                        &pt_ir,
                    )?;
                } else {
                    check_open_size_of_val_family_ty(&fty)?;
                    self.ensure_reconstructible_ty(&fty)?;
                    if !self.size_of_val_tys.contains(&fty) {
                        self.size_of_val_tys.push(fty.clone());
                    }
                }
                Ok(FamilyCoreCallOp::MemSizeOfVal(fty))
            }
            "core::mem::replace" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let fty = self.lower_nested_ty(raw)?;
                if !raw.has_non_region_param() {
                    let closed = extract_closed_nested_ty(self.tcx, raw)?;
                    if !closed.is_sized_no_ref() && !closed.is_owned_data() {
                        return Err(format!(
                            "unsupported core::mem::replace type {closed:?}: requires \
                             isSizedNoRefV2Ty or isOwnedDataTyV2"
                        ));
                    }
                } else {
                    check_owned_data_family_ty(&fty, "core::mem::replace")?;
                    if !self.mem_replace_tys.contains(&fty) {
                        self.mem_replace_tys.push(fty.clone());
                    }
                }
                Ok(FamilyCoreCallOp::MemReplace(fty))
            }
            "core::ptr::const_ptr::<impl *const T>::add" => Ok(FamilyCoreCallOp::PtrAdd {
                mutability: ir::Mutability::Shared,
                pointee: self.lower_nested_ty(arg_ty(0)?)?,
            }),
            "core::ptr::mut_ptr::<impl *mut T>::add" => Ok(FamilyCoreCallOp::PtrAdd {
                mutability: ir::Mutability::Mut,
                pointee: self.lower_nested_ty(arg_ty(0)?)?,
            }),
            "core::ptr::const_ptr::<impl *const T>::cast"
            | "core::ptr::mut_ptr::<impl *mut T>::cast"
            | "core::ptr::non_null::NonNull::<T>::cast"
            | "core::ptr::non_null::NonNull::<T>::as_ptr" => {
                let mutability = if path.contains("const_ptr") {
                    ir::Mutability::Shared
                } else {
                    ir::Mutability::Mut
                };
                let is_as_ptr = path.ends_with("::as_ptr");
                let src_raw = self.normalize_ty(arg_ty(0)?)?;
                let dst_raw = if is_as_ptr {
                    src_raw
                } else {
                    self.normalize_ty(arg_ty(1)?)?
                };
                if !src_raw.has_non_region_param() {
                    let closed = extract_closed_nested_ty(self.tcx, src_raw)?;
                    if !closed.is_sized()
                        && !matches!(closed, ir::Ty::Slice { .. } | ir::Ty::Str)
                    {
                        return Err(format!("unsupported `{path}` source pointee {closed:?}"));
                    }
                } else {
                    let src_fty = self.lower_nested_ty(src_raw)?;
                    if matches!(src_fty, FamilyTy::Param(_))
                        && !self.ptr_cast_src_tys.contains(&src_fty)
                    {
                        self.ptr_cast_src_tys.push(src_fty);
                    }
                }
                if !dst_raw.has_non_region_param() {
                    let closed = extract_closed_nested_ty(self.tcx, dst_raw)?;
                    let dst_ok = closed.is_sized()
                        || (is_as_ptr
                            && match &closed {
                                ir::Ty::Str => true,
                                ir::Ty::Slice { elem } => elem.is_sized(),
                                _ => false,
                            });
                    if !dst_ok {
                        return Err(format!("unsupported unsized `{path}` target {closed:?}"));
                    }
                } else {
                    let dst_fty = self.lower_nested_ty(dst_raw)?;
                    if !is_as_ptr && matches!(dst_fty, FamilyTy::Slice(_)) {
                        return Err(format!("unsupported unsized `{path}` target {dst_fty:?}"));
                    }
                    if !is_as_ptr
                        && matches!(dst_fty, FamilyTy::Param(_))
                        && !self.ptr_cast_dst_tys.contains(&dst_fty)
                    {
                        self.ptr_cast_dst_tys.push(dst_fty);
                    }
                }
                Ok(FamilyCoreCallOp::PtrCast { mutability })
            }
            "core::ptr::const_ptr::<impl *const T>::is_null"
            | "core::ptr::mut_ptr::<impl *mut T>::is_null" => {
                let mutability = if path.contains("mut_ptr") {
                    ir::Mutability::Mut
                } else {
                    ir::Mutability::Shared
                };
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let pointee = self.lower_raw_ptr_pointee_ty(raw, path)?;
                Ok(FamilyCoreCallOp::PtrIsNull { mutability, pointee })
            }
            "core::ptr::non_null::NonNull::<T>::new_unchecked" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let pointee = self.lower_raw_ptr_pointee_ty(raw, path)?;
                Ok(FamilyCoreCallOp::NonNullNewUnchecked(pointee))
            }
            "core::ptr::const_ptr::<impl *const T>::is_aligned"
            | "core::ptr::mut_ptr::<impl *mut T>::is_aligned" => {
                let mutability = if path.contains("mut_ptr") {
                    ir::Mutability::Mut
                } else {
                    ir::Mutability::Shared
                };
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let pointee = self.lower_pointee_layout_ty(raw, path)?;
                Ok(FamilyCoreCallOp::PtrIsAligned { mutability, pointee })
            }
            "core::ptr::read_unaligned"
            | "core::ptr::const_ptr::<impl *const T>::read_unaligned"
            | "core::ptr::mut_ptr::<impl *mut T>::read_unaligned" => {
                let mutability = if path.contains("mut_ptr") {
                    ir::Mutability::Mut
                } else {
                    ir::Mutability::Shared
                };
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let ty = self.lower_pointee_layout_ty(raw, path)?;
                Ok(FamilyCoreCallOp::PtrReadUnaligned { mutability, ty })
            }
            "core::ptr::write_unaligned" | "core::ptr::mut_ptr::<impl *mut T>::write_unaligned" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let ty = self.lower_pointee_layout_ty(raw, path)?;
                Ok(FamilyCoreCallOp::PtrWriteUnaligned { ty })
            }
            "core::ptr::copy_nonoverlapping"
            | "core::ptr::const_ptr::<impl *const T>::copy_to_nonoverlapping"
            | "core::ptr::mut_ptr::<impl *mut T>::copy_to_nonoverlapping" => {
                let src_mutability = if path.contains("mut_ptr") {
                    ir::Mutability::Mut
                } else {
                    ir::Mutability::Shared
                };
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let elem = self.lower_pointee_layout_ty(raw, path)?;
                Ok(FamilyCoreCallOp::PtrCopyNonoverlapping { src_mutability, elem })
            }
            "core::ptr::mut_ptr::<impl *mut T>::copy_from_nonoverlapping" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let elem = self.lower_pointee_layout_ty(raw, path)?;
                Ok(FamilyCoreCallOp::PtrCopyFromNonoverlapping { elem })
            }
            "core::slice::<impl [T]>::len"
            | "core::ptr::const_ptr::<impl *const [T]>::len"
            | "core::ptr::mut_ptr::<impl *mut [T]>::len" => {
                let _ = self.lower_nested_ty(arg_ty(0)?)?;
                Ok(FamilyCoreCallOp::SliceLen)
            }
            "core::slice::<impl [T]>::is_empty" => {
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let fty = self.lower_nested_ty(raw)?;
                if !raw.has_non_region_param() {
                    let closed = extract_closed_nested_ty(self.tcx, raw)?;
                    if !(closed.is_sized_no_ref()
                        || closed.is_owned_data()
                        || closed.is_shared_ref_struct_or_enum())
                    {
                        return Err(format!(
                            "unsupported core::slice::is_empty element type {closed:?}: requires \
                             isSizedNoRefV2Ty"
                        ));
                    }
                } else if matches!(fty, FamilyTy::Param(_)) {
                    if !self.slice_is_empty_elems.contains(&fty) {
                        self.slice_is_empty_elems.push(fty.clone());
                    }
                } else if check_owned_data_family_ty(&fty, "core::slice::is_empty").is_err()
                    && check_shared_ref_aggregate_family_ty(&fty, "core::slice::is_empty").is_err()
                {
                    return Err(format!(
                        "unsupported open core::slice::is_empty element type {fty:?}: \
                         requires isSizedNoRefV2Ty"
                    ));
                }
                Ok(FamilyCoreCallOp::SliceIsEmpty(fty))
            }
            "core::slice::<impl [T]>::split_at" | "core::slice::<impl [T]>::split_at_mut" => {
                let mutability = if path.ends_with("_mut") {
                    ir::Mutability::Mut
                } else {
                    ir::Mutability::Shared
                };
                let raw = self.normalize_ty(arg_ty(0)?)?;
                let fty = self.lower_nested_ty(raw)?;
                if !raw.has_non_region_param() {
                    let closed = extract_closed_nested_ty(self.tcx, raw)?;
                    if !closed.is_sized_no_ref() {
                        return Err(format!(
                            "unsupported `{path}` element type {closed:?}: requires \
                             isSizedNoRefV2Ty"
                        ));
                    }
                } else {
                    if !matches!(fty, FamilyTy::Param(_)) {
                        return Err(format!(
                            "unsupported open `{path}` element type {fty:?}: requires \
                             isSizedNoRefV2Ty"
                        ));
                    }
                    if !self.slice_split_at_elems.contains(&fty) {
                        self.slice_split_at_elems.push(fty.clone());
                    }
                }
                Ok(FamilyCoreCallOp::SliceSplitAt { mutability, elem: fty })
            }
            "core::f32::<impl f32>::abs" => {
                Ok(FamilyCoreCallOp::FloatAbs { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::abs" => {
                Ok(FamilyCoreCallOp::FloatAbs { width: ir::FloatWidth::F64 })
            }
            "core::f32::<impl f32>::to_bits" => {
                Ok(FamilyCoreCallOp::FloatToBits { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::to_bits" => {
                Ok(FamilyCoreCallOp::FloatToBits { width: ir::FloatWidth::F64 })
            }
            "core::f32::<impl f32>::from_bits" => {
                Ok(FamilyCoreCallOp::FloatFromBits { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::from_bits" => {
                Ok(FamilyCoreCallOp::FloatFromBits { width: ir::FloatWidth::F64 })
            }
            "core::f32::<impl f32>::min" => {
                Ok(FamilyCoreCallOp::FloatMin { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::min" => {
                Ok(FamilyCoreCallOp::FloatMin { width: ir::FloatWidth::F64 })
            }
            "core::f32::<impl f32>::max" => {
                Ok(FamilyCoreCallOp::FloatMax { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::max" => {
                Ok(FamilyCoreCallOp::FloatMax { width: ir::FloatWidth::F64 })
            }
            "core::f32::<impl f32>::clamp" => {
                Ok(FamilyCoreCallOp::FloatClamp { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::clamp" => {
                Ok(FamilyCoreCallOp::FloatClamp { width: ir::FloatWidth::F64 })
            }
            "core::f32::<impl f32>::next_down" => {
                Ok(FamilyCoreCallOp::FloatNextDown { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::next_down" => {
                Ok(FamilyCoreCallOp::FloatNextDown { width: ir::FloatWidth::F64 })
            }
            "core::f32::<impl f32>::next_up" => {
                Ok(FamilyCoreCallOp::FloatNextUp { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::next_up" => {
                Ok(FamilyCoreCallOp::FloatNextUp { width: ir::FloatWidth::F64 })
            }
            "core::f32::<impl f32>::copysign" => {
                Ok(FamilyCoreCallOp::FloatCopysign { width: ir::FloatWidth::F32 })
            }
            "core::f64::<impl f64>::copysign" => {
                Ok(FamilyCoreCallOp::FloatCopysign { width: ir::FloatWidth::F64 })
            }
            "core::result::Result::<T, E>::is_ok" | "core::result::Result::<T, E>::is_err" => {
                let ok_raw = self.normalize_ty(arg_ty(0)?)?;
                let err_raw = self.normalize_ty(arg_ty(1)?)?;
                let ok_ty = self.lower_nested_ty(ok_raw)?;
                let err_ty = self.lower_nested_ty(err_raw)?;
                if path.ends_with("is_ok") {
                    Ok(FamilyCoreCallOp::ResultIsOk { ok_ty, err_ty })
                } else {
                    Ok(FamilyCoreCallOp::ResultIsErr { ok_ty, err_ty })
                }
            }
            "<core::result::Result<T, E> as core::ops::try_trait::Try>::branch" => {
                let ok_raw = self.normalize_ty(arg_ty(0)?)?;
                let err_raw = self.normalize_ty(arg_ty(1)?)?;
                Ok(FamilyCoreCallOp::TryBranchResult {
                    ok: self.lower_nested_ty(ok_raw)?,
                    err: self.lower_nested_ty(err_raw)?,
                })
            }
            "core::ops::try_trait::Try::branch" => {
                let self_raw = self.normalize_ty(arg_ty(0)?)?;
                if matches!(self_raw.kind(), ty::Param(_)) {
                    return Err(format!(
                        "trait-method call `{path}` on generic parameter `{self_raw:?}` is \
                         unsupported in family capture"
                    ));
                }
                if let ty::Adt(adt, adt_args) = self_raw.kind()
                    && adt_args.len() == 2
                    && core_or_alloc_def_path(self.tcx, adt.did()).as_deref()
                        == Some("core::result::Result")
                {
                    let ok_raw = self.normalize_ty(adt_args.type_at(0))?;
                    let err_raw = self.normalize_ty(adt_args.type_at(1))?;
                    Ok(FamilyCoreCallOp::TryBranchResult {
                        ok: self.lower_nested_ty(ok_raw)?,
                        err: self.lower_nested_ty(err_raw)?,
                    })
                } else {
                    Err(format!(
                        "unsupported `{path}` receiver `{self_raw:?}` in family capture"
                    ))
                }
            }
            "<core::result::Result<T, F> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, E>>>::from_residual" => {
                let ok_raw = self.normalize_ty(arg_ty(0)?)?;
                let err_raw = self.normalize_ty(arg_ty(1)?)?;
                let out_err_raw = self.normalize_ty(arg_ty(2)?)?;
                if err_raw != out_err_raw {
                    return Err(format!(
                        "`?` converting `{err_raw:?}` into `{out_err_raw:?}` with `From` is \
                         unsupported in family capture"
                    ));
                }
                Ok(FamilyCoreCallOp::FromResidualResult {
                    ok: self.lower_nested_ty(ok_raw)?,
                    err: self.lower_nested_ty(err_raw)?,
                })
            }
            "core::ops::try_trait::FromResidual::from_residual" => {
                let self_raw = self.normalize_ty(arg_ty(0)?)?;
                let res_raw = self.normalize_ty(arg_ty(1)?)?;
                if matches!(self_raw.kind(), ty::Param(_)) {
                    return Err(format!(
                        "trait-method call `{path}` on generic parameter `{self_raw:?}` is \
                         unsupported in family capture"
                    ));
                }
                if let (ty::Adt(self_adt, self_args), ty::Adt(res_adt, res_args)) =
                    (self_raw.kind(), res_raw.kind())
                    && self_args.len() == 2
                    && res_args.len() == 2
                    && core_or_alloc_def_path(self.tcx, self_adt.did()).as_deref()
                        == Some("core::result::Result")
                    && core_or_alloc_def_path(self.tcx, res_adt.did()).as_deref()
                        == Some("core::result::Result")
                    && matches!(res_args.type_at(0).kind(), ty::Adt(inf_adt, _) if inf_adt.is_enum() && inf_adt.variants().is_empty())
                {
                    let ok_raw = self.normalize_ty(self_args.type_at(0))?;
                    let out_err_raw = self.normalize_ty(self_args.type_at(1))?;
                    let err_raw = self.normalize_ty(res_args.type_at(1))?;
                    if err_raw != out_err_raw {
                        return Err(format!(
                            "`?` converting `{err_raw:?}` into `{out_err_raw:?}` with `From` is \
                             unsupported in family capture"
                        ));
                    }
                    Ok(FamilyCoreCallOp::FromResidualResult {
                        ok: self.lower_nested_ty(ok_raw)?,
                        err: self.lower_nested_ty(err_raw)?,
                    })
                } else {
                    Err(format!(
                        "unsupported `{path}` types (`{self_raw:?}`, `{res_raw:?}`) in family \
                         capture"
                    ))
                }
            }
            "core::marker::<impl core::clone::Clone for core::marker::PhantomData<T>>::clone" => {
                Ok(FamilyCoreCallOp::ScalarClone { ty: FamilyTy::Concrete(ir::Ty::Unit) })
            }
            "core::marker::<impl core::cmp::PartialEq for core::marker::PhantomData<T>>::eq" => {
                Ok(FamilyCoreCallOp::UnitPartialEq { is_ne: false })
            }
            "core::marker::<impl core::cmp::PartialEq for core::marker::PhantomData<T>>::ne" => {
                Ok(FamilyCoreCallOp::UnitPartialEq { is_ne: true })
            }
            "core::cmp::PartialEq::eq" | "core::cmp::PartialEq::ne" => {
                let is_ne = path.ends_with("::ne");
                let self_raw = self.normalize_ty(arg_ty(0)?)?;
                let rhs_raw = match fn_args.get(1).and_then(|a| a.as_type()) {
                    Some(t) => self.normalize_ty(t)?,
                    None => self_raw,
                };
                if matches!(self_raw.kind(), ty::Param(_))
                    || matches!(rhs_raw.kind(), ty::Param(_))
                {
                    return Err(format!(
                        "trait-method call `{path}` on generic parameter (`{self_raw:?}`, \
                         `{rhs_raw:?}`) is unsupported in family capture"
                    ));
                }
                if self_raw == rhs_raw {
                    if self_raw.is_unit()
                        || matches!(
                            self_raw.kind(),
                            ty::Adt(adt, _)
                                if crate::extract::types::is_core_phantom_data_adt(self.tcx, *adt)
                        )
                    {
                        return Ok(FamilyCoreCallOp::UnitPartialEq { is_ne });
                    }
                    if !is_ne
                        && let ty::Array(elem_raw, len_ct) = *self_raw.kind()
                    {
                        let norm_elem = self.normalize_ty(elem_raw)?;
                        let elem = self.lower_nested_ty(norm_elem)?;
                        let len = self.lower_array_len(len_ct)?;
                        if is_family_array_eq_elem_supported(&elem) {
                            return Ok(FamilyCoreCallOp::ArrayEq { elem, len });
                        }
                        if !norm_elem.has_non_region_param()
                            && crate::extract::calls::verify_structural_partial_eq_ty(
                                self.tcx,
                                TypingEnv::fully_monomorphized(),
                                norm_elem,
                            )
                            .is_ok()
                        {
                            return Ok(FamilyCoreCallOp::StructuralArrayEq { elem, len });
                        }
                    }
                    if let ty::Ref(_, inner_raw, AstMutability::Not) = *self_raw.kind() {
                        let norm_inner = self.normalize_ty(inner_raw)?;
                        if let ty::Array(elem_raw, len_ct) = *norm_inner.kind() {
                            let norm_elem = self.normalize_ty(elem_raw)?;
                            let elem = self.lower_nested_ty(norm_elem)?;
                            let len = self.lower_array_len(len_ct)?;
                            if is_family_array_eq_elem_supported(&elem)
                                || (!norm_elem.has_non_region_param()
                                    && crate::extract::calls::verify_structural_partial_eq_ty(
                                        self.tcx,
                                        TypingEnv::fully_monomorphized(),
                                        norm_elem,
                                    )
                                    .is_ok())
                            {
                                return Ok(FamilyCoreCallOp::RefValPartialEq {
                                    ty: FamilyTy::Array { elem: Box::new(elem), len },
                                    is_ne,
                                });
                            }
                        }
                    }
                }
                Err(format!(
                    "unsupported `{path}` types (`{self_raw:?}`, `{rhs_raw:?}`) in family capture"
                ))
            }
            "core::clone::Clone::clone" => {
                let self_raw = self.normalize_ty(arg_ty(0)?)?;
                if matches!(self_raw.kind(), ty::Param(_)) {
                    return Err(format!(
                        "trait-method call `{path}` on generic parameter `{self_raw:?}` is \
                         unsupported in family capture"
                    ));
                }
                if self_raw.is_unit()
                    || matches!(
                        self_raw.kind(),
                        ty::Adt(adt, _)
                            if crate::extract::types::is_core_phantom_data_adt(self.tcx, *adt)
                    )
                {
                    return Ok(FamilyCoreCallOp::ScalarClone {
                        ty: FamilyTy::Concrete(ir::Ty::Unit),
                    });
                }
                if let ty::Ref(_, pointee_raw, AstMutability::Not) = *self_raw.kind() {
                    let pt = self.lower_nested_ty(self.normalize_ty(pointee_raw)?)?;
                    return Ok(FamilyCoreCallOp::RefClone { ty: pt });
                }
                if !self_raw.has_non_region_param() {
                    let closed = extract_closed_ty(self.tcx, self_raw)?;
                    if closed.is_array_eq_elem_supported() {
                        return Ok(FamilyCoreCallOp::ScalarClone {
                            ty: FamilyTy::Concrete(closed),
                        });
                    }
                }
                Err(format!("unsupported `{path}` type `{self_raw:?}` in family capture"))
            }
            other => Err(format!("unsupported sysroot call `{other}` in family capture")),
        }
    }

    fn lower_pointee_layout_ty(
        &mut self,
        raw: ty::Ty<'tcx>,
        path: &str,
    ) -> Result<FamilyTy, String> {
        let fty = self.lower_nested_ty(raw)?;
        if !raw.has_non_region_param() {
            let closed = extract_closed_nested_ty(self.tcx, raw)?;
            validate_closed_pointee_v2_layout(
                self.tcx,
                TypingEnv::fully_monomorphized(),
                raw,
                &closed,
                path,
            )?;
        } else {
            check_open_pointee_family_ty(&fty, path)?;
            self.ensure_reconstructible_ty(&fty)?;
            if !self.pointee_layout_tys.contains(&fty) {
                self.pointee_layout_tys.push(fty.clone());
            }
        }
        Ok(fty)
    }

    fn lower_raw_ptr_pointee_ty(
        &mut self,
        raw: ty::Ty<'tcx>,
        path: &str,
    ) -> Result<FamilyTy, String> {
        let fty = self.lower_nested_ty(raw)?;
        if !raw.has_non_region_param() {
            let closed = extract_closed_nested_ty(self.tcx, raw)?;
            if !closed.is_supported_v2_pointee()
                && !matches!(&closed, ir::Ty::Slice { elem } if elem.is_sized_no_ref())
            {
                return Err(format!("unsupported `{path}` pointee type {closed:?}"));
            }
        } else {
            check_open_raw_ptr_pointee_family_ty(&fty, path)?;
            if !self.raw_ptr_pointee_tys.contains(&fty) {
                self.raw_ptr_pointee_tys.push(fty.clone());
            }
        }
        Ok(fty)
    }
}

/// Lower a crate-local generic function or method once into an open
/// [`FamilyBody`], failing closed on crate-admission violations, trait calls,
/// generic const assertions, unmapped predicates, or member-dependent lowering
/// decisions.
pub(crate) struct CapturedFamilyLower<'tcx> {
    pub(crate) body: FamilyBody,
    pub(crate) closed_local_callees: Vec<LocalDefId>,
    pub(crate) closed_instance_callees: Vec<ty::Instance<'tcx>>,
}

pub(crate) fn admit_generic_adt_decl<'tcx>(
    tcx: TyCtxt<'tcx>,
    local: LocalDefId,
) -> Result<(), String> {
    let did = local.to_def_id();
    let canon_path = canonical_def_path(tcx, did);
    if tcx.as_lang_item(did).is_some() {
        return Err(format!("lang-item generic ADT `{canon_path}` is unsupported"));
    }
    check_local_def_not_shadowing_external_crate(tcx, local, "generic ADT")?;
    let adt = tcx.adt_def(did);
    if !adt.is_struct() && !adt.is_enum() {
        return Err(format!("generic ADT `{canon_path}` must be a struct or enum"));
    }
    if adt.has_dtor(tcx) {
        return Err(format!("generic ADT `{canon_path}` with Drop is unsupported"));
    }
    let raw_ty = tcx.type_of(did).instantiate_identity().skip_norm_wip();
    if raw_ty.has_unsafe_fields() {
        return Err(format!("generic ADT `{canon_path}` with unsafe fields is unsupported"));
    }
    if adt.is_struct() {
        classify_struct_repr(adt, raw_ty)?;
    } else {
        let repr = adt.repr();
        if repr.packed() || repr.simd() || repr.scalable() {
            return Err(format!(
                "packed, simd, or scalable enum representation in `{raw_ty:?}` is unsupported"
            ));
        }
    }
    if adt_is_recursive(tcx, did) {
        return Err(format!("recursive generic ADT `{canon_path}` is unsupported"));
    }

    let mut ctx = LoweringCtx::new(tcx, local)?;
    let id_args = ty::GenericArgs::identity_for_item(tcx, did);
    let mut lowered_fields = Vec::new();
    for variant in adt.variants() {
        for field in &variant.fields {
            let fty_raw = tcx
                .try_normalize_erasing_regions(ctx.typing_env, field.ty(tcx, id_args))
                .map_err(|_| {
                    format!(
                        "unnormalizable field `{}` in generic ADT `{canon_path}`",
                        field.name
                    )
                })?;
            if crate::extract::types::has_disallowed_shared_ref_adt_ptr_or_ref(tcx, fty_raw) {
                return Err(format!(
                    "generic ADT `{canon_path}` field `{}` contains a disallowed reference, raw \
                     pointer, or UnsafeCell (`{fty_raw:?}`)",
                    field.name
                ));
            }
            if !fty_raw.has_non_region_param() && !fty_raw.is_freeze(tcx, ctx.typing_env) {
                return Err(format!(
                    "generic ADT `{canon_path}` field `{}` has interior mutability (`{fty_raw:?}`)",
                    field.name
                ));
            }
            let fty = ctx.lower_nested_ty(fty_raw)?;
            lowered_fields.push(fty);
        }
    }
    check_family_adt_fields_owned_or_shared_ref(&lowered_fields, "generic ADT field")?;

    let pred_const_map = ctx.const_index_to_slot.clone();
    let pred_typing_env = ctx.typing_env;
    let empty_called_traits = std::collections::HashSet::new();
    classify_predicates(
        tcx,
        did,
        &empty_called_traits,
        |pred_ty| ctx.lower_ty(pred_ty),
        |pred_ct| {
            let normalized = tcx
                .try_normalize_erasing_regions(pred_typing_env, ty::Unnormalized::new(pred_ct))
                .map_err(|_| format!("unnormalizable const `{pred_ct:?}`"))?;
            let ty::ConstKind::Param(p) = normalized.kind() else {
                return Err(format!("non-parameter const `{normalized:?}`"));
            };
            pred_const_map
                .get(&p.index)
                .copied()
                .ok_or_else(|| format!("unmapped const param `{p:?}`"))
        },
    )?;

    Ok(())
}

pub(crate) fn lower_family_in_capture<'tcx>(
    tcx: TyCtxt<'tcx>,
    local: LocalDefId,
    crate_facts: &tripwires::CrateFacts<'_>,
    exclusion_index: &crate::capture::ExclusionIndex,
    declared_env: BTreeMap<String, String>,
) -> Result<CapturedFamilyLower<'tcx>, String> {
    let def_id = local.to_def_id();
    let canon_path = canonical_def_path(tcx, def_id);
    check_local_def_not_shadowing_external_crate(tcx, local, "family root")?;
    let is_closure_body = tcx.def_kind(def_id) == DefKind::Closure;
    if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure) {
        return Err(format!("`{canon_path}` is not a callable function/method"));
    }
    if is_closure_body {
        let (_, parent_fn) = crate::extract::check_plain_closure_def(tcx, def_id)?;
        if is_uninstantiated_callable(tcx, parent_fn.to_def_id()) {
            return Err(format!(
                "non-generic closure `{canon_path}` must use concrete capture"
            ));
        }
    }
    check_unique_local_callable_path(tcx, local, &canon_path)?;
    if tcx.intrinsic(def_id).is_some() {
        return Err(format!("intrinsic `{canon_path}` is unsupported in family capture"));
    }
    if !tcx.is_mir_available(def_id) {
        return Err(format!("MIR is unavailable for `{canon_path}`"));
    }

    let is_unsafe_fn = if is_closure_body {
        false
    } else {
        let sig_binder = tcx.fn_sig(def_id).instantiate_identity();
        let sig_norm = tcx
            .try_normalize_erasing_regions(TypingEnv::non_body_analysis(tcx, def_id), sig_binder)
            .map_err(|_| "failed to normalize generic function signature".to_owned())?;
        let signature = tcx.instantiate_bound_regions_with_erased(sig_norm);
        if signature.abi() != ExternAbi::Rust || signature.c_variadic() {
            return Err(format!(
                "only non-variadic `extern \"Rust\"` functions are admitted in family capture \
                 (found {:?})",
                signature.abi()
            ));
        }
        signature.safety().is_unsafe()
    };
    codegen_attrs(tcx, local)?;
    if tcx.codegen_fn_attrs(def_id).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!(
            "#[track_caller] function `{}` is unsupported in family capture",
            canonical_def_path(tcx, def_id)
        ));
    }

    let raw_steal = tcx.mir_drops_elaborated_and_const_checked(local);
    if raw_steal.is_stolen() {
        return Err(format!(
            "Runtime(PostCleanup) MIR for `{}` was already stolen",
            canonical_def_path(tcx, def_id)
        ));
    }
    let body = raw_steal.borrow();
    tripwires::check_mir_body(crate_facts, &canon_path, &body)?;
    let typing_env = TypingEnv::non_body_analysis(tcx, def_id);
    exclusion_index.check_body_disjoint(tcx, typing_env, &body)?;
    if body.phase != mir::MirPhase::Runtime(mir::RuntimePhase::PostCleanup)
        || body.injection_phase.is_some()
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
    {
        return Err(format!(
            "unsupported MIR body phase or kind for `{}`",
            canonical_def_path(tcx, def_id)
        ));
    }
    let elide_dead_cleanup_blocks = tcx.sess.panic_strategy() == PanicStrategy::Abort;
    let cleanup_blocks = if elide_dead_cleanup_blocks {
        Some(validate_dead_cleanup_blocks(&body.basic_blocks)?)
    } else if tcx.sess.panic_strategy().unwinds() {
        Some(validate_unwind_cleanup_blocks(&body.basic_blocks)?)
    } else {
        if let Some((bb, _)) = body.basic_blocks.iter_enumerated().find(|(_, data)| data.is_cleanup)
        {
            return Err(format!("cleanup block {bb:?} is unsupported in family capture"));
        }
        None
    };
    let unwind_mode = match (elide_dead_cleanup_blocks, cleanup_blocks.as_deref()) {
        (true, Some(blocks)) => UnwindMode::EraseDeadCleanup(blocks),
        (false, Some(blocks)) => UnwindMode::LiveCleanup(blocks),
        _ => UnwindMode::RefuseCleanup,
    };
    let panic_erasure = compute_panic_format_erasure(tcx, typing_env, &body, unwind_mode)?;
    check_nested_mut_ref_copies(&body, &panic_erasure.erased_blocks)?;

    // Lower pure generic `required_consts` (`const { assert!(...) }`) into
    // `HypClass::ConstAssertion` skeletons while failing closed on unmodeled
    // generic required constants.
    let Some(req_consts) = body.required_consts.as_deref() else {
        return Err("required constants are unavailable in family capture".into());
    };
    let mut ctx = LoweringCtx::new(tcx, local)?;
    ctx.cleanup_blocks = cleanup_blocks;
    ctx.elide_dead_cleanup_blocks = elide_dead_cleanup_blocks;
    let mono_env = TypingEnv::fully_monomorphized();
    let mut const_assertions = Vec::new();
    for const_op in req_consts {
        if let mir::Const::Ty(_, ct) = const_op.const_
            && matches!(ct.kind(), ty::ConstKind::Param(_))
        {
            // Plain const generic parameter use; domain and type are validated
            // in `LoweringCtx::new` and `classify_predicates`.
            continue;
        }
        if const_op.const_.has_non_region_param() {
            if ctx
                .try_eval_param_independent_promoted(const_op.const_, const_op.span)?
                .is_some()
            {
                continue;
            }
            if let mir::Const::Unevaluated(uv, raw_cty) = const_op.const_
                && uv.promoted.is_none()
                && let Ok(norm_cty) = ctx.normalize_ty(raw_cty)
                && let Some(kind) = classify_const_param_ty(norm_cty)
                && ctx.lower_unevaluated_const_expr(uv.shrink(), kind).is_ok()
            {
                continue;
            }
            let (const_did, erased_args, hyp) =
                lower_generic_required_const(&mut ctx, const_op.const_).map_err(|err| {
                    format!(
                        "generic const assertion or required const `{:?}` is unsupported in \
                         family capture: {err}",
                        const_op.const_
                    )
                })?;
            if !ctx.lowered_unit_consts.iter().any(|(d, a)| *d == const_did && *a == erased_args) {
                ctx.lowered_unit_consts.push((const_did, erased_args));
                const_assertions.push(hyp);
            }
            continue;
        }
        let _ = ctfe::eval_mir_const_audited(tcx, mono_env, const_op.const_, const_op.span)?;
    }

    check_family_closure_escapes(tcx, def_id, &body)?;
    let erased_tuple_locals =
        collect_family_fn_call_plans(tcx, &body, &panic_erasure.erased_blocks, &mut ctx)?;

    let mut local_tys = body
        .local_decls
        .iter_enumerated()
        .map(|(local, decl)| {
            let idx = local.as_usize();
            if panic_erasure.never_locals[idx] {
                Ok(FamilyTy::Concrete(ir::Ty::Never))
            } else if panic_erasure.erased_locals[idx] || erased_tuple_locals.contains(&idx) {
                Ok(FamilyTy::Concrete(ir::Ty::Unit))
            } else {
                ctx.lower_ty(decl.ty)
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    local_tys.extend(ctx.extra_local_tys.iter().cloned());
    if is_closure_body
        && crate::extract::closure_env_is_readonly(&body)
        && let Some(FamilyTy::Ref { mutability, .. }) = local_tys.get_mut(1)
        && *mutability == ir::Mutability::Mut
    {
        *mutability = ir::Mutability::Shared;
    }

    let blocks = body
        .basic_blocks
        .iter_enumerated()
        .map(|(bb, data)| {
            let block_cleanup = if elide_dead_cleanup_blocks { false } else { data.is_cleanup };
            if panic_erasure.erased_blocks[bb.as_usize()] {
                let terminator = match &panic_erasure.abort_terminators[bb.as_usize()] {
                    Some(abort) => family_terminator_from_panic_abort(abort)?,
                    None => FamilyTerminator::Unsupported,
                };
                return Ok(FamilyBlock {
                    statements: Vec::new(),
                    terminator,
                    cleanup: block_cleanup,
                });
            }
            let plan = ctx.fn_call_plans.get(&bb).cloned();
            let mut statements = Vec::with_capacity(data.statements.len());
            for (idx, stmt) in data.statements.iter().enumerate() {
                if panic_erasure.is_erased_storage_stmt(&stmt.kind) {
                    statements.push(FamilyStatement::Nop);
                    continue;
                }
                if let mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l) =
                    stmt.kind
                    && erased_tuple_locals.contains(&l.as_usize())
                {
                    statements.push(FamilyStatement::Nop);
                    continue;
                }
                if let Some(ref p) = plan
                    && p.assign_stmt_idx == Some(idx)
                    && let mir::StatementKind::Assign(assign) = &stmt.kind
                    && let mir::Rvalue::Aggregate(agg_kind, ops) = &assign.1
                    && matches!(**agg_kind, mir::AggregateKind::Tuple)
                {
                    for (&fresh_local, op) in p.fresh_arg_locals.iter().zip(ops.iter()) {
                        let lowered_op = ctx
                            .lower_operand(&body.local_decls, op)
                            .map_err(|err| format!("{bb:?} stmt {idx}: {err}"))?;
                        statements.push(FamilyStatement::Assign {
                            local: fresh_local,
                            value: FamilyRvalue::Use { operand: lowered_op, with_retag: false },
                        });
                    }
                    continue;
                }
                statements.push(
                    ctx.lower_statement(&body.local_decls, &stmt.kind)
                        .map_err(|err| format!("{bb:?} stmt {idx}: {err}"))?,
                );
            }
            let term =
                data.terminator.as_ref().ok_or_else(|| format!("{bb:?} missing terminator"))?;
            let terminator = ctx
                .lower_terminator(&body, bb, block_cleanup, &term.kind)
                .map_err(|err| format!("{bb:?} terminator: {err}"))?;
            if let Some(extra) = ctx.block_prelude_stmts.remove(&bb) {
                statements.extend(extra);
            }
            Ok(FamilyBlock { statements, terminator, cleanup: block_cleanup })
        })
        .collect::<Result<Vec<_>, String>>()?;

    // Classify every elaborated predicate in `tcx.predicates_of` (after body
    // lowering so any layouts referenced in predicates reuse schema slots).
    let pred_ty_map = ctx.ty_index_to_slot.clone();
    let pred_const_map = ctx.const_index_to_slot.clone();
    let pred_typing_env = ctx.typing_env;
    let mut dummy_ctx = LoweringCtx {
        tcx,
        typing_env: pred_typing_env,
        def_id: ctx.def_id,
        def_path: ctx.def_path.clone(),
        tys: ctx.tys.clone(),
        consts: ctx.consts.clone(),
        ty_index_to_slot: pred_ty_map,
        const_index_to_slot: pred_const_map.clone(),
        layouts: ctx.layouts.clone(),
        layout_adt_dids: ctx.layout_adt_dids.clone(),
        enum_layouts: ctx.enum_layouts.clone(),
        enum_layout_dids: ctx.enum_layout_dids.clone(),
        callees: ctx.callees.clone(),
        callee_dedupe: ctx.callee_dedupe.clone(),
        callee_identity_owner: ctx.callee_identity_owner.clone(),
        called_traits: ctx.called_traits.clone(),
        closed_local_callees: Vec::new(),
        closed_instance_callees: Vec::new(),
        dropped_tys: Vec::new(),
        size_of_tys: Vec::new(),
        slice_is_empty_elems: Vec::new(),
        slice_split_at_elems: Vec::new(),
        mem_replace_tys: Vec::new(),
        mem_zeroed_tys: Vec::new(),
        size_of_val_tys: Vec::new(),
        pointee_layout_tys: Vec::new(),
        raw_ptr_pointee_tys: Vec::new(),
        ptr_cast_src_tys: Vec::new(),
        ptr_cast_dst_tys: Vec::new(),
        address_of_base_tys: Vec::new(),
        lowered_unit_consts: Vec::new(),
        visiting_adt_tys: Vec::new(),
        cleanup_blocks: None,
        elide_dead_cleanup_blocks: false,
        fn_call_plans: BTreeMap::new(),
        extra_local_tys: Vec::new(),
        block_prelude_stmts: BTreeMap::new(),
    };
    let pred_def_id = if is_closure_body {
        let (_, parent_fn) = crate::extract::check_plain_closure_def(tcx, def_id)?;
        parent_fn.to_def_id()
    } else {
        def_id
    };
    let mut hypotheses = classify_predicates(
        tcx,
        pred_def_id,
        &ctx.called_traits,
        |pred_ty| dummy_ctx.lower_ty(pred_ty),
        |pred_ct| {
            let normalized = tcx
                .try_normalize_erasing_regions(pred_typing_env, ty::Unnormalized::new(pred_ct))
                .map_err(|_| format!("unnormalizable const `{pred_ct:?}`"))?;
            let ty::ConstKind::Param(p) = normalized.kind() else {
                return Err(format!("non-parameter const `{normalized:?}`"));
            };
            pred_const_map
                .get(&p.index)
                .copied()
                .ok_or_else(|| format!("unmapped const param `{p:?}`"))
        },
    )?;
    for hyp in &const_assertions {
        hypotheses.predicates.push(ClassifiedPredicate {
            raw_text: format!("required_const({})", hyp.def_path),
            disposition: PredicateDisposition::Mapped(HypClass::ConstAssertion),
        });
    }
    hypotheses.const_assertions = const_assertions;
    ctx.layouts = dummy_ctx.layouts;
    ctx.layout_adt_dids = dummy_ctx.layout_adt_dids;
    ctx.enum_layouts = dummy_ctx.enum_layouts;
    ctx.enum_layout_dids = dummy_ctx.enum_layout_dids;

    let schema = FamilySchema {
        def_path: ctx.def_path,
        declared_env,
        tys: ctx.tys,
        consts: ctx.consts,
        layouts: ctx.layouts,
        enum_layouts: ctx.enum_layouts,
        callees: ctx.callees,
        dropped_tys: ctx.dropped_tys,
        size_of_tys: ctx.size_of_tys,
        slice_is_empty_elems: ctx.slice_is_empty_elems,
        slice_split_at_elems: ctx.slice_split_at_elems,
        mem_replace_tys: ctx.mem_replace_tys,
        mem_zeroed_tys: ctx.mem_zeroed_tys,
        size_of_val_tys: ctx.size_of_val_tys,
        pointee_layout_tys: ctx.pointee_layout_tys,
        raw_ptr_pointee_tys: ctx.raw_ptr_pointee_tys,
        ptr_cast_src_tys: ctx.ptr_cast_src_tys,
        ptr_cast_dst_tys: ctx.ptr_cast_dst_tys,
        address_of_base_tys: ctx.address_of_base_tys,
    };

    let family_body = FamilyBody {
        schema,
        arg_count: body.arg_count,
        is_unsafe: is_unsafe_fn,
        abi: ir::AbiKind::Rust,
        local_tys,
        blocks,
        hypotheses,
    };

    let (local_structs, local_enums) = collect_local_nominal_ids(tcx);
    let mut used_structs = BTreeSet::new();
    let mut used_enums = BTreeSet::new();
    let mut concrete_synthetics: Vec<&StructTy> = Vec::new();
    let mut keyed_enums = Vec::new();
    visit_concrete_tys_in_family_body(&family_body, &mut |inner| {
        inner.collect_struct_ids(&mut used_structs);
        inner.collect_enum_ids(&mut used_enums);
        collect_synthetic_structs_in_ty(inner, &mut concrete_synthetics)?;
        inner.collect_keyed_enums(&mut keyed_enums);
        Ok(())
    })?;
    check_nominal_ids_unique(tcx, &local_structs, &local_enums, &used_structs, &used_enums)?;
    let local_struct_id_set: BTreeSet<u32> = local_structs.keys().copied().collect();
    let local_enum_id_set: BTreeSet<u32> = local_enums.keys().copied().collect();
    ir::check_synthetic_struct_ids(
        concrete_synthetics.iter().copied(),
        &local_struct_id_set,
        &local_enum_id_set,
    )?;
    check_keyed_enums(
        &keyed_enums,
        &local_struct_id_set,
        &local_enum_id_set,
        &concrete_synthetics,
    )?;

    Ok(CapturedFamilyLower {
        body: family_body,
        closed_local_callees: ctx.closed_local_callees,
        closed_instance_callees: ctx.closed_instance_callees,
    })
}

pub fn lower_family<'tcx>(tcx: TyCtxt<'tcx>, local: LocalDefId) -> Result<FamilyBody, String> {
    let admission = verify_session_crate_admission(tcx)?;
    let exclusion_index = crate::capture::ExclusionIndex::default();
    let lowered = lower_family_in_capture(
        tcx,
        local,
        &admission.as_crate_facts(),
        &exclusion_index,
        admission.declared_env.clone(),
    )?;
    finalize_session_ctfe_audit(tcx)?;
    Ok(lowered.body)
}

/// Extract closed [`FamilyGenArgs`] (`tys`, `consts`, `layouts`, `callees`,
/// `inst_name`) for a concrete `ty::Instance<'tcx>` of `family`.
pub fn extract_closed_gen_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    family: &FamilyBody,
    instance: ty::Instance<'tcx>,
    callee_def_ids: &dyn Fn(&str) -> Option<usize>,
) -> Result<FamilyGenArgs, String> {
    let admission = verify_session_crate_admission(tcx)?;
    if family.schema.declared_env != admission.declared_env {
        return Err(format!(
            "session declared_env {:?} disagreed with family `{}` declared_env {:?}",
            admission.declared_env, family.schema.def_path, family.schema.declared_env
        ));
    }
    let ty::InstanceKind::Item(def_id) = instance.def else {
        return Err(format!(
            "unsupported non-item monomorphic instance kind in GenArgs extraction: {:?}",
            instance.def
        ));
    };
    let local_def = def_id.as_local().ok_or_else(|| {
        format!("non-local family instance `{}` is unsupported", instance_path(tcx, instance))
    })?;
    let expected_path = canonical_def_path(tcx, def_id);
    check_local_def_not_shadowing_external_crate(tcx, local_def, "family instance")?;
    check_unique_local_callable_path(tcx, local_def, &expected_path)?;
    check_args_not_shadowing_external_crate(
        tcx,
        instance.args,
        &format!("family instance `{expected_path}`"),
    )?;
    if expected_path != family.schema.def_path {
        return Err(format!(
            "instance `{expected_path}` does not belong to family `{}`",
            family.schema.def_path
        ));
    }
    let verified_inst =
        crate::mono::resolve_concrete_instance(tcx, def_id, instance.args, &expected_path)?;
    if verified_inst != instance {
        return Err(format!(
            "instance `{}` resolved to a different monomorphic instance `{}`",
            instance_path(tcx, instance),
            instance_path(tcx, verified_inst)
        ));
    }
    check_args_not_shadowing_external_crate(
        tcx,
        verified_inst.args,
        &format!("family instance `{expected_path}`"),
    )?;
    let instance = verified_inst;

    let mono_env = TypingEnv::fully_monomorphized();
    let mut tys = Vec::with_capacity(family.schema.tys.len());
    for slot in &family.schema.tys {
        let raw_arg =
            instance.args.get(slot.rust_index as usize).and_then(|a| a.as_type()).ok_or_else(
                || {
                    format!(
                        "missing concrete type argument `{}` at index {}",
                        slot.name, slot.rust_index
                    )
                },
            )?;
        let norm_arg = tcx
            .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(raw_arg))
            .map_err(|_| format!("unnormalizable concrete type argument `{raw_arg:?}`"))?;
        if is_nonnull_ptr_ty(tcx, norm_arg) && family_uses_param_nested(family, slot.slot) {
            return Err(format!(
                "cannot instantiate nested type parameter `{}` with `{norm_arg:?}`: \
                 `NonNull` is admitted only at the top level of a local",
                slot.name
            ));
        }
        tys.push(extract_closed_ty(tcx, norm_arg)?);
    }

    let mut consts = Vec::with_capacity(family.schema.consts.len());
    for slot in &family.schema.consts {
        let raw_ct =
            instance.args.get(slot.rust_index as usize).and_then(|a| a.as_const()).ok_or_else(
                || {
                    format!(
                        "missing concrete const argument `{}` at index {}",
                        slot.name, slot.rust_index
                    )
                },
            )?;
        consts.push(extract_const_val(tcx, raw_ct, slot.kind)?);
    }
    let (local_structs, local_enums) = collect_local_nominal_ids(tcx);
    let local_struct_ids: BTreeSet<u32> = local_structs.keys().copied().collect();
    let local_enum_ids: BTreeSet<u32> = local_enums.keys().copied().collect();
    let mut used_structs = BTreeSet::new();
    let mut used_enums = BTreeSet::new();
    let mut concrete_synthetics: Vec<&StructTy> = Vec::new();
    let mut keyed_enums = Vec::new();
    for ty_ir in &tys {
        ty_ir.collect_struct_ids(&mut used_structs);
        ty_ir.collect_enum_ids(&mut used_enums);
        collect_synthetic_structs_in_ty(ty_ir, &mut concrete_synthetics)?;
        ty_ir.collect_keyed_enums(&mut keyed_enums);
    }
    visit_concrete_tys_in_family_body(family, &mut |inner| {
        inner.collect_struct_ids(&mut used_structs);
        inner.collect_enum_ids(&mut used_enums);
        collect_synthetic_structs_in_ty(inner, &mut concrete_synthetics)?;
        inner.collect_keyed_enums(&mut keyed_enums);
        Ok(())
    })?;
    check_nominal_ids_unique(tcx, &local_structs, &local_enums, &used_structs, &used_enums)?;
    ir::check_synthetic_struct_ids(
        concrete_synthetics.iter().copied(),
        &local_struct_ids,
        &local_enum_ids,
    )?;
    check_keyed_enums(&keyed_enums, &local_struct_ids, &local_enum_ids, &concrete_synthetics)?;
    // Generic struct ids below must not collide with any distinct concrete
    // synthetic struct or any keyed enum id.
    let concrete_synthetics_by_id: BTreeMap<u32, &StructTy> =
        concrete_synthetics.iter().map(|sty| (sty.layout().id(), *sty)).collect();
    let keyed_enum_ids: BTreeSet<u32> = keyed_enums.iter().map(ir::KeyedEnum::id).collect();

    let mut enum_layouts = Vec::with_capacity(family.schema.enum_layouts.len());
    let mut enum_variant_structs: BTreeMap<(usize, usize), StructTy> = BTreeMap::new();
    for eslot in &family.schema.enum_layouts {
        let adt_did = resolve_family_enum_did(tcx, &eslot.kind)?;
        let adt = tcx.adt_def(adt_did);
        let adt_args = build_generic_args_from_family_schema(
            tcx,
            &family.schema,
            &consts,
            instance.args,
            &eslot.generic_args,
        )?;
        let adt_ty = ty::Ty::new_adt(tcx, adt, adt_args);
        let ir::Ty::AdtEnum(aety) = crate::extract::ty(tcx, adt_ty)? else {
            return Err(format!(
                "generic enum `{adt_ty:?}` did not lower to AdtEnum during GenArgs extraction"
            ));
        };
        for (vidx, vty) in aety.variants().iter().enumerate() {
            let ir::Ty::Struct(vsty) = vty else {
                return Err(format!(
                    "generic enum `{adt_ty:?}` variant {vidx} did not lower to Struct"
                ));
            };
            enum_variant_structs.insert((eslot.slot, vidx), vsty.clone());
        }
        let instance_meta = match &eslot.kind {
            FamilyEnumKind::Local { enum_id, .. } => {
                let key = local_adt_instance_key(tcx, adt_did, adt_args, "enum");
                Some((key, *enum_id))
            }
            _ => None,
        };
        enum_layouts.push(FamilyEnumLayoutVal {
            layout: aety.layout().clone(),
            local: matches!(eslot.kind, FamilyEnumKind::Local { .. }),
            instance: instance_meta,
        });
    }

    let mut layouts = Vec::with_capacity(family.schema.layouts.len());
    let mut seen_generic_struct_ids: BTreeMap<u32, ty::Ty<'tcx>> = BTreeMap::new();
    for slot in &family.schema.layouts {
        match &slot.target {
            LayoutSlotTarget::EnumVariant { enum_layout_slot, variant_idx } => {
                let vsty = enum_variant_structs
                    .get(&(*enum_layout_slot, *variant_idx))
                    .ok_or_else(|| {
                        format!(
                            "missing variant struct for enum slot {enum_layout_slot} variant \
                             {variant_idx}"
                        )
                    })?;
                layouts.push(FamilyStructLayoutVal {
                    id: vsty.layout().id(),
                    size: vsty.layout().size(),
                    align_log2: vsty.layout().align_log2(),
                    field_offsets: vsty.layout().field_offsets().to_vec(),
                    key: vsty.synthetic_key().unwrap_or_default().to_owned(),
                    instance_def: None,
                });
            }
            LayoutSlotTarget::LocalClosure { def_path } => {
                let closure_local = find_unique_local_callable_by_path(tcx, def_path)?;
                check_local_def_not_shadowing_external_crate(
                    tcx,
                    closure_local,
                    "generic closure",
                )?;
                let closure_parent_args = build_generic_args_from_family_schema(
                    tcx,
                    &family.schema,
                    &consts,
                    instance.args,
                    &slot.generic_args,
                )?;
                let inst_ty = tcx.type_of(closure_local).instantiate(tcx, closure_parent_args);
                let closure_ty = tcx
                    .try_normalize_erasing_regions(mono_env, inst_ty)
                    .map_err(|_| format!("unnormalizable concrete closure `{def_path}`"))?;
                let ir::Ty::Struct(sty) = crate::extract::ty(tcx, closure_ty)? else {
                    return Err(format!("generic closure `{closure_ty:?}` did not lower to Struct"));
                };
                let inst_struct_id = sty.layout().id();
                let inst_key = sty.synthetic_key().unwrap_or_default().to_owned();
                if local_struct_ids.contains(&inst_struct_id)
                    || local_enum_ids.contains(&inst_struct_id)
                    || keyed_enum_ids.contains(&inst_struct_id)
                {
                    return Err(format!(
                        "generic closure nominal id collision ({inst_struct_id}) for `{inst_key}`"
                    ));
                }
                if let Some(&prev_synth) = concrete_synthetics_by_id.get(&inst_struct_id)
                    && *prev_synth != sty
                {
                    return Err(format!(
                        "generic closure nominal id collision ({inst_struct_id}) with concrete \
                         synthetic struct for `{inst_key}`"
                    ));
                }
                if let Some(prev_ty) = seen_generic_struct_ids.insert(inst_struct_id, closure_ty)
                    && prev_ty != closure_ty
                {
                    return Err(format!(
                        "generic closure nominal id collision ({inst_struct_id}) between \
                         `{prev_ty:?}` and `{closure_ty:?}`"
                    ));
                }
                layouts.push(FamilyStructLayoutVal {
                    id: inst_struct_id,
                    size: sty.layout().size(),
                    align_log2: sty.layout().align_log2(),
                    field_offsets: sty.layout().field_offsets().to_vec(),
                    key: inst_key,
                    instance_def: None,
                });
            }
            LayoutSlotTarget::SyntheticTuple => {
                let mut elem_tys = Vec::with_capacity(slot.fields.len());
                for fty in &slot.fields {
                    elem_tys.push(reconstruct_rustc_ty(
                        tcx,
                        &family.schema,
                        &consts,
                        instance.args,
                        fty,
                    )?);
                }
                let tup_ty = ty::Ty::new_tup(tcx, &elem_tys);
                let ir::Ty::Struct(sty) = crate::extract::ty(tcx, tup_ty)? else {
                    return Err(format!(
                        "generic tuple `{tup_ty:?}` did not lower to synthetic Struct"
                    ));
                };
                layouts.push(FamilyStructLayoutVal {
                    id: sty.layout().id(),
                    size: sty.layout().size(),
                    align_log2: sty.layout().align_log2(),
                    field_offsets: sty.layout().field_offsets().to_vec(),
                    key: sty.synthetic_key().unwrap_or_default().to_owned(),
                    instance_def: None,
                });
            }
            LayoutSlotTarget::LocalStruct { def_path, .. } => {
                let Some(adt_local) = find_local_struct_by_path(tcx, def_path)? else {
                    return Err(format!(
                        "cannot resolve crate-local struct `{def_path}` for layout extraction"
                    ));
                };
                check_local_def_not_shadowing_external_crate(tcx, adt_local, "generic struct")?;
                let adt = tcx.adt_def(adt_local.to_def_id());
                let adt_args = build_generic_args_from_family_schema(
                    tcx,
                    &family.schema,
                    &consts,
                    instance.args,
                    &slot.generic_args,
                )?;
                check_args_not_shadowing_external_crate(
                    tcx,
                    adt_args,
                    &format!("generic struct `{def_path}`"),
                )?;
                let adt_ty = ty::Ty::new_adt(tcx, adt, adt_args);
                if adt.has_dtor(tcx) {
                    return Err(format!("structs with a Drop impl are unsupported: `{adt_ty:?}`"));
                }
                if adt_ty.has_unsafe_fields()
                    || !adt_ty.is_freeze(tcx, mono_env)
                    || !adt_ty.is_unpin(tcx, mono_env)
                {
                    return Err(format!(
                        "interior-mutable, !Unpin, or unsafe-field structs are unsupported: \
                         `{adt_ty:?}`"
                    ));
                }
                let repr = adt.repr();
                if repr.packed() || repr.simd() || repr.scalable() {
                    return Err(format!(
                        "packed, simd, or scalable struct representations are unsupported: \
                         `{adt_ty:?}`"
                    ));
                }
                let layout = tcx
                    .layout_of(mono_env.as_query_input(adt_ty))
                    .map_err(|err| format!("failed to compute layout for `{adt_ty:?}`: {err}"))?;
                if layout.is_unsized() || layout.is_uninhabited() {
                    return Err(format!(
                        "unsized or uninhabited structs are unsupported: `{adt_ty:?}`"
                    ));
                }
                if !matches!(
                    layout.variants,
                    rustc_abi::Variants::Single { index } if index.as_usize() == 0
                ) {
                    return Err(format!("unexpected variant layout for struct `{adt_ty:?}`"));
                }
                let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
                    return Err(format!("unexpected field shape for struct `{adt_ty:?}`"));
                };
                let variant = adt.non_enum_variant();
                if offsets.len() != variant.fields.len() || offsets.len() != slot.fields.len() {
                    return Err(format!("struct layout field count disagrees with `{adt_ty:?}`"));
                }
                let size = usize::try_from(layout.size.bytes())
                    .map_err(|_| format!("struct size overflows usize in `{adt_ty:?}`"))?;
                let align_log2 = layout.align.abi.bytes().trailing_zeros();
                let mut field_offsets = Vec::with_capacity(offsets.len());
                let mut concrete_fields = Vec::with_capacity(offsets.len());
                for ((fidx, field), fty_template) in
                    variant.fields.iter_enumerated().zip(&slot.fields)
                {
                    let field_raw = tcx
                        .try_normalize_erasing_regions(mono_env, field.ty(tcx, adt_args))
                        .map_err(|_| format!("unnormalizable field {fidx:?} in `{adt_ty:?}`"))?;
                    if crate::extract::types::has_disallowed_shared_ref_adt_ptr_or_ref(
                        tcx, field_raw,
                    ) {
                        return Err(format!(
                            "struct field {fidx:?} of type `{field_raw:?}` contains a disallowed \
                             reference, raw pointer, or UnsafeCell: `{adt_ty:?}`"
                        ));
                    }
                    if field_raw
                        .walk()
                        .any(|inner| inner.as_type().is_some_and(|t| is_nonnull_ptr_ty(tcx, t)))
                    {
                        return Err(format!(
                            "struct field {fidx:?} of type `{field_raw:?}` contains nested \
                             NonNull: `{adt_ty:?}`"
                        ));
                    }
                    let partial_ga = FamilyGenArgs {
                        tys: tys.clone(),
                        consts: consts.clone(),
                        layouts: layouts.clone(),
                        enum_layouts: enum_layouts.clone(),
                        callees: Vec::new(),
                        inst_name: String::new(),
                    };
                    let field_ir = fty_template.instantiate(&partial_ga)?;
                    if !field_ir.is_owned_data() && !field_ir.is_ref_enum_field_v2() {
                        return Err(format!(
                            "struct field {fidx:?} of type `{field_ir:?}` is neither owned data \
                             nor a read-only shared-ref field: `{adt_ty:?}`"
                        ));
                    }
                    let (field_size, field_align_log2) = field_ir.v2_layout().ok_or_else(|| {
                        format!("struct field {fidx:?} lacks layout in `{adt_ty:?}`")
                    })?;
                    let field_layout = tcx
                        .layout_of(mono_env.as_query_input(field_raw))
                        .map_err(|err| {
                            format!("failed to compute layout for `{field_raw:?}`: {err}")
                        })?;
                    if field_layout.size.bytes() != field_size as u64
                        || field_layout.align.abi.bytes().trailing_zeros() != field_align_log2
                    {
                        return Err(format!(
                            "struct field {fidx:?} model layout disagrees with rustc in \
                             `{adt_ty:?}`"
                        ));
                    }
                    field_offsets.push(usize::try_from(offsets[fidx].bytes()).map_err(|_| {
                        format!("struct field offset overflows usize in `{adt_ty:?}`")
                    })?);
                    concrete_fields.push(field_ir);
                }
                let inst_key = local_adt_instance_key(tcx, adt.did(), adt_args, "struct");
                let inst_struct_id = ir::synthetic_struct_id(&inst_key);
                let adt_def_id = struct_id(tcx, adt.did());
                if local_struct_ids.contains(&inst_struct_id)
                    || local_enum_ids.contains(&inst_struct_id)
                {
                    return Err(format!(
                        "generic struct nominal id collision ({inst_struct_id}) between \
                         `{inst_key}` and a crate-local struct or enum definition"
                    ));
                }
                if keyed_enum_ids.contains(&inst_struct_id) {
                    return Err(format!(
                        "generic struct nominal id collision ({inst_struct_id}) between \
                         `{inst_key}` and a keyed enum"
                    ));
                }
                let inst_sty = StructTy::try_new_synthetic_ptr_or_ref(
                    inst_key.clone(),
                    size,
                    align_log2,
                    field_offsets.clone(),
                    concrete_fields,
                )
                .and_then(|sty| sty.with_instance_def(adt_def_id))
                .map_err(|reason| format!("{reason}: `{adt_ty:?}`"))?;
                let inst_ty = ir::Ty::Struct(inst_sty.clone());
                if !inst_ty.is_owned_data() && !inst_ty.is_shared_ref_struct_or_enum() {
                    return Err(format!(
                        "generic struct instantiation `{adt_ty:?}` mixes heap handles with \
                         references or uses disallowed references"
                    ));
                }
                if let Some(&prev_synth) = concrete_synthetics_by_id.get(&inst_struct_id)
                    && *prev_synth != inst_sty
                {
                    return Err(format!(
                        "generic struct nominal id collision ({inst_struct_id}) between \
                         `{inst_key}` and a concrete synthetic struct"
                    ));
                }
                if let Some(prev_ty) = seen_generic_struct_ids.insert(inst_struct_id, adt_ty)
                    && prev_ty != adt_ty
                {
                    return Err(format!(
                        "generic struct nominal id collision ({inst_struct_id}) between \
                         `{prev_ty:?}` and `{adt_ty:?}`"
                    ));
                }
                layouts.push(FamilyStructLayoutVal {
                    id: inst_struct_id,
                    size,
                    align_log2,
                    field_offsets,
                    key: inst_key,
                    instance_def: Some(adt_def_id),
                });
            }
        }
    }

    // Validate every concrete Drop terminator on this instance against
    // drop-glue structural checks and `needs_drop == model_ty.needs_drop_v2`.
    let mir_steal = tcx.mir_drops_elaborated_and_const_checked(local_def);
    if mir_steal.is_stolen() {
        return Err(format!(
            "MIR for `{}` was already stolen before Drop validation",
            family.schema.def_path
        ));
    }
    let mir_body = mir_steal.borrow();
    // Evaluate instantiated `required_consts` via audited CTFE so failing
    // generic compile-time assertions fail closed during GenArgs extraction
    // (matching concrete capture's `eval_required_consts`).
    let Some(inst_req_consts) = mir_body.required_consts.as_deref() else {
        return Err(format!(
            "required constants are unavailable during GenArgs extraction for `{}`",
            family.schema.def_path
        ));
    };
    for const_op in inst_req_consts {
        let inst_const = instance
            .try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                mono_env,
                ty::EarlyBinder::bind(const_op.const_),
            )
            .map_err(|_| {
                format!("unnormalizable instantiated required const `{:?}`", const_op.const_)
            })?;
        let _ = ctfe::eval_mir_const_audited(tcx, mono_env, inst_const, const_op.span)?;
    }
    let non_body_env = TypingEnv::non_body_analysis(tcx, def_id);
    let elide_dead_cleanup_blocks = tcx.sess.panic_strategy() == PanicStrategy::Abort;
    let cleanup_blocks = if elide_dead_cleanup_blocks {
        Some(validate_dead_cleanup_blocks(&mir_body.basic_blocks)?)
    } else if tcx.sess.panic_strategy().unwinds() {
        Some(validate_unwind_cleanup_blocks(&mir_body.basic_blocks)?)
    } else {
        None
    };
    let mir_unwind_mode = match (elide_dead_cleanup_blocks, cleanup_blocks.as_deref()) {
        (true, Some(blocks)) => UnwindMode::EraseDeadCleanup(blocks),
        (false, Some(blocks)) => UnwindMode::LiveCleanup(blocks),
        _ => UnwindMode::RefuseCleanup,
    };
    let mir_panic_erasure = compute_panic_format_erasure(
        tcx,
        non_body_env,
        &mir_body,
        mir_unwind_mode,
    )?;
    let mut mir_drop_tys = Vec::new();
    for (bb, data) in mir_body.basic_blocks.iter_enumerated() {
        if mir_panic_erasure.erased_blocks[bb.as_usize()] {
            continue;
        }
        if let Some(term) = &data.terminator
            && let mir::TerminatorKind::Drop { place, .. } = &term.kind
        {
            if !place.projection.is_empty() {
                return Err("projected Drop place is unsupported in family capture".into());
            }
            let raw_ty = tcx
                .try_normalize_erasing_regions(
                    non_body_env,
                    ty::Unnormalized::new(place.ty(&mir_body.local_decls, tcx).ty),
                )
                .map_err(|_| "unnormalizable Drop place in family MIR".to_owned())?;
            mir_drop_tys.push(raw_ty);
        }
    }
    if mir_drop_tys.len() != family.schema.dropped_tys.len() {
        return Err(format!(
            "Drop terminator count mismatch during GenArgs extraction for `{}`",
            family.schema.def_path
        ));
    }
    let partial_ga = FamilyGenArgs {
        tys: tys.clone(),
        consts: consts.clone(),
        layouts: layouts.clone(),
        enum_layouts: enum_layouts.clone(),
        callees: Vec::new(),
        inst_name: String::new(),
    };
    for (raw_drop_ty, schema_dty) in mir_drop_tys.into_iter().zip(&family.schema.dropped_tys) {
        let mono_drop_ty = instance
            .try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                mono_env,
                ty::EarlyBinder::bind(raw_drop_ty),
            )
            .map_err(|_| format!("unnormalizable instantiated Drop type `{raw_drop_ty:?}`"))?;
        let needs_drop = mono_drop_ty.needs_drop(tcx, mono_env);
        if needs_drop {
            validate_generic_drop_type(tcx, mono_env, mono_drop_ty, &mut Vec::new())?;
        } else if !matches!(
            ty::Instance::resolve_drop_glue(tcx, mono_drop_ty).def,
            ty::InstanceKind::DropGlue(_, None)
        ) {
            return Err(format!(
                "Drop of `{mono_drop_ty:?}`: `needs_drop` is false but drop glue is non-empty"
            ));
        }
        let model_ty = schema_dty.instantiate(&partial_ga)?;
        if needs_drop != model_ty.needs_drop_v2() {
            return Err(format!(
                "Drop of `{mono_drop_ty:?}`: rustc `needs_drop` disagrees with model"
            ));
        }
    }

    // Cross-check every open `core::mem::size_of` type template on this
    // instance against Profile v2 eligibility and `tcx.layout_of`.
    for sfty in &family.schema.size_of_tys {
        let concrete_ir = sfty.instantiate(&partial_ga)?;
        if !concrete_ir.is_sized() || !concrete_ir.is_supported_v2_local() {
            return Err(format!("unsupported core::mem::size_of type {concrete_ir:?}"));
        }
        let (size, align_log2) = concrete_ir.v2_layout().ok_or_else(|| {
            format!("instantiated size_of type `{concrete_ir:?}` lacks v2 layout")
        })?;
        if size > isize::MAX as usize {
            return Err(format!(
                "instantiated size_of type `{concrete_ir:?}` size {size} exceeds isize::MAX"
            ));
        }
        let rustc_ty = reconstruct_rustc_ty(tcx, &family.schema, &consts, instance.args, sfty)?;
        let rustc_ty = tcx
            .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(rustc_ty))
            .map_err(|_| format!("unnormalizable size_of type `{rustc_ty:?}`"))?;
        let layout = tcx
            .layout_of(mono_env.as_query_input(rustc_ty))
            .map_err(|err| format!("failed to compute layout for `{rustc_ty:?}`: {err}"))?;
        if layout.is_unsized() {
            return Err(format!("unsized core::mem::size_of type `{rustc_ty:?}`"));
        }
        if layout.size.bytes() != size as u64
            || layout.align.abi.bytes().trailing_zeros() != align_log2
        {
            return Err(format!(
                "instantiated size_of::<{rustc_ty:?}> model layout disagrees with rustc"
            ));
        }
    }

    for elem_fty in &family.schema.slice_is_empty_elems {
        let concrete_elem = elem_fty.instantiate(&partial_ga)?;
        if !concrete_elem.is_sized_no_ref() {
            return Err(format!(
                "unsupported core::slice::is_empty element type {concrete_elem:?}: requires \
                 isSizedNoRefV2Ty"
            ));
        }
    }

    for elem_fty in &family.schema.slice_split_at_elems {
        let concrete_elem = elem_fty.instantiate(&partial_ga)?;
        if !concrete_elem.is_sized_no_ref() {
            return Err(format!(
                "unsupported core::slice::split_at element type {concrete_elem:?}: requires \
                 isSizedNoRefV2Ty"
            ));
        }
    }

    for rep_fty in &family.schema.mem_replace_tys {
        let concrete_rep = rep_fty.instantiate(&partial_ga)?;
        if !concrete_rep.is_sized_no_ref() && !concrete_rep.is_owned_data() {
            return Err(format!(
                "unsupported core::mem::replace type {concrete_rep:?}: requires \
                 isSizedNoRefV2Ty or isOwnedDataTyV2"
            ));
        }
    }

    for zero_fty in &family.schema.mem_zeroed_tys {
        let concrete_zero = zero_fty.instantiate(&partial_ga)?;
        let rustc_ty = reconstruct_rustc_ty(tcx, &family.schema, &consts, instance.args, zero_fty)?;
        let rustc_ty = tcx
            .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(rustc_ty))
            .map_err(|_| format!("unnormalizable mem::zeroed type `{rustc_ty:?}`"))?;
        if is_nonnull_ptr_ty(tcx, rustc_ty) {
            return Err(format!("unsupported core::mem::zeroed type `{rustc_ty:?}`: null NonNull"));
        }
        if !concrete_zero.is_sized()
            || !concrete_zero.is_supported_v2_local()
            || concrete_zero.has_heap_handle_v2()
            || matches!(concrete_zero, ir::Ty::OverflowPair(_))
        {
            return Err(format!("unsupported core::mem::zeroed type {concrete_zero:?}"));
        }
        let (size, _) = concrete_zero.v2_layout().ok_or_else(|| {
            format!("instantiated zeroed type `{concrete_zero:?}` lacks v2 layout")
        })?;
        if size > isize::MAX as usize {
            return Err(format!(
                "instantiated zeroed type `{concrete_zero:?}` size {size} exceeds isize::MAX"
            ));
        }
        let layout = tcx
            .layout_of(mono_env.as_query_input(rustc_ty))
            .map_err(|err| format!("failed to compute layout for `{rustc_ty:?}`: {err}"))?;
        if layout.is_unsized() || layout.size.bytes() != size as u64 {
            return Err(format!(
                "instantiated zeroed::<{rustc_ty:?}> model layout disagrees with rustc"
            ));
        }
    }

    for sv_fty in &family.schema.size_of_val_tys {
        let concrete_pt = sv_fty.instantiate(&partial_ga)?;
        let rustc_ty = reconstruct_rustc_ty(tcx, &family.schema, &consts, instance.args, sv_fty)?;
        let rustc_ty = tcx
            .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(rustc_ty))
            .map_err(|_| format!("unnormalizable size_of_val type `{rustc_ty:?}`"))?;
        validate_closed_size_of_val_pointee(tcx, mono_env, rustc_ty, &concrete_pt)?;
    }

    for pt_fty in &family.schema.pointee_layout_tys {
        let concrete_pt = pt_fty.instantiate(&partial_ga)?;
        let rustc_ty = reconstruct_rustc_ty(tcx, &family.schema, &consts, instance.args, pt_fty)?;
        let rustc_ty = tcx
            .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(rustc_ty))
            .map_err(|_| format!("unnormalizable pointee layout type `{rustc_ty:?}`"))?;
        validate_closed_pointee_v2_layout(tcx, mono_env, rustc_ty, &concrete_pt, "core::ptr op")?;
    }

    for rp_fty in &family.schema.raw_ptr_pointee_tys {
        let concrete_pt = rp_fty.instantiate(&partial_ga)?;
        if !concrete_pt.is_supported_v2_pointee()
            && !matches!(&concrete_pt, ir::Ty::Slice { elem } if elem.is_sized_no_ref())
        {
            return Err(format!("unsupported raw-pointer op pointee type {concrete_pt:?}"));
        }
    }

    for src_fty in &family.schema.ptr_cast_src_tys {
        let concrete_src = src_fty.instantiate(&partial_ga)?;
        if !concrete_src.is_sized() && !matches!(concrete_src, ir::Ty::Slice { .. }) {
            return Err(format!("unsupported ptr::cast source pointee {concrete_src:?}"));
        }
    }

    for dst_fty in &family.schema.ptr_cast_dst_tys {
        let concrete_dst = dst_fty.instantiate(&partial_ga)?;
        if !concrete_dst.is_sized() {
            return Err(format!("unsupported unsized ptr::cast target {concrete_dst:?}"));
        }
    }

    for addr_fty in &family.schema.address_of_base_tys {
        let concrete_base = addr_fty.instantiate(&partial_ga)?;
        if concrete_base.has_raw_ptr_v2()
            || concrete_base.has_ref_v2()
            || concrete_base.has_heap_handle_v2()
        {
            return Err(format!(
                "Rvalue::AddressOf on type {concrete_base:?} containing pointers, references, or \
                 heap handles is unsupported in Profile v2"
            ));
        }
        if concrete_base.v2_layout().is_none() {
            return Err(format!(
                "Rvalue::AddressOf on type {concrete_base:?} without a Profile v2 layout is \
                 unsupported in Profile v2"
            ));
        }
    }

    let mut callees = Vec::with_capacity(family.schema.callees.len());
    let mut seen_callee_body_indices: BTreeMap<usize, String> = BTreeMap::new();
    for slot in &family.schema.callees {
        let expected_identity = match &slot.kind {
            CalleeSlotKind::Closed { expected_identity, .. } => {
                if let Ok(callee_local) = find_unique_local_callable_by_path(tcx, &slot.def_path) {
                    check_local_def_not_shadowing_external_crate(
                        tcx,
                        callee_local,
                        "family callee",
                    )?;
                } else if !find_sysroot_core_did(tcx, &slot.def_path)
                    .is_some_and(|did| crate::mir_shared::is_admitted_core_combinator(tcx, did))
                {
                    return Err(format!(
                        "cannot resolve closed family callee `{}`",
                        slot.def_path
                    ));
                }
                expected_identity.clone()
            }
            CalleeSlotKind::OpenFamily { callee_args, .. } => {
                let callee_local = find_unique_local_callable_by_path(tcx, &slot.def_path)?;
                check_local_def_not_shadowing_external_crate(tcx, callee_local, "family callee")?;
                let concrete_args = build_generic_args_from_family_schema(
                    tcx,
                    &family.schema,
                    &consts,
                    instance.args,
                    callee_args,
                )?;
                let resolved = crate::mono::resolve_concrete_instance(
                    tcx,
                    callee_local.to_def_id(),
                    concrete_args,
                    &slot.def_path,
                )?;
                format!("rust-path-v1::{}", instance_path(tcx, resolved))
            }
            CalleeSlotKind::TraitMethod {
                trait_def_path,
                is_local_trait,
                method_args,
                param_tys,
                ret_ty,
            } => {
                let trait_method_did = if *is_local_trait {
                    let local = find_unique_local_callable_by_path(tcx, &slot.def_path)?;
                    check_local_def_not_shadowing_external_crate(
                        tcx,
                        local,
                        "trait method callee",
                    )?;
                    let did = local.to_def_id();
                    let Some(trait_did) = tcx.trait_of_assoc(did) else {
                        return Err(format!(
                            "local trait callee `{}` is not a trait associated function",
                            slot.def_path
                        ));
                    };
                    if !trait_did.is_local()
                        || canonical_def_path(tcx, trait_did) != *trait_def_path
                        || tcx.trait_def(trait_did).safety != rustc_hir::Safety::Safe
                    {
                        return Err(format!(
                            "local trait callee `{}` failed trait identity/safety verification",
                            slot.def_path
                        ));
                    }
                    did
                } else {
                    resolve_allowlisted_core_trait_method(tcx, &slot.def_path, trait_def_path)?
                };
                let concrete_args = build_generic_args_from_family_schema(
                    tcx,
                    &family.schema,
                    &consts,
                    instance.args,
                    method_args,
                )?;
                check_args_not_shadowing_external_crate(
                    tcx,
                    concrete_args,
                    &format!("trait method `{}`", slot.def_path),
                )?;
                let resolved =
                    ty::Instance::try_resolve(tcx, mono_env, trait_method_did, concrete_args)
                        .map_err(|err| {
                            format!(
                                "failed to resolve trait method `{}` with args \
                                 `{concrete_args:?}`: {err:?}",
                                slot.def_path
                            )
                        })?
                        .ok_or_else(|| {
                            format!(
                                "trait method `{}` with args `{concrete_args:?}` did not resolve \
                                 to a concrete instance",
                                slot.def_path
                            )
                        })?;
                let ty::InstanceKind::Item(impl_did) = resolved.def else {
                    return Err(format!(
                        "trait method `{}` resolved to unsupported non-item instance `{:?}`",
                        slot.def_path, resolved.def
                    ));
                };
                let Some(impl_local) = impl_did.as_local() else {
                    return Err(format!(
                        "trait method `{}` resolved to non-local impl `{}` (requires a \
                         crate-local body in Program.bodies)",
                        slot.def_path,
                        instance_path(tcx, resolved)
                    ));
                };
                let impl_path = canonical_def_path(tcx, impl_did);
                check_local_def_not_shadowing_external_crate(
                    tcx,
                    impl_local,
                    "resolved trait impl",
                )?;
                check_unique_local_callable_path(tcx, impl_local, &impl_path)?;
                if tcx.is_foreign_item(impl_did)
                    || !matches!(tcx.def_kind(impl_did), DefKind::Fn | DefKind::AssocFn)
                    || tcx.intrinsic(impl_did).is_some()
                    || !tcx.is_mir_available(impl_did)
                {
                    return Err(format!(
                        "resolved trait impl `{impl_path}` is not an admissible crate-local MIR \
                         function"
                    ));
                }
                codegen_attrs(tcx, impl_local)?;
                if ctfe::def_requires_caller_location(tcx, impl_did) {
                    return Err(format!(
                        "resolved trait impl `{impl_path}` is #[track_caller], unsupported in \
                         family capture"
                    ));
                }
                let impl_sig_binder = tcx.fn_sig(impl_did).instantiate(tcx, resolved.args);
                let impl_sig_norm = tcx
                    .try_normalize_erasing_regions(mono_env, impl_sig_binder)
                    .map_err(|_| {
                        format!("failed to normalize resolved trait impl `{impl_path}` signature")
                    })?;
                let impl_sig = tcx.instantiate_bound_regions_with_erased(impl_sig_norm);
                if impl_sig.abi() != ExternAbi::Rust
                    || impl_sig.c_variadic()
                    || impl_sig.safety().is_unsafe()
                {
                    return Err(format!(
                        "resolved trait impl `{impl_path}` has unsupported ABI/safety ({:?}, \
                         unsafe={})",
                        impl_sig.abi(),
                        impl_sig.safety().is_unsafe()
                    ));
                }
                let expected_params = param_tys
                    .iter()
                    .map(|p| p.instantiate(&partial_ga))
                    .collect::<Result<Vec<_>, _>>()?;
                let expected_ret = ret_ty.instantiate(&partial_ga)?;
                let actual_params = impl_sig
                    .inputs()
                    .iter()
                    .map(|&t| extract_closed_ty(tcx, t))
                    .collect::<Result<Vec<_>, _>>()?;
                let actual_ret = extract_closed_ty(tcx, impl_sig.output())?;
                if actual_params != expected_params || actual_ret != expected_ret {
                    return Err(format!(
                        "resolved trait impl `{impl_path}` signature ({actual_params:?} -> \
                         {actual_ret:?}) disagrees with trait method schema ({expected_params:?} \
                         -> {expected_ret:?})"
                    ));
                }
                if is_uninstantiated_callable(tcx, impl_did) {
                    format!("rust-path-v1::{impl_path}")
                } else {
                    let verified = crate::mono::resolve_concrete_instance(
                        tcx,
                        impl_did,
                        resolved.args,
                        &impl_path,
                    )?;
                    format!("rust-path-v1::{}", instance_path(tcx, verified))
                }
            }
            CalleeSlotKind::CoreCombinator { combinator_args, .. } => {
                let comb_did = find_sysroot_core_did(tcx, &slot.def_path)
                    .filter(|&did| crate::mir_shared::is_admitted_core_combinator(tcx, did))
                    .ok_or_else(|| {
                        format!("unadmitted core combinator `{}` in family schema", slot.def_path)
                    })?;
                let concrete_args = build_generic_args_from_family_schema(
                    tcx,
                    &family.schema,
                    &consts,
                    instance.args,
                    combinator_args,
                )?;
                let resolved = crate::mono::resolve_concrete_instance(
                    tcx,
                    comb_did,
                    concrete_args,
                    &slot.def_path,
                )?;
                format!("rust-path-v1::{}", instance_path(tcx, resolved))
            }
            CalleeSlotKind::FnTraitCall { self_slot, .. } => {
                let decl = family.schema.tys.get(*self_slot).ok_or_else(|| {
                    format!("FnTraitCall self slot {self_slot} out of bounds")
                })?;
                let self_ty = instance
                    .args
                    .get(decl.rust_index as usize)
                    .and_then(|a| a.as_type())
                    .ok_or_else(|| format!("missing concrete Fn* receiver at slot {self_slot}"))?;
                let norm_self = tcx
                    .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(self_ty))
                    .map_err(|_| format!("unnormalizable Fn* receiver `{self_ty:?}`"))?;
                match *norm_self.kind() {
                    ty::Closure(c_def, c_args) => {
                        let (_, parent_fn) = crate::extract::check_plain_closure_def(tcx, c_def)?;
                        if is_uninstantiated_callable(tcx, parent_fn.to_def_id()) {
                            format!("rust-path-v1::{}", canonical_def_path(tcx, c_def))
                        } else {
                            let inst = ty::Instance {
                                def: ty::InstanceKind::Item(c_def),
                                args: c_args,
                            };
                            format!("rust-path-v1::{}", instance_path(tcx, inst))
                        }
                    }
                    ty::FnDef(fn_did, fn_args) => {
                        let inst = crate::mono::resolve_concrete_instance(
                            tcx,
                            fn_did,
                            fn_args,
                            &canonical_def_path(tcx, fn_did),
                        )?;
                        format!("rust-path-v1::{}", instance_path(tcx, inst))
                    }
                    _ => {
                        return Err(format!(
                            "unsupported concrete Fn* receiver `{norm_self:?}` in GenArgs \
                             extraction"
                        ));
                    }
                }
            }
        };
        let id = callee_def_ids(&expected_identity).ok_or_else(|| {
            format!("missing DefId mapping for family callee `{expected_identity}`")
        })?;
        if let Some(prev_ident) = seen_callee_body_indices.get(&id)
            && prev_ident != &expected_identity
        {
            return Err(format!(
                "distinct family callees `{prev_ident}` and `{expected_identity}` mapped to the \
                 same body index {id}"
            ));
        }
        seen_callee_body_indices.insert(id, expected_identity);
        callees.push(id);
    }

    let inst_name = format!("rust-path-v1::{}", instance_path(tcx, instance));

    finalize_session_ctfe_audit(tcx)?;

    let gen_args = FamilyGenArgs { tys, consts, layouts, enum_layouts, callees, inst_name };
    let _ = family.instantiate_concrete(&gen_args)?;

    Ok(gen_args)
}

/// Validate a base-local (or dereferenced pointee) type for `Rvalue::AddressOf`
/// against `Trusted.MirSemantics.{evalAddressOfRvalueV2, placeAddrV2}` and
/// `promoteLocalToMemory`:
/// - fails closed whenever the type statically contains pointers, references,
///   or heap handles, or lacks a Profile v2 layout (e.g. non-struct tuples);
/// - returns `Ok(true)` when a generic parameter requires `hyp_<slug>` to gate
///   on `tyHasPtrOrRefLeafV2 = false`, `tyHasHeapHandleV2 = false`, and
///   `(layoutOfTyV2 _).isSome = true`;
/// - returns `Ok(false)` when admissibility holds statically without extra
///   hypotheses.
fn check_address_of_base_ty(ty: &FamilyTy) -> Result<bool, String> {
    match ty {
        FamilyTy::Concrete(inner) => {
            if inner.has_raw_ptr_v2() || inner.has_ref_v2() || inner.has_heap_handle_v2() {
                return Err(format!(
                    "Rvalue::AddressOf on type `{inner:?}` containing pointers, references, or \
                     heap handles is unsupported in family capture"
                ));
            }
            if inner.v2_layout().is_none() {
                return Err(format!(
                    "Rvalue::AddressOf on type `{inner:?}` without a Profile v2 layout is \
                     unsupported in family capture"
                ));
            }
            Ok(false)
        }
        FamilyTy::Param(_) => Ok(true),
        FamilyTy::Ref { .. }
        | FamilyTy::RawPtr { .. }
        | FamilyTy::Box(_)
        | FamilyTy::Vec(_)
        | FamilyTy::Option(_) => {
            Err(format!(
                "Rvalue::AddressOf on pointer, reference, or heap-handle type `{ty:?}` is \
                 unsupported in family capture"
            ))
        }
        FamilyTy::Tuple(_) => Err(format!(
            "Rvalue::AddressOf on tuple type `{ty:?}` without a Profile v2 layout is unsupported \
             in family capture"
        )),
        FamilyTy::Slice(_) => Err(format!(
            "Rvalue::AddressOf on unsized slice type `{ty:?}` is unsupported in family capture"
        )),
        FamilyTy::Array { elem, .. } => {
            let elem_needs_hyp = check_address_of_base_ty(elem)?;
            Ok(elem_needs_hyp || ty.has_param())
        }
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            let mut needs_hyp = false;
            for f in fields {
                needs_hyp |= check_address_of_base_ty(f)?;
            }
            Ok(needs_hyp)
        }
    }
}

fn resolve_family_enum_did(tcx: TyCtxt<'_>, kind: &FamilyEnumKind) -> Result<DefId, String> {
    match kind {
        FamilyEnumKind::Local { def_path, .. } => {
            let local = find_local_enum_by_path(tcx, def_path)?
                .ok_or_else(|| format!("missing local enum `{def_path}`"))?;
            Ok(local.to_def_id())
        }
        FamilyEnumKind::CoreOption => tcx
            .lang_items()
            .option_type()
            .ok_or_else(|| "missing `Option` lang item during reconstruction".to_owned()),
        FamilyEnumKind::CoreResult => find_sysroot_core_did(tcx, "core::result::Result")
            .ok_or_else(|| "missing `core::result::Result` during reconstruction".to_owned()),
        FamilyEnumKind::CoreControlFlow => {
            find_sysroot_core_did(tcx, "core::ops::control_flow::ControlFlow").ok_or_else(|| {
                "missing `core::ops::control_flow::ControlFlow` during reconstruction".to_owned()
            })
        }
    }
}

fn is_family_adt_option_of(opt_ty: &FamilyTy, inner: &FamilyTy) -> bool {
    match opt_ty {
        FamilyTy::AdtEnum { variants, .. } => match variants.as_slice() {
            [FamilyTy::Struct { fields: none_fs, .. }, FamilyTy::Struct { fields: some_fs, .. }] => {
                none_fs.is_empty() && some_fs.as_slice() == [inner.clone()]
            }
            _ => false,
        },
        FamilyTy::Concrete(c_opt) => match inner {
            FamilyTy::Concrete(c_inner) => c_opt.adt_option_payload() == Some(c_inner),
            _ => false,
        },
        _ => false,
    }
}

fn find_sysroot_core_did(tcx: TyCtxt<'_>, target_path: &str) -> Option<DefId> {
    let core_crate = crate::mir_shared::sysroot_core_crate(tcx)?;
    for item in tcx.all_diagnostic_items(()).name_to_id.values() {
        if item.krate == core_crate && core_def_path(tcx, *item).as_deref() == Some(target_path) {
            return Some(*item);
        }
    }
    // Also search inherent/trait associated methods on well-known sysroot
    // `core` ADTs (`Option`, `Result`, `ControlFlow`, `Ordering`) so
    // auto-admitted pure safe `core` methods resolve without needing a
    // diagnostic item.
    let seed_adts: Vec<DefId> = [
        tcx.lang_items().option_type(),
        tcx.lang_items().get(rustc_hir::LangItem::OrderingEnum),
        tcx.get_diagnostic_item(rustc_span::sym::Result),
        tcx.get_diagnostic_item(rustc_span::sym::ControlFlow),
    ]
    .into_iter()
    .flatten()
    .filter(|did| did.krate == core_crate)
    .collect();
    for adt_did in seed_adts {
        for &impl_did in tcx.inherent_impls(adt_did) {
            for &assoc_did in tcx.associated_item_def_ids(impl_did) {
                if core_def_path(tcx, assoc_did).as_deref() == Some(target_path) {
                    return Some(assoc_did);
                }
            }
        }
    }
    None
}

fn is_allowlisted_core_trait_method(core_path: &str, fn_args: ty::GenericArgsRef<'_>) -> bool {
    match core_path {
        "core::cmp::PartialEq::eq"
        | "core::convert::From::from"
        | "core::convert::Into::into"
        | "core::ops::arith::Add::add"
        | "core::ops::arith::Sub::sub"
        | "core::ops::arith::Mul::mul" => {
            fn_args.len() == 2 && fn_args[0].as_type().is_some() && fn_args[1].as_type().is_some()
        }
        "core::clone::Clone::clone"
        | "core::default::Default::default"
        | "core::ops::arith::Neg::neg"
        | "core::iter::traits::iterator::Iterator::next" => {
            fn_args.len() == 1 && fn_args[0].as_type().is_some()
        }
        _ => false,
    }
}

fn resolve_allowlisted_core_trait_method(
    tcx: TyCtxt<'_>,
    method_path: &str,
    expected_trait_path: &str,
) -> Result<DefId, String> {
    let core_crate = crate::mir_shared::sysroot_core_crate(tcx)
        .ok_or_else(|| format!("missing sysroot `core` crate while resolving `{method_path}`"))?;
    let (trait_did, method_did) = match (method_path, expected_trait_path) {
        ("core::cmp::PartialEq::eq", "core::cmp::PartialEq") => {
            let trait_did = tcx
                .lang_items()
                .get(rustc_hir::LangItem::PartialEq)
                .ok_or_else(|| "missing `PartialEq` lang item".to_owned())?;
            let method_did = tcx
                .get_diagnostic_item(rustc_span::sym::cmp_partialeq_eq)
                .ok_or_else(|| "missing `core::cmp::PartialEq::eq` diagnostic item".to_owned())?;
            (trait_did, method_did)
        }
        ("core::clone::Clone::clone", "core::clone::Clone") => {
            let trait_did = tcx
                .get_diagnostic_item(rustc_span::Symbol::intern("Clone"))
                .ok_or_else(|| "missing `Clone` diagnostic item".to_owned())?;
            let method_did = tcx
                .associated_item_def_ids(trait_did)
                .iter()
                .copied()
                .find(|did| core_def_path(tcx, *did).as_deref() == Some("core::clone::Clone::clone"))
                .ok_or_else(|| "missing `core::clone::Clone::clone` method".to_owned())?;
            (trait_did, method_did)
        }
        (
            "core::convert::From::from"
            | "core::convert::Into::into"
            | "core::ops::arith::Add::add"
            | "core::ops::arith::Sub::sub"
            | "core::ops::arith::Mul::mul"
            | "core::ops::arith::Neg::neg"
            | "core::default::Default::default"
            | "core::iter::traits::iterator::Iterator::next",
            "core::convert::From"
            | "core::convert::Into"
            | "core::ops::arith::Add"
            | "core::ops::arith::Sub"
            | "core::ops::arith::Mul"
            | "core::ops::arith::Neg"
            | "core::default::Default"
            | "core::iter::traits::iterator::Iterator",
        ) => {
            let trait_did = find_sysroot_core_did(tcx, expected_trait_path)
                .ok_or_else(|| format!("missing sysroot trait `{expected_trait_path}`"))?;
            let method_did = tcx
                .associated_item_def_ids(trait_did)
                .iter()
                .copied()
                .find(|did| core_def_path(tcx, *did).as_deref() == Some(method_path))
                .ok_or_else(|| format!("missing sysroot trait method `{method_path}`"))?;
            (trait_did, method_did)
        }
        _ => {
            return Err(format!(
                "sysroot trait method `{method_path}` (trait `{expected_trait_path}`) is not \
                 allowlisted in family capture"
            ));
        }
    };
    if trait_did.is_local()
        || trait_did.krate != core_crate
        || method_did.is_local()
        || method_did.krate != core_crate
        || tcx.trait_of_assoc(method_did) != Some(trait_did)
        || core_def_path(tcx, trait_did).as_deref() != Some(expected_trait_path)
        || core_def_path(tcx, method_did).as_deref() != Some(method_path)
        || tcx.trait_def(trait_did).safety != rustc_hir::Safety::Safe
    {
        return Err(format!(
            "resolved sysroot trait method `{method_path}` failed sysroot/safety verification"
        ));
    }
    Ok(method_did)
}

fn build_generic_args_from_family_schema<'tcx>(
    tcx: TyCtxt<'tcx>,
    schema: &FamilySchema,
    inst_consts: &[FamilyConstVal],
    parent_args: ty::GenericArgsRef<'tcx>,
    generic_args: &[FamilyGenericArg],
) -> Result<ty::GenericArgsRef<'tcx>, String> {
    let mut args = Vec::with_capacity(generic_args.len());
    for arg in generic_args {
        match arg {
            FamilyGenericArg::LifetimeErased => args.push(tcx.lifetimes.re_erased.into()),
            FamilyGenericArg::Type(fty) => {
                args.push(reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, fty)?.into())
            }
            FamilyGenericArg::LocalZeroVariantEnum { def_path } => {
                let enum_local = find_local_enum_by_path(tcx, def_path)?
                    .ok_or_else(|| format!("missing local zero-variant enum `{def_path}`"))?;
                let adt = tcx.adt_def(enum_local.to_def_id());
                args.push(ty::Ty::new_adt(tcx, adt, ty::List::empty()).into());
            }
            FamilyGenericArg::CoreEnum { kind, args: nested } => {
                let adt_did = resolve_family_enum_did(tcx, kind)?;
                let adt = tcx.adt_def(adt_did);
                let nested_args = build_generic_args_from_family_schema(
                    tcx,
                    schema,
                    inst_consts,
                    parent_args,
                    nested,
                )?;
                args.push(ty::Ty::new_adt(tcx, adt, nested_args).into());
            }
            FamilyGenericArg::Const(fconst, kind) => {
                let ct = match fconst {
                    FamilyConst::Concrete(lit) => {
                        let ConstLit::Scalar { bits } = *lit else {
                            return Err(format!(
                                "non-scalar concrete const arg `{lit:?}` in layout reconstruction"
                            ));
                        };
                        let const_ty = reconstruct_ir_ty(tcx, &kind.to_ir_ty())?;
                        let mono_env = TypingEnv::fully_monomorphized();
                        let layout =
                            tcx.layout_of(mono_env.as_query_input(const_ty)).map_err(|err| {
                                format!(
                                    "failed to compute const arg layout for `{const_ty:?}`: {err}"
                                )
                            })?;
                        if layout.size.truncate(bits) != bits {
                            return Err(format!(
                                "const arg bits {bits:#x} exceed `{const_ty:?}` width"
                            ));
                        }
                        if matches!(kind, ConstParamKind::Bool) && bits > 1 {
                            return Err(format!("boolean const arg bits {bits} out of range"));
                        }
                        if matches!(kind, ConstParamKind::Char)
                            && u32::try_from(bits).ok().and_then(char::from_u32).is_none()
                        {
                            return Err(format!(
                                "char const arg bits {bits} is not a valid Unicode scalar"
                            ));
                        }
                        ty::Const::from_bits(tcx, bits, mono_env, const_ty)
                    }
                    FamilyConst::Expr { expr, kind: expr_kind } => {
                        let val = expr.eval_with_consts(inst_consts)?;
                        let ConstLit::Scalar { bits } = expr_kind.encode_const_lit(val)? else {
                            return Err("non-scalar const expr in layout reconstruction".to_owned());
                        };
                        let const_ty = reconstruct_ir_ty(tcx, &kind.to_ir_ty())?;
                        let mono_env = TypingEnv::fully_monomorphized();
                        ty::Const::from_bits(tcx, bits, mono_env, const_ty)
                    }
                    FamilyConst::ConstParam { slot, kind: param_kind } => {
                        if param_kind != kind {
                            return Err(format!(
                                "const slot {slot} kind `{param_kind:?}` disagrees with ADT \
                                 parameter kind `{kind:?}` during layout reconstruction"
                            ));
                        }
                        let decl = schema.consts.get(*slot).ok_or_else(|| {
                            format!("const slot {slot} out of bounds during layout reconstruction")
                        })?;
                        parent_args
                            .get(decl.rust_index as usize)
                            .and_then(|a| a.as_const())
                            .ok_or_else(|| format!("missing concrete const arg at slot {slot}"))?
                    }
                };
                args.push(ct.into());
            }
        }
    }
    Ok(tcx.mk_args(&args))
}

fn reconstruct_rustc_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    schema: &FamilySchema,
    inst_consts: &[FamilyConstVal],
    parent_args: ty::GenericArgsRef<'tcx>,
    fty: &FamilyTy,
) -> Result<ty::Ty<'tcx>, String> {
    match fty {
        FamilyTy::Concrete(inner) => reconstruct_ir_ty(tcx, inner),
        FamilyTy::Param(slot) => {
            let decl = schema.tys.get(*slot).ok_or_else(|| {
                format!("type slot {slot} out of bounds during layout reconstruction")
            })?;
            parent_args
                .get(decl.rust_index as usize)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type arg at slot {slot}"))
        }
        FamilyTy::Ref { mutability, pointee } => {
            let pt = reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, pointee)?;
            let mutbl = mutability_to_ast(*mutability)?;
            Ok(ty::Ty::new_ref(tcx, tcx.lifetimes.re_erased, pt, mutbl))
        }
        FamilyTy::RawPtr { mutability, pointee } => {
            let pt = reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, pointee)?;
            let mutbl = mutability_to_ast(*mutability)?;
            Ok(ty::Ty::new_ptr(tcx, pt, mutbl))
        }
        FamilyTy::Slice(elem) => {
            let el = reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, elem)?;
            Ok(ty::Ty::new_slice(tcx, el))
        }
        FamilyTy::Array { elem, len } => {
            let el = reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, elem)?;
            let n = match len {
                FamilyArrayLen::Concrete(n) => *n as u64,
                FamilyArrayLen::ConstParam(slot) => {
                    let &v = inst_consts.get(*slot).ok_or_else(|| {
                        format!("const slot {slot} out of bounds in array reconstruction")
                    })?;
                    v.to_u64().ok_or_else(|| format!("invalid array len {v}"))?
                }
                FamilyArrayLen::Expr(expr) => {
                    let v = expr.eval_with_consts(inst_consts)?;
                    v.to_u64().ok_or_else(|| format!("invalid array len expr {v}"))?
                }
            };
            Ok(ty::Ty::new_array(tcx, el, n))
        }
        FamilyTy::Tuple(fields) => {
            let mut elems = Vec::with_capacity(fields.len());
            for f in fields {
                elems.push(reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, f)?);
            }
            Ok(ty::Ty::new_tup(tcx, &elems))
        }
        FamilyTy::Box(inner) => {
            let pt = reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, inner)?;
            reconstruct_box_ty(tcx, pt)
        }
        FamilyTy::Vec(elem) => {
            let el = reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, elem)?;
            reconstruct_vec_ty(tcx, el)
        }
        FamilyTy::Option(elem) => {
            let did = tcx
                .lang_items()
                .option_type()
                .ok_or_else(|| "missing `Option` lang item during reconstruction".to_owned())?;
            let inner = reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, elem)?;
            Ok(ty::Ty::new_adt(tcx, tcx.adt_def(did), tcx.mk_args(&[inner.into()])))
        }
        FamilyTy::Struct { layout_slot, fields } => {
            let slot_decl = schema.layouts.get(*layout_slot).ok_or_else(|| {
                format!("layout slot {layout_slot} out of bounds in reconstruction")
            })?;
            match &slot_decl.target {
                LayoutSlotTarget::LocalStruct { def_path, .. } => {
                    let adt_local = find_local_struct_by_path(tcx, def_path)?
                        .ok_or_else(|| format!("missing local struct `{def_path}`"))?;
                    let adt = tcx.adt_def(adt_local.to_def_id());
                    let args = build_generic_args_from_family_schema(
                        tcx,
                        schema,
                        inst_consts,
                        parent_args,
                        &slot_decl.generic_args,
                    )?;
                    Ok(ty::Ty::new_adt(tcx, adt, args))
                }
                LayoutSlotTarget::LocalClosure { def_path } => {
                    let closure_local = find_unique_local_callable_by_path(tcx, def_path)?;
                    let closure_parent_args = build_generic_args_from_family_schema(
                        tcx,
                        schema,
                        inst_consts,
                        parent_args,
                        &slot_decl.generic_args,
                    )?;
                    let inst_ty = tcx.type_of(closure_local).instantiate(tcx, closure_parent_args);
                    tcx.try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), inst_ty)
                        .map_err(|_| format!("unnormalizable reconstructed closure `{def_path}`"))
                }
                LayoutSlotTarget::SyntheticTuple => {
                    let mut elems = Vec::with_capacity(fields.len());
                    for f in fields {
                        elems.push(reconstruct_rustc_ty(tcx, schema, inst_consts, parent_args, f)?);
                    }
                    Ok(ty::Ty::new_tup(tcx, &elems))
                }
                LayoutSlotTarget::EnumVariant { .. } => {
                    Err("enum variant layout slot is not a standalone rustc type".into())
                }
            }
        }
        FamilyTy::AdtEnum { enum_layout_slot, .. } => {
            let eslot = schema.enum_layouts.get(*enum_layout_slot).ok_or_else(|| {
                format!("enum layout slot {enum_layout_slot} out of bounds in reconstruction")
            })?;
            let adt_did = resolve_family_enum_did(tcx, &eslot.kind)?;
            let adt = tcx.adt_def(adt_did);
            let args = build_generic_args_from_family_schema(
                tcx,
                schema,
                inst_consts,
                parent_args,
                &eslot.generic_args,
            )?;
            Ok(ty::Ty::new_adt(tcx, adt, args))
        }
    }
}

fn is_family_array_eq_elem_supported(ty: &FamilyTy) -> bool {
    match ty {
        FamilyTy::Concrete(c) => c.is_array_eq_elem_supported(),
        FamilyTy::Array { elem, .. } => is_family_array_eq_elem_supported(elem),
        _ => false,
    }
}

fn find_local_enum_by_path(tcx: TyCtxt<'_>, path: &str) -> Result<Option<LocalDefId>, String> {
    let mut found = None;
    for def in tcx.iter_local_def_id() {
        if tcx.def_kind(def) == DefKind::Enum && canonical_def_path(tcx, def.to_def_id()) == path {
            if found.is_some() {
                return Err(format!("ambiguous crate-local enum path `{path}`"));
            }
            found = Some(def);
        }
    }
    Ok(found)
}

fn reconstruct_box_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    inner: ty::Ty<'tcx>,
) -> Result<ty::Ty<'tcx>, String> {
    let box_did = tcx
        .lang_items()
        .owned_box()
        .ok_or_else(|| "missing `owned_box` lang item during reconstruction".to_owned())?;
    let adt = tcx.adt_def(box_did);
    let generics = tcx.generics_of(box_did);
    let mut args = vec![inner.into()];
    if generics.own_params.len() >= 2 {
        let alloc_param = &generics.own_params[1];
        let alloc_ty = tcx
            .try_normalize_erasing_regions(
                TypingEnv::fully_monomorphized(),
                tcx.type_of(alloc_param.def_id).instantiate_identity(),
            )
            .map_err(|_| "unnormalizable Box allocator default".to_owned())?;
        args.push(alloc_ty.into());
    }
    Ok(ty::Ty::new_adt(tcx, adt, tcx.mk_args(&args)))
}

fn reconstruct_vec_ty<'tcx>(tcx: TyCtxt<'tcx>, elem: ty::Ty<'tcx>) -> Result<ty::Ty<'tcx>, String> {
    let vec_did = tcx
        .get_diagnostic_item(rustc_span::sym::Vec)
        .filter(|&did| is_sysroot_alloc_path(tcx, did, "alloc::vec::Vec"))
        .ok_or_else(|| {
            "missing `alloc::vec::Vec` diagnostic item during reconstruction".to_owned()
        })?;
    let adt = tcx.adt_def(vec_did);
    let generics = tcx.generics_of(vec_did);
    let mut args = vec![elem.into()];
    if generics.own_params.len() >= 2 {
        let alloc_param = &generics.own_params[1];
        let alloc_ty = tcx
            .try_normalize_erasing_regions(
                TypingEnv::fully_monomorphized(),
                tcx.type_of(alloc_param.def_id).instantiate_identity(),
            )
            .map_err(|_| "unnormalizable Vec allocator default".to_owned())?;
        args.push(alloc_ty.into());
    }
    Ok(ty::Ty::new_adt(tcx, adt, tcx.mk_args(&args)))
}

/// Refuse a generic enum instantiation id that a local definition, a
/// synthetic struct, or a different keyed enum shares
/// ([`ir::check_enum_instance_ids`]), as concrete capture does.
fn check_keyed_enums(
    keyed_enums: &[ir::KeyedEnum],
    local_struct_ids: &BTreeSet<u32>,
    local_enum_ids: &BTreeSet<u32>,
    synthetics: &[&StructTy],
) -> Result<(), String> {
    let reserved: BTreeSet<u32> = local_struct_ids
        .iter()
        .chain(local_enum_ids)
        .copied()
        .chain(synthetics.iter().map(|sty| sty.layout().id()))
        .collect();
    ir::check_enum_instance_ids(keyed_enums, &reserved)
}

fn ensure_reconstructible_generic_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    layouts: &[LayoutSlot],
    enum_layouts: &[EnumLayoutSlot],
    generic_args: &[FamilyGenericArg],
) -> Result<(), String> {
    for arg in generic_args {
        match arg {
            FamilyGenericArg::LifetimeErased => {}
            FamilyGenericArg::Type(fty) => {
                ensure_reconstructible_family_ty(tcx, layouts, enum_layouts, fty)?;
            }
            FamilyGenericArg::LocalZeroVariantEnum { def_path } => {
                let _ = find_local_enum_by_path(tcx, def_path)?
                    .ok_or_else(|| format!("missing local zero-variant enum `{def_path}`"))?;
            }
            FamilyGenericArg::CoreEnum { kind, args } => {
                let _ = resolve_family_enum_did(tcx, kind)?;
                ensure_reconstructible_generic_args(tcx, layouts, enum_layouts, args)?;
            }
            FamilyGenericArg::Const(_, kind) => {
                let _ = reconstruct_ir_ty(tcx, &kind.to_ir_ty())?;
            }
        }
    }
    Ok(())
}

pub(super) fn ensure_reconstructible_family_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    layouts: &[LayoutSlot],
    enum_layouts: &[EnumLayoutSlot],
    fty: &FamilyTy,
) -> Result<(), String> {
    match fty {
        FamilyTy::Concrete(inner) => {
            let _ = reconstruct_ir_ty(tcx, inner)?;
            Ok(())
        }
        FamilyTy::Param(_) => Ok(()),
        FamilyTy::Ref { pointee, .. }
        | FamilyTy::RawPtr { pointee, .. }
        | FamilyTy::Box(pointee) => {
            ensure_reconstructible_family_ty(tcx, layouts, enum_layouts, pointee)
        }
        FamilyTy::Slice(elem)
        | FamilyTy::Array { elem, .. }
        | FamilyTy::Vec(elem)
        | FamilyTy::Option(elem) => {
            ensure_reconstructible_family_ty(tcx, layouts, enum_layouts, elem)
        }
        FamilyTy::Tuple(fields) => {
            for field in fields {
                ensure_reconstructible_family_ty(tcx, layouts, enum_layouts, field)?;
            }
            Ok(())
        }
        FamilyTy::Struct { layout_slot, fields } => {
            let slot_decl = layouts.get(*layout_slot).ok_or_else(|| {
                format!("layout slot {layout_slot} out of bounds in reconstruction")
            })?;
            match &slot_decl.target {
                LayoutSlotTarget::LocalStruct { def_path, .. } => {
                    let _ = find_local_struct_by_path(tcx, def_path)?
                        .ok_or_else(|| format!("missing local struct `{def_path}`"))?;
                    ensure_reconstructible_generic_args(
                        tcx,
                        layouts,
                        enum_layouts,
                        &slot_decl.generic_args,
                    )
                }
                LayoutSlotTarget::LocalClosure { def_path } => {
                    let _ = find_unique_local_callable_by_path(tcx, def_path)?;
                    ensure_reconstructible_generic_args(
                        tcx,
                        layouts,
                        enum_layouts,
                        &slot_decl.generic_args,
                    )
                }
                LayoutSlotTarget::SyntheticTuple => {
                    for field in fields {
                        ensure_reconstructible_family_ty(tcx, layouts, enum_layouts, field)?;
                    }
                    Ok(())
                }
                LayoutSlotTarget::EnumVariant { .. } => {
                    Err("enum variant layout slot is not a standalone rustc type".into())
                }
            }
        }
        FamilyTy::AdtEnum { enum_layout_slot, .. } => {
            let eslot = enum_layouts.get(*enum_layout_slot).ok_or_else(|| {
                format!("enum layout slot {enum_layout_slot} out of bounds in reconstruction")
            })?;
            let _ = resolve_family_enum_did(tcx, &eslot.kind)?;
            ensure_reconstructible_generic_args(tcx, layouts, enum_layouts, &eslot.generic_args)
        }
    }
}

fn mutability_to_ast(mutability: ir::Mutability) -> Result<AstMutability, String> {
    match mutability {
        ir::Mutability::Shared => Ok(AstMutability::Not),
        ir::Mutability::Mut => Ok(AstMutability::Mut),
        #[allow(unreachable_patterns)]
        other => Err(format!("unsupported mutability `{other:?}` in family reconstruction")),
    }
}

fn int_ty_to_rustc<'tcx>(tcx: TyCtxt<'tcx>, ity: IntTy) -> Result<ty::Ty<'tcx>, String> {
    Ok(match (ity.width, ity.signed) {
        (IntWidth::Isize, true) => tcx.types.isize,
        (IntWidth::I8, true) => tcx.types.i8,
        (IntWidth::I16, true) => tcx.types.i16,
        (IntWidth::I32, true) => tcx.types.i32,
        (IntWidth::I64, true) => tcx.types.i64,
        (IntWidth::I128, true) => tcx.types.i128,
        (IntWidth::Isize, false) => tcx.types.usize,
        (IntWidth::I8, false) => tcx.types.u8,
        (IntWidth::I16, false) => tcx.types.u16,
        (IntWidth::I32, false) => tcx.types.u32,
        (IntWidth::I64, false) => tcx.types.u64,
        (IntWidth::I128, false) => tcx.types.u128,
        #[allow(unreachable_patterns)]
        (width, _) => {
            return Err(format!("unsupported integer width `{width:?}` in family reconstruction"));
        }
    })
}

fn reconstruct_lifetime_only_local_adt<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    kind_label: &str,
    id: u32,
) -> Result<ty::Ty<'tcx>, String> {
    let generics = tcx.generics_of(did);
    if generics.parent.is_some()
        || generics
            .own_params
            .iter()
            .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime))
    {
        return Err(format!(
            "cannot reconstruct generic concrete {kind_label} id {id} without substs"
        ));
    }
    let args = tcx.mk_args_from_iter(
        generics.own_params.iter().map(|_| ty::GenericArg::from(tcx.lifetimes.re_erased)),
    );
    Ok(ty::Ty::new_adt(tcx, tcx.adt_def(did), args))
}

fn reconstruct_ir_ty<'tcx>(tcx: TyCtxt<'tcx>, ty_ir: &ir::Ty) -> Result<ty::Ty<'tcx>, String> {
    Ok(match ty_ir {
        ir::Ty::Bool => tcx.types.bool,
        ir::Ty::Char => tcx.types.char,
        ir::Ty::Ordering => {
            let did = tcx
                .lang_items()
                .get(rustc_hir::LangItem::OrderingEnum)
                .ok_or_else(|| "missing `Ordering` lang item during reconstruction".to_owned())?;
            ty::Ty::new_adt(tcx, tcx.adt_def(did), ty::List::empty())
        }
        ir::Ty::Unit => tcx.types.unit,
        ir::Ty::Never => tcx.types.never,
        ir::Ty::Str => tcx.types.str_,
        ir::Ty::FmtFormatter => {
            let debug_did = tcx
                .get_diagnostic_item(rustc_span::sym::Debug)
                .ok_or_else(|| "missing `core::fmt::Debug` diagnostic item".to_owned())?;
            let fmt_fn = tcx
                .associated_item_def_ids(debug_did)
                .iter()
                .copied()
                .find(|&d| tcx.item_name(d).as_str() == "fmt")
                .ok_or_else(|| "missing `core::fmt::Debug::fmt`".to_owned())?;
            let sig = tcx.fn_sig(fmt_fn).skip_binder().skip_binder();
            let ty::Ref(_, fmt_ty, _) = *sig.inputs()[1].kind() else {
                return Err("unexpected `core::fmt::Debug::fmt` formatter parameter".to_owned());
            };
            tcx.erase_and_anonymize_regions(fmt_ty)
        }
        ir::Ty::Simd { .. } => {
            return Err("SIMD vector types are unsupported in family reconstruction".to_owned());
        }
        ir::Ty::Int(ity) => int_ty_to_rustc(tcx, *ity)?,
        ir::Ty::NonZero(ity) => {
            let did = tcx
                .get_diagnostic_item(rustc_span::Symbol::intern("NonZero"))
                .filter(|&d| {
                    matches!(
                        core_def_path(tcx, d).as_deref(),
                        Some("core::num::nonzero::NonZero" | "core::num::NonZero")
                    )
                })
                .ok_or_else(|| {
                    "missing `core::num::NonZero` item during reconstruction".to_owned()
                })?;
            let inner = int_ty_to_rustc(tcx, *ity)?;
            ty::Ty::new_adt(tcx, tcx.adt_def(did), tcx.mk_args(&[inner.into()]))
        }
        ir::Ty::Float { width } => match width {
            ir::FloatWidth::F32 => tcx.types.f32,
            ir::FloatWidth::F64 => tcx.types.f64,
            #[allow(unreachable_patterns)]
            other => {
                return Err(format!(
                    "unsupported float width `{other:?}` in family reconstruction"
                ));
            }
        },
        ir::Ty::FnDef { .. } | ir::Ty::FnPtr { .. } => {
            return Err(
                "fn item and fn pointer types cannot be reconstructed in generic families".into(),
            );
        }
        ir::Ty::OverflowPair(ity) => {
            ty::Ty::new_tup(tcx, &[int_ty_to_rustc(tcx, *ity)?, tcx.types.bool])
        }
        ir::Ty::Option { elem } => {
            let did = tcx
                .lang_items()
                .get(rustc_hir::LangItem::Option)
                .ok_or_else(|| "missing `Option` lang item during reconstruction".to_owned())?;
            let inner = reconstruct_ir_ty(tcx, elem)?;
            ty::Ty::new_adt(tcx, tcx.adt_def(did), tcx.mk_args(&[inner.into()]))
        }
        ir::Ty::Range { elem } => {
            let did = tcx
                .lang_items()
                .get(rustc_hir::LangItem::Range)
                .ok_or_else(|| "missing `Range` lang item during reconstruction".to_owned())?;
            let inner = reconstruct_ir_ty(tcx, elem)?;
            ty::Ty::new_adt(tcx, tcx.adt_def(did), tcx.mk_args(&[inner.into()]))
        }
        ir::Ty::RangeFrom { elem } => {
            let did = tcx
                .lang_items()
                .get(rustc_hir::LangItem::RangeFrom)
                .ok_or_else(|| "missing `RangeFrom` lang item during reconstruction".to_owned())?;
            let inner = reconstruct_ir_ty(tcx, elem)?;
            ty::Ty::new_adt(tcx, tcx.adt_def(did), tcx.mk_args(&[inner.into()]))
        }
        ir::Ty::RangeTo { elem } => {
            let did = tcx
                .lang_items()
                .get(rustc_hir::LangItem::RangeTo)
                .ok_or_else(|| "missing `RangeTo` lang item during reconstruction".to_owned())?;
            let inner = reconstruct_ir_ty(tcx, elem)?;
            ty::Ty::new_adt(tcx, tcx.adt_def(did), tcx.mk_args(&[inner.into()]))
        }
        ir::Ty::Tuple { fields } => {
            let mut elems = Vec::with_capacity(fields.len());
            for f in fields {
                elems.push(reconstruct_ir_ty(tcx, f)?);
            }
            ty::Ty::new_tup(tcx, &elems)
        }
        ir::Ty::Array { elem, len } => {
            ty::Ty::new_array(tcx, reconstruct_ir_ty(tcx, elem)?, *len as u64)
        }
        ir::Ty::Slice { elem } => ty::Ty::new_slice(tcx, reconstruct_ir_ty(tcx, elem)?),
        ir::Ty::Ref { mutability, pointee } => {
            let mutbl = mutability_to_ast(*mutability)?;
            ty::Ty::new_ref(tcx, tcx.lifetimes.re_erased, reconstruct_ir_ty(tcx, pointee)?, mutbl)
        }
        ir::Ty::RawPtr { mutability, pointee } => {
            let mutbl = mutability_to_ast(*mutability)?;
            ty::Ty::new_ptr(tcx, reconstruct_ir_ty(tcx, pointee)?, mutbl)
        }
        ir::Ty::Box { pointee } => {
            let inner = reconstruct_ir_ty(tcx, pointee)?;
            reconstruct_box_ty(tcx, inner)?
        }
        ir::Ty::Vec { elem } => {
            let inner = reconstruct_ir_ty(tcx, elem)?;
            reconstruct_vec_ty(tcx, inner)?
        }
        ir::Ty::Enum(ety) => {
            if ety.is_instance() {
                return Err(format!(
                    "cannot reconstruct generic concrete enum id {} without substs",
                    ety.id()
                ));
            }
            let adt_local = find_local_enum_by_id(tcx, ety.id())?.ok_or_else(|| {
                format!("cannot reconstruct non-local or missing enum id {}", ety.id())
            })?;
            let did = adt_local.to_def_id();
            reconstruct_lifetime_only_local_adt(tcx, did, "enum", ety.id())?
        }
        ir::Ty::AdtEnum(aety) => {
            if aety.is_instance() {
                return Err(format!(
                    "cannot reconstruct generic concrete payload enum id {} without substs",
                    aety.layout().id()
                ));
            }
            if !aety.is_local() {
                return reconstruct_sysroot_adt_enum_ty(tcx, ty_ir, aety);
            }
            let adt_local = find_local_enum_by_id(tcx, aety.layout().id())?.ok_or_else(|| {
                format!(
                    "cannot reconstruct non-local or synthetic payload enum id {}",
                    aety.layout().id()
                )
            })?;
            let did = adt_local.to_def_id();
            reconstruct_lifetime_only_local_adt(tcx, did, "payload enum", aety.layout().id())?
        }
        ir::Ty::RecAdt { id, defn } => {
            let adt_local = match defn.as_ref() {
                ir::Ty::Struct(_) => find_local_struct_by_id(tcx, *id)?.ok_or_else(|| {
                    format!("cannot reconstruct non-local or missing recursive struct id {id}")
                })?,
                ir::Ty::AdtEnum(_) => find_local_enum_by_id(tcx, *id)?.ok_or_else(|| {
                    format!("cannot reconstruct non-local or missing recursive enum id {id}")
                })?,
                other => {
                    return Err(format!(
                        "cannot reconstruct recursive ADT id {id} with unexpected defn `{other:?}`"
                    ));
                }
            };
            let did = adt_local.to_def_id();
            if tcx.generics_of(did).count() != 0 {
                return Err(format!(
                    "cannot reconstruct generic recursive ADT id {id} without substs"
                ));
            }
            ty::Ty::new_adt(tcx, tcx.adt_def(did), ty::List::empty())
        }
        ir::Ty::Struct(sty) => {
            if sty.is_synthetic() {
                return Err(format!(
                    "cannot reconstruct synthetic struct id {} inside generic argument",
                    sty.layout().id()
                ));
            }
            let adt_local = find_local_struct_by_id(tcx, sty.layout().id())?.ok_or_else(|| {
                format!("cannot reconstruct non-local or missing struct id {}", sty.layout().id())
            })?;
            let did = adt_local.to_def_id();
            reconstruct_lifetime_only_local_adt(tcx, did, "struct", sty.layout().id())?
        }
        other => {
            return Err(format!(
                "cannot reconstruct concrete ir::Ty `{other:?}` inside generic argument or size_of"
            ));
        }
    })
}

pub(super) fn check_local_def_not_shadowing_external_crate(
    tcx: TyCtxt<'_>,
    local: LocalDefId,
    role: &str,
) -> Result<(), String> {
    if let Some(ext) = local_def_shadowed_external_crate(tcx, local) {
        let path = canonical_def_path(tcx, local);
        return Err(format!(
            "{role} `{path}` is ambiguous: leading crate-local segment `{ext}` shadows an \
             external crate"
        ));
    }
    if let Some((ext, shadowed_path)) = find_shadowed_impl_header_component(tcx, local) {
        let path = canonical_def_path(tcx, local);
        return Err(format!(
            "{role} `{path}` is ambiguous: impl header references `{shadowed_path}` under \
             crate-local segment `{ext}` shadowing an external crate"
        ));
    }
    Ok(())
}

pub(super) fn check_args_not_shadowing_external_crate<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    context: &str,
) -> Result<(), String> {
    if let Some((ext, shadowed_path)) = find_shadowed_local_def_in_args(tcx, args) {
        return Err(format!(
            "{context} is ambiguous: generic argument references `{shadowed_path}` under \
             crate-local segment `{ext}` shadowing an external crate"
        ));
    }
    Ok(())
}

pub(super) fn check_unique_local_callable_path(
    tcx: TyCtxt<'_>,
    target: LocalDefId,
    target_path: &str,
) -> Result<(), String> {
    let target_name = tcx.opt_item_name(target.to_def_id());
    for other in tcx.iter_local_def_id() {
        if other == target || !matches!(tcx.def_kind(other), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        if tcx.opt_item_name(other.to_def_id()) != target_name {
            continue;
        }
        if canonical_def_path(tcx, other.to_def_id()) == target_path {
            return Err(format!(
                "ambiguous crate-local callable path `{target_path}` shared by distinct \
                 definitions {target:?} and {other:?}"
            ));
        }
    }
    Ok(())
}

fn find_unique_local_callable_by_path(tcx: TyCtxt<'_>, path: &str) -> Result<LocalDefId, String> {
    let tail_name = path.rsplit("::").next().map(|s| s.strip_prefix("r#").unwrap_or(s));
    let mut found = None;
    for local_did in tcx.iter_local_def_id() {
        if !matches!(tcx.def_kind(local_did), DefKind::Fn | DefKind::AssocFn | DefKind::Closure) {
            continue;
        }
        if let Some(tail) = tail_name
            && tcx.opt_item_name(local_did.to_def_id()).is_some_and(|sym| sym.as_str() != tail)
        {
            continue;
        }
        if canonical_def_path(tcx, local_did.to_def_id()) == path {
            if let Some(prev) = found {
                return Err(format!(
                    "ambiguous crate-local callable path `{path}` shared by distinct definitions \
                     {prev:?} and {local_did:?}"
                ));
            }
            found = Some(local_did);
        }
    }
    found.ok_or_else(|| format!("cannot resolve crate-local callable `{path}`"))
}

pub(super) fn collect_local_nominal_ids(
    tcx: TyCtxt<'_>,
) -> (BTreeMap<u32, Vec<LocalDefId>>, BTreeMap<u32, Vec<LocalDefId>>) {
    let mut struct_ids: BTreeMap<u32, Vec<LocalDefId>> = BTreeMap::new();
    let mut enum_ids: BTreeMap<u32, Vec<LocalDefId>> = BTreeMap::new();
    for local_did in tcx.iter_local_def_id() {
        match tcx.def_kind(local_did) {
            DefKind::Struct => {
                struct_ids
                    .entry(struct_id(tcx, local_did.to_def_id()))
                    .or_default()
                    .push(local_did);
            }
            DefKind::Enum => {
                enum_ids.entry(enum_id(tcx, local_did.to_def_id())).or_default().push(local_did);
            }
            _ => {}
        }
    }
    (struct_ids, enum_ids)
}

pub(super) fn check_nominal_ids_unique(
    tcx: TyCtxt<'_>,
    local_structs: &BTreeMap<u32, Vec<LocalDefId>>,
    local_enums: &BTreeMap<u32, Vec<LocalDefId>>,
    used_structs: &BTreeSet<u32>,
    used_enums: &BTreeSet<u32>,
) -> Result<(), String> {
    for &id in used_structs {
        let Some(defs) = local_structs.get(&id) else {
            return Err(format!(
                "captured struct id {id} has no matching crate-local struct definition"
            ));
        };
        if defs.len() > 1 {
            return Err(format!(
                "struct identity collision: `{}` and `{}` share id {id}",
                canonical_def_path(tcx, defs[0].to_def_id()),
                canonical_def_path(tcx, defs[1].to_def_id()),
            ));
        }
    }
    for &id in used_enums {
        let Some(defs) = local_enums.get(&id) else {
            return Err(format!(
                "captured enum id {id} has no matching crate-local enum definition"
            ));
        };
        if defs.len() > 1 {
            return Err(format!(
                "enum identity collision: `{}` and `{}` share id {id}",
                canonical_def_path(tcx, defs[0].to_def_id()),
                canonical_def_path(tcx, defs[1].to_def_id()),
            ));
        }
    }
    Ok(())
}

/// Validate that a `FamilyTy` template can instantiate to an `is_owned_data()`
/// `ir::Ty` admitted by `StructTy::try_new` and `CoreCallOp::MemReplace`.
fn check_owned_data_family_ty(ty: &FamilyTy, context: &str) -> Result<(), String> {
    match ty {
        FamilyTy::Concrete(inner) => {
            if !inner.is_owned_data() {
                return Err(format!("{context} type `{inner:?}` is not owned data"));
            }
            Ok(())
        }
        FamilyTy::Param(_) => Ok(()),
        FamilyTy::Ref { .. }
        | FamilyTy::RawPtr { .. }
        | FamilyTy::Tuple(_)
        | FamilyTy::Slice(_) => Err(format!("{context} type `{ty:?}` is not owned data")),
        FamilyTy::Box(inner) => match inner.as_ref() {
            FamilyTy::Slice(elem) => check_owned_data_family_ty(elem, context),
            FamilyTy::Concrete(ir::Ty::Slice { elem }) => {
                if !elem.is_owned_data() {
                    return Err(format!(
                        "{context} Box slice element `{elem:?}` is not owned data"
                    ));
                }
                Ok(())
            }
            other => check_owned_data_family_ty(other, context),
        },
        FamilyTy::Vec(elem) | FamilyTy::Array { elem, .. } => {
            check_owned_data_family_ty(elem, context)
        }
        FamilyTy::Option(inner) => match inner.as_ref() {
            FamilyTy::Box(_) | FamilyTy::Vec(_) => check_owned_data_family_ty(inner, context),
            _ => Err(format!("{context} type `{ty:?}` is not owned data")),
        },
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            for f in fields {
                check_owned_data_family_ty(f, context)?;
            }
            Ok(())
        }
    }
}

fn check_shared_ref_aggregate_family_ty(ty: &FamilyTy, context: &str) -> Result<(), String> {
    match ty {
        FamilyTy::Concrete(inner) => {
            if inner.is_shared_ref_struct_or_enum() {
                Ok(())
            } else {
                Err(format!("{context} type `{inner:?}` is not a shared-ref aggregate"))
            }
        }
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            for f in fields {
                check_shared_ref_field_family_ty(f, context)?;
            }
            Ok(())
        }
        FamilyTy::Array { elem, .. } => check_shared_ref_aggregate_family_ty(elem, context),
        other => Err(format!("{context} type `{other:?}` is not a shared-ref aggregate")),
    }
}

fn check_shared_ref_field_family_ty(ty: &FamilyTy, context: &str) -> Result<(), String> {
    match ty {
        FamilyTy::Concrete(inner) => {
            if !inner.is_ref_enum_field_v2() {
                return Err(format!(
                    "{context} type `{inner:?}` is not an admitted read-only shared-ref field"
                ));
            }
            Ok(())
        }
        FamilyTy::Param(_) => Ok(()),
        FamilyTy::Ref { mutability: ir::Mutability::Shared, pointee } => match pointee.as_ref() {
            FamilyTy::Slice(elem) => match elem.as_ref() {
                FamilyTy::Concrete(inner) => {
                    if inner.is_sized_no_ref()
                        || inner.is_owned_data()
                        || inner.is_shared_ref_struct_or_enum()
                    {
                        Ok(())
                    } else {
                        Err(format!(
                            "{context} shared-slice element `{inner:?}` is unsupported"
                        ))
                    }
                }
                FamilyTy::Param(_) => Ok(()),
                FamilyTy::Struct { .. }
                | FamilyTy::AdtEnum { .. }
                | FamilyTy::Array { .. } => check_owned_data_family_ty(elem, context)
                    .or_else(|_| check_shared_ref_aggregate_family_ty(elem, context)),
                FamilyTy::Box(_) | FamilyTy::Vec(_) => check_owned_data_family_ty(elem, context),
                other => Err(format!("{context} shared-slice element `{other:?}` is unsupported")),
            },
            FamilyTy::Ref { .. }
            | FamilyTy::RawPtr { .. }
            | FamilyTy::Tuple(_)
            | FamilyTy::Option(_) => {
                Err(format!("{context} shared-reference pointee `{pointee:?}` is unsupported"))
            }
            FamilyTy::Concrete(inner) => {
                let ref_ir = ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: Box::new(inner.clone()),
                };
                if ref_ir.is_ref_enum_field_v2() {
                    Ok(())
                } else {
                    Err(format!("{context} shared-reference type `{ref_ir:?}` is unsupported"))
                }
            }
            FamilyTy::Param(_) => Ok(()),
            FamilyTy::Box(_) | FamilyTy::Vec(_) => check_owned_data_family_ty(pointee, context),
            FamilyTy::Array { elem, .. } => {
                if matches!(elem.as_ref(), FamilyTy::Ref { .. } | FamilyTy::RawPtr { .. }) {
                    return Err(format!(
                        "{context} shared-reference to array of references `{pointee:?}` is \
                         unsupported"
                    ));
                }
                check_owned_data_family_ty(pointee, context)
                    .or_else(|_| check_shared_ref_aggregate_family_ty(pointee, context))
            }
            FamilyTy::Struct { .. } | FamilyTy::AdtEnum { .. } => {
                check_owned_data_family_ty(pointee, context)
                    .or_else(|_| check_shared_ref_aggregate_family_ty(pointee, context))
            }
        },
        FamilyTy::Ref { mutability: ir::Mutability::Mut, .. }
        | FamilyTy::RawPtr { .. }
        | FamilyTy::Tuple(_)
        | FamilyTy::Slice(_)
        | FamilyTy::Box(_)
        | FamilyTy::Vec(_)
        | FamilyTy::Option(_) => Err(format!(
            "{context} type `{ty:?}` is not an admitted read-only shared-ref field"
        )),
        FamilyTy::Array { elem, .. } => check_shared_ref_field_family_ty(elem, context),
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            for f in fields {
                check_shared_ref_field_family_ty(f, context)?;
            }
            Ok(())
        }
    }
}

fn check_family_adt_fields_owned_or_shared_ref(
    fields: &[FamilyTy],
    context: &str,
) -> Result<(), String> {
    if fields.iter().all(|f| check_owned_data_family_ty(f, context).is_ok()) {
        return Ok(());
    }
    for f in fields {
        check_shared_ref_field_family_ty(f, context)?;
    }
    Ok(())
}

fn check_shared_ref_tuple_elem_family_ty(ty: &FamilyTy) -> Result<(), String> {
    match ty {
        FamilyTy::Param(_) => {
            Err("bare type parameter in mixed shared-ref tuple is member-dependent".into())
        }
        FamilyTy::Array { elem, .. } => check_shared_ref_tuple_elem_family_ty(elem),
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            for f in fields {
                check_shared_ref_tuple_elem_family_ty(f)?;
            }
            Ok(())
        }
        other => check_shared_ref_field_family_ty(other, "generic tuple element"),
    }
}

fn family_ty_guaranteed_has_ref(ty: &FamilyTy) -> bool {
    match ty {
        FamilyTy::Concrete(inner) => inner.has_ref_v2(),
        FamilyTy::Ref { .. } => true,
        FamilyTy::Array { elem, .. } => family_ty_guaranteed_has_ref(elem),
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            fields.iter().any(family_ty_guaranteed_has_ref)
        }
        _ => false,
    }
}

fn family_ty_guaranteed_not_ref(ty: &FamilyTy) -> bool {
    match ty {
        FamilyTy::Concrete(inner) => !matches!(inner, ir::Ty::Ref { .. }),
        FamilyTy::Struct { .. } | FamilyTy::AdtEnum { .. } | FamilyTy::Array { .. } => true,
        _ => false,
    }
}

/// Validate static structural eligibility for an open `core::mem::size_of`
/// type template so impossible shapes (tuples without layout, unsized slices,
/// arrays of references/raw pointers, or raw pointers to heap handles) fail
/// closed during `lower_family` rather than emitting vacuous hypotheses.
pub(super) fn check_open_size_of_family_ty(ty: &FamilyTy) -> Result<(), String> {
    match ty {
        FamilyTy::Concrete(inner) => {
            if !inner.is_sized() || !inner.is_supported_v2_local() || inner.v2_layout().is_none() {
                return Err(format!("unsupported core::mem::size_of type {inner:?}"));
            }
            Ok(())
        }
        FamilyTy::Param(_) => Ok(()),
        FamilyTy::Tuple(_) => Err(format!(
            "unsupported open core::mem::size_of tuple type `{ty:?}` without a Profile v2 layout"
        )),
        FamilyTy::Slice(_) => {
            Err(format!("unsupported unsized core::mem::size_of slice type `{ty:?}`"))
        }
        FamilyTy::Box(_) | FamilyTy::Vec(_) => {
            check_owned_data_family_ty(ty, "open core::mem::size_of")
        }
        FamilyTy::Option(inner) => match inner.as_ref() {
            FamilyTy::Box(_) | FamilyTy::Vec(_) => {
                check_owned_data_family_ty(inner, "open core::mem::size_of Option")
            }
            _ => Err(format!(
                "unsupported open core::mem::size_of Option type `{ty:?}` without a Profile v2 \
                 layout"
            )),
        },
        FamilyTy::Array { elem, .. } => match elem.as_ref() {
            FamilyTy::Concrete(inner) => {
                if !(inner.is_supported_v2_data()
                    || inner.is_owned_data()
                    || inner.is_ptr_or_ref_struct_v2()
                    || inner.is_shared_ref_struct_or_enum())
                {
                    return Err(format!(
                        "unsupported open core::mem::size_of array element `{inner:?}`"
                    ));
                }
                Ok(())
            }
            FamilyTy::Ref { .. }
            | FamilyTy::RawPtr { .. }
            | FamilyTy::Tuple(_)
            | FamilyTy::Slice(_) => {
                Err(format!("unsupported open core::mem::size_of array element `{elem:?}`"))
            }
            other => check_owned_data_family_ty(other, "open core::mem::size_of array element")
                .or_else(|_| {
                    check_shared_ref_aggregate_family_ty(other, "open core::mem::size_of array")
                }),
        },
        FamilyTy::RawPtr { pointee, .. } => match pointee.as_ref() {
            FamilyTy::Slice(elem) => match elem.as_ref() {
                FamilyTy::Param(_) => Ok(()),
                FamilyTy::Concrete(inner) if inner.is_sized_no_ref() => Ok(()),
                other => Err(format!(
                    "unsupported open core::mem::size_of raw-slice pointee `{other:?}`"
                )),
            },
            FamilyTy::Box(_)
            | FamilyTy::Vec(_)
            | FamilyTy::Tuple(_)
            | FamilyTy::Ref { .. }
            | FamilyTy::RawPtr { .. } => Err(format!(
                "unsupported open core::mem::size_of raw-pointer pointee `{pointee:?}`"
            )),
            _ => Ok(()),
        },
        FamilyTy::Ref { mutability, pointee } => match pointee.as_ref() {
            FamilyTy::Tuple(_) | FamilyTy::RawPtr { .. } => {
                Err(format!("unsupported open core::mem::size_of reference pointee `{pointee:?}`"))
            }
            FamilyTy::Ref { .. } if *mutability == ir::Mutability::Mut => Err(format!(
                "unsupported open core::mem::size_of nested mutable reference `{ty:?}`"
            )),
            FamilyTy::Slice(elem) => {
                check_owned_data_family_ty(elem, "open core::mem::size_of slice ref element")
            }
            FamilyTy::Box(_) | FamilyTy::Vec(_) => {
                check_owned_data_family_ty(pointee, "open core::mem::size_of ref pointee")
            }
            _ => Ok(()),
        },
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            for f in fields {
                check_owned_data_family_ty(f, "open core::mem::size_of struct field")?;
            }
            Ok(())
        }
    }
}

fn validate_closed_pointee_v2_layout<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    ir_ty: &ir::Ty,
    path: &str,
) -> Result<(), String> {
    if !ir_ty.is_sized() || !ir_ty.is_supported_v2_pointee() {
        return Err(format!("unsupported `{path}` pointee type {ir_ty:?}"));
    }
    let Some((expected_size, expected_align_log2)) = ir_ty.v2_layout() else {
        return Err(format!("unsupported `{path}` type {ir_ty:?} lacks v2 layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for `{raw_ty:?}`: {err}"))?;
    if layout.is_unsized()
        || layout.size.bytes() as usize != expected_size
        || layout.align.abi.bytes().trailing_zeros() != expected_align_log2
    {
        return Err(format!(
            "`{path}` layout (unsized={}, size={}, align_log2={}) disagrees with modeled \
             ({expected_size}, {expected_align_log2}) for {ir_ty:?}",
            layout.is_unsized(),
            layout.size.bytes(),
            layout.align.abi.bytes().trailing_zeros(),
        ));
    }
    Ok(())
}

fn validate_closed_size_of_val_pointee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    pt_ir: &ir::Ty,
) -> Result<(), String> {
    match (raw_ty.kind(), pt_ir) {
        (ty::Dynamic(..), ir::Ty::DynTrait { .. }) | (ty::Str, ir::Ty::Str) => Ok(()),
        (ty::Slice(elem_raw), ir::Ty::Slice { elem }) => {
            if !elem.is_sized_no_ref() && !elem.is_owned_data() {
                return Err(format!("unsupported core::mem::size_of_val slice element {elem:?}"));
            }
            let Some((expected_size, _)) = elem.v2_layout() else {
                return Err(format!("core::mem::size_of_val slice element {elem:?} lacks layout"));
            };
            let layout = tcx
                .layout_of(typing_env.as_query_input(*elem_raw))
                .map_err(|err| format!("failed to compute layout for `{elem_raw:?}`: {err}"))?;
            if layout.is_unsized() || layout.size.bytes() as usize != expected_size {
                return Err(format!(
                    "core::mem::size_of_val slice element layout disagrees with modeled {elem:?}"
                ));
            }
            Ok(())
        }
        _ => {
            if !pt_ir.is_sized() || (!pt_ir.is_supported_v2_pointee() && !pt_ir.is_owned_data()) {
                return Err(format!("unsupported core::mem::size_of_val pointee {pt_ir:?}"));
            }
            let Some((expected_size, _)) = pt_ir.v2_layout() else {
                return Err(format!("core::mem::size_of_val pointee {pt_ir:?} lacks layout"));
            };
            let layout = tcx
                .layout_of(typing_env.as_query_input(raw_ty))
                .map_err(|err| format!("failed to compute layout for `{raw_ty:?}`: {err}"))?;
            if layout.is_unsized() || layout.size.bytes() as usize != expected_size {
                return Err(format!(
                    "core::mem::size_of_val pointee layout disagrees with modeled {pt_ir:?}"
                ));
            }
            Ok(())
        }
    }
}

fn check_open_data_family_ty(ty: &FamilyTy, context: &str) -> Result<(), String> {
    match ty {
        FamilyTy::Concrete(inner) => {
            if !inner.is_supported_v2_data() || inner.v2_layout().is_none() {
                return Err(format!("{context} type `{inner:?}` is not Profile v2 data"));
            }
            Ok(())
        }
        FamilyTy::Param(_) => Ok(()),
        FamilyTy::Array { elem, .. } => check_open_data_family_ty(elem, context),
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            for f in fields {
                check_open_data_family_ty(f, context)?;
            }
            Ok(())
        }
        FamilyTy::Ref { .. }
        | FamilyTy::RawPtr { .. }
        | FamilyTy::Tuple(_)
        | FamilyTy::Slice(_)
        | FamilyTy::Box(_)
        | FamilyTy::Vec(_)
        | FamilyTy::Option(_) => Err(format!("{context} type `{ty:?}` is not Profile v2 data")),
    }
}

fn check_open_pointee_family_ty(ty: &FamilyTy, path: &str) -> Result<(), String> {
    match ty {
        FamilyTy::Concrete(inner) => {
            if !inner.is_sized() || !inner.is_supported_v2_pointee() || inner.v2_layout().is_none()
            {
                return Err(format!("unsupported `{path}` pointee type `{inner:?}`"));
            }
            Ok(())
        }
        FamilyTy::Param(_) => Ok(()),
        FamilyTy::Array { elem, .. } => check_open_data_family_ty(elem, path),
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            for f in fields {
                check_open_data_family_ty(f, path)?;
            }
            Ok(())
        }
        FamilyTy::Ref { .. }
        | FamilyTy::RawPtr { .. }
        | FamilyTy::Tuple(_)
        | FamilyTy::Slice(_)
        | FamilyTy::Box(_)
        | FamilyTy::Vec(_)
        | FamilyTy::Option(_) => Err(format!("unsupported open `{path}` pointee type `{ty:?}`")),
    }
}

fn check_open_raw_ptr_pointee_family_ty(ty: &FamilyTy, path: &str) -> Result<(), String> {
    match ty {
        FamilyTy::Slice(elem) => match elem.as_ref() {
            FamilyTy::Param(_) => Ok(()),
            FamilyTy::Concrete(inner) if inner.is_sized_no_ref() => Ok(()),
            other => Err(format!("unsupported open `{path}` slice element `{other:?}`")),
        },
        other => check_open_pointee_family_ty(other, path),
    }
}

fn check_open_mem_zeroed_family_ty(ty: &FamilyTy) -> Result<(), String> {
    match ty {
        FamilyTy::Concrete(inner) => {
            if !inner.is_sized()
                || !inner.is_supported_v2_local()
                || inner.has_heap_handle_v2()
                || matches!(inner, ir::Ty::OverflowPair(_))
                || inner.v2_layout().is_none()
            {
                return Err(format!("unsupported core::mem::zeroed type `{inner:?}`"));
            }
            Ok(())
        }
        FamilyTy::Param(_) => Ok(()),
        FamilyTy::Tuple(_)
        | FamilyTy::Slice(_)
        | FamilyTy::Box(_)
        | FamilyTy::Vec(_)
        | FamilyTy::Option(_) => {
            Err(format!("unsupported open core::mem::zeroed type `{ty:?}`"))
        }
        FamilyTy::Array { elem, .. } => check_open_data_family_ty(elem, "open core::mem::zeroed"),
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            for f in fields {
                check_open_data_family_ty(f, "open core::mem::zeroed struct field")?;
            }
            Ok(())
        }
        FamilyTy::RawPtr { .. } | FamilyTy::Ref { .. } => check_open_size_of_family_ty(ty),
    }
}

fn check_open_size_of_val_family_ty(ty: &FamilyTy) -> Result<(), String> {
    match ty {
        FamilyTy::Param(_) => Ok(()),
        FamilyTy::Slice(elem) => match elem.as_ref() {
            FamilyTy::Param(_) => Ok(()),
            FamilyTy::Concrete(inner) if inner.is_sized_no_ref() || inner.is_owned_data() => Ok(()),
            other => check_owned_data_family_ty(other, "open core::mem::size_of_val slice elem"),
        },
        FamilyTy::Concrete(inner) => {
            if matches!(inner, ir::Ty::DynTrait { .. } | ir::Ty::Str)
                || matches!(
                    inner,
                    ir::Ty::Slice { elem }
                        if elem.v2_layout().is_some()
                            && (elem.is_sized_no_ref() || elem.is_owned_data())
                )
                || (inner.is_sized()
                    && (inner.is_supported_v2_pointee() || inner.is_owned_data())
                    && inner.v2_layout().is_some())
            {
                Ok(())
            } else {
                Err(format!("unsupported core::mem::size_of_val pointee `{inner:?}`"))
            }
        }
        other => check_open_pointee_family_ty(other, "core::mem::size_of_val")
            .or_else(|_| check_owned_data_family_ty(other, "open core::mem::size_of_val")),
    }
}

fn collect_synthetic_structs_in_ty<'a>(
    ty_ir: &'a ir::Ty,
    out: &mut Vec<&'a StructTy>,
) -> Result<(), String> {
    match ty_ir {
        ir::Ty::Struct(sty) => {
            if sty.is_synthetic() {
                out.push(sty);
            }
            for field in sty.fields() {
                collect_synthetic_structs_in_ty(field, out)?;
            }
        }
        ir::Ty::Union(uty) => {
            for field in uty.fields() {
                collect_synthetic_structs_in_ty(field, out)?;
            }
        }
        ir::Ty::Ref { pointee, .. } | ir::Ty::RawPtr { pointee, .. } | ir::Ty::Box { pointee } => {
            collect_synthetic_structs_in_ty(pointee, out)?;
        }
        ir::Ty::Slice { elem }
        | ir::Ty::Array { elem, .. }
        | ir::Ty::Vec { elem }
        | ir::Ty::RangeTo { elem }
        | ir::Ty::RangeFrom { elem }
        | ir::Ty::Range { elem }
        | ir::Ty::Option { elem }
        | ir::Ty::UnsafeCell { inner: elem }
        | ir::Ty::Atomic { inner: elem } => {
            collect_synthetic_structs_in_ty(elem, out)?;
        }
        ir::Ty::Tuple { fields } => {
            for field in fields {
                collect_synthetic_structs_in_ty(field, out)?;
            }
        }
        ir::Ty::AdtEnum(aety) => {
            for var in aety.variants() {
                collect_synthetic_structs_in_ty(var, out)?;
            }
        }
        ir::Ty::RecAdt { defn, .. } => {
            collect_synthetic_structs_in_ty(defn, out)?;
        }
        ir::Ty::Bool
        | ir::Ty::Char
        | ir::Ty::Ordering
        | ir::Ty::Unit
        | ir::Ty::Never
        | ir::Ty::OverflowPair(_)
        | ir::Ty::Int(_)
        | ir::Ty::NonZero(_)
        | ir::Ty::Float { .. }
        | ir::Ty::Simd { .. }
        | ir::Ty::FnDef { .. }
        | ir::Ty::FnPtr { .. }
        | ir::Ty::Str
        | ir::Ty::FmtFormatter
        | ir::Ty::DynTrait { .. }
        | ir::Ty::RecSelf { .. }
        | ir::Ty::Enum(_) => {}
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!(
                "unsupported concrete ir::Ty `{other:?}` in family synthetic-struct scan"
            ));
        }
    }
    Ok(())
}

fn family_ty_mentions_param(fty: &FamilyTy, slot: usize) -> bool {
    match fty {
        FamilyTy::Concrete(_) => false,
        FamilyTy::Param(s) => *s == slot,
        FamilyTy::Ref { pointee, .. }
        | FamilyTy::RawPtr { pointee, .. }
        | FamilyTy::Slice(pointee)
        | FamilyTy::Box(pointee)
        | FamilyTy::Vec(pointee)
        | FamilyTy::Option(pointee) => family_ty_mentions_param(pointee, slot),
        FamilyTy::Array { elem, .. } => family_ty_mentions_param(elem, slot),
        FamilyTy::Tuple(fields)
        | FamilyTy::Struct { fields, .. }
        | FamilyTy::AdtEnum { variants: fields, .. } => {
            fields.iter().any(|f| family_ty_mentions_param(f, slot))
        }
    }
}

fn family_ty_mentions_param_nested(fty: &FamilyTy, slot: usize) -> bool {
    match fty {
        FamilyTy::Concrete(_) | FamilyTy::Param(_) => false,
        _ => family_ty_mentions_param(fty, slot),
    }
}

fn place_uses_param_nested(place: &FamilyPlace, slot: usize) -> bool {
    place.projection.iter().any(|elem| match elem {
        FamilyPlaceElem::Field { ty, .. } => family_ty_mentions_param(ty, slot),
        _ => false,
    })
}

fn operand_uses_param_nested(op: &FamilyOperand, slot: usize) -> bool {
    match op {
        FamilyOperand::Copy { .. } | FamilyOperand::Move { .. } => false,
        FamilyOperand::CopyPlace { place } | FamilyOperand::MovePlace { place } => {
            place_uses_param_nested(place, slot)
        }
        FamilyOperand::Constant { ty, .. } => family_ty_mentions_param(ty, slot),
    }
}

fn rvalue_uses_param_nested(rv: &FamilyRvalue, slot: usize) -> bool {
    match rv {
        FamilyRvalue::Use { operand, .. }
        | FamilyRvalue::UseRetag { operand }
        | FamilyRvalue::Unary { operand, .. } => operand_uses_param_nested(operand, slot),
        FamilyRvalue::Binary { left, right, .. } => {
            operand_uses_param_nested(left, slot) || operand_uses_param_nested(right, slot)
        }
        FamilyRvalue::Cast { operand, ty, .. } => {
            operand_uses_param_nested(operand, slot) || family_ty_mentions_param(ty, slot)
        }
        FamilyRvalue::Discriminant { place }
        | FamilyRvalue::Ref { place, .. }
        | FamilyRvalue::AddressOf { place, .. }
        | FamilyRvalue::FakeAddressOf { place } => place_uses_param_nested(place, slot),
        FamilyRvalue::AggregateTuple { fields } => {
            fields.iter().any(|f| operand_uses_param_nested(f, slot))
        }
        FamilyRvalue::AggregateArray { elem_ty, elems } => {
            family_ty_mentions_param(elem_ty, slot)
                || elems.iter().any(|e| operand_uses_param_nested(e, slot))
        }
        FamilyRvalue::AggregateStruct { ty, fields }
        | FamilyRvalue::AggregateAdtEnum { ty, fields, .. } => {
            family_ty_mentions_param(ty, slot)
                || fields.iter().any(|f| operand_uses_param_nested(f, slot))
        }
        FamilyRvalue::AggregateOption { inner_ty, payload, .. } => {
            family_ty_mentions_param(inner_ty, slot)
                || payload.as_ref().is_some_and(|op| operand_uses_param_nested(op, slot))
        }
        FamilyRvalue::Repeat { operand, elem_ty, .. } => {
            operand_uses_param_nested(operand, slot) || family_ty_mentions_param(elem_ty, slot)
        }
    }
}

/// Whether type parameter `slot` appears anywhere in `family` outside a
/// top-level local, top-level `size_of::<T>()`, or top-level builtin bound
/// (such as inside a struct, tuple, array, pointer/reference/`Box`/`Vec`,
/// field projection, cast target, or nested core call). Substituting
/// `core::ptr::NonNull<U>` for such a slot would violate the top-level-only
/// `NonNull` invariant enforced by concrete extraction.
fn generic_args_mention_param(args: &[FamilyGenericArg], slot: usize) -> bool {
    args.iter().any(|arg| match arg {
        FamilyGenericArg::Type(t) => family_ty_mentions_param(t, slot),
        FamilyGenericArg::CoreEnum { args, .. } => generic_args_mention_param(args, slot),
        FamilyGenericArg::LifetimeErased
        | FamilyGenericArg::LocalZeroVariantEnum { .. }
        | FamilyGenericArg::Const(..) => false,
    })
}

fn visit_concrete_tys_in_family_generic_args<'a>(
    args: &'a [FamilyGenericArg],
    f: &mut impl FnMut(&'a ir::Ty) -> Result<(), String>,
) -> Result<(), String> {
    for arg in args {
        match arg {
            FamilyGenericArg::Type(fty) => visit_concrete_tys_in_family_ty(fty, f)?,
            FamilyGenericArg::CoreEnum { args, .. } => {
                visit_concrete_tys_in_family_generic_args(args, f)?;
            }
            FamilyGenericArg::LifetimeErased
            | FamilyGenericArg::LocalZeroVariantEnum { .. }
            | FamilyGenericArg::Const(..) => {}
        }
    }
    Ok(())
}

fn family_uses_param_nested(family: &FamilyBody, slot: usize) -> bool {
    if family.local_tys.iter().any(|t| family_ty_mentions_param_nested(t, slot)) {
        return true;
    }
    if family.schema.layouts.iter().any(|layout_slot| {
        layout_slot.generic_args.iter().any(
            |arg| matches!(arg, FamilyGenericArg::Type(t) if family_ty_mentions_param(t, slot)),
        ) || layout_slot.fields.iter().any(|t| family_ty_mentions_param(t, slot))
    }) {
        return true;
    }
    if family.schema.callees.iter().any(|callee| match &callee.kind {
        CalleeSlotKind::Closed { param_tys, ret_ty, .. } => {
            param_tys.iter().any(|t| family_ty_mentions_param_nested(t, slot))
                || family_ty_mentions_param_nested(ret_ty, slot)
        }
        CalleeSlotKind::OpenFamily { callee_args, .. } => {
            generic_args_mention_param(callee_args, slot)
        }
        CalleeSlotKind::TraitMethod { method_args, param_tys, ret_ty, .. } => {
            generic_args_mention_param(method_args, slot)
                || param_tys.iter().any(|t| family_ty_mentions_param_nested(t, slot))
                || family_ty_mentions_param_nested(ret_ty, slot)
        }
        CalleeSlotKind::CoreCombinator { combinator_args, arg_tys, ret_ty } => {
            generic_args_mention_param(combinator_args, slot)
                || arg_tys.iter().any(|t| family_ty_mentions_param_nested(t, slot))
                || family_ty_mentions_param_nested(ret_ty, slot)
        }
        CalleeSlotKind::FnTraitCall { env_ty, arg_tys, ret_ty, .. } => {
            family_ty_mentions_param_nested(env_ty, slot)
                || arg_tys.iter().any(|t| family_ty_mentions_param_nested(t, slot))
                || family_ty_mentions_param_nested(ret_ty, slot)
        }
    }) {
        return true;
    }
    if family.schema.size_of_tys.iter().any(|t| family_ty_mentions_param_nested(t, slot))
        || family
            .schema
            .slice_is_empty_elems
            .iter()
            .chain(&family.schema.slice_split_at_elems)
            .chain(&family.schema.mem_replace_tys)
            .chain(&family.schema.mem_zeroed_tys)
            .chain(&family.schema.size_of_val_tys)
            .chain(&family.schema.pointee_layout_tys)
            .chain(&family.schema.raw_ptr_pointee_tys)
            .chain(&family.schema.ptr_cast_src_tys)
            .chain(&family.schema.ptr_cast_dst_tys)
            .chain(&family.schema.address_of_base_tys)
            .any(|t| family_ty_mentions_param(t, slot))
    {
        return true;
    }
    if family.hypotheses.builtins.iter().any(|hyp| match hyp {
        BuiltinHyp::CopyOk(t) | BuiltinHyp::Sized(t) => family_ty_mentions_param_nested(t, slot),
    }) {
        return true;
    }
    if family.hypotheses.const_assertions.iter().any(|ca| {
        ca.program.fns.iter().any(|f| {
            f.blocks.iter().any(|b| {
                b.stmts.iter().any(|s| match s {
                    FamilySkelStmt::Assign {
                        expr: FamilySkelExpr::SizeOf(t) | FamilySkelExpr::AlignOf(t),
                        ..
                    } => family_ty_mentions_param_nested(t, slot),
                    _ => false,
                })
            })
        })
    }) {
        return true;
    }
    family.blocks.iter().any(|blk| {
        blk.statements.iter().any(|stmt| match stmt {
            FamilyStatement::Assign { value, .. } => rvalue_uses_param_nested(value, slot),
            FamilyStatement::AssignPlace { place, value } => {
                place_uses_param_nested(place, slot) || rvalue_uses_param_nested(value, slot)
            }
            FamilyStatement::PlaceMentionPlace { place } => place_uses_param_nested(place, slot),
            FamilyStatement::StorageLive { .. }
            | FamilyStatement::StorageDead { .. }
            | FamilyStatement::PlaceMention { .. }
            | FamilyStatement::Nop => false,
        }) || match &blk.terminator {
            FamilyTerminator::SwitchInt { operand, .. } => operand_uses_param_nested(operand, slot),
            FamilyTerminator::Assert { cond, .. } => operand_uses_param_nested(cond, slot),
            FamilyTerminator::CoreCall { op, args, dst, .. } => {
                let op_nested = match op {
                    FamilyCoreCallOp::MemSizeOf(t) => family_ty_mentions_param_nested(t, slot),
                    FamilyCoreCallOp::MemZeroed(t)
                    | FamilyCoreCallOp::MemSizeOfVal(t)
                    | FamilyCoreCallOp::MemReplace(t)
                    | FamilyCoreCallOp::PtrAdd { pointee: t, .. }
                    | FamilyCoreCallOp::PtrIsNull { pointee: t, .. }
                    | FamilyCoreCallOp::PtrIsAligned { pointee: t, .. }
                    | FamilyCoreCallOp::PtrReadUnaligned { ty: t, .. }
                    | FamilyCoreCallOp::PtrWriteUnaligned { ty: t }
                    | FamilyCoreCallOp::PtrCopyNonoverlapping { elem: t, .. }
                    | FamilyCoreCallOp::PtrCopyFromNonoverlapping { elem: t }
                    | FamilyCoreCallOp::NonNullNewUnchecked(t)
                    | FamilyCoreCallOp::SliceIsEmpty(t)
                    | FamilyCoreCallOp::SliceSplitAt { elem: t, .. }
                    | FamilyCoreCallOp::ArrayEq { elem: t, .. }
                    | FamilyCoreCallOp::StructuralArrayEq { elem: t, .. }
                    | FamilyCoreCallOp::RefValPartialEq { ty: t, .. }
                    | FamilyCoreCallOp::ScalarClone { ty: t }
                    | FamilyCoreCallOp::RefClone { ty: t }
                    | FamilyCoreCallOp::OptionIsSome { inner: t }
                    | FamilyCoreCallOp::OptionIsNone { inner: t }
                    | FamilyCoreCallOp::SliceGet { elem: t } => {
                        family_ty_mentions_param(t, slot)
                    }
                    FamilyCoreCallOp::ResultIsOk { ok_ty, err_ty }
                    | FamilyCoreCallOp::ResultIsErr { ok_ty, err_ty }
                    | FamilyCoreCallOp::TryBranchResult { ok: ok_ty, err: err_ty }
                    | FamilyCoreCallOp::FromResidualResult { ok: ok_ty, err: err_ty }
                    | FamilyCoreCallOp::OptionOkOr { ok: ok_ty, err: err_ty } => {
                        family_ty_mentions_param(ok_ty, slot)
                            || family_ty_mentions_param(err_ty, slot)
                    }
                    FamilyCoreCallOp::PanicAbort
                    | FamilyCoreCallOp::PtrCast { .. }
                    | FamilyCoreCallOp::SliceLen
                    | FamilyCoreCallOp::FloatAbs { .. }
                    | FamilyCoreCallOp::FloatToBits { .. }
                    | FamilyCoreCallOp::FloatFromBits { .. }
                    | FamilyCoreCallOp::FloatMin { .. }
                    | FamilyCoreCallOp::FloatMax { .. }
                    | FamilyCoreCallOp::FloatClamp { .. }
                    | FamilyCoreCallOp::FloatNextDown { .. }
                    | FamilyCoreCallOp::FloatNextUp { .. }
                    | FamilyCoreCallOp::FloatCopysign { .. }
                    | FamilyCoreCallOp::UnitPartialEq { .. }
                    | FamilyCoreCallOp::NumCheckedAdd(_)
                    | FamilyCoreCallOp::NumCheckedSub(_)
                    | FamilyCoreCallOp::NumCheckedMul(_)
                    | FamilyCoreCallOp::IntFromInt { .. }
                    | FamilyCoreCallOp::IntFromBool { .. }
                    | FamilyCoreCallOp::CmpMin(_)
                    | FamilyCoreCallOp::CmpMax(_)
                    | FamilyCoreCallOp::FmtWriteStr
                    | FamilyCoreCallOp::FmtDebugCall
                    | FamilyCoreCallOp::FmtBuilderNew
                    | FamilyCoreCallOp::FmtBuilderStep => false,
                };
                op_nested
                    || args.iter().any(|a| operand_uses_param_nested(a, slot))
                    || place_uses_param_nested(dst, slot)
            }
            FamilyTerminator::Call { args, .. } | FamilyTerminator::CallNe { args, .. } => {
                args.iter().any(|a| operand_uses_param_nested(a, slot))
            }
            FamilyTerminator::CallVia { via, args, .. } => {
                let via_nested = match via {
                    FamilyCallVia::RefPartialEq { .. } | FamilyCallVia::PartialOrd { .. } => false,
                    FamilyCallVia::BoxClone { pointee } => family_ty_mentions_param(pointee, slot),
                    FamilyCallVia::OptionClone { opt_ty, inner }
                    | FamilyCallVia::OptionPartialEq { opt_ty, inner, .. } => {
                        family_ty_mentions_param(opt_ty, slot)
                            || family_ty_mentions_param(inner, slot)
                    }
                };
                via_nested || args.iter().any(|a| operand_uses_param_nested(a, slot))
            }
            FamilyTerminator::Drop { place, .. } => place_uses_param_nested(place, slot),
            FamilyTerminator::Goto { .. }
            | FamilyTerminator::Ret
            | FamilyTerminator::UnwindResume
            | FamilyTerminator::Unreachable
            | FamilyTerminator::Unsupported => false,
        }
    })
}

fn visit_concrete_tys_in_family_body<'a>(
    body: &'a FamilyBody,
    f: &mut impl FnMut(&'a ir::Ty) -> Result<(), String>,
) -> Result<(), String> {
    for fty in &body.local_tys {
        visit_concrete_tys_in_family_ty(fty, f)?;
    }
    for layout_slot in &body.schema.layouts {
        for arg in &layout_slot.generic_args {
            if let FamilyGenericArg::Type(fty) = arg {
                visit_concrete_tys_in_family_ty(fty, f)?;
            }
        }
        for fty in &layout_slot.fields {
            visit_concrete_tys_in_family_ty(fty, f)?;
        }
    }
    for callee in &body.schema.callees {
        match &callee.kind {
            CalleeSlotKind::Closed { param_tys, ret_ty, .. } => {
                for pty in param_tys {
                    visit_concrete_tys_in_family_ty(pty, f)?;
                }
                visit_concrete_tys_in_family_ty(ret_ty, f)?;
            }
            CalleeSlotKind::OpenFamily { callee_args, .. } => {
                visit_concrete_tys_in_family_generic_args(callee_args, f)?;
            }
            CalleeSlotKind::TraitMethod { method_args, param_tys, ret_ty, .. } => {
                visit_concrete_tys_in_family_generic_args(method_args, f)?;
                for pty in param_tys {
                    visit_concrete_tys_in_family_ty(pty, f)?;
                }
                visit_concrete_tys_in_family_ty(ret_ty, f)?;
            }
            CalleeSlotKind::CoreCombinator { combinator_args, arg_tys, ret_ty } => {
                visit_concrete_tys_in_family_generic_args(combinator_args, f)?;
                for aty in arg_tys {
                    visit_concrete_tys_in_family_ty(aty, f)?;
                }
                visit_concrete_tys_in_family_ty(ret_ty, f)?;
            }
            CalleeSlotKind::FnTraitCall { env_ty, arg_tys, ret_ty, .. } => {
                visit_concrete_tys_in_family_ty(env_ty, f)?;
                for aty in arg_tys {
                    visit_concrete_tys_in_family_ty(aty, f)?;
                }
                visit_concrete_tys_in_family_ty(ret_ty, f)?;
            }
        }
    }
    for fty in body
        .schema
        .dropped_tys
        .iter()
        .chain(&body.schema.size_of_tys)
        .chain(&body.schema.slice_is_empty_elems)
        .chain(&body.schema.slice_split_at_elems)
        .chain(&body.schema.mem_replace_tys)
        .chain(&body.schema.mem_zeroed_tys)
        .chain(&body.schema.size_of_val_tys)
        .chain(&body.schema.pointee_layout_tys)
        .chain(&body.schema.raw_ptr_pointee_tys)
        .chain(&body.schema.ptr_cast_src_tys)
        .chain(&body.schema.ptr_cast_dst_tys)
        .chain(&body.schema.address_of_base_tys)
    {
        visit_concrete_tys_in_family_ty(fty, f)?;
    }
    for hyp in &body.hypotheses.builtins {
        match hyp {
            BuiltinHyp::CopyOk(fty) | BuiltinHyp::Sized(fty) => {
                visit_concrete_tys_in_family_ty(fty, f)?;
            }
        }
    }
    for ca in &body.hypotheses.const_assertions {
        for skel_fn in &ca.program.fns {
            for blk in &skel_fn.blocks {
                for stmt in &blk.stmts {
                    if let FamilySkelStmt::Assign {
                        expr: FamilySkelExpr::SizeOf(fty) | FamilySkelExpr::AlignOf(fty),
                        ..
                    } = stmt
                    {
                        visit_concrete_tys_in_family_ty(fty, f)?;
                    }
                }
            }
        }
    }
    for blk in &body.blocks {
        visit_concrete_tys_in_family_block(blk, f)?;
    }
    Ok(())
}

fn visit_concrete_tys_in_family_ty<'a>(
    fty: &'a FamilyTy,
    f: &mut impl FnMut(&'a ir::Ty) -> Result<(), String>,
) -> Result<(), String> {
    match fty {
        FamilyTy::Concrete(inner) => f(inner)?,
        FamilyTy::Param(_) => {}
        FamilyTy::Ref { pointee, .. }
        | FamilyTy::RawPtr { pointee, .. }
        | FamilyTy::Box(pointee) => visit_concrete_tys_in_family_ty(pointee, f)?,
        FamilyTy::Slice(elem)
        | FamilyTy::Array { elem, .. }
        | FamilyTy::Vec(elem)
        | FamilyTy::Option(elem) => {
            visit_concrete_tys_in_family_ty(elem, f)?;
        }
        FamilyTy::Tuple(fields)
        | FamilyTy::Struct { fields, .. }
        | FamilyTy::AdtEnum { variants: fields, .. } => {
            for field in fields {
                visit_concrete_tys_in_family_ty(field, f)?;
            }
        }
    }
    Ok(())
}

fn visit_concrete_tys_in_family_place<'a>(
    place: &'a FamilyPlace,
    f: &mut impl FnMut(&'a ir::Ty) -> Result<(), String>,
) -> Result<(), String> {
    for elem in &place.projection {
        if let FamilyPlaceElem::Field { ty, .. } = elem {
            visit_concrete_tys_in_family_ty(ty, f)?;
        }
    }
    Ok(())
}

fn visit_concrete_tys_in_family_operand<'a>(
    op: &'a FamilyOperand,
    f: &mut impl FnMut(&'a ir::Ty) -> Result<(), String>,
) -> Result<(), String> {
    match op {
        FamilyOperand::Copy { .. } | FamilyOperand::Move { .. } => {}
        FamilyOperand::CopyPlace { place } | FamilyOperand::MovePlace { place } => {
            visit_concrete_tys_in_family_place(place, f)?;
        }
        FamilyOperand::Constant { ty, .. } => visit_concrete_tys_in_family_ty(ty, f)?,
    }
    Ok(())
}

fn visit_concrete_tys_in_family_rvalue<'a>(
    rv: &'a FamilyRvalue,
    f: &mut impl FnMut(&'a ir::Ty) -> Result<(), String>,
) -> Result<(), String> {
    match rv {
        FamilyRvalue::Use { operand, .. }
        | FamilyRvalue::UseRetag { operand }
        | FamilyRvalue::Unary { operand, .. } => {
            visit_concrete_tys_in_family_operand(operand, f)?;
        }
        FamilyRvalue::Binary { left, right, .. } => {
            visit_concrete_tys_in_family_operand(left, f)?;
            visit_concrete_tys_in_family_operand(right, f)?;
        }
        FamilyRvalue::Cast { operand, ty, .. } => {
            visit_concrete_tys_in_family_operand(operand, f)?;
            visit_concrete_tys_in_family_ty(ty, f)?;
        }
        FamilyRvalue::Discriminant { place }
        | FamilyRvalue::Ref { place, .. }
        | FamilyRvalue::AddressOf { place, .. }
        | FamilyRvalue::FakeAddressOf { place } => {
            visit_concrete_tys_in_family_place(place, f)?;
        }
        FamilyRvalue::AggregateTuple { fields } => {
            for field in fields {
                visit_concrete_tys_in_family_operand(field, f)?;
            }
        }
        FamilyRvalue::AggregateArray { elem_ty, elems } => {
            visit_concrete_tys_in_family_ty(elem_ty, f)?;
            for elem in elems {
                visit_concrete_tys_in_family_operand(elem, f)?;
            }
        }
        FamilyRvalue::AggregateStruct { ty, fields }
        | FamilyRvalue::AggregateAdtEnum { ty, fields, .. } => {
            visit_concrete_tys_in_family_ty(ty, f)?;
            for field in fields {
                visit_concrete_tys_in_family_operand(field, f)?;
            }
        }
        FamilyRvalue::AggregateOption { inner_ty, payload, .. } => {
            visit_concrete_tys_in_family_ty(inner_ty, f)?;
            if let Some(op) = payload {
                visit_concrete_tys_in_family_operand(op, f)?;
            }
        }
        FamilyRvalue::Repeat { operand, elem_ty, .. } => {
            visit_concrete_tys_in_family_operand(operand, f)?;
            visit_concrete_tys_in_family_ty(elem_ty, f)?;
        }
    }
    Ok(())
}

fn visit_concrete_tys_in_family_block<'a>(
    blk: &'a FamilyBlock,
    f: &mut impl FnMut(&'a ir::Ty) -> Result<(), String>,
) -> Result<(), String> {
    for stmt in &blk.statements {
        match stmt {
            FamilyStatement::Assign { value, .. } => {
                visit_concrete_tys_in_family_rvalue(value, f)?;
            }
            FamilyStatement::AssignPlace { place, value } => {
                visit_concrete_tys_in_family_place(place, f)?;
                visit_concrete_tys_in_family_rvalue(value, f)?;
            }
            FamilyStatement::PlaceMentionPlace { place } => {
                visit_concrete_tys_in_family_place(place, f)?;
            }
            FamilyStatement::StorageLive { .. }
            | FamilyStatement::StorageDead { .. }
            | FamilyStatement::PlaceMention { .. }
            | FamilyStatement::Nop => {}
        }
    }
    match &blk.terminator {
        FamilyTerminator::SwitchInt { operand, .. } => {
            visit_concrete_tys_in_family_operand(operand, f)?;
        }
        FamilyTerminator::Assert { cond, .. } => {
            visit_concrete_tys_in_family_operand(cond, f)?;
        }
        FamilyTerminator::CoreCall { op, args, dst, .. } => {
            match op {
                FamilyCoreCallOp::MemSizeOf(ty)
                | FamilyCoreCallOp::MemZeroed(ty)
                | FamilyCoreCallOp::MemSizeOfVal(ty)
                | FamilyCoreCallOp::MemReplace(ty)
                | FamilyCoreCallOp::PtrAdd { pointee: ty, .. }
                | FamilyCoreCallOp::PtrIsNull { pointee: ty, .. }
                | FamilyCoreCallOp::PtrIsAligned { pointee: ty, .. }
                | FamilyCoreCallOp::PtrReadUnaligned { ty, .. }
                | FamilyCoreCallOp::PtrWriteUnaligned { ty }
                | FamilyCoreCallOp::PtrCopyNonoverlapping { elem: ty, .. }
                | FamilyCoreCallOp::PtrCopyFromNonoverlapping { elem: ty }
                | FamilyCoreCallOp::NonNullNewUnchecked(ty)
                | FamilyCoreCallOp::SliceIsEmpty(ty)
                | FamilyCoreCallOp::SliceSplitAt { elem: ty, .. }
                | FamilyCoreCallOp::ArrayEq { elem: ty, .. }
                | FamilyCoreCallOp::StructuralArrayEq { elem: ty, .. }
                | FamilyCoreCallOp::RefValPartialEq { ty, .. }
                | FamilyCoreCallOp::ScalarClone { ty }
                | FamilyCoreCallOp::RefClone { ty }
                | FamilyCoreCallOp::OptionIsSome { inner: ty }
                | FamilyCoreCallOp::OptionIsNone { inner: ty }
                | FamilyCoreCallOp::SliceGet { elem: ty } => {
                    visit_concrete_tys_in_family_ty(ty, f)?;
                }
                FamilyCoreCallOp::ResultIsOk { ok_ty, err_ty }
                | FamilyCoreCallOp::ResultIsErr { ok_ty, err_ty }
                | FamilyCoreCallOp::TryBranchResult { ok: ok_ty, err: err_ty }
                | FamilyCoreCallOp::FromResidualResult { ok: ok_ty, err: err_ty }
                | FamilyCoreCallOp::OptionOkOr { ok: ok_ty, err: err_ty } => {
                    visit_concrete_tys_in_family_ty(ok_ty, f)?;
                    visit_concrete_tys_in_family_ty(err_ty, f)?;
                }
                FamilyCoreCallOp::PanicAbort
                | FamilyCoreCallOp::PtrCast { .. }
                | FamilyCoreCallOp::SliceLen
                | FamilyCoreCallOp::FloatAbs { .. }
                | FamilyCoreCallOp::FloatToBits { .. }
                | FamilyCoreCallOp::FloatFromBits { .. }
                | FamilyCoreCallOp::FloatMin { .. }
                | FamilyCoreCallOp::FloatMax { .. }
                | FamilyCoreCallOp::FloatClamp { .. }
                | FamilyCoreCallOp::FloatNextDown { .. }
                | FamilyCoreCallOp::FloatNextUp { .. }
                | FamilyCoreCallOp::FloatCopysign { .. }
                | FamilyCoreCallOp::UnitPartialEq { .. }
                | FamilyCoreCallOp::NumCheckedAdd(_)
                | FamilyCoreCallOp::NumCheckedSub(_)
                | FamilyCoreCallOp::NumCheckedMul(_)
                | FamilyCoreCallOp::IntFromInt { .. }
                | FamilyCoreCallOp::IntFromBool { .. }
                | FamilyCoreCallOp::CmpMin(_)
                | FamilyCoreCallOp::CmpMax(_)
                | FamilyCoreCallOp::FmtWriteStr
                | FamilyCoreCallOp::FmtDebugCall
                | FamilyCoreCallOp::FmtBuilderNew
                | FamilyCoreCallOp::FmtBuilderStep => {}
            }
            for a in args {
                visit_concrete_tys_in_family_operand(a, f)?;
            }
            visit_concrete_tys_in_family_place(dst, f)?;
        }
        FamilyTerminator::Call { args, .. } | FamilyTerminator::CallNe { args, .. } => {
            for a in args {
                visit_concrete_tys_in_family_operand(a, f)?;
            }
        }
        FamilyTerminator::CallVia { via, args, .. } => {
            match via {
                FamilyCallVia::RefPartialEq { .. } | FamilyCallVia::PartialOrd { .. } => {}
                FamilyCallVia::BoxClone { pointee } => {
                    visit_concrete_tys_in_family_ty(pointee, f)?;
                }
                FamilyCallVia::OptionClone { opt_ty, inner }
                | FamilyCallVia::OptionPartialEq { opt_ty, inner, .. } => {
                    visit_concrete_tys_in_family_ty(opt_ty, f)?;
                    visit_concrete_tys_in_family_ty(inner, f)?;
                }
            }
            for a in args {
                visit_concrete_tys_in_family_operand(a, f)?;
            }
        }
        FamilyTerminator::Drop { place, .. } => {
            visit_concrete_tys_in_family_place(place, f)?;
        }
        FamilyTerminator::Goto { .. }
        | FamilyTerminator::Ret
        | FamilyTerminator::UnwindResume
        | FamilyTerminator::Unreachable
        | FamilyTerminator::Unsupported => {}
    }
    Ok(())
}

fn find_local_enum_by_id(tcx: TyCtxt<'_>, id: u32) -> Result<Option<LocalDefId>, String> {
    let mut found = None;
    for local_did in tcx.iter_local_def_id() {
        if tcx.def_kind(local_did) == DefKind::Enum && enum_id(tcx, local_did.to_def_id()) == id {
            if found.is_some() {
                return Err(format!("ambiguous local enum id {id}"));
            }
            found = Some(local_did);
        }
    }
    Ok(found)
}

fn find_local_struct_by_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    path: &str,
) -> Result<Option<LocalDefId>, String> {
    let tail_name = path.rsplit("::").next().map(|s| s.strip_prefix("r#").unwrap_or(s));
    let mut found = None;
    for local_did in tcx.iter_local_def_id() {
        if tcx.def_kind(local_did) != DefKind::Struct {
            continue;
        }
        if let Some(tail) = tail_name
            && tcx.opt_item_name(local_did.to_def_id()).is_some_and(|sym| sym.as_str() != tail)
        {
            continue;
        }
        if canonical_def_path(tcx, local_did.to_def_id()) == path {
            if found.is_some() {
                return Err(format!("ambiguous crate-local struct path `{path}`"));
            }
            found = Some(local_did);
        }
    }
    Ok(found)
}

fn find_local_struct_by_id<'tcx>(tcx: TyCtxt<'tcx>, id: u32) -> Result<Option<LocalDefId>, String> {
    let mut found = None;
    for local_did in tcx.iter_local_def_id() {
        if tcx.def_kind(local_did) == DefKind::Struct && struct_id(tcx, local_did.to_def_id()) == id
        {
            if found.is_some() {
                return Err(format!("ambiguous crate-local struct id {id}"));
            }
            found = Some(local_did);
        }
    }
    Ok(found)
}

fn collect_params_in_order<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    out: &mut Vec<&'tcx ty::GenericParamDef>,
) {
    let generics = tcx.generics_of(def_id);
    if let Some(parent) = generics.parent {
        collect_params_in_order(tcx, parent, out);
    }
    for param in &generics.own_params {
        out.push(param);
    }
}

fn classify_const_param_ty(ty: ty::Ty<'_>) -> Option<ConstParamKind> {
    match *ty.kind() {
        ty::Bool => Some(ConstParamKind::Bool),
        ty::Char => Some(ConstParamKind::Char),
        ty::Int(i) => Some(ConstParamKind::Int(IntTy {
            width: match i {
                ty::IntTy::Isize => IntWidth::Isize,
                ty::IntTy::I8 => IntWidth::I8,
                ty::IntTy::I16 => IntWidth::I16,
                ty::IntTy::I32 => IntWidth::I32,
                ty::IntTy::I64 => IntWidth::I64,
                ty::IntTy::I128 => IntWidth::I128,
                #[allow(unreachable_patterns)]
                _ => return None,
            },
            signed: true,
        })),
        ty::Uint(u) => Some(ConstParamKind::Int(IntTy {
            width: match u {
                ty::UintTy::Usize => IntWidth::Isize,
                ty::UintTy::U8 => IntWidth::I8,
                ty::UintTy::U16 => IntWidth::I16,
                ty::UintTy::U32 => IntWidth::I32,
                ty::UintTy::U64 => IntWidth::I64,
                ty::UintTy::U128 => IntWidth::I128,
                #[allow(unreachable_patterns)]
                _ => return None,
            },
            signed: false,
        })),
        _ => None,
    }
}

fn extract_const_val<'tcx>(
    tcx: TyCtxt<'tcx>,
    ct: ty::Const<'tcx>,
    kind: ConstParamKind,
) -> Result<FamilyConstVal, String> {
    let mono_env = TypingEnv::fully_monomorphized();
    let ct = tcx
        .try_normalize_erasing_regions(mono_env, ty::Unnormalized::new(ct))
        .map_err(|_| format!("unnormalizable const arg `{ct:?}`"))?;
    let cty = reconstruct_ir_ty(tcx, &kind.to_ir_ty())?;
    let cval =
        ctfe::eval_mir_const_audited(tcx, mono_env, mir::Const::Ty(cty, ct), rustc_span::DUMMY_SP)?;
    let scalar =
        cval.try_to_scalar_int().ok_or_else(|| format!("non-scalar const arg `{ct:?}`"))?;
    let bits = scalar.to_bits_unchecked();
    let val = match kind {
        ConstParamKind::Bool => {
            if scalar.size().bits() != 8 || bits > 1 {
                return Err(format!("bool const arg `{ct:?}` has invalid scalar size or value"));
            }
            FamilyConstVal::Unsigned(bits)
        }
        ConstParamKind::Char => {
            if scalar.size().bits() != 32 {
                return Err(format!("char const arg `{ct:?}` scalar width disagrees with char"));
            }
            let code =
                u32::try_from(bits).map_err(|_| format!("char const arg `{bits}` out of range"))?;
            if char::from_u32(code).is_none() {
                return Err(format!("char const arg `{bits}` is not a valid Unicode scalar"));
            }
            FamilyConstVal::Unsigned(u128::from(code))
        }
        ConstParamKind::Int(ity) => {
            if scalar.size().bits() != u64::from(ity.width.bits()) {
                return Err(format!("const arg `{ct:?}` width disagrees with declared type"));
            }
            if ity.signed {
                let shift = 128 - ity.width.bits();
                FamilyConstVal::Signed(((bits as i128) << shift) >> shift)
            } else {
                FamilyConstVal::Unsigned(bits)
            }
        }
    };
    Ok(val)
}

fn admit_core_panicking_abort(tcx: TyCtxt<'_>) -> bool {
    tcx.sess.panic_strategy() == PanicStrategy::Abort
        && !tcx.lang_items().iter().any(|(lang_item, def)| {
            def.is_local() && matches!(lang_item, rustc_hir::LangItem::PanicImpl)
        })
}

fn classify_struct_repr(adt: ty::AdtDef<'_>, raw_ty: ty::Ty<'_>) -> Result<StructReprKind, String> {
    let repr = adt.repr();
    if repr.packed() || repr.simd() || repr.scalable() {
        return Err(format!(
            "packed, simd, or scalable struct representation in `{raw_ty:?}` is unsupported"
        ));
    }
    if repr.transparent() {
        return Ok(StructReprKind::ReprTransparent);
    }
    if repr.c() {
        if let Some(align) = repr.align {
            let bytes = u32::try_from(align.bytes())
                .map_err(|_| format!("align attribute overflows u32 in `{raw_ty:?}`"))?;
            return Ok(StructReprKind::ReprCAlign(bytes));
        }
        return Ok(StructReprKind::ReprCPlain);
    }
    Ok(StructReprKind::ReprRust)
}

fn adt_is_recursive<'tcx>(tcx: TyCtxt<'tcx>, root: DefId) -> bool {
    fn dfs<'tcx>(
        tcx: TyCtxt<'tcx>,
        root: DefId,
        cur: DefId,
        seen: &mut std::collections::HashSet<DefId>,
    ) -> bool {
        if !seen.insert(cur) {
            return false;
        }
        let adt = tcx.adt_def(cur);
        let id_args = ty::GenericArgs::identity_for_item(tcx, cur);
        let env = TypingEnv::non_body_analysis(tcx, cur);
        for field in adt.all_fields() {
            let fty = tcx
                .try_normalize_erasing_regions(env, field.ty(tcx, id_args))
                .unwrap_or_else(|_| field.ty(tcx, id_args).skip_normalization());
            for arg in fty.walk() {
                if let Some(t) = arg.as_type()
                    && let ty::Adt(inner_adt, _) = *t.kind()
                {
                    let inner_did = inner_adt.did();
                    if inner_did == root
                        || (inner_did.is_local() && dfs(tcx, root, inner_did, seen))
                    {
                        return true;
                    }
                }
            }
        }
        false
    }
    dfs(tcx, root, root, &mut std::collections::HashSet::new())
}

fn mentions_rec_binder_id(ty: &FamilyTy, id: u32) -> bool {
    match ty {
        FamilyTy::Concrete(inner) => !inner.rec_ty_wf(Some(id)),
        FamilyTy::Param(_) => false,
        FamilyTy::Ref { pointee, .. }
        | FamilyTy::RawPtr { pointee, .. }
        | FamilyTy::Slice(pointee)
        | FamilyTy::Box(pointee)
        | FamilyTy::Vec(pointee)
        | FamilyTy::Option(pointee) => mentions_rec_binder_id(pointee, id),
        FamilyTy::Array { elem, .. } => mentions_rec_binder_id(elem, id),
        FamilyTy::Tuple(fields)
        | FamilyTy::Struct { fields, .. }
        | FamilyTy::AdtEnum { variants: fields, .. } => {
            fields.iter().any(|f| mentions_rec_binder_id(f, id))
        }
    }
}

fn validate_generic_drop_type<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<ty::Ty<'tcx>>,
) -> Result<(), String> {
    let norm = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
        .map_err(|_| format!("unnormalizable dropped type `{t:?}`"))?;
    match *norm.kind() {
        ty::Bool
        | ty::Char
        | ty::Int(_)
        | ty::Uint(_)
        | ty::Float(_)
        | ty::FnDef(..)
        | ty::FnPtr(..)
        | ty::Never
        | ty::Ref(..)
        | ty::RawPtr(..)
        | ty::Param(_) => Ok(()),
        ty::Tuple(fields) => {
            for field in fields {
                validate_generic_drop_type(tcx, typing_env, field, visiting)?;
            }
            Ok(())
        }
        ty::Array(elem, _) | ty::Slice(elem) => {
            validate_generic_drop_type(tcx, typing_env, elem, visiting)
        }
        ty::Adt(adt, args) => {
            if adt.is_manually_drop() {
                return Err(format!(
                    "Drop of ManuallyDrop `{t:?}` is unsupported in family capture"
                ));
            }
            if visiting.contains(&norm) {
                return Ok(());
            }
            if ((tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OwnedBox)
                && is_sysroot_alloc_path(tcx, adt.did(), "alloc::boxed::Box"))
                || is_sysroot_alloc_path(tcx, adt.did(), "alloc::vec::Vec"))
                && matches!(args.len(), 1 | 2)
                && args.get(1).is_none_or(|a| {
                    a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty))
                })
                && let Some(inner) = args.first().and_then(|a| a.as_type())
            {
                return validate_generic_drop_type(tcx, typing_env, inner, visiting);
            }
            if matches!(
                core_def_path(tcx, adt.did()).as_deref(),
                Some("core::num::nonzero::NonZero" | "core::num::NonZero")
            ) && args.len() == 1
                && args[0]
                    .as_type()
                    .is_some_and(|inner| matches!(inner.kind(), ty::Int(_) | ty::Uint(_)))
            {
                return Ok(());
            }
            if adt.has_dtor(tcx) {
                return Err(format!(
                    "Drop of custom-Drop ADT `{t:?}` is unsupported in family capture"
                ));
            }
            if adt.is_union() {
                return Err(format!("Drop of union `{t:?}` is unsupported in family capture"));
            }
            visiting.push(norm);
            let res = adt.all_fields().try_for_each(|field| {
                let fty = tcx
                    .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                    .map_err(|_| format!("unnormalizable field in dropped `{t:?}`"))?;
                validate_generic_drop_type(tcx, typing_env, fty, visiting)
            });
            visiting.pop();
            res
        }
        _ => Err(format!("unsupported type `{t:?}` in generic drop glue check")),
    }
}

fn is_sysroot_core_path(tcx: TyCtxt<'_>, def: DefId, expected: &str) -> bool {
    core_def_path(tcx, def).as_deref() == Some(expected)
}

fn is_sysroot_alloc_path(tcx: TyCtxt<'_>, def: DefId, expected: &str) -> bool {
    core_or_alloc_def_path(tcx, def).as_deref() == Some(expected)
}

fn ir_mutability(m: AstMutability) -> Result<ir::Mutability, String> {
    match m {
        AstMutability::Not => Ok(ir::Mutability::Shared),
        AstMutability::Mut => Ok(ir::Mutability::Mut),
        #[allow(unreachable_patterns)]
        other => Err(format!("unsupported mutability `{other:?}` in family capture")),
    }
}

fn family_terminator_from_panic_abort(term: &ir::Terminator) -> Result<FamilyTerminator, String> {
    let ir::Terminator::CoreCall {
        op: ir::CoreCallOp::PanicAbort,
        args,
        dst,
        target: None,
        unwind,
    } = term
    else {
        return Err(format!("unexpected erased abort terminator `{term:?}` in family capture"));
    };
    if !dst.projection.is_empty() {
        return Err("projected destination on erased PanicAbort is unsupported".into());
    }
    let mut fam_args = Vec::with_capacity(args.len());
    for arg in args {
        match arg {
            ir::Operand::Constant { ty, lit } => fam_args.push(FamilyOperand::Constant {
                ty: FamilyTy::Concrete(ty.clone()),
                val: FamilyConst::Concrete(lit.clone()),
            }),
            other => {
                return Err(format!(
                    "unexpected operand `{other:?}` on erased PanicAbort in family capture"
                ));
            }
        }
    }
    Ok(FamilyTerminator::CoreCall {
        op: FamilyCoreCallOp::PanicAbort,
        args: fam_args,
        dst: FamilyPlace { local: dst.local, projection: Vec::new() },
        target: None,
        unwind: *unwind,
    })
}

fn translate_unwind_terminate_reason(
    reason: mir::UnwindTerminateReason,
    what: &str,
) -> Result<ir::UnwindTerminateReason, String> {
    match reason {
        mir::UnwindTerminateReason::Abi => Ok(ir::UnwindTerminateReason::Abi),
        mir::UnwindTerminateReason::InCleanup => Ok(ir::UnwindTerminateReason::InCleanup),
        #[allow(unreachable_patterns)]
        other => Err(format!(
            "unsupported unwind terminate reason `{other:?}` on {what} in family capture"
        )),
    }
}

fn translate_unwind(
    unwind: mir::UnwindAction,
    what: &str,
    mode: UnwindMode<'_>,
) -> Result<ir::UnwindAction, String> {
    match unwind {
        mir::UnwindAction::Continue => Ok(ir::UnwindAction::Continue),
        mir::UnwindAction::Unreachable => Ok(ir::UnwindAction::Unreachable),
        mir::UnwindAction::Terminate(reason) => Ok(ir::UnwindAction::Terminate {
            reason: translate_unwind_terminate_reason(reason, what)?,
        }),
        mir::UnwindAction::Cleanup(target) => match mode {
            UnwindMode::EraseDeadCleanup(blocks)
                if blocks.get(target.as_usize()).copied().unwrap_or(false) =>
            {
                Ok(ir::UnwindAction::Unreachable)
            }
            UnwindMode::LiveCleanup(blocks)
                if blocks.get(target.as_usize()).copied().unwrap_or(false) =>
            {
                Ok(ir::UnwindAction::Cleanup { block: target.as_u32() })
            }
            _ => Err(format!("cleanup unwinds on {what} are unsupported in family capture")),
        },
        #[allow(unreachable_patterns)]
        other => Err(format!("unsupported unwind action `{other:?}` on {what} in family capture")),
    }
}

fn translate_un_op(op: mir::UnOp) -> Result<ir::UnOp, String> {
    Ok(match op {
        mir::UnOp::Not => ir::UnOp::Not,
        mir::UnOp::Neg => ir::UnOp::Neg,
        mir::UnOp::PtrMetadata => ir::UnOp::PtrMetadata,
        #[allow(unreachable_patterns)]
        other => return Err(format!("unsupported unary op `{other:?}` in family capture")),
    })
}

fn translate_cast_kind(kind: mir::CastKind) -> Result<ir::CastKind, String> {
    match kind {
        mir::CastKind::IntToInt => Ok(ir::CastKind::IntToInt),
        mir::CastKind::PtrToPtr => Ok(ir::CastKind::PtrToPtr),
        mir::CastKind::PointerWithExposedProvenance => Ok(ir::CastKind::IntToPtr),
        mir::CastKind::PointerExposeProvenance => Ok(ir::CastKind::PtrToInt),
        mir::CastKind::PointerCoercion(
            rustc_middle::ty::adjustment::PointerCoercion::Unsize,
            _,
        ) => Ok(ir::CastKind::Unsize),
        other => Err(format!("unsupported cast kind `{other:?}` in family capture")),
    }
}

fn translate_bin_op(op: mir::BinOp) -> Result<ir::BinOp, String> {
    Ok(match op {
        mir::BinOp::BitAnd => ir::BinOp::BitAnd,
        mir::BinOp::BitOr => ir::BinOp::BitOr,
        mir::BinOp::BitXor => ir::BinOp::BitXor,
        mir::BinOp::Shl => ir::BinOp::Shl,
        mir::BinOp::ShlUnchecked => ir::BinOp::ShlUnchecked,
        mir::BinOp::Shr => ir::BinOp::Shr,
        mir::BinOp::ShrUnchecked => ir::BinOp::ShrUnchecked,
        mir::BinOp::Add => ir::BinOp::Add,
        mir::BinOp::Sub => ir::BinOp::Sub,
        mir::BinOp::Mul => ir::BinOp::Mul,
        mir::BinOp::AddUnchecked => ir::BinOp::AddUnchecked,
        mir::BinOp::SubUnchecked => ir::BinOp::SubUnchecked,
        mir::BinOp::MulUnchecked => ir::BinOp::MulUnchecked,
        mir::BinOp::Div => ir::BinOp::Div,
        mir::BinOp::Rem => ir::BinOp::Rem,
        mir::BinOp::AddWithOverflow => ir::BinOp::AddWithOverflow,
        mir::BinOp::SubWithOverflow => ir::BinOp::SubWithOverflow,
        mir::BinOp::MulWithOverflow => ir::BinOp::MulWithOverflow,
        mir::BinOp::Eq => ir::BinOp::Eq,
        mir::BinOp::Ne => ir::BinOp::Ne,
        mir::BinOp::Lt => ir::BinOp::Lt,
        mir::BinOp::Le => ir::BinOp::Le,
        mir::BinOp::Gt => ir::BinOp::Gt,
        mir::BinOp::Ge => ir::BinOp::Ge,
        mir::BinOp::Cmp => ir::BinOp::Cmp,
        mir::BinOp::Offset => ir::BinOp::Offset,
        #[allow(unreachable_patterns)]
        other => return Err(format!("unsupported binary op `{other:?}` in family capture")),
    })
}

fn translate_assert_msg(msg: &mir::AssertMessage<'_>) -> Result<ir::AssertKind, String> {
    Ok(match msg {
        mir::AssertKind::Overflow(op, _, _) => {
            ir::AssertKind::Overflow { op: translate_bin_op(*op)? }
        }
        mir::AssertKind::OverflowNeg(_) => ir::AssertKind::OverflowNeg,
        mir::AssertKind::DivisionByZero(_) => ir::AssertKind::DivByZero,
        mir::AssertKind::RemainderByZero(_) => ir::AssertKind::RemByZero,
        mir::AssertKind::BoundsCheck { .. } => ir::AssertKind::BoundsCheck,
        mir::AssertKind::MisalignedPointerDereference { .. } => ir::AssertKind::MisalignedPtrDeref,
        mir::AssertKind::NullPointerDereference => ir::AssertKind::NullPtrDeref,
        other => return Err(format!("unsupported AssertKind `{other:?}`")),
    })
}

fn decode_closed_const_lit<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    const_val: mir::ConstValue,
    raw_ty: ty::Ty<'tcx>,
    ty_ir: &ir::Ty,
) -> Result<ConstLit, String> {
    match ty_ir {
        ir::Ty::Unit | ir::Ty::FnDef { .. } => {
            if matches!(const_val, mir::ConstValue::ZeroSized) {
                Ok(ConstLit::ZeroSized)
            } else {
                Err("zero-sized constant lacks ZeroSized representation".into())
            }
        }
        ir::Ty::Bool
        | ir::Ty::Ordering
        | ir::Ty::Char
        | ir::Ty::Int(_)
        | ir::Ty::NonZero(_)
        | ir::Ty::Float { .. }
        | ir::Ty::FnPtr { .. } => {
            let width = match ty_ir {
                ir::Ty::Bool | ir::Ty::Ordering => 8,
                ir::Ty::Char => 32,
                ir::Ty::Int(ity) | ir::Ty::NonZero(ity) => ity.width.bits(),
                ir::Ty::Float { width } => width.bits_width().bits(),
                ir::Ty::FnPtr { .. } => ir::IntWidth::Isize.bits(),
                other => {
                    return Err(format!(
                        "unexpected scalar constant type `{other:?}` in family capture"
                    ));
                }
            };
            let bits = decode_scalar_bits(tcx, typing_env, const_val, raw_ty, width)?;
            Ok(ConstLit::Scalar { bits })
        }
        ir::Ty::Ref { mutability: ir::Mutability::Shared, .. }
        | ir::Ty::RawPtr { mutability: ir::Mutability::Shared, .. } => {
            decode_rodata_ref_lit(tcx, const_val, ty_ir)
        }
        ir::Ty::Array { .. } => {
            crate::extract::rvalues::decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, ty_ir)
        }
        ir::Ty::Struct(sty) => {
            if sty.layout().size() == 0 {
                if matches!(const_val, mir::ConstValue::ZeroSized) {
                    Ok(ConstLit::ZeroSized)
                } else {
                    Err("zero-sized struct constant lacks ZeroSized representation".into())
                }
            } else {
                crate::extract::rvalues::decode_rodata_bytes_lit(
                    tcx, typing_env, const_val, raw_ty, ty_ir,
                )
            }
        }
        ir::Ty::AdtEnum(aty) => {
            if aty.layout().size() == 0 {
                if matches!(const_val, mir::ConstValue::ZeroSized) {
                    Ok(ConstLit::ZeroSized)
                } else {
                    Err("zero-sized payload enum constant lacks ZeroSized representation".into())
                }
            } else {
                crate::extract::rvalues::decode_rodata_bytes_lit(
                    tcx, typing_env, const_val, raw_ty, ty_ir,
                )
            }
        }
        ir::Ty::Enum(ety) => match ety.tag_repr() {
            ir::EnumTagRepr::ZeroSized => {
                if matches!(const_val, mir::ConstValue::ZeroSized) {
                    Ok(ConstLit::ZeroSized)
                } else {
                    Err("zero-sized enum constant lacks ZeroSized representation".into())
                }
            }
            ir::EnumTagRepr::Scalar(tag) => {
                let bits = decode_scalar_bits(tcx, typing_env, const_val, raw_ty, tag.width.bits())?;
                Ok(ConstLit::Scalar { bits })
            }
        },
        _ => Err(format!("closed constant of type `{ty_ir:?}` is unsupported in family capture")),
    }
}

fn is_definitely_not_owned_data_family_ty(ty: &FamilyTy) -> bool {
    match ty {
        FamilyTy::Concrete(inner) => !inner.is_owned_data(),
        FamilyTy::Ref { .. }
        | FamilyTy::RawPtr { .. }
        | FamilyTy::Tuple(_)
        | FamilyTy::Slice(_) => true,
        FamilyTy::Param(_) => false,
        FamilyTy::Box(inner) => match inner.as_ref() {
            FamilyTy::Slice(elem) => is_definitely_not_owned_data_family_ty(elem),
            other => is_definitely_not_owned_data_family_ty(other),
        },
        FamilyTy::Vec(elem) | FamilyTy::Array { elem, .. } => {
            is_definitely_not_owned_data_family_ty(elem)
        }
        FamilyTy::Option(inner) => match inner.as_ref() {
            FamilyTy::Box(_) | FamilyTy::Vec(_) => is_definitely_not_owned_data_family_ty(inner),
            _ => true,
        },
        FamilyTy::Struct { fields, .. } | FamilyTy::AdtEnum { variants: fields, .. } => {
            fields.iter().any(is_definitely_not_owned_data_family_ty)
        }
    }
}

fn check_closure_shared_ref_upvar_family_ty(ty: &FamilyTy) -> Result<(), String> {
    if check_shared_ref_field_family_ty(ty, "closure upvar").is_ok() {
        return Ok(());
    }
    if let FamilyTy::Ref { mutability: ir::Mutability::Shared, pointee } = ty
        && let FamilyTy::Ref { mutability: ir::Mutability::Shared, .. } = pointee.as_ref()
    {
        return check_shared_ref_field_family_ty(pointee, "closure 2-level shared-ref upvar");
    }
    Err(format!("closure upvar `{ty:?}` is not an admitted read-only shared-ref upvar"))
}

fn check_closure_mut_ref_upvar_family_ty(ty: &FamilyTy) -> Result<(), String> {
    if check_owned_data_family_ty(ty, "closure upvar").is_ok() {
        return Ok(());
    }
    if let FamilyTy::Concrete(ir_ty) = ty
        && ir_ty.is_mut_ref_only_struct_field_v2()
    {
        return Ok(());
    }
    if let FamilyTy::Ref { pointee, .. } = ty {
        return match pointee.as_ref() {
            FamilyTy::Slice(elem) => check_owned_data_family_ty(elem, "closure ref-slice upvar"),
            FamilyTy::Concrete(ir::Ty::Str) => Ok(()),
            other => check_owned_data_family_ty(other, "closure ref upvar pointee"),
        };
    }
    Err(format!("closure upvar `{ty:?}` is not an admitted 1-level ref/owned FnMut upvar"))
}

fn check_family_closure_escapes<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def: DefId,
    body: &mir::Body<'tcx>,
) -> Result<(), String> {
    let own_closure = (tcx.def_kind(owner_def) == DefKind::Closure).then_some(owner_def);
    for (local, decl) in body.local_decls.iter_enumerated() {
        if !crate::extract::mentions_closure(decl.ty) {
            continue;
        }
        let Some(closure_def) = crate::extract::plain_closure_def(decl.ty) else {
            return Err(format!(
                "local {local:?} of type {:?} holds a closure inside another type",
                decl.ty
            ));
        };
        let _ = crate::extract::check_plain_closure_def(tcx, closure_def)?;
        let index = local.as_usize();
        if index == 0 {
            return Err(format!("returning a closure ({:?}) is unsupported", decl.ty));
        }
        if (1..=body.arg_count).contains(&index) && !(index == 1 && own_closure == Some(closure_def))
        {
            return Err(format!("passing a closure ({:?}) as an argument is unsupported", decl.ty));
        }
    }
    let local_decls = &body.local_decls;
    let place_mentions =
        |p: &mir::Place<'tcx>| crate::extract::mentions_closure(p.ty(local_decls, tcx).ty);
    let operand_mentions =
        |op: &mir::Operand<'tcx>| crate::extract::mentions_closure(op.ty(local_decls, tcx));
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        for stmt in &block.statements {
            if let mir::StatementKind::Assign(assign) = &stmt.kind {
                let escapes = match &assign.1 {
                    mir::Rvalue::Use(..) | mir::Rvalue::Ref(..) => false,
                    mir::Rvalue::Aggregate(kind, ops) => match &**kind {
                        mir::AggregateKind::Closure(..) => false,
                        _ => ops.iter().any(operand_mentions),
                    },
                    mir::Rvalue::Cast(_, op, dst_ty) => {
                        operand_mentions(op) || crate::extract::mentions_closure(*dst_ty)
                    }
                    mir::Rvalue::RawPtr(_, p)
                    | mir::Rvalue::Discriminant(p)
                    | mir::Rvalue::CopyForDeref(p) => place_mentions(p),
                    mir::Rvalue::Repeat(op, _)
                    | mir::Rvalue::UnaryOp(_, op)
                    | mir::Rvalue::WrapUnsafeBinder(op, _) => operand_mentions(op),
                    mir::Rvalue::BinaryOp(_, ops) => {
                        operand_mentions(&ops.0) || operand_mentions(&ops.1)
                    }
                    _ => false,
                };
                if escapes {
                    return Err(format!(
                        "{bb:?}: closure escapes via `{:?}` in family capture",
                        assign.1
                    ));
                }
            }
        }
        if let Some(term) = &block.terminator {
            match &term.kind {
                mir::TerminatorKind::Call { func, args, destination, target, .. } => {
                    let arg_mentions = args.iter().any(|a| operand_mentions(&a.node));
                    let dest_mentions = place_mentions(destination);
                    if arg_mentions || dest_mentions {
                        if target.is_none() || dest_mentions {
                            return Err(format!(
                                "{bb:?}: closure escapes through call in family capture"
                            ));
                        }
                        let ty::FnDef(callee_did, _) = *func.ty(local_decls, tcx).kind() else {
                            return Err(format!(
                                "{bb:?}: closure escapes through indirect call in family capture"
                            ));
                        };
                        let is_fn_trait = tcx
                            .trait_of_assoc(callee_did)
                            .and_then(|tid| tcx.fn_trait_kind_from_def_id(tid))
                            .is_some();
                        let is_local_fn = callee_did.is_local()
                            && matches!(
                                tcx.def_kind(callee_did),
                                DefKind::Fn | DefKind::AssocFn | DefKind::Closure
                            );
                        let is_comb = crate::mir_shared::is_admitted_core_combinator(tcx, callee_did);
                        if !is_fn_trait && !is_local_fn && !is_comb {
                            return Err(format!(
                                "{bb:?}: closure escapes through unmodeled call `{}` in family \
                                 capture",
                                canonical_def_path(tcx, callee_did)
                            ));
                        }
                    }
                }
                mir::TerminatorKind::TailCall { func, args, .. } => {
                    if operand_mentions(func) || args.iter().any(|a| operand_mentions(&a.node)) {
                        return Err(format!(
                            "{bb:?}: closure escapes through tail call in family capture"
                        ));
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn collect_family_fn_call_plans<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    erased_blocks: &[bool],
    ctx: &mut LoweringCtx<'tcx>,
) -> Result<BTreeSet<usize>, String> {
    let mut erased_tuple_locals = BTreeSet::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[bb.as_usize()] {
            continue;
        }
        let Some(term) = &data.terminator else {
            continue;
        };
        let mir::TerminatorKind::Call { func, args, destination, target: Some(_), .. } = &term.kind
        else {
            continue;
        };
        let mir::Operand::Constant(func_const) = func else {
            continue;
        };
        let ty::FnDef(callee_did, _fn_args) = *func_const.const_.ty().kind() else {
            continue;
        };
        let Some(trait_did) = tcx.trait_of_assoc(callee_did) else {
            continue;
        };
        if tcx.fn_trait_kind_from_def_id(trait_did).is_none()
            || core_or_alloc_def_path(tcx, callee_did).is_none()
        {
            continue;
        }
        if args.len() != 2 {
            return Err(format!("{bb:?}: Fn* call has {} args, expected 2", args.len()));
        }
        let tupled_ty = ctx.normalize_ty(args[1].node.ty(&body.local_decls, tcx))?;
        let ty::Tuple(elems) = *tupled_ty.kind() else {
            return Err(format!("{bb:?}: Fn* argument `{tupled_ty:?}` is not a tuple"));
        };
        let tuple_place = match &args[1].node {
            mir::Operand::Move(p) | mir::Operand::Copy(p) if p.projection.is_empty() => *p,
            other => {
                return Err(format!(
                    "{bb:?}: Fn* argument tuple `{other:?}` is not an unprojected local"
                ));
            }
        };
        crate::extract::check_fresh_tuple_temp(
            body,
            &term.kind,
            *destination,
            tuple_place,
            elems.is_empty(),
        )?;
        let assign_stmt_idx = data.statements.iter().enumerate().find_map(|(idx, stmt)| {
            if let mir::StatementKind::Assign(assign) = &stmt.kind
                && assign.0 == tuple_place
                && let mir::Rvalue::Aggregate(agg_kind, _) = &assign.1
                && matches!(**agg_kind, mir::AggregateKind::Tuple)
            {
                Some(idx)
            } else {
                None
            }
        });
        let mut fresh_arg_locals = Vec::with_capacity(elems.len());
        let mut arg_tys = Vec::with_capacity(elems.len());
        for elem in elems {
            let elem_fty = ctx.lower_ty(elem)?;
            let next_local = (body.local_decls.len() + ctx.extra_local_tys.len()) as u32;
            ctx.extra_local_tys.push(elem_fty.clone());
            fresh_arg_locals.push(next_local);
            arg_tys.push(elem_fty);
        }
        erased_tuple_locals.insert(tuple_place.local.as_usize());
        ctx.fn_call_plans.insert(
            bb,
            FamilyFnCallPlan {
                tuple_local: tuple_place.local.as_usize(),
                assign_stmt_idx,
                fresh_arg_locals,
                arg_tys,
            },
        );
    }
    let _ = fn_args_unused();
    Ok(erased_tuple_locals)
}

fn fn_args_unused() {}

fn reconstruct_sysroot_adt_enum_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty_ir: &ir::Ty,
    aety: &ir::AdtEnumTy,
) -> Result<ty::Ty<'tcx>, String> {
    let target_id = aety.layout().id();
    let err = || format!("cannot reconstruct non-local or synthetic payload enum id {target_id}");
    let verify = |cand: ty::Ty<'tcx>| -> bool {
        crate::extract::types::std_adt_id(cand) == target_id
            && extract_closed_nested_ty(tcx, cand).ok().as_ref() == Some(ty_ir)
    };
    let never_candidates = |field_ir: &ir::Ty| -> Result<Vec<ty::Ty<'tcx>>, String> {
        let primary = reconstruct_ir_ty(tcx, field_ir)?;
        let mut cands = vec![primary];
        if matches!(field_ir, ir::Ty::Never)
            && let Some(inf_did) = find_sysroot_core_did(tcx, "core::convert::Infallible")
        {
            cands.push(ty::Ty::new_adt(tcx, tcx.adt_def(inf_did), ty::List::empty()));
        }
        Ok(cands)
    };
    if aety.variants().len() == 2
        && let (Some(v0), Some(v1)) = (aety.variant(0), aety.variant(1))
    {
        if v0.fields().is_empty()
            && v1.fields().len() == 1
            && let Ok(opt_did) = resolve_family_enum_did(tcx, &FamilyEnumKind::CoreOption)
        {
            for inner in never_candidates(&v1.fields()[0])? {
                let cand = ty::Ty::new_adt(tcx, tcx.adt_def(opt_did), tcx.mk_args(&[inner.into()]));
                if verify(cand) {
                    return Ok(cand);
                }
            }
        }
        if v0.fields().len() == 1 && v1.fields().len() == 1 {
            let f0_cands = never_candidates(&v0.fields()[0])?;
            let f1_cands = never_candidates(&v1.fields()[0])?;
            if let Ok(res_did) = resolve_family_enum_did(tcx, &FamilyEnumKind::CoreResult) {
                for &f0 in &f0_cands {
                    for &f1 in &f1_cands {
                        let cand = ty::Ty::new_adt(
                            tcx,
                            tcx.adt_def(res_did),
                            tcx.mk_args(&[f0.into(), f1.into()]),
                        );
                        if verify(cand) {
                            return Ok(cand);
                        }
                    }
                }
            }
            if let Ok(cf_did) = resolve_family_enum_did(tcx, &FamilyEnumKind::CoreControlFlow) {
                for &f0 in &f0_cands {
                    for &f1 in &f1_cands {
                        let cand = ty::Ty::new_adt(
                            tcx,
                            tcx.adt_def(cf_did),
                            tcx.mk_args(&[f1.into(), f0.into()]),
                        );
                        if verify(cand) {
                            return Ok(cand);
                        }
                    }
                }
            }
        }
    }
    Err(err())
}

struct PromotedParamIndependenceChecker<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    owner_def: DefId,
    erased_owner_identity_args: ty::GenericArgsRef<'tcx>,
    seen_promoteds: BTreeSet<mir::Promoted>,
    pending_promoteds: Vec<mir::Promoted>,
    failed: bool,
}

impl<'tcx> PromotedParamIndependenceChecker<'tcx> {
    fn check_ty(&mut self, ty: ty::Ty<'tcx>) {
        if self.failed {
            return;
        }
        let Ok(norm) =
            self.tcx.try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(ty))
        else {
            self.failed = true;
            return;
        };
        if norm.has_non_region_param()
            || norm.has_non_region_infer()
            || norm.references_error()
            || norm.has_escaping_bound_vars()
        {
            self.failed = true;
        }
    }

    fn check_ty_const(&mut self, ct: ty::Const<'tcx>) {
        if self.failed {
            return;
        }
        let Ok(norm) =
            self.tcx.try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(ct))
        else {
            self.failed = true;
            return;
        };
        if norm.has_non_region_param()
            || norm.has_non_region_infer()
            || norm.references_error()
            || norm.has_escaping_bound_vars()
        {
            self.failed = true;
        }
    }

    fn check_args(&mut self, args: ty::GenericArgsRef<'tcx>) {
        for arg in args.iter() {
            if self.failed {
                return;
            }
            match arg.kind() {
                ty::GenericArgKind::Lifetime(_) => {}
                ty::GenericArgKind::Type(t) => self.check_ty(t),
                ty::GenericArgKind::Const(c) => self.check_ty_const(c),
            }
        }
    }

    fn check_mir_const(&mut self, constant: mir::Const<'tcx>) {
        if self.failed {
            return;
        }
        self.check_ty(constant.ty());
        match constant {
            mir::Const::Val(_, _) => {}
            mir::Const::Ty(_, ct) => self.check_ty_const(ct),
            mir::Const::Unevaluated(nested_uv, _) => {
                if nested_uv.def == self.owner_def
                    && let Some(nested_p) = nested_uv.promoted
                    && self.tcx.erase_and_anonymize_regions(nested_uv.args)
                        == self.erased_owner_identity_args
                {
                    if self.seen_promoteds.insert(nested_p) {
                        self.pending_promoteds.push(nested_p);
                    }
                } else {
                    self.check_args(nested_uv.args);
                }
            }
        }
    }
}

impl<'tcx> MirVisitor<'tcx> for PromotedParamIndependenceChecker<'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>, _ctx: mir::visit::TyContext) {
        self.check_ty(ty);
    }

    fn visit_ty_const(&mut self, ct: ty::Const<'tcx>, _location: mir::Location) {
        self.check_ty_const(ct);
    }

    fn visit_args(&mut self, args: &ty::GenericArgsRef<'tcx>, _location: mir::Location) {
        self.check_args(*args);
    }

    fn visit_const_operand(
        &mut self,
        constant: &mir::ConstOperand<'tcx>,
        _location: mir::Location,
    ) {
        self.check_mir_const(constant.const_);
    }

    fn visit_statement_debuginfo(
        &mut self,
        _stmt_debuginfo: &mir::StmtDebugInfo<'tcx>,
        _location: mir::Location,
    ) {
    }

    fn visit_ascribe_user_ty(
        &mut self,
        place: &mir::Place<'tcx>,
        variance: ty::Variance,
        _user_ty: &mir::UserTypeProjection,
        location: mir::Location,
    ) {
        self.visit_place(
            place,
            mir::visit::PlaceContext::NonUse(mir::visit::NonUseContext::AscribeUserTy(variance)),
            location,
        );
    }
}
#[cfg(test)]
pub(crate) mod tests {
    use std::{path::PathBuf, sync::Mutex};

    use rustc_abi::FieldIdx;
    use rustc_index::IndexVec;
    use rustc_middle::mir;

    use super::*;

    static TEST_COMPILER_LOCK: Mutex<()> = Mutex::new(());

    fn test_explicit_sysroot() -> PathBuf {
        for key in ["ANNEAL_SYSROOT", "ANNEAL_TEST_RUST_SYSROOT", "ANNEAL_RUST_SYSROOT"] {
            if let Some(dir) = std::env::var_os(key).filter(|v| !v.is_empty()) {
                return PathBuf::from(dir);
            }
        }
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let out = std::process::Command::new(rustc)
            .args(["--print", "sysroot"])
            .output()
            .expect("query rustc --print sysroot");
        assert!(
            out.status.success(),
            "rustc --print sysroot failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        PathBuf::from(String::from_utf8(out.stdout).expect("utf-8 sysroot").trim())
    }

    pub(crate) fn run_unit_tcx(name: &str, src: &str, f: impl FnOnce(TyCtxt<'_>) + Send) {
        run_unit_tcx_with(name, src, |_| {}, f)
    }

    /// [`run_unit_tcx`] with `configure` applied to the session options (for
    /// example to select `-Cpanic=abort`).
    pub(crate) fn run_unit_tcx_with(
        name: &str,
        src: &str,
        configure: impl FnOnce(&mut rustc_session::config::Options),
        f: impl FnOnce(TyCtxt<'_>) + Send,
    ) {
        let _guard = TEST_COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
            std::sync::atomic::AtomicBool::new(false);
        let sysroot = test_explicit_sysroot();
        let mut opts = rustc_session::config::Options::default();
        opts.sysroot.explicit = Some(sysroot.clone());
        opts.sysroot.default = sysroot;
        configure(&mut opts);
        let config = rustc_interface::Config {
            opts,
            crate_cfg: Vec::new(),
            crate_check_cfg: Vec::new(),
            input: rustc_session::config::Input::Str {
                name: rustc_span::FileName::Custom(name.into()),
                input: src.to_owned(),
            },
            output_dir: None,
            output_file: None,
            ice_file: None,
            file_loader: None,
            lint_caps: Default::default(),
            psess_created: None,
            track_state: None,
            register_lints: None,
            override_queries: None,
            extra_symbols: Vec::new(),
            make_codegen_backend: None,
            using_internal_features: &USING_INTERNAL_FEATURES,
        };
        rustc_interface::run_compiler(config, |compiler| {
            let krate = rustc_interface::passes::parse(&compiler.sess);
            rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, f);
        });
    }

    #[test]
    fn copy_for_deref_fails_closed() {
        run_unit_tcx("copy_for_deref_test", "pub fn helper<T>(x: T) -> T { x }", |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "helper")
                .expect("find helper");
            let mut ctx = LoweringCtx::new(tcx, helper).expect("init LoweringCtx");
            let local_decls: IndexVec<mir::Local, mir::LocalDecl<'_>> = IndexVec::new();
            let rv = mir::Rvalue::CopyForDeref(mir::Place::from(mir::Local::from_u32(1)));
            let err = ctx
                .lower_rvalue(&local_decls, &rv)
                .expect_err("CopyForDeref must fail closed in family capture");
            assert!(err.contains("CopyForDeref"), "unexpected error: {err}");
        });
    }

    #[test]
    fn projected_core_call_destination_and_projected_non_drop_fail_closed() {
        let src = r#"
pub fn core_call_helper<T>(out: &mut usize, pair: (u32, u32)) -> usize {
    let _ = (out, pair.0);
    core::mem::size_of::<T>()
}
"#;
        run_unit_tcx("projected_core_call_and_drop_test", src, |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "core_call_helper")
                .expect("find core_call_helper");
            let mut ctx = LoweringCtx::new(tcx, helper).expect("init LoweringCtx");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();

            // 1. Returning `CoreCall` with projected destination `(*_1)` must
            //    fail closed.
            let orig_call = mir_body
                .basic_blocks
                .iter()
                .find_map(|bb| match &bb.terminator.as_ref()?.kind {
                    term @ mir::TerminatorKind::Call { target: Some(_), .. } => Some(term.clone()),
                    _ => None,
                })
                .expect("find returning CoreCall terminator");
            let mir::TerminatorKind::Call {
                func, args, target, unwind, call_source, fn_span, ..
            } = orig_call
            else {
                unreachable!();
            };
            let projected_dst = mir::Place {
                local: mir::Local::from_u32(1),
                projection: tcx.mk_place_elems(&[mir::PlaceElem::Deref]),
            };
            let projected_call = mir::TerminatorKind::Call {
                func,
                args,
                destination: projected_dst,
                target,
                unwind,
                call_source,
                fn_span,
            };
            let call_err = ctx
                .lower_terminator(&mir_body, mir::START_BLOCK, false, &projected_call)
                .expect_err("returning CoreCall with projected destination must fail closed");
            assert!(
                call_err.contains("projected destination"),
                "unexpected projected CoreCall error: {call_err}"
            );

            // 2. Projected `Drop` on a concrete non-drop place `pair.0`
            //    (`_2.0 : u32`) must fail closed.
            let projected_drop_place = mir::Place {
                local: mir::Local::from_u32(2),
                projection: tcx.mk_place_elems(&[mir::PlaceElem::Field(
                    FieldIdx::from_usize(0),
                    tcx.types.u32,
                )]),
            };
            let projected_drop = mir::TerminatorKind::Drop {
                place: projected_drop_place,
                target: mir::BasicBlock::from_u32(0),
                unwind: mir::UnwindAction::Continue,
                replace: false,
                drop: None,
                async_fut: None,
            };
            let drop_err = ctx
                .lower_terminator(&mir_body, mir::START_BLOCK, false, &projected_drop)
                .expect_err("projected Drop on non-drop place must fail closed");
            assert!(
                drop_err.contains("projected Drop"),
                "unexpected projected non-drop Drop error: {drop_err}"
            );
        });
    }

    #[test]
    fn nested_non_null_in_family_ty_fails_closed() {
        let src = r#"
use std::ptr::NonNull;
pub fn tup_nn<T>(x: NonNull<u8>, y: *const T) -> *const T {
    let _p = (x, y);
    y
}
"#;
        run_unit_tcx("nested_non_null_family_test", src, |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "tup_nn")
                .expect("find tup_nn");
            let mut ctx = LoweringCtx::new(tcx, helper).expect("init LoweringCtx");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();
            let tuple_ty = mir_body
                .local_decls
                .iter()
                .map(|decl| decl.ty)
                .find(|t| matches!(t.kind(), ty::Tuple(elems) if elems.len() == 2))
                .expect("find (NonNull<u8>, *const T) local");
            let err = ctx
                .lower_ty(tuple_ty)
                .expect_err("nested NonNull in generic tuple must fail closed");
            assert!(err.contains("NonNull"), "unexpected error: {err}");
        });
    }

    #[test]
    fn cast_to_non_null_in_family_rvalue_fails_closed() {
        let src = r#"
use std::ptr::NonNull;
pub fn unsize_nn<T>(x: NonNull<[u8; 2]>, _y: *const T) -> NonNull<[u8]> {
    x
}
"#;
        run_unit_tcx("cast_to_non_null_family_test", src, |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "unsize_nn")
                .expect("find unsize_nn");
            let mut ctx = LoweringCtx::new(tcx, helper).expect("init LoweringCtx");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();
            let cast_rv = mir_body
                .basic_blocks
                .iter()
                .flat_map(|bb| bb.statements.iter())
                .find_map(|stmt| match &stmt.kind {
                    mir::StatementKind::Assign(assign)
                        if matches!(assign.1, mir::Rvalue::Cast(..)) =>
                    {
                        Some(assign.1.clone())
                    }
                    _ => None,
                })
                .expect("find Unsize cast targeting NonNull<[u8]>");
            let err = ctx
                .lower_rvalue(&mir_body.local_decls, &cast_rv)
                .expect_err("Unsize cast targeting NonNull must fail closed");
            assert!(
                err.contains(
                    "only `NonNull::new_unchecked` and `NonNull::cast` may produce a NonNull"
                ),
                "unexpected error: {err}"
            );
        });
    }

    #[test]
    fn fail_closed_catchalls_for_mir_ops_and_concrete_ir_types() {
        run_unit_tcx("fail_closed_family_catchalls", "pub fn helper<T>(x: T) -> T { x }", |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "helper")
                .expect("find helper");
            let mut ctx = LoweringCtx::new(tcx, helper).expect("init LoweringCtx");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();
            let local_decls: IndexVec<mir::Local, mir::LocalDecl<'_>> = IndexVec::new();

            assert_eq!(translate_bin_op(mir::BinOp::Add), Ok(ir::BinOp::Add));
            assert_eq!(translate_bin_op(mir::BinOp::Offset), Ok(ir::BinOp::Offset));
            assert_eq!(translate_un_op(mir::UnOp::Not), Ok(ir::UnOp::Not));
            assert_eq!(translate_un_op(mir::UnOp::PtrMetadata), Ok(ir::UnOp::PtrMetadata));
            assert_eq!(ir_mutability(AstMutability::Not), Ok(ir::Mutability::Shared));
            assert_eq!(ir_mutability(AstMutability::Mut), Ok(ir::Mutability::Mut));
            assert_eq!(mutability_to_ast(ir::Mutability::Shared), Ok(AstMutability::Not));
            assert_eq!(mutability_to_ast(ir::Mutability::Mut), Ok(AstMutability::Mut));
            assert_eq!(
                int_ty_to_rustc(tcx, IntTy { width: IntWidth::I32, signed: true }),
                Ok(tcx.types.i32)
            );

            let cleanup_err = translate_unwind(
                mir::UnwindAction::Cleanup(mir::BasicBlock::from_u32(0)),
                "call",
                UnwindMode::RefuseCleanup,
            )
            .expect_err("cleanup unwind must fail closed");
            assert!(cleanup_err.contains("cleanup unwinds"), "unexpected error: {cleanup_err}");

            let cast_err = translate_cast_kind(mir::CastKind::IntToFloat)
                .expect_err("IntToFloat cast must fail closed");
            assert!(cast_err.contains("unsupported cast kind"), "unexpected error: {cast_err}");

            let rec_err = reconstruct_ir_ty(tcx, &ir::Ty::RecSelf { id: 1 })
                .expect_err("RecSelf reconstruction must fail closed");
            assert!(
                rec_err.contains("cannot reconstruct concrete ir::Ty"),
                "unexpected error: {rec_err}"
            );

            let rv = mir::Rvalue::WrapUnsafeBinder(
                mir::Operand::Copy(mir::Place::from(mir::Local::from_u32(1))),
                tcx.types.u32,
            );
            let rv_err = ctx
                .lower_rvalue(&local_decls, &rv)
                .expect_err("WrapUnsafeBinder rvalue must fail closed");
            assert!(rv_err.contains("unsupported rvalue"), "unexpected error: {rv_err}");

            let stmt = mir::StatementKind::FakeRead(Box::new((
                mir::FakeReadCause::ForLet(None),
                mir::Place::from(mir::Local::from_u32(1)),
            )));
            let stmt_err = ctx
                .lower_statement(&local_decls, &stmt)
                .expect_err("FakeRead statement must fail closed");
            assert!(stmt_err.contains("unsupported statement"), "unexpected error: {stmt_err}");

            let term = mir::TerminatorKind::FalseEdge {
                real_target: mir::BasicBlock::from_u32(0),
                imaginary_target: mir::BasicBlock::from_u32(0),
            };
            let term_err = ctx
                .lower_terminator(&mir_body, mir::START_BLOCK, false, &term)
                .expect_err("FalseEdge terminator must fail closed");
            assert!(term_err.contains("unsupported terminator"), "unexpected error: {term_err}");

            let synth = StructTy::try_new_synthetic(
                "test:synthetic".to_owned(),
                4,
                2,
                vec![0],
                vec![ir::Ty::Int(IntTy { width: IntWidth::I32, signed: false })],
            )
            .expect("build synthetic struct");
            let nested = ir::Ty::Tuple {
                fields: vec![
                    ir::Ty::Bool,
                    ir::Ty::Ref {
                        mutability: ir::Mutability::Shared,
                        pointee: Box::new(ir::Ty::Struct(synth.clone())),
                    },
                ],
            };
            let mut found = Vec::new();
            collect_synthetic_structs_in_ty(&nested, &mut found)
                .expect("collect_synthetic_structs_in_ty on supported types");
            assert_eq!(found, vec![&synth]);
        });
    }

    #[test]
    fn atomic_pointee_in_family_ty_fails_closed() {
        let src = r#"
use std::sync::atomic::AtomicU8;
pub struct Holder { pub p: *mut AtomicU8 }
pub fn atomic_ptr<T>(p: *mut AtomicU8, h: Holder, y: *const T) -> *const T {
    let _p = p;
    let _h = h;
    y
}
"#;
        run_unit_tcx("atomic_pointee_family_test", src, |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "atomic_ptr")
                .expect("find atomic_ptr");
            let mut ctx = LoweringCtx::new(tcx, helper).expect("init LoweringCtx");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();
            let ptr_ty = mir_body
                .local_decls
                .iter()
                .map(|decl| decl.ty)
                .find(|t| matches!(t.kind(), ty::RawPtr(pointee, _) if pointee.is_adt()))
                .expect("find *mut AtomicU8 local");
            let err = ctx.lower_ty(ptr_ty).expect_err("an atomic pointee must fail closed");
            assert!(
                err.contains("atomic types are unsupported in generic family capture"),
                "unexpected error: {err}"
            );
            let holder_ty = mir_body
                .local_decls
                .iter()
                .map(|decl| decl.ty)
                .find(|t| t.is_adt())
                .expect("find Holder local");
            let err =
                ctx.lower_ty(holder_ty).expect_err("a struct-wrapped atomic must fail closed");
            assert!(
                err.contains("atomic types are unsupported in generic family capture"),
                "unexpected error: {err}"
            );
        });
    }

    #[test]
    fn atomic_mention_check_terminates_on_polymorphic_recursion() {
        let src = r#"
pub struct Poly<T>(pub *const Poly<Option<T>>, pub T);
pub fn poly<T>(p: Poly<u8>, y: *const T) -> *const T {
    let _p = p;
    y
}
"#;
        run_unit_tcx("atomic_poly_family_test", src, |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "poly")
                .expect("find poly");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();
            let poly_ty = mir_body
                .local_decls
                .iter()
                .map(|decl| decl.ty)
                .find(|t| t.is_adt())
                .expect("find Poly<u8> local");
            // The expansion cap stops the walk, which then fails closed.
            assert!(mentions_core_atomic(tcx, poly_ty));
        });
    }

    #[test]
    fn open_nested_non_null_in_family_ty_fails_closed() {
        let src = r#"
use std::ptr::NonNull;
pub fn open_nn<T>(x: NonNull<T>, r: &NonNull<T>) -> NonNull<T> {
    let _ = r;
    x
}
pub fn nested_nn_nn<T>(x: NonNull<NonNull<T>>) -> NonNull<NonNull<T>> {
    x
}
"#;
        run_unit_tcx("open_nested_non_null_family_test", src, |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "open_nn")
                .expect("find open_nn");
            let mut ctx = LoweringCtx::new(tcx, helper).expect("init LoweringCtx");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();
            let top_nn = mir_body.local_decls[mir::Local::from_u32(1)].ty;
            assert!(
                matches!(
                    ctx.lower_ty(top_nn).expect("top-level open NonNull<T> must lower"),
                    FamilyTy::RawPtr { mutability: ir::Mutability::Mut, .. }
                ),
                "top-level open NonNull<T> must lower to *mut T"
            );
            let ref_nn_ty = mir_body.local_decls[mir::Local::from_u32(2)].ty;
            let err = ctx
                .lower_ty(ref_nn_ty)
                .expect_err("nested open NonNull<T> behind reference must fail closed");
            assert!(err.contains("nested `core::ptr::NonNull`"), "unexpected error: {err}");

            let nested_fn = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "nested_nn_nn")
                .expect("find nested_nn_nn");
            let mut nested_ctx = LoweringCtx::new(tcx, nested_fn).expect("init LoweringCtx");
            let nested_body = tcx.mir_drops_elaborated_and_const_checked(nested_fn).borrow();
            let nn_nn_ty = nested_body.local_decls[mir::Local::from_u32(1)].ty;
            let err =
                nested_ctx.lower_ty(nn_nn_ty).expect_err("NonNull<NonNull<T>> must fail closed");
            assert!(err.contains("nested `core::ptr::NonNull`"), "unexpected error: {err}");
        });
    }

    #[test]
    fn non_scalar_const_arg_in_family_fails_closed() {
        let src = "pub fn helper<T>(x: T) -> T { x }\n";
        run_unit_tcx("non_scalar_const_arg_family_test", src, |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "helper")
                .expect("find helper");
            let ctx = LoweringCtx::new(tcx, helper).expect("init LoweringCtx");
            let branch = ty::ValTree::from_branches(tcx, []);
            let non_scalar = ty::Const::new_value(tcx, branch, tcx.types.unit);
            let err = ctx
                .lower_const_generic_arg(
                    non_scalar,
                    ConstParamKind::Int(IntTy { width: IntWidth::Isize, signed: false }),
                )
                .expect_err("non-scalar const generic arg must fail closed");
            assert!(
                err.contains("non-scalar const generic arg"),
                "unexpected non-scalar const error: {err}"
            );
        });
    }

    #[test]
    fn cleanup_unwind_edge_requires_erased_target_in_family() {
        let bb0 = mir::BasicBlock::from_u32(0);
        let bb1 = mir::BasicBlock::from_u32(1);
        let bb2 = mir::BasicBlock::from_u32(2);
        let erase = UnwindMode::EraseDeadCleanup(&[false, true]);
        assert_eq!(
            translate_unwind(mir::UnwindAction::Cleanup(bb1), "drop", erase),
            Ok(ir::UnwindAction::Unreachable)
        );
        let err = translate_unwind(mir::UnwindAction::Cleanup(bb0), "drop", erase)
            .expect_err("cleanup unwind targeting non-erased block must fail closed");
        assert!(err.contains("cleanup unwinds"), "unexpected error: {err}");
        let err = translate_unwind(mir::UnwindAction::Cleanup(bb2), "drop", erase)
            .expect_err("cleanup unwind targeting out-of-bounds block must fail closed");
        assert!(err.contains("cleanup unwinds"), "unexpected error: {err}");

        let live = UnwindMode::LiveCleanup(&[false, true]);
        assert_eq!(
            translate_unwind(mir::UnwindAction::Cleanup(bb1), "drop", live),
            Ok(ir::UnwindAction::Cleanup { block: 1 })
        );
        let err = translate_unwind(mir::UnwindAction::Cleanup(bb0), "drop", live)
            .expect_err("live cleanup unwind targeting non-cleanup block must fail closed");
        assert!(err.contains("cleanup unwinds"), "unexpected error: {err}");
        let err = translate_unwind(mir::UnwindAction::Cleanup(bb2), "drop", live)
            .expect_err("live cleanup unwind targeting out-of-bounds block must fail closed");
        assert!(err.contains("cleanup unwinds"), "unexpected error: {err}");

        let err = translate_unwind(mir::UnwindAction::Cleanup(bb1), "drop", UnwindMode::RefuseCleanup)
            .expect_err("cleanup unwind under RefuseCleanup must fail closed");
        assert!(err.contains("cleanup unwinds"), "unexpected error: {err}");
    }

    #[test]
    fn unwind_cleanup_block_in_family_preserves_live_cleanup() {
        let _guard = TEST_COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
            std::sync::atomic::AtomicBool::new(false);
        let src = r#"
pub fn drop_two_boxes<T>(x: Box<T>, y: Box<T>) -> Box<T> {
    let _ = y;
    x
}
"#;
        let sysroot = test_explicit_sysroot();
        let mut opts = rustc_session::config::Options::default();
        opts.sysroot.explicit = Some(sysroot.clone());
        opts.sysroot.default = sysroot;
        opts.crate_types = vec![rustc_session::config::CrateType::Rlib];
        opts.cg.opt_level = "0".to_owned();
        opts.debug_assertions = false;
        opts.cg.debug_assertions = Some(false);
        opts.cg.overflow_checks = Some(false);
        opts.cg.panic = Some(PanicStrategy::Unwind);
        opts.unstable_opts.mir_preserve_ub = true;
        opts.unstable_opts.mir_opt_level = Some(0);
        opts.unstable_opts.allow_features = Some(Vec::new());
        crate::ctfe::clear_staged_session_declared_env();
        let config = rustc_interface::Config {
            opts,
            crate_cfg: Vec::new(),
            crate_check_cfg: Vec::new(),
            input: rustc_session::config::Input::Str {
                name: rustc_span::FileName::Custom("unwind_cleanup_family_test".into()),
                input: src.to_owned(),
            },
            output_dir: None,
            output_file: None,
            ice_file: None,
            file_loader: None,
            lint_caps: Default::default(),
            psess_created: None,
            track_state: None,
            register_lints: None,
            override_queries: Some(crate::family::override_session_queries),
            extra_symbols: Vec::new(),
            make_codegen_backend: None,
            using_internal_features: &USING_INTERNAL_FEATURES,
        };
        rustc_interface::run_compiler(config, |compiler| {
            let krate = rustc_interface::passes::parse(&compiler.sess);
            rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, |tcx| {
                let func = tcx
                    .hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == "drop_two_boxes")
                    .expect("find drop_two_boxes");
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(func).borrow();
                assert!(
                    mir_body.basic_blocks.iter().any(|bb| bb.is_cleanup),
                    "expected drop_two_boxes to contain at least one cleanup block"
                );
                let mut check_ctx = LoweringCtx::new(tcx, func).expect("init LoweringCtx");
                let err_resume = check_ctx
                    .lower_terminator(
                        &mir_body,
                        mir::START_BLOCK,
                        false,
                        &mir::TerminatorKind::UnwindResume,
                    )
                    .expect_err("UnwindResume outside cleanup block must fail closed");
                assert!(err_resume.contains("UnwindResume"), "unexpected error: {err_resume}");
                let err_term = check_ctx
                    .lower_terminator(
                        &mir_body,
                        mir::START_BLOCK,
                        false,
                        &mir::TerminatorKind::UnwindTerminate(
                            mir::UnwindTerminateReason::InCleanup,
                        ),
                    )
                    .expect_err("UnwindTerminate outside cleanup block must fail closed");
                assert!(err_term.contains("UnwindTerminate"), "unexpected error: {err_term}");
                let err_ret = check_ctx
                    .lower_terminator(
                        &mir_body,
                        mir::BasicBlock::from_u32(1),
                        true,
                        &mir::TerminatorKind::Return,
                    )
                    .expect_err("Return inside cleanup block must fail closed");
                assert!(
                    err_ret.contains("Return terminator in cleanup"),
                    "unexpected error: {err_ret}"
                );
                drop(mir_body);

                let family = lower_family(tcx, func)
                    .expect("-Cpanic=unwind cleanup blocks must lower live in lower_family");
                assert!(
                    family.blocks.iter().any(|b| b.cleanup),
                    "expected live cleanup=true block under -Cpanic=unwind"
                );
                assert!(
                    family.blocks.iter().any(|b| {
                        b.cleanup && matches!(b.terminator, FamilyTerminator::UnwindResume)
                    }),
                    "expected UnwindResume terminator in cleanup block under -Cpanic=unwind"
                );

                let u32_inst = ty::Instance::try_resolve(
                    tcx,
                    TypingEnv::fully_monomorphized(),
                    func.to_def_id(),
                    tcx.mk_args(&[tcx.types.u32.into()]),
                )
                .expect("resolve drop_two_boxes::<u32>")
                .expect("resolved drop_two_boxes::<u32>");
                let ga = extract_closed_gen_args(tcx, &family, u32_inst, &|_| None)
                    .expect("extract GenArgs for drop_two_boxes::<u32>");
                let concrete = crate::family::parity::extract_concrete_body(tcx, u32_inst, &|_| None)
                    .expect("extract concrete drop_two_boxes::<u32>");
                crate::family::parity::check_parity(&family, &ga, &concrete)
                    .expect("live -Cpanic=unwind cleanup family must match concrete capture");
            });
        });
    }

    #[test]
    fn mem_zeroed_non_null_in_family_fails_closed() {
        let src = r#"
#![allow(invalid_value)]
extern crate core;
use core::ptr::NonNull;
pub fn zeroed_nn<T>() -> NonNull<T> {
    unsafe { core::mem::zeroed() }
}
pub fn zeroed_generic<T>() -> T {
    unsafe { core::mem::zeroed() }
}
"#;
        run_unit_tcx("mem_zeroed_nn_family_test", src, |tcx| {
            let zeroed_nn = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "zeroed_nn")
                .expect("find zeroed_nn");
            let mut ctx = LoweringCtx::new(tcx, zeroed_nn).expect("init LoweringCtx");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(zeroed_nn).borrow();
            let call_term = mir_body
                .basic_blocks
                .iter()
                .find_map(|bb| match &bb.terminator.as_ref()?.kind {
                    term @ mir::TerminatorKind::Call { target: Some(_), .. } => Some(term.clone()),
                    _ => None,
                })
                .expect("find core::mem::zeroed call terminator");
            let err = ctx
                .lower_terminator(&mir_body, mir::START_BLOCK, false, &call_term)
                .expect_err("core::mem::zeroed::<NonNull<T>> must fail closed");
            assert!(err.contains("null NonNull"), "unexpected zeroed NonNull error: {err}");

            let zeroed_gen = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "zeroed_generic")
                .expect("find zeroed_generic");
            let mut gen_ctx = LoweringCtx::new(tcx, zeroed_gen).expect("init LoweringCtx");
            let gen_body = tcx.mir_drops_elaborated_and_const_checked(zeroed_gen).borrow();
            let gen_call = gen_body
                .basic_blocks
                .iter()
                .find_map(|bb| match &bb.terminator.as_ref()?.kind {
                    term @ mir::TerminatorKind::Call { target: Some(_), .. } => Some(term.clone()),
                    _ => None,
                })
                .expect("find generic core::mem::zeroed call terminator");
            let lowered_term = gen_ctx
                .lower_terminator(&gen_body, mir::START_BLOCK, false, &gen_call)
                .expect("lower open core::mem::zeroed::<T>");
            assert!(
                matches!(
                    lowered_term,
                    FamilyTerminator::CoreCall { op: FamilyCoreCallOp::MemZeroed(_), .. }
                ),
                "expected FamilyCoreCallOp::MemZeroed, got {lowered_term:?}"
            );
            assert_eq!(gen_ctx.mem_zeroed_tys, vec![FamilyTy::Param(0)]);
        });
    }

    #[test]
    fn unmodeled_generic_required_const_in_family_fails_closed() {
        let src = r#"
pub fn good_const<T>() -> usize {
    const {
        assert!(core::mem::size_of::<T>() > 0);
    }
    core::mem::size_of::<T>()
}
pub fn bad_non_unit<T>() -> usize {
    const { core::mem::size_of::<T>() }
}
pub fn bad_needs_drop<T>() {
    const {
        assert!(!core::mem::needs_drop::<T>());
    }
}
pub fn bad_loop<const N: usize>() {
    const {
        let mut i = 0;
        while i < N {
            i += 1;
        }
        assert!(i == N);
    }
}
"#;
        run_unit_tcx("unmodeled_req_const_family_test", src, |tcx| {
            let find_req = |name: &str| {
                let def = tcx
                    .hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                    .expect("find test fn");
                let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                let req = body
                    .required_consts
                    .as_deref()
                    .expect("required_consts present")
                    .iter()
                    .find(|c| c.const_.has_non_region_param())
                    .expect("find generic required_const")
                    .const_;
                (def, req)
            };

            let (good_def, good_req) = find_req("good_const");
            let mut good_ctx = LoweringCtx::new(tcx, good_def).expect("init LoweringCtx");
            let (_, _, hyp) = lower_generic_required_const(&mut good_ctx, good_req)
                .expect("pure size_of const assertion must lower");
            assert_eq!(hyp.program.fns.len(), 1);

            let (nu_def, nu_req) = find_req("bad_non_unit");
            let mut nu_ctx = LoweringCtx::new(tcx, nu_def).expect("init LoweringCtx");
            let nu_err = lower_generic_required_const(&mut nu_ctx, nu_req)
                .expect_err("non-unit generic required const must fail closed");
            assert!(
                nu_err.contains("non-unit generic required const"),
                "unexpected non-unit error: {nu_err}"
            );

            let (nd_def, nd_req) = find_req("bad_needs_drop");
            let mut nd_ctx = LoweringCtx::new(tcx, nd_def).expect("init LoweringCtx");
            let nd_err = lower_generic_required_const(&mut nd_ctx, nd_req)
                .expect_err("unmodeled sysroot call in const must fail closed");
            assert!(nd_err.contains("unsupported"), "unexpected needs_drop error: {nd_err}");

            let (lp_def, lp_req) = find_req("bad_loop");
            let mut lp_ctx = LoweringCtx::new(tcx, lp_def).expect("init LoweringCtx");
            let lp_err = lower_generic_required_const(&mut lp_ctx, lp_req)
                .expect_err("loop in generic required const must fail closed");
            assert!(lp_err.contains("loop or cycle"), "unexpected loop error: {lp_err}");
        });
    }

    #[test]
    fn failing_generic_required_const_at_concrete_instance_fails_gen_args() {
        let _guard = TEST_COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
            std::sync::atomic::AtomicBool::new(false);
        let src = r#"
pub fn require_non_zst<T>() -> usize {
    const {
        assert!(core::mem::size_of::<T>() > 0);
    }
    core::mem::size_of::<T>()
}
"#;
        let sysroot = test_explicit_sysroot();
        let mut opts = rustc_session::config::Options::default();
        opts.sysroot.explicit = Some(sysroot.clone());
        opts.sysroot.default = sysroot;
        opts.crate_types = vec![rustc_session::config::CrateType::Rlib];
        opts.cg.opt_level = "0".to_owned();
        opts.debug_assertions = false;
        opts.cg.debug_assertions = Some(false);
        opts.cg.overflow_checks = Some(false);
        opts.cg.panic = Some(PanicStrategy::Abort);
        opts.unstable_opts.mir_preserve_ub = true;
        opts.unstable_opts.mir_opt_level = Some(0);
        opts.unstable_opts.allow_features = Some(Vec::new());
        crate::ctfe::clear_staged_session_declared_env();
        let config = rustc_interface::Config {
            opts,
            crate_cfg: Vec::new(),
            crate_check_cfg: Vec::new(),
            input: rustc_session::config::Input::Str {
                name: rustc_span::FileName::Custom("req_const_gen_args_test".into()),
                input: src.to_owned(),
            },
            output_dir: None,
            output_file: None,
            ice_file: None,
            file_loader: None,
            lint_caps: Default::default(),
            psess_created: None,
            track_state: None,
            register_lints: None,
            override_queries: Some(crate::family::override_session_queries),
            extra_symbols: Vec::new(),
            make_codegen_backend: None,
            using_internal_features: &USING_INTERNAL_FEATURES,
        };
        let mut checked_unit_err = false;
        let _ = rustc_driver::catch_fatal_errors(|| {
            rustc_interface::run_compiler(config, |compiler| {
                let krate = rustc_interface::passes::parse(&compiler.sess);
                rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, |tcx| {
                    let func = tcx
                        .hir_crate_items(())
                        .definitions()
                        .find(|d| tcx.def_path_str(d.to_def_id()) == "require_non_zst")
                        .expect("find require_non_zst");
                    let fam = lower_family(tcx, func).expect("lower require_non_zst");
                    assert_eq!(fam.hypotheses.const_assertions.len(), 1);

                    let mono_env = TypingEnv::fully_monomorphized();
                    let u32_inst = ty::Instance::try_resolve(
                        tcx,
                        mono_env,
                        func.to_def_id(),
                        tcx.mk_args(&[tcx.types.u32.into()]),
                    )
                    .unwrap()
                    .unwrap();
                    extract_closed_gen_args(tcx, &fam, u32_inst, &|_| None)
                        .expect("require_non_zst::<u32> must pass GenArgs extraction");

                    let unit_inst = ty::Instance::try_resolve(
                        tcx,
                        mono_env,
                        func.to_def_id(),
                        tcx.mk_args(&[tcx.types.unit.into()]),
                    )
                    .unwrap()
                    .unwrap();
                    assert!(
                        extract_closed_gen_args(tcx, &fam, unit_inst, &|_| None).is_err(),
                        "require_non_zst::<()> must fail closed in extract_closed_gen_args"
                    );
                    checked_unit_err = true;
                });
            });
        });
        assert!(checked_unit_err, "unit_inst check must execute before fatal error abort");
    }

    #[test]
    fn pure_safe_core_auto_admission_and_multi_param_trait_projections() {
        let src = r#"
extern crate core;
use core::cmp::Ordering;
use core::ops::Add;

pub trait Convert<U> {
    fn convert(&self) -> U;
}

pub trait Sensor {
    type Sample;
    fn read(&self) -> Self::Sample;
}

pub unsafe trait UnsafeMarker {
    fn touch(&self) -> u32;
}

pub fn use_pure_core_reverse<const N: usize>(x: [u32; N], ord: Ordering) -> ([u32; N], Ordering) {
    (x, ord.reverse())
}

pub fn use_pure_core_option_and_then<const N: usize>(x: Option<u32>, _arr: [u32; N]) -> Option<u32> {
    x.and_then(|v| Some(v))
}

pub fn use_multi_param_trait<T: Convert<U>, U>(x: &T) -> U {
    x.convert()
}

pub fn use_assoc_type_projection<S: Sensor<Sample = i64>>(s: &S) -> i64 {
    s.read()
}

pub fn use_core_add_assoc<T: Add<T, Output = T>>(a: T, b: T) -> T {
    a + b
}

pub fn bad_unsafe_trait<T: UnsafeMarker>(x: &T) -> u32 {
    x.touch()
}

pub fn bad_hint_black_box<T>(x: T) -> T {
    core::hint::black_box(x)
}
"#;
        let _guard = TEST_COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
            std::sync::atomic::AtomicBool::new(false);
        let sysroot = test_explicit_sysroot();
        let mut opts = rustc_session::config::Options::default();
        opts.sysroot.explicit = Some(sysroot.clone());
        opts.sysroot.default = sysroot;
        opts.crate_types = vec![rustc_session::config::CrateType::Rlib];
        opts.cg.opt_level = "0".to_owned();
        opts.debug_assertions = false;
        opts.cg.debug_assertions = Some(false);
        opts.cg.overflow_checks = Some(false);
        opts.cg.panic = Some(PanicStrategy::Abort);
        opts.unstable_opts.mir_preserve_ub = true;
        opts.unstable_opts.mir_opt_level = Some(0);
        opts.unstable_opts.allow_features = Some(Vec::new());
        crate::ctfe::clear_staged_session_declared_env();
        let config = rustc_interface::Config {
            opts,
            crate_cfg: Vec::new(),
            crate_check_cfg: Vec::new(),
            input: rustc_session::config::Input::Str {
                name: rustc_span::FileName::Custom("pure_core_and_multi_param_traits_test".into()),
                input: src.to_owned(),
            },
            output_dir: None,
            output_file: None,
            ice_file: None,
            file_loader: None,
            lint_caps: Default::default(),
            psess_created: None,
            track_state: None,
            register_lints: None,
            override_queries: Some(crate::family::override_session_queries),
            extra_symbols: Vec::new(),
            make_codegen_backend: None,
            using_internal_features: &USING_INTERNAL_FEATURES,
        };
        rustc_interface::run_compiler(config, |compiler| {
            let krate = rustc_interface::passes::parse(&compiler.sess);
            rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, |tcx| {
                let find_fn = |name: &str| {
                    tcx.hir_crate_items(())
                        .definitions()
                        .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                        .unwrap_or_else(|| panic!("find `{name}`"))
                };
                for ok_name in [
                    "use_pure_core_reverse",
                    "use_pure_core_option_and_then",
                    "use_multi_param_trait",
                    "use_assoc_type_projection",
                    "use_core_add_assoc",
                ] {
                    let f = find_fn(ok_name);
                    lower_family(tcx, f)
                        .unwrap_or_else(|e| panic!("expected `{ok_name}` to lower cleanly: {e}"));
                }
                for bad_name in ["bad_unsafe_trait", "bad_hint_black_box"] {
                    let f = find_fn(bad_name);
                    assert!(
                        lower_family(tcx, f).is_err(),
                        "expected `{bad_name}` to fail closed in lower_family"
                    );
                }
            });
        });
    }

    #[test]
    fn state_mutating_fnmut_closures_and_const_generic_exprs() {
        let src = r#"
pub fn generic_mut_closure<const N: usize>(xs: &[i64; N]) -> i64 {
    let mut acc = 0i64;
    let mut add = |x: i64| {
        acc = acc.wrapping_add(x);
    };
    let mut i = 0;
    while i < N {
        add(xs[i]);
        i += 1;
    }
    acc
}

pub fn generic_const_expr_inline<const N: usize, const M: usize>() -> usize {
    (const { N + 1 }) + (const { N * M })
}

pub fn generic_f64_is_nan<const N: usize>(x: f64) -> bool {
    x.is_nan()
}

pub fn bad_raw_ptr_fnmut_closure<const N: usize>(xs: &[i64; N]) -> i64 {
    let mut acc = 0i64;
    let p = &raw const acc;
    let mut g = || -> usize {
        acc = acc.wrapping_add(1);
        p as usize
    };
    g() as i64 + xs.len() as i64
}
"#;
        let _guard = TEST_COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
            std::sync::atomic::AtomicBool::new(false);
        let sysroot = test_explicit_sysroot();
        let mut opts = rustc_session::config::Options::default();
        opts.sysroot.explicit = Some(sysroot.clone());
        opts.sysroot.default = sysroot;
        opts.crate_types = vec![rustc_session::config::CrateType::Rlib];
        opts.cg.opt_level = "0".to_owned();
        opts.debug_assertions = false;
        opts.cg.debug_assertions = Some(false);
        opts.cg.overflow_checks = Some(false);
        opts.cg.panic = Some(PanicStrategy::Abort);
        opts.unstable_opts.mir_preserve_ub = true;
        opts.unstable_opts.mir_opt_level = Some(0);
        opts.unstable_opts.allow_features = Some(Vec::new());
        crate::ctfe::clear_staged_session_declared_env();
        let config = rustc_interface::Config {
            opts,
            crate_cfg: Vec::new(),
            crate_check_cfg: Vec::new(),
            input: rustc_session::config::Input::Str {
                name: rustc_span::FileName::Custom("fnmut_const_expr_test.rs".into()),
                input: src.to_owned(),
            },
            output_dir: None,
            output_file: None,
            ice_file: None,
            file_loader: None,
            lint_caps: Default::default(),
            psess_created: None,
            track_state: None,
            register_lints: None,
            override_queries: Some(crate::family::override_session_queries),
            extra_symbols: Vec::new(),
            make_codegen_backend: None,
            using_internal_features: &USING_INTERNAL_FEATURES,
        };
        rustc_interface::run_compiler(config, |compiler| {
            let krate = rustc_interface::passes::parse(&compiler.sess);
            rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, |tcx| {
                let find_fn = |name: &str| {
                    tcx.hir_crate_items(())
                        .definitions()
                        .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                        .unwrap_or_else(|| panic!("find `{name}`"))
                };
                for ok_name in
                    ["generic_mut_closure", "generic_const_expr_inline", "generic_f64_is_nan"]
                {
                    let f = find_fn(ok_name);
                    let body = lower_family(tcx, f)
                        .unwrap_or_else(|e| panic!("expected `{ok_name}` to lower cleanly: {e}"));
                    let mut lean = String::new();
                    crate::family::try_emit_lean_family(&mut lean, ok_name, &body)
                        .unwrap_or_else(|e| panic!("expected `{ok_name}` to emit Lean cleanly: {e}"));
                    assert!(!lean.is_empty());
                }
                let bad = find_fn("bad_raw_ptr_fnmut_closure");
                assert!(
                    lower_family(tcx, bad).is_err(),
                    "raw-pointer-capturing FnMut closure must fail closed"
                );
            });
        });
        // Direct unit check on FamilyConstExpr evaluation & overflow fail-closed.
        let usize_kind = ConstParamKind::Int(IntTy { width: IntWidth::Isize, signed: false });
        let expr = FamilyConstExpr::Binary {
            op: FamilyConstBinOp::Add,
            lhs: Box::new(FamilyConstExpr::Binary {
                op: FamilyConstBinOp::Mul,
                lhs: Box::new(FamilyConstExpr::ConstParam { slot: 0, kind: usize_kind }),
                rhs: Box::new(FamilyConstExpr::ConstParam { slot: 1, kind: usize_kind }),
                kind: usize_kind,
            }),
            rhs: Box::new(FamilyConstExpr::Lit {
                val: FamilyConstVal::Unsigned(1),
                kind: usize_kind,
            }),
            kind: usize_kind,
        };
        assert_eq!(
            expr.eval_with_consts(&[FamilyConstVal::Unsigned(3), FamilyConstVal::Unsigned(4)])
                .unwrap(),
            FamilyConstVal::Unsigned(13)
        );
        assert!(
            expr.eval_with_consts(&[
                FamilyConstVal::Unsigned(u64::MAX as u128),
                FamilyConstVal::Unsigned(2),
            ])
            .is_err(),
            "overflowing const-generic expression must fail closed"
        );
    }
}
