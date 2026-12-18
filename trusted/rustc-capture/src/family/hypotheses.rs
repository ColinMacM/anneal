// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fail-closed `tcx.predicates_of` classifier for MIR family capture.
//!
//! Maps every predicate returned by `tcx.predicates_of(def)` ("the
//! (elaborated) *predicates* of the definition ... that must be proven true at
//! usage sites", including parent `impl`/trait chain via
//! `instantiate_identity`) onto `Anneal.Generics.ClaimShape`'s seven permitted
//! safety-claim [`HypClass`]es or explicit Profile v2 irrelevance dispositions
//! ([`PredicateDisposition`]), failing closed on any unmapped trait,
//! projection, const-expression obligation, or negative bound:
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L416-L423
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L20-L29

use std::collections::HashSet;

use rustc_hir::LangItem;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::DefId;

use super::ir::{ConstParamKind, FamilyConstVal, FamilyTy};
use crate::{
    extract::{core_def_path, sysroot_core_crate},
    ir::IntWidth,
};

/// Mirrors `Anneal.Generics.HypClass`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HypClass {
    Admission,
    BuiltinBound,
    Layout,
    ProgramLink,
    UnsafeTraitContract,
    Containment,
    ConstAssertion,
}

/// Mirrors `Anneal.Generics.PredicateDisposition`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PredicateDisposition {
    Mapped(HypClass),
    ErasedLifetime,
    ThreadIsolation,
    UnpinOrAuto,
    MaybeSized,
    UnusedSafeTraitBound,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassifiedPredicate {
    pub raw_text: String,
    pub disposition: PredicateDisposition,
}

/// Built-in type-bound hypothesis emitted into `Hyp_f p a`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BuiltinHyp {
    CopyOk(FamilyTy),
    Sized(FamilyTy),
}

/// Const-parameter range obligation derived from `ClauseKind::ConstArgHasType`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstBoundHyp {
    pub slot: usize,
    pub kind: ConstParamKind,
}

/// Runtime literal value inside a lowered `0`-TCB `Anneal.Generics.ConstSkel`
/// assertion skeleton.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilySkelVal {
    Unit,
    Bool(bool),
    IntVal { width: IntWidth, signed: bool, val: FamilyConstVal },
    NonZero { width: IntWidth, val: u128 },
    OptionInt { width: IntWidth, signed: bool, val: Option<FamilyConstVal> },
}

/// Place projection step inside a const-skeleton frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilySkelProj {
    Field(usize),
    DowncastField { variant: usize, idx: usize },
}

/// Place addressing a local slot and optional projections inside a const
/// skeleton.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilySkelPlace {
    pub local_id: u32,
    pub projs: Vec<FamilySkelProj>,
}

/// Operand inside a const-skeleton expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilySkelOperand {
    Place(FamilySkelPlace),
    ConstVal(FamilySkelVal),
    ConstParam { slot: usize, kind: ConstParamKind },
}

/// Binary operator mirroring `Anneal.Generics.ConstSkel.SkelBinOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilySkelBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    AddWithOverflow,
    SubWithOverflow,
    MulWithOverflow,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    CheckedAdd,
    CheckedSub,
    CheckedMul,
    DivCeil,
    NextMultipleOf,
    IsMultipleOf,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Unary operator mirroring `Anneal.Generics.ConstSkel.SkelUnOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilySkelUnOp {
    Not,
    Neg,
}

/// Expression mirroring `Anneal.Generics.ConstSkel.SkelExpr`, with `SizeOf`
/// and `AlignOf` parameterized by open [`FamilyTy`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilySkelExpr {
    Use(FamilySkelOperand),
    BinOp { op: FamilySkelBinOp, lhs: FamilySkelOperand, rhs: FamilySkelOperand },
    UnOp { op: FamilySkelUnOp, opnd: FamilySkelOperand },
    CastInt { width: IntWidth, signed: bool, opnd: FamilySkelOperand },
    MkNonZero { width: IntWidth, opnd: FamilySkelOperand },
    NonZeroGet(FamilySkelOperand),
    MkOptionNone { width: IntWidth, signed: bool },
    MkOptionSome { width: IntWidth, signed: bool, opnd: FamilySkelOperand },
    OptionIsSome(FamilySkelOperand),
    OptionIsNone(FamilySkelOperand),
    OptionUnwrap(FamilySkelOperand),
    MkStruct(Vec<FamilySkelOperand>),
    MkEnum { variant: usize, fields: Vec<FamilySkelOperand> },
    Discriminant(FamilySkelPlace),
    SizeOf(FamilyTy),
    AlignOf(FamilyTy),
}

/// Statement mirroring `Anneal.Generics.ConstSkel.SkelStmt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilySkelStmt {
    Assign { dst_local: u32, expr: FamilySkelExpr },
    Nop,
}

/// Terminator mirroring `Anneal.Generics.ConstSkel.SkelTerm`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilySkelTerm {
    Goto(u32),
    SwitchInt { discr: FamilySkelOperand, branches: Vec<(FamilyConstVal, u32)>, otherwise: u32 },
    Assert { cond: FamilySkelOperand, expected: bool, target: u32 },
    Call { fn_idx: usize, args: Vec<FamilySkelOperand>, dst_local: u32, target: u32 },
    Return,
    PanicFail,
}

/// Basic block mirroring `Anneal.Generics.ConstSkel.SkelBlock`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilySkelBlock {
    pub stmts: Vec<FamilySkelStmt>,
    pub term: FamilySkelTerm,
}

/// Function mirroring `Anneal.Generics.ConstSkel.SkelFn`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilySkelFn {
    pub arg_count: usize,
    pub local_count: usize,
    pub blocks: Vec<FamilySkelBlock>,
}

/// Complete const-skeleton program mirroring
/// `Anneal.Generics.ConstSkel.SkelProgram`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilySkelProgram {
    pub ptr_bits: u32,
    pub fns: Vec<FamilySkelFn>,
    pub entry_fn: usize,
}

/// Lowered pure generic `required_consts` assertion mapped onto
/// `HypClass::ConstAssertion` (`Anneal.Generics.ConstSkel.ConstOk`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstAssertionHyp {
    pub def_path: String,
    pub fuel: u32,
    pub program: FamilySkelProgram,
}

/// Complete classified hypothesis obligations for a [`super::ir::FamilyBody`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HypSpec {
    pub predicates: Vec<ClassifiedPredicate>,
    pub builtins: Vec<BuiltinHyp>,
    pub const_bounds: Vec<ConstBoundHyp>,
    pub const_assertions: Vec<ConstAssertionHyp>,
}

fn is_sysroot_core_item(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    !def_id.is_local() && Some(def_id.krate) == sysroot_core_crate(tcx)
}

fn is_irrelevant_auto_trait(tcx: TyCtxt<'_>, trait_did: DefId) -> bool {
    // Allowlist only reviewed sysroot `core` marker/auto traits that impose no
    // soundness obligation modeled separately (`Send`/`Sync` are classified as
    // `ThreadIsolation`; `Freeze` is never ignored).
    is_sysroot_core_item(tcx, trait_did)
        && matches!(
            core_def_path(tcx, trait_did).as_deref(),
            Some(
                "core::marker::Unpin"
                    | "core::panic::unwind_safe::UnwindSafe"
                    | "core::panic::unwind_safe::RefUnwindSafe"
            )
        )
}

/// Classify every predicate returned by
/// `tcx.predicates_of(def_id).instantiate_identity(tcx)`.
///
/// Fails closed on any non-lifetime higher-ranked binder, negative trait
/// polarity, unsupported trait bound, projection obligation, or unevaluated
/// const-expression constraint.
pub(crate) fn classify_predicates<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    called_traits: &HashSet<DefId>,
    mut lower_ty: impl FnMut(ty::Ty<'tcx>) -> Result<FamilyTy, String>,
    mut map_const_param: impl FnMut(ty::Const<'tcx>) -> Result<(usize, ConstParamKind), String>,
) -> Result<HypSpec, String> {
    let mut spec = HypSpec::default();
    let typing_env = ty::TypingEnv::non_body_analysis(tcx, def_id);
    let instantiated = tcx.predicates_of(def_id).instantiate_identity(tcx);

    for (raw_clause, _span) in instantiated.into_iter() {
        let clause = tcx
            .try_normalize_erasing_regions(typing_env, raw_clause)
            .unwrap_or_else(|_| raw_clause.skip_norm_wip());
        let raw_text = format!("{clause:?}");
        if clause
            .kind()
            .bound_vars()
            .iter()
            .any(|bv| !matches!(bv, ty::BoundVariableKind::Region(_)))
        {
            return Err(format!("unsupported non-lifetime binder in predicate `{raw_text}`"));
        }
        let kind = tcx.instantiate_bound_regions_with_erased(clause.kind());
        let disposition = match kind {
            ty::ClauseKind::RegionOutlives(_) | ty::ClauseKind::TypeOutlives(_) => {
                PredicateDisposition::ErasedLifetime
            }
            ty::ClauseKind::ConstArgHasType(ct, ct_ty) => {
                let (slot, expected_kind) = map_const_param(ct).map_err(|err| {
                    format!("unsupported const-type predicate `{raw_text}`: {err}")
                })?;
                let lowered_ty = lower_ty(ct_ty).map_err(|err| {
                    format!("unsupported const parameter type in `{raw_text}`: {err}")
                })?;
                if lowered_ty != super::ir::FamilyTy::Concrete(expected_kind.to_ir_ty()) {
                    return Err(format!(
                        "const parameter predicate `{raw_text}` type disagrees with declared kind"
                    ));
                }
                if !spec.const_bounds.iter().any(|b| b.slot == slot) {
                    spec.const_bounds.push(ConstBoundHyp { slot, kind: expected_kind });
                }
                PredicateDisposition::Mapped(HypClass::ConstAssertion)
            }
            ty::ClauseKind::Trait(trait_pred) => {
                if trait_pred.polarity != ty::PredicatePolarity::Positive {
                    return Err(format!(
                        "negative or reserved trait polarity is unsupported: `{raw_text}`"
                    ));
                }
                let trait_did = trait_pred.def_id();
                let self_ty = trait_pred.self_ty();
                let is_fn_trait = is_sysroot_core_item(tcx, trait_did)
                    && tcx.fn_trait_kind_from_def_id(trait_did).is_some()
                    && trait_pred.trait_ref.args.len() == 2
                    && matches!(self_ty.kind(), ty::Param(_));
                if is_fn_trait {
                    let tupled = trait_pred.trait_ref.args[1].as_type().ok_or_else(|| {
                        format!("Fn* trait bound `{raw_text}` missing argument tuple type")
                    })?;
                    let norm_tupled = tcx
                        .try_normalize_erasing_regions(
                            ty::TypingEnv::non_body_analysis(tcx, def_id),
                            ty::Unnormalized::new(tupled),
                        )
                        .map_err(|_| format!("unnormalizable Fn* argument tuple in `{raw_text}`"))?;
                    let ty::Tuple(elems) = *norm_tupled.kind() else {
                        return Err(format!("Fn* trait bound `{raw_text}` argument is not a tuple"));
                    };
                    for elem in elems {
                        let _ = lower_ty(elem).map_err(|err| {
                            format!("unsupported Fn* argument type `{elem:?}` in `{raw_text}`: {err}")
                        })?;
                    }
                    let _ = lower_ty(self_ty).map_err(|err| {
                        format!("unsupported Fn* receiver type `{self_ty:?}` in `{raw_text}`: {err}")
                    })?;
                    spec.predicates.push(ClassifiedPredicate {
                        raw_text,
                        disposition: PredicateDisposition::Mapped(HypClass::ProgramLink),
                    });
                    continue;
                }
                if trait_pred.trait_ref.args.len() == 1
                    && tcx.lang_items().copy_trait() == Some(trait_did)
                    && is_sysroot_core_item(tcx, trait_did)
                {
                    let lowered = lower_ty(self_ty).map_err(|err| {
                        format!("unsupported `Copy` subject in `{raw_text}`: {err}")
                    })?;
                    spec.builtins.push(BuiltinHyp::CopyOk(lowered));
                    PredicateDisposition::Mapped(HypClass::BuiltinBound)
                } else if trait_pred.trait_ref.args.len() == 1
                    && tcx.lang_items().sized_trait() == Some(trait_did)
                    && is_sysroot_core_item(tcx, trait_did)
                {
                    let lowered = lower_ty(self_ty).map_err(|err| {
                        format!("unsupported `Sized` subject in `{raw_text}`: {err}")
                    })?;
                    spec.builtins.push(BuiltinHyp::Sized(lowered));
                    PredicateDisposition::Mapped(HypClass::BuiltinBound)
                } else if trait_pred.trait_ref.args.len() == 1
                    && (tcx.lang_items().get(LangItem::MetaSized) == Some(trait_did)
                        || tcx.lang_items().get(LangItem::PointeeSized) == Some(trait_did))
                    && is_sysroot_core_item(tcx, trait_did)
                {
                    PredicateDisposition::MaybeSized
                } else if trait_pred.trait_ref.args.len() == 1
                    && ((tcx.lang_items().sync_trait() == Some(trait_did)
                        && is_sysroot_core_item(tcx, trait_did))
                        || core_def_path(tcx, trait_did).as_deref() == Some("core::marker::Send")
                        || core_def_path(tcx, trait_did).as_deref() == Some("core::marker::Sync"))
                {
                    PredicateDisposition::ThreadIsolation
                } else if trait_pred.trait_ref.args.len() == 1
                    && ((tcx.lang_items().unpin_trait() == Some(trait_did)
                        && is_sysroot_core_item(tcx, trait_did))
                        || is_irrelevant_auto_trait(tcx, trait_did))
                {
                    PredicateDisposition::UnpinOrAuto
                } else if tcx.trait_def(trait_did).safety == rustc_hir::Safety::Safe
                    && matches!(self_ty.kind(), ty::Param(_))
                {
                    // Admit both unary and multi-parameter safe trait bounds
                    // (e.g. `T: From<U>`, `T: Add<Rhs>`, `T: Convert<A, B>`)
                    // provided every non-region generic argument lowers cleanly
                    // into the family type/const space. `unsafe trait` bounds
                    // remain strictly refused.
                    for arg in trait_pred.trait_ref.args.iter().skip(1) {
                        match arg.kind() {
                            ty::GenericArgKind::Lifetime(_) => {}
                            ty::GenericArgKind::Type(t) => {
                                let _ = lower_ty(t).map_err(|err| {
                                    format!(
                                        "unsupported trait bound argument `{t:?}` in \
                                         `{raw_text}`: {err}"
                                    )
                                })?;
                            }
                            ty::GenericArgKind::Const(c) => {
                                let _ = map_const_param(c).map_err(|err| {
                                    format!(
                                        "unsupported const trait bound argument `{c:?}` in \
                                         `{raw_text}`: {err}"
                                    )
                                })?;
                            }
                        }
                    }
                    if called_traits.contains(&trait_did) {
                        PredicateDisposition::Mapped(HypClass::ProgramLink)
                    } else {
                        PredicateDisposition::UnusedSafeTraitBound
                    }
                } else {
                    return Err(format!("unmapped trait predicate `{raw_text}` in family capture"));
                }
            }
            ty::ClauseKind::Projection(proj_pred) => {
                let proj_did = proj_pred.projection_term.def_id();
                let self_ty = proj_pred.projection_term.self_ty();
                let is_fn_once_output = tcx.lang_items().fn_once_output() == Some(proj_did)
                    && is_sysroot_core_item(tcx, proj_did)
                    && matches!(self_ty.kind(), ty::Param(_))
                    && proj_pred.projection_term.args.len() == 2;
                if is_fn_once_output {
                    let tupled = proj_pred.projection_term.args[1].as_type().ok_or_else(|| {
                        format!("FnOnce::Output predicate `{raw_text}` missing argument tuple")
                    })?;
                    let norm_tupled = tcx
                        .try_normalize_erasing_regions(
                            ty::TypingEnv::non_body_analysis(tcx, def_id),
                            ty::Unnormalized::new(tupled),
                        )
                        .map_err(|_| {
                            format!("unnormalizable FnOnce::Output args in `{raw_text}`")
                        })?;
                    let ty::Tuple(elems) = *norm_tupled.kind() else {
                        return Err(format!("FnOnce::Output args not a tuple in `{raw_text}`"));
                    };
                    for elem in elems {
                        let _ = lower_ty(elem).map_err(|err| {
                            format!(
                                "unsupported FnOnce::Output arg `{elem:?}` in `{raw_text}`: {err}"
                            )
                        })?;
                    }
                    let out_ty = proj_pred.term.as_type().ok_or_else(|| {
                        format!("FnOnce::Output predicate `{raw_text}` has non-type RHS")
                    })?;
                    let _ = lower_ty(out_ty).map_err(|err| {
                        format!(
                            "unsupported FnOnce::Output return type `{out_ty:?}` in \
                             `{raw_text}`: {err}"
                        )
                    })?;
                    PredicateDisposition::Mapped(HypClass::ProgramLink)
                } else if matches!(self_ty.kind(), ty::Param(_))
                    && let Some(parent_trait) = tcx.trait_of_assoc(proj_did)
                    && tcx.trait_def(parent_trait).safety == rustc_hir::Safety::Safe
                {
                    // General associated-type projection on a safe trait
                    // (e.g. `T: Iterator<Item = u32>`, `T: Add<Output = T>`,
                    // `T: Sensor<Sample = i64>`): validate every non-region
                    // trait argument and the projected RHS type.
                    for arg in proj_pred.projection_term.args.iter().skip(1) {
                        match arg.kind() {
                            ty::GenericArgKind::Lifetime(_) => {}
                            ty::GenericArgKind::Type(t) => {
                                let _ = lower_ty(t).map_err(|err| {
                                    format!(
                                        "unsupported projection argument `{t:?}` in \
                                         `{raw_text}`: {err}"
                                    )
                                })?;
                            }
                            ty::GenericArgKind::Const(c) => {
                                let _ = map_const_param(c).map_err(|err| {
                                    format!(
                                        "unsupported const projection argument `{c:?}` in \
                                         `{raw_text}`: {err}"
                                    )
                                })?;
                            }
                        }
                    }
                    let out_ty = proj_pred.term.as_type().ok_or_else(|| {
                        format!("projection predicate `{raw_text}` has non-type RHS")
                    })?;
                    let _ = lower_ty(out_ty).map_err(|err| {
                        format!(
                            "unsupported projection RHS type `{out_ty:?}` in `{raw_text}`: {err}"
                        )
                    })?;
                    PredicateDisposition::Mapped(HypClass::ProgramLink)
                } else {
                    return Err(format!(
                        "unmapped projection predicate `{raw_text}` in family capture"
                    ));
                }
            }
            other => {
                return Err(format!(
                    "unmapped predicate kind `{other:?}` (`{raw_text}`) in family capture"
                ));
            }
        };
        spec.predicates.push(ClassifiedPredicate { raw_text, disposition });
    }

    Ok(spec)
}
