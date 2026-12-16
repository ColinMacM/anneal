// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-crate admission of pure-value `const` items and anonymous
//! constants, which are captured without fabricated bodies.

use std::ops::ControlFlow;

use rustc_abi::Size;
use rustc_ast::Mutability;
use rustc_hir as hir;
use rustc_hir::{
    LangItem,
    def::{DefKind, Res},
    intravisit,
};
use rustc_middle::{
    mir,
    mir::interpret::{AllocRange, GlobalAlloc},
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::def_id::LocalDefId;

use super::{ExclusionIndex, ExtraAttr, admit_safe_trait, check_non_callable_attrs};
use crate::{extract, ir, tripwires};

/// Check that a non-generic `Const`/`AssocConst` type contains only pure
/// immutable value data (scalars, `Ordering`, tuples, arrays, local plain
/// structs, non-`usize` pure-value `core::ops::{Range, RangeTo, RangeFrom}<I>`
/// lowered to synthetic structs, `core::marker::PhantomData<T>` markers that
/// `extract::ty` lowers to `MirTy.unit`, or local/`core::result::Result` enums
/// without `UnsafeCell`, unsafe fields, heap handles, or unmodeled
/// representations/attributes). A `Drop` impl does not affect compile-time
/// constant value representation; any runtime drop is checked on the using
/// body's MIR `Drop` terminator.
pub(in crate::capture) fn const_ty_is_pure_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    context: &str,
) -> extract::Result<()> {
    match *ty.kind() {
        ty::Bool | ty::Char | ty::Never | ty::Int(_) | ty::Uint(_) => Ok(()),
        ty::FnPtr(_, hdr)
            if extract::admitted_fn_ptr_abi(tcx, hdr.abi(), hdr.c_variadic()).is_ok() =>
        {
            extract::ty(tcx, ty).map(|_| ())
        }
        ty::Tuple(elems) => {
            for elem in elems {
                const_ty_is_pure_value(tcx, elem, context)?;
            }
            Ok(())
        }
        ty::Array(elem, _) => const_ty_is_pure_value(tcx, elem, context),
        ty::Adt(adt, args)
            if args.is_empty() && tcx.is_lang_item(adt.did(), LangItem::OrderingEnum) =>
        {
            Ok(())
        }
        ty::Adt(adt, args)
            if args.len() == 1
                && adt.is_struct()
                && matches!(
                    extract::core_def_path(tcx, adt.did()).as_deref(),
                    Some("core::num::nonzero::NonZero" | "core::num::NonZero")
                ) =>
        {
            match args[0].as_type().map(|inner| inner.kind()) {
                Some(ty::Int(_) | ty::Uint(_)) => Ok(()),
                _ => Err(format!("{context}: unsupported NonZero constant element type {ty:?}")),
            }
        }
        ty::Adt(adt, args)
            if args.len() == 1
                && adt.is_struct()
                && adt.is_phantom_data()
                && extract::core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::marker::PhantomData") =>
        {
            // A `PhantomData<T>` value stores no bytes, so `T` (even
            // `UnsafeCell<_>` or a pointer) contributes no runtime data.
            // `extract::ty` lowers it to `MirTy.unit` only after checking that
            // `PhantomData<T>` is concrete, `Freeze`, `Unpin`, `Drop`-free, and
            // a 1-aligned ZST; anything else fails closed here.
            match extract::ty(tcx, ty)? {
                ir::Ty::Unit => Ok(()),
                _ => Err(format!("{context}: unsupported PhantomData constant type {ty:?}")),
            }
        }
        ty::Adt(adt, args)
            if adt.is_enum()
                && ((adt.did().is_local() && args.is_empty())
                    || (args.len() == 2
                        && extract::core_def_path(tcx, adt.did()).as_deref()
                            == Some("core::result::Result"))) =>
        {
            let typing_env = TypingEnv::fully_monomorphized();
            if ty.has_unsafe_fields() || !ty.is_freeze(tcx, typing_env) {
                return Err(format!(
                    "{context}: interior-mutable or unsafe-field constant type {ty:?} is unsupported"
                ));
            }
            if let Some(local_def) = adt.did().as_local() {
                check_non_callable_attrs(tcx, local_def, ExtraAttr::Repr, context)?;
            }
            for variant in adt.variants() {
                for field in &variant.fields {
                    let field_ty = field.ty(tcx, args);
                    let normalized =
                        tcx.try_normalize_erasing_regions(typing_env, field_ty).map_err(|_| {
                            format!("{context}: unnormalizable field type {field_ty:?}")
                        })?;
                    if normalized.has_non_region_param()
                        || normalized.has_non_region_infer()
                        || normalized.references_error()
                    {
                        return Err(format!(
                            "{context}: generic or erroneous field type {normalized:?}"
                        ));
                    }
                    const_ty_is_pure_value(tcx, normalized, context)?;
                }
            }
            extract::ty(tcx, ty).map(|_| ())
        }
        ty::Adt(adt, _)
            if adt.is_struct()
                && adt.repr().simd()
                && !adt.repr().scalable()
                && (adt.did().is_local() || extract::core_def_path(tcx, adt.did()).is_some()) =>
        {
            if let Some(local_def) = adt.did().as_local() {
                check_non_callable_attrs(tcx, local_def, ExtraAttr::Repr, context)?;
            }
            match extract::ty(tcx, ty)? {
                ir::Ty::Simd { .. } => Ok(()),
                _ => Err(format!("{context}: unsupported SIMD constant type {ty:?}")),
            }
        }
        ty::Adt(adt, args) if adt.did().is_local() && adt.is_union() && args.is_empty() => {
            let Some(local_def) = adt.did().as_local() else {
                return Err(format!("{context}: non-local union constant type {ty:?}"));
            };
            check_non_callable_attrs(tcx, local_def, ExtraAttr::Repr, context)?;
            extract::ty(tcx, ty).map(|_| ())
        }
        // Sysroot `core::mem::MaybeUninit<T>` admitted for pointer-free `T`
        // (`extract::ty` refuses every other payload), lowered to a
        // `MirTy.union_` whose constant is its byte image with uninitialized
        // bytes preserved.
        ty::Adt(adt, args) if args.len() == 1 && extract::is_core_maybe_uninit_adt(tcx, adt) => {
            match extract::ty(tcx, ty)? {
                ir::Ty::Union(_) => Ok(()),
                _ => Err(format!("{context}: unsupported MaybeUninit constant type {ty:?}")),
            }
        }
        ty::Adt(adt, args)
            if adt.is_struct()
                && ((adt.did().is_local() && args.is_empty())
                    || (args.len() == 1 && extract::is_core_range(tcx, adt.did()))
                    || (args.is_empty()
                        && matches!(
                            extract::core_range(tcx, adt.did()),
                            Some(extract::CoreRange::Full)
                        ))) =>
        {
            if ty.has_unsafe_fields() || !ty.is_freeze(tcx, TypingEnv::fully_monomorphized()) {
                return Err(format!(
                    "{context}: interior-mutable or unsafe-field constant type {ty:?} is unsupported"
                ));
            }
            let repr = adt.repr();
            if repr.simd() || repr.scalable() {
                return Err(format!("{context}: unmodeled repr on struct constant type {ty:?}"));
            }
            // Reject any `#[rustc_*]` or unmodeled attribute on crate-local
            // structs (allowing benign attributes plus `#[repr(..)]`, whose
            // fields are checked above).
            if let Some(local_def) = adt.did().as_local() {
                check_non_callable_attrs(tcx, local_def, ExtraAttr::Repr, context)?;
            }
            let typing_env = TypingEnv::fully_monomorphized();
            for field in &adt.non_enum_variant().fields {
                let field_ty = field.ty(tcx, args);
                let normalized = tcx
                    .try_normalize_erasing_regions(typing_env, field_ty)
                    .map_err(|_| format!("{context}: unnormalizable field type {field_ty:?}"))?;
                if normalized.has_non_region_param()
                    || normalized.has_non_region_infer()
                    || normalized.references_error()
                {
                    return Err(format!(
                        "{context}: generic or erroneous field type {normalized:?}"
                    ));
                }
                const_ty_is_pure_value(tcx, normalized, context)?;
            }
            if !adt.did().is_local() {
                // Only non-`usize` ranges lowered to layout-verified synthetic
                // structs are admitted as constants; `Range<usize>` stays on
                // `MirTy.range*` and fails closed.
                match extract::ty(tcx, ty)? {
                    ir::Ty::Struct(_) => {}
                    _ => return Err(format!("{context}: unsupported constant type {ty:?}")),
                }
            }
            Ok(())
        }
        _ => Err(format!("{context}: unsupported constant type {ty:?}")),
    }
}

pub(in crate::capture) fn check_const_value_pure<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    value: mir::ConstValue,
    context: &str,
) -> extract::Result<()> {
    let typing_env = TypingEnv::fully_monomorphized();
    match value {
        mir::ConstValue::ZeroSized => {
            let layout = tcx
                .layout_of(typing_env.as_query_input(ty))
                .map_err(|err| format!("{context}: failed to compute layout for {ty:?}: {err}"))?;
            if layout.is_zst() {
                Ok(())
            } else {
                Err(format!(
                    "{context}: zero-sized constant value disagrees with non-ZST type {ty:?}"
                ))
            }
        }
        mir::ConstValue::Scalar(scalar) => {
            if scalar.try_to_scalar_int().is_ok() {
                Ok(())
            } else if let mir::interpret::Scalar::Ptr(ptr, _) = scalar
                && matches!(ty.kind(), ty::FnPtr(..))
                && let (prov, offset) = ptr.prov_and_relative_offset()
                && offset == Size::ZERO
                && let GlobalAlloc::Function { instance } =
                    tcx.global_alloc(prov.alloc_id())
                && matches!(instance.def, ty::InstanceKind::Item(_))
                && instance.def_id().is_local()
                && !tcx.is_foreign_item(instance.def_id())
            {
                Ok(())
            } else {
                Err(format!("{context}: provenance-bearing scalar constant is unsupported"))
            }
        }
        mir::ConstValue::Indirect { alloc_id, offset: _ } => match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Memory(const_alloc) => {
                let alloc = const_alloc.inner();
                if alloc.mutability != Mutability::Not {
                    return Err(format!(
                        "{context}: mutable global allocations are unsupported in constants"
                    ));
                }
                let range = AllocRange { start: Size::ZERO, size: alloc.size() };
                if !alloc.provenance().range_empty(range, &tcx) {
                    return Err(format!(
                        "{context}: provenance-bearing constant allocation is unsupported"
                    ));
                }
                Ok(())
            }
            GlobalAlloc::Static(_)
            | GlobalAlloc::Function { .. }
            | GlobalAlloc::VTable(..)
            | GlobalAlloc::TypeId { .. } => {
                Err(format!("{context}: non-memory global allocation in constant is unsupported"))
            }
        },
        mir::ConstValue::Slice { .. } => {
            Err(format!("{context}: slice constant values are unsupported"))
        }
    }
}

pub(in crate::capture) struct ConstHirSafetyVisitor<'tcx> {
    reject_calls_and_items: bool,
    typeck: Option<&'tcx ty::TypeckResults<'tcx>>,
}

impl<'v, 'tcx> intravisit::Visitor<'v> for ConstHirSafetyVisitor<'tcx> {
    type Result = ControlFlow<String>;

    fn visit_block(&mut self, b: &'v hir::Block<'v>) -> Self::Result {
        if matches!(b.rules, hir::BlockCheckMode::UnsafeBlock(_)) {
            return ControlFlow::Break("unsafe blocks are unsupported in constants".into());
        }
        intravisit::walk_block(self, b)
    }

    fn visit_stmt(&mut self, s: &'v hir::Stmt<'v>) -> Self::Result {
        if self.reject_calls_and_items && matches!(s.kind, hir::StmtKind::Item(_)) {
            return ControlFlow::Break(
                "nested items are unsupported in anonymous constants".into(),
            );
        }
        intravisit::walk_stmt(self, s)
    }

    fn visit_expr(&mut self, ex: &'v hir::Expr<'v>) -> Self::Result {
        match ex.kind {
            hir::ExprKind::InlineAsm(_) => {
                return ControlFlow::Break("inline assembly is unsupported in constants".into());
            }
            hir::ExprKind::Call(..) | hir::ExprKind::MethodCall(..)
                if self.reject_calls_and_items =>
            {
                return ControlFlow::Break(
                    "function and method calls are unsupported in anonymous constants".into(),
                );
            }
            hir::ExprKind::ConstBlock(_)
            | hir::ExprKind::Closure(_)
            | hir::ExprKind::AddrOf(..)
                if self.reject_calls_and_items =>
            {
                return ControlFlow::Break(
                    "const blocks, closures, and references are unsupported in anonymous constants"
                        .into(),
                );
            }
            hir::ExprKind::Path(ref qpath) if self.reject_calls_and_items => {
                if let Some(typeck) = self.typeck
                    && let Res::Def(_, did) = typeck.qpath_res(qpath, ex.hir_id)
                    && !did.is_local()
                {
                    return ControlFlow::Break(
                        "external definitions are unsupported in anonymous constants".into(),
                    );
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, ex)
    }

    fn visit_path(&mut self, path: &hir::Path<'v>, _id: hir::HirId) -> Self::Result {
        if self.reject_calls_and_items
            && let Res::Def(_, did) = path.res
            && !did.is_local()
        {
            return ControlFlow::Break(
                "external definitions are unsupported in anonymous constants".into(),
            );
        }
        intravisit::walk_path(self, path)
    }
}

pub(in crate::capture) fn check_const_hir_safety(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    reject_calls_and_items: bool,
    context: &str,
) -> extract::Result<()> {
    let body = tcx.hir_body_owned_by(def);
    let typeck = reject_calls_and_items.then(|| tcx.typeck(tcx.typeck_root_def_id_local(def)));
    let mut visitor = ConstHirSafetyVisitor { reject_calls_and_items, typeck };
    if let ControlFlow::Break(reason) = intravisit::Visitor::visit_body(&mut visitor, body) {
        return Err(format!("{context}: {reason}"));
    }
    Ok(())
}

pub(in crate::capture) fn admit_const_item(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    is_assoc: bool,
    is_type_const: bool,
    has_body: bool,
    exclusion_index: &ExclusionIndex,
    crate_facts: &tripwires::CrateFacts<'_>,
) -> extract::Result<()> {
    let kind_label = if is_assoc { "AssocConst" } else { "Const" };
    let context = format!(
        "whole-crate obligation is unsupported: {kind_label} {{ is_type_const: {is_type_const} }}"
    );
    if is_type_const {
        return Err(context);
    }
    check_non_callable_attrs(tcx, def, ExtraAttr::None, &context)?;
    if !has_body {
        if is_assoc && tcx.def_kind(tcx.local_parent(def)) == DefKind::Trait {
            return admit_safe_trait(tcx, tcx.local_parent(def));
        }
        return Err(format!("{context} (missing constant body)"));
    }
    if tcx.generics_of(def).count() != 0 {
        return Err(format!(
            "{context} (generic constants require quantified instantiation obligations)"
        ));
    }
    let raw_ty = tcx.type_of(def).instantiate_identity();
    let ty = tcx
        .try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), raw_ty)
        .map_err(|_| format!("{context}: failed to normalize constant type"))?;
    if ty.has_non_region_param() || ty.has_non_region_infer() || ty.references_error() {
        return Err(format!("{context}: generic or erroneous constant type {ty:?}"));
    }
    const_ty_is_pure_value(tcx, ty, &context)?;
    check_const_hir_safety(tcx, def, false, &context)?;
    let ctfe_mir = tcx.mir_for_ctfe(def.to_def_id());
    if ctfe_mir.tainted_by_errors.is_some() {
        return Err(format!("{context}: constant MIR tainted by compiler errors"));
    }
    let def_path = extract::canonical_def_path(tcx, def);
    tripwires::check_mir_body(crate_facts, &def_path, ctfe_mir)?;
    exclusion_index
        .check_body_disjoint(tcx, TypingEnv::fully_monomorphized(), ctfe_mir)
        .map_err(|reason| format!("{context}: {reason}"))?;
    let val = tcx
        .const_eval_poly(def.to_def_id())
        .map_err(|err| format!("{context}: constant failed CTFE: {err:?}"))?;
    check_const_value_pure(tcx, ty, val, &context)
}

/// Admit pure scalar `AnonConst` items (literal/arithmetic array lengths,
/// repeat counts, and explicit enum discriminants) while rejecting `GCE`/`GCA`
/// const-generics, `unsafe` blocks, calls, nested items, external references,
/// and generic-dependent constants.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/collect/generics_of.rs#L97-L104
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/queries.rs#L15-L29
pub(in crate::capture) fn admit_anon_const(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    has_body: bool,
    exclusion_index: &ExclusionIndex,
    crate_facts: &tripwires::CrateFacts<'_>,
) -> extract::Result<()> {
    let context = "whole-crate obligation is unsupported: AnonConst";
    if !has_body {
        return Err(format!("{context} (missing body)"));
    }
    if matches!(
        tcx.anon_const_kind(def.to_def_id()),
        ty::AnonConstKind::GCE | ty::AnonConstKind::GCA
    ) {
        return Err(format!("{context} (generic const expr/arg)"));
    }
    check_non_callable_attrs(tcx, def, ExtraAttr::None, context)?;
    check_const_hir_safety(tcx, def, true, context)?;
    let raw_ty = tcx.type_of(def).instantiate_identity();
    let ty = tcx
        .try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), raw_ty)
        .map_err(|_| format!("{context}: failed to normalize type"))?;
    if !matches!(ty.kind(), ty::Int(_) | ty::Uint(_) | ty::Bool | ty::Char) {
        return Err(format!("{context}: unsupported scalar type {ty:?}"));
    }
    let ctfe_mir = tcx.mir_for_ctfe(def.to_def_id());
    if ctfe_mir.tainted_by_errors.is_some() {
        return Err(format!("{context}: MIR tainted by compiler errors"));
    }
    let def_path = extract::canonical_def_path(tcx, def);
    tripwires::check_mir_body(crate_facts, &def_path, ctfe_mir)?;
    exclusion_index
        .check_body_disjoint(tcx, TypingEnv::fully_monomorphized(), ctfe_mir)
        .map_err(|reason| format!("{context}: {reason}"))?;
    for block in ctfe_mir.basic_blocks.iter() {
        let Some(term) = &block.terminator else {
            return Err(format!("{context}: missing terminator in CTFE MIR"));
        };
        if matches!(
            term.kind,
            mir::TerminatorKind::Call { .. }
                | mir::TerminatorKind::TailCall { .. }
                | mir::TerminatorKind::Drop { .. }
                | mir::TerminatorKind::InlineAsm { .. }
                | mir::TerminatorKind::Yield { .. }
                | mir::TerminatorKind::CoroutineDrop
        ) {
            return Err(format!("{context}: unsupported CTFE MIR terminator {:?}", term.kind));
        }
    }
    let val = tcx
        .const_eval_poly(def.to_def_id())
        .map_err(|err| format!("{context}: failed CTFE: {err:?}"))?;
    if val.try_to_scalar_int().is_none() {
        return Err(format!("{context}: expected concrete scalar integer constant"));
    }
    Ok(())
}
