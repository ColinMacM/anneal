// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean 4.35 family emitter (`bodyOf_f : GenArgs -> Body`, `Hyp_f p a`, and
//! concrete `GenArgs` records) targeting `Anneal.Generics.ClaimShape` and
//! `SymTy`.
//!
//! # Statement-Origin Trust Boundary
//!
//! Emitted `bodyOf_<slug>`, `hyp_<slug>`, and `genArgs_<slug>` declarations
//! reference 0-TCB definitions from `Anneal.Generics.{ClaimShape,SymTy}`
//! (`GenArgs`, `ProgramWfV2`, `copyOkV2`, `sizedV2`, `reprCLayout`,
//! `ReprTransparentOk`, `x86_64Profile`). Consequently, they are strictly
//! **non-trusted 0-TCB theory-side proof inputs ONLY**: they MUST NEVER be
//! admitted as trusted claim components, referenced in any trusted theorem
//! statement (`ConstantInfo.type`), or placed directly into trusted
//! `Trusted.MirAst.Program` bodies. Every trusted claim remains
//! `Trusted.MirSemantics.BodyVerifiedV2` over concrete monomorphized bodies
//! from the trusted concrete capture pipeline;
//! `Anneal.Generics.universal_instantiate` discharges `hyp_<slug>` at concrete
//! instances and transfers to concrete captured bodies solely inside the proof
//! term via theory-side equivalence proofs.
//!
//! All emitted declarations live strictly at Type 0 with empty `levelParams`
//! and set `Body.identity := a.instName`. Emitted `.useRetag`, `UnwindAction`,
//! and `x86_64Profile` layout checks mirror pinned `rust-lang/rust`
//! (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1365
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1027-L1055
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L597-L615

use std::fmt::Write as _;

use super::{
    hypotheses::{
        BuiltinHyp, FamilySkelBinOp, FamilySkelBlock, FamilySkelExpr, FamilySkelFn,
        FamilySkelOperand, FamilySkelPlace, FamilySkelProgram, FamilySkelProj, FamilySkelStmt,
        FamilySkelTerm, FamilySkelUnOp, FamilySkelVal,
    },
    ir::{
        CalleeSlotKind, ConstParamKind, FamilyArrayLen, FamilyBlock, FamilyBody, FamilyCallVia,
        FamilyConst, FamilyConstBinOp, FamilyConstExpr, FamilyConstUnOp, FamilyConstVal,
        FamilyCoreCallOp, FamilyEnumLayoutVal, FamilyGenArgs,
        FamilyGenericArg,
        FamilyOperand, FamilyPlace, FamilyPlaceElem, FamilyRvalue, FamilyStatement,
        FamilyStructLayoutVal, FamilyTerminator, FamilyTy, StructReprKind,
    },
};
use crate::ir::{
    self, AbiKind, AssertKind, BinOp, CastKind, ConstLit, IntWidth, Mutability, RodataByte,
    StructTy, Ty, UnOp, UnwindAction,
};

/// Lean keywords and reserved internal name components (`_root_`, `_private`)
/// that must not appear as any component of a generated namespace declaration.
const LEAN_RESERVED_NAMESPACE_COMPONENTS: &[&str] = &[
    "_",
    "_private",
    "_root_",
    "abbrev",
    "attribute",
    "axiom",
    "break",
    "builtin_initialize",
    "by",
    "calc",
    "catch",
    "class",
    "coinductive",
    "continue",
    "conv",
    "decreasing_by",
    "def",
    "deriving",
    "do",
    "elab",
    "elab_rules",
    "else",
    "end",
    "example",
    "export",
    "extends",
    "finally",
    "for",
    "from",
    "fun",
    "have",
    "if",
    "import",
    "in",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "initialize",
    "instance",
    "let",
    "let_fun",
    "let_rec",
    "local",
    "macro",
    "macro_rules",
    "match",
    "module",
    "mut",
    "mutual",
    "namespace",
    "nomatch",
    "noncomputable",
    "notation",
    "opaque",
    "open",
    "partial",
    "postfix",
    "prefix",
    "prelude",
    "private",
    "protected",
    "public",
    "repeat",
    "return",
    "scoped",
    "section",
    "set_option",
    "show",
    "structure",
    "suffices",
    "syntax",
    "syntax_cat",
    "termination_by",
    "then",
    "theorem",
    "try",
    "universe",
    "unless",
    "unsafe",
    "variable",
    "where",
    "while",
    "with",
];

/// Top-level root namespaces reserved for Anneal's trusted boundary, target
/// verification artifacts, pure-preflight forbidden roots, and Lean's C++
/// kernel-accelerated/standard-library primitives
/// (`trusted/audit/TrustedBoundary.lean:1016-1206`).
const LEAN_RESERVED_ROOT_NAMESPACES: &[&str] = &[
    "And",
    "Array",
    "BaseIO",
    "BitVec",
    "Bool",
    "ByteArray",
    "Captured",
    "Char",
    "Classical",
    "Decidable",
    "EIO",
    "EST",
    "EStateM",
    "Empty",
    "Eq",
    "Except",
    "Exists",
    "Expected",
    "False",
    "Fin",
    "Float",
    "Float32",
    "HEq",
    "IO",
    "ISize",
    "Iff",
    "IncorrectnessCheck",
    "IncorrectnessExpected",
    "Init",
    "Int",
    "Int16",
    "Int32",
    "Int64",
    "Int8",
    "Lake",
    "Lean",
    "LeanExport",
    "LeanIR",
    "List",
    "Nat",
    "Nonempty",
    "Not",
    "Option",
    "Or",
    "Ordering",
    "PEmpty",
    "PSigma",
    "PUnit",
    "Prod",
    "Proof",
    "Quot",
    "Rat",
    "ST",
    "Sigma",
    "Spec",
    "SpecPreflight",
    "Specs",
    "StateM",
    "Std",
    "String",
    "Subarray",
    "Subtype",
    "Sum",
    "System",
    "Task",
    "Thunk",
    "True",
    "Trusted",
    "TrustedBoundary",
    "UInt16",
    "UInt32",
    "UInt64",
    "UInt8",
    "USize",
    "Unit",
];

/// Validate a dotted Lean namespace identifier (`[A-Za-z_][A-Za-z0-9_]*`
/// components separated by `.`), rejecting empty strings, whitespace,
/// newlines, punctuation, reserved Lean keywords, `_root_`/`_private`
/// escapes, reserved root namespaces (`Trusted`, target-artifact roots, and
/// Lean kernel-accelerated/stdlib roots), or Lean command injection.
pub fn validate_lean_namespace(namespace: &str) -> Result<(), String> {
    if namespace.is_empty() {
        return Err("Lean namespace must not be empty".into());
    }
    for (idx, component) in namespace.split('.').enumerate() {
        if component.is_empty() {
            return Err(format!(
                "invalid Lean namespace {namespace:?}: empty component around '.'"
            ));
        }
        let mut chars = component.chars();
        let first_ok = chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
        let rest_ok = chars.all(|c| c.is_ascii_alphanumeric() || c == '_');
        if !first_ok || !rest_ok {
            return Err(format!(
                "invalid Lean namespace {namespace:?}: component {component:?} must match \
                 [A-Za-z_][A-Za-z0-9_]*"
            ));
        }
        if LEAN_RESERVED_NAMESPACE_COMPONENTS.contains(&component) {
            return Err(format!(
                "invalid Lean namespace {namespace:?}: component {component:?} is reserved in Lean"
            ));
        }
        if idx == 0 && LEAN_RESERVED_ROOT_NAMESPACES.contains(&component) {
            return Err(format!(
                "invalid Lean namespace {namespace:?}: root namespace {component:?} is reserved \
                 and forbidden for non-trusted family declarations"
            ));
        }
    }
    Ok(())
}

/// Emit the standalone Lean 4.35 theory-input module prelude importing
/// `Trusted.MirAst`, `Trusted.MirSemantics`, `Anneal.Generics.ClaimShape`,
/// `Anneal.Generics.SymTy`, and `Anneal.Generics.ConstSkel`.
///
/// The emitted header marks every declaration in this module as a non-trusted
/// 0-TCB theory-side input that must never enter a trusted claim statement or
/// a trusted `Trusted.MirAst.Program`. Fails closed if `namespace` is not a
/// valid dotted Lean identifier.
pub fn emit_lean_prelude(out: &mut String, namespace: &str) -> Result<(), String> {
    validate_lean_namespace(namespace)?;
    let _ = writeln!(
        out,
        "-- NON-TRUSTED THEORY INPUT ONLY: Auto-generated by anneal-rustc-capture\n\
         -- (generic family capture). Declarations in this module reference 0-TCB\n\
         -- `Anneal.Generics.*` definitions and MUST NEVER be admitted as trusted\n\
         -- claim components or placed directly into trusted\n\
         -- `Trusted.MirAst.Program` bodies. Trusted claims remain\n\
         -- `BodyVerifiedV2` over concrete monomorphized bodies from concrete\n\
         -- capture, transferred via `Anneal.Generics.universal_instantiate` and\n\
         -- theory-side equivalence proofs.\n\
         module\n\
         prelude\n\
         public import Init.Data.Int.Basic\n\
         public import Trusted.MirAst\n\
         public import Trusted.MirAst.TargetProfile\n\
         public import Trusted.MirSemantics\n\
         public import Trusted.MirSemantics.Generics.ClaimShape\n\
         public import Trusted.MirSemantics.Generics.SymTy\n\
         public import Trusted.MirSemantics.Generics.ConstSkel\n\n\
         @[expose] public section\n\n\
         set_option maxHeartbeats 4000000\n\
         set_option maxRecDepth 4000\n\n\
         namespace {namespace}\n"
    );
    Ok(())
}

/// Emit the closing `end <namespace>` and `end` for a generated Lean module.
/// Fails closed if `namespace` is not a valid dotted Lean identifier.
pub fn emit_lean_epilogue(out: &mut String, namespace: &str) -> Result<(), String> {
    validate_lean_namespace(namespace)?;
    let _ = writeln!(out, "end {namespace}\n\nend");
    Ok(())
}

/// Sanitize a Rust path or identifier into a Lean identifier suffix.
pub fn lean_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert(0, 'f');
    }
    out
}

/// Emit non-trusted theory-side `bodyOf_<slug>` and `hyp_<slug>` declarations:
/// `def bodyOf_<slug> (a : Anneal.Generics.GenArgs) : Trusted.MirAst.Body` and
/// `def hyp_<slug> (p : Trusted.MirAst.Program) (a : Anneal.Generics.GenArgs)`.
///
/// Fails closed if `body` contains any concrete `ir::*` variant unsupported by
/// family Lean emission, without writing partial output to `out`.
pub fn try_emit_lean_family(out: &mut String, slug: &str, body: &FamilyBody) -> Result<(), String> {
    let mut buf = String::new();
    let safe_slug = lean_ident(slug);
    if !body.schema.declared_env.is_empty() {
        let bindings = body
            .schema
            .declared_env
            .iter()
            .map(|(k, v)| format!("{k:?}={v:?}"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(buf, "-- declared_env: {bindings}");
    }
    let locals_str = try_balanced_list(&body.local_tys, render_family_ty)?;
    let blocks_str = try_balanced_list(&body.blocks, render_block)?;
    let _ = writeln!(
        buf,
        "def bodyOf_{safe_slug} (a : Anneal.Generics.GenArgs) : Trusted.MirAst.Body := {{"
    );
    let _ = writeln!(buf, "  argumentCount := {}", body.arg_count);
    let _ = writeln!(buf, "  isUnsafe := {}", bool_lit(body.is_unsafe));
    let _ = writeln!(buf, "  locals := {locals_str}");
    let _ = writeln!(buf, "  basicBlocks := {blocks_str}");
    let _ = writeln!(buf, "  identity := a.instName");
    let _ = writeln!(buf, "  isExternal := false");
    let _ = writeln!(buf, "  abi := {}", render_abi(body.abi));
    let _ = writeln!(buf, "}}\n");

    let mut conjuncts = Vec::new();
    conjuncts.push("Anneal.Generics.ProgramWfV2 p".to_owned());
    conjuncts
        .push(format!("Trusted.MirSemantics.BodyStaticAdmittedV2 p (bodyOf_{safe_slug} a) = true"));
    conjuncts.push(format!("a.tys.length = {}", body.schema.tys.len()));
    conjuncts.push(format!("a.consts.length = {}", body.schema.consts.len()));
    conjuncts.push(format!("a.layouts.length = {}", body.schema.layouts.len()));
    conjuncts.push(format!("a.enumLayouts.length = {}", body.schema.enum_layouts.len()));
    conjuncts.push(format!("a.callees.length = {}", body.schema.callees.len()));

    for hyp in &body.hypotheses.builtins {
        match hyp {
            BuiltinHyp::CopyOk(fty) => {
                conjuncts
                    .push(format!("Anneal.Generics.copyOkV2 {} = true", render_family_ty(fty)?));
            }
            BuiltinHyp::Sized(fty) => {
                conjuncts
                    .push(format!("Anneal.Generics.sizedV2 {} = true", render_family_ty(fty)?));
            }
        }
    }

    for cb in &body.hypotheses.const_bounds {
        let c_expr = format!("(a.consts[{}]?.getD (0 : Int))", cb.slot);
        match cb.kind {
            ConstParamKind::Bool => {
                conjuncts.push(format!("({c_expr} = (0 : Int) ∨ {c_expr} = (1 : Int))"));
            }
            ConstParamKind::Char => {
                conjuncts.push(format!(
                    "((0 : Int) ≤ {c_expr} ∧ ({c_expr} < (55296 : Int) ∨ (57343 : Int) < {c_expr}) ∧ {c_expr} < (1114112 : Int))"
                ));
            }
            ConstParamKind::Int(ity) => {
                let bits = ity.width.bits();
                if ity.signed {
                    let half = bits - 1;
                    conjuncts.push(format!(
                        "(-(Int.ofNat (Nat.pow 2 {half})) ≤ {c_expr} ∧ {c_expr} < Int.ofNat (Nat.pow 2 {half}))"
                    ));
                } else {
                    conjuncts.push(format!(
                        "((0 : Int) ≤ {c_expr} ∧ {c_expr} < Int.ofNat (Nat.pow 2 {bits}))"
                    ));
                }
            }
        }
    }

    for layout in &body.schema.layouts {
        let layout_expr = render_layout_slot(layout.slot);
        let field_tys: Vec<String> =
            layout.fields.iter().map(render_family_ty).collect::<Result<Vec<_>, _>>()?;
        let struct_ty_expr = format!(
            "(Trusted.MirAst.MirTy.struct_ {layout_expr} {})",
            try_balanced_list(&layout.fields, render_family_ty)?
        );
        conjuncts
            .push(format!("(Trusted.MirSemantics.layoutOfArrayV2 {struct_ty_expr}).isSome = true"));
        match layout.repr {
            StructReprKind::ReprCPlain | StructReprKind::ReprCAlign(_) => {
                let kind_expr = match layout.repr {
                    StructReprKind::ReprCPlain => "Anneal.Generics.ReprCKind.plain".to_owned(),
                    StructReprKind::ReprCAlign(n) => {
                        format!("(Anneal.Generics.ReprCKind.align {n})")
                    }
                    _ => unreachable!(),
                };
                conjuncts.push(render_repr_c_match(&field_tys, &kind_expr, &layout_expr));
            }
            StructReprKind::ReprTransparent => {
                conjuncts.push(render_repr_transparent_match(&field_tys, &layout_expr));
            }
            StructReprKind::ReprRust => {}
        }
    }

    for sfty in &body.schema.size_of_tys {
        let ty_expr = render_family_ty(sfty)?;
        conjuncts.push(format!("Trusted.MirAst.isUnsizedTy {ty_expr} = false"));
        conjuncts.push(format!("Trusted.MirSemantics.isSupportedV2LocalTy {ty_expr} = true"));
        conjuncts.push(format!(
            "(match Trusted.MirSemantics.layoutOfTyV2 {ty_expr} with \
             | some lay => Nat.blt lay.size Trusted.MirSemantics.isizeMaxBytes \
             | none => false) = true"
        ));
    }

    for elem in &body.schema.slice_is_empty_elems {
        let elem_expr = render_family_ty(elem)?;
        conjuncts.push(format!("Trusted.MirSemantics.isSizedNoRefV2Ty {elem_expr} = true"));
    }

    for elem in &body.schema.slice_split_at_elems {
        let elem_expr = render_family_ty(elem)?;
        conjuncts.push(format!("Trusted.MirSemantics.isSizedNoRefV2Ty {elem_expr} = true"));
    }

    for rty in &body.schema.mem_replace_tys {
        let ty_expr = render_family_ty(rty)?;
        conjuncts.push(format!(
            "(Trusted.MirSemantics.isSizedNoRefV2Ty {ty_expr} || \
             Trusted.MirSemantics.isOwnedDataTyV2 {ty_expr}) = true"
        ));
    }

    for zty in &body.schema.mem_zeroed_tys {
        let ty_expr = render_family_ty(zty)?;
        conjuncts.push(format!("Trusted.MirAst.isUnsizedTy {ty_expr} = false"));
        conjuncts.push(format!("Trusted.MirSemantics.isSupportedV2LocalTy {ty_expr} = true"));
        conjuncts.push(format!("Trusted.MirSemantics.isOverflowPairTy {ty_expr} = false"));
        conjuncts.push(format!("Trusted.MirSemantics.tyHasHeapHandleV2 {ty_expr} = false"));
        conjuncts.push(format!(
            "(match Trusted.MirSemantics.layoutOfTyV2 {ty_expr} with \
             | some lay => Nat.blt lay.size Trusted.MirSemantics.isizeMaxBytes \
             | none => false) = true"
        ));
    }

    for svty in &body.schema.size_of_val_tys {
        let ty_expr = render_family_ty(svty)?;
        conjuncts.push(format!(
            "(match {ty_expr} with \
             | Trusted.MirAst.MirTy.str => true \
             | Trusted.MirAst.MirTy.dynTrait _ => true \
             | Trusted.MirAst.MirTy.slice elem => \
               (Trusted.MirSemantics.isSizedNoRefV2Ty elem || \
                Trusted.MirSemantics.isOwnedDataTyV2 elem) && \
               (Trusted.MirSemantics.layoutOfTyV2 elem).isSome \
             | pt => \
               Bool.not (Trusted.MirAst.isUnsizedTy pt) && \
               (Trusted.MirSemantics.isSupportedV2PointeeTy pt || \
                Trusted.MirSemantics.isOwnedDataTyV2 pt) && \
               (Trusted.MirSemantics.layoutOfTyV2 pt).isSome) = true"
        ));
    }

    for pty in &body.schema.pointee_layout_tys {
        let ty_expr = render_family_ty(pty)?;
        conjuncts.push(format!("Trusted.MirAst.isUnsizedTy {ty_expr} = false"));
        conjuncts.push(format!("Trusted.MirSemantics.isSupportedV2PointeeTy {ty_expr} = true"));
        conjuncts.push(format!("(Trusted.MirSemantics.layoutOfTyV2 {ty_expr}).isSome = true"));
    }

    for rpty in &body.schema.raw_ptr_pointee_tys {
        let ty_expr = render_family_ty(rpty)?;
        conjuncts.push(format!(
            "(match {ty_expr} with \
             | Trusted.MirAst.MirTy.slice elem => Trusted.MirSemantics.isSizedNoRefV2Ty elem \
             | pt => Trusted.MirSemantics.isSupportedV2PointeeTy pt) = true"
        ));
    }

    for srcty in &body.schema.ptr_cast_src_tys {
        let ty_expr = render_family_ty(srcty)?;
        conjuncts.push(format!(
            "(match {ty_expr} with \
             | Trusted.MirAst.MirTy.slice _ => true \
             | pt => Bool.not (Trusted.MirAst.isUnsizedTy pt)) = true"
        ));
    }

    for dstty in &body.schema.ptr_cast_dst_tys {
        let ty_expr = render_family_ty(dstty)?;
        conjuncts.push(format!("Trusted.MirAst.isUnsizedTy {ty_expr} = false"));
    }

    for aty in &body.schema.address_of_base_tys {
        let ty_expr = render_family_ty(aty)?;
        conjuncts.push(format!("Trusted.MirSemantics.tyHasPtrOrRefLeafV2 {ty_expr} = false"));
        conjuncts.push(format!("Trusted.MirSemantics.tyHasHeapHandleV2 {ty_expr} = false"));
        conjuncts.push(format!("(Trusted.MirSemantics.layoutOfTyV2 {ty_expr}).isSome = true"));
    }

    for ca in &body.hypotheses.const_assertions {
        let prog_expr = render_skel_program(&ca.program)?;
        conjuncts.push(format!("Anneal.Generics.ConstSkel.ConstOk {} {prog_expr} []", ca.fuel));
    }

    for elayout in &body.schema.enum_layouts {
        let elayout_expr = render_enum_layout_slot(elayout.slot);
        let enum_ty_expr = format!(
            "(Trusted.MirAst.MirTy.adtEnum {elayout_expr} {})",
            try_balanced_list(&elayout.variants, render_family_ty)?
        );
        conjuncts
            .push(format!("(Trusted.MirSemantics.layoutOfArrayV2 {enum_ty_expr}).isSome = true"));
    }
    for callee in &body.schema.callees {
        let id_expr = format!("(a.callees[{}]?.getD (0 : Trusted.MirAst.DefId))", callee.slot);
        match &callee.kind {
            CalleeSlotKind::Closed { expected_identity, param_tys, ret_ty } => {
                let escaped = escape_lean_string(expected_identity);
                let params_expr = try_balanced_list(param_tys, render_family_ty)?;
                let ret_expr = render_family_ty(ret_ty)?;
                conjuncts.push(format!(
                    "Anneal.Generics.ClosedCalleeLinkedV2 p {id_expr} {escaped} {params_expr} {ret_expr}"
                ));
            }
            CalleeSlotKind::OpenFamily { callee_slug, callee_args } => {
                let safe_callee_slug = lean_ident(callee_slug);
                let mut callee_tys = Vec::new();
                let mut callee_consts = Vec::new();
                for arg in callee_args {
                    match arg {
                        FamilyGenericArg::LifetimeErased => {}
                        FamilyGenericArg::Type(fty) => {
                            callee_tys.push(render_family_ty(fty)?);
                        }
                        FamilyGenericArg::LocalZeroVariantEnum { .. } => {
                            callee_tys.push(render_ir_ty(&Ty::Never)?);
                        }
                        FamilyGenericArg::CoreEnum { .. } => {
                            return Err("CoreEnum generic arg in open callee is unsupported".into());
                        }
                        FamilyGenericArg::Const(fconst, kind) => {
                            callee_consts.push(render_family_const_int(fconst, *kind)?);
                        }
                    }
                }
                let tys_expr = balanced_list(&callee_tys, Clone::clone);
                let consts_expr = balanced_list(&callee_consts, Clone::clone);
                conjuncts.push(format!(
                    "(∃ calleeArgs : Anneal.Generics.GenArgs, \
                      calleeArgs.tys = {tys_expr} ∧ \
                      calleeArgs.consts = {consts_expr} ∧ \
                      hyp_{safe_callee_slug} p calleeArgs ∧ \
                      Trusted.MirSemantics.getElem? p.bodies {id_expr} = \
                        some (bodyOf_{safe_callee_slug} calleeArgs) ∧ \
                      Trusted.MirSemantics.bodyCallAdmittedV2 (bodyOf_{safe_callee_slug} calleeArgs) = true ∧ \
                      Anneal.Generics.BodySafeV2 p {id_expr} (bodyOf_{safe_callee_slug} calleeArgs) (fun _ => True))"
                ));
            }
            CalleeSlotKind::TraitMethod { param_tys, ret_ty, .. } => {
                let params_expr = try_balanced_list(param_tys, render_family_ty)?;
                let ret_expr = render_family_ty(ret_ty)?;
                conjuncts.push(format!(
                    "Anneal.Generics.TraitCalleeLinkedV2 p {id_expr} {params_expr} {ret_expr}"
                ));
            }
            CalleeSlotKind::CoreCombinator { ret_ty, arg_tys, .. } => {
                let params_expr = try_balanced_list(arg_tys, render_family_ty)?;
                let ret_expr = render_family_ty(ret_ty)?;
                conjuncts.push(format!(
                    "Anneal.Generics.TraitCalleeLinkedV2 p {id_expr} {params_expr} {ret_expr}"
                ));
            }
            CalleeSlotKind::FnTraitCall { env_ty, arg_tys, ret_ty, .. } => {
                let mut all_params = Vec::with_capacity(1 + arg_tys.len());
                all_params.push(env_ty.clone());
                all_params.extend(arg_tys.iter().cloned());
                let params_expr = try_balanced_list(&all_params, render_family_ty)?;
                let ret_expr = render_family_ty(ret_ty)?;
                conjuncts.push(format!(
                    "Anneal.Generics.TraitCalleeLinkedV2 p {id_expr} {params_expr} {ret_expr}"
                ));
            }
        }
    }

    let _ = writeln!(
        buf,
        "def hyp_{safe_slug} (p : Trusted.MirAst.Program) (a : Anneal.Generics.GenArgs) : Prop :="
    );
    let _ = writeln!(buf, "  {}", conjuncts.join(" ∧\n  "));
    let _ = writeln!(buf);
    out.push_str(&buf);
    Ok(())
}

/// Emit non-trusted theory-side `bodyOf_<slug>` and `hyp_<slug>` declarations:
/// `def bodyOf_<slug> (a : Anneal.Generics.GenArgs) : Trusted.MirAst.Body` and
/// `def hyp_<slug> (p : Trusted.MirAst.Program) (a : Anneal.Generics.GenArgs)`.
///
/// Panics (failing closed) if `body` contains any concrete `ir::*` variant
/// unsupported by family Lean emission; prefer [`try_emit_lean_family`] when
/// propagating errors.
pub fn emit_lean_family(out: &mut String, slug: &str, body: &FamilyBody) {
    try_emit_lean_family(out, slug, body)
        .unwrap_or_else(|err| panic!("family Lean emission failed closed: {err}"));
}

/// Emit a concrete `def genArgs_<slug> : Anneal.Generics.GenArgs := ...`,
/// failing closed on any concrete `ir::*` variant unsupported by family Lean
/// emission without writing partial output to `out`.
pub fn try_emit_lean_gen_args(
    out: &mut String,
    slug: &str,
    args: &FamilyGenArgs,
) -> Result<(), String> {
    let mut buf = String::new();
    let safe_slug = lean_ident(slug);
    let tys_str = try_balanced_list(&args.tys, render_ir_ty)?;
    let consts_str = balanced_list(&args.consts, |c| match *c {
        FamilyConstVal::Signed(v) if v < 0 => format!("({v} : Int)"),
        FamilyConstVal::Signed(v) => format!("{v}"),
        FamilyConstVal::Unsigned(u) => format!("{u}"),
    });
    let layouts_str = balanced_list(&args.layouts, render_struct_layout_val);
    let enum_layouts_str = balanced_list(&args.enum_layouts, render_enum_layout_val);
    let callees_str = balanced_list(&args.callees, usize::to_string);
    let escaped_name = escape_lean_string(&args.inst_name);
    let _ = writeln!(
        buf,
        "def genArgs_{safe_slug} : Anneal.Generics.GenArgs := {{\n\
           tys := {tys_str},\n\
           consts := {consts_str},\n\
           layouts := {layouts_str},\n\
           enumLayouts := {enum_layouts_str},\n\
           callees := {callees_str},\n\
           instName := {escaped_name}\n\
         }}\n"
    );
    out.push_str(&buf);
    Ok(())
}

/// Emit a concrete `def genArgs_<slug> : Anneal.Generics.GenArgs := ...`.
///
/// Panics (failing closed) if `args` contains any concrete `ir::*` variant
/// unsupported by family Lean emission; prefer [`try_emit_lean_gen_args`] when
/// propagating errors.
pub fn emit_lean_gen_args(out: &mut String, slug: &str, args: &FamilyGenArgs) {
    try_emit_lean_gen_args(out, slug, args)
        .unwrap_or_else(|err| panic!("family GenArgs Lean emission failed closed: {err}"));
}

fn render_repr_c_match(field_tys: &[String], kind_expr: &str, layout_expr: &str) -> String {
    if field_tys.is_empty() {
        return format!(
            "Anneal.Generics.reprCLayout Anneal.Generics.x86_64Profile {kind_expr} {layout_expr}.id [] = some {layout_expr}"
        );
    }
    let scrutinees = field_tys
        .iter()
        .map(|ft| format!("Trusted.MirSemantics.layoutOfTyV2 {ft}"))
        .collect::<Vec<_>>()
        .join(", ");
    let patterns =
        (0..field_tys.len()).map(|i| format!("some fl{i}")).collect::<Vec<_>>().join(", ");
    let fl_names: Vec<String> = (0..field_tys.len()).map(|i| format!("fl{i}")).collect();
    let list_elems = balanced_list(&fl_names, Clone::clone);
    let wildcards = vec!["_"; field_tys.len()].join(", ");
    format!(
        "(match {scrutinees} with\n\
         | {patterns} => Anneal.Generics.reprCLayout Anneal.Generics.x86_64Profile {kind_expr} {layout_expr}.id {list_elems}\n\
         | {wildcards} => none) = some {layout_expr}"
    )
}

fn render_repr_transparent_match(field_tys: &[String], layout_expr: &str) -> String {
    if field_tys.is_empty() {
        return format!("Anneal.Generics.ReprTransparentOk [] {layout_expr}");
    }
    let scrutinees = field_tys
        .iter()
        .map(|ft| format!("Trusted.MirSemantics.layoutOfTyV2 {ft}"))
        .collect::<Vec<_>>()
        .join(", ");
    let patterns =
        (0..field_tys.len()).map(|i| format!("some fl{i}")).collect::<Vec<_>>().join(", ");
    let fl_names: Vec<String> = (0..field_tys.len()).map(|i| format!("fl{i}")).collect();
    let list_elems = balanced_list(&fl_names, Clone::clone);
    let wildcards = vec!["_"; field_tys.len()].join(", ");
    format!(
        "(match {scrutinees} with\n\
         | {patterns} => Anneal.Generics.ReprTransparentOk {list_elems} {layout_expr}\n\
         | {wildcards} => False)"
    )
}

fn render_layout_slot(slot: usize) -> String {
    format!(
        "(a.layouts[{slot}]?.getD ({{ id := 0, size := 0, alignLog2 := 0, fieldOffsets := [] }} : Trusted.MirAst.StructLayout))"
    )
}

fn render_struct_layout_val(layout: &FamilyStructLayoutVal) -> String {
    let offs = balanced_list(&layout.field_offsets, usize::to_string);
    format!(
        "{{ id := {}, size := {}, alignLog2 := {}, fieldOffsets := {offs} }}",
        layout.id, layout.size, layout.align_log2
    )
}

fn render_family_ty(ty: &FamilyTy) -> Result<String, String> {
    Ok(match ty {
        FamilyTy::Concrete(inner) => render_ir_ty(inner)?,
        FamilyTy::Param(slot) => {
            format!("(a.tys[{slot}]?.getD Trusted.MirAst.MirTy.unsupported)")
        }
        FamilyTy::Ref { mutability, pointee } => format!(
            "(Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_family_ty(pointee)?
        ),
        FamilyTy::RawPtr { mutability, pointee } => format!(
            "(Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_family_ty(pointee)?
        ),
        FamilyTy::Slice(elem) => {
            format!("(Trusted.MirAst.MirTy.slice {})", render_family_ty(elem)?)
        }
        FamilyTy::Array { elem, len } => format!(
            "(Trusted.MirAst.MirTy.array {} {})",
            render_family_ty(elem)?,
            render_array_len(len)?
        ),
        FamilyTy::Tuple(fields) => {
            format!("(Trusted.MirAst.MirTy.tuple {})", try_balanced_list(fields, render_family_ty)?)
        }
        FamilyTy::Box(pointee) => {
            format!("(Trusted.MirAst.MirTy.box {})", render_family_ty(pointee)?)
        }
        FamilyTy::Vec(elem) => {
            format!("(Trusted.MirAst.MirTy.vec {})", render_family_ty(elem)?)
        }
        FamilyTy::Option(elem) => {
            format!("(Trusted.MirAst.MirTy.option {})", render_family_ty(elem)?)
        }
        FamilyTy::Struct { layout_slot, fields } => format!(
            "(Trusted.MirAst.MirTy.struct_ {} {})",
            render_layout_slot(*layout_slot),
            try_balanced_list(fields, render_family_ty)?
        ),
        FamilyTy::AdtEnum { enum_layout_slot, variants } => format!(
            "(Trusted.MirAst.MirTy.adtEnum {} {})",
            render_enum_layout_slot(*enum_layout_slot),
            try_balanced_list(variants, render_family_ty)?
        ),
    })
}

fn render_enum_layout_slot(slot: usize) -> String {
    format!(
        "(a.enumLayouts[{slot}]?.getD ({{ id := 0, size := 0, alignLog2 := 0, \
         discrWidth := Trusted.MirAst.IntWidth.i8, discrSigned := false, discriminants := [], \
         tagOffset := 0, tagWidth := Trusted.MirAst.IntWidth.i8, tagSigned := false, \
         tagValidStart := 0, tagValidEnd := 0, \
         encoding := Trusted.MirAst.AdtTagEncoding.empty }} : Trusted.MirAst.AdtEnumLayout))"
    )
}

fn render_enum_layout_val(val: &FamilyEnumLayoutVal) -> String {
    let l = &val.layout;
    let encoding = match l.encoding() {
        crate::ir::AdtTagEncoding::Empty => "Trusted.MirAst.AdtTagEncoding.empty".to_owned(),
        crate::ir::AdtTagEncoding::Single => "Trusted.MirAst.AdtTagEncoding.single".to_owned(),
        crate::ir::AdtTagEncoding::Direct => "Trusted.MirAst.AdtTagEncoding.direct".to_owned(),
        crate::ir::AdtTagEncoding::Niche { untagged, first, last, start } => {
            format!("(Trusted.MirAst.AdtTagEncoding.niche {untagged} {first} {last} {start})")
        }
    };
    let (valid_start, valid_end) = l.tag_valid_range();
    let discrs = balanced_list(l.discriminants(), u128::to_string);
    format!(
        "{{ id := {}, size := {}, alignLog2 := {}, \
         discrWidth := Trusted.MirAst.IntWidth.{}, discrSigned := {}, \
         discriminants := {discrs}, tagOffset := {}, \
         tagWidth := Trusted.MirAst.IntWidth.{}, tagSigned := {}, \
         tagValidStart := {valid_start}, tagValidEnd := {valid_end}, \
         encoding := {encoding} }}",
        l.id(),
        l.size(),
        l.align_log2(),
        l.discr().width.lean_name(),
        l.discr().signed,
        l.tag_offset(),
        l.tag().width.lean_name(),
        l.tag().signed,
    )
}

fn render_const_expr_int(expr: &FamilyConstExpr) -> Result<String, String> {
    match expr {
        FamilyConstExpr::ConstParam { slot, .. } => {
            Ok(format!("(a.consts[{slot}]?.getD (0 : Int))"))
        }
        FamilyConstExpr::Lit { val, .. } => match val {
            FamilyConstVal::Signed(s) if *s < 0 => Ok(format!("({s} : Int)")),
            FamilyConstVal::Signed(s) => Ok(format!("({s} : Int)")),
            FamilyConstVal::Unsigned(u) => Ok(format!("({u} : Int)")),
        },
        FamilyConstExpr::Unary { op, operand, kind } => {
            let inner = render_const_expr_int(operand)?;
            match (op, kind) {
                (FamilyConstUnOp::Neg, _) => Ok(format!("(-{inner})")),
                (FamilyConstUnOp::Not, ConstParamKind::Bool) => {
                    Ok(format!("(if {inner} == (0 : Int) then (1 : Int) else (0 : Int))"))
                }
                (FamilyConstUnOp::Not, ConstParamKind::Int(ity)) => {
                    let mask = ity.width.mask();
                    if ity.signed {
                        Ok(format!("(-{inner} - (1 : Int))"))
                    } else {
                        Ok(format!("(({mask} : Int) - {inner})"))
                    }
                }
                _ => Err(format!("unsupported unary const expr `{op:?}` for Lean emission")),
            }
        }
        FamilyConstExpr::Cast { operand, to, .. } => {
            let inner = render_const_expr_int(operand)?;
            match to {
                ConstParamKind::Int(ity) => {
                    let bits = ity.width.bits();
                    if bits == 128 && !ity.signed {
                        Ok(format!(
                            "(Int.ofNat (match {inner} with | Int.ofNat m => Nat.mod m 340282366920938463463374607431768211456 | Int.negSucc k => 340282366920938463463374607431768211455 - Nat.mod k 340282366920938463463374607431768211456))"
                        ))
                    } else if !ity.signed {
                        let m = 1u128 << bits;
                        let m1 = m - 1;
                        Ok(format!(
                            "(Int.ofNat (match {inner} with | Int.ofNat m => Nat.mod m {m} | Int.negSucc k => {m1} - Nat.mod k {m}))"
                        ))
                    } else {
                        Ok(inner)
                    }
                }
                _ => Err(format!("unsupported const expr cast target `{to:?}` for Lean emission")),
            }
        }
        FamilyConstExpr::Binary { op, lhs, rhs, kind } => {
            let l = render_const_expr_int(lhs)?;
            let r = render_const_expr_int(rhs)?;
            match op {
                FamilyConstBinOp::Add => Ok(format!("({l} + {r})")),
                FamilyConstBinOp::Sub => Ok(format!("({l} - {r})")),
                FamilyConstBinOp::Mul => Ok(format!("({l} * {r})")),
                FamilyConstBinOp::Div => Ok(format!("(Int.tdiv {l} {r})")),
                FamilyConstBinOp::Rem => Ok(format!("(Int.tmod {l} {r})")),
                FamilyConstBinOp::BitAnd => {
                    Ok(format!("(Int.ofNat (Nat.land {l}.toNat {r}.toNat))"))
                }
                FamilyConstBinOp::BitOr => {
                    Ok(format!("(Int.ofNat (Nat.lor {l}.toNat {r}.toNat))"))
                }
                FamilyConstBinOp::BitXor => {
                    Ok(format!("(Int.ofNat (Nat.xor {l}.toNat {r}.toNat))"))
                }
                FamilyConstBinOp::Shl => match kind {
                    ConstParamKind::Int(ity) if !ity.signed && ity.width.bits() < 128 => {
                        let m = 1u128 << ity.width.bits();
                        Ok(format!("(Int.ofNat (Nat.mod (Nat.shiftLeft {l}.toNat {r}.toNat) {m}))"))
                    }
                    _ => Ok(format!("(Int.ofNat (Nat.shiftLeft {l}.toNat {r}.toNat))")),
                },
                FamilyConstBinOp::Shr => {
                    Ok(format!("(Int.ofNat (Nat.shiftRight {l}.toNat {r}.toNat))"))
                }
            }
        }
    }
}

fn render_scalar_int_expr(c: &str, kind: ConstParamKind) -> String {
    match kind {
        ConstParamKind::Bool => {
            format!(
                "(Trusted.MirAst.ConstLit.scalar \
                 (if {c} == (0 : Int) then BitVec.ofNat 128 0 else BitVec.ofNat 128 1))"
            )
        }
        ConstParamKind::Char => {
            format!("(Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 {c}.toNat))")
        }
        ConstParamKind::Int(ity) => {
            let (modulus, modulus_minus_1) = match ity.width.bits() {
                128 => (
                    "340282366920938463463374607431768211456".to_owned(),
                    "340282366920938463463374607431768211455".to_owned(),
                ),
                bits => {
                    let m = 1u128 << bits;
                    (m.to_string(), (m - 1).to_string())
                }
            };
            format!(
                "(Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 \
                 (match {c} with | Int.ofNat m => Nat.mod m {modulus} \
                 | Int.negSucc k => {modulus_minus_1} - Nat.mod k {modulus})))"
            )
        }
    }
}

fn render_family_const_int(val: &FamilyConst, kind: ConstParamKind) -> Result<String, String> {
    match val {
        FamilyConst::ConstParam { slot, .. } => Ok(format!("(a.consts[{slot}]?.getD (0 : Int))")),
        FamilyConst::Expr { expr, .. } => render_const_expr_int(expr),
        FamilyConst::Concrete(ConstLit::Scalar { bits }) => match kind {
            ConstParamKind::Bool => Ok(if *bits == 0 { "0".to_owned() } else { "1".to_owned() }),
            ConstParamKind::Char => Ok(bits.to_string()),
            ConstParamKind::Int(ity) if ity.signed => {
                let width = ity.width.bits();
                let signed = if width == 128 {
                    *bits as i128
                } else {
                    let shift = 128 - width;
                    ((*bits << shift) as i128) >> shift
                };
                if signed < 0 {
                    Ok(format!("({signed} : Int)"))
                } else {
                    Ok(signed.to_string())
                }
            }
            ConstParamKind::Int(_) => Ok(bits.to_string()),
        },
        FamilyConst::Concrete(other) => Err(format!(
            "non-scalar concrete const `{other:?}` in open callee generic args"
        )),
    }
}

pub fn topo_sort_families(families: &[(String, FamilyBody)]) -> Result<Vec<usize>, String> {
    use std::collections::{BTreeMap, BTreeSet};

    let mut slug_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, (slug, _)) in families.iter().enumerate() {
        let safe = lean_ident(slug);
        if slug_to_idx.insert(safe.clone(), idx).is_some() {
            return Err(format!("duplicate family slug `{safe}` in Families.lean emission"));
        }
    }

    let n = families.len();
    let mut indegree = vec![0usize; n];
    let mut dependents: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for (caller_idx, (caller_slug, body)) in families.iter().enumerate() {
        for callee in &body.schema.callees {
            if let CalleeSlotKind::OpenFamily { callee_slug, .. } = &callee.kind {
                let safe_callee = lean_ident(callee_slug);
                let Some(&callee_idx) = slug_to_idx.get(&safe_callee) else {
                    return Err(format!(
                        "family `{caller_slug}` references open callee family `{safe_callee}` \
                         which is absent from Families.lean"
                    ));
                };
                if callee_idx == caller_idx {
                    return Err(format!(
                        "recursive generic family `{caller_slug}` is unsupported in \
                         Families.lean topological ordering"
                    ));
                }
                if dependents[callee_idx].insert(caller_idx) {
                    indegree[caller_idx] += 1;
                }
            }
        }
    }

    let mut ready: BTreeSet<usize> = (0..n).filter(|&i| indegree[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(u) = ready.pop_first() {
        order.push(u);
        for &v in &dependents[u] {
            indegree[v] -= 1;
            if indegree[v] == 0 {
                ready.insert(v);
            }
        }
    }

    if order.len() != n {
        let cycle_slugs: Vec<&str> = (0..n)
            .filter(|&i| indegree[i] > 0)
            .map(|i| families[i].0.as_str())
            .collect();
        return Err(format!(
            "cyclic open-callee dependency among generic families: {}",
            cycle_slugs.join(", ")
        ));
    }
    Ok(order)
}

pub fn try_emit_lean_families_ordered(
    out: &mut String,
    namespace: &str,
    families: &[(String, FamilyBody)],
) -> Result<(), String> {
    let order = topo_sort_families(families)?;
    emit_lean_prelude(out, namespace)?;
    for idx in order {
        let (slug, body) = &families[idx];
        try_emit_lean_family(out, slug, body)?;
    }
    emit_lean_epilogue(out, namespace)?;
    Ok(())
}

/// Default sharding thresholds for `Families.lean`: shard whenever there are
/// more than 16 families or the combined source exceeds 256 KiB, targeting
/// ~12 families / ~200 KiB per shard so each Lean shard stays small and fast.
pub const DEFAULT_FAMILY_SHARD_MIN_FAMILIES: usize = 16;
pub const DEFAULT_FAMILY_SHARD_MAX_FAMILIES: usize = 12;
pub const DEFAULT_FAMILY_SHARD_MAX_BYTES: usize = 200 * 1024;

/// Emit topologically ordered families either monolithically (`shards.is_empty()`)
/// or sharded into `Families/Shard_NNN.lean` modules re-exported by a thin root
/// `Families.lean`. Every shard imports only the earlier shards whose callee
/// slugs its families reference (acyclic by topological order).
pub fn try_emit_lean_families_sharded(
    namespace: &str,
    families: &[(String, FamilyBody)],
) -> Result<(String, Vec<(usize, String)>), String> {
    validate_lean_namespace(namespace)?;
    let order = topo_sort_families(families)?;
    let mut rendered_items: Vec<(String, Vec<String>, String)> = Vec::with_capacity(order.len());
    let mut total_bytes = 0usize;
    for idx in order {
        let (slug, body) = &families[idx];
        let mut item_buf = String::new();
        try_emit_lean_family(&mut item_buf, slug, body)?;
        total_bytes += item_buf.len();
        let deps: Vec<String> = body
            .schema
            .callees
            .iter()
            .filter_map(|c| match &c.kind {
                CalleeSlotKind::OpenFamily { callee_slug, .. } => Some(lean_ident(callee_slug)),
                _ => None,
            })
            .collect();
        rendered_items.push((slug.clone(), deps, item_buf));
    }
    if rendered_items.len() <= DEFAULT_FAMILY_SHARD_MIN_FAMILIES
        && total_bytes <= DEFAULT_FAMILY_SHARD_MAX_BYTES
    {
        let mut out = String::new();
        emit_lean_prelude(&mut out, namespace)?;
        for (_, _, buf) in &rendered_items {
            out.push_str(buf);
        }
        emit_lean_epilogue(&mut out, namespace)?;
        return Ok((out, Vec::new()));
    }
    let mut slug_to_shard: std::collections::BTreeMap<String, usize> =
        std::collections::BTreeMap::new();
    let mut shard_groups: Vec<Vec<usize>> = Vec::new();
    let mut cur_group: Vec<usize> = Vec::new();
    let mut cur_bytes = 0usize;
    for (pos, (slug, _, buf)) in rendered_items.iter().enumerate() {
        if !cur_group.is_empty()
            && (cur_group.len() >= DEFAULT_FAMILY_SHARD_MAX_FAMILIES
                || cur_bytes + buf.len() > DEFAULT_FAMILY_SHARD_MAX_BYTES)
        {
            shard_groups.push(std::mem::take(&mut cur_group));
            cur_bytes = 0;
        }
        let shard_idx = shard_groups.len();
        slug_to_shard.insert(slug.clone(), shard_idx);
        cur_group.push(pos);
        cur_bytes += buf.len();
    }
    if !cur_group.is_empty() {
        shard_groups.push(cur_group);
    }
    let mut shards: Vec<(usize, String)> = Vec::with_capacity(shard_groups.len());
    for (shard_idx, group) in shard_groups.iter().enumerate() {
        let mut dep_shards: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
        for &pos in group {
            for dep_slug in &rendered_items[pos].1 {
                if let Some(&dep_idx) = slug_to_shard.get(dep_slug)
                    && dep_idx < shard_idx
                {
                    dep_shards.insert(dep_idx);
                }
            }
        }
        let mut shard_out = String::new();
        let _ = writeln!(
            shard_out,
            "-- Auto-generated by anneal-rustc-capture (generic family shard {shard_idx:03}).\n\
             module\n\
             prelude\n\
             public import Init.Data.Int.Basic\n\
             public import Trusted.MirAst\n\
             public import Trusted.MirAst.TargetProfile\n\
             public import Trusted.MirSemantics\n\
             public import Trusted.MirSemantics.Generics.ClaimShape\n\
             public import Trusted.MirSemantics.Generics.SymTy\n\
             public import Trusted.MirSemantics.Generics.ConstSkel"
        );
        for dep_idx in dep_shards {
            let _ = writeln!(shard_out, "public import Families.Shard_{dep_idx:03}");
        }
        let _ = writeln!(
            shard_out,
            "\n@[expose] public section\n\n\
             set_option maxHeartbeats 4000000\n\
             set_option maxRecDepth 4000\n\n\
             namespace {namespace}\n"
        );
        for &pos in group {
            shard_out.push_str(&rendered_items[pos].2);
        }
        emit_lean_epilogue(&mut shard_out, namespace)?;
        shards.push((shard_idx, shard_out));
    }
    let mut root_out = String::new();
    let _ = writeln!(
        root_out,
        "-- Auto-generated by anneal-rustc-capture (sharded generic families root).\n\
         module\n\
         prelude\n\
         public import Trusted.MirSemantics.Generics.ClaimShape"
    );
    for (shard_idx, _) in &shards {
        let _ = writeln!(root_out, "public import Families.Shard_{shard_idx:03}");
    }
    Ok((root_out, shards))
}

fn render_array_len(len: &FamilyArrayLen) -> Result<String, String> {
    match len {
        FamilyArrayLen::Concrete(n) => Ok(n.to_string()),
        FamilyArrayLen::ConstParam(slot) => Ok(format!("(a.consts[{slot}]?.getD (0 : Int)).toNat")),
        FamilyArrayLen::Expr(expr) => Ok(format!("({}).toNat", render_const_expr_int(expr)?)),
    }
}

fn render_ir_ty(ty: &Ty) -> Result<String, String> {
    Ok(match ty {
        Ty::Bool => "Trusted.MirAst.MirTy.bool".to_owned(),
        Ty::Char => "Trusted.MirAst.MirTy.char".to_owned(),
        Ty::Ordering => "Trusted.MirAst.MirTy.ordering".to_owned(),
        Ty::Unit => "Trusted.MirAst.MirTy.unit".to_owned(),
        Ty::Never => "Trusted.MirAst.MirTy.never".to_owned(),
        Ty::OverflowPair(ity) => format!(
            "(Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.{} {}), Trusted.MirAst.MirTy.bool])",
            int_width_name(ity.width)?,
            bool_lit(ity.signed)
        ),
        Ty::Int(ity) => format!(
            "(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.{} {})",
            int_width_name(ity.width)?,
            bool_lit(ity.signed)
        ),
        Ty::NonZero(ity) => format!(
            "(Trusted.MirAst.MirTy.nonZero Trusted.MirAst.IntWidth.{} {})",
            int_width_name(ity.width)?,
            bool_lit(ity.signed)
        ),
        Ty::Float { width } => {
            format!("(Trusted.MirAst.MirTy.float Trusted.MirAst.FloatWidth.{})", width.lean_name())
        }
        Ty::FnDef { id } => format!("(Trusted.MirAst.MirTy.fnDef {id})"),
        Ty::FnPtr { id } => format!("(Trusted.MirAst.MirTy.fnPtr {id})"),
        Ty::Tuple { fields } => {
            format!("(Trusted.MirAst.MirTy.tuple {})", try_balanced_list(fields, render_ir_ty)?)
        }
        Ty::Ref { mutability, pointee } => format!(
            "(Trusted.MirAst.MirTy.ref Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_ir_ty(pointee)?
        ),
        Ty::RawPtr { mutability, pointee } => format!(
            "(Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_ir_ty(pointee)?
        ),
        Ty::Slice { elem } => format!("(Trusted.MirAst.MirTy.slice {})", render_ir_ty(elem)?),
        Ty::Str => "Trusted.MirAst.MirTy.str".to_owned(),
        Ty::FmtFormatter => "Trusted.MirAst.MirTy.fmtFormatter".to_owned(),
        Ty::DynTrait { trait_id } => format!("(Trusted.MirAst.MirTy.dynTrait {trait_id})"),
        Ty::Simd {
            elem,
            lanes,
            align_log2,
        } => format!("(Trusted.MirAst.MirTy.simd {} {lanes} {align_log2})", elem.lean_expr()),
        Ty::Array { elem, len } => {
            format!("(Trusted.MirAst.MirTy.array {} {len})", render_ir_ty(elem)?)
        }
        Ty::Vec { elem } => format!("(Trusted.MirAst.MirTy.vec {})", render_ir_ty(elem)?),
        Ty::Box { pointee } => format!("(Trusted.MirAst.MirTy.box {})", render_ir_ty(pointee)?),
        Ty::Struct(sty) => render_ir_struct(sty)?,
        Ty::Union(uty) => {
            let layout = uty.layout();
            let offsets =
                layout.field_offsets().iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
            let fields =
                uty.fields().iter().map(render_ir_ty).collect::<Result<Vec<_>, _>>()?.join(", ");
            format!(
                "(Trusted.MirAst.MirTy.union_ (Trusted.MirAst.StructLayout.mk {} {} {} [{offsets}]) [{fields}])",
                layout.id(),
                layout.size(),
                layout.align_log2(),
            )
        }
        Ty::RangeTo { elem } => format!("(Trusted.MirAst.MirTy.rangeTo {})", render_ir_ty(elem)?),
        Ty::RangeFrom { elem } => {
            format!("(Trusted.MirAst.MirTy.rangeFrom {})", render_ir_ty(elem)?)
        }
        Ty::Range { elem } => format!("(Trusted.MirAst.MirTy.range {})", render_ir_ty(elem)?),
        Ty::Option { elem } => format!("(Trusted.MirAst.MirTy.option {})", render_ir_ty(elem)?),
        Ty::UnsafeCell { inner } => {
            format!("(Trusted.MirAst.MirTy.unsafeCell {})", render_ir_ty(inner)?)
        }
        Ty::Atomic { inner } => format!("(Trusted.MirAst.MirTy.atomic {})", render_ir_ty(inner)?),
        Ty::RecAdt { id, defn } => {
            format!("(Trusted.MirAst.MirTy.recAdt {id} {})", render_ir_ty(defn)?)
        }
        Ty::RecSelf { id } => format!("(Trusted.MirAst.MirTy.recSelf {id})"),
        Ty::Enum(ety) => {
            let tag_repr = match ety.tag_repr() {
                ir::EnumTagRepr::ZeroSized => "Trusted.MirAst.EnumTagRepr.zeroSized".to_owned(),
                ir::EnumTagRepr::Scalar(tag) => format!(
                    "(Trusted.MirAst.EnumTagRepr.scalar Trusted.MirAst.IntWidth.{} {})",
                    int_width_name(tag.width)?,
                    bool_lit(tag.signed)
                ),
                #[allow(unreachable_patterns)]
                other => {
                    return Err(format!(
                        "unsupported enum tag repr `{other:?}` in family Lean emission"
                    ));
                }
            };
            let discrs = balanced_list(ety.discriminants(), u128::to_string);
            format!(
                "(Trusted.MirAst.MirTy.enum {{ id := {}, discrWidth := Trusted.MirAst.IntWidth.{}, discrSigned := {}, tagRepr := {tag_repr}, discriminants := {discrs} }})",
                ety.id(),
                int_width_name(ety.discr().width)?,
                bool_lit(ety.discr().signed),
            )
        }
        Ty::AdtEnum(aty) => {
            let l = aty.layout();
            let enc = match l.encoding() {
                ir::AdtTagEncoding::Empty => "Trusted.MirAst.AdtTagEncoding.empty".to_owned(),
                ir::AdtTagEncoding::Single => "Trusted.MirAst.AdtTagEncoding.single".to_owned(),
                ir::AdtTagEncoding::Direct => "Trusted.MirAst.AdtTagEncoding.direct".to_owned(),
                ir::AdtTagEncoding::Niche { untagged, first, last, start } => format!(
                    "(Trusted.MirAst.AdtTagEncoding.niche {untagged} {first} {last} {start})"
                ),
                #[allow(unreachable_patterns)]
                other => {
                    return Err(format!(
                        "unsupported ADT tag encoding `{other:?}` in family Lean emission"
                    ));
                }
            };
            let (vs, ve) = l.tag_valid_range();
            let discrs = balanced_list(l.discriminants(), u128::to_string);
            let vars = try_balanced_list(aty.variants(), render_ir_ty)?;
            format!(
                "(Trusted.MirAst.MirTy.adtEnum {{ id := {}, size := {}, alignLog2 := {}, discrWidth := Trusted.MirAst.IntWidth.{}, discrSigned := {}, discriminants := {discrs}, tagOffset := {}, tagWidth := Trusted.MirAst.IntWidth.{}, tagSigned := {}, tagValidStart := {vs}, tagValidEnd := {ve}, encoding := {enc} }} {vars})",
                l.id(),
                l.size(),
                l.align_log2(),
                int_width_name(l.discr().width)?,
                bool_lit(l.discr().signed),
                l.tag_offset(),
                int_width_name(l.tag().width)?,
                bool_lit(l.tag().signed),
            )
        }
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported concrete ir::Ty `{other:?}` in family Lean emission"));
        }
    })
}

fn render_ir_struct(sty: &StructTy) -> Result<String, String> {
    let l = sty.layout();
    let offs = balanced_list(l.field_offsets(), usize::to_string);
    let fields = try_balanced_list(sty.fields(), render_ir_ty)?;
    Ok(format!(
        "(Trusted.MirAst.MirTy.struct_ {{ id := {}, size := {}, alignLog2 := {}, fieldOffsets := {offs} }} {fields})",
        l.id(),
        l.size(),
        l.align_log2()
    ))
}

fn render_place(place: &FamilyPlace) -> Result<String, String> {
    let projs = try_balanced_list(&place.projection, |e| {
        Ok(match e {
            FamilyPlaceElem::Deref => "Trusted.MirAst.ProjectionElem.deref".to_owned(),
            FamilyPlaceElem::Field { index, ty } => {
                format!("(Trusted.MirAst.ProjectionElem.field {index} {})", render_family_ty(ty)?)
            }
            FamilyPlaceElem::ConstantIndex { offset, min_length, from_end } => format!(
                "(Trusted.MirAst.ProjectionElem.constantIndex {offset} {min_length} {})",
                bool_lit(*from_end)
            ),
            FamilyPlaceElem::Downcast { variant_idx } => {
                format!("(Trusted.MirAst.ProjectionElem.downcast {variant_idx})")
            }
            FamilyPlaceElem::Index { local } => {
                format!("(Trusted.MirAst.ProjectionElem.index {local})")
            }
        })
    })?;
    Ok(format!("(Trusted.MirAst.Place.mk {} {projs})", place.local))
}

fn render_operand(op: &FamilyOperand) -> Result<String, String> {
    Ok(match op {
        FamilyOperand::Copy { local } => {
            format!("(Trusted.MirAst.Operand.copy (Trusted.MirAst.Place.mk {local} []))")
        }
        FamilyOperand::Move { local } => {
            format!("(Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk {local} []))")
        }
        FamilyOperand::CopyPlace { place } => {
            format!("(Trusted.MirAst.Operand.copy {})", render_place(place)?)
        }
        FamilyOperand::MovePlace { place } => {
            format!("(Trusted.MirAst.Operand.move {})", render_place(place)?)
        }
        FamilyOperand::Constant { ty, val } => format!(
            "(Trusted.MirAst.Operand.constant (Trusted.MirAst.ConstOperand.mk {} {}))",
            render_family_ty(ty)?,
            render_const(val)?
        ),
    })
}

fn render_const(val: &FamilyConst) -> Result<String, String> {
    Ok(match val {
        FamilyConst::Concrete(lit) => render_const_lit(lit)?,
        FamilyConst::ConstParam { slot, kind } => {
            let c = format!("(a.consts[{slot}]?.getD (0 : Int))");
            render_scalar_int_expr(&c, *kind)
        }
        FamilyConst::Expr { expr, kind } => {
            let c = render_const_expr_int(expr)?;
            render_scalar_int_expr(&c, *kind)
        }
    })
}

fn render_const_lit(lit: &ConstLit) -> Result<String, String> {
    Ok(match lit {
        ConstLit::ZeroSized => "Trusted.MirAst.ConstLit.zeroSized".to_owned(),
        ConstLit::Scalar { bits } => {
            format!("(Trusted.MirAst.ConstLit.scalar (BitVec.ofNat 128 {bits}))")
        }
        ConstLit::RodataBytes { bytes } => {
            format!("(Trusted.MirAst.ConstLit.rodataBytes {})", render_rodata_bytes(bytes)?)
        }
        ConstLit::RodataRef { bytes, align_log2, offset_bytes, slice_len } => {
            let sl = match slice_len {
                None => "none".to_owned(),
                Some(n) => format!("(some {n})"),
            };
            format!(
                "(Trusted.MirAst.ConstLit.rodataRef {} {align_log2} {offset_bytes} {sl})",
                render_rodata_bytes(bytes)?
            )
        }
        ConstLit::StrArrayRef { strings } => {
            let rendered = try_balanced_list(strings, |bs| {
                try_balanced_list(bs, |b| Ok(format!("({b} : UInt8)")))
            })?;
            format!("(Trusted.MirAst.ConstLit.strArrayRef {rendered})")
        }
        ConstLit::FnPtr { callee } => format!("(Trusted.MirAst.ConstLit.fnPtr {callee})"),
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported ConstLit `{other:?}` in family Lean emission"));
        }
    })
}

fn render_rodata_bytes(bytes: &[RodataByte]) -> Result<String, String> {
    try_balanced_list(bytes, |b| {
        Ok(match b {
            RodataByte::Uninit => "Trusted.MirAst.RodataByte.uninit".to_owned(),
            RodataByte::Init { byte } => format!("(Trusted.MirAst.RodataByte.init {byte})"),
            #[allow(unreachable_patterns)]
            other => {
                return Err(format!("unsupported RodataByte `{other:?}` in family Lean emission"));
            }
        })
    })
}

fn render_rvalue(rv: &FamilyRvalue) -> Result<String, String> {
    Ok(match rv {
        FamilyRvalue::Use { operand, .. } => {
            format!("(Trusted.MirAst.Rvalue.use {})", render_operand(operand)?)
        }
        FamilyRvalue::UseRetag { operand } => {
            format!("(Trusted.MirAst.Rvalue.useRetag {})", render_operand(operand)?)
        }
        FamilyRvalue::Binary { op, left, right } => format!(
            "(Trusted.MirAst.Rvalue.binaryOp Trusted.MirAst.BinOp.{} {} {})",
            bin_op_name(*op)?,
            render_operand(left)?,
            render_operand(right)?
        ),
        FamilyRvalue::Unary { op, operand } => format!(
            "(Trusted.MirAst.Rvalue.unaryOp Trusted.MirAst.UnOp.{} {})",
            un_op_name(*op)?,
            render_operand(operand)?
        ),
        FamilyRvalue::Cast { cast_kind, operand, ty } => format!(
            "(Trusted.MirAst.Rvalue.cast Trusted.MirAst.CastKind.{} {} {})",
            cast_kind_name(*cast_kind)?,
            render_operand(operand)?,
            render_family_ty(ty)?
        ),
        FamilyRvalue::Discriminant { place } => {
            format!("(Trusted.MirAst.Rvalue.discriminant {})", render_place(place)?)
        }
        FamilyRvalue::Ref { mutability, place } => format!(
            "(Trusted.MirAst.Rvalue.ref Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_place(place)?
        ),
        FamilyRvalue::AddressOf { mutability, place } => format!(
            "(Trusted.MirAst.Rvalue.addressOf Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_place(place)?
        ),
        FamilyRvalue::FakeAddressOf { place } => {
            format!("(Trusted.MirAst.Rvalue.fakeAddressOf {})", render_place(place)?)
        }
        FamilyRvalue::AggregateTuple { fields } => format!(
            "(Trusted.MirAst.Rvalue.aggregateTuple {})",
            try_balanced_list(fields, render_operand)?
        ),
        FamilyRvalue::AggregateArray { elem_ty, elems } => format!(
            "(Trusted.MirAst.Rvalue.aggregateArray {} {})",
            render_family_ty(elem_ty)?,
            try_balanced_list(elems, render_operand)?
        ),
        FamilyRvalue::AggregateStruct { ty, fields } => format!(
            "(Trusted.MirAst.Rvalue.aggregateStruct {} {})",
            render_family_ty(ty)?,
            try_balanced_list(fields, render_operand)?
        ),
        FamilyRvalue::AggregateAdtEnum { ty, variant_idx, fields } => format!(
            "(Trusted.MirAst.Rvalue.aggregateAdtEnum {} {variant_idx} {})",
            render_family_ty(ty)?,
            try_balanced_list(fields, render_operand)?
        ),
        FamilyRvalue::AggregateOption { variant_idx, inner_ty, payload } => {
            let p_str = match payload {
                None => "none".to_owned(),
                Some(op) => format!("(some {})", render_operand(op)?),
            };
            format!(
                "(Trusted.MirAst.Rvalue.aggregateOption {variant_idx} {} {p_str})",
                render_family_ty(inner_ty)?
            )
        }
        FamilyRvalue::Repeat { operand, elem_ty, count } => format!(
            "(Trusted.MirAst.Rvalue.repeat_ {} {} {})",
            render_operand(operand)?,
            render_family_ty(elem_ty)?,
            render_array_len(count)?
        ),
    })
}

fn render_statement(stmt: &FamilyStatement) -> Result<String, String> {
    Ok(match stmt {
        FamilyStatement::Assign { local, value } => format!(
            "(Trusted.MirAst.StatementKind.assign (Trusted.MirAst.Place.mk {local} []) {})",
            render_rvalue(value)?
        ),
        FamilyStatement::AssignPlace { place, value } => format!(
            "(Trusted.MirAst.StatementKind.assign {} {})",
            render_place(place)?,
            render_rvalue(value)?
        ),
        FamilyStatement::StorageLive { local } => {
            format!("(Trusted.MirAst.StatementKind.storageLive {local})")
        }
        FamilyStatement::StorageDead { local } => {
            format!("(Trusted.MirAst.StatementKind.storageDead {local})")
        }
        FamilyStatement::PlaceMention { .. } | FamilyStatement::Nop => {
            "Trusted.MirAst.StatementKind.nop".to_owned()
        }
        FamilyStatement::PlaceMentionPlace { place } => {
            format!("(Trusted.MirAst.StatementKind.placeMention {})", render_place(place)?)
        }
    })
}

fn render_core_call_op(op: &FamilyCoreCallOp) -> Result<String, String> {
    Ok(match op {
        FamilyCoreCallOp::PanicAbort => "Trusted.MirAst.CoreCallOp.panicAbort".to_owned(),
        FamilyCoreCallOp::FmtWriteStr => "Trusted.MirAst.CoreCallOp.fmtWriteStr".to_owned(),
        FamilyCoreCallOp::FmtDebugCall => "Trusted.MirAst.CoreCallOp.fmtDebugCall".to_owned(),
        FamilyCoreCallOp::FmtBuilderNew => "Trusted.MirAst.CoreCallOp.fmtBuilderNew".to_owned(),
        FamilyCoreCallOp::FmtBuilderStep => "Trusted.MirAst.CoreCallOp.fmtBuilderStep".to_owned(),
        FamilyCoreCallOp::MemSizeOf(ty) => {
            format!("(Trusted.MirAst.CoreCallOp.memSizeOf {})", render_family_ty(ty)?)
        }
        FamilyCoreCallOp::MemZeroed(ty) => {
            format!("(Trusted.MirAst.CoreCallOp.memZeroed {})", render_family_ty(ty)?)
        }
        FamilyCoreCallOp::MemSizeOfVal(pointee) => {
            format!("(Trusted.MirAst.CoreCallOp.memSizeOfVal {})", render_family_ty(pointee)?)
        }
        FamilyCoreCallOp::MemReplace(ty) => {
            format!("(Trusted.MirAst.CoreCallOp.memReplace {})", render_family_ty(ty)?)
        }
        FamilyCoreCallOp::PtrAdd { mutability, pointee } => format!(
            "(Trusted.MirAst.CoreCallOp.ptrAdd Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_family_ty(pointee)?
        ),
        FamilyCoreCallOp::PtrCast { mutability } => {
            format!(
                "(Trusted.MirAst.CoreCallOp.ptrCast Trusted.MirAst.Mutability.{})",
                mutability_name(*mutability)?
            )
        }
        FamilyCoreCallOp::PtrIsNull { mutability, pointee } => format!(
            "(Trusted.MirAst.CoreCallOp.ptrIsNull Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_family_ty(pointee)?
        ),
        FamilyCoreCallOp::PtrIsAligned { mutability, pointee } => format!(
            "(Trusted.MirAst.CoreCallOp.ptrIsAligned Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_family_ty(pointee)?
        ),
        FamilyCoreCallOp::PtrReadUnaligned { mutability, ty } => format!(
            "(Trusted.MirAst.CoreCallOp.ptrReadUnaligned Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_family_ty(ty)?
        ),
        FamilyCoreCallOp::PtrWriteUnaligned { ty } => {
            format!("(Trusted.MirAst.CoreCallOp.ptrWriteUnaligned {})", render_family_ty(ty)?)
        }
        FamilyCoreCallOp::PtrCopyNonoverlapping { src_mutability, elem } => format!(
            "(Trusted.MirAst.CoreCallOp.ptrCopyNonoverlapping Trusted.MirAst.Mutability.{} {})",
            mutability_name(*src_mutability)?,
            render_family_ty(elem)?
        ),
        FamilyCoreCallOp::PtrCopyFromNonoverlapping { elem } => format!(
            "(Trusted.MirAst.CoreCallOp.ptrCopyFromNonoverlapping {})",
            render_family_ty(elem)?
        ),
        FamilyCoreCallOp::NonNullNewUnchecked(pointee) => format!(
            "(Trusted.MirAst.CoreCallOp.nonNullNewUnchecked {})",
            render_family_ty(pointee)?
        ),
        FamilyCoreCallOp::SliceLen => "Trusted.MirAst.CoreCallOp.sliceLen".to_owned(),
        FamilyCoreCallOp::SliceIsEmpty(elem) => {
            format!("(Trusted.MirAst.CoreCallOp.sliceIsEmpty {})", render_family_ty(elem)?)
        }
        FamilyCoreCallOp::SliceSplitAt { mutability, elem } => format!(
            "(Trusted.MirAst.CoreCallOp.sliceSplitAt Trusted.MirAst.Mutability.{} {})",
            mutability_name(*mutability)?,
            render_family_ty(elem)?
        ),
        FamilyCoreCallOp::FloatAbs { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatAbs Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::FloatToBits { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatToBits Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::FloatFromBits { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatFromBits Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::FloatMin { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatMin Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::FloatMax { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatMax Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::FloatClamp { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatClamp Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::FloatNextDown { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatNextDown Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::FloatNextUp { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatNextUp Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::FloatCopysign { width } => format!(
            "(Trusted.MirAst.CoreCallOp.floatCopysign Trusted.MirAst.FloatWidth.{})",
            width.lean_name()
        ),
        FamilyCoreCallOp::ResultIsOk { ok_ty, err_ty } => format!(
            "(Trusted.MirAst.CoreCallOp.resultIsOk {} {})",
            render_family_ty(ok_ty)?,
            render_family_ty(err_ty)?
        ),
        FamilyCoreCallOp::ResultIsErr { ok_ty, err_ty } => format!(
            "(Trusted.MirAst.CoreCallOp.resultIsErr {} {})",
            render_family_ty(ok_ty)?,
            render_family_ty(err_ty)?
        ),
        FamilyCoreCallOp::TryBranchResult { ok, err } => format!(
            "(Trusted.MirAst.CoreCallOp.tryBranchResult {} {})",
            render_family_ty(ok)?,
            render_family_ty(err)?
        ),
        FamilyCoreCallOp::FromResidualResult { ok, err } => format!(
            "(Trusted.MirAst.CoreCallOp.fromResidualResult {} {})",
            render_family_ty(ok)?,
            render_family_ty(err)?
        ),
        FamilyCoreCallOp::UnitPartialEq { is_ne } => {
            format!("(Trusted.MirAst.CoreCallOp.unitPartialEq {is_ne})")
        }
        FamilyCoreCallOp::ArrayEq { elem, len } => format!(
            "(Trusted.MirAst.CoreCallOp.arrayEq {} {})",
            render_family_ty(elem)?,
            render_array_len(len)?
        ),
        FamilyCoreCallOp::StructuralArrayEq { elem, len } => format!(
            "(Trusted.MirAst.CoreCallOp.structuralArrayEq {} {})",
            render_family_ty(elem)?,
            render_array_len(len)?
        ),
        FamilyCoreCallOp::RefValPartialEq { ty, is_ne } => format!(
            "(Trusted.MirAst.CoreCallOp.refValPartialEq {} {})",
            render_family_ty(ty)?,
            bool_lit(*is_ne)
        ),
        FamilyCoreCallOp::ScalarClone { ty } => {
            format!("(Trusted.MirAst.CoreCallOp.scalarClone {})", render_family_ty(ty)?)
        }
        FamilyCoreCallOp::RefClone { ty } => {
            format!("(Trusted.MirAst.CoreCallOp.refClone {})", render_family_ty(ty)?)
        }
        FamilyCoreCallOp::OptionIsSome { inner } => {
            format!("(Trusted.MirAst.CoreCallOp.optionIsSome {})", render_family_ty(inner)?)
        }
        FamilyCoreCallOp::OptionIsNone { inner } => {
            format!("(Trusted.MirAst.CoreCallOp.optionIsNone {})", render_family_ty(inner)?)
        }
        FamilyCoreCallOp::SliceGet { elem } => {
            format!("(Trusted.MirAst.CoreCallOp.sliceGet {})", render_family_ty(elem)?)
        }
        FamilyCoreCallOp::OptionOkOr { ok, err } => format!(
            "(Trusted.MirAst.CoreCallOp.optionOkOr {} {})",
            render_family_ty(ok)?,
            render_family_ty(err)?
        ),
        FamilyCoreCallOp::NumCheckedAdd(ity) => format!(
            "(Trusted.MirAst.CoreCallOp.numCheckedAdd Trusted.MirAst.IntWidth.{} {})",
            int_width_name(ity.width)?,
            bool_lit(ity.signed)
        ),
        FamilyCoreCallOp::NumCheckedSub(ity) => format!(
            "(Trusted.MirAst.CoreCallOp.numCheckedSub Trusted.MirAst.IntWidth.{} {})",
            int_width_name(ity.width)?,
            bool_lit(ity.signed)
        ),
        FamilyCoreCallOp::NumCheckedMul(ity) => format!(
            "(Trusted.MirAst.CoreCallOp.numCheckedMul Trusted.MirAst.IntWidth.{} {})",
            int_width_name(ity.width)?,
            bool_lit(ity.signed)
        ),
        FamilyCoreCallOp::IntFromInt { src, dst } => format!(
            "(Trusted.MirAst.CoreCallOp.intFromInt Trusted.MirAst.IntWidth.{} {} Trusted.MirAst.IntWidth.{} {})",
            int_width_name(src.width)?,
            bool_lit(src.signed),
            int_width_name(dst.width)?,
            bool_lit(dst.signed)
        ),
        FamilyCoreCallOp::IntFromBool { dst } => format!(
            "(Trusted.MirAst.CoreCallOp.intFromBool Trusted.MirAst.IntWidth.{} {})",
            int_width_name(dst.width)?,
            bool_lit(dst.signed)
        ),
        FamilyCoreCallOp::CmpMin(ity) => format!(
            "(Trusted.MirAst.CoreCallOp.cmpMin Trusted.MirAst.IntWidth.{} {})",
            int_width_name(ity.width)?,
            bool_lit(ity.signed)
        ),
        FamilyCoreCallOp::CmpMax(ity) => format!(
            "(Trusted.MirAst.CoreCallOp.cmpMax Trusted.MirAst.IntWidth.{} {})",
            int_width_name(ity.width)?,
            bool_lit(ity.signed)
        ),
    })
}

fn render_skel_int(val: FamilyConstVal) -> String {
    match val {
        FamilyConstVal::Signed(v) => format!("({v} : Int)"),
        FamilyConstVal::Unsigned(u) => format!("({u} : Int)"),
    }
}

fn render_skel_proj(proj: &FamilySkelProj) -> String {
    match *proj {
        FamilySkelProj::Field(idx) => format!("(Anneal.Generics.ConstSkel.SkelProj.field {idx})"),
        FamilySkelProj::DowncastField { variant, idx } => {
            format!("(Anneal.Generics.ConstSkel.SkelProj.downcastField {variant} {idx})")
        }
    }
}

fn render_skel_place(place: &FamilySkelPlace) -> String {
    format!(
        "({{ localId := {}, projs := {} }} : Anneal.Generics.ConstSkel.SkelPlace)",
        place.local_id,
        balanced_list(&place.projs, render_skel_proj)
    )
}

fn render_skel_val(val: &FamilySkelVal) -> Result<String, String> {
    Ok(match val {
        FamilySkelVal::Unit => "Anneal.Generics.ConstSkel.SkelVal.unit".to_owned(),
        FamilySkelVal::Bool(b) => {
            format!("(Anneal.Generics.ConstSkel.SkelVal.bool {})", bool_lit(*b))
        }
        FamilySkelVal::IntVal { width, signed, val } => format!(
            "(Anneal.Generics.ConstSkel.SkelVal.intVal Trusted.MirAst.IntWidth.{} {} {})",
            int_width_name(*width)?,
            bool_lit(*signed),
            render_skel_int(*val)
        ),
        FamilySkelVal::NonZero { width, val } => format!(
            "(Anneal.Generics.ConstSkel.SkelVal.nonZero Trusted.MirAst.IntWidth.{} {val})",
            int_width_name(*width)?
        ),
        FamilySkelVal::OptionInt { width, signed, val } => {
            let opt = match val {
                None => "none".to_owned(),
                Some(v) => format!("(some {})", render_skel_int(*v)),
            };
            format!(
                "(Anneal.Generics.ConstSkel.SkelVal.optionInt Trusted.MirAst.IntWidth.{} {} {opt})",
                int_width_name(*width)?,
                bool_lit(*signed)
            )
        }
    })
}

fn render_skel_operand(op: &FamilySkelOperand) -> Result<String, String> {
    Ok(match op {
        FamilySkelOperand::Place(place) => {
            format!("(Anneal.Generics.ConstSkel.SkelOperand.place {})", render_skel_place(place))
        }
        FamilySkelOperand::ConstVal(val) => {
            format!("(Anneal.Generics.ConstSkel.SkelOperand.constVal {})", render_skel_val(val)?)
        }
        FamilySkelOperand::ConstParam { slot, kind } => {
            let c = format!("(a.consts[{slot}]?.getD (0 : Int))");
            let skel_val = match kind {
                ConstParamKind::Bool => format!(
                    "(Anneal.Generics.ConstSkel.SkelVal.bool \
                     (if {c} == (0 : Int) then false else true))"
                ),
                ConstParamKind::Int(ity) => format!(
                    "(Anneal.Generics.ConstSkel.SkelVal.intVal Trusted.MirAst.IntWidth.{} {} {c})",
                    int_width_name(ity.width)?,
                    bool_lit(ity.signed)
                ),
                ConstParamKind::Char => {
                    return Err("char const parameter is unsupported in ConstSkel emission".into());
                }
            };
            format!("(Anneal.Generics.ConstSkel.SkelOperand.constVal {skel_val})")
        }
    })
}

fn skel_bin_op_name(op: FamilySkelBinOp) -> &'static str {
    match op {
        FamilySkelBinOp::Add => "add",
        FamilySkelBinOp::Sub => "sub",
        FamilySkelBinOp::Mul => "mul",
        FamilySkelBinOp::Div => "div",
        FamilySkelBinOp::Rem => "rem",
        FamilySkelBinOp::AddWithOverflow => "addWithOverflow",
        FamilySkelBinOp::SubWithOverflow => "subWithOverflow",
        FamilySkelBinOp::MulWithOverflow => "mulWithOverflow",
        FamilySkelBinOp::WrappingAdd => "wrappingAdd",
        FamilySkelBinOp::WrappingSub => "wrappingSub",
        FamilySkelBinOp::WrappingMul => "wrappingMul",
        FamilySkelBinOp::CheckedAdd => "checkedAdd",
        FamilySkelBinOp::CheckedSub => "checkedSub",
        FamilySkelBinOp::CheckedMul => "checkedMul",
        FamilySkelBinOp::DivCeil => "divCeil",
        FamilySkelBinOp::NextMultipleOf => "nextMultipleOf",
        FamilySkelBinOp::IsMultipleOf => "isMultipleOf",
        FamilySkelBinOp::Eq => "eq",
        FamilySkelBinOp::Ne => "ne",
        FamilySkelBinOp::Lt => "lt",
        FamilySkelBinOp::Le => "le",
        FamilySkelBinOp::Gt => "gt",
        FamilySkelBinOp::Ge => "ge",
    }
}

fn skel_un_op_name(op: FamilySkelUnOp) -> &'static str {
    match op {
        FamilySkelUnOp::Not => "not",
        FamilySkelUnOp::Neg => "neg",
    }
}

fn render_skel_expr(expr: &FamilySkelExpr) -> Result<String, String> {
    Ok(match expr {
        FamilySkelExpr::Use(op) => {
            format!("(Anneal.Generics.ConstSkel.SkelExpr.use {})", render_skel_operand(op)?)
        }
        FamilySkelExpr::BinOp { op, lhs, rhs } => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.binOp Anneal.Generics.ConstSkel.SkelBinOp.{} {} {})",
            skel_bin_op_name(*op),
            render_skel_operand(lhs)?,
            render_skel_operand(rhs)?
        ),
        FamilySkelExpr::UnOp { op, opnd } => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.unOp Anneal.Generics.ConstSkel.SkelUnOp.{} {})",
            skel_un_op_name(*op),
            render_skel_operand(opnd)?
        ),
        FamilySkelExpr::CastInt { width, signed, opnd } => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.castInt Trusted.MirAst.IntWidth.{} {} {})",
            int_width_name(*width)?,
            bool_lit(*signed),
            render_skel_operand(opnd)?
        ),
        FamilySkelExpr::MkNonZero { width, opnd } => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.mkNonZero Trusted.MirAst.IntWidth.{} {})",
            int_width_name(*width)?,
            render_skel_operand(opnd)?
        ),
        FamilySkelExpr::NonZeroGet(opnd) => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.nonZeroGet {})",
            render_skel_operand(opnd)?
        ),
        FamilySkelExpr::MkOptionNone { width, signed } => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.mkOptionNone Trusted.MirAst.IntWidth.{} {})",
            int_width_name(*width)?,
            bool_lit(*signed)
        ),
        FamilySkelExpr::MkOptionSome { width, signed, opnd } => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.mkOptionSome Trusted.MirAst.IntWidth.{} {} {})",
            int_width_name(*width)?,
            bool_lit(*signed),
            render_skel_operand(opnd)?
        ),
        FamilySkelExpr::OptionIsSome(opnd) => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.optionIsSome {})",
            render_skel_operand(opnd)?
        ),
        FamilySkelExpr::OptionIsNone(opnd) => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.optionIsNone {})",
            render_skel_operand(opnd)?
        ),
        FamilySkelExpr::OptionUnwrap(opnd) => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.optionUnwrap {})",
            render_skel_operand(opnd)?
        ),
        FamilySkelExpr::MkStruct(fields) => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.mkStruct {})",
            try_balanced_list(fields, render_skel_operand)?
        ),
        FamilySkelExpr::MkEnum { variant, fields } => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.mkEnum {variant} {})",
            try_balanced_list(fields, render_skel_operand)?
        ),
        FamilySkelExpr::Discriminant(place) => format!(
            "(Anneal.Generics.ConstSkel.SkelExpr.discriminant {})",
            render_skel_place(place)
        ),
        FamilySkelExpr::SizeOf(ty) => {
            format!("(Anneal.Generics.ConstSkel.SkelExpr.sizeOf {})", render_family_ty(ty)?)
        }
        FamilySkelExpr::AlignOf(ty) => {
            format!("(Anneal.Generics.ConstSkel.SkelExpr.alignOf {})", render_family_ty(ty)?)
        }
    })
}

fn render_skel_stmt(stmt: &FamilySkelStmt) -> Result<String, String> {
    Ok(match stmt {
        FamilySkelStmt::Assign { dst_local, expr } => format!(
            "(Anneal.Generics.ConstSkel.SkelStmt.assign {dst_local} {})",
            render_skel_expr(expr)?
        ),
        FamilySkelStmt::Nop => "Anneal.Generics.ConstSkel.SkelStmt.nop".to_owned(),
    })
}

fn render_skel_term(term: &FamilySkelTerm) -> Result<String, String> {
    Ok(match term {
        FamilySkelTerm::Goto(tgt) => {
            format!("(Anneal.Generics.ConstSkel.SkelTerm.goto {tgt})")
        }
        FamilySkelTerm::SwitchInt { discr, branches, otherwise } => {
            let br_str =
                balanced_list(branches, |(v, tgt)| format!("({}, {tgt})", render_skel_int(*v)));
            format!(
                "(Anneal.Generics.ConstSkel.SkelTerm.switchInt {} {br_str} {otherwise})",
                render_skel_operand(discr)?
            )
        }
        FamilySkelTerm::Assert { cond, expected, target } => format!(
            "(Anneal.Generics.ConstSkel.SkelTerm.assert {} {} {target})",
            render_skel_operand(cond)?,
            bool_lit(*expected)
        ),
        FamilySkelTerm::Call { fn_idx, args, dst_local, target } => format!(
            "(Anneal.Generics.ConstSkel.SkelTerm.call {fn_idx} {} {dst_local} {target})",
            try_balanced_list(args, render_skel_operand)?
        ),
        FamilySkelTerm::Return => "Anneal.Generics.ConstSkel.SkelTerm.return_".to_owned(),
        FamilySkelTerm::PanicFail => "Anneal.Generics.ConstSkel.SkelTerm.panicFail".to_owned(),
    })
}

fn render_skel_block(blk: &FamilySkelBlock) -> Result<String, String> {
    Ok(format!(
        "({{ stmts := {}, term := {} }} : Anneal.Generics.ConstSkel.SkelBlock)",
        try_balanced_list(&blk.stmts, render_skel_stmt)?,
        render_skel_term(&blk.term)?
    ))
}

fn render_skel_fn(f: &FamilySkelFn) -> Result<String, String> {
    Ok(format!(
        "({{ argCount := {}, localCount := {}, blocks := {} }} : \
         Anneal.Generics.ConstSkel.SkelFn)",
        f.arg_count,
        f.local_count,
        try_balanced_list(&f.blocks, render_skel_block)?
    ))
}

fn render_skel_program(prog: &FamilySkelProgram) -> Result<String, String> {
    Ok(format!(
        "({{ ptrBits := {}, fns := {}, entryFn := {} }} : \
         Anneal.Generics.ConstSkel.SkelProgram)",
        prog.ptr_bits,
        try_balanced_list(&prog.fns, render_skel_fn)?,
        prog.entry_fn
    ))
}

fn render_terminator(term: &FamilyTerminator) -> Result<String, String> {
    Ok(match term {
        FamilyTerminator::Goto { block } => format!("(Trusted.MirAst.TerminatorKind.goto {block})"),
        FamilyTerminator::SwitchInt { operand, targets, otherwise } => {
            let branches =
                balanced_list(targets, |(v, b)| format!("((BitVec.ofNat 128 {v}), {b})"));
            format!(
                "(Trusted.MirAst.TerminatorKind.switchInt {} (Trusted.MirAst.SwitchTargets.mk {branches} {otherwise}))",
                render_operand(operand)?
            )
        }
        FamilyTerminator::Assert { cond, expected, msg, target, unwind } => format!(
            "(Trusted.MirAst.TerminatorKind.assert {} {} {} {target} {})",
            render_operand(cond)?,
            bool_lit(*expected),
            render_assert_kind(*msg)?,
            render_unwind(*unwind)?
        ),
        FamilyTerminator::CoreCall { op, args, dst, target, unwind } => format!(
            "(Trusted.MirAst.TerminatorKind.coreCall {} {} {} {} {})",
            render_core_call_op(op)?,
            try_balanced_list(args, render_operand)?,
            render_place(dst)?,
            render_opt_u32(*target),
            render_unwind(*unwind)?
        ),
        FamilyTerminator::Call { callee_slot, args, dst, target, unwind } => format!(
            "(Trusted.MirAst.TerminatorKind.call (a.callees[{callee_slot}]?.getD (0 : Trusted.MirAst.DefId)) {} (Trusted.MirAst.Place.mk {dst} []) {} {})",
            try_balanced_list(args, render_operand)?,
            render_opt_u32(*target),
            render_unwind(*unwind)?
        ),
        FamilyTerminator::CallNe { callee_slot, args, dst, target, unwind } => format!(
            "(Trusted.MirAst.TerminatorKind.callNe (a.callees[{callee_slot}]?.getD (0 : Trusted.MirAst.DefId)) {} (Trusted.MirAst.Place.mk {dst} []) {} {})",
            try_balanced_list(args, render_operand)?,
            render_opt_u32(*target),
            render_unwind(*unwind)?
        ),
        FamilyTerminator::CallVia { via, callee_slot, args, dst, target, unwind } => {
            let via_expr = match via {
                FamilyCallVia::RefPartialEq { negate } => {
                    format!("(Trusted.MirAst.CallVia.refPartialEq {})", bool_lit(*negate))
                }
                FamilyCallVia::BoxClone { pointee } => {
                    format!("(Trusted.MirAst.CallVia.boxClone {})", render_family_ty(pointee)?)
                }
                FamilyCallVia::PartialOrd { greater, or_equal } => format!(
                    "(Trusted.MirAst.CallVia.partialOrd {} {})",
                    bool_lit(*greater),
                    bool_lit(*or_equal)
                ),
                FamilyCallVia::OptionClone { opt_ty, inner } => format!(
                    "(Trusted.MirAst.CallVia.optionClone {} {})",
                    render_family_ty(opt_ty)?,
                    render_family_ty(inner)?
                ),
                FamilyCallVia::OptionPartialEq { opt_ty, inner, negate } => format!(
                    "(Trusted.MirAst.CallVia.optionPartialEq {} {} {})",
                    render_family_ty(opt_ty)?,
                    render_family_ty(inner)?,
                    bool_lit(*negate)
                ),
            };
            format!(
                "(Trusted.MirAst.TerminatorKind.callVia {via_expr} (a.callees[{callee_slot}]?.getD (0 : Trusted.MirAst.DefId)) {} (Trusted.MirAst.Place.mk {dst} []) {} {})",
                try_balanced_list(args, render_operand)?,
                render_opt_u32(*target),
                render_unwind(*unwind)?
            )
        }
        FamilyTerminator::Drop { place, target, unwind } => format!(
            "(Trusted.MirAst.TerminatorKind.drop {} {target} {})",
            render_place(place)?,
            render_unwind(*unwind)?
        ),
        FamilyTerminator::Ret => "Trusted.MirAst.TerminatorKind.return_".to_owned(),
        FamilyTerminator::UnwindResume => {
            "Trusted.MirAst.TerminatorKind.unwindResume".to_owned()
        }
        FamilyTerminator::Unreachable => "Trusted.MirAst.TerminatorKind.unreachable".to_owned(),
        FamilyTerminator::Unsupported => "Trusted.MirAst.TerminatorKind.unsupported".to_owned(),
    })
}

fn render_block(blk: &FamilyBlock) -> Result<String, String> {
    Ok(format!(
        "{{ statements := {}, terminator := {}, cleanup := {} }}",
        try_balanced_list(&blk.statements, render_statement)?,
        render_terminator(&blk.terminator)?,
        bool_lit(blk.cleanup)
    ))
}

fn render_abi(abi: AbiKind) -> &'static str {
    abi.lean_expr()
}

fn render_unwind(u: UnwindAction) -> Result<String, String> {
    Ok(match u {
        UnwindAction::Continue => "Trusted.MirAst.UnwindAction.continue_".to_owned(),
        UnwindAction::Unreachable => "Trusted.MirAst.UnwindAction.unreachable".to_owned(),
        UnwindAction::Terminate { .. } => "Trusted.MirAst.UnwindAction.terminate".to_owned(),
        UnwindAction::Cleanup { block } => {
            format!("(Trusted.MirAst.UnwindAction.cleanup {block})")
        }
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported UnwindAction `{other:?}` in family Lean emission"));
        }
    })
}

fn render_assert_kind(kind: AssertKind) -> Result<String, String> {
    Ok(match kind {
        AssertKind::Overflow { op } => {
            format!(
                "(Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.{})",
                bin_op_name(op)?
            )
        }
        AssertKind::OverflowNeg => "Trusted.MirAst.AssertKind.overflowNeg".to_owned(),
        AssertKind::DivByZero => "Trusted.MirAst.AssertKind.divByZero".to_owned(),
        AssertKind::RemByZero => "Trusted.MirAst.AssertKind.remByZero".to_owned(),
        AssertKind::BoundsCheck => "Trusted.MirAst.AssertKind.boundsCheck".to_owned(),
        AssertKind::MisalignedPtrDeref => "Trusted.MirAst.AssertKind.misalignedPtrDeref".to_owned(),
        AssertKind::NullPtrDeref => "Trusted.MirAst.AssertKind.nullPtrDeref".to_owned(),
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported AssertKind `{other:?}` in family Lean emission"));
        }
    })
}

fn mutability_name(m: Mutability) -> Result<&'static str, String> {
    Ok(match m {
        Mutability::Shared => "shared",
        Mutability::Mut => "mut",
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported Mutability `{other:?}` in family Lean emission"));
        }
    })
}

fn int_width_name(w: IntWidth) -> Result<&'static str, String> {
    Ok(match w {
        IntWidth::I8 => "i8",
        IntWidth::I16 => "i16",
        IntWidth::I32 => "i32",
        IntWidth::I64 => "i64",
        IntWidth::I128 => "i128",
        IntWidth::Isize => "isize",
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported IntWidth `{other:?}` in family Lean emission"));
        }
    })
}

fn un_op_name(op: UnOp) -> Result<&'static str, String> {
    Ok(match op {
        UnOp::Not => "not",
        UnOp::Neg => "neg",
        UnOp::PtrMetadata => "ptrMetadata",
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported UnOp `{other:?}` in family Lean emission"));
        }
    })
}

fn cast_kind_name(kind: CastKind) -> Result<&'static str, String> {
    Ok(match kind {
        CastKind::IntToInt => "intToInt",
        CastKind::IntToFloat => "intToFloat",
        CastKind::FloatToInt => "floatToInt",
        CastKind::FloatToFloat => "floatToFloat",
        CastKind::PtrToPtr => "ptrToPtr",
        CastKind::IntToPtr => "intToPtr",
        CastKind::PtrToInt => "ptrToInt",
        CastKind::Unsize => "unsize",
        CastKind::BoxAsRawPtr => "unsupported",
        CastKind::BoxAsRef => "boxAsRef",
        CastKind::Transmute => "transmute",
        CastKind::UnsafeFnPointer => "unsafeFnPointer",
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported CastKind `{other:?}` in family Lean emission"));
        }
    })
}

fn bin_op_name(op: BinOp) -> Result<&'static str, String> {
    Ok(match op {
        BinOp::BitAnd => "bitAnd",
        BinOp::BitOr => "bitOr",
        BinOp::BitXor => "bitXor",
        BinOp::Shl => "shl",
        BinOp::ShlUnchecked => "shlUnchecked",
        BinOp::Shr => "shr",
        BinOp::ShrUnchecked => "shrUnchecked",
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::AddUnchecked => "addUnchecked",
        BinOp::SubUnchecked => "subUnchecked",
        BinOp::MulUnchecked => "mulUnchecked",
        BinOp::Div => "div",
        BinOp::Rem => "rem",
        BinOp::AddWithOverflow => "addWithOverflow",
        BinOp::SubWithOverflow => "subWithOverflow",
        BinOp::MulWithOverflow => "mulWithOverflow",
        BinOp::Eq => "eq",
        BinOp::Ne => "ne",
        BinOp::Lt => "lt",
        BinOp::Le => "le",
        BinOp::Gt => "gt",
        BinOp::Ge => "ge",
        BinOp::Cmp => "cmp",
        BinOp::Offset => "offset",
        #[allow(unreachable_patterns)]
        other => {
            return Err(format!("unsupported BinOp `{other:?}` in family Lean emission"));
        }
    })
}

fn bool_lit(b: bool) -> &'static str {
    if b { "true" } else { "false" }
}

fn render_opt_u32(v: Option<u32>) -> String {
    match v {
        None => "none".to_owned(),
        Some(n) => format!("(some {n})"),
    }
}

const MAX_LIST_CHUNK_LEN: usize = 16;

fn join_balanced_with<T>(
    chunks: &[T],
    empty: &str,
    join_op: &str,
    render_leaf: &impl Fn(&T) -> String,
) -> String {
    match chunks {
        [] => empty.to_owned(),
        [single] => render_leaf(single),
        _ => {
            let mid = chunks.len() / 2;
            let (left, right) = chunks.split_at(mid);
            format!(
                "({join_op} {} {})",
                join_balanced_with(left, empty, join_op, render_leaf),
                join_balanced_with(right, empty, join_op, render_leaf)
            )
        }
    }
}

fn try_join_balanced_with<T>(
    chunks: &[T],
    empty: &str,
    join_op: &str,
    render_leaf: &impl Fn(&T) -> Result<String, String>,
) -> Result<String, String> {
    match chunks {
        [] => Ok(empty.to_owned()),
        [single] => render_leaf(single),
        _ => {
            let mid = chunks.len() / 2;
            let (left, right) = chunks.split_at(mid);
            Ok(format!(
                "({join_op} {} {})",
                try_join_balanced_with(left, empty, join_op, render_leaf)?,
                try_join_balanced_with(right, empty, join_op, render_leaf)?
            ))
        }
    }
}

fn balanced_list<T>(values: &[T], render: impl Fn(&T) -> String) -> String {
    let chunks: Vec<&[T]> = values.chunks(MAX_LIST_CHUNK_LEN).collect();
    join_balanced_with(&chunks, "[]", "_root_.List.append", &|chunk| {
        let items: Vec<String> = chunk.iter().map(&render).collect();
        format!("[{}]", items.join(", "))
    })
}

fn try_balanced_list<T>(
    values: &[T],
    render: impl Fn(&T) -> Result<String, String>,
) -> Result<String, String> {
    let chunks: Vec<&[T]> = values.chunks(MAX_LIST_CHUNK_LEN).collect();
    try_join_balanced_with(&chunks, "[]", "_root_.List.append", &|chunk| {
        let items: Vec<String> = chunk.iter().map(&render).collect::<Result<Vec<_>, _>>()?;
        Ok(format!("[{}]", items.join(", ")))
    })
}

fn escape_lean_string(s: &str) -> String {
    let characters: Vec<char> = s.chars().collect();
    let chunks: Vec<&[char]> = characters.chunks(MAX_LIST_CHUNK_LEN).collect();
    join_balanced_with(
        &chunks,
        "(_root_.String.ofList [])",
        "Trusted.MirAst.stringAppend",
        &|chunk| {
            let chars_list: Vec<String> =
                chunk.iter().map(|ch| format!("(_root_.Char.ofNat {})", u32::from(*ch))).collect();
            format!("(_root_.String.ofList [{}])", chars_list.join(", "))
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn namespace_validation_accepts_valid_dotted_identifiers() {
        for ns in ["TestFamily", "Anneal.Generics.Sample_1", "_Internal.Mod2"] {
            let mut out = String::new();
            emit_lean_prelude(&mut out, ns).expect("valid namespace prelude");
            emit_lean_epilogue(&mut out, ns).expect("valid namespace epilogue");
            assert!(out.contains(&format!("namespace {ns}\n")));
            assert!(out.contains(&format!("end {ns}\n")));
        }
    }

    #[test]
    fn namespace_validation_rejects_injection_and_malformed_names() {
        let bad = [
            "",
            "X\naxiom evil : False\nnamespace Y",
            "X\r\nend",
            "Foo Bar",
            "Foo..Bar",
            ".Foo",
            "Foo.",
            "123Foo",
            "Foo\"bar",
            "Foo;bar",
            "Foo--comment",
            "_",
            "end",
            "namespace",
            "Foo.axiom",
            // Reserved root namespaces (trusted boundary, target artifacts,
            // pure-preflight forbidden roots, and kernel-accelerated roots)
            "Trusted",
            "Trusted.Foo",
            "_root_",
            "_root_.Trusted",
            "_root_.Safe",
            "Safe._root_",
            "_private",
            "_private.Mod",
            "Safe._private.Mod",
            "Expected",
            "Expected.Foo",
            "Captured",
            "Proof",
            "Spec",
            "Specs",
            "SpecPreflight",
            "TrustedBoundary",
            "IncorrectnessCheck",
            "IncorrectnessExpected",
            "Nat",
            "Nat.Foo",
            "String",
            "Init",
            "Std",
            "Lean",
            "Lake",
            "IO",
            "BaseIO",
            "System",
            "BitVec",
            "List",
            "Option",
            // Additional Lean keywords forbidden at any component position
            "unsafe",
            "Foo.unsafe",
            "by",
            "have",
            "show",
            "scoped",
            "local",
            "attribute",
            "notation",
            "macro_rules",
            "elab_rules",
            "initialize",
            "builtin_initialize",
            "Foo.by",
            "Foo.macro_rules",
        ];
        for ns in bad {
            let mut out = String::new();
            assert!(
                emit_lean_prelude(&mut out, ns).is_err(),
                "emit_lean_prelude must reject {ns:?}"
            );
            assert!(out.is_empty(), "failed emit_lean_prelude must not write output for {ns:?}");
            assert!(
                emit_lean_epilogue(&mut out, ns).is_err(),
                "emit_lean_epilogue must reject {ns:?}"
            );
            assert!(out.is_empty(), "failed emit_lean_epilogue must not write output for {ns:?}");
        }
    }

    #[test]
    fn declared_env_comment_escapes_keys_and_values_against_line_injection() {
        use std::collections::BTreeMap;

        use super::super::{hypotheses::HypSpec, ir::FamilySchema};

        let mut declared_env = BTreeMap::new();
        declared_env.insert(
            "BAD\naxiom evil : False\r\nKEY".to_owned(),
            "v1\naxiom evil2 : False".to_owned(),
        );
        let body = FamilyBody {
            schema: FamilySchema {
                def_path: "f".to_owned(),
                declared_env,
                tys: Vec::new(),
                consts: Vec::new(),
                layouts: Vec::new(),
                enum_layouts: Vec::new(),
                callees: Vec::new(),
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
            },
            arg_count: 0,
            is_unsafe: false,
            abi: AbiKind::Rust,
            local_tys: vec![FamilyTy::Concrete(Ty::Unit)],
            blocks: vec![FamilyBlock { statements: Vec::new(), terminator: FamilyTerminator::Ret, cleanup: false }],
            hypotheses: HypSpec::default(),
        };
        let mut out = String::new();
        emit_lean_family(&mut out, "f", &body);
        let first_line = out.lines().next().expect("non-empty Lean output");
        assert!(
            first_line.starts_with("-- declared_env: "),
            "expected declared_env comment on line 1, got: {first_line:?}"
        );
        assert!(
            !out.lines().any(|line| line.trim_start().starts_with("axiom ")),
            "declared_env key/value must never inject a standalone Lean axiom line:\n{out}"
        );
    }

    #[test]
    fn try_emit_lean_family_and_gen_args_match_infallible_wrappers() {
        use std::collections::BTreeMap;

        use super::super::{
            hypotheses::HypSpec,
            ir::{FamilySchema, TyParamSlot},
        };
        use crate::ir::{FloatWidth, IntTy};

        let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
        let body = FamilyBody {
            schema: FamilySchema {
                def_path: "sample".to_owned(),
                declared_env: BTreeMap::new(),
                tys: vec![TyParamSlot { slot: 0, rust_index: 0, name: "T".to_owned() }],
                consts: Vec::new(),
                layouts: Vec::new(),
                enum_layouts: Vec::new(),
                callees: Vec::new(),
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
            },
            arg_count: 1,
            is_unsafe: false,
            abi: AbiKind::Rust,
            local_tys: vec![FamilyTy::Concrete(u32_ty.clone()), FamilyTy::Param(0)],
            blocks: vec![FamilyBlock {
                statements: vec![
                    FamilyStatement::Assign {
                        local: 0,
                        value: FamilyRvalue::Binary {
                            op: BinOp::Add,
                            left: FamilyOperand::Constant {
                                ty: FamilyTy::Concrete(u32_ty.clone()),
                                val: FamilyConst::Concrete(ConstLit::Scalar { bits: 1 }),
                            },
                            right: FamilyOperand::Constant {
                                ty: FamilyTy::Concrete(u32_ty.clone()),
                                val: FamilyConst::Concrete(ConstLit::Scalar { bits: 2 }),
                            },
                        },
                    },
                    FamilyStatement::Assign {
                        local: 0,
                        value: FamilyRvalue::Unary {
                            op: UnOp::Not,
                            operand: FamilyOperand::Copy { local: 0 },
                        },
                    },
                    FamilyStatement::Assign {
                        local: 0,
                        value: FamilyRvalue::Cast {
                            cast_kind: CastKind::IntToInt,
                            operand: FamilyOperand::Copy { local: 0 },
                            ty: FamilyTy::Concrete(u32_ty.clone()),
                        },
                    },
                ],
                terminator: FamilyTerminator::CoreCall {
                    op: FamilyCoreCallOp::MemSizeOf(FamilyTy::Param(0)),
                    args: Vec::new(),
                    dst: FamilyPlace { local: 0, projection: Vec::new() },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            }],
            hypotheses: HypSpec::default(),
        };

        let mut via_try = String::new();
        try_emit_lean_family(&mut via_try, "sample", &body).expect("try_emit_lean_family");
        let mut via_wrap = String::new();
        emit_lean_family(&mut via_wrap, "sample", &body);
        assert_eq!(via_try, via_wrap);
        assert!(via_try.contains("Trusted.MirAst.BinOp.add"));
        assert!(via_try.contains("Trusted.MirAst.UnOp.not"));
        assert!(via_try.contains("Trusted.MirAst.CastKind.intToInt"));

        let gen_args = FamilyGenArgs {
            tys: vec![
                u32_ty,
                Ty::Float { width: FloatWidth::F64 },
                Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Bool) },
            ],
            consts: Vec::new(),
            layouts: Vec::new(),
            enum_layouts: Vec::new(),
            callees: Vec::new(),
            inst_name: "rust-path-v1::sample::<u32>".to_owned(),
        };
        let mut ga_try = String::new();
        try_emit_lean_gen_args(&mut ga_try, "sample_u32", &gen_args)
            .expect("try_emit_lean_gen_args");
        let mut ga_wrap = String::new();
        emit_lean_gen_args(&mut ga_wrap, "sample_u32", &gen_args);
        assert_eq!(ga_try, ga_wrap);
        assert!(ga_try.contains("Trusted.MirAst.MirTy.float Trusted.MirAst.FloatWidth.f64"));
    }

    #[test]
    fn emit_widened_core_call_ops_and_const_skel_assertion() {
        use std::collections::BTreeMap;

        use super::super::{
            hypotheses::{
                ConstAssertionHyp, FamilySkelBinOp, FamilySkelBlock, FamilySkelExpr, FamilySkelFn,
                FamilySkelOperand, FamilySkelPlace, FamilySkelProgram, FamilySkelStmt,
                FamilySkelTerm, FamilySkelVal, HypSpec,
            },
            ir::{FamilySchema, TyParamSlot},
        };

        let ops = [
            FamilyCoreCallOp::PtrCast { mutability: Mutability::Shared },
            FamilyCoreCallOp::PtrIsNull {
                mutability: Mutability::Mut,
                pointee: FamilyTy::Param(0),
            },
            FamilyCoreCallOp::PtrIsAligned {
                mutability: Mutability::Shared,
                pointee: FamilyTy::Param(0),
            },
            FamilyCoreCallOp::PtrReadUnaligned {
                mutability: Mutability::Shared,
                ty: FamilyTy::Param(0),
            },
            FamilyCoreCallOp::PtrWriteUnaligned { ty: FamilyTy::Param(0) },
            FamilyCoreCallOp::PtrCopyNonoverlapping {
                src_mutability: Mutability::Shared,
                elem: FamilyTy::Param(0),
            },
            FamilyCoreCallOp::PtrCopyFromNonoverlapping { elem: FamilyTy::Param(0) },
            FamilyCoreCallOp::MemZeroed(FamilyTy::Param(0)),
            FamilyCoreCallOp::MemSizeOfVal(FamilyTy::Param(0)),
            FamilyCoreCallOp::NonNullNewUnchecked(FamilyTy::Param(0)),
            FamilyCoreCallOp::SliceSplitAt {
                mutability: Mutability::Mut,
                elem: FamilyTy::Param(0),
            },
        ];
        let rendered: Vec<String> =
            ops.iter().map(|op| render_core_call_op(op).expect("render core op")).collect();
        for expected in [
            "Trusted.MirAst.CoreCallOp.ptrCast Trusted.MirAst.Mutability.shared",
            "Trusted.MirAst.CoreCallOp.ptrIsNull Trusted.MirAst.Mutability.mut",
            "Trusted.MirAst.CoreCallOp.ptrIsAligned Trusted.MirAst.Mutability.shared",
            "Trusted.MirAst.CoreCallOp.ptrReadUnaligned Trusted.MirAst.Mutability.shared",
            "Trusted.MirAst.CoreCallOp.ptrWriteUnaligned",
            "Trusted.MirAst.CoreCallOp.ptrCopyNonoverlapping Trusted.MirAst.Mutability.shared",
            "Trusted.MirAst.CoreCallOp.ptrCopyFromNonoverlapping",
            "Trusted.MirAst.CoreCallOp.memZeroed",
            "Trusted.MirAst.CoreCallOp.memSizeOfVal",
            "Trusted.MirAst.CoreCallOp.nonNullNewUnchecked",
            "Trusted.MirAst.CoreCallOp.sliceSplitAt Trusted.MirAst.Mutability.mut",
        ] {
            assert!(
                rendered.iter().any(|s| s.contains(expected)),
                "missing `{expected}` in {rendered:?}"
            );
        }

        let body = FamilyBody {
            schema: FamilySchema {
                def_path: "const_assert_sample".to_owned(),
                declared_env: BTreeMap::new(),
                tys: vec![TyParamSlot { slot: 0, rust_index: 0, name: "T".to_owned() }],
                consts: Vec::new(),
                layouts: Vec::new(),
                enum_layouts: Vec::new(),
                callees: Vec::new(),
                dropped_tys: Vec::new(),
                size_of_tys: vec![FamilyTy::Param(0)],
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
            },
            arg_count: 0,
            is_unsafe: false,
            abi: AbiKind::Rust,
            local_tys: vec![FamilyTy::Concrete(Ty::Unit)],
            blocks: vec![FamilyBlock { statements: Vec::new(), terminator: FamilyTerminator::Ret, cleanup: false }],
            hypotheses: HypSpec {
                const_assertions: vec![ConstAssertionHyp {
                    def_path: "const_assert_sample::{constant#0}".to_owned(),
                    fuel: 16,
                    program: FamilySkelProgram {
                        ptr_bits: 64,
                        fns: vec![FamilySkelFn {
                            arg_count: 0,
                            local_count: 3,
                            blocks: vec![
                                FamilySkelBlock {
                                    stmts: vec![
                                        FamilySkelStmt::Assign {
                                            dst_local: 1,
                                            expr: FamilySkelExpr::SizeOf(FamilyTy::Param(0)),
                                        },
                                        FamilySkelStmt::Assign {
                                            dst_local: 2,
                                            expr: FamilySkelExpr::BinOp {
                                                op: FamilySkelBinOp::Gt,
                                                lhs: FamilySkelOperand::Place(FamilySkelPlace {
                                                    local_id: 1,
                                                    projs: Vec::new(),
                                                }),
                                                rhs: FamilySkelOperand::ConstVal(
                                                    FamilySkelVal::IntVal {
                                                        width: IntWidth::Isize,
                                                        signed: false,
                                                        val: FamilyConstVal::Unsigned(0),
                                                    },
                                                ),
                                            },
                                        },
                                    ],
                                    term: FamilySkelTerm::SwitchInt {
                                        discr: FamilySkelOperand::Place(FamilySkelPlace {
                                            local_id: 2,
                                            projs: Vec::new(),
                                        }),
                                        branches: vec![(FamilyConstVal::Unsigned(0), 2)],
                                        otherwise: 1,
                                    },
                                },
                                FamilySkelBlock {
                                    stmts: vec![FamilySkelStmt::Assign {
                                        dst_local: 0,
                                        expr: FamilySkelExpr::Use(FamilySkelOperand::ConstVal(
                                            FamilySkelVal::Unit,
                                        )),
                                    }],
                                    term: FamilySkelTerm::Return,
                                },
                                FamilySkelBlock {
                                    stmts: Vec::new(),
                                    term: FamilySkelTerm::PanicFail,
                                },
                            ],
                        }],
                        entry_fn: 0,
                    },
                }],
                ..HypSpec::default()
            },
        };

        let mut out = String::new();
        emit_lean_prelude(&mut out, "TestConstSkelEmit").expect("prelude");
        try_emit_lean_family(&mut out, "const_assert_sample", &body).expect("emit");
        assert!(out.contains("public import Trusted.MirSemantics.Generics.ConstSkel"));
        assert!(out.contains("Anneal.Generics.ConstSkel.ConstOk 16"));
        assert!(out.contains("Anneal.Generics.ConstSkel.SkelExpr.sizeOf"));
    }
}
