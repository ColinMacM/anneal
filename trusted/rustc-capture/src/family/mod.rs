// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Generic body-family MIR lowering, `predicates_of` hypothesis
//! classification, Lean family emission, and instance-argument parity.
//!
//! Family emission outputs (`bodyOf_<slug>`, `hyp_<slug>`, `genArgs_<slug>`)
//! reference 0-TCB `Anneal.Generics.*` definitions and are strictly non-trusted
//! theory-side inputs only; they are never admitted as trusted claim
//! components or placed directly into trusted `Trusted.MirAst.Program` bodies.
//!
//! Aligns `Runtime(PostCleanup)` MIR lowering, `Generics`, and `predicates_of`
//! extraction with pinned `rustc` (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L211-L216
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L112-L121
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L416-L423

mod const_skel;
pub mod hypotheses;
pub mod ir;
pub mod lean_emit;
pub mod lower;
pub mod parity;

pub use hypotheses::{
    BuiltinHyp, ClassifiedPredicate, ConstAssertionHyp, ConstBoundHyp, FamilySkelBinOp,
    FamilySkelBlock, FamilySkelExpr, FamilySkelFn, FamilySkelOperand, FamilySkelPlace,
    FamilySkelProgram, FamilySkelProj, FamilySkelStmt, FamilySkelTerm, FamilySkelUnOp,
    FamilySkelVal, HypClass, HypSpec, PredicateDisposition,
};
pub use ir::{
    CalleeSlot, CalleeSlotKind, ConstParamKind, ConstParamSlot, EnumLayoutSlot, FamilyArrayLen,
    FamilyBlock, FamilyBody, FamilyCallVia, FamilyConst, FamilyConstVal, FamilyCoreCallOp,
    FamilyEnumKind, FamilyFnTraitKind,
    FamilyEnumLayoutVal, FamilyGenArgs, FamilyGenericArg, FamilyOperand, FamilyPlace,
    FamilyPlaceElem, FamilyRvalue, FamilySchema, FamilyStatement, FamilyStructLayoutVal,
    FamilyTerminator, FamilyTy, LayoutSlot, LayoutSlotTarget, StructReprKind, TyParamSlot,
};
pub use lean_emit::{
    emit_lean_epilogue, emit_lean_family, emit_lean_gen_args, emit_lean_prelude,
    topo_sort_families, try_emit_lean_families_ordered, try_emit_lean_family,
    try_emit_lean_gen_args, validate_lean_namespace,
};
pub use lower::{extract_closed_gen_args, lower_family};
pub use parity::{
    check_parity, check_unique_inst_names, compare_normalized_bodies, extract_concrete_body,
};

pub use crate::ir::{ConstLit, IntTy, IntWidth, Ty, UnwindAction};

/// Install CTFE query overrides and `hooks.const_caller_location` on a
/// `rustc_interface::Config` session by setting `config.override_queries` to
/// `Some(anneal_rustc_capture::family::override_session_queries)`.
///
/// Direct `TyCtxt` callers of [`lower_family`], [`extract_closed_gen_args`],
/// and [`extract_concrete_body`] MUST either install this hook (for sessions
/// with no declared compile-time environment variables) or call
/// [`configure_session`] (for sessions with explicitly declared compile-time
/// environment bindings); those entry points fail closed if the hooks are
/// absent, belong to a different session, or observe raw `--env-set` /
/// undeclared `logical_env` entries.
pub fn override_session_queries(
    sess: &rustc_session::Session,
    providers: &mut rustc_middle::util::Providers,
) {
    crate::ctfe::install_session_query_overrides(sess, providers);
}

fn override_session_queries_with_declared_env(
    sess: &rustc_session::Session,
    providers: &mut rustc_middle::util::Providers,
) {
    crate::ctfe::install_session_query_overrides_with_declared_env(sess, providers);
}

/// Configure a `rustc_interface::interface::Config` session for generic family
/// capture with explicitly declared compile-time environment bindings
/// (`declared_env`), matching `capture::driver::run`'s `--env` admission
/// contract.
///
/// Rejects any pre-existing raw `--env-set` entries already present in
/// `config.opts.logical_env`, validates each declared `(key, value)` binding,
/// populates `config.opts.logical_env` exclusively from `declared_env`, binds
/// `declared_env` to the session's CTFE query override, and installs
/// `config.override_queries`.
pub fn configure_session(
    config: &mut rustc_interface::interface::Config,
    declared_env: &std::collections::BTreeMap<String, String>,
) -> Result<(), String> {
    if !config.opts.logical_env.is_empty() {
        return Err("raw compiler --env-set flags are forbidden during capture".into());
    }
    for (key, value) in declared_env {
        if key.is_empty() || key.contains('=') || key.chars().any(char::is_control) {
            return Err(format!("invalid declared environment variable name {key:?}"));
        }
        if value.contains('\0') {
            return Err("declared environment binding must not contain NUL bytes".into());
        }
    }
    if declared_env.is_empty() {
        crate::ctfe::clear_staged_session_declared_env();
        config.override_queries = Some(override_session_queries);
        return Ok(());
    }
    for (key, value) in declared_env {
        config.opts.logical_env.insert(key.clone(), value.clone());
    }
    crate::ctfe::stage_session_declared_env(declared_env.clone());
    config.override_queries = Some(override_session_queries_with_declared_env);
    Ok(())
}
