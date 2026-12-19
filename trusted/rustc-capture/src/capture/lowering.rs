// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    path::{Path, PathBuf},
};

use rustc_abi::ExternAbi;
use rustc_hir as hir;
use rustc_hir::{LangItem, def::DefKind};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv, VtblEntry};
use rustc_span::{
    FileName,
    def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId},
};
use rustc_target::spec::PanicStrategy as RustcPanicStrategy;

use super::{
    driver::{
        Callbacks, CaptureArtifacts, FeaturePolicy, OBSERVED_HOOK, check_allowed_features,
        check_current_inputs, check_env_depinfo, check_extern_capabilities,
        check_no_ambient_builtin_macros, check_no_cfg_miri, check_no_custom_allocator,
        check_stdlib_capability, manifest_source_files, validate_allow_features_option,
        verified_profile_config, verify_session_sysroot, verify_sysroot_only_crates,
    },
    scope::{
        CallableCollisionIndex, ExclusionIndex, MAX_CALLED_INSTANCES, MAX_INSTANTIATION_DEPTH,
        StubIndex, build_exclusion_index, build_stub_index, callable,
        check_admitted_nominal_collisions, check_stub_hir_attrs, required, whole_crate_item,
    },
};
use crate::{DeclaredExtern, Failure, ctfe, extract, identity, ir, mono, tripwires};

pub(super) struct CrateAdmissionConfig<'a> {
    pub(super) expected_overflow_checks: bool,
    pub(super) verified_sysroot: &'a Path,
    pub(super) verified_sysroot_id: identity::DevIno,
    pub(super) target: &'a str,
    pub(super) requested_crate_type: ir::CrateType,
    pub(super) requested_panic: ir::PanicStrategy,
    pub(super) stdlib_crate: Option<ir::StdlibCrate>,
    pub(super) scope: Option<&'a ir::Scope>,
    pub(super) declared_externs: &'a BTreeMap<String, DeclaredExtern>,
    pub(super) feature_policy: FeaturePolicy<'a>,
}

pub(super) struct AdmittedCrate {
    pub(super) profile: super::driver::CheckedProfileConfig,
    pub(super) sysroot: PathBuf,
    pub(super) has_local_panic_handler: bool,
    pub(super) observed_features: super::driver::ObservedFeatures,
    pub(super) extern_cnums: BTreeSet<CrateNum>,
}

/// Run the crate-level admission guards shared by concrete capture and generic
/// family capture before inspecting or lowering any MIR body.
pub(super) fn verify_crate_admission(
    tcx: TyCtxt<'_>,
    cfg: &CrateAdmissionConfig<'_>,
) -> Result<AdmittedCrate, Failure> {
    // `has_errors` "excludes delayed bugs". `run_compiler` flushes those after
    // the callbacks return and panics if any exist without an emitted error;
    // `catch_fatal_errors` resumes that non-fatal unwind, so `run_capture`
    // reports a failed capture.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_errors/src/lib.rs#L723-L726
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_interface/src/interface.rs#L511-L515
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_errors/src/lib.rs#L1477-L1478
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/fatal_error.rs#L33-L41
    if tcx.dcx().has_errors().is_some() {
        return Err(Failure::compiler("compiler diagnostics prohibit capture"));
    }
    let profile = verified_profile_config(tcx, cfg.expected_overflow_checks)?;
    let sysroot = verify_session_sysroot(
        tcx.sess.opts.sysroot.path(),
        cfg.verified_sysroot,
        cfg.verified_sysroot_id,
    )?;
    let session_panic = tcx.sess.panic_strategy();
    let panic_matches = match cfg.requested_panic {
        ir::PanicStrategy::Unwind => session_panic == RustcPanicStrategy::Unwind,
        ir::PanicStrategy::Abort => session_panic == RustcPanicStrategy::Abort,
    };
    if !panic_matches {
        return Err(Failure::unsupported(format!(
            "session panic strategy {session_panic:?} disagreed with configured strategy `{}`",
            cfg.requested_panic.as_str()
        )));
    }
    let extern_cnums = verify_sysroot_only_crates(
        tcx,
        cfg.verified_sysroot,
        cfg.target,
        cfg.requested_crate_type,
        cfg.declared_externs,
    )?;
    validate_allow_features_option(&tcx.sess.opts, cfg.feature_policy).map_err(Failure::tool)?;
    check_no_cfg_miri(tcx.sess.config.iter().map(|(name, _)| name.as_str()))
        .map_err(Failure::unsupported)?;
    if let Some(stdlib_crate) = cfg.stdlib_crate {
        let scope = cfg.scope.ok_or_else(|| {
            Failure::unsupported("--stdlib-crate requires an explicit capture scope")
        })?;
        check_stdlib_capability(tcx, stdlib_crate, cfg.requested_crate_type, scope)?;
    }
    // "Defined lang items can come from the current crate or its dependencies."
    // Admit crate-local `#[panic_handler]` (`LangItem::PanicImpl`) only in
    // `SelectedUnit` scope on binary crates (`CrateType::Executable`); every
    // other crate-local lang item (and any `PanicImpl` in `Scope::Crate` or
    // `CrateType::Lib`) stays refused unless the `--stdlib-crate` capability
    // has passed `check_stdlib_capability` above.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L24-L67
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L289
    let allow_local_panic = cfg.requested_crate_type == ir::CrateType::Bin
        && matches!(cfg.scope, Some(ir::Scope::SelectedUnit { .. }));
    if cfg.stdlib_crate.is_none()
        && let Some((lang_item, _)) = tcx.lang_items().iter().find(|(lang_item, def)| {
            def.is_local() && !(allow_local_panic && matches!(lang_item, LangItem::PanicImpl))
        })
    {
        return Err(Failure::unsupported(format!(
            "crate-local language item {lang_item:?} is unsupported"
        )));
    }
    let has_local_panic_handler = tcx
        .lang_items()
        .iter()
        .any(|(lang_item, def)| def.is_local() && matches!(lang_item, LangItem::PanicImpl));
    check_no_custom_allocator(tcx, cfg.stdlib_crate)?;
    // RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
    // Enforce the closed positive `#![feature(...)]` allowlist over
    // `tcx.features()` (both language and library features, including
    // `ACCEPTED_LANG_FEATURES` that `-Zallow-features` skips). Normal crates
    // admit only operator-allowed unstable features outside the hard-ban floor
    // (plus already-stabilized language features); `--stdlib-crate core`
    // admits only its version-pinned set (excluding `ergonomic_clones`, where
    // post-capture `optimize_use_clone` in `rustc_codegen_ssa` can diverge from
    // captured MIR, `rustc_private`, and `custom_mir`). Enforcing this at crate
    // level guarantees bodyless `--scope=crate` captures fail closed before
    // per-body extraction.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L217-L224
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L350-L407
    let observed_features =
        check_allowed_features(tcx, cfg.feature_policy).map_err(Failure::unsupported)?;
    Ok(AdmittedCrate { profile, sysroot, has_local_panic_handler, observed_features, extern_cnums })
}

/// Validated crate-level facts returned by [`verify_session_crate_admission`]
/// so direct library callers (`lower_family`, `extract_closed_gen_args`,
/// `parity::extract_concrete_body`) can also run per-body Phase-0 tripwires.
pub(crate) struct SessionCrateAdmission {
    pub(crate) crate_name: String,
    pub(crate) crate_type: ir::CrateType,
    pub(crate) panic: ir::PanicStrategy,
    pub(crate) overflow_checks: bool,
    pub(crate) observed_unstable_features: Vec<String>,
    pub(crate) declared_env: BTreeMap<String, String>,
}

impl SessionCrateAdmission {
    pub(crate) fn as_crate_facts(&self) -> tripwires::CrateFacts<'_> {
        tripwires::CrateFacts {
            crate_name: &self.crate_name,
            crate_type: self.crate_type,
            panic: self.panic,
            overflow_checks: self.overflow_checks,
            observed_unstable_features: &self.observed_unstable_features,
            declared_env: &self.declared_env,
        }
    }
}

/// Validate crate-level admission guards directly from an active `TyCtxt`
/// session for direct public entry points (generic family capture and parity
/// extraction) that run outside the concrete CLI driver.
///
/// Enforces concrete `capture::run` admission parity with zero process-wide
/// sysroot caching and zero self-agreement against unvalidated session flags:
/// - compiler errors, `--extern`/`-L` bans, explicit `--sysroot`, fresh
///   `identity::verify_compiler`, and `verify_session_sysroot`;
/// - explicit single admitted `--crate-type` (`lib`/`rlib` or `bin`) agreeing
///   with `tcx.crate_types()`;
/// - explicit panic strategy (`unwind` or `abort` only —
///   `-Cpanic=immediate-abort` is refused);
/// - `-Coverflow-checks=no` (`expected_overflow_checks = false`, matching
///   `Trusted.MirSemantics.evalTerminatorV2`'s `overflowChecks := false`),
///   `-Copt-level=0`, `-Cdebug-assertions=no`, `-Zmir-preserve-ub`,
///   `-Zmir-opt-level=0`, `-Zallow-features=`, non-incremental compilation
///   (`opts.incremental.is_none()`), fixed MIR-pass and UB-check flags (no
///   `-Zmir-enable-passes`, `-Zinline-mir`, `-Zunsound-mir-opts`, or
///   `-Zub-checks=yes` / `tcx.sess.ub_checks()`), and banned raw `--env-set`
///   (`opts.logical_env` must equal the explicitly configured
///   `session_declared_env`, empty by default);
/// - `verify_sysroot_only_crates`, `check_no_cfg_miri`, crate-local lang-item
///   and custom-allocator checks, and `check_allowed_features`;
/// - Phase-0 crate tripwires (`tripwires::check_crate`), ambient built-in macro
///   checks (`check_no_ambient_builtin_macros`), and full CTFE hook checks +
///   post-analysis audit (`ctfe::verify_session_hooks_installed`,
///   `ctfe::audit_after_analysis`, and `ctfe::check_current_violations`).
pub(crate) fn verify_session_crate_admission(
    tcx: TyCtxt<'_>,
) -> Result<SessionCrateAdmission, String> {
    if tcx.dcx().has_errors().is_some() {
        return Err("compiler diagnostics prohibit capture".into());
    }
    let opts = &tcx.sess.opts;
    if opts.externs.iter().next().is_some() {
        return Err("external crate flags (--extern) are forbidden during capture".into());
    }
    if !opts.search_paths.is_empty() {
        return Err("library search path flags (-L) are forbidden during capture".into());
    }
    let raw_sysroot = opts
        .sysroot
        .explicit
        .as_deref()
        .ok_or_else(|| "explicit --sysroot is required during capture".to_owned())?;
    let target = match &opts.target_triple {
        rustc_target::spec::TargetTuple::TargetTuple(t) if t == "x86_64-unknown-linux-gnu" => {
            t.as_str()
        }
        other => {
            return Err(format!("unsupported target `{other:?}` during capture"));
        }
    };
    let verified_sysroot =
        identity::normalize_logical_sysroot(raw_sysroot).map_err(|err| format!("{err:?}"))?;
    let requested_crate_type = match opts.crate_types.as_slice() {
        [rustc_session::config::CrateType::Rlib] => ir::CrateType::Lib,
        [rustc_session::config::CrateType::Executable] => ir::CrateType::Bin,
        other => {
            return Err(format!(
                "explicit --crate-type=lib or --crate-type=bin is required during capture \
                 (got {other:?})"
            ));
        }
    };
    if tcx.crate_types() != opts.crate_types.as_slice() {
        return Err(format!(
            "effective crate types {:?} disagreed with configured --crate-type {:?}",
            tcx.crate_types(),
            opts.crate_types
        ));
    }
    let session_panic = tcx.sess.panic_strategy();
    let requested_panic = match (opts.cg.panic, session_panic) {
        (Some(RustcPanicStrategy::Abort), RustcPanicStrategy::Abort) => ir::PanicStrategy::Abort,
        (None | Some(RustcPanicStrategy::Unwind), RustcPanicStrategy::Unwind) => {
            ir::PanicStrategy::Unwind
        }
        (opt_panic, sess_panic) => {
            return Err(format!(
                "unsupported panic strategy during capture \
                 (cg.panic={opt_panic:?}, session={sess_panic:?}): \
                 only `unwind` and `abort` are admitted"
            ));
        }
    };
    ctfe::verify_session_hooks_installed(tcx).map_err(|err| format!("{err:?}"))?;
    identity::reject_ambient_loader_env().map_err(|err| format!("{err:?}"))?;
    // Authenticate the compiler and mapped driver once per verified `TyCtxt`
    // session (matching `capture::run`'s per-session cadence). `CTFE_STATE` is
    // wiped on every `override_session_queries` call, so this never crosses
    // sessions, and `verify_crate_admission` still re-verifies sysroot inode
    // identity on every entry.
    let verified_sysroot_id =
        match ctfe::session_verified_sysroot_id(tcx, &verified_sysroot, target) {
            Some(id) => id,
            None => {
                let verified_compiler = identity::verify_compiler(&verified_sysroot, target)
                    .map_err(|err| format!("{err:?}"))?;
                ctfe::record_session_verified_sysroot(
                    tcx,
                    verified_sysroot.clone(),
                    target.to_owned(),
                    verified_compiler.sysroot_id,
                );
                verified_compiler.sysroot_id
            }
        };
    // Family capture emits `Trusted.MirAst.Body` without an `overflowChecks`
    // flag (matching `CallsTermV2.lean`'s `overflowChecks := false` default),
    // so `-Coverflow-checks=yes` must fail closed rather than self-agreeing.
    let admitted = verify_crate_admission(
        tcx,
        &CrateAdmissionConfig {
            expected_overflow_checks: false,
            verified_sysroot: &verified_sysroot,
            verified_sysroot_id,
            target,
            requested_crate_type,
            requested_panic,
            stdlib_crate: None,
            scope: None,
            declared_externs: &BTreeMap::new(),
            feature_policy: FeaturePolicy::Normal(&[]),
        },
    )
    .map_err(|err| format!("{err:?}"))?;
    let declared_env = ctfe::session_declared_env(tcx).map_err(|err| format!("{err:?}"))?;
    if opts.logical_env.len() != declared_env.len()
        || !declared_env.iter().all(|(k, v)| opts.logical_env.get(k) == Some(v))
    {
        return Err(if declared_env.is_empty() {
            "raw compiler --env-set flags are forbidden during capture".into()
        } else {
            "compiler logical_env disagreed with explicitly declared session environment bindings"
                .into()
        });
    }
    let admission = SessionCrateAdmission {
        crate_name: tcx.crate_name(LOCAL_CRATE).to_string(),
        crate_type: requested_crate_type,
        panic: requested_panic,
        overflow_checks: admitted.profile.overflow_checks,
        observed_unstable_features: admitted.observed_features.tripwire_unstable,
        declared_env,
    };
    let crate_facts = admission.as_crate_facts();
    if let Err(reason) = tripwires::check_crate(&crate_facts) {
        return Err(reason);
    }
    if !tcx.native_libraries(LOCAL_CRATE).is_empty() {
        return Err("crate-local native libraries are unsupported".into());
    }
    {
        let env_depinfo = tcx.sess.env_depinfo.borrow();
        check_env_depinfo(
            &admission.declared_env,
            env_depinfo
                .iter()
                .map(|(var, value)| (var.as_str(), value.as_ref().map(rustc_span::Symbol::as_str))),
        )
        .map_err(|err| format!("{err:?}"))?;
    }
    check_no_ambient_builtin_macros(tcx).map_err(|err| format!("{err:?}"))?;
    ctfe::audit_after_analysis(tcx, None);
    ctfe::check_current_violations(None).map_err(|err| format!("{err:?}"))?;
    Ok(admission)
}

/// Re-run the post-extraction CTFE closure and violation check on a direct
/// `TyCtxt` session after MIR/constant extraction has queued any
/// `selected_const_roots` via `ctfe::eval_mir_const_audited`.
pub(crate) fn finalize_session_ctfe_audit(tcx: TyCtxt<'_>) -> Result<(), String> {
    if tcx.dcx().has_errors().is_some() {
        return Err("compiler diagnostics prohibit capture".into());
    }
    ctfe::verify_session_hooks_installed(tcx).map_err(|err| format!("{err:?}"))?;
    ctfe::audit_after_analysis(tcx, None);
    ctfe::finalize_and_check(None).map_err(|err| format!("{err:?}"))?;
    if tcx.dcx().has_errors().is_some() {
        return Err("compiler diagnostics prohibit capture".into());
    }
    Ok(())
}

pub(super) fn collect<'tcx>(tcx: TyCtxt<'tcx>, ctx: &Callbacks<'_>) -> Result<CaptureArtifacts, Failure> {
    let Callbacks {
        args, declared_env, declared_externs, verified_sysroot, verified_compiler, ..
    } = *ctx;
    let (scope, reads) = (ctx.scope, &ctx.reads);
    let requested_crate_type: ir::CrateType = args.crate_type.into();
    let requested_panic: ir::PanicStrategy = args.panic.into();
    let stdlib_crate = args.stdlib_crate.map(ir::StdlibCrate::from);
    let feature_policy = FeaturePolicy::of(args);
    let AdmittedCrate {
        profile,
        sysroot,
        has_local_panic_handler,
        observed_features,
        extern_cnums,
    } = verify_crate_admission(
        tcx,
        &CrateAdmissionConfig {
            expected_overflow_checks: args.overflow_checks,
            verified_sysroot,
            verified_sysroot_id: verified_compiler.sysroot_id,
            target: &args.target,
            requested_crate_type,
            requested_panic,
            stdlib_crate,
            scope: Some(scope),
            declared_externs,
            feature_policy,
        },
    )?;
    let crate_facts = tripwires::CrateFacts {
        crate_name: &args.crate_name,
        crate_type: requested_crate_type,
        panic: requested_panic,
        overflow_checks: profile.overflow_checks,
        observed_unstable_features: &observed_features.tripwire_unstable,
        declared_env,
    };
    if let Err(reason) = tripwires::check_crate(&crate_facts) {
        return Err(Failure::unsupported(reason));
    }
    check_no_ambient_builtin_macros(tcx)?;
    if stdlib_crate.is_none() {
        ctfe::audit_after_analysis(tcx, None);
        ctfe::check_current_violations(None)?;
    }

    // `iter_local_def_id` finishes analysis and visits all definitions,
    // including definitions created during enumeration: "Recompute the number
    // of definitions each time, because our caller may be creating new ones."
    // `hir_body_owners` independently identifies bodies, including uncalled and
    // unsupported ones. Neither list comes from walking successfully translated
    // selected bodies.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/context.rs#L1353-L1371
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/hir/map.rs
    let aliasing_mode = if args.experimental_tree_borrows {
        ir::AliasingMode::TreeBorrowsV3
    } else if args.concurrent {
        ir::AliasingMode::ConcurrentV2
    } else {
        ir::AliasingMode::NoAliasingV2
    };
    let exclusion_index = match scope {
        ir::Scope::Crate { excluded_traits } => build_exclusion_index(tcx, excluded_traits)?,
        ir::Scope::SelectedUnit { .. } => ExclusionIndex::default(),
    };
    let body_owners: BTreeSet<_> =
        tcx.hir_body_owners().map(|def| def.local_def_index.as_u32()).collect();
    let cli_stubs = args.resolved_assume_stubs()?;
    let stub_index = build_stub_index(tcx, &body_owners, &cli_stubs, &exclusion_index)?;
    let mut found = BTreeSet::new();
    let mut census = Vec::new();
    let mut selected_defs = Vec::new();
    // Whole-crate closure obligations: captured as non-root bodies, so each
    // one is extracted and audited even if no captured body calls it.
    let mut closure_defs = Vec::new();
    let mut unsupported = Vec::new();
    // `extract::ty` admits only crate-local enums and keys each one by
    // `extract::enum_id`, so every emitted `EnumTy.id` belongs to a definition
    // visited here. Record all local enum definitions by key, then after
    // admission refuse any emitted (or whole-crate-admitted) key shared by two
    // local definitions. That preserves global uniqueness for every key that
    // enters `ir::Program` without letting unreferenced colliding enums (such
    // as macro-expanded `const _: () = { enum ... }` blocks) abort unrelated
    // selected-unit captures.
    // Struct keys from `extract::struct_id` follow the same discipline.
    let mut enum_ids: BTreeMap<u32, Vec<LocalDefId>> = BTreeMap::new();
    let mut admitted_enum_ids = BTreeSet::new();
    let mut struct_ids: BTreeMap<u32, Vec<LocalDefId>> = BTreeMap::new();
    let mut admitted_struct_ids = BTreeSet::new();
    // FIXME: Interim band-aid tracking canonical, untrimmed visible,
    // alpha-normalized, and trait-impl paths across all local callables so
    // shadowed or ambiguous paths fail closed until capture migrates to
    // crate-qualified structural `DefId` identities.
    let mut collisions = CallableCollisionIndex::default();
    let mut inst_paths: BTreeSet<&str> = BTreeSet::new();
    if let ir::Scope::SelectedUnit { roots, instantiations } = scope {
        for root in roots {
            if let Some(ext) = extract::shadowed_external_crate_prefix(tcx, root) {
                return Err(Failure::unsupported(format!(
                    "selected root `{root}` is ambiguous: leading segment `{ext}` names an \
                     external crate"
                )));
            }
            collisions.mark_selector_checked(root);
        }
        for inst in instantiations {
            inst_paths.insert(inst.path.as_str());
        }
    }
    // FIXME: Interim band-aid keeping `DefKind::TyParam` / `ConstParam` and
    // sibling `AssocFn` census owner paths synchronized with any explicit
    // untrimmed visible re-export selector (via `--select`, `--assume-stub`,
    // or `--instantiate`) so downstream receipt validation never loses generic-
    // owner tracking until capture migrates to structural `DefId` identities.
    let mut visible_param_owners: HashSet<LocalDefId> = HashSet::new();
    let mut canon_param_owners: HashSet<LocalDefId> = HashSet::new();
    for def in tcx.iter_local_def_id() {
        let kind = tcx.def_kind(def);
        if !callable(kind) {
            continue;
        }
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        if visible == canon {
            continue;
        }
        let stub_cli = stub_index.explicit_cli_path(def);
        let (uses_visible, uses_canon) = match scope {
            ir::Scope::Crate { .. } => {
                (stub_cli == Some(visible.as_str()), stub_cli == Some(canon.as_str()))
            }
            ir::Scope::SelectedUnit { roots, .. } => {
                let vis = roots.contains(&visible)
                    || stub_cli == Some(visible.as_str())
                    || inst_paths.contains(visible.as_str());
                let can = roots.contains(&canon)
                    || stub_cli == Some(canon.as_str())
                    || inst_paths.contains(canon.as_str());
                (vis, can)
            }
        };
        if uses_visible && uses_canon {
            // Defer to the main loop's per-definition duplicate/conflict
            // diagnostic (`duplicate root selector`, etc.).
            continue;
        }
        if uses_visible {
            visible_param_owners.insert(def);
            if let Some(parent) = tcx.opt_local_parent(def)
                && matches!(tcx.def_kind(parent), DefKind::Impl { .. } | DefKind::Trait)
            {
                visible_param_owners.insert(parent);
            }
        }
        if uses_canon {
            canon_param_owners.insert(def);
            if let Some(parent) = tcx.opt_local_parent(def)
                && matches!(tcx.def_kind(parent), DefKind::Impl { .. } | DefKind::Trait)
            {
                canon_param_owners.insert(parent);
            }
        }
    }
    for owner in tcx.iter_local_def_id() {
        if visible_param_owners.contains(&owner)
            && canon_param_owners.contains(&owner)
            && matches!(tcx.def_kind(owner), DefKind::Impl { .. } | DefKind::Trait)
        {
            return Err(Failure::unsupported(format!(
                "conflicting canonical and visible selectors on the same owner `{}`",
                extract::canonical_def_path(tcx, owner)
            )));
        }
    }
    for def in tcx.iter_local_def_id() {
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        let kind = tcx.def_kind(def);
        if kind == (DefKind::Impl { of_trait: true }) {
            collisions.record_trait_impl(tcx, def);
        }
        if callable(kind) {
            collisions.record_def_with_paths(tcx, def, &canon, &visible);
        }
        let enum_key = if matches!(kind, DefKind::Enum) {
            let id = extract::enum_id(tcx, def.to_def_id());
            enum_ids.entry(id).or_default().push(def);
            Some(id)
        } else {
            None
        };
        let struct_key = if matches!(kind, DefKind::Struct | DefKind::Union) {
            let id = extract::struct_id(tcx, def.to_def_id());
            struct_ids.entry(id).or_default().push(def);
            Some(id)
        } else {
            None
        };
        let has_body = body_owners.contains(&def.local_def_index.as_u32());
        let is_required = required(tcx, def, kind, has_body);
        let excluded_by = exclusion_index.excluded_for_local(def);
        let is_stubbed = stub_index.is_stubbed(def);
        let is_stub_child = stub_index.is_body_internal_child(tcx, def, kind);
        let is_visible_assoc_sibling = matches!(kind, DefKind::AssocFn)
            && visible != canon
            && tcx.opt_local_parent(def).is_some_and(|p| visible_param_owners.contains(&p));
        let is_visible_param = matches!(kind, DefKind::TyParam | DefKind::ConstParam)
            && visible != canon
            && tcx.opt_local_parent(def).is_some_and(|p| {
                visible_param_owners.contains(&p)
                    || (matches!(tcx.def_kind(p), DefKind::AssocFn)
                        && tcx
                            .opt_local_parent(p)
                            .is_some_and(|gp| visible_param_owners.contains(&gp)))
            });
        // Selected-unit claims cover only the requested callable bodies. Keep
        // every other item visible in the census without pretending to verify
        // it. Whole-crate mode instead requires admission of every required
        // item outside the `--exclude-trait` exclusion set, so an unsupported
        // owner cannot disappear with its body.
        let (selected, emitted_path) = match scope {
            ir::Scope::Crate { .. } => {
                let path = if is_stubbed {
                    stub_index.emitted_path_with_visible_owners(tcx, def, &visible_param_owners)
                } else if is_visible_param || is_visible_assoc_sibling {
                    visible.clone()
                } else {
                    canon.clone()
                };
                (is_required && excluded_by.is_none(), path)
            }
            ir::Scope::SelectedUnit { roots, .. } => {
                // A struct field shares its path with a same-named method
                // (`MemoryId::id` names both), and a field is never a
                // callable root, so it never matches a selection.
                let matched_canon = roots.contains(&canon) && !matches!(kind, DefKind::Field);
                let matched_visible =
                    visible != canon && roots.contains(&visible) && !matches!(kind, DefKind::Field);
                if matched_canon && matched_visible {
                    return Err(Failure::unsupported(format!(
                        "duplicate root selector: `{canon}` and `{visible}` name the same \
                         definition"
                    )));
                }
                if matched_canon {
                    if visible != canon && inst_paths.contains(visible.as_str()) {
                        return Err(Failure::unsupported(format!(
                            "conflicting canonical and visible selectors: `{canon}` and \
                             `{visible}` name the same definition"
                        )));
                    }
                    found.insert(canon.clone());
                    (true, canon.clone())
                } else if matched_visible {
                    if inst_paths.contains(canon.as_str()) {
                        return Err(Failure::unsupported(format!(
                            "conflicting canonical and visible selectors: `{canon}` and \
                             `{visible}` name the same definition"
                        )));
                    }
                    found.insert(visible.clone());
                    (true, visible.clone())
                } else if is_stubbed {
                    if visible != canon {
                        let stub_cli = stub_index.explicit_cli_path(def);
                        if (stub_cli == Some(canon.as_str())
                            && inst_paths.contains(visible.as_str()))
                            || (stub_cli == Some(visible.as_str())
                                && inst_paths.contains(canon.as_str()))
                        {
                            return Err(Failure::unsupported(format!(
                                "conflicting canonical and visible selectors: `{canon}` and \
                                 `{visible}` name the same definition"
                            )));
                        }
                    }
                    (
                        false,
                        stub_index.emitted_path_with_visible_owners(
                            tcx,
                            def,
                            &visible_param_owners,
                        ),
                    )
                } else if callable(kind)
                    && visible != canon
                    && inst_paths.contains(visible.as_str())
                {
                    if inst_paths.contains(canon.as_str()) {
                        return Err(Failure::unsupported(format!(
                            "duplicate instantiation target selector: `{canon}` and `{visible}` \
                             name the same definition"
                        )));
                    }
                    // FIXME: Interim band-aid preserving visible-reexport
                    // `census[].path` parity with `scope.instantiations` so
                    // downstream receipt validation binds legacy selectors
                    // until selectors migrate to structural `DefId`s.
                    (false, visible.clone())
                } else if is_visible_param || is_visible_assoc_sibling {
                    // FIXME: Interim band-aid keeping owning `TyParam`/
                    // `ConstParam` and sibling `AssocFn` census paths aligned
                    // with an explicit visible-reexport selector on the same
                    // `Impl` or `Trait` until selectors migrate to structural
                    // `DefId`s.
                    (false, visible.clone())
                } else {
                    (false, canon.clone())
                }
            }
        };
        // Stubbed items and their skipped body-internal children are not
        // verified bodies: emit `selected: false` in `manifest.census` so
        // receipt coverage accounting counts them as unverified required items
        // (`[SCOPED]`, never `[OK]`), while still running `whole_crate_item`
        // admission and signature-only stub extraction below.
        let census_selected = selected && !is_stubbed && !is_stub_child;
        census.push(ir::CensusItem {
            def_id: def.local_def_index.as_u32(),
            path: emitted_path.clone(),
            kind: format!("{kind:?}"),
            has_body,
            selected: census_selected,
            required: is_required,
            excluded_by,
            assumed_stub_reason: stub_index.reason(def).map(str::to_owned),
        });
        if !selected {
            continue;
        }
        let admission = match scope {
            ir::Scope::Crate { .. } => extract::with_aliasing_mode(aliasing_mode, || {
                whole_crate_item(
                    tcx,
                    def,
                    has_body,
                    args.allow_foreign_exports,
                    &exclusion_index,
                    &stub_index,
                    &crate_facts,
                )
            }),
            ir::Scope::SelectedUnit { .. } if is_stubbed => {
                Err("stubbed items cannot be selected as verified roots".into())
            }
            ir::Scope::SelectedUnit { .. } if callable(kind) && has_body => Ok(()),
            ir::Scope::SelectedUnit { .. } => {
                Err("selected roots must be callable definitions with bodies".into())
            }
        };
        match admission {
            Ok(()) if (callable(kind) && has_body) || is_stubbed => {
                collisions.mark_def_checked_with_paths(tcx, def, &canon, &visible, true);
                selected_defs.push((def, emitted_path));
            }
            Ok(()) if kind == DefKind::Closure && !is_stub_child => {
                closure_defs.push((def, emitted_path))
            }
            Ok(()) => {
                if matches!(kind, DefKind::Impl { .. }) {
                    collisions.mark_impl_checked(tcx, def);
                }
                if let Some(id) = enum_key {
                    admitted_enum_ids.insert(id);
                }
                if let Some(id) = struct_key {
                    admitted_struct_ids.insert(id);
                }
            }
            Err(reason) => unsupported.push(ir::Unsupported {
                def_id: def.local_def_index.as_u32(),
                path: emitted_path,
                reason,
            }),
        }
    }
    collisions.check()?;
    if matches!(scope, ir::Scope::SelectedUnit { .. }) {
        collisions.check_shadowed_external_crates(tcx)?;
    }
    if let ir::Scope::SelectedUnit { roots, .. } = scope
        && &found != roots
    {
        return Err(Failure::unsupported(format!(
            "selected definitions not found: {:?}",
            roots.difference(&found).collect::<Vec<_>>()
        )));
    }
    // A provider is only called when a query is demanded. Force every selected
    // body (and any intra-crate callees reached from them) before code
    // generation, with no incremental cache or fallback to optimized MIR.
    // Confirm the provider hook fired and the body is unstolen, then extract
    // outside the query frame so CTFE cannot cycle on self-calls.
    // The query is declared `no_hash` without `cache_on_disk_if`, and capture
    // passes no `-Cincremental`, so no stored result can stand in for the
    // provider call.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L638-L641
    struct LocalCaptureState<'a, 'tcx> {
        features: FeaturePolicy<'a>,
        allow_foreign_exports: bool,
        allow_families: bool,
        aliasing_mode: ir::AliasingMode,
        declared_env: &'a BTreeMap<String, String>,
        exclusion_index: &'a ExclusionIndex,
        stub_index: &'a StubIndex,
        crate_facts: &'a tripwires::CrateFacts<'a>,
        raw_bodies: Vec<(DefId, String, extract::ExtractedBody<'tcx>)>,
        /// The instance of each entry of `raw_bodies` that is an
        /// instantiation of a generic function, whose definition's MIR is
        /// polymorphic in the instance's arguments.
        raw_instances: Vec<Option<ty::Instance<'tcx>>>,
        raw_families: Vec<(LocalDefId, String, crate::family::FamilyBody)>,
        body_indices: BTreeMap<u32, usize>,
        /// The body index of each captured instance of a generic function.
        instance_indices: HashMap<ty::Instance<'tcx>, usize>,
        instance_body_indices: HashMap<ty::Instance<'tcx>, usize>,
        seen_instances: HashSet<ty::Instance<'tcx>>,
        seen_instance_paths: BTreeSet<String>,
        visited_called_instances: HashSet<ty::Instance<'tcx>>,
        callee_queue: VecDeque<LocalDefId>,
        /// Instances of generic functions called by captured bodies, with
        /// their instantiation depth, still to capture.
        instance_queue: VecDeque<(ty::Instance<'tcx>, u32)>,
        dyn_traits: BTreeMap<u32, (String, ty::PolyExistentialTraitRef<'tcx>, Vec<DefId>)>,
        unsize_pairs: Vec<(u32, ty::Ty<'tcx>)>,
        unsize_seen: HashSet<(u32, ty::Ty<'tcx>)>,
        selected: Vec<ir::SelectedBody>,
        selected_families: Vec<ir::SelectedFamily>,
        unsupported: Vec<ir::Unsupported>,
    }

    impl<'tcx> LocalCaptureState<'_, 'tcx> {
        /// Merge newly extracted `dyn Trait` descriptors and unsized-coercion
        /// pairs into crate capture state, failing closed on any `trait_id`
        /// hash or structural `(canonical_key, normalized principal,
        /// auto_traits)` identity collision so distinct `dyn Trait` types
        /// (including sibling block-local definitions with identical display
        /// strings) can never share one vtable namespace.
        fn record_dyn_info(
            &mut self,
            tcx: TyCtxt<'tcx>,
            info: extract::BodyDynInfo<'tcx>,
        ) -> Result<(), Failure> {
            let typing_env = TypingEnv::fully_monomorphized();
            let normalize_principal =
                |poly: ty::PolyExistentialTraitRef<'tcx>| -> Result<ty::ExistentialTraitRef<'tcx>, Failure> {
                    let instantiated = tcx.instantiate_bound_regions_with_erased(poly);
                    let normalized = tcx
                        .try_normalize_erasing_regions(
                            typing_env,
                            ty::EarlyBinder::bind(instantiated).instantiate_identity(),
                        )
                        .map_err(|_| {
                            Failure::unsupported(format!(
                                "failed to normalize dyn trait principal `{instantiated:?}`"
                            ))
                        })?;
                    Ok(tcx.erase_and_anonymize_regions(normalized))
                };
            for dt in info.dyn_traits {
                let incoming_principal = normalize_principal(dt.poly_principal)?;
                if let Some((existing_key, existing_poly, existing_auto)) =
                    self.dyn_traits.get(&dt.trait_id)
                {
                    let existing_principal = normalize_principal(*existing_poly)?;
                    if *existing_key != dt.canonical_key
                        || existing_principal != incoming_principal
                        || *existing_auto != dt.auto_traits
                    {
                        return Err(Failure::unsupported(format!(
                            "dyn trait hash/identity collision for {:#010x}: \
                             `{existing_key}` ({existing_principal:?}, {existing_auto:?}) vs \
                             `{}` ({incoming_principal:?}, {:?})",
                            dt.trait_id, dt.canonical_key, dt.auto_traits
                        )));
                    }
                } else {
                    self.dyn_traits.insert(
                        dt.trait_id,
                        (dt.canonical_key, dt.poly_principal, dt.auto_traits),
                    );
                }
            }
            for (trait_id, raw_ty) in info.unsize_pairs {
                let norm_ty = tcx
                    .try_normalize_erasing_regions(
                        typing_env,
                        ty::EarlyBinder::bind(raw_ty).instantiate_identity(),
                    )
                    .unwrap_or(raw_ty);
                let canon_ty = tcx.erase_and_anonymize_regions(norm_ty);
                if self.unsize_seen.insert((trait_id, canon_ty)) {
                    self.unsize_pairs.push((trait_id, canon_ty));
                }
            }
            Ok(())
        }

        // Only operator-requested roots enter `selected`; transitive
        // callees appear solely in `program.bodies`.
        fn record_local_body(
            &mut self,
            tcx: TyCtxt<'tcx>,
            target: LocalDefId,
            path: String,
            is_root: bool,
        ) -> Result<(), Failure> {
            let key = target.local_def_index.as_u32();
            let steal = tcx.mir_drops_elaborated_and_const_checked(target);
            let observed = OBSERVED_HOOK
                .lock()
                .map_err(|_| Failure::tool("capture hook mutex poisoned"))?
                .contains(&key);
            let route_to_family = if tcx.def_kind(target) == DefKind::Closure {
                self.allow_families
                    && extract::check_plain_closure_def(tcx, target.to_def_id()).is_ok_and(
                        |(_, parent_fn)| {
                            !extract::is_uninstantiated_callable(tcx, parent_fn.to_def_id())
                        },
                    )
            } else {
                self.allow_families
                    && is_root
                    && !extract::is_uninstantiated_callable(tcx, target.to_def_id())
            };
            if route_to_family {
                let family_result = if !observed {
                    Err("compiler did not provide Runtime(PostCleanup) MIR".into())
                } else if steal.is_stolen() {
                    Err("Runtime(PostCleanup) MIR was already stolen before capture".into())
                } else {
                    crate::family::lower::lower_family_in_capture(
                        tcx,
                        target,
                        self.crate_facts,
                        self.exclusion_index,
                        self.declared_env.clone(),
                    )
                };
                match family_result {
                    Ok(lowered) => {
                        for next_callee in lowered.closed_local_callees {
                            self.callee_queue.push_back(next_callee);
                        }
                        for inst in lowered.closed_instance_callees {
                            self.instance_queue.push_back((inst, 1));
                        }
                        let slug = crate::family::lean_emit::lean_ident(&path);
                        self.selected_families.push(ir::SelectedFamily {
                            def_id: key,
                            path: path.clone(),
                            slug,
                        });
                        self.raw_families.push((target, path, lowered.body));
                    }
                    Err(reason) => {
                        self.unsupported.push(ir::Unsupported { def_id: key, path, reason });
                    }
                }
                return Ok(());
            }
            let result = if !observed {
                Err("compiler did not provide Runtime(PostCleanup) MIR".into())
            } else if steal.is_stolen() {
                Err("Runtime(PostCleanup) MIR was already stolen before capture".into())
            } else {
                let body_ref = steal.borrow();
                let canon_path = extract::canonical_def_path(tcx, target);
                if let Err(reason) =
                    tripwires::check_mir_body(self.crate_facts, &canon_path, &body_ref)
                {
                    Err(reason)
                } else if let Err(reason) = self.exclusion_index.check_body_disjoint(
                    tcx,
                    TypingEnv::fully_monomorphized(),
                    &body_ref,
                ) {
                    Err(reason)
                } else {
                    extract::extract_body_with_aliasing(
                        tcx,
                        target,
                        &body_ref,
                        self.features,
                        self.allow_foreign_exports,
                        self.aliasing_mode,
                    )
                }
            };
            match result {
                Ok((extracted, dyn_info)) => {
                    self.record_dyn_info(tcx, dyn_info)?;
                    let body_index = self.raw_bodies.len();
                    self.body_indices.insert(key, body_index);
                    // A closure is never an instance callee; its identity
                    // `Instance` carries synthetic parameters, so
                    // `Instance::mono` does not apply.
                    if tcx.def_kind(target) != DefKind::Closure {
                        let inst = ty::Instance::mono(tcx, target.to_def_id());
                        self.seen_instances.insert(inst);
                        self.instance_body_indices.insert(inst, body_index);
                    }
                    if is_root {
                        self.selected.push(ir::SelectedBody {
                            def_id: key,
                            path: path.clone(),
                            body_index,
                        });
                    }
                    for &next_callee in extracted.local_callees() {
                        self.callee_queue.push_back(next_callee);
                    }
                    self.push_raw_body(target.to_def_id(), path, extracted, 0, None);
                }
                Err(reason) => self.unsupported.push(ir::Unsupported { def_id: key, path, reason }),
            }
            Ok(())
        }

        fn record_stub_body(
            &mut self,
            tcx: TyCtxt<'tcx>,
            target: LocalDefId,
            path: String,
        ) -> Result<(), Failure> {
            let key = target.local_def_index.as_u32();
            let result = check_stub_hir_attrs(tcx, target)
                .and_then(|()| extract::extract_stub_body_with_aliasing(tcx, target, self.features, self.aliasing_mode));
            match result {
                Ok((extracted, dyn_info)) => {
                    self.record_dyn_info(tcx, dyn_info)?;
                    let body_index = self.raw_bodies.len();
                    self.body_indices.insert(key, body_index);
                    self.push_raw_body(target.to_def_id(), path, extracted, 0, None);
                }
                Err(reason) => self.unsupported.push(ir::Unsupported { def_id: key, path, reason }),
            }
            Ok(())
        }

        #[allow(clippy::too_many_arguments)]
        fn record_instantiated_body(
            &mut self,
            tcx: TyCtxt<'tcx>,
            resolved: mono::ResolvedMonoBody<'tcx>,
            collisions: &mut CallableCollisionIndex,
            stub_index: &StubIndex,
            visited_callees: &mut BTreeSet<u32>,
            is_root: bool,
            forbid_stub_msg: &str,
        ) -> Result<(), Failure> {
            if !self.seen_instances.insert(resolved.instance) {
                return Ok(());
            }
            let inst_path = extract::instance_path(tcx, resolved.instance);
            let Some(resolved_local) = resolved.resolved_def.as_local() else {
                return Err(Failure::unsupported(format!(
                    "instance `{inst_path}` resolves outside the local crate"
                )));
            };
            let key = resolved_local.local_def_index.as_u32();
            collisions.record_and_mark_instance(tcx, resolved_local, &inst_path);
            collisions.check()?;
            collisions.check_shadowed_external_crates(tcx)?;
            if !self.seen_instance_paths.insert(inst_path.clone()) {
                return Err(Failure::unsupported(format!(
                    "canonical path collision: distinct monomorphic instances share \
                     canonical path `{inst_path}`"
                )));
            }
            if let Some((ext, shadowed)) =
                extract::find_shadowed_local_def_in_args(tcx, resolved.instance.args)
            {
                return Err(Failure::unsupported(format!(
                    "external crate shadowing: instantiation `{inst_path}` references \
                     crate-local `{shadowed}` shadowing external crate `{ext}`"
                )));
            }
            if stub_index.is_stubbed(resolved_local) {
                self.unsupported.push(ir::Unsupported {
                    def_id: key,
                    path: inst_path,
                    reason: forbid_stub_msg.into(),
                });
                return Ok(());
            }
            let observed = OBSERVED_HOOK
                .lock()
                .map_err(|_| Failure::tool("capture hook mutex poisoned"))?
                .contains(&key);
            let extracted = if !observed {
                Err("compiler did not provide Runtime(PostCleanup) MIR".into())
            } else if let Err(reason) =
                tripwires::check_mir_body(self.crate_facts, &inst_path, &resolved.body)
            {
                Err(reason)
            } else if let Err(reason) = self.exclusion_index.check_body_disjoint(
                tcx,
                resolved.typing_env,
                &resolved.body,
            ) {
                Err(reason)
            } else {
                extract::extract_instantiated_body_with_aliasing(
                    tcx,
                    &resolved,
                    self.features,
                    self.allow_foreign_exports,
                    self.aliasing_mode,
                )
            };
            match extracted {
                Ok((extracted, dyn_info)) => {
                    self.record_dyn_info(tcx, dyn_info)?;
                    let body_index = self.raw_bodies.len();
                    if extract::is_uninstantiated_callable(tcx, resolved.resolved_def) {
                        visited_callees.insert(key);
                        self.body_indices.insert(key, body_index);
                    } else {
                        self.instance_indices.insert(resolved.instance, body_index);
                    }
                    self.instance_body_indices.insert(resolved.instance, body_index);
                    if is_root {
                        self.selected.push(ir::SelectedBody {
                            def_id: key,
                            path: inst_path.clone(),
                            body_index,
                        });
                    }
                    for &next_callee in extracted.local_callees() {
                        self.callee_queue.push_back(next_callee);
                    }
                    self.push_raw_body(
                        resolved.resolved_def,
                        inst_path,
                        extracted,
                        0,
                        Some(resolved.instance),
                    );
                }
                Err(reason) => self.unsupported.push(ir::Unsupported {
                    def_id: key,
                    path: inst_path,
                    reason,
                }),
            }
            Ok(())
        }

        fn drain_callee_queue(
            &mut self,
            tcx: TyCtxt<'tcx>,
            collisions: &mut CallableCollisionIndex,
            stub_index: &StubIndex,
            body_owners: &BTreeSet<u32>,
            visited_callees: &mut BTreeSet<u32>,
        ) -> Result<(), Failure> {
            loop {
                while let Some(callee) = self.callee_queue.pop_front() {
                    let key = callee.local_def_index.as_u32();
                    if !visited_callees.insert(key) {
                        continue;
                    }
                    let kind = tcx.def_kind(callee);
                    let path = extract::canonical_def_path(tcx, callee);
                    collisions.record_and_mark_callee(tcx, callee);
                    if let Some(tr) = self.exclusion_index.excluded_for_local(callee) {
                        self.unsupported.push(ir::Unsupported {
                            def_id: key,
                            path,
                            reason: format!(
                                "callee-queue hit on excluded item (excluded by `{}`)",
                                tr.as_str()
                            ),
                        });
                        continue;
                    }
                    if stub_index.is_stubbed(callee) {
                        self.record_stub_body(tcx, callee, path)?;
                        continue;
                    }
                    // Static closures enter the queue only as the callees of
                    // lowered closure calls; `extract_body` admits their
                    // bodies.
                    if !(callable(kind) || kind == DefKind::Closure) || !body_owners.contains(&key) {
                        self.unsupported.push(ir::Unsupported {
                            def_id: key,
                            path,
                            reason: format!(
                                "called local item of kind {kind:?} lacks an extractable callable MIR body"
                            ),
                        });
                        continue;
                    }
                    self.record_local_body(tcx, callee, path, false)?;
                }
                let Some((instance, depth)) = self.instance_queue.pop_front() else {
                    break;
                };
                self.capture_called_instance(tcx, instance, depth, collisions)?;
            }
            Ok(())
        }

        /// Capture `instance`, a monomorphic instance of a generic crate-local
        /// function that a captured body calls, at instantiation depth
        /// `depth`, unless it was already captured.
        ///
        /// It is captured exactly as an explicit `--instantiate` request is
        /// ([`mono::instantiate_resolved`],
        /// [`extract::extract_instantiated_body_with_aliasing`]).
        /// It must not be excluded by `--exclude-trait`, and its body must be
        /// disjoint from the excluded items, as for a non-generic callee.
        /// `rustc`'s recursion limit rejects unbounded polymorphic recursion
        /// (`f::<T>` calling `f::<Option<T>>`), but capture bounds its own
        /// work independently: the number of distinct instances and the
        /// instantiation depth are bounded, and exceeding either fails closed.
        fn capture_called_instance(
            &mut self,
            tcx: TyCtxt<'tcx>,
            instance: ty::Instance<'tcx>,
            depth: u32,
            collisions: &mut CallableCollisionIndex,
        ) -> Result<(), Failure> {
            if self.instance_indices.contains_key(&instance)
                || !self.visited_called_instances.insert(instance)
            {
                return Ok(());
            }
            let path = extract::instance_path(tcx, instance);
            let resolved_def = instance.def_id();
            let resolved_local = resolved_def.as_local();
            let is_admitted_core = resolved_local.is_none()
                && extract::is_admitted_core_combinator(tcx, resolved_def);
            if resolved_local.is_none() && !is_admitted_core {
                self.unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: path.clone(),
                    reason: format!("instance `{path}` resolves outside the local crate"),
                });
                return Ok(());
            }
            let key = resolved_local.map_or(0, |l| l.local_def_index.as_u32());
            let refuse =
                |reason: String| ir::Unsupported { def_id: key, path: path.clone(), reason };
            if depth > MAX_INSTANTIATION_DEPTH {
                self.unsupported
                    .push(refuse(format!("instantiation depth exceeds {MAX_INSTANTIATION_DEPTH}")));
                return Ok(());
            }
            if self.instance_indices.len() >= MAX_CALLED_INSTANCES {
                self.unsupported.push(refuse(format!(
                    "more than {MAX_CALLED_INSTANCES} generic-function instances"
                )));
                return Ok(());
            }
            if let Some(resolved_local) = resolved_local {
                collisions.record_and_mark_instance(tcx, resolved_local, &path);
            } else {
                if collisions.callable_paths.contains_key(&path) {
                    return Err(Failure::unsupported(format!(
                        "canonical path collision: local callable shares canonical path `{path}` \
                         with sysroot core combinator instance"
                    )));
                }
                collisions.mark_selector_checked(&path);
            }
            collisions.check()?;
            collisions.check_shadowed_external_crates(tcx)?;
            if self.seen_instances.insert(instance)
                && !self.seen_instance_paths.insert(path.clone())
            {
                return Err(Failure::unsupported(format!(
                    "canonical path collision: distinct monomorphic instances share \
                     canonical path `{path}`"
                )));
            }
            if let Some((ext, shadowed)) =
                extract::find_shadowed_local_def_in_args(tcx, instance.args)
            {
                return Err(Failure::unsupported(format!(
                    "external crate shadowing: instantiation `{path}` references \
                     crate-local `{shadowed}` shadowing external crate `{ext}`"
                )));
            }
            if let Some(resolved_local) = resolved_local {
                if let Some(tr) = self.exclusion_index.excluded_for_local(resolved_local) {
                    self.unsupported.push(refuse(format!(
                        "instance of an excluded item (excluded by `{}`)",
                        tr.as_str()
                    )));
                    return Ok(());
                }
                if self.stub_index.is_stubbed(resolved_local) {
                    self.unsupported.push(refuse(
                        "calls to generic or instantiated stubbed items are unsupported".into(),
                    ));
                    return Ok(());
                }
            }
            let extracted = mono::instantiate_resolved(tcx, instance).and_then(|resolved| {
                if resolved_local.is_some() {
                    let observed = OBSERVED_HOOK
                        .lock()
                        .map_err(|_| "capture hook mutex poisoned".to_string())?
                        .contains(&key);
                    if !observed {
                        return Err("compiler did not provide Runtime(PostCleanup) MIR".into());
                    }
                }
                tripwires::check_mir_body(self.crate_facts, &path, &resolved.body)?;
                self.exclusion_index.check_body_disjoint(
                    tcx,
                    TypingEnv::fully_monomorphized(),
                    &resolved.body,
                )?;
                extract::extract_instantiated_body_with_aliasing(
                    tcx,
                    &resolved,
                    self.features,
                    self.allow_foreign_exports,
                    self.aliasing_mode,
                )
            });
            match extracted {
                Ok((extracted, dyn_info)) => {
                    self.record_dyn_info(tcx, dyn_info)?;
                    let body_index = self.raw_bodies.len();
                    self.instance_indices.insert(instance, body_index);
                    self.instance_body_indices.insert(instance, body_index);
                    for &next_callee in extracted.local_callees() {
                        self.callee_queue.push_back(next_callee);
                    }
                    self.push_raw_body(resolved_def, path, extracted, depth, Some(instance));
                }
                Err(reason) => self.unsupported.push(refuse(reason)),
            }
            Ok(())
        }

        /// Record an extracted body at instantiation depth `depth` and queue
        /// the generic-function instances it calls one level deeper.
        fn push_raw_body(
            &mut self,
            def: DefId,
            path: String,
            extracted: extract::ExtractedBody<'tcx>,
            depth: u32,
            instance: Option<ty::Instance<'tcx>>,
        ) {
            for &called in extracted.instances() {
                self.instance_queue.push_back((called, depth + 1));
            }
            self.raw_bodies.push((def, path, extracted));
            self.raw_instances.push(instance);
        }
    }

    let mut state = LocalCaptureState {
        features: feature_policy,
        allow_foreign_exports: args.allow_foreign_exports,
        allow_families: matches!(scope, ir::Scope::Crate { .. }),
        aliasing_mode,
        declared_env,
        exclusion_index: &exclusion_index,
        stub_index: &stub_index,
        crate_facts: &crate_facts,
        raw_bodies: Vec::new(),
        raw_instances: Vec::new(),
        raw_families: Vec::new(),
        body_indices: BTreeMap::new(),
        instance_indices: HashMap::new(),
        instance_body_indices: HashMap::new(),
        seen_instances: HashSet::new(),
        seen_instance_paths: BTreeSet::new(),
        visited_called_instances: HashSet::new(),
        callee_queue: VecDeque::new(),
        instance_queue: VecDeque::new(),
        dyn_traits: BTreeMap::new(),
        unsize_pairs: Vec::new(),
        unsize_seen: HashSet::new(),
        selected: Vec::new(),
        selected_families: Vec::new(),
        unsupported,
    };
    let mut visited_callees: BTreeSet<u32> = BTreeSet::new();
    for (def, path) in selected_defs {
        visited_callees.insert(def.local_def_index.as_u32());
        if stub_index.is_stubbed(def) {
            state.record_stub_body(tcx, def, path)?;
        } else {
            state.record_local_body(tcx, def, path, true)?;
        }
    }
    for (def, path) in closure_defs {
        if visited_callees.insert(def.local_def_index.as_u32()) {
            collisions.record_and_mark_callee(tcx, def);
            state.record_local_body(tcx, def, path, false)?;
        }
    }
    if let ir::Scope::SelectedUnit { instantiations, .. } = scope {
        for inst in instantiations {
            match mono::instantiate_body(tcx, &inst.path, &inst.args) {
                Ok(resolved) => state.record_instantiated_body(
                    tcx,
                    resolved,
                    &mut collisions,
                    &stub_index,
                    &mut visited_callees,
                    true,
                    "stubbed items cannot be instantiated as verified roots",
                )?,
                Err(reason) => state.unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: format!("{}<{}>", inst.path, inst.args.join(", ")),
                    reason,
                }),
            }
        }
    }
    state.drain_callee_queue(tcx, &mut collisions, &stub_index, &body_owners, &mut visited_callees)?;

    #[allow(clippy::type_complexity)]
    /// Enumerate all admissible crate-local implementations for every captured
    /// `dyn Trait` and every observed unsized coercion pair, building raw
    /// `VTableDesc` entries whose method slots use the exact `slot_idx` index
    /// from `tcx.vtable_entries(trait_ref).iter().enumerate()`.
    ///
    /// Upstream `tcx.vtable_entries` places `TyCtxt::COMMON_VTABLE_ENTRIES`
    /// (`MetadataDropInPlace`, `MetadataSize`, and `MetadataAlign` at slots
    /// `0`, `1`, and `2`), followed by `VtblEntry::Method(Instance)` entries
    /// at the exact indices emitted in
    /// `InstanceKind::Virtual(trait_item_id, idx)` and looked up by
    /// `rustc_const_eval` via `vtable_entries.get(idx)`.
    ///
    /// Refuses non-local, excluded, unsafe/negative/const, generic
    /// (non-lifetime), predicated, unnormalizable, layout-mismatched,
    /// shim-backed, external, stubbed, `#[track_caller]`, or non-Rust-ABI
    /// impls/methods, and filters candidates against declared
    /// `Send`/`Sync`/`Unpin` auto-trait bounds (failing closed if any
    /// auto-trait check is indeterminate).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/vtable.rs#L13-L51
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L744-L751
    #[allow(clippy::too_many_arguments)]
    fn resolve_vtable_descs<'tcx, F>(
        tcx: TyCtxt<'tcx>,
        exclusion_index: &ExclusionIndex,
        stub_index: &StubIndex,
        dyn_traits: &BTreeMap<u32, (String, ty::PolyExistentialTraitRef<'tcx>, Vec<DefId>)>,
        unsize_pairs: &[(u32, ty::Ty<'tcx>)],
        seen_impls: &mut HashSet<(u32, DefId)>,
        seen_candidates: &mut HashSet<(u32, ty::Ty<'tcx>)>,
        unsupported: &mut Vec<ir::Unsupported>,
        mut enqueue_method: F,
    ) -> Result<Vec<(u32, ir::Ty, usize, u32, Vec<(usize, bool, ty::Instance<'tcx>)>)>, Failure>
    where
        F: FnMut(ty::Instance<'tcx>) -> Result<(), Failure>,
    {
        let typing_env = TypingEnv::fully_monomorphized();
        let mut candidates: Vec<(u32, ty::Ty<'tcx>)> = Vec::new();
        for &(trait_id, concrete_ty) in unsize_pairs {
            if seen_candidates.insert((trait_id, concrete_ty)) {
                candidates.push((trait_id, concrete_ty));
            }
        }
        let trait_entries: Vec<(u32, ty::PolyExistentialTraitRef<'tcx>, Vec<DefId>)> = dyn_traits
            .iter()
            .map(|(&tid, (_, p, autos))| (tid, *p, autos.clone()))
            .collect();
        for (trait_id, poly_principal, auto_traits) in trait_entries {
            let principal_erased = tcx.instantiate_bound_regions_with_erased(poly_principal);
            if extract::core_def_path(tcx, principal_erased.def_id).as_deref()
                == Some("core::fmt::Debug")
            {
                // Metadata-only sysroot `dyn core::fmt::Debug`: vtables are
                // populated strictly from observed concrete unsize pairs, never
                // by enumerating every `core`/`alloc`/local `impl Debug`.
                continue;
            }
            let norm_principal = tcx
                .try_normalize_erasing_regions(
                    typing_env,
                    ty::EarlyBinder::bind(principal_erased).instantiate_identity(),
                )
                .unwrap_or_else(|_| tcx.erase_and_anonymize_regions(principal_erased));
            let mut impl_dids: Vec<DefId> = tcx.all_impls(principal_erased.def_id).collect();
            impl_dids.sort_by_key(|did| extract::canonical_def_path(tcx, *did));
            for impl_did in impl_dids {
                if !seen_impls.insert((trait_id, impl_did)) {
                    continue;
                }
                let impl_path = extract::canonical_def_path(tcx, impl_did);
                let Some(local_impl) = impl_did.as_local() else {
                    unsupported.push(ir::Unsupported {
                        def_id: 0,
                        path: impl_path,
                        reason: "non-local impl of captured dyn trait is unsupported".into(),
                    });
                    continue;
                };
                let key = local_impl.local_def_index.as_u32();
                if let Some(tr) = exclusion_index.excluded_for_local(local_impl) {
                    unsupported.push(ir::Unsupported {
                        def_id: key,
                        path: impl_path,
                        reason: format!(
                            "excluded impl of captured dyn trait (excluded by `{}`) is unsupported",
                            tr.as_str()
                        ),
                    });
                    continue;
                }
                let header = tcx.impl_trait_header(impl_did);
                if header.polarity != ty::ImplPolarity::Positive
                    || header.safety != hir::Safety::Safe
                    || header.constness != hir::Constness::NotConst
                {
                    unsupported.push(ir::Unsupported {
                        def_id: key,
                        path: impl_path,
                        reason: "unsafe, negative, or const impl of dyn trait is unsupported"
                            .into(),
                    });
                    continue;
                }
                let gens = tcx.generics_of(impl_did);
                if gens
                    .own_params
                    .iter()
                    .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                {
                    unsupported.push(ir::Unsupported {
                        def_id: key,
                        path: impl_path,
                        reason: "generic impl of captured dyn trait is unsupported".into(),
                    });
                    continue;
                }
                if !tcx.predicates_of(impl_did).predicates.is_empty() {
                    unsupported.push(ir::Unsupported {
                        def_id: key,
                        path: impl_path,
                        reason: "predicated impl of captured dyn trait is unsupported".into(),
                    });
                    continue;
                }
                let Ok(impl_ref) = tcx.try_normalize_erasing_regions(
                    typing_env,
                    tcx.impl_trait_ref(impl_did).instantiate_identity(),
                ) else {
                    unsupported.push(ir::Unsupported {
                        def_id: key,
                        path: impl_path,
                        reason: "failed to normalize impl trait ref for captured dyn trait".into(),
                    });
                    continue;
                };
                if impl_ref.args.len() != 1 + norm_principal.args.len() {
                    unsupported.push(ir::Unsupported {
                        def_id: key,
                        path: impl_path,
                        reason: "impl trait argument arity mismatch for captured dyn trait".into(),
                    });
                    continue;
                }
                let same_args = impl_ref.args[1..]
                    .iter()
                    .zip(norm_principal.args.iter())
                    .all(|(&a, b)| {
                        tcx.erase_and_anonymize_regions(a) == tcx.erase_and_anonymize_regions(b)
                    });
                if !same_args {
                    continue;
                }
                let concrete_ty = tcx.erase_and_anonymize_regions(impl_ref.self_ty());
                let mut auto_satisfied = true;
                let mut auto_indeterminate: Option<String> = None;
                for auto_did in auto_traits.iter().copied() {
                    let auto_ref =
                        ty::Binder::dummy(ty::TraitRef::new(tcx, auto_did, [concrete_ty]));
                    match mono::check_auto_trait_satisfied(tcx, auto_ref) {
                        mono::AutoTraitCheck::Satisfied => {}
                        mono::AutoTraitCheck::DefinitelyUnimplemented => {
                            auto_satisfied = false;
                        }
                        mono::AutoTraitCheck::Indeterminate(reason) => {
                            auto_indeterminate = Some(reason);
                            break;
                        }
                    }
                }
                if let Some(reason) = auto_indeterminate {
                    unsupported.push(ir::Unsupported {
                        def_id: key,
                        path: impl_path,
                        reason: format!(
                            "auto-trait check for captured dyn trait was indeterminate: {reason}"
                        ),
                    });
                    continue;
                }
                if !auto_satisfied {
                    continue;
                }
                if seen_candidates.insert((trait_id, concrete_ty)) {
                    candidates.push((trait_id, concrete_ty));
                }
            }
        }
        let mut resolved_out = Vec::new();
        for (trait_id, concrete_ty) in candidates {
            let Some((_, poly_principal, auto_traits)) = dyn_traits.get(&trait_id) else {
                continue;
            };
            let concrete_desc = rustc_middle::ty::print::with_no_trimmed_paths!(
                rustc_middle::ty::print::with_no_visible_paths!(format!("{concrete_ty:?}"))
            );
            if concrete_ty.has_non_region_param()
                || concrete_ty.has_non_region_infer()
                || concrete_ty.references_error()
            {
                unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: concrete_desc,
                    reason: "non-concrete dyn receiver type is unsupported".into(),
                });
                continue;
            }
            let concrete_ir = match extract::ty(tcx, concrete_ty) {
                Ok(t) => t,
                Err(reason) => {
                    unsupported.push(ir::Unsupported {
                        def_id: 0,
                        path: concrete_desc,
                        reason,
                    });
                    continue;
                }
            };
            if !concrete_ir.is_dyn_v2_concrete_ty() {
                unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: concrete_desc,
                    reason: format!(
                        "concrete dyn receiver `{concrete_ir:?}` is outside Profile v2 concrete dyn types"
                    ),
                });
                continue;
            }
            let Some((size, align_log2)) = concrete_ir.v2_layout() else {
                unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: concrete_desc,
                    reason: "concrete dyn receiver lacks Profile v2 layout".into(),
                });
                continue;
            };
            let layout = match tcx.layout_of(typing_env.as_query_input(concrete_ty)) {
                Ok(l) => l,
                Err(err) => {
                    unsupported.push(ir::Unsupported {
                        def_id: 0,
                        path: concrete_desc,
                        reason: format!("failed to compute layout for dyn receiver: {err}"),
                    });
                    continue;
                }
            };
            if layout.is_unsized()
                || layout.size.bytes() as usize != size
                || layout.align.abi.bytes().trailing_zeros() != align_log2
            {
                unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: concrete_desc,
                    reason: "dyn concrete receiver rustc layout disagrees with Profile v2 layout"
                        .into(),
                });
                continue;
            }
            let poly_trait_ref = poly_principal.with_self_ty(tcx, concrete_ty);
            if let Err(reason) = mono::verify_trait_ref_satisfied(tcx, poly_trait_ref) {
                unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: concrete_desc,
                    reason,
                });
                continue;
            }
            let mut auto_ok = true;
            for &auto_did in auto_traits {
                let auto_ref = ty::Binder::dummy(ty::TraitRef::new(tcx, auto_did, [concrete_ty]));
                if let Err(reason) = mono::verify_trait_ref_satisfied(tcx, auto_ref) {
                    unsupported.push(ir::Unsupported {
                        def_id: 0,
                        path: concrete_desc.clone(),
                        reason,
                    });
                    auto_ok = false;
                    break;
                }
            }
            if !auto_ok {
                continue;
            }
            let trait_ref = tcx.instantiate_bound_regions_with_erased(poly_trait_ref);
            let mut methods = Vec::new();
            let mut candidate_ok = true;
            let is_sysroot_debug = extract::core_def_path(tcx, trait_ref.def_id).as_deref()
                == Some("core::fmt::Debug");
            if !is_sysroot_debug {
            for (slot_idx, entry) in tcx.vtable_entries(trait_ref).iter().enumerate() {
                let VtblEntry::Method(method_inst) = *entry else {
                    continue;
                };
                let ty::InstanceKind::Item(method_did) = method_inst.def else {
                    unsupported.push(ir::Unsupported {
                        def_id: method_inst
                            .def_id()
                            .as_local()
                            .map_or(0, |l| l.local_def_index.as_u32()),
                        path: extract::instance_path(tcx, method_inst),
                        reason: format!(
                            "vtable method shim `{:?}` is unsupported (expected direct Item)",
                            method_inst.def
                        ),
                    });
                    candidate_ok = false;
                    break;
                };
                let method_path = extract::instance_path(tcx, method_inst);
                let method_key = method_did.as_local().map_or(0, |l| l.local_def_index.as_u32());
                if let Err(reason) =
                    exclusion_index.check_def_id(tcx, method_did, "vtable method")
                {
                    unsupported.push(ir::Unsupported {
                        def_id: method_key,
                        path: method_path,
                        reason,
                    });
                    candidate_ok = false;
                    break;
                }
                let Some(local_method) = method_did.as_local() else {
                    unsupported.push(ir::Unsupported {
                        def_id: 0,
                        path: method_path,
                        reason: "external vtable method implementation is unsupported".into(),
                    });
                    candidate_ok = false;
                    break;
                };
                if stub_index.is_stubbed(local_method) {
                    unsupported.push(ir::Unsupported {
                        def_id: local_method.local_def_index.as_u32(),
                        path: method_path,
                        reason: "stubbed items cannot serve as vtable method targets".into(),
                    });
                    candidate_ok = false;
                    break;
                }
                let trait_item_track_caller = tcx
                    .opt_associated_item(method_did)
                    .and_then(|item| item.trait_item_def_id())
                    .is_some_and(|trait_item| {
                        ctfe::def_requires_caller_location(tcx, trait_item)
                            || tcx
                                .codegen_fn_attrs(trait_item)
                                .flags
                                .contains(CodegenFnAttrFlags::TRACK_CALLER)
                    });
                if ctfe::def_requires_caller_location(tcx, method_did)
                    || tcx
                        .codegen_fn_attrs(method_did)
                        .flags
                        .contains(CodegenFnAttrFlags::TRACK_CALLER)
                    || trait_item_track_caller
                {
                    unsupported.push(ir::Unsupported {
                        def_id: method_key,
                        path: method_path,
                        reason: "vtable method #[track_caller] is unsupported".into(),
                    });
                    candidate_ok = false;
                    break;
                }
                let bound_sig = tcx.fn_sig(method_did).instantiate(tcx, method_inst.args);
                let Ok(norm_sig) = tcx.try_normalize_erasing_regions(typing_env, bound_sig) else {
                    unsupported.push(ir::Unsupported {
                        def_id: method_key,
                        path: method_path,
                        reason: "failed to normalize vtable method signature".into(),
                    });
                    candidate_ok = false;
                    break;
                };
                let sig = tcx.instantiate_bound_regions_with_erased(norm_sig);
                if sig.abi() != ExternAbi::Rust
                    || sig.c_variadic()
                    || sig.safety().is_unsafe()
                {
                    unsupported.push(ir::Unsupported {
                        def_id: method_key,
                        path: method_path,
                        reason: "unsafe, variadic, or non-Rust ABI vtable method is unsupported"
                            .into(),
                    });
                    candidate_ok = false;
                    break;
                }
                let requires_mut = match sig.inputs().first().map(|t| *t.kind()) {
                    Some(ty::Ref(_, recv_pt, mutability)) => {
                        match extract::ty(tcx, recv_pt) {
                            Ok(ir_pt) if ir_pt == concrete_ir => {
                                mutability == hir::Mutability::Mut
                            }
                            _ => {
                                unsupported.push(ir::Unsupported {
                                    def_id: method_key,
                                    path: method_path,
                                    reason: format!(
                                        "vtable method self receiver {recv_pt:?} disagrees with \
                                         concrete type {concrete_ir:?}"
                                    ),
                                });
                                candidate_ok = false;
                                break;
                            }
                        }
                    }
                    other => {
                        unsupported.push(ir::Unsupported {
                            def_id: method_key,
                            path: method_path,
                            reason: format!(
                                "unsupported vtable method self receiver {other:?} (expected &self or &mut self)"
                            ),
                        });
                        candidate_ok = false;
                        break;
                    }
                };
                methods.push((slot_idx, requires_mut, method_inst));
            }
            }
            if candidate_ok {
                for &(_, _, method_inst) in &methods {
                    enqueue_method(method_inst)?;
                }
                resolved_out.push((trait_id, concrete_ir, size, align_log2, methods));
            }
        }
        Ok(resolved_out)
    }

    let mut seen_vtable_impls: HashSet<(u32, DefId)> = HashSet::new();
    let mut seen_vtable_candidates: HashSet<(u32, ty::Ty<'tcx>)> = HashSet::new();
    let mut pending_vtable_specs = Vec::new();
    loop {
        let dyn_snapshot = state.dyn_traits.clone();
        let unsize_snapshot = state.unsize_pairs.clone();
        let mut newly_enqueued_insts = Vec::new();
        let batch = resolve_vtable_descs(
            tcx,
            &exclusion_index,
            &stub_index,
            &dyn_snapshot,
            &unsize_snapshot,
            &mut seen_vtable_impls,
            &mut seen_vtable_candidates,
            &mut state.unsupported,
            |method_inst| {
                newly_enqueued_insts.push(method_inst);
                Ok(())
            },
        )?;
        let made_progress = !batch.is_empty();
        pending_vtable_specs.extend(batch);
        for method_inst in newly_enqueued_insts {
            if extract::is_uninstantiated_callable(tcx, method_inst.def_id())
                && let Some(local_method) = method_inst.def_id().as_local()
            {
                let key = local_method.local_def_index.as_u32();
                if !state.body_indices.contains_key(&key) && !visited_callees.contains(&key) {
                    state.callee_queue.push_back(local_method);
                }
            } else {
                if state.seen_instances.contains(&method_inst) {
                    continue;
                }
                match mono::instantiate_instance(tcx, method_inst) {
                    Ok(resolved) => state.record_instantiated_body(
                        tcx,
                        resolved,
                        &mut collisions,
                        &stub_index,
                        &mut visited_callees,
                        false,
                        "stubbed items cannot serve as vtable method targets",
                    )?,
                    Err(reason) => state.unsupported.push(ir::Unsupported {
                        def_id: method_inst
                            .def_id()
                            .as_local()
                            .map_or(0, |l| l.local_def_index.as_u32()),
                        path: extract::instance_path(tcx, method_inst),
                        reason,
                    }),
                }
            }
        }
        state.drain_callee_queue(
            tcx,
            &mut collisions,
            &stub_index,
            &body_owners,
            &mut visited_callees,
        )?;
        if !made_progress {
            break;
        }
    }
    for (&trait_id, (trait_desc, poly_principal, _)) in &state.dyn_traits {
        if !pending_vtable_specs
            .iter()
            .any(|(tid, _, _, _, _)| *tid == trait_id)
        {
            let principal_erased = tcx.instantiate_bound_regions_with_erased(*poly_principal);
            let def_id = principal_erased
                .def_id
                .as_local()
                .map_or(0, |l| l.local_def_index.as_u32());
            state.unsupported.push(ir::Unsupported {
                def_id,
                path: trait_desc.clone(),
                reason: format!(
                    "captured dyn trait `{trait_desc}` has zero admissible local vtable \
                     implementations (would produce an uninhabited entry domain)"
                ),
            });
        }
    }
    if !exclusion_index.is_empty() {
        for ((def, path, extracted), instance) in state.raw_bodies.iter().zip(&state.raw_instances)
        {
            if extracted.is_external() {
                continue;
            }
            if let Err(reason) = exclusion_index.check_mentioned_items(
                tcx,
                *def,
                *instance,
                TypingEnv::fully_monomorphized(),
            ) {
                state.unsupported.push(ir::Unsupported {
                    def_id: def.as_local().map_or(0, |l| l.local_def_index.as_u32()),
                    path: path.clone(),
                    reason,
                });
            }
        }
        for (def, path, _) in &state.raw_families {
            if let Err(reason) = exclusion_index.check_mentioned_items(
                tcx,
                def.to_def_id(),
                None,
                TypingEnv::non_body_analysis(tcx, def.to_def_id()),
            ) {
                state.unsupported.push(ir::Unsupported {
                    def_id: def.local_def_index.as_u32(),
                    path: path.clone(),
                    reason,
                });
            }
        }
    }
    if tcx.dcx().has_errors().is_some() {
        return Err(Failure::compiler("late compiler diagnostics prohibit capture"));
    }
    if !state.unsupported.is_empty() {
        return Err(Failure::unsupported_items(state.unsupported));
    }
    ctfe::audit_after_analysis(tcx, stdlib_crate);
    let body_indices = state.body_indices;
    let instance_body_indices = state.instance_body_indices;
    let selected = state.selected;
    let selected_families = state.selected_families;
    let raw_families = state.raw_families;
    let unsupported = state.unsupported;
    let mut vtables: Vec<ir::VTableDesc> = Vec::with_capacity(pending_vtable_specs.len());
    for (trait_id, concrete_ty, size, align_log2, methods_raw) in pending_vtable_specs {
        let mut methods = Vec::with_capacity(methods_raw.len());
        for (slot_idx, requires_mut, method_inst) in methods_raw {
            let callee = if extract::is_uninstantiated_callable(tcx, method_inst.def_id())
                && let Some(local_method) = method_inst.def_id().as_local()
            {
                body_indices
                    .get(&local_method.local_def_index.as_u32())
                    .copied()
                    .or_else(|| instance_body_indices.get(&method_inst).copied())
            } else {
                instance_body_indices.get(&method_inst).copied()
            };
            let Some(callee) = callee else {
                return Err(Failure::unsupported(format!(
                    "missing captured body index for vtable method `{}`",
                    extract::instance_path(tcx, method_inst)
                )));
            };
            methods.push(ir::VTableMethodEntry {
                slot_idx,
                callee,
                requires_mut,
            });
        }
        vtables.push(ir::VTableDesc {
            trait_id,
            concrete_ty,
            size,
            align_log2,
            methods,
        });
    }
    vtables.sort_by(|a, b| {
        a.trait_id
            .cmp(&b.trait_id)
            .then_with(|| format!("{:?}", a.concrete_ty).cmp(&format!("{:?}", b.concrete_ty)))
    });
    let mut bodies = Vec::with_capacity(state.raw_bodies.len());
    let mut extracted_ffi_exports = Vec::new();
    for (def, path, extracted) in state.raw_bodies {
        let instance_indices = extracted
            .instances()
            .iter()
            .map(|instance| {
                state.instance_indices.get(instance).copied().ok_or_else(|| {
                    format!(
                        "resolved body index missing for instance callee `{}`",
                        extract::instance_path(tcx, *instance)
                    )
                })
            })
            .collect::<Result<Vec<_>, String>>();
        let (body, ffi_export) = instance_indices
            .and_then(|indices| {
                extracted.resolve_with_vtables(&body_indices, &indices, vtables.clone())
            })
            .map_err(|reason| {
                Failure::unsupported_items(vec![ir::Unsupported {
                    def_id: def.as_local().map_or(0, |l| l.local_def_index.as_u32()),
                    path,
                    reason,
                }])
            })?;
        bodies.push(body);
        if let Some(export) = ffi_export {
            extracted_ffi_exports.push(export);
        }
    }
    // Belt-and-suspenders guard complementing `DefKind::ForeignMod`:
    // native-library link directives in crate metadata (such as item-less
    // `#[link(name = ...)]` blocks or `-l` flags) carry link-time obligations
    // unmodeled in the scalar profile. Calls into foreign functions still
    // require `--assume-stub` even when the directives are admitted.
    let pruned_native_libraries = check_extern_capabilities(
        matches!(scope, ir::Scope::SelectedUnit { .. })
            && requested_crate_type == ir::CrateType::Lib
            && stdlib_crate.is_none(),
        !declared_externs.is_empty(),
        args.allow_pruned_native_libraries,
        !tcx.native_libraries(LOCAL_CRATE).is_empty(),
        extern_cnums.iter().any(|&cnum| !tcx.native_libraries(cnum).is_empty()),
    )?;
    for body in &bodies {
        body.collect_enum_ids(&mut admitted_enum_ids);
        body.collect_struct_ids(&mut admitted_struct_ids);
    }
    check_admitted_nominal_collisions(tcx, "enum", &enum_ids, &admitted_enum_ids)?;
    check_admitted_nominal_collisions(tcx, "struct", &struct_ids, &admitted_struct_ids)?;
    collisions.check()?;
    collisions.check_shadowed_external_crates(tcx)?;
    // Synthetic structs (tuples and monomorphized sysroot structs such as
    // non-`usize` ranges lowered to structs) are not crate-local definitions;
    // refuse any key they share with another distinct synthetic struct or with
    // any local struct or enum definition.
    let mut synthetic_structs = Vec::new();
    for body in &bodies {
        body.collect_synthetic_structs(&mut synthetic_structs);
    }
    ir::check_synthetic_struct_ids(
        &synthetic_structs,
        &struct_ids.keys().copied().collect(),
        &enum_ids.keys().copied().collect(),
    )
    .map_err(Failure::unsupported)?;
    let mut synthetic_unions = Vec::new();
    for body in &bodies {
        body.collect_synthetic_unions(&mut synthetic_unions);
    }
    let union_reserved: BTreeSet<u32> = struct_ids
        .keys()
        .chain(enum_ids.keys())
        .copied()
        .chain(synthetic_structs.iter().map(|sty| sty.layout().id()))
        .collect();
    ir::check_synthetic_union_ids(&synthetic_unions, &union_reserved)
        .map_err(Failure::unsupported)?;
    // Generic crate-local enum instantiations (`extract::types` keys each by
    // its canonical instantiation) name no definition; refuse any id they
    // share with a local definition, a synthetic struct, or a different
    // instantiation or sysroot payload enum.
    let mut keyed_enums = Vec::new();
    for body in &bodies {
        body.collect_keyed_enums(&mut keyed_enums);
    }
    let reserved: BTreeSet<u32> = union_reserved
        .into_iter()
        .chain(synthetic_unions.iter().map(|uty| uty.layout().id()))
        .collect();
    ir::check_enum_instance_ids(&keyed_enums, &reserved).map_err(Failure::unsupported)?;
    // Defense in depth: confirm `rustc`'s logical environment still matches the
    // explicit `--env` map installed in `Callbacks::config`.
    if tcx.sess.opts.logical_env.len() != declared_env.len()
        || !declared_env.iter().all(|(k, v)| tcx.sess.opts.logical_env.get(k) == Some(v))
    {
        return Err(Failure::tool(
            "compiler logical environment diverged from declared --env bindings",
        ));
    }
    // The manifest binds file bytes, explicit flags, and explicitly declared
    // `--env KEY=VALUE` bindings, never ambient environment values. rustc
    // records "Environment variables accessed during the build and their values
    // when they exist"; `env!` and `option_env!` both insert
    // `(var, value.as_ref().ok().copied())`, so undeclared variables—present or
    // absent—are refused here while declared bindings are checked against the
    // exact value rustc observed.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/session.rs#L155-L159
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/env.rs#L54-L55
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/env.rs#L133-L134
    {
        let env_depinfo = tcx.sess.env_depinfo.borrow();
        check_env_depinfo(
            declared_env,
            env_depinfo
                .iter()
                .map(|(var, value)| (var.as_str(), value.as_ref().map(rustc_span::Symbol::as_str))),
        )?;
    }
    let reads = reads.lock().map_err(|_| Failure::tool("input read mutex poisoned"))?;
    // Cross-check rustc's input inventories against the loader instead of
    // assuming that installing a loader intercepted every source dependency.
    // Imported source-map entries describe precompiled dependency source;
    // authenticating that distribution belongs to the host, while local source
    // reads must all have records here. `is_imported` is
    // `self.src.is_none()`, and external crates "will have a `None` value as
    // `self.src`". `FileName` "Differentiates between real files and common
    // virtual files"; `local_path` returns "the path suitable for reading from
    // the file system on the local host, if this information exists."
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L2358-L2361
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L1934-L1936
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L505-L508
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L387-L394
    for file in tcx.sess.source_map().files().iter() {
        if file.is_imported() {
            continue;
        }
        let FileName::Real(real) = &file.name else {
            return Err(Failure::unsupported("non-file compiler source input is unsupported"));
        };
        let path = real
            .local_path()
            .ok_or_else(|| Failure::unsupported("source input lacks a local path"))?
            .canonicalize()
            .map_err(Failure::io)?;
        if !reads.files.contains_key(&path) {
            return Err(Failure::unsupported(format!(
                "source input bypassed read recording: {}",
                path.display()
            )));
        }
    }
    // SourceMap alone is insufficient: rustc also records "File paths accessed
    // during the build". Binary include inputs must have the same byte binding
    // as textual source, even when they have no source-map entry.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/session.rs#L158-L159
    for file in tcx.sess.file_depinfo.borrow().iter() {
        let path = Path::new(file.as_str()).canonicalize().map_err(Failure::io)?;
        if !reads.files.contains_key(&path) {
            return Err(Failure::unsupported(format!(
                "dependency input bypassed read recording: {}",
                path.display()
            )));
        }
    }
    check_current_inputs(&reads)?;
    let source_root = args.source_root.as_deref();
    let crate_root = crate::manifest_path(&args.crate_root, source_root)?;
    let mut declared_source_files: Vec<PathBuf> = args
        .source_file
        .iter()
        .map(|path| crate::manifest_path(path, source_root))
        .collect::<Result<_, _>>()?;
    declared_source_files.sort();
    let source_files = manifest_source_files(&reads, source_root)?;
    let program = ir::Program::try_new_with_options_mode_and_vtables(
        scope.clone(),
        profile.overflow_checks,
        requested_panic,
        has_local_panic_handler,
        aliasing_mode,
        bodies,
        vtables,
    )
    .map_err(Failure::unsupported)?;
    // Profile v2 admits `Assert` and `CoreCall` terminators, and Profile v1
    // admits primitive `Assert` terminators. Under `--stdlib-crate` the
    // captured crate defines the language items (the `panic_*` family among
    // them) that give `Assert` and `CoreCall` their behavior, so
    // `check_stdlib_capability` only covers `Assert`-free Profile v1 bodies
    // without runtime overflow checks.
    let has_assert = program.bodies().iter().any(|body| {
        body.blocks().iter().any(|block| matches!(block.terminator, ir::Terminator::Assert { .. }))
    });
    if stdlib_crate.is_some()
        && (program.mir_profile_version() != 1 || profile.overflow_checks || has_assert)
    {
        return Err(Failure::unsupported(
            "--stdlib-crate admits only Profile v1 bodies without \
             overflow checks or Assert terminators",
        ));
    }
    let (families_lean, families_shards, families_lean_sha256, families_shard_entries) =
        if raw_families.is_empty() {
            (None, Vec::new(), None, Vec::new())
        } else {
            let mut seen_slugs: BTreeMap<&str, &str> = BTreeMap::new();
            for (sf, (_, path, _)) in selected_families.iter().zip(&raw_families) {
                if let Some(prev_path) = seen_slugs.insert(sf.slug.as_str(), path.as_str()) {
                    return Err(Failure::unsupported(format!(
                        "generic family Lean slug collision `{}` between `{prev_path}` and `{path}`",
                        sf.slug
                    )));
                }
            }
            let pairs: Vec<(String, crate::family::FamilyBody)> = selected_families
                .iter()
                .zip(raw_families)
                .map(|(sf, (_, _, body))| (sf.slug.clone(), body))
                .collect();
            let (root_lean, shards) = crate::family::lean_emit::try_emit_lean_families_sharded(
                "CapturedFamilies",
                &pairs,
            )
            .map_err(Failure::unsupported)?;
            let root_sha = identity::sha256_bytes(root_lean.as_bytes());
            let entries: Vec<ir::FamilyShardEntry> = shards
                .iter()
                .map(|(idx, src)| ir::FamilyShardEntry {
                    module: format!("Families.Shard_{idx:03}"),
                    path: format!("Families/Shard_{idx:03}.lean"),
                    sha256: identity::sha256_bytes(src.as_bytes()),
                })
                .collect();
            (Some(root_lean), shards, Some(root_sha), entries)
        };
    let ffi_exports = crate::ffi_exports::assemble_manifest(
        tcx,
        &args.target,
        profile.pointer_bits,
        extracted_ffi_exports,
    )
    .map_err(Failure::unsupported)?;
    Ok(CaptureArtifacts {
        manifest: ir::Manifest {
            schema_version: ir::SCHEMA_VERSION,
            compiler: ir::Compiler {
                commit: ir::COMPILER_COMMIT,
                version: ir::COMPILER_VERSION,
                sysroot,
                rustc_sha256: verified_compiler.rustc_sha256.clone(),
                driver: verified_compiler.driver.clone(),
            },
            configuration: ir::Configuration {
                crate_root,
                crate_name: args.crate_name.clone(),
                crate_type: requested_crate_type,
                panic: requested_panic,
                edition: args.edition.clone(),
                target: args.target.clone(),
                cfg: args.cfg.clone(),
                env: declared_env.clone(),
                opt_level: profile.opt_level,
                debug_assertions: profile.debug_assertions,
                overflow_checks: profile.overflow_checks,
                mir_preserve_ub: profile.mir_preserve_ub,
                pointer_bits: profile.pointer_bits,
                endian: profile.endian,
                declared_source_files,
                stdlib_crate,
                allowed_unstable_features: args.allow_unstable_feature.clone(),
                observed_unstable_features: observed_features.manifest_unstable,
                incomplete_observed_unstable_features: observed_features.manifest_incomplete,
                stabilized_features_present: observed_features.manifest_stabilized,
                assumed_stubs: stub_index
                    .sorted_paths_with_visible_owners(tcx, &visible_param_owners),
                allow_foreign_exports: args.allow_foreign_exports,
                externs: declared_externs
                    .iter()
                    .map(|(name, ext)| (name.clone(), ext.sha256.clone()))
                    .collect(),
                pruned_native_libraries,
                experimental_tree_borrows: args.experimental_tree_borrows,
                concurrent: args.concurrent,
            },
            source_files,
            census,
            selected,
            selected_families,
            families_lean_sha256,
            families_shards: families_shard_entries,
            unsupported,
            program,
        },
        ffi_exports,
        families_lean,
        families_shards,
    })
}
