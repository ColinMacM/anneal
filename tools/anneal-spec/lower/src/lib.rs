// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lowers Rust-syntax Anneal specifications to `Spec.lean` and
//! `spec-surface.golden.json`.
//!
//! The surface language attaches to Rust code in two forms that share one
//! grammar: inert inline attributes (`#[cfg_attr(anneal, anneal::spec(...))]`)
//! and out-of-tree companion files (`anneal::external_spec! { ... }`). Both
//! lower deterministically to a declarative `Spec.lean` built on
//! `Trusted.Framework.MirEnvelopeSpec`, accompanied by
//! `spec-surface.golden.json`, which `cargo-anneal`'s `spec-preflight` and
//! target audit check like any hand-written specification. Nothing here is
//! trusted: a lowering bug can only produce a `Spec.lean` that reviewers read
//! and the auditor checks.

pub mod ast;
pub mod check;
pub mod closure;
pub mod diag;
mod emit;
pub mod emit_checks;
pub mod hint_sites;
pub mod hints;
pub mod parse;
pub mod safety_docs;

use std::collections::{BTreeMap, BTreeSet};

pub use closure::{CapturedBodySummary, CapturedProgramSummary, CapturedSignature, Scope};
pub use diag::{Diagnostic, SourceMap, SrcSpan};
pub use emit::Lowered;
use proc_macro2::Span;
pub use safety_docs::SafetyDocsPolicy;

/// One Rust input file.
pub struct Source {
    /// The path recorded in diagnostics and `spec_span_map.json`.
    pub label: String,
    pub text: String,
    /// The module path of the file within its crate (empty for the crate
    /// root or for companion files that only contain `external_spec!`).
    pub module: Vec<String>,
}

/// A diagnostic and the index of the [`Source`] it refers to.
pub struct LowerError {
    pub file: usize,
    pub diag: Diagnostic,
}

impl LowerError {
    pub fn render(&self, sources: &[Source]) -> String {
        let src = &sources[self.file];
        self.diag.render(&src.label, &SourceMap::new(&src.text))
    }

    pub fn render_warning(&self, sources: &[Source]) -> String {
        let src = &sources[self.file];
        self.diag.render_warning(&src.label, &SourceMap::new(&src.text))
    }
}

/// Derives a module path from a source path relative to the crate's `src/`
/// directory, following Rust's file layout (`a/b.rs` and `a/b/mod.rs` are
/// `a::b`; `lib.rs` and `main.rs` are the root).
pub fn module_path(rel: &str) -> Vec<String> {
    let rel = rel.strip_suffix(".rs").unwrap_or(rel);
    let mut parts: Vec<String> =
        rel.split('/').filter(|p| !p.is_empty()).map(String::from).collect();
    if parts.len() == 1 && (parts[0] == "lib" || parts[0] == "main") {
        parts.clear();
    }
    if parts.last().is_some_and(|p| p == "mod") {
        parts.pop();
    }
    parts
}

/// The layout of the lowering's output.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Format {
    /// `Spec.lean` in namespace `Spec`, plus `spec_span_map.json` and
    /// `spec-surface.golden.json`.
    #[default]
    V1,
    /// One span-free Lean module, `Specs/<crate>/<claim>.lean`, in namespace
    /// `Specs.<crate>.<claim>`, plus `spec-surface.golden.json`. It records no
    /// Rust source positions, so edits elsewhere in the Rust file leave it
    /// unchanged.
    V2Module,
    /// `Spec.lean` in namespace `Spec` targeting Profile v2 `SpecsV2` and
    /// `SafeContractV2` (`EffectMaskV2.noAbort` vs. `allowAbort := true`,
    /// signature pinning, direct `DefId` index binding when `capture` is given,
    /// and explicit non-vacuity checks), plus `spec_span_map.json`.
    V2Specs,
}

/// Target panic strategy for Profile v2 `--format v2-specs` lowering.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PanicStrategy {
    /// `--panic abort`: panics become `.aborted`; `may_unwind` is rejected.
    #[default]
    Abort,
    /// `--panic unwind`: `may_unwind` permits `.unwound`, `may_panic` permits
    /// both `.unwound` and `.aborted`, and `may_abort` permits `.aborted`.
    Unwind,
}

/// Which items to lower and how to write them.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Lower only these items (`rust-path-v1` paths without the scheme).
    pub targets: Vec<String>,
    /// Lower only the items whose claim ([`ast::SpecFn::claim_id`]) is this.
    pub claim: Option<String>,
    pub format: Format,
    /// Target panic strategy for `--format v2-specs` (defaults to
    /// [`PanicStrategy::Abort`]; ignored for legacy `v1` and `v2-module`).
    pub panic: PanicStrategy,
    /// The crate component of the `Format::V2Module` namespace.
    pub crate_slug: Option<String>,
    /// Verification scope recorded in `MirEnvelopeSpec.gaps` (defaults to
    /// [`Scope::Unit`]; must match `capture.scope` when `capture` is `Some`).
    pub scope: Scope,
    /// Optional `capture.json` summary used to resolve each specified item
    /// against captured `rust-path-v1::...` body identities (failing closed on
    /// unmatched or duplicate identities), bind resolved items directly by
    /// `DefId`, synthesize default UB-freedom entries for unannotated safe
    /// callees, reject unannotated `unsafe` callees, and—under
    /// [`Format::V2Specs`]—pin signatures/`isUnsafe` and reject `is_external`
    /// stubs.
    pub capture: Option<CapturedProgramSummary>,
    /// Enforcement level for byte-identical `/// # Safety` doc comments on
    /// functions with safety precondition clauses (`safety_requires`, or
    /// `requires` on `unsafe fn`; defaults to [`SafetyDocsPolicy::Error`]).
    pub safety_docs: SafetyDocsPolicy,
    /// Optional raw `capture.json` text used to extract captured CFG basic
    /// block layouts & successors when lowering `Hints.lean`.
    pub capture_raw_json: Option<String>,
    /// Optional `mir_span_map.json` table used for body-scoped ignored-hint
    /// verification and lowering of `Hints.lean`.
    pub hint_span_map: Option<hint_sites::HintSiteTable>,
    /// Additional `--hint-marker-path` canonical macro paths (for zero-dep
    /// crate-local shims such as `zerocopy::anneal_hints::loop_invariant`).
    pub hint_marker_paths: Vec<String>,
    /// Explicit `--hint-marker-verb <canonical_path>=<verb>` overrides.
    pub hint_marker_verbs: Vec<(String, ast::HintVerb)>,
    /// Optional `--expanded-specs` table for macro-generated hints with
    /// `expansion_depth > 1`.
    pub expanded_specs: Option<hints::ExpandedHintsTable>,
}

impl Options {
    fn hint_check_config(&self) -> parse::HintCheckConfig {
        let mut marker_paths: Vec<Vec<String>> = self
            .hint_marker_paths
            .iter()
            .map(|p| parse::HintCheckConfig::split_marker_path(p))
            .collect();
        for (p, _) in &self.hint_marker_verbs {
            let segs = parse::HintCheckConfig::split_marker_path(p);
            if !marker_paths.contains(&segs) {
                marker_paths.push(segs);
            }
        }
        parse::HintCheckConfig { marker_paths, marker_verbs: self.hint_marker_verbs.clone() }
    }

    fn selecting(&self) -> bool {
        !self.targets.is_empty() || self.claim.is_some()
    }

    /// Checks that the options are consistent, returning the Lean namespace
    /// the output is written in.
    pub fn validate(&self) -> Result<String, String> {
        self.validate_names().map(|(ns, _)| ns)
    }

    fn validate_names(&self) -> Result<(String, String), String> {
        if let Some(cap) = &self.capture {
            if !matches!(cap.mir_profile_version, 1 | 2) {
                return Err(format!(
                    "unsupported capture `mir_profile_version` {} (expected 1 or 2)",
                    cap.mir_profile_version
                ));
            }
            if self.format == Format::V2Specs && cap.mir_profile_version != 2 {
                return Err(format!(
                    "`--format v2-specs` requires a Profile v2 capture (`mir_profile_version` 2), \
                     got {}",
                    cap.mir_profile_version
                ));
            }
            if cap.scope != self.scope {
                return Err(format!(
                    "`Options::scope` ({:?}) conflicts with capture JSON scope ({:?})",
                    self.scope, cap.scope
                ));
            }
            if self.format == Format::V2Specs {
                if let Some(cap_panic) = cap.panic {
                    if cap_panic != self.panic {
                        return Err(format!(
                            "`Options::panic` ({:?}) conflicts with capture JSON panic ({:?})",
                            self.panic, cap_panic
                        ));
                    }
                }
            }
        }
        if self.hint_span_map.is_some() && self.capture_raw_json.is_none() {
            return Err("`--hint-span-map` requires `--capture-json` for CFG validation".into());
        }
        match self.format {
            Format::V1 | Format::V2Specs if self.crate_slug.is_some() => {
                Err("`--crate-slug` needs `--format v2-module`".into())
            }
            Format::V1 | Format::V2Specs => {
                let ns = check::SPEC_NAMESPACE.to_string();
                Ok((ns.clone(), ns))
            }
            Format::V2Module => {
                let (Some(slug), Some(claim)) = (&self.crate_slug, &self.claim) else {
                    return Err("`--format v2-module` needs `--crate-slug` and `--claim`".into());
                };
                for (what, id) in [("crate slug", slug), ("claim", claim)] {
                    if !parse::is_claim_ident(id) {
                        return Err(format!(
                            "`{}` is not a valid {what} for `--format v2-module`: use 1 to 64 \
                             ASCII letters, digits, and `_`, starting with a letter, other than \
                             a reserved Lean or Anneal name (give the item an explicit \
                             `claim = \"...\"` if its derived claim is not valid)",
                            id.escape_debug()
                        ));
                    }
                }
                // Escaped in syntax so that the generated Lean parses whatever
                // keywords are declared, paired with the un-escaped Lean
                // module identifier used in `request.json` and `Name.toString`.
                Ok((
                    format!("{}.«{slug}».«{claim}»", check::SPECS_ROOT),
                    format!("{}.{slug}.{claim}", check::SPECS_ROOT),
                ))
            }
        }
    }
}

/// One specified item, as reported by [`list_targets`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetInfo {
    /// The item's `rust-path-v1` path, without the scheme.
    pub target: String,
    /// The claim the item belongs to.
    pub claim: String,
    /// The index of the [`Source`] that specifies it.
    pub file: usize,
    /// Whether it is specified in `anneal::external_spec!` (rather than by
    /// an inline attribute).
    pub external: bool,
}

/// Parses, checks, and lowers `sources` into one specification unit.
pub fn lower(sources: &[Source]) -> Result<Lowered, Vec<LowerError>> {
    lower_with(sources, &Options::default())
}

/// Lists every item `sources` specify, sorted by path; `sources` may specify
/// no items at all.
///
/// The sources are parsed and their items collected as [`lower`] would, with
/// the same file-level checks, duplicate-target check, and claim-collision
/// check, but clauses are not type-checked: that happens when the unit that
/// owns an item lowers it, with that unit's own helpers.
pub fn list_targets(sources: &[Source]) -> Result<Vec<TargetInfo>, Vec<LowerError>> {
    let (fns, _, _) = collect(sources)?;
    Ok(fns
        .iter()
        .map(|f| TargetInfo {
            target: f.path.clone(),
            claim: f.claim_id(),
            file: f.file,
            external: f.external,
        })
        .collect())
}

type ResolvedCapturedBodies<'a> = Vec<(&'a CapturedBodySummary, &'a CapturedSignature)>;

struct CaptureResolution<'a> {
    scope: Scope,
    /// Resolved 0-based `DefId` in `Captured.program.bodies`, parallel to
    /// `fns`.
    resolved_def_ids: Vec<Option<usize>>,
    /// Captured signature for each item in `fns` (used to pin exact
    /// `StructLayout` for struct signatures under `v2-specs`, `v1`, and
    /// `v2-module`).
    resolved_sigs: Vec<Option<&'a CapturedSignature>>,
    safe_callees: ResolvedCapturedBodies<'a>,
    external_stubs: ResolvedCapturedBodies<'a>,
}

fn format_unmatched_identity_help(
    spec_path: &str,
    bodies_by_id: &BTreeMap<&str, &CapturedBodySummary>,
) -> String {
    if let Some(stripped) = spec_path.strip_prefix("crate::") {
        let candidate = format!("rust-path-v1::{stripped}");
        if bodies_by_id.contains_key(candidate.as_str()) {
            return format!(
                "captured bodies use `rust-path-v1::<path>` without a leading `crate::`; \
                 did you mean `target = \"{stripped}\"`?"
            );
        }
    }
    let leaf = spec_path.rsplit("::").next().unwrap_or(spec_path);
    let suffix_matches: Vec<&str> = bodies_by_id
        .keys()
        .filter_map(|id| {
            let short = id.strip_prefix("rust-path-v1::").unwrap_or(id);
            (short == leaf || short.ends_with(&format!("::{leaf}"))).then_some(short)
        })
        .take(3)
        .collect();
    if !suffix_matches.is_empty() {
        let listed = suffix_matches.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", ");
        return format!(
            "captured bodies with matching item name: {listed} \
             (use `target = \"<path>\"` without the `rust-path-v1::` scheme)"
        );
    }
    if bodies_by_id.is_empty() {
        return "capture manifest contains 0 bodies".into();
    }
    let sample: Vec<&str> = bodies_by_id.keys().copied().take(5).collect();
    let suffix = if bodies_by_id.len() > sample.len() {
        format!(" (and {} more)", bodies_by_id.len() - sample.len())
    } else {
        String::new()
    };
    format!(
        "available captured identities: {}{suffix}",
        sample.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", ")
    )
}

fn resolve_capture_bodies<'a>(
    fns: &[(&ast::SpecFn, check::LoweredFn)],
    structs: &ast::StructTable,
    opts: &'a Options,
) -> Result<CaptureResolution<'a>, Vec<LowerError>> {
    let Some(cap) = &opts.capture else {
        if opts.format != Format::V2Specs {
            let mut errors = Vec::new();
            for (f, _) in fns {
                if emit::has_struct_sig(f) {
                    errors.push(LowerError {
                        file: f.file,
                        diag: Diagnostic::new(
                            "E_ANNEAL_UNSUPPORTED_TYPE",
                            f.sig_span,
                            format!(
                                "struct signature on `{}` requires Profile v2 `--capture-json` \
                                 under `--format v1`/`v2-module`",
                                f.path
                            ),
                        )
                        .help(
                            "pass a Profile v2 `--capture-json` manifest to supply `rustc`'s \
                             `StructLayout`, or use `--format v2-specs`",
                        ),
                    });
                }
            }
            if !errors.is_empty() {
                return Err(errors);
            }
        }
        return Ok(CaptureResolution {
            scope: opts.scope,
            resolved_def_ids: vec![None; fns.len()],
            resolved_sigs: vec![None; fns.len()],
            safe_callees: Vec::new(),
            external_stubs: Vec::new(),
        });
    };

    let mut errors = Vec::new();
    if opts.format != Format::V2Specs && cap.mir_profile_version != 2 {
        for (f, _) in fns {
            if emit::has_struct_sig(f) {
                errors.push(LowerError {
                    file: f.file,
                    diag: Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        f.sig_span,
                        format!(
                            "struct signature on `{}` requires a Profile v2 capture \
                             (`mir_profile_version` 2), got {}",
                            f.path, cap.mir_profile_version
                        ),
                    )
                    .help(
                        "pass a Profile v2 `--capture-json` manifest, or use `--format v2-specs`",
                    ),
                });
            }
        }
        if !errors.is_empty() {
            return Err(errors);
        }
    }
    let mut bodies_by_id: BTreeMap<&str, &CapturedBodySummary> = BTreeMap::new();
    for body in &cap.bodies {
        if bodies_by_id.insert(body.identity.as_str(), body).is_some() {
            errors.push(LowerError {
                file: 0,
                diag: Diagnostic::new(
                    "E_ANNEAL_DUPLICATE_CAPTURE_IDENTITY",
                    Span::call_site(),
                    format!(
                        "capture manifest contains duplicate body identity `{}`",
                        body.identity
                    ),
                )
                .help("every body in `Captured.program.bodies` must have a unique identity"),
            });
        }
    }

    let mut resolved_def_ids = Vec::with_capacity(fns.len());
    let mut resolved_sigs = Vec::with_capacity(fns.len());
    let mut annotated_ids = BTreeSet::new();
    for (f, _) in fns {
        let full_id = format!("rust-path-v1::{}", f.path);
        match bodies_by_id.get(full_id.as_str()) {
            None => {
                let help = format_unmatched_identity_help(&f.path, &bodies_by_id);
                errors.push(LowerError {
                    file: f.file,
                    diag: Diagnostic::new(
                        "E_ANNEAL_UNMATCHED_SPEC_IDENTITY",
                        f.sig_span,
                        format!(
                            "specification target `{full_id}` matched 0 bodies in capture \
                             manifest; an unmatched identity would make the specification vacuous"
                        ),
                    )
                    .help(help),
                });
                resolved_def_ids.push(None);
                resolved_sigs.push(None);
            }
            Some(body) => {
                annotated_ids.insert(full_id);
                let mut matched_sig = None;
                let check_sig = !body.is_external
                    && (opts.format == Format::V2Specs || emit::has_struct_sig(f));
                if check_sig {
                    if body.is_unsafe != f.is_unsafe {
                        errors.push(LowerError {
                            file: f.file,
                            diag: Diagnostic::new(
                                "E_ANNEAL_SIGNATURE_MISMATCH",
                                f.sig_span,
                                format!(
                                    "specification for `{}` declares `is_unsafe = {}`, but \
                                     captured body has `is_unsafe = {}`",
                                    f.path, f.is_unsafe, body.is_unsafe
                                ),
                            )
                            .help("match the captured function's `unsafe` qualifier"),
                        });
                    }
                    match &body.signature {
                        Ok(sig) if !sig.matches_spec(f, structs) => {
                            let (expected_params, expected_ret): (Vec<String>, String) =
                                if emit::has_struct_sig(f) {
                                    (
                                        f.params
                                            .iter()
                                            .map(|p| p.ty.describe_with(structs))
                                            .collect(),
                                        f.ret.describe_with(structs),
                                    )
                                } else {
                                    (
                                        f.params.iter().map(|p| emit::mir_ty(p.ty)).collect(),
                                        emit::mir_ty(f.ret),
                                    )
                                };
                            errors.push(LowerError {
                                file: f.file,
                                diag: Diagnostic::new(
                                    "E_ANNEAL_SIGNATURE_MISMATCH",
                                    f.sig_span,
                                    format!(
                                        "specification signature for `{}` (params `[{}]`, ret \
                                         `{expected_ret}`) does not match captured body \
                                         (params `[{}]`, ret `{}`)",
                                        f.path,
                                        expected_params.join(", "),
                                        sig.params_lean.join(", "),
                                        sig.ret_lean
                                    ),
                                )
                                .help(
                                    "align parameter types and return type with the captured \
                                     function signature",
                                ),
                            });
                        }
                        Ok(sig) => {
                            matched_sig = Some(sig);
                        }
                        Err(msg) => {
                            errors.push(LowerError {
                                file: f.file,
                                diag: Diagnostic::new(
                                    "E_ANNEAL_UNSUPPORTED_CAPTURE_TYPE",
                                    f.sig_span,
                                    msg.clone(),
                                ),
                            });
                        }
                    }
                }
                resolved_def_ids.push(if body.is_external { None } else { Some(body.def_id) });
                resolved_sigs.push(matched_sig);
            }
        }
    }

    let need_envelope_callees = opts.format != Format::V2Specs;
    let mut safe_callees = Vec::new();
    let mut external_stubs = Vec::new();
    for body in &cap.bodies {
        if body.is_external {
            let short = body.identity.strip_prefix("rust-path-v1::").unwrap_or(&body.identity);
            if annotated_ids.contains(&body.identity) {
                errors.push(LowerError {
                    file: 0,
                    diag: Diagnostic::new(
                        "E_ANNEAL_STUB_SPEC_CONFLICT",
                        Span::call_site(),
                        format!(
                            "captured external stub `{short}` cannot also carry an `anneal::spec` \
                             contract; `BodySatisfiesEntry` requires non-external bodies"
                        ),
                    )
                    .help(
                        "remove `#[anneal::spec]` / `external_spec!` for this stubbed item, or \
                         remove `--assume-stub` / `#[anneal::assume_stub]`",
                    ),
                });
                continue;
            }
            if opts.format == Format::V2Specs {
                errors.push(LowerError {
                    file: 0,
                    diag: Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_EXTERNAL_STUB",
                        Span::call_site(),
                        format!(
                            "captured external stub `{short}` is not supported by `--format \
                             v2-specs` (`ProgramVerifiedV2` requires non-external bodies)"
                        ),
                    )
                    .help(
                        "use `--format v1` or `--format v2-module` (`MirEnvelopeSpec`) for \
                         captures with assumed external stubs",
                    ),
                });
                continue;
            }
            if need_envelope_callees {
                match &body.signature {
                    Ok(sig) => external_stubs.push((body, sig)),
                    Err(msg) => errors.push(LowerError {
                        file: 0,
                        diag: Diagnostic::new(
                            "E_ANNEAL_UNSUPPORTED_CAPTURE_TYPE",
                            Span::call_site(),
                            msg.clone(),
                        ),
                    }),
                }
            }
            continue;
        }
        if annotated_ids.contains(&body.identity) {
            continue;
        }
        if body.is_unsafe {
            let short = body.identity.strip_prefix("rust-path-v1::").unwrap_or(&body.identity);
            errors.push(LowerError {
                file: 0,
                diag: Diagnostic::new(
                    "E_ANNEAL_UNANNOTATED_UNSAFE_CALLEE",
                    Span::call_site(),
                    format!(
                        "captured `unsafe` body `{short}` has no `anneal::spec` contract; \
                         `unsafe` callees cannot receive an implicit contract"
                    ),
                )
                .help(
                    "add an explicit `#[cfg_attr(anneal, anneal::spec(...))]` or `external_spec!` \
                     entry",
                ),
            });
        } else if need_envelope_callees {
            match &body.signature {
                Ok(sig) => safe_callees.push((body, sig)),
                Err(msg) => errors.push(LowerError {
                    file: 0,
                    diag: Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_CAPTURE_TYPE",
                        Span::call_site(),
                        msg.clone(),
                    ),
                }),
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(CaptureResolution {
        scope: cap.scope,
        resolved_def_ids,
        resolved_sigs,
        safe_callees,
        external_stubs,
    })
}

#[allow(clippy::too_many_arguments)]
fn maybe_lower_hints(
    sources: &[Source],
    opts: &Options,
    spec_import_module: &str,
    hints_namespace: &str,
    helpers: &BTreeMap<String, check::HelperSig>,
    hint_local_helpers_lean: &str,
    fns: &[ast::SpecFn],
    selected_bodies: Option<&BTreeSet<String>>,
) -> Result<Option<String>, Vec<LowerError>> {
    let Some(table) = &opts.hint_span_map else {
        return Ok(None);
    };
    let cfgs = if let Some(cap_raw) = &opts.capture_raw_json {
        let cfgs = hint_sites::body_cfgs_from_capture_json(cap_raw).map_err(|e| {
            vec![LowerError {
                file: 0,
                diag: Diagnostic::new(
                    "E_ANNEAL_INVALID_CAPTURE_JSON",
                    Span::call_site(),
                    e.to_string(),
                ),
            }]
        })?;
        let layouts: BTreeMap<String, hint_sites::BodyBlockLayout> = cfgs
            .iter()
            .map(|(k, v)| {
                (
                    k.clone(),
                    hint_sites::BodyBlockLayout { block_stmt_counts: v.block_stmt_counts.clone() },
                )
            })
            .collect();
        table.bind_to_bodies(&layouts).map_err(|e| {
            vec![LowerError {
                file: 0,
                diag: Diagnostic::new(
                    "E_ANNEAL_INVALID_HINT_SPAN_MAP",
                    Span::call_site(),
                    e.to_string(),
                ),
            }]
        })?;
        cfgs
    } else {
        BTreeMap::new()
    };
    let hint_cfg = opts.hint_check_config();
    hints::lower_hints_lean(
        sources,
        table,
        &cfgs,
        &hint_cfg,
        opts.expanded_specs.as_ref(),
        spec_import_module,
        hints_namespace,
        opts.format == Format::V2Module,
        helpers,
        hint_local_helpers_lean,
        fns,
        selected_bodies,
    )
    .map(Some)
    .map_err(|ds| ds.into_iter().map(|(file, diag)| LowerError { file, diag }).collect())
}

/// Parses, checks, and lowers the items of `sources` that `opts` selects.
///
/// File-level soundness checks (Rust syntax, `cfg(anneal)` misuse, unread
/// `anneal::` paths, duplicate targets, claim collisions, and `--safety-docs`
/// checks on items whose clauses parsed cleanly) still run across `sources`.
/// When `--claim` or `--target` selection is active, only the selected items
/// and the `#[anneal::pure]` helpers they transitively reach are type-checked
/// and lowered, so unselected items in other claims (even with unsupported
/// types, clauses, or expressions) do not block lowering. Without a selection,
/// every item and helper is checked and the output is exactly [`lower`]'s.
pub fn lower_with(sources: &[Source], opts: &Options) -> Result<Lowered, Vec<LowerError>> {
    let (namespace, lean_module) = opts.validate_names().map_err(|msg| {
        vec![LowerError {
            file: 0,
            diag: Diagnostic::new("E_ANNEAL_INVALID_OPTIONS", Span::call_site(), msg),
        }]
    })?;
    let hint_cfg = opts.hint_check_config();
    let (fns, mut helpers, structs) =
        collect_with_hints(sources, opts.hint_span_map.as_ref(), &hint_cfg)?;
    let hints_ns = if opts.format == Format::V2Module {
        format!("{namespace}.{}", check::HINTS_NAMESPACE)
    } else {
        check::HINTS_NAMESPACE.to_string()
    };
    let module_path = match (&opts.format, &opts.crate_slug, &opts.claim) {
        (Format::V2Module, Some(slug), Some(claim)) => {
            Some(format!("{}/{slug}/{claim}.lean", check::SPECS_ROOT))
        }
        _ => None,
    };
    if !opts.selecting() {
        let a = analyze_all(
            fns,
            helpers,
            structs,
            &namespace,
            &BTreeMap::new(),
            (opts.format, opts.panic),
        )?;
        if a.fns.is_empty() {
            return Err(vec![LowerError {
                file: 0,
                diag: Diagnostic::new(
                    "E_ANNEAL_EMPTY_UNIT",
                    Span::call_site(),
                    "no `anneal::spec` items were found",
                ),
            }]);
        }
        let (safety_doc_warnings, safety_doc_errors) =
            safety_docs::check_all_with(&a.fns, sources, opts.safety_docs, &a.structs);
        if !safety_doc_errors.is_empty() {
            return Err(safety_doc_errors);
        }
        let helpers: Vec<_> =
            a.helper_bodies.iter().map(|(i, b)| (&a.helpers[*i], b.clone())).collect();
        let fns: Vec<_> = a.fns.iter().zip(a.lowered_fns).collect();
        let res = resolve_capture_bodies(&fns, &a.structs, opts)?;
        let hints_lean =
            maybe_lower_hints(sources, opts, &lean_module, &hints_ns, &a.sigs, "", &a.fns, None)?;
        let mut lowered = emit::emit(
            sources,
            &a.structs,
            &helpers,
            &fns,
            &res.resolved_def_ids,
            &res.resolved_sigs,
            &res.safe_callees,
            &res.external_stubs,
            opts.capture.as_ref(),
            opts.format,
            res.scope,
            &a.runtime,
            &namespace,
            &lean_module,
            module_path,
            opts.safety_docs != SafetyDocsPolicy::Allow,
        );
        lowered.warnings = safety_doc_warnings;
        if hints_lean.is_some() {
            lowered.hints_path = Some(match &lowered.module_path {
                Some(path) => format!("{}/Hints.lean", path.strip_suffix(".lean").unwrap_or(path)),
                None => "Hints.lean".to_string(),
            });
        }
        lowered.hints_lean = hints_lean;
        return Ok(lowered);
    }

    if fns.is_empty() {
        return Err(vec![LowerError {
            file: 0,
            diag: Diagnostic::new(
                "E_ANNEAL_EMPTY_UNIT",
                Span::call_site(),
                "no `anneal::spec` items were found",
            ),
        }]);
    }

    let selected = select(&fns, opts)?;
    let mut selected_bodies: BTreeSet<String> =
        selected.iter().map(|f| format!("rust-path-v1::{}", f.path)).collect();
    if let Some(cap) = &opts.capture {
        let all_annotated: BTreeSet<String> =
            fns.iter().map(|f| format!("rust-path-v1::{}", f.path)).collect();
        for body in &cap.bodies {
            if !body.is_external && !body.is_unsafe && !all_annotated.contains(&body.identity) {
                selected_bodies.insert(body.identity.clone());
            }
        }
    }

    let mut errors = Vec::new();
    for f in &selected {
        for d in &f.deferred_errors {
            errors.push(LowerError { file: f.file, diag: d.clone() });
        }
    }

    // The helpers the selected specification items reach, directly or through
    // other helpers. Computed strictly from spec clauses (never in-body hints)
    // so `Spec.lean`, `spec-surface.golden.json`, and `spec_span_map.json`
    // remain byte-for-byte invariant under `--hint-span-map`.
    helpers.sort_by(|a, b| a.name.cmp(&b.name));
    let by_name = index_helpers_by_name(&helpers);
    let mut reached = vec![false; helpers.len()];
    let mut dup_reported: BTreeSet<&str> = BTreeSet::new();
    expand_helper_cone(
        direct_spec_calls(&selected),
        &helpers,
        &by_name,
        None,
        &mut reached,
        &mut dup_reported,
        &mut errors,
    );

    // Any `#[anneal::pure]` helpers reachable only from in-body proof hints
    // are emitted locally inside `Hints.lean` (`namespace Hints`), keeping
    // `Spec.lean` and `spec-surface.golden.json` 100% hint-free.
    let mut hint_reached = vec![false; helpers.len()];
    if let Some(table) = &opts.hint_span_map {
        let mut hint_pending = Vec::new();
        hints::collect_hint_helper_calls(
            sources,
            table,
            &hint_cfg,
            opts.expanded_specs.as_ref(),
            &selected_bodies,
            &mut hint_pending,
        );
        expand_helper_cone(
            hint_pending,
            &helpers,
            &by_name,
            Some(&reached),
            &mut hint_reached,
            &mut dup_reported,
            &mut errors,
        );
    }

    for (i, h) in helpers.iter().enumerate() {
        if reached[i] || hint_reached[i] {
            for d in &h.deferred_errors {
                errors.push(LowerError { file: h.file, diag: d.clone() });
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    let (safety_doc_warnings, safety_doc_errors) = safety_docs::check_iter_with(
        fns.iter().filter(|f| f.deferred_errors.is_empty()),
        sources,
        opts.safety_docs,
        &structs,
    );
    if !safety_doc_errors.is_empty() {
        return Err(safety_doc_errors);
    }

    let active: Vec<bool> = reached.iter().zip(&hint_reached).map(|(&r, &hr)| r || hr).collect();
    let order = helper_order_subset(&helpers, &active).map_err(|e| vec![e])?;

    let mut sigs = BTreeMap::new();
    for &i in order.iter().filter(|&&i| reached[i]) {
        let h = &helpers[i];
        sigs.insert(
            h.name.clone(),
            check::HelperSig {
                lean_name: check::helper_lean_name(&namespace, &h.name),
                params: h.params.iter().map(|p| p.ty).collect(),
                ret: h.ret,
            },
        );
    }

    // Lower the selection with fresh `Uses`, so the runtime definitions
    // emitted are exactly the ones the selection references.
    let runtime = check::Uses::default();
    let mut helper_bodies = Vec::new();
    let mut hint_sigs = BTreeMap::new();
    for &i in order.iter().filter(|&&i| reached[i]) {
        let h = &helpers[i];
        if let Some(sig) = sigs.get(&h.name) {
            hint_sigs.insert(
                h.name.clone(),
                check::HelperSig {
                    lean_name: sig.lean_name.clone(),
                    params: sig.params.clone(),
                    ret: sig.ret,
                },
            );
        }
        match check::lower_helper_with(h, &sigs, &structs, &namespace, &runtime) {
            Ok(body) => helper_bodies.push((h, body)),
            Err(d) => errors.push(LowerError { file: h.file, diag: d }),
        }
    }
    let mut hint_local_helpers_lean = String::new();
    if opts.hint_span_map.is_some() {
        for &i in order.iter().filter(|&&i| hint_reached[i]) {
            let h = &helpers[i];
            hint_sigs.insert(
                h.name.clone(),
                check::HelperSig {
                    lean_name: check::helper_lean_name(&hints_ns, &h.name),
                    params: h.params.iter().map(|p| p.ty).collect(),
                    ret: h.ret,
                },
            );
        }
        let hint_runtime = check::Uses::default();
        let mut hint_only_bodies = Vec::new();
        for &i in order.iter().filter(|&&i| hint_reached[i]) {
            let h = &helpers[i];
            match check::lower_helper_with(h, &hint_sigs, &structs, &hints_ns, &hint_runtime) {
                Ok(body) => hint_only_bodies.push((h, body)),
                Err(d) => errors.push(LowerError { file: h.file, diag: d }),
            }
        }
        hint_local_helpers_lean.push_str(&emit::format_hint_runtime_defs(&hint_runtime));
        hint_local_helpers_lean.push_str(&emit::format_pure_helpers(&hint_only_bodies));
    }
    let mut lowered_fns = Vec::new();
    for f in selected {
        match check::lower_fn_with_mode(
            f,
            &sigs,
            &structs,
            &namespace,
            &runtime,
            opts.format,
            opts.panic,
        ) {
            Ok(l) => lowered_fns.push((f, l)),
            Err(ds) => errors.extend(ds.into_iter().map(|d| LowerError { file: f.file, diag: d })),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let res = resolve_capture_bodies(&lowered_fns, &structs, opts)?;
    let selected_owned: Vec<ast::SpecFn> = lowered_fns.iter().map(|(f, _)| (*f).clone()).collect();
    let hints_lean = maybe_lower_hints(
        sources,
        opts,
        &lean_module,
        &hints_ns,
        &hint_sigs,
        &hint_local_helpers_lean,
        &selected_owned,
        Some(&selected_bodies),
    )?;
    let mut lowered = emit::emit(
        sources,
        &structs,
        &helper_bodies,
        &lowered_fns,
        &res.resolved_def_ids,
        &res.resolved_sigs,
        &res.safe_callees,
        &res.external_stubs,
        opts.capture.as_ref(),
        opts.format,
        res.scope,
        &runtime,
        &namespace,
        &lean_module,
        module_path,
        opts.safety_docs != SafetyDocsPolicy::Allow,
    );
    lowered.warnings = safety_doc_warnings;
    if hints_lean.is_some() {
        lowered.hints_path = Some(match &lowered.module_path {
            Some(path) => format!("{}/Hints.lean", path.strip_suffix(".lean").unwrap_or(path)),
            None => "Hints.lean".to_string(),
        });
    }
    lowered.hints_lean = hints_lean;
    Ok(lowered)
}

/// The items `opts` selects from `fns`, in `fns`' order.
fn select<'a>(
    fns: &'a [ast::SpecFn],
    opts: &Options,
) -> Result<Vec<&'a ast::SpecFn>, Vec<LowerError>> {
    let err = |code: &'static str, msg: String| LowerError {
        file: 0,
        diag: Diagnostic::new(code, Span::call_site(), msg),
    };
    let mut errors = Vec::new();
    for t in &opts.targets {
        match fns.iter().find(|f| &f.path == t) {
            None => errors.push(err("E_ANNEAL_UNKNOWN_TARGET", format!("no item specifies `{t}`"))),
            Some(f) => {
                if let Some(c) = opts.claim.as_ref().filter(|c| **c != f.claim_id()) {
                    errors.push(err(
                        "E_ANNEAL_UNKNOWN_TARGET",
                        format!("`{t}` belongs to claim `{}`, not `{c}`", f.claim_id()),
                    ));
                }
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let selected: Vec<_> = fns
        .iter()
        .filter(|f| opts.targets.is_empty() || opts.targets.contains(&f.path))
        .filter(|f| opts.claim.as_ref().is_none_or(|c| *c == f.claim_id()))
        .collect();
    if selected.is_empty() {
        let c = opts.claim.as_deref().unwrap_or_default();
        return Err(vec![err("E_ANNEAL_EMPTY_CLAIM", format!("no item belongs to claim `{c}`"))]);
    }
    Ok(selected)
}

/// Every item and helper of a set of sources, checked and lowered
/// (full-file mode).
struct Analysis {
    /// Sorted by name.
    helpers: Vec<ast::PureFn>,
    sigs: BTreeMap<String, check::HelperSig>,
    /// `(index into helpers, body)` in topological order.
    helper_bodies: Vec<(usize, String)>,
    /// Sorted by path.
    fns: Vec<ast::SpecFn>,
    /// Parallel to `fns`.
    lowered_fns: Vec<check::LoweredFn>,
    structs: ast::StructTable,
    runtime: check::Uses,
}

/// Checked selection returned to `emit_checks`.
pub(crate) struct EmitChecksAnalysis {
    /// Every specified item path collected across all input sources (including
    /// unselected items), used to verify quantifier path resolution.
    pub all_paths: BTreeSet<String>,
    /// Selected items, sorted by path.
    pub selected_fns: Vec<ast::SpecFn>,
    /// Helpers transitively reachable from `selected_fns`, in topological
    /// call order.
    pub helpers: Vec<ast::PureFn>,
}

/// Parses `sources` and collects their items (sorted by path) and helpers,
/// rejecting file-level misuse, duplicate targets, and colliding claims.
fn collect(
    sources: &[Source],
) -> Result<(Vec<ast::SpecFn>, Vec<ast::PureFn>, ast::StructTable), Vec<LowerError>> {
    collect_with_hints(sources, None, &parse::HintCheckConfig::default())
}

fn collect_with_hints(
    sources: &[Source],
    hint_span_map: Option<&hint_sites::HintSiteTable>,
    hint_cfg: &parse::HintCheckConfig,
) -> Result<(Vec<ast::SpecFn>, Vec<ast::PureFn>, ast::StructTable), Vec<LowerError>> {
    let mut errors = Vec::new();
    let mut fns = Vec::new();
    let mut helpers = Vec::new();
    let mut structs = ast::StructTable::default();
    for (i, src) in sources.iter().enumerate() {
        let file = match syn::parse_file(&src.text) {
            Ok(f) => f,
            Err(e) => {
                errors.push(LowerError { file: i, diag: e.into() });
                continue;
            }
        };
        let stream: proc_macro2::TokenStream = src.text.parse().expect("parsed by syn above");
        for span in parse::cfg_anneal_misuse(stream.clone()) {
            let diag = Diagnostic::new(
                "E_ANNEAL_BARE_OR_COMPOUND_CFG",
                span,
                "the `anneal` cfg may only enable `anneal::` specification attributes, and the \
                 identifier `anneal` is reserved for that use",
            )
            .help(
                "write `#[cfg_attr(anneal, anneal::spec(..))]`, `#[cfg_attr(anneal, \
                 anneal::pure)]`, `#[cfg_attr(anneal, anneal::model(..))]`, or \
                 `#[cfg_attr(anneal, anneal::invariant(..))]`; code that is compiled only under \
                 `anneal` would make the specified crate differ from the built one",
            );
            errors.push(LowerError { file: i, diag });
        }
        let mut c = parse::Collected::default();
        if let Err(d) =
            parse::collect_items_with_structs(&file.items, &src.module, i, &mut structs, &mut c)
        {
            errors.push(LowerError { file: i, diag: d });
            continue;
        }
        let (captured_bodies, handled_call_sites, handled_inv_spans, check_body_coverage) =
            match hint_span_map {
                Some(table) => {
                    let bodies: Vec<(u32, u32)> = table
                        .captured_body_spans()
                        .iter()
                        .filter(|b| hints::find_source_for_file(sources, &b.file) == Some(i))
                        .map(|b| (b.lo, b.hi))
                        .collect();
                    let handled_cs: Vec<(u32, u32)> = table
                        .sites()
                        .iter()
                        .filter(|s| {
                            hints::find_source_for_file(sources, &s.call_site.file) == Some(i)
                        })
                        .map(|s| (s.call_site.lo, s.call_site.hi))
                        .collect();
                    let handled_inv: Vec<(u32, u32)> = table
                        .sites()
                        .iter()
                        .filter(|s| {
                            hints::find_source_for_file(sources, &s.hint_invocation_span.file)
                                == Some(i)
                        })
                        .map(|s| (s.hint_invocation_span.lo, s.hint_invocation_span.hi))
                        .collect();
                    let check_cov =
                        table.schema_version() >= hint_sites::MIR_SPAN_MAP_SCHEMA_VERSION_V2;
                    (bodies, handled_cs, handled_inv, check_cov)
                }
                None => (Vec::new(), Vec::new(), Vec::new(), false),
            };
        let sm = diag::SourceMap::new(&src.text);
        let handled_inv_offsets =
            parse::collect_handled_hint_byte_offsets(&src.text, &handled_inv_spans);
        for (span, code) in parse::ignored_anneal_paths(stream.clone(), &c.handled) {
            if code == "E_ANNEAL_IGNORED_ATTRIBUTE" {
                let start_byte = sm.span(span).start_byte;
                if handled_inv_offsets.contains(&start_byte) {
                    continue;
                }
            }
            let diag = if code == "E_ANNEAL_UNSUPPORTED_IMPORT" {
                Diagnostic::new(code, span, "importing or renaming `anneal` is not supported")
                    .help("write attributes with their full `anneal::` path")
            } else if code == "E_ANNEAL_FORBIDDEN_ASSUME_HINT" {
                Diagnostic::new(code, span, "`anneal::assume!` is forbidden in proof hints")
                    .help("prove the property or use item-level `#[anneal::assume_stub(reason = \"...\")]`")
            } else if code == "E_ANNEAL_RETIRED_ATTRIBUTE" {
                Diagnostic::new(code, span, "retired `anneal::` attribute")
                    .help("use `spec`, `pure`, `model`, or `invariant` (with `vacuous_ok = \"...\"` / `footprint = |self| E` clauses)")
            } else if code == "E_ANNEAL_RETIRED_HINT_MACRO" {
                Diagnostic::new(code, span, "retired `anneal::` hint macro").help(
                    "use `loop_invariant!(P, decreases: R)` or `proof_assert!(P, by { ... })`",
                )
            } else if code == "E_ANNEAL_UNKNOWN_HINT_MACRO" {
                Diagnostic::new(code, span, "unknown `anneal::` hint macro")
                    .help("use one of `loop_invariant!`, `proof_assert!`, or `snapshot!`")
            } else {
                Diagnostic::new(
                    code,
                    span,
                    "this `anneal::` item is not in a position `anneal-spec-lower` reads",
                )
                .help(
                    "write `#[anneal::...]` or `#[cfg_attr(anneal, anneal::...)]` on a free \
                     function, impl method, struct, enum, or trait, and `anneal::external_spec!` \
                     at module level",
                )
            };
            errors.push(LowerError { file: i, diag });
        }
        for diag in parse::check_hints_in_source(
            stream,
            &src.text,
            &captured_bodies,
            &handled_call_sites,
            &handled_inv_spans,
            hint_cfg,
            check_body_coverage,
        ) {
            errors.push(LowerError { file: i, diag });
        }
        fns.extend(c.fns.into_iter().map(|mut f| {
            f.file = i;
            f
        }));
        helpers.extend(c.helpers.into_iter().map(|mut h| {
            h.file = i;
            h
        }));
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    fns.sort_by(|a, b| a.path.cmp(&b.path));
    for w in fns.windows(2) {
        if w[0].path == w[1].path {
            errors.push(LowerError {
                file: w[1].file,
                diag: Diagnostic::new(
                    "E_ANNEAL_DUPLICATE_TARGET",
                    w[1].sig_span,
                    format!("`{}` is specified more than once", w[1].path),
                ),
            });
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    // A derived claim names one item, so it may not coincide with another
    // item's derived claim (`a::b` and `a__b`) or with an explicit claim.
    let mut claims: BTreeMap<String, (Vec<&ast::SpecFn>, bool)> = BTreeMap::new();
    for f in &fns {
        let entry = claims.entry(f.claim_id()).or_default();
        if f.claim.is_some() {
            entry.1 = true;
        } else {
            entry.0.push(f);
        }
    }
    for (claim, (derived, explicit)) in &claims {
        if derived.len() + usize::from(*explicit) > 1 {
            for f in derived {
                errors.push(LowerError {
                    file: f.file,
                    diag: Diagnostic::new(
                        "E_ANNEAL_CLAIM_COLLISION",
                        f.sig_span,
                        format!(
                            "the claim `{claim}` derived from `{}` is also the claim of another \
                             item",
                            f.path
                        ),
                    )
                    .help("give the item an explicit `claim = \"...\"`"),
                });
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok((fns, helpers, structs))
}

fn index_helpers_by_name(helpers: &[ast::PureFn]) -> BTreeMap<&str, Vec<usize>> {
    let mut by_name: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, h) in helpers.iter().enumerate() {
        by_name.entry(h.name.as_str()).or_default().push(i);
    }
    by_name
}

fn direct_spec_calls(fns: &[&ast::SpecFn]) -> Vec<String> {
    let mut pending = Vec::new();
    for f in fns {
        for c in &f.clauses {
            // Exhaustive, so that a new clause carrying an expression cannot
            // silently drop the helpers it calls.
            match &c.clause {
                ast::Clause::Requires(e)
                | ast::Clause::SafetyRequires(e)
                | ast::Clause::MaxSteps(e)
                | ast::Clause::Ensures { body: e, .. } => check::calls_in(e, &mut pending),
                ast::Clause::Effect(_)
                | ast::Clause::Target(_)
                | ast::Clause::Claim(_)
                | ast::Clause::VacuousOk(_)
                | ast::Clause::Instantiate(_) => {}
            }
        }
    }
    pending
}

fn expand_helper_cone<'a>(
    mut pending: Vec<String>,
    helpers: &'a [ast::PureFn],
    by_name: &BTreeMap<&'a str, Vec<usize>>,
    exclude: Option<&[bool]>,
    reached: &mut [bool],
    dup_reported: &mut BTreeSet<&'a str>,
    errors: &mut Vec<LowerError>,
) {
    while let Some(name) = pending.pop() {
        let Some(indices) = by_name.get(name.as_str()) else { continue };
        if indices.len() > 1 && dup_reported.insert(helpers[indices[0]].name.as_str()) {
            for &dup_idx in &indices[1..] {
                let h = &helpers[dup_idx];
                errors.push(LowerError {
                    file: h.file,
                    diag: Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_HELPER",
                        h.span,
                        format!("`#[anneal::pure]` helper `{}` is defined twice", h.name),
                    ),
                });
            }
        }
        let i = indices[0];
        if exclude.is_some_and(|ex| ex[i]) {
            continue;
        }
        if !std::mem::replace(&mut reached[i], true) && helpers[i].deferred_errors.is_empty() {
            check::calls_in(&helpers[i].body, &mut pending);
        }
    }
}

pub(crate) fn analyze_for_emit_checks(
    sources: &[Source],
    quant_uses: &BTreeMap<usize, Vec<check::QuantUse>>,
    targets: &[String],
    claim: Option<&str>,
    mode: (Format, PanicStrategy),
    quant_errors: Vec<(String, LowerError)>,
) -> Result<EmitChecksAnalysis, Vec<LowerError>> {
    let (fns, mut helpers, structs) =
        collect_with_hints(sources, None, &parse::HintCheckConfig::default())?;
    let all_paths: BTreeSet<String> = fns.iter().map(|f| f.path.clone()).collect();
    let opts = Options {
        targets: targets.to_vec(),
        claim: claim.map(str::to_owned),
        ..Options::default()
    };

    if !opts.selecting() {
        if !quant_errors.is_empty() {
            return Err(quant_errors.into_iter().map(|(_, e)| e).collect());
        }
        let a = analyze_all(fns, helpers, structs, check::SPEC_NAMESPACE, quant_uses, mode)?;
        if a.fns.is_empty() {
            return Err(vec![LowerError {
                file: 0,
                diag: Diagnostic::new(
                    "E_ANNEAL_EMPTY_UNIT",
                    Span::call_site(),
                    "no `anneal::spec` items were found",
                ),
            }]);
        }
        let selected_refs: Vec<&ast::SpecFn> = a.fns.iter().collect();
        let by_name = index_helpers_by_name(&a.helpers);
        let mut reached = vec![false; a.helpers.len()];
        let mut dup_reported = BTreeSet::new();
        let mut ignored_errors = Vec::new();
        expand_helper_cone(
            direct_spec_calls(&selected_refs),
            &a.helpers,
            &by_name,
            None,
            &mut reached,
            &mut dup_reported,
            &mut ignored_errors,
        );
        let order = helper_order_subset(&a.helpers, &reached).map_err(|e| vec![e])?;
        let helpers = order.into_iter().map(|i| a.helpers[i].clone()).collect();
        return Ok(EmitChecksAnalysis { all_paths, selected_fns: a.fns, helpers });
    }

    if fns.is_empty() {
        return Err(vec![LowerError {
            file: 0,
            diag: Diagnostic::new(
                "E_ANNEAL_EMPTY_UNIT",
                Span::call_site(),
                "no `anneal::spec` items were found",
            ),
        }]);
    }

    let selected = select(&fns, &opts)?;
    let selected_paths: BTreeSet<&str> = selected.iter().map(|f| f.path.as_str()).collect();
    let mut errors: Vec<LowerError> = quant_errors
        .into_iter()
        .filter(|(path, _)| selected_paths.contains(path.as_str()))
        .map(|(_, e)| e)
        .collect();
    if !errors.is_empty() {
        return Err(errors);
    }
    for f in &selected {
        for d in &f.deferred_errors {
            errors.push(LowerError { file: f.file, diag: d.clone() });
        }
    }

    helpers.sort_by(|a, b| a.name.cmp(&b.name));
    let by_name = index_helpers_by_name(&helpers);
    let mut reached = vec![false; helpers.len()];
    let mut dup_reported = BTreeSet::new();
    expand_helper_cone(
        direct_spec_calls(&selected),
        &helpers,
        &by_name,
        None,
        &mut reached,
        &mut dup_reported,
        &mut errors,
    );
    for (i, h) in helpers.iter().enumerate() {
        if reached[i] {
            for d in &h.deferred_errors {
                errors.push(LowerError { file: h.file, diag: d.clone() });
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    let order = helper_order_subset(&helpers, &reached).map_err(|e| vec![e])?;
    let mut sigs = BTreeMap::new();
    for &i in &order {
        let h = &helpers[i];
        sigs.insert(
            h.name.clone(),
            check::HelperSig {
                lean_name: check::helper_lean_name(check::SPEC_NAMESPACE, &h.name),
                params: h.params.iter().map(|p| p.ty).collect(),
                ret: h.ret,
            },
        );
    }
    let runtime = check::Uses::default();
    for &i in &order {
        let h = &helpers[i];
        if let Err(d) =
            check::lower_helper_with(h, &sigs, &structs, check::SPEC_NAMESPACE, &runtime)
        {
            errors.push(LowerError { file: h.file, diag: d });
        }
    }
    for f in &selected {
        let q_uses = quant_uses.get(&f.file).map(Vec::as_slice).unwrap_or(&[]);
        if let Err(ds) = check::lower_fn_with_all(
            f,
            &sigs,
            &structs,
            check::SPEC_NAMESPACE,
            &runtime,
            q_uses,
            mode,
        ) {
            errors.extend(ds.into_iter().map(|d| LowerError { file: f.file, diag: d }));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let selected_fns = selected.into_iter().cloned().collect();
    let helpers = order.into_iter().map(|i| helpers[i].clone()).collect();
    Ok(EmitChecksAnalysis { all_paths, selected_fns, helpers })
}

fn analyze_all(
    fns: Vec<ast::SpecFn>,
    mut helpers: Vec<ast::PureFn>,
    structs: ast::StructTable,
    namespace: &str,
    quant_uses: &BTreeMap<usize, Vec<check::QuantUse>>,
    mode: (Format, PanicStrategy),
) -> Result<Analysis, Vec<LowerError>> {
    let mut errors = Vec::new();
    for f in &fns {
        for d in &f.deferred_errors {
            errors.push(LowerError { file: f.file, diag: d.clone() });
        }
    }
    for h in &helpers {
        for d in &h.deferred_errors {
            errors.push(LowerError { file: h.file, diag: d.clone() });
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // Helper signatures, duplicate names, and a call-graph order that puts
    // every helper after the helpers it calls.
    let mut sigs = BTreeMap::new();
    for h in &helpers {
        if sigs.contains_key(&h.name) {
            errors.push(LowerError {
                file: h.file,
                diag: Diagnostic::new(
                    "E_ANNEAL_DUPLICATE_HELPER",
                    h.span,
                    format!("`#[anneal::pure]` helper `{}` is defined twice", h.name),
                ),
            });
            continue;
        }
        sigs.insert(
            h.name.clone(),
            check::HelperSig {
                lean_name: check::helper_lean_name(namespace, &h.name),
                params: h.params.iter().map(|p| p.ty).collect(),
                ret: h.ret,
            },
        );
    }
    helpers.sort_by(|a, b| a.name.cmp(&b.name));
    let included = vec![true; helpers.len()];
    let order = match helper_order_subset(&helpers, &included) {
        Ok(o) => o,
        Err(e) => {
            errors.push(e);
            return Err(errors);
        }
    };
    let runtime = check::Uses::default();
    let mut helper_bodies = Vec::new();
    for &idx in &order {
        let h = &helpers[idx];
        match check::lower_helper_with(h, &sigs, &structs, namespace, &runtime) {
            Ok(body) => helper_bodies.push((idx, body)),
            Err(d) => errors.push(LowerError { file: h.file, diag: d }),
        }
    }

    let mut lowered_fns = Vec::new();
    for f in &fns {
        let q_uses = quant_uses.get(&f.file).map(Vec::as_slice).unwrap_or(&[]);
        match check::lower_fn_with_all(f, &sigs, &structs, namespace, &runtime, q_uses, mode) {
            Ok(l) => lowered_fns.push(l),
            Err(ds) => errors.extend(ds.into_iter().map(|d| LowerError { file: f.file, diag: d })),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(Analysis { helpers, sigs, helper_bodies, fns, lowered_fns, structs, runtime })
}

fn helper_order_subset(
    helpers: &[ast::PureFn],
    included: &[bool],
) -> Result<Vec<usize>, LowerError> {
    let mut index: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, h) in helpers.iter().enumerate() {
        if included[i] {
            index.entry(h.name.as_str()).or_insert(i);
        }
    }
    // 0 = unvisited, 1 = on the current path, 2 = done.
    let mut state = vec![0u8; helpers.len()];
    let mut order = Vec::new();
    fn visit(
        i: usize,
        helpers: &[ast::PureFn],
        index: &BTreeMap<&str, usize>,
        state: &mut [u8],
        order: &mut Vec<usize>,
    ) -> Result<(), LowerError> {
        match state[i] {
            2 => return Ok(()),
            1 => {
                return Err(LowerError {
                    file: helpers[i].file,
                    diag: Diagnostic::new(
                        "E_ANNEAL_PURE_RECURSION",
                        helpers[i].span,
                        format!("`#[anneal::pure]` helper `{}` is recursive", helpers[i].name),
                    )
                    .help("profile v1 helpers must not call themselves, directly or indirectly"),
                });
            }
            _ => {}
        }
        state[i] = 1;
        let mut calls = Vec::new();
        check::calls_in(&helpers[i].body, &mut calls);
        calls.sort();
        calls.dedup();
        for c in calls {
            if let Some(&j) = index.get(c.as_str()) {
                visit(j, helpers, index, state, order)?;
            }
        }
        state[i] = 2;
        order.push(i);
        Ok(())
    }
    for (i, &inc) in included.iter().enumerate().take(helpers.len()) {
        if inc {
            visit(i, helpers, &index, &mut state, &mut order)?;
        }
    }
    Ok(order)
}
