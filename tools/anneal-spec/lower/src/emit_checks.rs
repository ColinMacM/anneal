// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Generates advisory `#[cfg(anneal_checks)]` runtime contract wrappers and
//! deterministic property-test harnesses from Rust-syntax Anneal
//! specifications (`anneal-spec-lower emit-checks`).
//!
//! Nothing emitted here is part of Anneal's trusted computing base, and
//! generated checks never feed proofs. All integer specification expressions
//! are evaluated in an exact unbounded signed integer (`rt::MathInt`) matching
//! Lean's `Int` and `Trusted.MirSemantics` integer operators (`intTdiv`,
//! `intTmod`, `intEmod`, `intShiftLeft`, `intShiftRight`), while fixed-width
//! operations apply the exact two's-complement wrap, saturation, or bit-level
//! semantics of their static Rust integer types. Non-executable clauses (such
//! as quantifiers `forall`/`exists`, abstract MIR `max_steps` bounds, and
//! `may_diverge`) are explicitly reported as unchecked.

use std::collections::BTreeMap;

use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use serde_json::{json, Value};

use crate::{
    ast::{
        Arm, BinOp, Clause, Effect, Expr, ExprKind, IntConst, IntTy, LetBinding, Pat, PatKind,
        PureFn, SpecFn, Ty, UnOp,
    },
    check,
    diag::{Diagnostic, SourceMap, SrcSpan},
    LowerError, Source,
};

const LICENSE_HEADER: &str = "\
// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.
";

/// Default deterministic PRNG seed for generated self-contained property tests.
pub const DEFAULT_SEED: u64 = 0x414e_4e45_414c_0001;

/// Default number of pseudo-random inputs tested per function in addition to
/// the deterministic scalar boundary matrix.
pub const DEFAULT_CASES: u32 = 256;

/// Which style of property-test harness to emit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HarnessMode {
    /// Deterministic seeded `#[test]` functions with zero external crate
    /// dependencies (runs with stock `rustc --test` or `cargo test`).
    #[default]
    SelfContained,
    /// `proptest::proptest!` blocks targeting Cargo crates with `proptest` in
    /// `[dev-dependencies]`.
    Proptest,
}

impl HarnessMode {
    pub fn as_str(self) -> &'static str {
        match self {
            HarnessMode::SelfContained => "self-contained",
            HarnessMode::Proptest => "proptest",
        }
    }
}

/// Options controlling `emit_checks`.
#[derive(Clone, Debug)]
pub struct EmitChecksOptions {
    /// Emit checks only for these items (`rust-path-v1` paths without scheme).
    pub targets: Vec<String>,
    /// Emit checks only for items in this claim.
    pub claim: Option<String>,
    /// Which property-test harness format to emit.
    pub harness: HarnessMode,
    /// Seed for deterministic pseudo-random test generation.
    pub seed: u64,
    /// Number of pseudo-random cases per function (on top of edge values).
    pub cases: u32,
    /// Module prefix used to invoke target items from generated code (e.g.
    /// `"crate"`, `"super"`, or `""` for the same scope).
    pub crate_path: String,
    /// Specification format governing effect-clause validation (defaults to
    /// [`crate::Format::V2Specs`] so `may_abort`/`no_abort` are admitted).
    pub format: crate::Format,
    /// Target panic strategy for effect-clause validation (defaults to
    /// [`crate::PanicStrategy::Unwind`] so both `may_unwind` and `may_abort`
    /// specs validate).
    pub panic: crate::PanicStrategy,
}

impl Default for EmitChecksOptions {
    fn default() -> Self {
        Self {
            targets: Vec::new(),
            claim: None,
            harness: HarnessMode::SelfContained,
            seed: DEFAULT_SEED,
            cases: DEFAULT_CASES,
            crate_path: "crate".to_string(),
            format: crate::Format::V2Specs,
            panic: crate::PanicStrategy::Unwind,
        }
    }
}

impl EmitChecksOptions {
    /// Validates CLI/library options before reading or analyzing source files.
    pub fn validate(&self) -> Result<(), String> {
        normalize_crate_path(&self.crate_path).map(|_| ()).map_err(|d| d.message)
    }
}

/// A specification clause that cannot be faithfully checked at runtime.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UncheckedClause {
    /// `rust-path-v1` path (without scheme) of the contracted function.
    pub function: String,
    /// Machine-readable category (`"quantifier"`, `"max_steps"`,
    /// `"may_diverge"`, `"terminates"`).
    pub clause_kind: String,
    /// Role of the clause (`"requires"`, `"safety_requires"`, `"ensures"`,
    /// `"effect"`, `"max_steps"`).
    pub clause_role: String,
    /// Human-readable explanation of why the clause is unchecked at runtime.
    pub reason: String,
    /// Source file label, when available.
    pub file: Option<String>,
    /// Source span, when available.
    pub span: Option<SrcSpan>,
}

/// Generated runtime-check wrappers, property tests, and coverage report.
#[derive(Clone, Debug)]
pub struct EmittedChecks {
    /// `#[cfg(anneal_checks)]` runtime pre/postcondition wrapper module.
    pub wrappers_rs: String,
    /// Deterministic property-test harness module (`#[cfg(test)]`).
    pub tests_rs: String,
    /// Pretty-printed JSON manifest of checked functions and unchecked clauses.
    pub report_json: String,
    /// Non-executable clauses reported as unchecked across selected items.
    pub unchecked_clauses: Vec<UncheckedClause>,
}

impl EmittedChecks {
    /// The output files to write, as `(relative_name, contents)` pairs.
    pub fn outputs(&self) -> Vec<(&str, &str)> {
        vec![
            ("anneal_checks_wrappers.rs", &self.wrappers_rs),
            ("anneal_checks_tests.rs", &self.tests_rs),
            ("anneal_checks_report.json", &self.report_json),
        ]
    }
}

/// Parses, type-checks, and emits runtime check wrappers and property tests
/// for the specifications in `sources`.
pub fn emit_checks(
    sources: &[Source],
    opts: &EmitChecksOptions,
) -> Result<EmittedChecks, Vec<LowerError>> {
    let normalized_crate_path = normalize_crate_path(&opts.crate_path)
        .map_err(|diag| vec![LowerError { file: 0, diag }])?;
    let mut eff_opts = opts.clone();
    eff_opts.crate_path = normalized_crate_path;
    let opts = &eff_opts;

    let (sanitized, quantifiers, quant_call_spans, quant_uses, quant_errors) =
        extract_quantifiers(sources)?;
    let analysis = crate::analyze_for_emit_checks(
        &sanitized,
        &quant_uses,
        &opts.targets,
        opts.claim.as_deref(),
        (opts.format, opts.panic),
        quant_errors,
    )?;
    let san_maps: Vec<SourceMap<'_>> = sanitized.iter().map(|s| SourceMap::new(&s.text)).collect();
    let unmatched_quantifiers: Vec<LowerError> = quantifiers
        .keys()
        .filter(|path| !analysis.all_paths.contains(path.as_str()))
        .map(|path| LowerError {
            file: 0,
            diag: Diagnostic::new(
                "E_ANNEAL_UNMATCHED_QUANTIFIER_PATH",
                Span::call_site(),
                format!(
                    "quantifier clause extracted for `{path}` did not match any analyzed \
                     `anneal::spec` item"
                ),
            )
            .help("report this path-resolution mismatch or specify an explicit `target = \"...\"`"),
        })
        .collect();
    if !unmatched_quantifiers.is_empty() {
        return Err(unmatched_quantifiers);
    }
    let selected: Vec<&SpecFn> = analysis.selected_fns.iter().collect();
    let helpers: Vec<&PureFn> = analysis.helpers.iter().collect();

    let mut struct_errors = Vec::new();
    for f in &selected {
        if f.params.iter().any(|p| p.ty.is_struct()) || f.ret.is_struct() {
            struct_errors.push(LowerError {
                file: f.file,
                diag: Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    f.sig_span,
                    format!(
                        "`emit-checks` runtime harness generation does not support struct \
                         signatures yet (on `{}`)",
                        f.path
                    ),
                )
                .help("select scalar-only targets/claims with `--target` or `--claim`"),
            });
        }
    }
    for h in &helpers {
        if h.params.iter().any(|p| p.ty.is_struct()) || h.ret.is_struct() {
            struct_errors.push(LowerError {
                file: h.file,
                diag: Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    h.span,
                    format!(
                        "`emit-checks` runtime harness generation does not support struct types \
                         in `#[anneal::pure]` helper `{}`",
                        h.name
                    ),
                ),
            });
        }
    }
    if !struct_errors.is_empty() {
        return Err(struct_errors);
    }

    let helper_sigs: BTreeMap<String, (Vec<Ty>, Ty)> = helpers
        .iter()
        .map(|h| (h.name.clone(), (h.params.iter().map(|p| p.ty).collect(), h.ret)))
        .collect();

    let mut helper_defs = String::new();
    for h in &helpers {
        emit_pure_helper(h, &helper_sigs, &mut helper_defs);
    }

    let mut unchecked_all: Vec<UncheckedClause> = Vec::new();
    let mut fn_plans: Vec<FnCheckPlan<'_>> = Vec::new();
    let mut report_fns: Vec<Value> = Vec::new();
    let mut seen_slugs: BTreeMap<String, &str> = BTreeMap::new();
    let mut slug_errors: Vec<LowerError> = Vec::new();

    for f in &selected {
        let slug = crate::ast::mangle_slug(&f.path);
        if let Some(prev) = seen_slugs.insert(slug.clone(), f.path.as_str()) {
            slug_errors.push(LowerError {
                file: f.file,
                diag: Diagnostic::new(
                    "E_ANNEAL_CHECK_NAME_COLLISION",
                    f.sig_span,
                    format!(
                        "generated check identifier `{slug}` for `{}` collides with `{prev}`",
                        f.path
                    ),
                )
                .help(
                    "select disjoint items with `--target`, or rename one item so their mangled \
                     check names do not collide",
                ),
            });
            continue;
        }
        let mut fn_unchecked = Vec::new();
        if let Some(qs) = quantifiers.get(&f.path) {
            for q in qs {
                fn_unchecked.push(q.clone());
            }
        }
        let mut requires_exprs = Vec::new();
        let mut safety_exprs = Vec::new();
        let mut ensures_exprs = Vec::new();
        let (mut may_panic, mut may_unwind, mut may_abort, mut may_diverge) =
            (false, false, false, false);
        let file_q_spans = quant_call_spans.get(&f.file).map(Vec::as_slice).unwrap_or(&[]);
        let file_sm = &san_maps[f.file];
        for c in &f.clauses {
            match &c.clause {
                Clause::Requires(e) => {
                    for conj in executable_and_conjuncts(e, file_sm, file_q_spans) {
                        requires_exprs.push(conj);
                    }
                }
                Clause::SafetyRequires(e) => {
                    for conj in executable_and_conjuncts(e, file_sm, file_q_spans) {
                        safety_exprs.push(conj);
                    }
                }
                Clause::Ensures { binder, body } => {
                    for conj in executable_and_conjuncts(body, file_sm, file_q_spans) {
                        ensures_exprs.push((binder.as_deref(), conj));
                    }
                }
                Clause::MaxSteps(_) => {
                    let src = &sources[f.file];
                    fn_unchecked.push(UncheckedClause {
                        function: f.path.clone(),
                        clause_kind: "max_steps".to_string(),
                        clause_role: "max_steps".to_string(),
                        reason: "abstract MIR `max_steps` step bound is not observable at runtime"
                            .to_string(),
                        file: Some(src.label.clone()),
                        span: Some(SourceMap::new(&src.text).span(c.span)),
                    });
                }
                Clause::Effect(eff) => match eff {
                    Effect::MayPanic => may_panic = true,
                    Effect::MayUnwind => may_unwind = true,
                    Effect::MayAbort => {
                        may_abort = true;
                        // Under `--panic unwind`, `may_abort` permits process
                        // aborts while still forbidding unwinds
                        // (`noUnwind := true`), so `catch_unwind` must reject
                        // caught unwinds (`Err(_)`). Under `--panic abort`,
                        // Rust panics abort rather than unwind (so host
                        // `catch_unwind` tests cannot distinguish `may_abort`
                        // from `may_panic`). In either panic mode, process
                        // aborts cannot be caught in-process, so record an
                        // `UncheckedClause` and skip the generated property
                        // test harness.
                        if opts.panic == crate::PanicStrategy::Abort {
                            may_panic = true;
                        }
                        let src = &sources[f.file];
                        fn_unchecked.push(UncheckedClause {
                            function: f.path.clone(),
                            clause_kind: "may_abort".to_string(),
                            clause_role: "effect".to_string(),
                            reason: "contract permits process abort (`may_abort`); process \
                                     aborts cannot be caught in-process, so the property test \
                                     is ignored"
                                .to_string(),
                            file: Some(src.label.clone()),
                            span: Some(SourceMap::new(&src.text).span(c.span)),
                        });
                    }
                    Effect::MayDiverge => {
                        may_diverge = true;
                        let src = &sources[f.file];
                        fn_unchecked.push(UncheckedClause {
                            function: f.path.clone(),
                            clause_kind: "may_diverge".to_string(),
                            clause_role: "effect".to_string(),
                            reason: "contract permits non-termination (`may_diverge`); property \
                                     test is ignored to avoid infinite loops"
                                .to_string(),
                            file: Some(src.label.clone()),
                            span: Some(SourceMap::new(&src.text).span(c.span)),
                        });
                    }
                },
                Clause::Target(_)
                | Clause::Claim(_)
                | Clause::VacuousOk(_)
                | Clause::Instantiate(_) => {}
            }
        }
        // `check::DEFAULT_TERMINATES` is true, so every contract without
        // `may_diverge` asserts termination by default.
        if !may_diverge {
            let src = &sources[f.file];
            let span = f.attr_span;
            fn_unchecked.push(UncheckedClause {
                function: f.path.clone(),
                clause_kind: "terminates".to_string(),
                clause_role: "effect".to_string(),
                reason: "termination is checked only up to tested inputs, not universally"
                    .to_string(),
                file: Some(src.label.clone()),
                span: Some(SourceMap::new(&src.text).span(span)),
            });
        }

        let has_unchecked_pre = fn_unchecked.iter().any(|u| {
            u.clause_kind == "quantifier"
                && (u.clause_role == "requires" || u.clause_role == "safety_requires")
        });

        let env = RustEnv::for_fn(f, &helper_sigs);
        let safety_code = emit_conj(&safety_exprs, &env);
        let behavior_code = emit_conj(&requires_exprs, &env);
        let post_code = emit_ensures_conj(f, &ensures_exprs, &helper_sigs);

        let no_panic = !may_panic && !may_unwind;
        let skip_harness_reason = if may_diverge {
            Some("contract permits divergence (`may_diverge`)")
        } else if may_abort {
            Some("contract permits process abort (`may_abort`)")
        } else if has_unchecked_pre {
            Some("non-executable quantifier in precondition; cannot filter valid inputs")
        } else {
            None
        };

        let has_quant_role = |role: &str| {
            fn_unchecked.iter().any(|u| u.clause_kind == "quantifier" && u.clause_role == role)
        };
        report_fns.push(json!({
            "function": f.path,
            "wrapper": format!("checked_{slug}"),
            "test": format!("prop_{slug}"),
            "is_unsafe": f.is_unsafe,
            "no_panic": no_panic,
            "has_requires": !requires_exprs.is_empty() || has_quant_role("requires"),
            "has_safety_requires": !safety_exprs.is_empty() || has_quant_role("safety_requires"),
            "has_ensures": !ensures_exprs.is_empty() || has_quant_role("ensures"),
            "wrapper_post_checked": !has_unchecked_pre && f.ret != Ty::Never,
            "harness_skipped_reason": skip_harness_reason,
            "unchecked_clauses": fn_unchecked.iter().map(unchecked_to_json).collect::<Vec<_>>(),
        }));
        unchecked_all.extend(fn_unchecked.iter().cloned());
        fn_plans.push(FnCheckPlan {
            spec: f,
            slug,
            safety_code,
            behavior_code,
            post_code,
            no_panic,
            has_unchecked_pre,
            skip_harness_reason,
            unchecked: fn_unchecked,
        });
    }

    if !slug_errors.is_empty() {
        return Err(slug_errors);
    }

    let wrappers_rs = render_wrappers(&helper_defs, &fn_plans, opts);
    let tests_rs = render_tests(&helper_defs, &fn_plans, opts);
    let report_seed = match opts.harness {
        HarnessMode::SelfContained => json!(opts.seed),
        HarnessMode::Proptest => Value::Null,
    };
    let report = json!({
        "schema_version": 1,
        "harness": opts.harness.as_str(),
        "seed": report_seed,
        "cases": opts.cases,
        "functions": report_fns,
        "unchecked_clauses": unchecked_all.iter().map(unchecked_to_json).collect::<Vec<_>>(),
    });
    let mut report_json =
        serde_json::to_string_pretty(&report).expect("emit-checks report serializes");
    report_json.push('\n');

    Ok(EmittedChecks { wrappers_rs, tests_rs, report_json, unchecked_clauses: unchecked_all })
}

fn unchecked_to_json(u: &UncheckedClause) -> Value {
    json!({
        "function": u.function,
        "clause_kind": u.clause_kind,
        "clause_role": u.clause_role,
        "reason": u.reason,
        "file": u.file,
        "span": u.span.as_ref().map(|s| json!({
            "lo_line": s.lo_line,
            "lo_col": s.lo_col,
            "hi_line": s.hi_line,
            "hi_col": s.hi_col,
        })),
    })
}

struct FnCheckPlan<'a> {
    spec: &'a SpecFn,
    slug: String,
    safety_code: Option<String>,
    behavior_code: Option<String>,
    post_code: Option<String>,
    no_panic: bool,
    has_unchecked_pre: bool,
    skip_harness_reason: Option<&'static str>,
    unchecked: Vec<UncheckedClause>,
}

// ---------------------------------------------------------------------------
// Quantifier pre-pass (keeps Profile v1 parser/checker untouched)
// ---------------------------------------------------------------------------

struct QuantScanCtx<'a> {
    file_idx: usize,
    file_label: &'a str,
    sm: &'a SourceMap<'a>,
    pure_helpers: &'a std::collections::BTreeSet<String>,
    stub_ranges: Vec<(usize, usize)>,
    call_spans: Vec<SrcSpan>,
    quant_uses: Vec<check::QuantUse>,
    by_fn: &'a mut BTreeMap<String, Vec<UncheckedClause>>,
    errors: &'a mut Vec<(String, LowerError)>,
}

fn is_external_spec_path(path: &syn::Path) -> bool {
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    matches!(segs.as_slice(), [n] if n == "external_spec")
        || matches!(segs.as_slice(), [a, n] if a == "anneal" && n == "external_spec")
}

fn collect_pure_helper_names(items: &[syn::Item], out: &mut std::collections::BTreeSet<String>) {
    for item in items {
        match item {
            syn::Item::Fn(f) if has_pure_attr(&f.attrs) => {
                out.insert(f.sig.ident.to_string());
            }
            syn::Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_pure_helper_names(sub, out);
                }
            }
            syn::Item::Macro(m) if is_external_spec_path(&m.mac.path) => {
                collect_external_pure_helpers(m.mac.tokens.clone(), out);
            }
            _ => {}
        }
    }
}

fn split_top_commas(stream: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut parts: Vec<Vec<TokenTree>> = Vec::new();
    let mut cur: Vec<TokenTree> = Vec::new();
    for tt in stream {
        if matches!(&tt, TokenTree::Punct(p) if p.as_char() == ',') {
            parts.push(std::mem::take(&mut cur));
        } else {
            cur.push(tt);
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    parts
}

/// Mirrors `parse::classify_attr`: extracts the single inner attribute from
/// `cfg_attr(anneal, <inner>)` (exact `anneal` predicate, exact 2 comma-
/// separated items, optional trailing comma, no nested `cfg_attr`).
fn unwrap_anneal_cfg_attr_args(stream: TokenStream) -> Option<Vec<TokenTree>> {
    let parts = split_top_commas(stream);
    let [pred, inner] = parts.as_slice() else { return None };
    if matches!(pred.as_slice(), [TokenTree::Ident(id)] if id == "anneal") {
        Some(inner.clone())
    } else {
        None
    }
}

fn is_pure_tokens(tts: &[TokenTree], bare_ok: bool) -> bool {
    if bare_ok && matches!(tts, [TokenTree::Ident(id)] if id == "pure") {
        return true;
    }
    tts.len() == 4
        && matches!(&tts[0], TokenTree::Ident(id) if id == "anneal")
        && matches!(&tts[1], TokenTree::Punct(p) if p.as_char() == ':')
        && matches!(&tts[2], TokenTree::Punct(p) if p.as_char() == ':')
        && matches!(&tts[3], TokenTree::Ident(id) if id == "pure")
}

fn is_pure_bracket(stream: TokenStream, bare_ok: bool) -> bool {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    if tts.len() == 2 {
        if let (TokenTree::Ident(id), TokenTree::Group(g)) = (&tts[0], &tts[1]) {
            if id == "cfg_attr" && g.delimiter() == Delimiter::Parenthesis {
                return unwrap_anneal_cfg_attr_args(g.stream())
                    .is_some_and(|inner| is_pure_tokens(&inner, false));
            }
        }
    }
    is_pure_tokens(&tts, bare_ok)
}

fn collect_external_pure_helpers(
    tokens: TokenStream,
    out: &mut std::collections::BTreeSet<String>,
) {
    let tts: Vec<TokenTree> = tokens.into_iter().collect();
    let mut i = 0;
    let mut pending_pure = false;
    while i < tts.len() {
        if let TokenTree::Punct(p) = &tts[i] {
            if p.as_char() == '#' {
                if let Some(TokenTree::Group(g)) = tts.get(i + 1) {
                    if g.delimiter() == Delimiter::Bracket {
                        if is_pure_bracket(g.stream(), true) {
                            pending_pure = true;
                        }
                        i += 2;
                        continue;
                    }
                }
            } else if p.as_char() == ';' {
                pending_pure = false;
            }
        }
        if let TokenTree::Ident(id) = &tts[i] {
            if id == "mod" {
                pending_pure = false;
                let mut j = i + 1;
                let mut matched = false;
                while let Some(tt) = tts.get(j) {
                    match tt {
                        TokenTree::Ident(_) => j += 1,
                        TokenTree::Punct(p) if p.as_char() == ':' => j += 1,
                        TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                            collect_external_pure_helpers(g.stream(), out);
                            i = j + 1;
                            matched = true;
                            break;
                        }
                        _ => break,
                    }
                }
                if matched {
                    continue;
                }
            } else if id == "impl" {
                pending_pure = false;
                let mut j = i + 1;
                let mut matched = false;
                while let Some(tt) = tts.get(j) {
                    if let TokenTree::Group(g) = tt {
                        if g.delimiter() == Delimiter::Brace {
                            collect_external_pure_helpers(g.stream(), out);
                            i = j + 1;
                            matched = true;
                            break;
                        }
                    }
                    j += 1;
                }
                if matched {
                    continue;
                }
            } else if id == "fn" && pending_pure {
                if let Some(TokenTree::Ident(fname)) = tts.get(i + 1) {
                    out.insert(fname.to_string());
                }
                pending_pure = false;
            }
        } else if let TokenTree::Group(g) = &tts[i] {
            if g.delimiter() == Delimiter::Brace {
                pending_pure = false;
            }
        }
        i += 1;
    }
}

fn has_pure_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| match &attr.meta {
        syn::Meta::Path(p) => {
            let segs: Vec<String> = p.segments.iter().map(|s| s.ident.to_string()).collect();
            segs == ["anneal", "pure"]
        }
        syn::Meta::List(list) => {
            let segs: Vec<String> =
                list.path.segments.iter().map(|s| s.ident.to_string()).collect();
            if segs != ["cfg_attr"] {
                return false;
            }
            unwrap_anneal_cfg_attr_args(list.tokens.clone())
                .is_some_and(|inner| is_pure_tokens(&inner, false))
        }
        syn::Meta::NameValue(_) => false,
    })
}

/// Replaces each byte range in `ranges` with `true` padded with ASCII spaces,
/// emitting one ASCII space per non-newline Unicode scalar character so line
/// numbers and Unicode column offsets remain identical to `src`.
fn stub_ranges_preserving_columns(src: &str, ranges: &[(usize, usize)]) -> String {
    if ranges.is_empty() {
        return src.to_string();
    }
    let mut sorted: Vec<(usize, usize)> =
        ranges.iter().copied().filter(|&(s, e)| s < e && e <= src.len()).collect();
    sorted.sort_unstable();
    sorted.dedup();

    let mut out = String::with_capacity(src.len());
    let mut cursor = 0usize;
    for (start, end) in sorted {
        if start < cursor {
            continue;
        }
        out.push_str(&src[cursor..start]);
        let slice = &src[start..end];
        let chars: Vec<char> = slice.chars().collect();
        // Find the first contiguous run of >= 4 non-newline chars (guaranteed
        // to exist because `forall`/`exists` is 6 ASCII letters) so `true` is
        // never split across a line break.
        let mut run_start = None;
        let mut run_len = 0usize;
        for (idx, &ch) in chars.iter().enumerate() {
            if ch == '\n' || ch == '\r' {
                run_len = 0;
            } else {
                run_len += 1;
                if run_len == 4 {
                    run_start = Some(idx - 3);
                    break;
                }
            }
        }
        let true_at = run_start.expect("quantifier clause body has >= 4 non-newline chars");
        let true_chars = ['t', 'r', 'u', 'e'];
        for (idx, &ch) in chars.iter().enumerate() {
            if ch == '\n' || ch == '\r' {
                out.push(ch);
            } else if idx >= true_at && idx < true_at + 4 {
                out.push(true_chars[idx - true_at]);
            } else {
                out.push(' ');
            }
        }
        cursor = end;
    }
    out.push_str(&src[cursor..]);
    out
}

/// Collects top-level `&&` conjuncts on an analyzed `Expr` AST, traversing
/// only `Paren` and `Binary(And, ..)` so `if`/`match`/implication/disjunction
/// expressions are never split mid-expression, and omits any conjunct whose
/// `(line, col)` span overlaps a stubbed quantifier call.
fn executable_and_conjuncts<'a>(
    e: &'a Expr,
    sm: &SourceMap<'_>,
    quant_spans: &[SrcSpan],
) -> Vec<&'a Expr> {
    fn collect<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        match &e.kind {
            ExprKind::Paren(inner) => collect(inner, out),
            ExprKind::Binary(BinOp::And, lhs, rhs) => {
                collect(lhs, out);
                collect(rhs, out);
            }
            _ => out.push(e),
        }
    }
    let mut all = Vec::new();
    collect(e, &mut all);
    if quant_spans.is_empty() {
        return all;
    }
    all.into_iter()
        .filter(|conj| {
            let cs = sm.span(conj.span);
            !quant_spans.iter().any(|qs| {
                (cs.lo_line, cs.lo_col) < (qs.hi_line, qs.hi_col)
                    && (qs.lo_line, qs.lo_col) < (cs.hi_line, cs.hi_col)
            })
        })
        .collect()
}

type QuantExtractResult = (
    Vec<Source>,
    BTreeMap<String, Vec<UncheckedClause>>,
    BTreeMap<usize, Vec<SrcSpan>>,
    BTreeMap<usize, Vec<check::QuantUse>>,
    Vec<(String, LowerError)>,
);

fn extract_quantifiers(sources: &[Source]) -> Result<QuantExtractResult, Vec<LowerError>> {
    let mut out_sources = Vec::with_capacity(sources.len());
    let mut by_fn: BTreeMap<String, Vec<UncheckedClause>> = BTreeMap::new();
    let mut call_spans_by_file: BTreeMap<usize, Vec<SrcSpan>> = BTreeMap::new();
    let mut quant_uses_by_file: BTreeMap<usize, Vec<check::QuantUse>> = BTreeMap::new();
    let mut parse_errors = Vec::new();
    let mut quant_errors = Vec::new();
    let any_candidate =
        sources.iter().any(|s| s.text.contains("forall") || s.text.contains("exists"));
    if !any_candidate {
        for src in sources {
            out_sources.push(Source {
                label: src.label.clone(),
                text: src.text.clone(),
                module: src.module.clone(),
            });
        }
        return Ok((out_sources, by_fn, call_spans_by_file, quant_uses_by_file, quant_errors));
    }

    let mut parsed_files: Vec<Option<syn::File>> = Vec::with_capacity(sources.len());
    let mut pure_helpers = std::collections::BTreeSet::new();
    for (file_idx, src) in sources.iter().enumerate() {
        match syn::parse_file(&src.text) {
            Ok(f) => {
                collect_pure_helper_names(&f.items, &mut pure_helpers);
                parsed_files.push(Some(f));
            }
            Err(e) => {
                parse_errors.push(LowerError { file: file_idx, diag: e.into() });
                parsed_files.push(None);
            }
        }
    }
    if !parse_errors.is_empty() {
        return Err(parse_errors);
    }

    for (file_idx, (src, file_opt)) in sources.iter().zip(parsed_files).enumerate() {
        if !src.text.contains("forall") && !src.text.contains("exists") {
            out_sources.push(Source {
                label: src.label.clone(),
                text: src.text.clone(),
                module: src.module.clone(),
            });
            continue;
        }
        let file = file_opt.expect("parsed above");
        let sm = SourceMap::new(&src.text);
        let mut ctx = QuantScanCtx {
            file_idx,
            file_label: &src.label,
            sm: &sm,
            pure_helpers: &pure_helpers,
            stub_ranges: Vec::new(),
            call_spans: Vec::new(),
            quant_uses: Vec::new(),
            by_fn: &mut by_fn,
            errors: &mut quant_errors,
        };
        scan_items_for_quantifiers(&file.items, &src.module, &mut ctx);
        let text = stub_ranges_preserving_columns(&src.text, &ctx.stub_ranges);
        if !ctx.call_spans.is_empty() {
            call_spans_by_file.insert(file_idx, ctx.call_spans);
        }
        if !ctx.quant_uses.is_empty() {
            quant_uses_by_file.insert(file_idx, ctx.quant_uses);
        }
        out_sources.push(Source { label: src.label.clone(), text, module: src.module.clone() });
    }

    Ok((out_sources, by_fn, call_spans_by_file, quant_uses_by_file, quant_errors))
}

fn scan_items_for_quantifiers(items: &[syn::Item], module: &[String], ctx: &mut QuantScanCtx<'_>) {
    for item in items {
        match item {
            syn::Item::Fn(f) => {
                let mut path = module.to_vec();
                path.push(f.sig.ident.to_string());
                let default_path = path.join("::");
                scan_attrs_for_quantifiers(&f.attrs, &default_path, ctx);
            }
            syn::Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    let mut next = module.to_vec();
                    next.push(m.ident.to_string());
                    scan_items_for_quantifiers(sub, &next, ctx);
                }
            }
            syn::Item::Impl(imp) => {
                let prefix = impl_prefix(imp, module);
                for it in &imp.items {
                    if let syn::ImplItem::Fn(m) = it {
                        let default_path = format!("{prefix}::{}", m.sig.ident);
                        scan_attrs_for_quantifiers(&m.attrs, &default_path, ctx);
                    }
                }
            }
            syn::Item::Macro(m) => {
                let segs: Vec<String> =
                    m.mac.path.segments.iter().map(|s| s.ident.to_string()).collect();
                let is_ext = matches!(segs.as_slice(), [n] if n == "external_spec")
                    || matches!(segs.as_slice(), [a, n] if a == "anneal" && n == "external_spec");
                if is_ext {
                    // `parse::parse_external` resolves `external_spec!` paths
                    // from the crate root, independent of the enclosing file
                    // or inline `mod` path.
                    scan_external_tokens(m.mac.tokens.clone(), &[], ctx);
                }
            }
            _ => {}
        }
    }
}

fn impl_prefix(imp: &syn::ItemImpl, module: &[String]) -> String {
    let self_ty = quote::ToTokens::to_token_stream(&imp.self_ty).to_string().replace(' ', "");
    if let Some((_, tr, _)) = &imp.trait_ {
        let tr_str = quote::ToTokens::to_token_stream(tr).to_string().replace(' ', "");
        format!("<{self_ty} as {tr_str}>")
    } else if module.is_empty() {
        self_ty
    } else {
        format!("{}::{self_ty}", module.join("::"))
    }
}

fn scan_external_tokens(tokens: TokenStream, module: &[String], ctx: &mut QuantScanCtx<'_>) {
    // Scan `anneal::external_spec! { ... }` for `mod path { ... }`,
    // `impl ... { ... }`, and `#[anneal::spec(...)]` / `#[cfg_attr(...)]`
    // preceding `fn <name>`.
    let tts: Vec<TokenTree> = tokens.into_iter().collect();
    let mut i = 0;
    let mut pending_specs: Vec<TokenStream> = Vec::new();
    while i < tts.len() {
        if let TokenTree::Punct(p) = &tts[i] {
            if p.as_char() == '#' {
                if let Some(TokenTree::Group(g)) = tts.get(i + 1) {
                    if g.delimiter() == Delimiter::Bracket {
                        if let Some(inner) = extract_spec_stream_from_bracket(g.stream(), true) {
                            pending_specs.push(inner);
                        }
                        i += 2;
                        continue;
                    }
                }
            }
        }
        if let TokenTree::Ident(id) = &tts[i] {
            if id == "mod" {
                let mut next = module.to_vec();
                let mut j = i + 1;
                let mut matched = false;
                while let Some(tt) = tts.get(j) {
                    match tt {
                        TokenTree::Ident(seg) => {
                            next.push(seg.to_string());
                            j += 1;
                        }
                        TokenTree::Punct(p) if p.as_char() == ':' => j += 1,
                        TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                            scan_external_tokens(g.stream(), &next, ctx);
                            i = j + 1;
                            matched = true;
                            break;
                        }
                        _ => break,
                    }
                }
                if matched {
                    continue;
                }
            } else if id == "impl" {
                let mut j = i + 1;
                let mut header = Vec::new();
                let mut matched = false;
                while let Some(tt) = tts.get(j) {
                    if let TokenTree::Group(g) = tt {
                        if g.delimiter() == Delimiter::Brace {
                            let prefix = external_impl_prefix(&header, module);
                            scan_external_tokens(g.stream(), &[prefix], ctx);
                            i = j + 1;
                            matched = true;
                            break;
                        }
                    }
                    header.push(tt.clone());
                    j += 1;
                }
                if matched {
                    continue;
                }
            } else if id == "fn" && !pending_specs.is_empty() {
                if let Some(TokenTree::Ident(fname)) = tts.get(i + 1) {
                    let mut path = module.to_vec();
                    path.push(fname.to_string());
                    let default_path = path.join("::");
                    let resolved = resolve_target_override(&pending_specs, &default_path);
                    for spec_stream in pending_specs.drain(..) {
                        scan_spec_clause_stream(spec_stream, &resolved, ctx);
                    }
                }
            }
        }
        i += 1;
    }
}

fn external_impl_prefix(header: &[TokenTree], module: &[String]) -> String {
    let raw: String = header.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(" ");
    if let Some((tr, ty)) = raw.split_once(" for ") {
        format!("<{} as {}>", ty.replace(' ', ""), tr.replace(' ', ""))
    } else {
        let ty = raw.replace(' ', "");
        if module.is_empty() {
            ty
        } else {
            format!("{}::{ty}", module.join("::"))
        }
    }
}

fn resolve_target_override(streams: &[TokenStream], default_path: &str) -> String {
    for stream in streams {
        let mut cur = Vec::new();
        for tt in stream.clone() {
            if matches!(&tt, TokenTree::Punct(p) if p.as_char() == ',') {
                if let Some(t) = clause_target_value(&cur) {
                    return t;
                }
                cur.clear();
            } else {
                cur.push(tt);
            }
        }
        if let Some(t) = clause_target_value(&cur) {
            return t;
        }
    }
    default_path.to_string()
}

fn clause_target_value(toks: &[TokenTree]) -> Option<String> {
    let [TokenTree::Ident(id), TokenTree::Punct(eq), TokenTree::Literal(lit)] = toks else {
        return None;
    };
    if id == "target" && eq.as_char() == '=' {
        if let Ok(syn::Lit::Str(s)) =
            syn::parse2::<syn::Lit>(TokenStream::from(TokenTree::Literal(lit.clone())))
        {
            return Some(s.value());
        }
    }
    None
}

fn scan_attrs_for_quantifiers(
    attrs: &[syn::Attribute],
    default_path: &str,
    ctx: &mut QuantScanCtx<'_>,
) {
    let streams: Vec<TokenStream> =
        attrs.iter().filter_map(extract_spec_stream_from_attr).collect();
    if streams.is_empty() {
        return;
    }
    let resolved = resolve_target_override(&streams, default_path);
    for inner in streams {
        scan_spec_clause_stream(inner, &resolved, ctx);
    }
}

fn extract_spec_stream_from_tokens(tts: &[TokenTree], bare_ok: bool) -> Option<TokenStream> {
    if bare_ok && tts.len() == 2 {
        if let (TokenTree::Ident(id), TokenTree::Group(g)) = (&tts[0], &tts[1]) {
            if id == "spec" && g.delimiter() == Delimiter::Parenthesis {
                return Some(g.stream());
            }
        }
    }
    if tts.len() == 5 {
        let is_anneal = matches!(&tts[0], TokenTree::Ident(id) if id == "anneal");
        let is_c1 = matches!(&tts[1], TokenTree::Punct(p) if p.as_char() == ':');
        let is_c2 = matches!(&tts[2], TokenTree::Punct(p) if p.as_char() == ':');
        let is_spec = matches!(&tts[3], TokenTree::Ident(id) if id == "spec");
        if is_anneal && is_c1 && is_c2 && is_spec {
            if let TokenTree::Group(g) = &tts[4] {
                if g.delimiter() == Delimiter::Parenthesis {
                    return Some(g.stream());
                }
            }
        }
    }
    None
}

fn extract_spec_stream_from_attr(attr: &syn::Attribute) -> Option<TokenStream> {
    let syn::Meta::List(list) = &attr.meta else { return None };
    let segs: Vec<String> = list.path.segments.iter().map(|s| s.ident.to_string()).collect();
    if segs == ["anneal", "spec"] {
        return Some(list.tokens.clone());
    }
    if segs == ["cfg_attr"] {
        let inner = unwrap_anneal_cfg_attr_args(list.tokens.clone())?;
        return extract_spec_stream_from_tokens(&inner, false);
    }
    None
}

fn extract_spec_stream_from_bracket(stream: TokenStream, bare_ok: bool) -> Option<TokenStream> {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    if tts.len() == 2 {
        if let (TokenTree::Ident(id), TokenTree::Group(g)) = (&tts[0], &tts[1]) {
            if id == "cfg_attr" && g.delimiter() == Delimiter::Parenthesis {
                let inner = unwrap_anneal_cfg_attr_args(g.stream())?;
                return extract_spec_stream_from_tokens(&inner, false);
            }
        }
    }
    extract_spec_stream_from_tokens(&tts, bare_ok)
}

fn scan_spec_clause_stream(stream: TokenStream, default_path: &str, ctx: &mut QuantScanCtx<'_>) {
    // Split clauses at top-level commas.
    let clauses = split_top_commas(stream);

    // Honor an explicit `target = "..."` clause if present.
    let mut fn_path = default_path.to_string();
    for toks in &clauses {
        if let Some(t) = clause_target_value(toks) {
            fn_path = t;
        }
    }

    for toks in &clauses {
        let Some(TokenTree::Ident(head)) = toks.first() else { continue };
        let role = head.to_string();
        if !matches!(role.as_str(), "requires" | "safety_requires" | "ensures") {
            continue;
        }
        let body_toks = &toks[1..];
        if contains_quantifier(body_toks, ctx.pure_helpers) {
            let first_span = toks.first().expect("non-empty").span();
            let last_span = toks.last().expect("non-empty").span();
            let full_span = first_span.join(last_span).unwrap_or(first_span);
            match validate_quantifier_clause(&role, body_toks, full_span, ctx.sm, ctx.pure_helpers)
            {
                Err(diag) => {
                    ctx.errors.push((fn_path.clone(), LowerError { file: ctx.file_idx, diag }));
                    continue;
                }
                Ok(q_records) => {
                    // Replace only each individual `forall(...)`/`exists(...)`
                    // call with `true` before `crate::analyze` so surrounding
                    // expressions in every connective (`||`, `==>`, `if`,
                    // `match`, `&&`) receive full semantic/type checking;
                    // `executable_and_conjuncts` then drops any non-`&&` or
                    // quantifier-overlapping conjunct before runtime emission.
                    for (qs, qu) in q_records {
                        ctx.stub_ranges.push((qs.start_byte, qs.end_byte));
                        ctx.call_spans.push(qs);
                        ctx.quant_uses.push(qu);
                    }
                    ctx.by_fn.entry(fn_path.clone()).or_default().push(UncheckedClause {
                        function: fn_path.clone(),
                        clause_kind: "quantifier".to_string(),
                        clause_role: role,
                        reason:
                            "quantifier clause (`forall`/`exists`) is not executable at runtime"
                                .to_string(),
                        file: Some(ctx.file_label.to_string()),
                        span: Some(ctx.sm.span(full_span)),
                    });
                }
            }
        }
    }
}

/// Detects `forall(...)` or `exists(...)` recursively inside a token slice,
/// ignoring calls to declared `#[anneal::pure]` helpers of the same name and
/// non-call identifier uses such as `exists || y` or `if forall { .. }`.
fn contains_quantifier(
    toks: &[TokenTree],
    pure_helpers: &std::collections::BTreeSet<String>,
) -> bool {
    for (i, tt) in toks.iter().enumerate() {
        match tt {
            TokenTree::Ident(id)
                if (id == "forall" || id == "exists")
                    && !pure_helpers.contains(&id.to_string()) =>
            {
                if let Some(TokenTree::Group(g)) = toks.get(i + 1) {
                    if g.delimiter() == Delimiter::Parenthesis {
                        return true;
                    }
                }
            }
            TokenTree::Group(g) => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                if contains_quantifier(&inner, pure_helpers) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Validates that a clause containing `forall`/`exists` is syntactically well
/// formed (valid clause wrapper, valid quantifier closure binders `|x: T|`,
/// and parseable expression structure via `crate::parse::parse_expr`) and
/// returns the exact source spans of the outer quantifier calls to stub.
fn validate_quantifier_clause(
    role: &str,
    body_toks: &[TokenTree],
    span: Span,
    sm: &SourceMap<'_>,
    pure_helpers: &std::collections::BTreeSet<String>,
) -> Result<Vec<(SrcSpan, check::QuantUse)>, Diagnostic> {
    let [TokenTree::Group(g)] = body_toks else {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            format!("malformed `{role}` clause"),
        ));
    };
    if g.delimiter() != Delimiter::Parenthesis {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            g.span(),
            format!("`{role}` expects parenthesized arguments"),
        ));
    }
    let mut inner: Vec<TokenTree> = g.stream().into_iter().collect();
    if role == "ensures" {
        let is_bar = |t: &TokenTree| matches!(t, TokenTree::Punct(p) if p.as_char() == '|');
        // Mirror `parse::parse_ensures`: accept `|ret| Q`, `|_| Q`, `|| Q`,
        // or a missing closure head.
        let skip = match inner.as_slice() {
            [a, TokenTree::Ident(_), b, ..] if is_bar(a) && is_bar(b) => 3,
            [a, b, ..] if is_bar(a) && is_bar(b) => 2,
            _ => 0,
        };
        inner.drain(..skip);
    }
    if inner.is_empty() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            g.span(),
            "expected an expression inside quantifier clause",
        ));
    }
    let mut records = Vec::new();
    let rewritten = validate_and_stub_quantifiers(&inner, pure_helpers, Some((sm, &mut records)))?;
    crate::parse::parse_expr(rewritten, g.span())?;
    Ok(records)
}

type QuantRecordList<'a> = (&'a SourceMap<'a>, &'a mut Vec<(SrcSpan, check::QuantUse)>);

fn validate_and_stub_quantifiers(
    toks: &[TokenTree],
    pure_helpers: &std::collections::BTreeSet<String>,
    mut record: Option<QuantRecordList<'_>>,
) -> Result<TokenStream, Diagnostic> {
    let mut out = TokenStream::new();
    let mut i = 0;
    while i < toks.len() {
        if let TokenTree::Ident(id) = &toks[i] {
            let name = id.to_string();
            if (name == "forall" || name == "exists") && !pure_helpers.contains(&name) {
                if let Some(TokenTree::Group(g)) = toks.get(i + 1) {
                    if g.delimiter() == Delimiter::Parenthesis {
                        let q_toks: Vec<TokenTree> = g.stream().into_iter().collect();
                        let free_idents =
                            validate_quantifier_closure(&name, &q_toks, g.span(), pure_helpers)?;
                        if let Some((sm, records)) = record.as_mut() {
                            let id_s = sm.span(id.span());
                            let g_s = sm.span(g.span());
                            let start_lc = id.span().start();
                            records.push((
                                SrcSpan {
                                    start_byte: id_s.start_byte,
                                    end_byte: g_s.end_byte,
                                    lo_line: id_s.lo_line,
                                    lo_col: id_s.lo_col,
                                    hi_line: g_s.hi_line,
                                    hi_col: g_s.hi_col,
                                },
                                check::QuantUse {
                                    lo_line: start_lc.line,
                                    lo_col: start_lc.column,
                                    free_idents,
                                },
                            ));
                        }
                        let q_span = id.span().join(g.span()).unwrap_or_else(|| id.span());
                        out.extend([TokenTree::Ident(proc_macro2::Ident::new("true", q_span))]);
                        i += 2;
                        continue;
                    }
                }
            }
        }
        match &toks[i] {
            TokenTree::Group(g) => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                let stubbed = validate_and_stub_quantifiers(
                    &inner,
                    pure_helpers,
                    record.as_mut().map(|(sm, records)| (*sm, &mut **records)),
                )?;
                let mut rebuilt = proc_macro2::Group::new(g.delimiter(), stubbed);
                rebuilt.set_span(g.span());
                out.extend([TokenTree::Group(rebuilt)]);
            }
            other => out.extend([other.clone()]),
        }
        i += 1;
    }
    Ok(out)
}

fn collect_free_idents_in_tokens(
    toks: &[TokenTree],
    bound: &std::collections::BTreeSet<String>,
    pure_helpers: &std::collections::BTreeSet<String>,
    out: &mut std::collections::BTreeSet<String>,
) {
    let mut i = 0;
    while i < toks.len() {
        if let TokenTree::Ident(id) = &toks[i] {
            let name = id.to_string();
            if (name == "forall" || name == "exists") && !pure_helpers.contains(&name) {
                if let Some(TokenTree::Group(g)) = toks.get(i + 1) {
                    if g.delimiter() == Delimiter::Parenthesis {
                        let q_toks: Vec<TokenTree> = g.stream().into_iter().collect();
                        if let Ok(inner_free) =
                            validate_quantifier_closure(&name, &q_toks, g.span(), pure_helpers)
                        {
                            for ident in inner_free {
                                if !bound.contains(&ident) {
                                    out.insert(ident);
                                }
                            }
                        }
                        i += 2;
                        continue;
                    }
                }
            }
            let preceded_by_dot_or_colon = i > 0
                && matches!(&toks[i - 1], TokenTree::Punct(p) if matches!(p.as_char(), '.' | ':'));
            if !preceded_by_dot_or_colon && !bound.contains(&name) {
                out.insert(name);
            }
        } else if let TokenTree::Group(g) = &toks[i] {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            collect_free_idents_in_tokens(&inner, bound, pure_helpers, out);
        }
        i += 1;
    }
}

fn validate_quantifier_closure(
    name: &str,
    toks: &[TokenTree],
    span: Span,
    pure_helpers: &std::collections::BTreeSet<String>,
) -> Result<std::collections::BTreeSet<String>, Diagnostic> {
    if !matches!(toks.first(), Some(TokenTree::Punct(p)) if p.as_char() == '|') {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            format!("`{name}` expects closure binders, e.g. `{name}(|k: u8| ...)`"),
        ));
    }
    let close = toks[1..]
        .iter()
        .position(|tt| matches!(tt, TokenTree::Punct(p) if p.as_char() == '|'))
        .map(|p| p + 1)
        .ok_or_else(|| {
            Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                span,
                format!("unclosed binder list in `{name}`"),
            )
        })?;
    let binders = &toks[1..close];
    if binders.is_empty() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            format!("`{name}` requires at least one bound variable"),
        ));
    }
    let parts: Vec<&[TokenTree]> =
        binders.split(|tt| matches!(tt, TokenTree::Punct(p) if p.as_char() == ',')).collect();
    let mut binder_names = std::collections::BTreeSet::new();
    let mut binder_count = 0usize;
    for (idx, part) in parts.iter().enumerate() {
        if part.is_empty() {
            // Allow only a single trailing comma after at least one binder.
            if idx + 1 == parts.len() && binder_count > 0 {
                continue;
            }
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                span,
                format!("each `{name}` binder must have the form `ident: Ty`"),
            ));
        }
        match part {
            [TokenTree::Ident(b_id), TokenTree::Punct(colon), TokenTree::Ident(ty_id)]
                if colon.as_char() == ':' =>
            {
                let ty_name = ty_id.to_string();
                if ty_name != "bool" && crate::parse::int_ty(&ty_name).is_none() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        ty_id.span(),
                        format!("unsupported `{name}` binder type `{ty_name}`"),
                    ));
                }
                binder_names.insert(b_id.to_string());
                binder_count += 1;
            }
            _ => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    format!("each `{name}` binder must have the form `ident: Ty`"),
                ));
            }
        }
    }
    if binder_count == 0 {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            format!("`{name}` requires at least one bound variable"),
        ));
    }
    let body = &toks[close + 1..];
    if body.is_empty() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            format!("missing body expression in `{name}`"),
        ));
    }
    let stubbed_body = validate_and_stub_quantifiers(body, pure_helpers, None)?;
    crate::parse::parse_expr(stubbed_body, span)?;
    let mut free = std::collections::BTreeSet::new();
    collect_free_idents_in_tokens(body, &binder_names, pure_helpers, &mut free);
    Ok(free)
}

// ---------------------------------------------------------------------------
// Type-directed Rust expression emitter matching Lean lowering 1-to-1
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct IntLit {
    neg: bool,
    mag: u128,
}

impl IntLit {
    fn new(neg: bool, mag: u128) -> Self {
        Self { neg: neg && mag != 0, mag }
    }

    fn negate(self) -> Self {
        Self::new(!self.neg, self.mag)
    }

    fn to_rust(self) -> String {
        format!("rt::MathInt::from_lit({}, {}u128)", self.neg, self.mag)
    }
}

fn int_const_val(t: IntTy, c: IntConst) -> (IntLit, IntTy) {
    let (lo, hi) = t.range();
    match c {
        IntConst::Min => (IntLit::new(lo < 0, lo.unsigned_abs()), t),
        IntConst::Max => (IntLit::new(false, hi), t),
        IntConst::Bits => (
            IntLit::new(false, u128::from(t.bits)),
            IntTy { bits: 32, signed: false, pointer_sized: false },
        ),
    }
}

const U32_TY: IntTy = IntTy { bits: 32, signed: false, pointer_sized: false };
const I32_TY: IntTy = IntTy { bits: 32, signed: true, pointer_sized: false };
const U8_TY: IntTy = IntTy { bits: 8, signed: false, pointer_sized: false };

#[derive(Clone, Debug)]
enum RVal {
    Bool(String),
    Unit(String),
    Int(String, Ty),
    Lit(IntLit),
    UntypedIf(String),
}

impl RVal {
    fn code(self) -> String {
        match self {
            RVal::Bool(s) | RVal::Unit(s) | RVal::Int(s, _) | RVal::UntypedIf(s) => s,
            RVal::Lit(v) => v.to_rust(),
        }
    }

    fn is_untyped(&self) -> bool {
        matches!(self, RVal::Lit(_) | RVal::UntypedIf(_))
    }

    fn settle(self, ty: Ty) -> RVal {
        match self {
            RVal::Lit(v) => RVal::Int(v.to_rust(), ty),
            RVal::UntypedIf(s) => RVal::Int(s, ty),
            other => other,
        }
    }
}

#[derive(Clone)]
struct RustEnv<'a> {
    helpers: &'a BTreeMap<String, (Vec<Ty>, Ty)>,
    names: BTreeMap<String, (String, Ty)>,
}

impl<'a> RustEnv<'a> {
    fn for_fn(f: &SpecFn, helpers: &'a BTreeMap<String, (Vec<Ty>, Ty)>) -> Self {
        let mut names = BTreeMap::new();
        for (i, p) in f.params.iter().enumerate() {
            let ident = param_ident(i, &p.name);
            let expr = match p.ty {
                Ty::Bool | Ty::Unit => ident,
                Ty::Int(it) => from_rust_int(&ident, it),
                Ty::Math | Ty::Never | Ty::Struct(_) => unreachable!(),
            };
            names.insert(p.name.clone(), (expr, p.ty));
        }
        Self { helpers, names }
    }

    fn for_helper(h: &PureFn, helpers: &'a BTreeMap<String, (Vec<Ty>, Ty)>) -> Self {
        let mut names = BTreeMap::new();
        for p in &h.params {
            let ident = local_ident(&p.name);
            let expr = match p.ty {
                Ty::Bool | Ty::Unit => ident,
                Ty::Int(_) | Ty::Math => format!("{ident}.clone()"),
                Ty::Never | Ty::Struct(_) => unreachable!(),
            };
            names.insert(p.name.clone(), (expr, p.ty));
        }
        Self { helpers, names }
    }

    fn with_local(&self, name: &str, ty: Ty) -> Self {
        let mut next = self.clone();
        let ident = local_ident(name);
        let expr = match ty {
            Ty::Bool | Ty::Unit => ident,
            Ty::Int(_) | Ty::Math => format!("{ident}.clone()"),
            Ty::Never | Ty::Struct(_) => unreachable!(),
        };
        next.names.insert(name.to_string(), (expr, ty));
        next
    }

    fn with_ret(&self, binder: &str, ret_ty: Ty) -> Self {
        let mut next = self.clone();
        let expr = match ret_ty {
            Ty::Bool | Ty::Unit => "__anneal_ret".to_string(),
            Ty::Int(it) => from_rust_int("__anneal_ret", it),
            Ty::Math | Ty::Never | Ty::Struct(_) => unreachable!(),
        };
        next.names.insert(binder.to_string(), (expr, ret_ty));
        next
    }

    fn emit_prop(&self, e: &Expr, math: bool, counter: &mut usize) -> String {
        self.emit(e, math, counter).code()
    }

    fn emit(&self, e: &Expr, math: bool, counter: &mut usize) -> RVal {
        let lift = |t: Ty| if math && t.is_integer() { Ty::Math } else { t };
        match &e.kind {
            ExprKind::Bool(b) => RVal::Bool(b.to_string()),
            ExprKind::Unit => RVal::Unit("()".to_string()),
            ExprKind::Int(v, suffix) => {
                let lit = IntLit::new(false, *v);
                match suffix {
                    Some(t) => RVal::Int(lit.to_rust(), lift(Ty::Int(*t))),
                    None => RVal::Lit(lit),
                }
            }
            ExprKind::IntConst(t, c) => {
                let (lit, ty) = int_const_val(*t, *c);
                RVal::Int(lit.to_rust(), lift(Ty::Int(ty)))
            }
            ExprKind::Ident(name) => {
                let (expr, ty) = self
                    .names
                    .get(name)
                    .unwrap_or_else(|| panic!("checked identifier `{name}` missing in RustEnv"));
                match ty {
                    Ty::Bool => RVal::Bool(expr.clone()),
                    Ty::Unit => RVal::Unit(expr.clone()),
                    _ => RVal::Int(expr.clone(), lift(*ty)),
                }
            }
            ExprKind::Paren(inner) => self.emit(inner, math, counter),
            ExprKind::Math(inner) => match self.emit(inner, true, counter) {
                RVal::Lit(v) => RVal::Int(v.to_rust(), Ty::Math),
                RVal::Int(s, _) | RVal::UntypedIf(s) => RVal::Int(s, Ty::Math),
                other => other,
            },
            ExprKind::Old(_) => unreachable!("profile v1 checker rejects `old(...)`"),
            ExprKind::Unary(UnOp::Not, inner) => match self.emit(inner, math, counter) {
                RVal::Bool(b) => RVal::Bool(format!("(!({b}))")),
                RVal::Int(a, Ty::Int(t)) => {
                    RVal::Int(format!("({a}).bit_not({}, {})", t.bits, t.signed), Ty::Int(t))
                }
                other => unreachable!("checked `!` operand: {other:?}"),
            },
            ExprKind::Unary(UnOp::Neg, inner) => {
                if let ExprKind::Int(mag, Some(t)) = inner.kind {
                    let lit = IntLit::new(true, mag);
                    return RVal::Int(lit.to_rust(), lift(Ty::Int(t)));
                }
                match self.emit(inner, math, counter) {
                    RVal::Lit(v) => RVal::Lit(v.negate()),
                    RVal::UntypedIf(s) => RVal::UntypedIf(format!("({s}).neg()")),
                    RVal::Int(s, Ty::Math) => RVal::Int(format!("({s}).neg()"), Ty::Math),
                    other => unreachable!("checked unary `-` operand: {other:?}"),
                }
            }
            ExprKind::Binary(op, l, r) => self.emit_binary(*op, l, r, math, counter),
            ExprKind::Cast(inner, dst) => self.emit_cast(inner, *dst, math, counter),
            ExprKind::Call(name, args) => self.emit_call(name, args, math, counter),
            ExprKind::Method(name, recv, args) => self.emit_method(name, recv, args, math, counter),
            ExprKind::If(c, t, f) => self.emit_if(c, t, f, math, counter),
            ExprKind::Let(b, body) => self.emit_let(b, body, math, counter),
            ExprKind::Match(s, arms) | ExprKind::Matches(s, arms) => {
                self.emit_match(s, arms, math, counter)
            }
            // A field projection needs a struct value, and `emit_checks`
            // rejects every struct-typed item and helper before generating
            // code. The other forms are hint-only.
            ExprKind::Field(..) | ExprKind::Deref(_) | ExprKind::Index(..) | ExprKind::Model(_) => {
                unreachable!("rejected by the checker or by the struct-signature gate")
            }
        }
    }

    fn emit_pair(&self, l: &Expr, r: &Expr, math: bool, counter: &mut usize) -> (RVal, RVal) {
        let a = self.emit(l, math, counter);
        let b = self.emit(r, math, counter);
        match (a, b) {
            (x, RVal::Int(s, ty)) if x.is_untyped() => (x.settle(ty), RVal::Int(s, ty)),
            (RVal::Int(s, ty), y) if y.is_untyped() => (RVal::Int(s, ty), y.settle(ty)),
            (x, y) if math && x.is_untyped() && y.is_untyped() => {
                (x.settle(Ty::Math), y.settle(Ty::Math))
            }
            pair => pair,
        }
    }

    fn emit_binary(&self, op: BinOp, l: &Expr, r: &Expr, math: bool, counter: &mut usize) -> RVal {
        match op {
            BinOp::And => {
                let a = self.emit_prop(l, math, counter);
                let b = self.emit_prop(r, math, counter);
                RVal::Bool(format!("(({a}) && ({b}))"))
            }
            BinOp::Or => {
                let a = self.emit_prop(l, math, counter);
                let b = self.emit_prop(r, math, counter);
                RVal::Bool(format!("(({a}) || ({b}))"))
            }
            BinOp::Implies => {
                let a = self.emit_prop(l, math, counter);
                let b = self.emit_prop(r, math, counter);
                RVal::Bool(format!("((!({a})) || ({b}))"))
            }
            BinOp::Iff => {
                let a = self.emit_prop(l, math, counter);
                let b = self.emit_prop(r, math, counter);
                RVal::Bool(format!("(({a}) == ({b}))"))
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let (a, b) = self.emit_pair(l, r, math, counter);
                let sym = op.rust();
                RVal::Bool(format!("(({}) {sym} ({}))", a.code(), b.code()))
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let (a, b) = self.emit_pair(l, r, false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else {
                    unreachable!("checked bitwise operands")
                };
                let method = match op {
                    BinOp::BitAnd => "bit_and",
                    BinOp::BitOr => "bit_or",
                    BinOp::BitXor => "bit_xor",
                    _ => unreachable!(),
                };
                RVal::Int(
                    format!("({ac}).{method}(&({bc}), {}, {})", t.bits, t.signed),
                    if math { Ty::Math } else { Ty::Int(t) },
                )
            }
            BinOp::Shl | BinOp::Shr => {
                let RVal::Int(ac, Ty::Int(t)) = self.emit(l, false, counter) else {
                    unreachable!("checked shift lhs")
                };
                let amt = self.emit(r, false, counter).code();
                let term = if matches!(op, BinOp::Shl) {
                    format!("({ac}).shift_left(({amt}).to_u32_clamped(), {}, {})", t.bits, t.signed)
                } else {
                    format!("({ac}).shift_right(({amt}).to_u32_clamped())")
                };
                RVal::Int(term, if math { Ty::Math } else { Ty::Int(t) })
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let (a, b) = self.emit_pair(l, r, math, counter);
                let ac = a.code();
                let bc = b.code();
                let method = match op {
                    BinOp::Add => "add",
                    BinOp::Sub => "sub",
                    BinOp::Mul => "mul",
                    BinOp::Div => "tdiv",
                    BinOp::Rem => "tmod",
                    _ => unreachable!(),
                };
                RVal::Int(format!("({ac}).{method}(&({bc}))"), Ty::Math)
            }
        }
    }

    fn emit_cast(&self, inner: &Expr, dst: IntTy, math: bool, counter: &mut usize) -> RVal {
        let term = match self.emit(inner, false, counter) {
            RVal::Bool(b) => {
                format!("(if {b} {{ rt::MathInt::one() }} else {{ rt::MathInt::zero() }})")
            }
            RVal::Int(a, Ty::Int(src)) if src.fits_in(dst) => a,
            RVal::Int(a, _) => format!("({a}).wrap_into({}, {})", dst.bits, dst.signed),
            RVal::Lit(v) => {
                format!("({}).wrap_into({}, {})", v.to_rust(), dst.bits, dst.signed)
            }
            RVal::UntypedIf(a) => {
                if I32_TY.fits_in(dst) {
                    a
                } else {
                    format!("({a}).wrap_into({}, {})", dst.bits, dst.signed)
                }
            }
            RVal::Unit(_) => unreachable!("checked cast cannot take `()`"),
        };
        RVal::Int(term, if math { Ty::Math } else { Ty::Int(dst) })
    }

    fn emit_intrinsic_op(
        &self,
        name: &str,
        args: &[Expr],
        math: bool,
        counter: &mut usize,
    ) -> RVal {
        let family = ["wrapping_", "no_overflow_", "saturating_"]
            .into_iter()
            .find_map(|f| name.strip_prefix(f).map(|op| (f, op)));

        if let Some(("wrapping_", op @ ("shl" | "shr"))) = family {
            let RVal::Int(a, Ty::Int(t)) = self.emit(&args[0], false, counter) else {
                unreachable!("checked wrapping shift lhs")
            };
            let n = self.emit(&args[1], false, counter).settle(Ty::Int(U32_TY)).code();
            let term = if op == "shl" {
                format!("({a}).wrapping_shl(&({n}), {}, {})", t.bits, t.signed)
            } else {
                format!("({a}).wrapping_shr(&({n}), {})", t.bits)
            };
            return RVal::Int(term, if math { Ty::Math } else { Ty::Int(t) });
        }

        if let Some((family, op)) = family {
            let (t, exact) = match op {
                "add" | "sub" | "mul" | "div" => {
                    let (a, b) = self.emit_pair(&args[0], &args[1], false, counter);
                    let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else {
                        unreachable!("checked intrinsic pair")
                    };
                    let m = match op {
                        "add" => "add",
                        "sub" => "sub",
                        "mul" => "mul",
                        "div" => "tdiv",
                        _ => unreachable!(),
                    };
                    (t, format!("({ac}).{m}(&({bc}))"))
                }
                "neg" => {
                    let RVal::Int(a, Ty::Int(t)) = self.emit(&args[0], false, counter) else {
                        unreachable!("checked neg operand")
                    };
                    (t, format!("({a}).neg()"))
                }
                _ => unreachable!("checked intrinsic `{name}`"),
            };
            let ty = if math { Ty::Math } else { Ty::Int(t) };
            return match family {
                "wrapping_" => {
                    RVal::Int(format!("({exact}).wrap_into({}, {})", t.bits, t.signed), ty)
                }
                "no_overflow_" => {
                    RVal::Bool(format!("({exact}).in_range({}, {})", t.bits, t.signed))
                }
                "saturating_" => {
                    if op == "div" && !t.signed {
                        RVal::Int(exact, ty)
                    } else {
                        RVal::Int(format!("({exact}).saturate({}, {})", t.bits, t.signed), ty)
                    }
                }
                _ => unreachable!(),
            };
        }

        if name == "abs_diff" {
            let (a, b) = self.emit_pair(&args[0], &args[1], false, counter);
            let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else {
                unreachable!("checked abs_diff pair")
            };
            let unsigned = IntTy { signed: false, ..t };
            return RVal::Int(
                format!("({ac}).sub(&({bc})).abs()"),
                if math { Ty::Math } else { Ty::Int(unsigned) },
            );
        }

        unreachable!("checked intrinsic `{name}`")
    }

    fn emit_call(&self, name: &str, args: &[Expr], math: bool, counter: &mut usize) -> RVal {
        if name.starts_with("no_overflow_") {
            return self.emit_intrinsic_op(name, args, math, counter);
        }

        let (param_tys, ret_ty) =
            self.helpers.get(name).unwrap_or_else(|| panic!("checked helper `{name}` missing"));
        let lowered_args: Vec<String> = args
            .iter()
            .zip(param_tys)
            .map(|(arg, pty)| self.emit(arg, false, counter).settle(*pty).code())
            .collect();
        let call = format!("{}({})", pure_helper_ident(name), lowered_args.join(", "));
        match ret_ty {
            Ty::Bool => RVal::Bool(call),
            Ty::Unit => RVal::Unit(call),
            t => RVal::Int(call, if math { Ty::Math } else { *t }),
        }
    }

    fn emit_method(
        &self,
        name: &str,
        recv: &Expr,
        args: &[Expr],
        math: bool,
        counter: &mut usize,
    ) -> RVal {
        let ty = |t: IntTy| if math { Ty::Math } else { Ty::Int(t) };
        if matches!(
            name,
            "wrapping_add"
                | "wrapping_sub"
                | "wrapping_mul"
                | "wrapping_neg"
                | "wrapping_shl"
                | "wrapping_shr"
                | "no_overflow_add"
                | "no_overflow_sub"
                | "no_overflow_mul"
                | "no_overflow_neg"
                | "no_overflow_div"
                | "saturating_add"
                | "saturating_sub"
                | "saturating_mul"
                | "saturating_neg"
                | "saturating_div"
                | "abs_diff"
        ) {
            let operands: Vec<Expr> = std::iter::once(recv).chain(args).cloned().collect();
            return self.emit_intrinsic_op(name, &operands, math, counter);
        }
        match name {
            "min" | "max" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else {
                    unreachable!("checked min/max")
                };
                RVal::Int(format!("::core::cmp::{name}({ac}, {bc})"), ty(t))
            }
            "clamp" => {
                let (a, lo) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(loc, _)) = (a, lo) else {
                    unreachable!("checked clamp")
                };
                let hi = self.emit(&args[1], false, counter).settle(Ty::Int(t)).code();
                RVal::Int(format!("::core::cmp::min(::core::cmp::max({ac}, {loc}), {hi})"), ty(t))
            }
            "is_power_of_two" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                RVal::Bool(format!("({a}).is_power_of_two({})", t.bits))
            }
            "is_ascii"
            | "is_ascii_alphabetic"
            | "is_ascii_uppercase"
            | "is_ascii_lowercase"
            | "is_ascii_alphanumeric"
            | "is_ascii_digit"
            | "is_ascii_hexdigit"
            | "is_ascii_punctuation"
            | "is_ascii_graphic"
            | "is_ascii_whitespace"
            | "is_ascii_control" => {
                let RVal::Int(a, _) = self.emit(recv, false, counter) else { unreachable!() };
                RVal::Bool(format!("(({a}).to_u8().{name}())"))
            }
            "to_ascii_uppercase" | "to_ascii_lowercase" => {
                let RVal::Int(a, _) = self.emit(recv, false, counter) else { unreachable!() };
                RVal::Int(
                    format!("rt::MathInt::from_u128((({a}).to_u8().{name}()) as u128)"),
                    ty(U8_TY),
                )
            }
            "is_multiple_of" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                RVal::Bool(format!("(({}).tmod(&({})) == rt::MathInt::zero())", a.code(), b.code()))
            }
            "div_ceil" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else { unreachable!() };
                RVal::Int(format!("({ac}).div_ceil(&({bc}))"), ty(t))
            }
            "next_multiple_of" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else { unreachable!() };
                RVal::Int(format!("({ac}).next_multiple_of(&({bc}))"), ty(t))
            }
            "rotate_left" | "rotate_right" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                let n = self.emit(&args[0], false, counter).settle(Ty::Int(U32_TY)).code();
                RVal::Int(format!("({a}).{name}(&({n}), {}, {})", t.bits, t.signed), ty(t))
            }
            "is_positive" => {
                let RVal::Int(a, _) = self.emit(recv, false, counter) else { unreachable!() };
                RVal::Bool(format!("(({a}) > rt::MathInt::zero())"))
            }
            "is_negative" => {
                let RVal::Int(a, _) = self.emit(recv, false, counter) else { unreachable!() };
                RVal::Bool(format!("(({a}) < rt::MathInt::zero())"))
            }
            "signum" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                RVal::Int(format!("({a}).signum()"), ty(t))
            }
            "unsigned_abs" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                RVal::Int(format!("({a}).abs()"), ty(IntTy { signed: false, ..t }))
            }
            "saturating_abs" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                RVal::Int(format!("({a}).abs().saturate({}, {})", t.bits, t.signed), ty(t))
            }
            "wrapping_abs" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                RVal::Int(format!("({a}).abs().wrap_into({}, {})", t.bits, t.signed), ty(t))
            }
            "cast_signed" | "cast_unsigned" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                let target = IntTy { signed: name == "cast_signed", ..t };
                RVal::Int(
                    format!("({a}).wrap_into({}, {})", target.bits, target.signed),
                    ty(target),
                )
            }
            "wrapping_div" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else { unreachable!() };
                let q = format!("({ac}).tdiv(&({bc}))");
                let term = if t.signed { format!("{q}.wrap_into({}, true)", t.bits) } else { q };
                RVal::Int(term, ty(t))
            }
            "wrapping_rem" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else { unreachable!() };
                RVal::Int(format!("({ac}).tmod(&({bc}))"), ty(t))
            }
            "wrapping_div_euclid" | "div_euclid" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else { unreachable!() };
                RVal::Int(format!("({ac}).div_euclid(&({bc}), {}, {})", t.bits, t.signed), ty(t))
            }
            "wrapping_rem_euclid" | "rem_euclid" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else { unreachable!() };
                RVal::Int(format!("({ac}).emod(&({bc}))"), ty(t))
            }
            "swap_bytes" | "reverse_bits" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                RVal::Int(format!("({a}).{name}({}, {})", t.bits, t.signed), ty(t))
            }
            "count_ones" | "count_zeros" | "leading_zeros" | "trailing_zeros" | "leading_ones"
            | "trailing_ones" | "ilog2" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                RVal::Int(format!("({a}).{name}({})", t.bits), ty(U32_TY))
            }
            "next_power_of_two" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                RVal::Int(format!("({a}).next_power_of_two({})", t.bits), ty(t))
            }
            "unbounded_shl" | "unbounded_shr" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                let n = self.emit(&args[0], false, counter).settle(Ty::Int(U32_TY)).code();
                RVal::Int(format!("({a}).{name}(&({n}), {}, {})", t.bits, t.signed), ty(t))
            }
            "midpoint" => {
                let (a, b) = self.emit_pair(recv, &args[0], false, counter);
                let (RVal::Int(ac, Ty::Int(t)), RVal::Int(bc, _)) = (a, b) else { unreachable!() };
                RVal::Int(format!("({ac}).midpoint(&({bc}))"), ty(t))
            }
            "wrapping_add_signed"
            | "wrapping_sub_signed"
            | "saturating_add_signed"
            | "saturating_sub_signed"
            | "wrapping_add_unsigned"
            | "wrapping_sub_unsigned"
            | "saturating_add_unsigned"
            | "saturating_sub_unsigned" => {
                let RVal::Int(a, Ty::Int(t)) = self.emit(recv, false, counter) else {
                    unreachable!()
                };
                let operand_signed = !name.ends_with("_unsigned");
                let u = IntTy { signed: operand_signed, ..t };
                let b = self.emit(&args[0], false, counter).settle(Ty::Int(u)).code();
                let op = if name.contains("_sub_") { "sub" } else { "add" };
                let finish = if name.starts_with("wrapping_") { "wrap_into" } else { "saturate" };
                RVal::Int(format!("({a}).{op}(&({b})).{finish}({}, {})", t.bits, t.signed), ty(t))
            }
            _ => unreachable!("checked method `{name}`"),
        }
    }

    fn emit_if(&self, c: &Expr, t: &Expr, f: &Expr, math: bool, counter: &mut usize) -> RVal {
        let cond = self.emit_prop(c, math, counter);
        let a = self.emit(t, math, counter);
        let b = self.emit(f, math, counter);
        combine_rvals(&cond, a, b, math)
    }

    fn emit_let(&self, b: &LetBinding, body: &Expr, math: bool, counter: &mut usize) -> RVal {
        let (init_code, bound_ty) = match b.ty {
            Some(Ty::Int(t)) => {
                let v = self.emit(&b.init, false, counter).settle(Ty::Int(t));
                (v.code(), Ty::Int(t))
            }
            Some(ty) => {
                let v = self.emit(&b.init, math, counter);
                (v.code(), ty)
            }
            None => match self.emit(&b.init, math, counter) {
                RVal::Bool(s) => (s, Ty::Bool),
                RVal::Unit(s) => (s, Ty::Unit),
                RVal::Int(s, ty) => (s, ty),
                other => (other.settle(Ty::Math).code(), Ty::Math),
            },
        };
        let next = self.with_local(&b.name, bound_ty);
        let res = next.emit(body, math, counter);
        let ident = local_ident(&b.name);
        wrap_rval(&format!("let {ident} = {init_code};"), res)
    }

    fn emit_match(&self, s: &Expr, arms: &[Arm], math: bool, counter: &mut usize) -> RVal {
        let scrut_id = *counter;
        *counter += 1;
        let scrut_var = format!("__anneal_scrut_{scrut_id}");
        let (scrut_code, scrut_ty) = match self.emit(s, math, counter) {
            RVal::Bool(c) => (c, Ty::Bool),
            RVal::Int(c, ty) => (c, ty),
            untyped => {
                let typed = arms
                    .iter()
                    .flat_map(|a| &a.pats)
                    .flat_map(|p| match &p.kind {
                        PatKind::Range(lo, hi) => vec![&lo.kind, &hi.kind],
                        kind => vec![kind],
                    })
                    .find_map(|kind| match *kind {
                        PatKind::Int { suffix: Some(t), .. } => Some(Ty::Int(t)),
                        PatKind::IntConst(t, c) => Some(Ty::Int(int_const_val(t, c).1)),
                        _ => None,
                    });
                let ty = typed.unwrap_or(Ty::Math);
                (untyped.settle(ty).code(), ty)
            }
        };

        let mut arm_rvals: Vec<(Option<String>, RVal)> = Vec::with_capacity(arms.len());
        for arm in arms {
            let mut pat_conds = Vec::new();
            let mut catch_all = false;
            let mut bind_name = arm.at.as_ref().map(|(n, _)| n.as_str());
            for p in &arm.pats {
                match &p.kind {
                    PatKind::Wild => catch_all = true,
                    PatKind::Bind(n) => {
                        catch_all = true;
                        bind_name = Some(n.as_str());
                    }
                    PatKind::Bool(b) => {
                        pat_conds.push(format!("({scrut_var} == {b})"));
                    }
                    PatKind::Int { neg, mag, .. } => {
                        let lit = IntLit::new(*neg, *mag).to_rust();
                        pat_conds.push(format!("({scrut_var} == {lit})"));
                    }
                    PatKind::IntConst(t, c) => {
                        let lit = int_const_val(*t, *c).0.to_rust();
                        pat_conds.push(format!("({scrut_var} == {lit})"));
                    }
                    PatKind::Range(lo, hi) => {
                        let lo_s = pat_int_val(lo).to_rust();
                        let hi_s = pat_int_val(hi).to_rust();
                        pat_conds.push(format!("({scrut_var} >= {lo_s} && {scrut_var} <= {hi_s})"));
                    }
                }
            }
            let pat_cond = if catch_all {
                None
            } else if pat_conds.len() == 1 {
                pat_conds.pop()
            } else {
                Some(format!("({})", pat_conds.join(" || ")))
            };
            let (arm_env, bind_stmt) = match bind_name {
                Some(n) => {
                    let v = local_ident(n);
                    let assign = match scrut_ty {
                        Ty::Bool | Ty::Unit => format!("let {v} = {scrut_var};"),
                        _ => format!("let {v} = {scrut_var}.clone();"),
                    };
                    (self.with_local(n, scrut_ty), Some(assign))
                }
                None => (self.clone(), None),
            };
            let full_cond = match (&pat_cond, &arm.guard) {
                (None, None) => None,
                (Some(pc), None) => Some(pc.clone()),
                (pc, Some(g)) => {
                    let gc = arm_env.emit_prop(g, math, counter);
                    let guarded = match &bind_stmt {
                        Some(bs) => format!("{{ {bs} {gc} }}"),
                        None => gc,
                    };
                    Some(match pc {
                        Some(p) => format!("({p} && {guarded})"),
                        None => guarded,
                    })
                }
            };
            let mut body_val = arm_env.emit(&arm.body, math, counter);
            if let Some(bs) = &bind_stmt {
                body_val = wrap_rval(bs, body_val);
            }
            arm_rvals.push((full_cond, body_val));
        }

        let (_, mut acc) = arm_rvals.pop().expect("match has at least one arm");
        for (cond_opt, arm_val) in arm_rvals.into_iter().rev() {
            let cond = cond_opt.expect("only the last arm is a catch-all");
            acc = combine_rvals(&cond, arm_val, acc, math);
        }
        wrap_rval(&format!("let {scrut_var} = {scrut_code};"), acc)
    }
}

fn pat_int_val(p: &Pat) -> IntLit {
    match p.kind {
        PatKind::Int { neg, mag, .. } => IntLit::new(neg, mag),
        PatKind::IntConst(t, c) => int_const_val(t, c).0,
        _ => unreachable!("only integer patterns are range bounds"),
    }
}

fn combine_rvals(cond: &str, a: RVal, b: RVal, math: bool) -> RVal {
    let ite = |x: &str, y: &str| format!("(if {cond} {{ {x} }} else {{ {y} }})");
    match (a, b) {
        (RVal::Bool(x), RVal::Bool(y)) => RVal::Bool(ite(&x, &y)),
        (RVal::Unit(x), RVal::Unit(y)) => RVal::Unit(ite(&x, &y)),
        (x, y) if x.is_untyped() && y.is_untyped() => {
            let expr = ite(&x.code(), &y.code());
            if math {
                RVal::Int(expr, Ty::Math)
            } else {
                RVal::UntypedIf(expr)
            }
        }
        (x, RVal::Int(y, ty)) if x.is_untyped() => RVal::Int(ite(&x.settle(ty).code(), &y), ty),
        (RVal::Int(x, ty), y) if y.is_untyped() => RVal::Int(ite(&x, &y.settle(ty).code()), ty),
        (RVal::Int(x, tx), RVal::Int(y, _)) => RVal::Int(ite(&x, &y), tx),
        (a, b) => unreachable!("checked branch types mismatch: {a:?} vs {b:?}"),
    }
}

fn wrap_rval(stmt: &str, v: RVal) -> RVal {
    let blk = |s: String| format!("{{ {stmt} {s} }}");
    match v {
        RVal::Bool(s) => RVal::Bool(blk(s)),
        RVal::Unit(s) => RVal::Unit(blk(s)),
        RVal::Int(s, ty) => RVal::Int(blk(s), ty),
        RVal::Lit(v) => RVal::UntypedIf(blk(v.to_rust())),
        RVal::UntypedIf(s) => RVal::UntypedIf(blk(s)),
    }
}

fn emit_conj(exprs: &[&Expr], env: &RustEnv<'_>) -> Option<String> {
    if exprs.is_empty() {
        return None;
    }
    let mut counter = 0usize;
    let parts: Vec<String> = exprs.iter().map(|e| env.emit_prop(e, false, &mut counter)).collect();
    if parts.len() == 1 {
        Some(parts.into_iter().next().expect("len 1"))
    } else {
        Some(format!("({})", parts.join(" && ")))
    }
}

fn emit_ensures_conj(
    f: &SpecFn,
    ensures: &[(Option<&str>, &Expr)],
    helpers: &BTreeMap<String, (Vec<Ty>, Ty)>,
) -> Option<String> {
    if ensures.is_empty() || f.ret == Ty::Never {
        return None;
    }
    let base = RustEnv::for_fn(f, helpers);
    let mut counter = 0usize;
    let mut parts = Vec::with_capacity(ensures.len());
    for (binder, body) in ensures {
        let env = match binder {
            Some(b) => base.with_ret(b, f.ret),
            None => base.clone(),
        };
        parts.push(env.emit_prop(body, false, &mut counter));
    }
    if parts.len() == 1 {
        Some(parts.into_iter().next().expect("len 1"))
    } else {
        Some(format!("({})", parts.join(" && ")))
    }
}

fn emit_pure_helper(h: &PureFn, helpers: &BTreeMap<String, (Vec<Ty>, Ty)>, out: &mut String) {
    let env = RustEnv::for_helper(h, helpers);
    let mut counter = 0usize;
    let body = env.emit(&h.body, false, &mut counter).settle(h.ret).code();
    let params: Vec<String> =
        h.params.iter().map(|p| format!("{}: {}", local_ident(&p.name), rt_ty(p.ty))).collect();
    out.push_str(&format!(
        "fn {}({}) -> {} {{\n    {body}\n}}\n\n",
        pure_helper_ident(&h.name),
        params.join(", "),
        rt_ty(h.ret)
    ));
}

/// Injectively encodes any valid Rust identifier into an ASCII identifier
/// suffix (`_` -> `__`, non-ASCII/punctuation -> `_u{:x}_`) so distinct
/// Unicode or raw (`r#...`) identifiers can never collide.
fn mangle_ident_injective(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for c in name.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(c);
        } else if c == '_' {
            out.push_str("__");
        } else {
            out.push_str(&format!("_u{:x}_", c as u32));
        }
    }
    out
}

fn param_ident(idx: usize, name: &str) -> String {
    format!("__anneal_p{idx}_{}", mangle_ident_injective(name))
}

fn local_ident(name: &str) -> String {
    format!("__anneal_v_{}", mangle_ident_injective(name))
}

fn pure_helper_ident(name: &str) -> String {
    format!("__anneal_pure_{}", mangle_ident_injective(name))
}

fn rt_ty(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "bool",
        Ty::Unit => "()",
        Ty::Int(_) | Ty::Math => "rt::MathInt",
        Ty::Never => "!",
        Ty::Struct(_) => unreachable!("struct signatures rejected before `emit_checks` codegen"),
    }
}

fn rust_sig_ty(ty: Ty) -> String {
    match ty {
        Ty::Bool => "bool".to_string(),
        Ty::Unit => "()".to_string(),
        Ty::Int(t) => t.rust_name(),
        Ty::Never => "!".to_string(),
        Ty::Math => unreachable!("`math` is not a Rust signature type"),
        Ty::Struct(_) => unreachable!("struct signatures rejected before `emit_checks` codegen"),
    }
}

fn from_rust_int(ident: &str, t: IntTy) -> String {
    if t.signed {
        format!("rt::MathInt::from_i128({ident} as i128)")
    } else {
        format!("rt::MathInt::from_u128({ident} as u128)")
    }
}

fn normalize_crate_path(raw: &str) -> Result<String, Diagnostic> {
    if raw.is_empty() {
        return Ok(String::new());
    }
    let trimmed = raw.strip_suffix("::").unwrap_or(raw);
    let invalid = || {
        Diagnostic::new(
            "E_ANNEAL_INVALID_OPTIONS",
            Span::call_site(),
            format!("invalid `--crate-path` `{raw}`: expected a Rust module path or empty string"),
        )
    };
    if trimmed.is_empty() || trimmed.contains(char::is_whitespace) {
        return Err(invalid());
    }
    let parsed: syn::Path = syn::parse_str(trimmed).map_err(|_| invalid())?;
    if parsed.segments.is_empty() || parsed.segments.iter().any(|s| !s.arguments.is_none()) {
        return Err(invalid());
    }
    Ok(trimmed.to_string())
}

/// Adjusts a relative path written in the enclosing module so it resolves to
/// the same target from inside the generated child `pub mod`. When
/// `allow_stdlib_roots` is true (types/traits inside `<Ty as Trait>`),
/// `core::`/`std::`/`alloc::` paths pass through; crate-relative function
/// paths keep `allow_stdlib_roots = false` so local `mod core`/`mod std`
/// items resolve inside the target crate.
fn resolve_from_child_mod(
    path: &str,
    normalized_crate_path: &str,
    allow_stdlib_roots: bool,
) -> String {
    if path.starts_with("::") || path.starts_with("crate::") {
        return path.to_string();
    }
    if allow_stdlib_roots
        && (path.starts_with("core::") || path.starts_with("std::") || path.starts_with("alloc::"))
    {
        return path.to_string();
    }
    if path == "self" {
        return "super".to_string();
    }
    if let Some(rest) = path.strip_prefix("self::") {
        return format!("super::{rest}");
    }
    if path == "super" {
        return "super::super".to_string();
    }
    if let Some(rest) = path.strip_prefix("super::") {
        return format!("super::super::{rest}");
    }
    let prefix = if normalized_crate_path.is_empty() || normalized_crate_path == "self" {
        "super".to_string()
    } else if let Some(rest) = normalized_crate_path.strip_prefix("self::") {
        format!("super::{rest}")
    } else if normalized_crate_path == "super" {
        "super::super".to_string()
    } else if let Some(rest) = normalized_crate_path.strip_prefix("super::") {
        format!("super::super::{rest}")
    } else {
        normalized_crate_path.to_string()
    };
    format!("{prefix}::{path}")
}

/// Finds the matching closing `>` for a leading `<...>` qualified trait path
/// and splits its interior at the top-level ` as ` delimiter.
fn split_qself_path(path: &str) -> Option<(&str, &str, &str)> {
    if !path.starts_with('<') {
        return None;
    }
    let bytes = path.as_bytes();
    let mut depth = 0usize;
    let mut close = None;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'<' => depth += 1,
            b'>' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let close_idx = close?;
    let inside = &path[1..close_idx];
    let tail = &path[close_idx + 1..];
    // Find ` as ` at nesting depth 0 inside `<...>`.
    let ib = inside.as_bytes();
    let mut d = 0usize;
    for i in 0..ib.len() {
        match ib[i] {
            b'<' | b'(' | b'[' => d += 1,
            b'>' | b')' | b']' => d = d.saturating_sub(1),
            b' ' if d == 0 && inside[i..].starts_with(" as ") => {
                return Some((inside[..i].trim(), inside[i + 4..].trim(), tail));
            }
            _ => {}
        }
    }
    None
}

fn qualify_syn_path(path: &mut syn::Path, crate_path: &str) {
    let primitives = [
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
        "bool", "char", "str", "f32", "f64",
    ];
    for seg in &mut path.segments {
        if let syn::PathArguments::AngleBracketed(ab) = &mut seg.arguments {
            for arg in &mut ab.args {
                if let syn::GenericArgument::Type(t) = arg {
                    qualify_syn_type(t, crate_path);
                }
            }
        }
    }
    if path.leading_colon.is_some() {
        return;
    }
    let first = path.segments.first().map(|s| s.ident.to_string()).unwrap_or_default();
    if path.segments.len() == 1 && primitives.contains(&first.as_str()) {
        return;
    }
    if matches!(first.as_str(), "crate" | "core" | "std" | "alloc") {
        return;
    }
    let raw = quote::ToTokens::to_token_stream(&*path).to_string().replace(" :: ", "::");
    let resolved = resolve_from_child_mod(&raw, crate_path, true);
    if let Ok(new_path) = syn::parse_str::<syn::Path>(&resolved) {
        *path = new_path;
    }
}

fn qualify_syn_type(ty: &mut syn::Type, crate_path: &str) {
    match ty {
        syn::Type::Path(tp) => {
            if let Some(qs) = &mut tp.qself {
                qualify_syn_type(&mut qs.ty, crate_path);
                if qs.position > 0 && qs.position <= tp.path.segments.len() {
                    let mut trait_path = syn::Path {
                        leading_colon: tp.path.leading_colon,
                        segments: tp.path.segments.iter().take(qs.position).cloned().collect(),
                    };
                    qualify_syn_path(&mut trait_path, crate_path);
                    let new_pos = trait_path.segments.len();
                    let tail: Vec<_> = tp.path.segments.iter().skip(qs.position).cloned().collect();
                    tp.path.leading_colon = trait_path.leading_colon;
                    tp.path.segments = trait_path.segments;
                    for seg in tail {
                        tp.path.segments.push(seg);
                    }
                    qs.position = new_pos;
                }
            } else {
                qualify_syn_path(&mut tp.path, crate_path);
            }
        }
        syn::Type::Array(a) => qualify_syn_type(&mut a.elem, crate_path),
        syn::Type::Slice(s) => qualify_syn_type(&mut s.elem, crate_path),
        syn::Type::Reference(r) => qualify_syn_type(&mut r.elem, crate_path),
        syn::Type::Ptr(p) => qualify_syn_type(&mut p.elem, crate_path),
        syn::Type::Paren(p) => qualify_syn_type(&mut p.elem, crate_path),
        syn::Type::Group(g) => qualify_syn_type(&mut g.elem, crate_path),
        syn::Type::Tuple(t) => {
            for elem in &mut t.elems {
                qualify_syn_type(elem, crate_path);
            }
        }
        _ => {}
    }
}

fn format_syn_tokens(ts: TokenStream) -> String {
    ts.to_string()
        .replace(" :: ", "::")
        .replace(" < ", "<")
        .replace("< ", "<")
        .replace(" >", ">")
        .replace(" , ", ", ")
        .replace(" ; ", "; ")
        .replace("[ ", "[")
        .replace(" ]", "]")
        .replace("( ", "(")
        .replace(" )", ")")
        .replace("& ", "&")
}

fn qualify_type_str(raw: &str, crate_path: &str) -> String {
    if let Ok(mut ty) = syn::parse_str::<syn::Type>(raw) {
        qualify_syn_type(&mut ty, crate_path);
        return format_syn_tokens(quote::ToTokens::to_token_stream(&ty));
    }
    raw.to_string()
}

fn qualify_trait_path_str(raw: &str, crate_path: &str) -> String {
    if let Ok(mut path) = syn::parse_str::<syn::Path>(raw) {
        qualify_syn_path(&mut path, crate_path);
        return format_syn_tokens(quote::ToTokens::to_token_stream(&path));
    }
    resolve_from_child_mod(raw, crate_path, true)
}

fn call_target(path: &str, crate_path: &str) -> String {
    if let Some((ty, tr, tail)) = split_qself_path(path) {
        let q_ty = qualify_type_str(ty, crate_path);
        let q_tr = qualify_trait_path_str(tr, crate_path);
        return format!("<{q_ty} as {q_tr}>{tail}");
    }
    resolve_from_child_mod(path, crate_path, false)
}

// ---------------------------------------------------------------------------
// Output rendering: wrappers + property-test harnesses
// ---------------------------------------------------------------------------

fn render_wrappers(
    helper_defs: &str,
    plans: &[FnCheckPlan<'_>],
    opts: &EmitChecksOptions,
) -> String {
    let mut out = String::new();
    out.push_str(LICENSE_HEADER);
    out.push_str("\n// Generated by `anneal-spec-lower emit-checks`. Do not edit.\n");
    out.push_str("// Advisory runtime contract wrappers (`#[cfg(anneal_checks)]`);\n");
    out.push_str("// outside Anneal's TCB and never consumed by proofs.\n");
    out.push_str("// Compatible with `#![no_std]` crates (uses `core` and sysroot `alloc`).\n");
    out.push_str(
        "// Crates compiling with `unexpected_cfgs` enabled should declare\n\
         // `cfg(anneal_checks)` via `[lints.rust]` `check-cfg` or\n\
         // `--check-cfg=cfg(anneal_checks)`.\n\n",
    );
    out.push_str("#[cfg(anneal_checks)]\n");
    out.push_str(
        "#[allow(dead_code, missing_docs, non_snake_case, unreachable_code, unreachable_pub, \
         unused_assignments, unused_mut, unused_parens, unused_qualifications, \
         unused_variables, clippy::all)]\n",
    );
    out.push_str("pub mod anneal_checks_wrappers {\n");
    out.push_str(MATH_INT_RUNTIME);
    out.push('\n');
    if !helper_defs.is_empty() {
        for line in helper_defs.lines() {
            if line.is_empty() {
                out.push('\n');
            } else {
                out.push_str("    ");
                out.push_str(line);
                out.push('\n');
            }
        }
    }

    for plan in plans {
        emit_predicates(plan, &mut out, "    ");
        emit_wrapper_fn(plan, opts, &mut out);
    }

    out.push_str("}\n");
    out
}

fn emit_predicates(plan: &FnCheckPlan<'_>, out: &mut String, indent: &str) {
    let f = plan.spec;
    let params_sig: Vec<String> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}: {}", param_ident(i, &p.name), rust_sig_ty(p.ty)))
        .collect();
    let params_sig_str = params_sig.join(", ");

    for u in &plan.unchecked {
        out.push_str(&format!(
            "{indent}// UNCHECKED CLAUSE [{} / {}]: {}\n",
            u.clause_kind, u.clause_role, u.reason
        ));
    }

    let pre_expr = match (&plan.safety_code, &plan.behavior_code) {
        (Some(s), Some(b)) => format!("({s}) && ({b})"),
        (Some(s), None) => s.clone(),
        (None, Some(b)) => b.clone(),
        (None, None) => "true".to_string(),
    };
    out.push_str(&format!(
        "{indent}pub fn pre_{}({params_sig_str}) -> bool {{\n{indent}    {pre_expr}\n{indent}}}\n\n",
        plan.slug
    ));

    if f.ret != Ty::Never {
        let mut post_params = params_sig;
        post_params.push(format!("__anneal_ret: {}", rust_sig_ty(f.ret)));
        let post_expr = plan.post_code.as_deref().unwrap_or("true");
        out.push_str(&format!(
            "{indent}pub fn post_{}({}) -> bool {{\n{indent}    {post_expr}\n{indent}}}\n\n",
            plan.slug,
            post_params.join(", ")
        ));
    }
}

fn format_inputs_spec(param_names: &[String]) -> (String, String) {
    if param_names.is_empty() {
        ("()".to_string(), String::new())
    } else {
        let placeholders = vec!["{:?}"; param_names.len()].join(", ");
        (format!("({placeholders})"), format!(", {}", param_names.join(", ")))
    }
}

fn emit_wrapper_fn(plan: &FnCheckPlan<'_>, opts: &EmitChecksOptions, out: &mut String) {
    let f = plan.spec;
    let params_sig: Vec<String> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}: {}", param_ident(i, &p.name), rust_sig_ty(p.ty)))
        .collect();
    let param_names: Vec<String> =
        f.params.iter().enumerate().map(|(i, p)| param_ident(i, &p.name)).collect();
    let arg_list = param_names.join(", ");
    let (inputs_fmt, inputs_args) = format_inputs_spec(&param_names);
    let unsafety = if f.is_unsafe { "unsafe " } else { "" };
    let target = call_target(&f.path, &opts.crate_path);

    out.push_str(&format!(
        "    pub {unsafety}fn checked_{}({}) -> {} {{\n",
        plan.slug,
        params_sig.join(", "),
        rust_sig_ty(f.ret)
    ));
    out.push_str(&format!(
        "        ::core::assert!(\n            pre_{}({arg_list}),\n            \
         \"anneal check failed: precondition violated for `{}` on inputs {inputs_fmt}\"{inputs_args}\n        );\n",
        plan.slug, f.path
    ));

    let raw_call = if f.is_unsafe {
        format!("unsafe {{ {target}({arg_list}) }}")
    } else {
        format!("{target}({arg_list})")
    };

    if f.ret == Ty::Never {
        out.push_str(&format!("        {raw_call}\n"));
    } else if plan.has_unchecked_pre {
        // Precondition contains a non-executable quantifier, so full caller
        // compliance cannot be verified at runtime; omit callee postcondition
        // and `no_panic` asserts so a caller precondition violation is never
        // misattributed as a callee bug.
        out.push_str(
            "        // Postcondition/`no_panic` checks omitted: precondition contains an\n\
             \x20       // unchecked quantifier clause.\n",
        );
        out.push_str(&format!("        {raw_call}\n"));
    } else {
        if plan.no_panic {
            out.push_str(
                "        // `no_panic`: callee panics propagate directly so wrappers remain\n\
                 \x20       // `#![no_std]`-compatible (`anneal_checks_tests` enforces\n\
                 \x20       // `no_panic` vs `may_panic` via `std::panic::catch_unwind`).\n",
            );
        }
        out.push_str(&format!("        let __anneal_ret = {raw_call};\n"));
        let post_args = if arg_list.is_empty() {
            "__anneal_ret".to_string()
        } else {
            format!("{arg_list}, __anneal_ret")
        };
        out.push_str(&format!(
            "        ::core::assert!(\n            post_{}({post_args}),\n            \
             \"anneal check failed: postcondition violated for `{}` on inputs {inputs_fmt} -> {{:?}}\"{inputs_args},\n            \
             __anneal_ret\n        );\n",
            plan.slug, f.path
        ));
        out.push_str("        __anneal_ret\n");
    }
    out.push_str("    }\n\n");
}

fn render_tests(helper_defs: &str, plans: &[FnCheckPlan<'_>], opts: &EmitChecksOptions) -> String {
    let mut out = String::new();
    out.push_str(LICENSE_HEADER);
    out.push_str("\n// Generated by `anneal-spec-lower emit-checks`. Do not edit.\n");
    out.push_str("// Advisory contract property tests; outside Anneal's TCB.\n\n");
    out.push_str("#[cfg(test)]\n");
    out.push_str(
        "#[allow(dead_code, missing_docs, non_snake_case, unreachable_code, unreachable_pub, \
         unused_assignments, unused_extern_crates, unused_mut, unused_parens, \
         unused_qualifications, unused_variables, clippy::all)]\n",
    );
    out.push_str("pub mod anneal_checks_tests {\n");
    out.push_str("    extern crate std;\n\n");
    out.push_str(MATH_INT_RUNTIME);
    out.push('\n');
    if opts.harness == HarnessMode::SelfContained {
        out.push_str(PRNG_RUNTIME);
        out.push('\n');
    }
    if !helper_defs.is_empty() {
        for line in helper_defs.lines() {
            if line.is_empty() {
                out.push('\n');
            } else {
                out.push_str("    ");
                out.push_str(line);
                out.push('\n');
            }
        }
    }

    for (idx, plan) in plans.iter().enumerate() {
        emit_predicates(plan, &mut out, "    ");
        match opts.harness {
            HarnessMode::SelfContained => emit_self_contained_test(plan, idx, opts, &mut out),
            HarnessMode::Proptest => emit_proptest_harness(plan, opts, &mut out),
        }
    }

    out.push_str("}\n");
    out
}

fn emit_self_contained_test(
    plan: &FnCheckPlan<'_>,
    idx: usize,
    opts: &EmitChecksOptions,
    out: &mut String,
) {
    let f = plan.spec;
    let target = call_target(&f.path, &opts.crate_path);
    let param_names: Vec<String> =
        f.params.iter().enumerate().map(|(i, p)| param_ident(i, &p.name)).collect();
    let arg_list = param_names.join(", ");
    let (inputs_fmt, inputs_args) = format_inputs_spec(&param_names);
    let raw_call = if f.is_unsafe {
        format!("unsafe {{ {target}({arg_list}) }}")
    } else {
        format!("{target}({arg_list})")
    };

    out.push_str("    #[test]\n");
    if let Some(reason) = plan.skip_harness_reason {
        out.push_str(&format!("    #[ignore = \"{}\"]\n", reason.escape_default()));
        out.push_str(&format!(
            "    fn prop_{}() {{\n        // Skipped: {reason}\n    }}\n\n",
            plan.slug
        ));
        return;
    }

    let fn_seed = opts.seed ^ ((idx as u64).wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    out.push_str(&format!("    fn prop_{}() {{\n", plan.slug));
    out.push_str("        let mut __anneal_exercised: usize = 0;\n");

    // Emit the one-case checker closure.
    let params_sig: Vec<String> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}: {}", param_ident(i, &p.name), rust_sig_ty(p.ty)))
        .collect();
    out.push_str(&format!("        let mut __anneal_run_one = |{}| {{\n", params_sig.join(", ")));
    out.push_str(&format!("            if !pre_{}({arg_list}) {{\n", plan.slug));
    out.push_str("                return;\n");
    out.push_str("            }\n");
    if f.ret == Ty::Never {
        out.push_str(&format!(
            "            match std::panic::catch_unwind::<_, ()>(std::panic::AssertUnwindSafe(|| {{ {raw_call}; }})) {{\n"
        ));
        out.push_str(
            "                Ok(()) => unreachable!(\"`-> !` function returned normally\"),\n",
        );
        if plan.no_panic {
            out.push_str("                Err(_) => {\n");
            out.push_str(&format!(
                "                    panic!(\"`no_panic` violated by `{}` on inputs {inputs_fmt}\"{inputs_args});\n",
                f.path
            ));
            out.push_str("                }\n");
        } else {
            out.push_str("                Err(_) => {\n");
            out.push_str("                    __anneal_exercised += 1;\n");
            out.push_str("                }\n");
        }
    } else {
        out.push_str(&format!(
            "            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {raw_call})) {{\n"
        ));
        let post_args = if arg_list.is_empty() {
            "__anneal_ret".to_string()
        } else {
            format!("{arg_list}, __anneal_ret")
        };
        out.push_str("                Ok(__anneal_ret) => {\n");
        out.push_str(&format!(
            "                    assert!(\n                        post_{}({post_args}),\n                        \
             \"postcondition failed for `{}` on inputs {inputs_fmt} -> {{:?}}\"{inputs_args},\n                        \
             __anneal_ret\n                    );\n",
            plan.slug, f.path
        ));
        out.push_str("                    __anneal_exercised += 1;\n");
        out.push_str("                }\n");
        if plan.no_panic {
            out.push_str("                Err(_) => {\n");
            out.push_str(&format!(
                "                    panic!(\"`no_panic` violated by `{}` on inputs {inputs_fmt}\"{inputs_args});\n",
                f.path
            ));
            out.push_str("                }\n");
        } else {
            out.push_str("                Err(_) => {\n");
            out.push_str("                    __anneal_exercised += 1;\n");
            out.push_str("                }\n");
        }
    }
    out.push_str("            }\n");
    out.push_str("        };\n");

    // 1. Deterministic edge-value matrix.
    if f.params.is_empty() {
        out.push_str("        __anneal_run_one();\n");
    } else {
        for (i, p) in f.params.iter().enumerate() {
            out.push_str(&format!("        let __anneal_edges_{i} = {};\n", edge_slice_expr(p.ty)));
        }
        if f.params.len() >= 3 {
            // 1a. Diagonal sweep so every parameter's MIN/MAX/-1 extremes are
            //     exercised even on high-arity functions.
            let max_len_expr = (0..f.params.len())
                .map(|i| format!("__anneal_edges_{i}.len()"))
                .reduce(|a, b| format!("{a}.max({b})"))
                .expect("len >= 3");
            out.push_str(&format!("        for __anneal_k in 0..{max_len_expr} {{\n"));
            let diag_args: Vec<String> = (0..f.params.len())
                .map(|i| format!("__anneal_edges_{i}[__anneal_k % __anneal_edges_{i}.len()]"))
                .collect();
            out.push_str(&format!("            __anneal_run_one({});\n", diag_args.join(", ")));
            out.push_str("        }\n");
            // 1b. Per-parameter 1D boundary sweeps across representative
            //     anchor indices (first, second, last) of the other parameters.
            for target_idx in 0..f.params.len() {
                out.push_str("        for &__anneal_anchor in &[0usize, 1, usize::MAX] {\n");
                out.push_str(&format!(
                    "            for &__anneal_v in __anneal_edges_{target_idx} {{\n"
                ));
                let sweep_args: Vec<String> = (0..f.params.len())
                    .map(|i| {
                        if i == target_idx {
                            "__anneal_v".to_string()
                        } else {
                            format!(
                                "__anneal_edges_{i}[__anneal_anchor.min(__anneal_edges_{i}.len() - 1)]"
                            )
                        }
                    })
                    .collect();
                out.push_str(&format!(
                    "                __anneal_run_one({});\n",
                    sweep_args.join(", ")
                ));
                out.push_str("            }\n");
                out.push_str("        }\n");
            }
        }
        // Cap Cartesian explosion on high-arity functions while keeping full
        // Cartesian coverage for 1- and 2-argument functions.
        out.push_str("        let mut __anneal_edge_budget: usize = 512;\n");
        let mut indent = "        ".to_string();
        for (i, pvar) in param_names.iter().enumerate() {
            let label = if i == 0 { "'__anneal_edges: " } else { "" };
            out.push_str(&format!("{indent}{label}for &{pvar} in __anneal_edges_{i} {{\n"));
            indent.push_str("    ");
        }
        out.push_str(&format!(
            "{indent}if __anneal_edge_budget == 0 {{ break '__anneal_edges; }}\n"
        ));
        out.push_str(&format!("{indent}__anneal_edge_budget -= 1;\n"));
        out.push_str(&format!("{indent}__anneal_run_one({arg_list});\n"));
        for _ in 0..f.params.len() {
            indent.truncate(indent.len() - 4);
            out.push_str(&format!("{indent}}}\n"));
        }

        // 2. Seeded pseudo-random cases.
        out.push_str(&format!(
            "        let mut __anneal_rng = rng::SplitMix64::new({fn_seed}u64);\n"
        ));
        out.push_str(&format!("        for _ in 0..{}u32 {{\n", opts.cases));
        for (i, p) in f.params.iter().enumerate() {
            let pvar = &param_names[i];
            out.push_str(&format!("            let {pvar} = {};\n", rand_val_expr(p.ty)));
        }
        out.push_str(&format!("            __anneal_run_one({arg_list});\n"));
        out.push_str("        }\n");
    }

    if f.vacuous_ok.is_none() {
        out.push_str(&format!(
            "        assert!(\n            __anneal_exercised > 0,\n            \
             \"no generated inputs satisfied precondition for `{}`\"\n        );\n",
            f.path
        ));
    }
    out.push_str("    }\n\n");
}

fn emit_proptest_harness(plan: &FnCheckPlan<'_>, opts: &EmitChecksOptions, out: &mut String) {
    let f = plan.spec;
    if let Some(reason) = plan.skip_harness_reason {
        out.push_str("    #[test]\n");
        out.push_str(&format!("    #[ignore = \"{}\"]\n", reason.escape_default()));
        out.push_str(&format!(
            "    fn prop_{}() {{\n        // Skipped: {reason}\n    }}\n\n",
            plan.slug
        ));
        return;
    }

    let target = call_target(&f.path, &opts.crate_path);
    let param_names: Vec<String> =
        f.params.iter().enumerate().map(|(i, p)| param_ident(i, &p.name)).collect();
    let arg_list = param_names.join(", ");
    let raw_call = if f.is_unsafe {
        format!("unsafe {{ {target}({arg_list}) }}")
    } else {
        format!("{target}({arg_list})")
    };

    if f.params.is_empty() {
        out.push_str("    #[test]\n");
        out.push_str(&format!("    fn prop_{}() {{\n", plan.slug));
        if f.vacuous_ok.is_some() {
            out.push_str(&format!("        if !pre_{}() {{ return; }}\n", plan.slug));
        } else {
            out.push_str(&format!(
                "        assert!(\n            pre_{}(),\n            \
                 \"no generated inputs satisfied precondition for `{}`\"\n        );\n",
                plan.slug, f.path
            ));
        }
        if f.ret == Ty::Never {
            out.push_str(&format!(
                "        match std::panic::catch_unwind::<_, ()>(std::panic::AssertUnwindSafe(|| {{ {raw_call}; }})) {{\n"
            ));
            out.push_str(
                "            Ok(()) => unreachable!(\"`-> !` function returned normally\"),\n",
            );
            if plan.no_panic {
                out.push_str(&format!(
                    "            Err(_) => panic!(\"`no_panic` violated by `{}`\"),\n",
                    f.path
                ));
            } else {
                out.push_str("            Err(_) => {}\n");
            }
        } else {
            out.push_str(&format!(
                "        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {raw_call})) {{\n"
            ));
            out.push_str(&format!(
                "            Ok(__anneal_ret) => assert!(post_{}(__anneal_ret)),\n",
                plan.slug
            ));
            if plan.no_panic {
                out.push_str(&format!(
                    "            Err(_) => panic!(\"`no_panic` violated by `{}`\"),\n",
                    f.path
                ));
            } else {
                out.push_str("            Err(_) => {}\n");
            }
        }
        out.push_str("        }\n    }\n\n");
        return;
    }

    out.push_str("    proptest::proptest! {\n");
    out.push_str(&format!(
        "        #![proptest_config(proptest::prelude::ProptestConfig::with_cases({}))]\n",
        opts.cases
    ));
    let proptest_params: Vec<String> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            format!(
                "{} in proptest::prelude::any::<{}>()",
                param_ident(i, &p.name),
                rust_sig_ty(p.ty)
            )
        })
        .collect();
    out.push_str(&format!(
        "        #[test]\n        fn prop_{}({}) {{\n",
        plan.slug,
        proptest_params.join(", ")
    ));
    if f.vacuous_ok.is_some() {
        out.push_str(&format!(
            "            if !pre_{}({arg_list}) {{ return Ok(()); }}\n",
            plan.slug
        ));
    } else {
        out.push_str(&format!(
            "            proptest::prop_assume!(pre_{}({arg_list}));\n",
            plan.slug
        ));
    }
    if f.ret == Ty::Never {
        out.push_str(&format!(
            "            match std::panic::catch_unwind::<_, ()>(std::panic::AssertUnwindSafe(|| {{ {raw_call}; }})) {{\n"
        ));
        out.push_str(
            "                Ok(()) => unreachable!(\"`-> !` function returned normally\"),\n",
        );
        if plan.no_panic {
            out.push_str(&format!(
                "                Err(_) => proptest::prop_assert!(false, \"`no_panic` violated by `{}`\"),\n",
                f.path
            ));
        } else {
            out.push_str("                Err(_) => {}\n");
        }
    } else {
        out.push_str(&format!(
            "            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {raw_call})) {{\n"
        ));
        let post_args = if arg_list.is_empty() {
            "__anneal_ret".to_string()
        } else {
            format!("{arg_list}, __anneal_ret")
        };
        out.push_str("                Ok(__anneal_ret) => {\n");
        out.push_str(&format!(
            "                    proptest::prop_assert!(post_{}({post_args}));\n",
            plan.slug
        ));
        out.push_str("                }\n");
        if plan.no_panic {
            out.push_str("                Err(_) => {\n");
            out.push_str(&format!(
                "                    proptest::prop_assert!(false, \"`no_panic` violated by `{}`\");\n",
                f.path
            ));
            out.push_str("                }\n");
        } else {
            out.push_str("                Err(_) => {}\n");
        }
    }
    out.push_str("            }\n");
    out.push_str("        }\n");
    out.push_str("    }\n\n");
}

fn edge_slice_expr(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "&[false, true][..]",
        Ty::Unit => "&[()][..]",
        Ty::Int(t) => match (t.signed, t.pointer_sized, t.bits) {
            (true, false, 8) => {
                "&[0i8, 1, -1, 2, -2, 3, -3, 7, -7, -8, 20, 27, 28, 50, 100, 120, i8::MIN, i8::MIN + 1, i8::MAX - 1, i8::MAX][..]"
            }
            (true, false, 16) => {
                "&[0i16, 1, -1, 2, -2, 3, -3, 7, -7, -8, i16::MIN, i16::MIN + 1, i16::MAX - 1, i16::MAX][..]"
            }
            (true, false, 32) => {
                "&[0i32, 1, -1, 2, -2, 3, -3, 7, -7, -8, i32::MIN, i32::MIN + 1, i32::MAX - 1, i32::MAX][..]"
            }
            (true, false, 64) => {
                "&[0i64, 1, -1, 2, -2, 3, -3, 7, -7, -8, i64::MIN, i64::MIN + 1, i64::MAX - 1, i64::MAX][..]"
            }
            (true, false, 128) => {
                "&[0i128, 1, -1, 2, -2, 3, -3, 7, -7, -8, i128::MIN, i128::MIN + 1, i128::MAX - 1, i128::MAX][..]"
            }
            (true, true, _) => {
                "&[0isize, 1, -1, 2, -2, 3, -3, 7, -7, isize::MIN, isize::MIN + 1, isize::MAX - 1, isize::MAX][..]"
            }
            (false, false, 8) => {
                "&[0u8, 1, 2, 3, 5, 7, 8, 10, 63, 64, 127, 128, 254, 255][..]"
            }
            (false, false, 16) => "&[0u16, 1, 2, 3, 7, 8, 16, u16::MAX / 2, u16::MAX - 1, u16::MAX][..]",
            (false, false, 32) => "&[0u32, 1, 2, 3, 7, 8, 10, 31, 32, 64, 128, u32::MAX - 1, u32::MAX][..]",
            (false, false, 64) => "&[0u64, 1, 2, 3, 7, 8, 63, 64, u64::MAX / 2, u64::MAX - 1, u64::MAX][..]",
            (false, false, 128) => "&[0u128, 1, 2, 3, 7, 8, 127, 128, u128::MAX / 2, u128::MAX - 1, u128::MAX][..]",
            (false, true, _) => "&[0usize, 1, 2, 3, 7, 8, 63, 64, usize::MAX / 2, usize::MAX - 1, usize::MAX][..]",
            _ => unreachable!("unsupported int width"),
        },
        Ty::Math | Ty::Never | Ty::Struct(_) => unreachable!(),
    }
}

fn rand_val_expr(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "(__anneal_rng.next_u64() & 1) != 0",
        Ty::Unit => "()",
        Ty::Int(t) => match (t.signed, t.pointer_sized, t.bits) {
            (true, false, 8) => "__anneal_rng.next_u64() as i8",
            (true, false, 16) => "__anneal_rng.next_u64() as i16",
            (true, false, 32) => "__anneal_rng.next_u64() as i32",
            (true, false, 64) => "__anneal_rng.next_u64() as i64",
            (true, false, 128) => "__anneal_rng.next_u128() as i128",
            (true, true, _) => "__anneal_rng.next_u64() as isize",
            (false, false, 8) => "__anneal_rng.next_u64() as u8",
            (false, false, 16) => "__anneal_rng.next_u64() as u16",
            (false, false, 32) => "__anneal_rng.next_u64() as u32",
            (false, false, 64) => "__anneal_rng.next_u64()",
            (false, false, 128) => "__anneal_rng.next_u128()",
            (false, true, _) => "__anneal_rng.next_u64() as usize",
            _ => unreachable!("unsupported int width"),
        },
        Ty::Math | Ty::Never | Ty::Struct(_) => unreachable!(),
    }
}

// ---------------------------------------------------------------------------
// Embedded zero-dependency exact unbounded integer runtime (`rt::MathInt`)
// ---------------------------------------------------------------------------

const MATH_INT_RUNTIME: &str = r#"    pub mod rt {
        extern crate alloc;
        use alloc::{vec, vec::Vec};
        use core::cmp::Ordering;

        /// Exact unbounded signed integer matching Lean's `Int` and
        /// `Trusted.MirSemantics.{intTdiv,intTmod,intEmod,intShiftLeft,
        /// intShiftRight}` with zero external crate dependencies.
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct MathInt {
            neg: bool,
            limbs: Vec<u32>,
        }

        impl MathInt {
            fn norm(neg: bool, mut limbs: Vec<u32>) -> Self {
                while limbs.last() == Some(&0) {
                    limbs.pop();
                }
                Self { neg: neg && !limbs.is_empty(), limbs }
            }

            pub fn zero() -> Self {
                Self { neg: false, limbs: Vec::new() }
            }

            pub fn one() -> Self {
                Self { neg: false, limbs: vec![1] }
            }

            pub fn from_u128(mut v: u128) -> Self {
                let mut limbs = Vec::new();
                while v != 0 {
                    limbs.push(v as u32);
                    v >>= 32;
                }
                Self::norm(false, limbs)
            }

            pub fn from_i128(v: i128) -> Self {
                Self::from_lit(v < 0, v.unsigned_abs())
            }

            pub fn from_lit(neg: bool, mag: u128) -> Self {
                let mut x = Self::from_u128(mag);
                x.neg = neg && !x.limbs.is_empty();
                x
            }

            pub fn pow2(bits: u32) -> Self {
                let word = (bits / 32) as usize;
                let rem = bits % 32;
                let mut limbs = vec![0u32; word + 1];
                limbs[word] = 1u32 << rem;
                Self::norm(false, limbs)
            }

            pub fn is_zero(&self) -> bool {
                self.limbs.is_empty()
            }

            pub fn neg(&self) -> Self {
                Self { neg: !self.neg && !self.limbs.is_empty(), limbs: self.limbs.clone() }
            }

            pub fn abs(&self) -> Self {
                Self { neg: false, limbs: self.limbs.clone() }
            }

            fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
                a.len().cmp(&b.len()).then_with(|| {
                    for (x, y) in a.iter().rev().zip(b.iter().rev()) {
                        match x.cmp(y) {
                            Ordering::Equal => {}
                            ord => return ord,
                        }
                    }
                    Ordering::Equal
                })
            }

            fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
                let n = a.len().max(b.len());
                let mut out = Vec::with_capacity(n + 1);
                let mut carry = 0u64;
                for i in 0..n {
                    let av = *a.get(i).unwrap_or(&0) as u64;
                    let bv = *b.get(i).unwrap_or(&0) as u64;
                    let sum = av + bv + carry;
                    out.push(sum as u32);
                    carry = sum >> 32;
                }
                if carry != 0 {
                    out.push(carry as u32);
                }
                out
            }

            fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
                let mut out = Vec::with_capacity(a.len());
                let mut borrow = 0i64;
                for i in 0..a.len() {
                    let av = a[i] as i64;
                    let bv = *b.get(i).unwrap_or(&0) as i64;
                    let mut diff = av - bv - borrow;
                    if diff < 0 {
                        diff += 1i64 << 32;
                        borrow = 1;
                    } else {
                        borrow = 0;
                    }
                    out.push(diff as u32);
                }
                out
            }

            fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
                if a.is_empty() || b.is_empty() {
                    return Vec::new();
                }
                let mut out = vec![0u32; a.len() + b.len()];
                for (i, &av) in a.iter().enumerate() {
                    let mut carry = 0u64;
                    for (j, &bv) in b.iter().enumerate() {
                        let prod = (av as u64) * (bv as u64) + (out[i + j] as u64) + carry;
                        out[i + j] = prod as u32;
                        carry = prod >> 32;
                    }
                    out[i + b.len()] = (out[i + b.len()] as u64 + carry) as u32;
                }
                out
            }

            fn bit_len(a: &[u32]) -> usize {
                match a.last() {
                    None => 0,
                    Some(&top) => (a.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
                }
            }

            fn get_bit(a: &[u32], bit: usize) -> bool {
                let w = bit / 32;
                let b = bit % 32;
                a.get(w).is_some_and(|&v| ((v >> b) & 1) != 0)
            }

            fn set_bit(a: &mut Vec<u32>, bit: usize) {
                let w = bit / 32;
                let b = bit % 32;
                if a.len() <= w {
                    a.resize(w + 1, 0);
                }
                a[w] |= 1u32 << b;
            }

            fn shl1_mag(a: &mut Vec<u32>) {
                let mut carry = 0u32;
                for v in a.iter_mut() {
                    let next_carry = *v >> 31;
                    *v = (*v << 1) | carry;
                    carry = next_carry;
                }
                if carry != 0 {
                    a.push(carry);
                }
            }

            fn div_rem_mag(n: &[u32], d: &[u32]) -> (Vec<u32>, Vec<u32>) {
                if d.is_empty() {
                    return (Vec::new(), n.to_vec());
                }
                if Self::cmp_mag(n, d) == Ordering::Less {
                    return (Vec::new(), n.to_vec());
                }
                let mut q: Vec<u32> = Vec::new();
                let mut r: Vec<u32> = Vec::new();
                for bit in (0..Self::bit_len(n)).rev() {
                    Self::shl1_mag(&mut r);
                    if Self::get_bit(n, bit) {
                        if r.is_empty() {
                            r.push(1);
                        } else {
                            r[0] |= 1;
                        }
                    }
                    while r.last() == Some(&0) {
                        r.pop();
                    }
                    if Self::cmp_mag(&r, d) != Ordering::Less {
                        r = Self::sub_mag(&r, d);
                        while r.last() == Some(&0) {
                            r.pop();
                        }
                        Self::set_bit(&mut q, bit);
                    }
                }
                (q, r)
            }

            fn shl_mag(a: &[u32], s: u32) -> Vec<u32> {
                if a.is_empty() || s == 0 {
                    return a.to_vec();
                }
                let word_shift = (s / 32) as usize;
                let bit_shift = s % 32;
                let mut out = vec![0u32; word_shift + a.len() + usize::from(bit_shift != 0)];
                let mut carry = 0u32;
                for (i, &v) in a.iter().enumerate() {
                    if bit_shift == 0 {
                        out[word_shift + i] = v;
                    } else {
                        out[word_shift + i] = (v << bit_shift) | carry;
                        carry = v >> (32 - bit_shift);
                    }
                }
                if bit_shift != 0 && carry != 0 {
                    out[word_shift + a.len()] = carry;
                }
                out
            }

            fn shr_mag(a: &[u32], s: u32) -> Vec<u32> {
                let word_shift = (s / 32) as usize;
                let bit_shift = s % 32;
                if word_shift >= a.len() {
                    return Vec::new();
                }
                let len = a.len() - word_shift;
                let mut out = vec![0u32; len];
                for i in 0..len {
                    let lo = a[word_shift + i];
                    out[i] = if bit_shift == 0 {
                        lo
                    } else {
                        let hi = *a.get(word_shift + i + 1).unwrap_or(&0);
                        (lo >> bit_shift) | (hi << (32 - bit_shift))
                    };
                }
                out
            }

            pub fn add(&self, rhs: &Self) -> Self {
                if self.neg == rhs.neg {
                    Self::norm(self.neg, Self::add_mag(&self.limbs, &rhs.limbs))
                } else {
                    match Self::cmp_mag(&self.limbs, &rhs.limbs) {
                        Ordering::Equal => Self::zero(),
                        Ordering::Greater => {
                            Self::norm(self.neg, Self::sub_mag(&self.limbs, &rhs.limbs))
                        }
                        Ordering::Less => {
                            Self::norm(rhs.neg, Self::sub_mag(&rhs.limbs, &self.limbs))
                        }
                    }
                }
            }

            pub fn sub(&self, rhs: &Self) -> Self {
                self.add(&rhs.neg())
            }

            pub fn mul(&self, rhs: &Self) -> Self {
                Self::norm(self.neg ^ rhs.neg, Self::mul_mag(&self.limbs, &rhs.limbs))
            }

            /// Truncating division toward zero matching Lean `intTdiv`.
            pub fn tdiv(&self, rhs: &Self) -> Self {
                if rhs.is_zero() {
                    return Self::zero();
                }
                let (q, _) = Self::div_rem_mag(&self.limbs, &rhs.limbs);
                Self::norm(self.neg ^ rhs.neg, q)
            }

            /// Truncating remainder toward zero matching Lean `intTmod`.
            pub fn tmod(&self, rhs: &Self) -> Self {
                if rhs.is_zero() {
                    return self.clone();
                }
                let (_, r) = Self::div_rem_mag(&self.limbs, &rhs.limbs);
                Self::norm(self.neg, r)
            }

            /// Euclidean remainder in `0..|rhs|` matching Lean `intEmod`.
            pub fn emod(&self, rhs: &Self) -> Self {
                if rhs.is_zero() {
                    return self.clone();
                }
                let (_, r) = Self::div_rem_mag(&self.limbs, &rhs.limbs);
                let rem = Self::norm(false, r);
                if !self.neg || rem.is_zero() {
                    rem
                } else {
                    Self::norm(false, Self::sub_mag(&rhs.limbs, &rem.limbs))
                }
            }

            pub fn div_euclid(&self, rhs: &Self, bits: u32, signed: bool) -> Self {
                if signed {
                    let r = self.emod(rhs);
                    self.sub(&r).tdiv(rhs).wrap_into(bits, true)
                } else {
                    self.tdiv(rhs)
                }
            }

            pub fn shl_exact(&self, s: u32) -> Self {
                Self::norm(self.neg, Self::shl_mag(&self.limbs, s))
            }

            pub fn shr_exact(&self, s: u32) -> Self {
                if s == 0 || self.is_zero() {
                    return self.clone();
                }
                if !self.neg {
                    Self::norm(false, Self::shr_mag(&self.limbs, s))
                } else {
                    let n = Self::sub_mag(&self.limbs, &[1]);
                    let shifted = Self::shr_mag(&n, s);
                    Self::norm(true, Self::add_mag(&shifted, &[1]))
                }
            }

            pub fn wrap_into(&self, bits: u32, signed: bool) -> Self {
                let m = Self::pow2(bits);
                if signed {
                    let h = Self::pow2(bits - 1);
                    self.add(&h).emod(&m).sub(&h)
                } else {
                    self.emod(&m)
                }
            }

            pub fn bounds(bits: u32, signed: bool) -> (Self, Self) {
                if signed {
                    let h = Self::pow2(bits - 1);
                    (h.neg(), h.sub(&Self::one()))
                } else {
                    (Self::zero(), Self::pow2(bits).sub(&Self::one()))
                }
            }

            pub fn in_range(&self, bits: u32, signed: bool) -> bool {
                let (lo, hi) = Self::bounds(bits, signed);
                self >= &lo && self <= &hi
            }

            pub fn saturate(&self, bits: u32, signed: bool) -> Self {
                let (lo, hi) = Self::bounds(bits, signed);
                if self < &lo {
                    lo
                } else if self > &hi {
                    hi
                } else {
                    self.clone()
                }
            }

            pub fn to_bits(&self, bits: u32) -> u128 {
                let u = self.emod(&Self::pow2(bits));
                let mut out = 0u128;
                for (i, &limb) in u.limbs.iter().take(4).enumerate() {
                    out |= (limb as u128) << (32 * i);
                }
                out
            }

            pub fn from_bits(raw: u128, bits: u32, signed: bool) -> Self {
                let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
                let masked = raw & mask;
                let u = Self::from_u128(masked);
                if signed && ((masked >> (bits - 1)) & 1) == 1 {
                    u.sub(&Self::pow2(bits))
                } else {
                    u
                }
            }

            pub fn to_u32_clamped(&self) -> u32 {
                if self.neg {
                    return 0;
                }
                if self.limbs.len() > 1 {
                    u32::MAX
                } else {
                    *self.limbs.first().unwrap_or(&0)
                }
            }

            pub fn to_u8(&self) -> u8 {
                self.to_bits(8) as u8
            }

            pub fn bit_not(&self, bits: u32, signed: bool) -> Self {
                if signed {
                    self.neg().sub(&Self::one())
                } else {
                    let (_, hi) = Self::bounds(bits, false);
                    hi.sub(self)
                }
            }

            pub fn bit_and(&self, rhs: &Self, bits: u32, signed: bool) -> Self {
                Self::from_bits(self.to_bits(bits) & rhs.to_bits(bits), bits, signed)
            }

            pub fn bit_or(&self, rhs: &Self, bits: u32, signed: bool) -> Self {
                Self::from_bits(self.to_bits(bits) | rhs.to_bits(bits), bits, signed)
            }

            pub fn bit_xor(&self, rhs: &Self, bits: u32, signed: bool) -> Self {
                Self::from_bits(self.to_bits(bits) ^ rhs.to_bits(bits), bits, signed)
            }

            pub fn shift_left(&self, k: u32, bits: u32, signed: bool) -> Self {
                self.shl_exact(k).wrap_into(bits, signed)
            }

            pub fn shift_right(&self, k: u32) -> Self {
                self.shr_exact(k)
            }

            pub fn wrapping_shl(&self, n: &Self, bits: u32, signed: bool) -> Self {
                let k = n.emod(&Self::from_u128(bits as u128)).to_u32_clamped();
                self.shift_left(k, bits, signed)
            }

            pub fn wrapping_shr(&self, n: &Self, bits: u32) -> Self {
                let k = n.emod(&Self::from_u128(bits as u128)).to_u32_clamped();
                self.shift_right(k)
            }

            pub fn unbounded_shl(&self, n: &Self, bits: u32, signed: bool) -> Self {
                if n < &Self::from_u128(bits as u128) {
                    self.shift_left(n.to_u32_clamped(), bits, signed)
                } else {
                    Self::zero()
                }
            }

            pub fn unbounded_shr(&self, n: &Self, bits: u32, signed: bool) -> Self {
                if n < &Self::from_u128(bits as u128) {
                    self.shift_right(n.to_u32_clamped())
                } else if signed && self.neg {
                    Self::from_i128(-1)
                } else {
                    Self::zero()
                }
            }

            pub fn rotate_left(&self, n: &Self, bits: u32, signed: bool) -> Self {
                let raw = self.to_bits(bits);
                let k = n.emod(&Self::from_u128(bits as u128)).to_u32_clamped();
                let out = if k == 0 { raw } else { (raw << k) | (raw >> (bits - k)) };
                Self::from_bits(out, bits, signed)
            }

            pub fn rotate_right(&self, n: &Self, bits: u32, signed: bool) -> Self {
                let raw = self.to_bits(bits);
                let k = n.emod(&Self::from_u128(bits as u128)).to_u32_clamped();
                let out = if k == 0 { raw } else { (raw >> k) | (raw << (bits - k)) };
                Self::from_bits(out, bits, signed)
            }

            pub fn swap_bytes(&self, bits: u32, signed: bool) -> Self {
                let raw = self.to_bits(bits);
                let bytes = bits / 8;
                let mut out = 0u128;
                for i in 0..bytes {
                    let b = (raw >> (8 * i)) & 0xFF;
                    out |= b << (8 * (bytes - 1 - i));
                }
                Self::from_bits(out, bits, signed)
            }

            pub fn reverse_bits(&self, bits: u32, signed: bool) -> Self {
                let raw = self.to_bits(bits);
                let out = raw.reverse_bits() >> (128 - bits);
                Self::from_bits(out, bits, signed)
            }

            pub fn count_ones(&self, bits: u32) -> Self {
                Self::from_u128(self.to_bits(bits).count_ones() as u128)
            }

            pub fn count_zeros(&self, bits: u32) -> Self {
                Self::from_u128((bits - self.to_bits(bits).count_ones()) as u128)
            }

            pub fn leading_zeros(&self, bits: u32) -> Self {
                let raw = self.to_bits(bits);
                let lz = if raw == 0 { bits } else { raw.leading_zeros() - (128 - bits) };
                Self::from_u128(lz as u128)
            }

            pub fn trailing_zeros(&self, bits: u32) -> Self {
                let raw = self.to_bits(bits);
                let tz = if raw == 0 { bits } else { raw.trailing_zeros() };
                Self::from_u128(tz as u128)
            }

            pub fn leading_ones(&self, bits: u32) -> Self {
                let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
                let inv = (!self.to_bits(bits)) & mask;
                let lz = if inv == 0 { bits } else { inv.leading_zeros() - (128 - bits) };
                Self::from_u128(lz as u128)
            }

            pub fn trailing_ones(&self, bits: u32) -> Self {
                let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
                let inv = (!self.to_bits(bits)) & mask;
                let tz = if inv == 0 { bits } else { inv.trailing_zeros() };
                Self::from_u128(tz as u128)
            }

            pub fn ilog2(&self, bits: u32) -> Self {
                let raw = self.to_bits(bits);
                if raw == 0 {
                    return Self::from_i128(-1);
                }
                Self::from_u128(raw.ilog2() as u128)
            }

            pub fn is_power_of_two(&self, bits: u32) -> bool {
                self.to_bits(bits).is_power_of_two()
            }

            pub fn next_power_of_two(&self, bits: u32) -> Self {
                let raw = self.to_bits(bits);
                if raw <= 1 {
                    Self::one()
                } else {
                    Self::pow2(128 - (raw - 1).leading_zeros())
                }
            }

            pub fn div_ceil(&self, rhs: &Self) -> Self {
                self.add(rhs).sub(&Self::one()).tdiv(rhs)
            }

            pub fn next_multiple_of(&self, rhs: &Self) -> Self {
                let rem = self.tmod(rhs);
                if rem.is_zero() {
                    self.clone()
                } else {
                    self.add(&rhs.sub(&rem))
                }
            }

            pub fn midpoint(&self, rhs: &Self) -> Self {
                self.add(rhs).tdiv(&Self::from_u128(2))
            }

            pub fn signum(&self) -> Self {
                if self.is_zero() {
                    Self::zero()
                } else if self.neg {
                    Self::from_i128(-1)
                } else {
                    Self::one()
                }
            }
        }

        impl Ord for MathInt {
            fn cmp(&self, other: &Self) -> Ordering {
                match (self.neg, other.neg) {
                    (true, false) => Ordering::Less,
                    (false, true) => Ordering::Greater,
                    (false, false) => Self::cmp_mag(&self.limbs, &other.limbs),
                    (true, true) => Self::cmp_mag(&other.limbs, &self.limbs),
                }
            }
        }

        impl PartialOrd for MathInt {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }
    }
"#;

const PRNG_RUNTIME: &str = r#"    mod rng {
        pub struct SplitMix64(u64);

        impl SplitMix64 {
            pub fn new(seed: u64) -> Self {
                Self(seed)
            }

            pub fn next_u64(&mut self) -> u64 {
                self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = self.0;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^ (z >> 31)
            }

            pub fn next_u128(&mut self) -> u128 {
                let hi = self.next_u64() as u128;
                let lo = self.next_u64() as u128;
                (hi << 64) | lo
            }
        }
    }
"#;
