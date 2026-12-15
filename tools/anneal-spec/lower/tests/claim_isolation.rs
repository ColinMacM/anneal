// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `--claim`- and `--target`-scoped unselected item
//! isolation in `anneal-spec-lower` and `anneal-spec-lower emit-checks`.

use std::{fs, process::Command};

use anneal_spec_lower::{
    emit_checks::{emit_checks, EmitChecksOptions},
    list_targets, lower, lower_with, Format, Lowered, Options, PanicStrategy, SafetyDocsPolicy,
    Source,
};

fn src(label: &str, text: &str) -> Source {
    Source { label: label.to_string(), text: text.to_string(), module: Vec::new() }
}

fn lower_ok(text: &str, opts: &Options) -> Lowered {
    let sources = [src("lib.rs", text)];
    lower_with(&sources, opts).unwrap_or_else(|errs| {
        let rendered: String = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("expected lowering to succeed, got:\n{rendered}")
    })
}

fn lower_err_codes(text: &str, opts: &Options) -> Vec<&'static str> {
    let sources = [src("lib.rs", text)];
    match lower_with(&sources, opts) {
        Ok(_) => panic!("expected lowering to fail"),
        Err(errs) => errs.into_iter().map(|e| e.diag.code).collect(),
    }
}

#[test]
fn unselected_claims_with_unsupported_types_clauses_exprs_and_type_errors_are_isolated() {
    let text = r#"
struct DstLayout {
    align: usize,
    size: usize,
}

trait Tr<T> {
    fn tr_fn(&self) -> T;
}

impl Tr<u8> for DstLayout {
    #[cfg_attr(anneal, anneal::spec(claim = "unsupported_impl", ensures(|r| r == 0u8)))]
    fn tr_fn(&self) -> u8 {
        0
    }
}

impl DstLayout {
    #[cfg_attr(anneal, anneal::spec(
        claim = "unsupported_types",
        target = "DstLayout::align",
        ensures(|r| r > 0usize),
    ))]
    fn align(&self) -> usize {
        self.align
    }
}

#[cfg_attr(anneal, anneal::pure)]
fn inner_ok(x: u8) -> bool {
    x != 0u8
}

#[cfg_attr(anneal, anneal::pure)]
fn outer_ok(x: u8) -> bool {
    inner_ok(x)
}

#[cfg_attr(anneal, anneal::spec(
    claim = "good_claim",
    requires(outer_ok(x)),
    ensures(|r| r == x),
))]
fn good_a(x: u8) -> u8 {
    x
}

#[cfg_attr(anneal, anneal::spec(
    claim = "good_claim",
    ensures(|r| r == x),
))]
fn good_b(x: u16) -> u16 {
    x
}

#[cfg_attr(anneal, anneal::spec(
    claim = "unsupported_types",
    ensures(|r| r == 0usize),
))]
fn slice_and_adt(bytes: &[u8], layout: DstLayout) -> Option<usize> {
    let _ = (bytes, layout);
    None
}

#[cfg_attr(anneal, anneal::spec(
    claim = "unsupported_types",
    ensures(|r| r == x),
))]
fn generic_item<T: Copy>(x: T) -> T {
    x
}

#[cfg_attr(anneal, anneal::spec(
    claim = "unsupported_types",
    ensures(|r| r == 0u8),
))]
fn non_ident_param(_: &u8) -> u8 {
    0
}

// `claim = "..."` appears *after* unsupported clauses and expressions to verify
// collection records deferred diagnostics without aborting claim extraction.
#[cfg_attr(anneal, anneal::spec(
    modifies(layout),
    requires(layout.size > 0usize && bytes[0] == 1u8),
    ensures(|r| matches!(r, Some(v) if v == layout.align) && r@ == (1, 2)),
    claim = "unsupported_clauses_and_exprs",
))]
fn future_clauses(bytes: &[u8], layout: DstLayout) -> Option<usize> {
    let _ = (bytes, layout);
    None
}

#[cfg_attr(anneal, anneal::spec(
    claim = "type_check_errors",
    instantiate = [["u8"]],
    requires(x + 1 == 2 && missing_helper(x) && unknown_var == 0),
    safety_requires(x > 0u8),
    ensures(|r| r == old(x) && r == true),
))]
fn bad_types_and_checks(x: u8) -> u8 {
    x
}
"#;

    // 1. `--list-targets` succeeds cleanly and reports every claim/item.
    let sources = [src("lib.rs", text)];
    let listed = list_targets(&sources).unwrap_or_else(|errs| {
        let rendered: String = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("list_targets should succeed, got:\n{rendered}")
    });
    assert!(listed.iter().any(|t| t.target == "good_a" && t.claim == "good_claim"));
    assert!(listed.iter().any(|t| t.target == "good_b" && t.claim == "good_claim"));
    assert!(listed.iter().any(|t| t.target == "slice_and_adt" && t.claim == "unsupported_types"));
    assert!(listed
        .iter()
        .any(|t| t.target == "future_clauses" && t.claim == "unsupported_clauses_and_exprs"));
    assert!(listed
        .iter()
        .any(|t| t.target == "bad_types_and_checks" && t.claim == "type_check_errors"));

    // 2. Selecting `--claim good_claim` succeeds across V1, V2Module, and
    //    V2Specs.
    let v1 = lower_ok(text, &Options { claim: Some("good_claim".into()), ..Options::default() });
    assert!(v1.spec_lean.contains("rust-path-v1::good_a\""));
    assert!(v1.spec_lean.contains("rust-path-v1::good_b\""));
    assert!(v1.spec_lean.contains("def pure_inner_ok"));
    assert!(v1.spec_lean.contains("def pure_outer_ok"));
    assert!(!v1.spec_lean.contains("slice_and_adt"));
    assert!(!v1.spec_lean.contains("future_clauses"));
    assert!(!v1.spec_lean.contains("bad_types_and_checks"));

    let v2_mod = lower_ok(
        text,
        &Options {
            claim: Some("good_claim".into()),
            format: Format::V2Module,
            crate_slug: Some("demo".into()),
            ..Options::default()
        },
    );
    assert_eq!(v2_mod.module_path.as_deref(), Some("Specs/demo/good_claim.lean"));
    assert!(v2_mod.spec_lean.contains("rust-path-v1::good_a\""));

    let v2_specs = lower_ok(
        text,
        &Options {
            claim: Some("good_claim".into()),
            format: Format::V2Specs,
            panic: PanicStrategy::Abort,
            ..Options::default()
        },
    );
    assert!(v2_specs.spec_lean.contains("rust-path-v1::good_a\""));

    // 3. Selecting `--target good_b` emits byte-identical output to a
    //    standalone
    //    file containing only `good_b`.
    let by_target =
        lower_ok(text, &Options { targets: vec!["good_b".into()], ..Options::default() });
    let standalone = lower_ok(
        "#[cfg_attr(anneal, anneal::spec(claim = \"good_claim\", ensures(|r| r == x)))]\n\
         fn good_b(x: u16) -> u16 { x }\n",
        &Options { targets: vec!["good_b".into()], ..Options::default() },
    );
    assert_eq!(by_target.spec_lean, standalone.spec_lean);
    assert_eq!(by_target.spec_closure, standalone.spec_closure);

    // 4. Full-file lowering (no `--claim` / `--target`) still fails closed.
    let full_errs = lower_err_codes(text, &Options::default());
    assert!(
        full_errs.contains(&"E_ANNEAL_UNSUPPORTED_TYPE"),
        "expected full-file lowering to reject unsupported types, got {full_errs:?}"
    );

    // 5. Selecting any broken claim or target fails closed with the item's
    //    errors.
    let impl_errs = lower_err_codes(
        text,
        &Options { claim: Some("unsupported_impl".into()), ..Options::default() },
    );
    assert!(impl_errs.contains(&"E_ANNEAL_UNSUPPORTED_TYPE"), "{impl_errs:?}");

    let type_errs = lower_err_codes(
        text,
        &Options { claim: Some("unsupported_types".into()), ..Options::default() },
    );
    assert!(type_errs.contains(&"E_ANNEAL_UNSUPPORTED_TYPE"), "{type_errs:?}");

    let clause_errs = lower_err_codes(
        text,
        &Options { claim: Some("unsupported_clauses_and_exprs".into()), ..Options::default() },
    );
    assert!(clause_errs.contains(&"E_ANNEAL_UNSUPPORTED_CLAUSE"), "{clause_errs:?}");
    assert!(clause_errs.contains(&"E_ANNEAL_SPEC_UNSUPPORTED_EXPR"), "{clause_errs:?}");

    let check_errs = lower_err_codes(
        text,
        &Options { claim: Some("type_check_errors".into()), ..Options::default() },
    );
    assert!(check_errs.contains(&"E_ANNEAL_UNSUPPORTED_CLAUSE"), "{check_errs:?}");
    assert!(check_errs.contains(&"E_ANNEAL_SAFETY_REQUIRES_ON_SAFE_FN"), "{check_errs:?}");
    assert!(check_errs.contains(&"E_ANNEAL_AMBIGUOUS_SPEC_ARITH"), "{check_errs:?}");
    assert!(check_errs.contains(&"E_ANNEAL_UNSUPPORTED_OLD"), "{check_errs:?}");

    let target_err = lower_err_codes(
        text,
        &Options { targets: vec!["slice_and_adt".into()], ..Options::default() },
    );
    assert!(target_err.contains(&"E_ANNEAL_UNSUPPORTED_TYPE"), "{target_err:?}");
}

#[test]
fn zerocopy_pointer_metadata_claim_stays_byte_identical_beside_unlowered_sibling() {
    let base = r#"
pub struct DstLayout {
    pub align: usize,
    pub size: usize,
}

pub trait PointerMetadata {
    fn from_elem_count(elems: usize) -> Self;
    fn to_elem_count(self) -> usize;
    fn size_for_metadata(self, layout: DstLayout) -> Option<usize>;
}

impl PointerMetadata for usize {
    #[cfg_attr(anneal, anneal::spec(
        claim = "zc01_usize_pointer_metadata",
        max_steps = 2,
        ensures(|ret| ret == elems),
    ))]
    fn from_elem_count(elems: usize) -> usize {
        elems
    }

    #[cfg_attr(anneal, anneal::spec(
        claim = "zc01_usize_pointer_metadata",
        max_steps = 2,
        ensures(|count| count == self),
    ))]
    fn to_elem_count(self) -> usize {
        self
    }

    fn size_for_metadata(self, layout: DstLayout) -> Option<usize> {
        let _ = (self, layout);
        None
    }
}
"#;

    let with_adt_sibling = base.replace(
        "    fn size_for_metadata(self, layout: DstLayout) -> Option<usize> {",
        "    #[cfg_attr(anneal, anneal::spec(\n\
             claim = \"zc06_size_for_metadata\",\n\
             requires(layout.align > 0usize),\n\
             ensures(|ret| matches!(ret, Some(n) if n >= layout.size)),\n\
         ))]\n\
         fn size_for_metadata(self, layout: DstLayout) -> Option<usize> {",
    );

    let v2_opts = Options {
        claim: Some("zc01_usize_pointer_metadata".into()),
        format: Format::V2Module,
        crate_slug: Some("zerocopy".into()),
        ..Options::default()
    };
    let baseline = lower_ok(base, &v2_opts);
    let incremental = lower_ok(&with_adt_sibling, &v2_opts);
    assert_eq!(incremental.spec_lean, baseline.spec_lean);
    assert_eq!(incremental.spec_closure, baseline.spec_closure);

    // Full-file lowering and selecting the ADT sibling both fail closed.
    let full_errs = lower_err_codes(&with_adt_sibling, &Options::default());
    assert!(full_errs.contains(&"E_ANNEAL_SPEC_UNSUPPORTED_EXPR"), "{full_errs:?}");
    let sibling_errs = lower_err_codes(
        &with_adt_sibling,
        &Options { claim: Some("zc06_size_for_metadata".into()), ..Options::default() },
    );
    assert!(sibling_errs.contains(&"E_ANNEAL_SPEC_UNSUPPORTED_EXPR"), "{sibling_errs:?}");
    assert!(sibling_errs.contains(&"E_ANNEAL_UNSUPPORTED_TYPE"), "{sibling_errs:?}");
}

#[test]
fn transitive_pure_helper_reachability_checks_reached_and_isolates_unreached() {
    let base = r#"
struct Foo { x: u8 }

#[cfg_attr(anneal, anneal::pure)]
fn h_leaf(x: u8) -> bool {
    x != 0u8
}

#[cfg_attr(anneal, anneal::pure)]
fn h_mid(x: u8) -> bool {
    h_leaf(x)
}

#[cfg_attr(anneal, anneal::pure)]
fn h_top(x: u8) -> bool {
    h_mid(x)
}

// Unreachable broken helpers used only by unselected claims or unused:
#[cfg_attr(anneal, anneal::pure)]
fn bad_type_helper(f: &Foo) -> usize {
    f.x as usize
}

#[cfg_attr(anneal, anneal::pure)]
fn bad_body_helper(x: u8) -> bool {
    if x > 0u8 {
        return true;
    }
    false
}

#[cfg_attr(anneal, anneal::pure)]
fn bad_check_helper(x: u8) -> bool {
    x + 1 == 2
}

#[cfg_attr(anneal, anneal::pure)]
fn bad_param_helper(Int: u8) -> bool {
    Int == 0u8
}

#[cfg_attr(anneal, anneal::pure)]
fn rec_a(x: u8) -> bool {
    rec_b(x)
}

#[cfg_attr(anneal, anneal::pure)]
fn rec_b(x: u8) -> bool {
    rec_a(x)
}

#[cfg_attr(anneal, anneal::pure)]
fn dup_unreached(x: u8) -> bool {
    x == 0u8
}

mod dup_mod {
    #[cfg_attr(anneal, anneal::pure)]
    fn dup_unreached(x: u8) -> bool {
        x == 1u8
    }
}

#[cfg_attr(anneal, anneal::spec(
    claim = "good",
    requires(h_top(x)),
    ensures(|r| r == x),
))]
fn good_fn(x: u8) -> u8 {
    x
}

#[cfg_attr(anneal, anneal::spec(
    claim = "bad_other",
    requires(bad_check_helper(x) && rec_a(x) && dup_unreached(x)),
    ensures(|r| r == x),
))]
fn other_fn(x: u8) -> u8 {
    x
}
"#;

    // 1. `--claim good` succeeds and emits only the transitive cone of `good`.
    let good = lower_ok(base, &Options { claim: Some("good".into()), ..Options::default() });
    for expected in ["def pure_h_leaf", "def pure_h_mid", "def pure_h_top"] {
        assert!(good.spec_lean.contains(expected), "missing {expected} in:\n{}", good.spec_lean);
    }
    for forbidden in [
        "pure_bad_type_helper",
        "pure_bad_body_helper",
        "pure_bad_check_helper",
        "pure_bad_param_helper",
        "pure_rec_a",
        "pure_rec_b",
        "pure_dup_unreached",
    ] {
        assert!(
            !good.spec_lean.contains(forbidden),
            "unexpected unreachable helper {forbidden} in:\n{}",
            good.spec_lean
        );
    }

    // 2. Adding an unreachable helper that calls `h_leaf` does not perturb
    //    `--claim good`'s deterministic output order.
    let with_extra_unreached = format!(
        "#[cfg_attr(anneal, anneal::pure)]\nfn aaa_unreached(x: u8) -> bool {{ h_leaf(x) }}\n{base}"
    );
    let good_again = lower_ok(
        &with_extra_unreached,
        &Options { claim: Some("good".into()), ..Options::default() },
    );
    assert_eq!(good.spec_lean, good_again.spec_lean);

    // 3. Full-file lowering still fails closed on unreachable broken helpers.
    assert!(lower(&[src("lib.rs", base)]).is_err());

    // 4. Transitive errors in helpers *reachable* from a selected item MUST
    //    fail closed.
    let cases = [
        ("bad_type_helper(x) == 0usize", "E_ANNEAL_UNSUPPORTED_TYPE"),
        ("bad_body_helper(x)", "E_ANNEAL_IMPURE_SPEC_EXPR"),
        ("bad_check_helper(x)", "E_ANNEAL_AMBIGUOUS_SPEC_ARITH"),
        ("bad_param_helper(x)", "E_ANNEAL_RESERVED_PARAM_NAME"),
        ("rec_a(x)", "E_ANNEAL_PURE_RECURSION"),
        ("dup_unreached(x)", "E_ANNEAL_DUPLICATE_HELPER"),
        ("nonexistent_helper(x)", "E_ANNEAL_SPEC_UNKNOWN_FN"),
    ];
    for (call_expr, expected_code) in cases {
        let bridged = base.replace("h_leaf(x)", call_expr);
        let errs = lower_err_codes(
            &bridged,
            &Options { claim: Some("good".into()), ..Options::default() },
        );
        assert!(
            errs.contains(&expected_code),
            "reachable `{call_expr}` must fail with {expected_code}, got {errs:?}"
        );
    }
}

#[test]
fn selection_errors_and_file_soundness_checks_still_fail_closed() {
    let text = r#"
struct Foo;

#[cfg_attr(anneal, anneal::spec(claim = "good", ensures(|r| r == x)))]
fn good(x: u8) -> u8 {
    x
}

#[cfg_attr(anneal, anneal::spec(claim = "other", requires(x.bad == 0)))]
fn other(x: &Foo) -> Option<u8> {
    let _ = x;
    None
}
"#;

    // Invalid `--claim`, invalid `--target`, and mismatched `--claim` +
    // `--target`.
    assert_eq!(
        lower_err_codes(text, &Options { claim: Some("missing".into()), ..Options::default() }),
        ["E_ANNEAL_EMPTY_CLAIM"]
    );
    assert_eq!(
        lower_err_codes(text, &Options { targets: vec!["missing".into()], ..Options::default() }),
        ["E_ANNEAL_UNKNOWN_TARGET"]
    );
    assert_eq!(
        lower_err_codes(
            text,
            &Options {
                claim: Some("good".into()),
                targets: vec!["other".into()],
                ..Options::default()
            }
        ),
        ["E_ANNEAL_UNKNOWN_TARGET"]
    );

    // Duplicate target still fails closed even when the duplicate has
    // unsupported types.
    let dup_target = r#"
struct Foo;
#[cfg_attr(anneal, anneal::spec(claim = "good", ensures(|r| r == x)))]
fn good(x: u8) -> u8 { x }
#[cfg_attr(anneal, anneal::spec(claim = "other", target = "good"))]
fn dup(x: &Foo) -> Option<u8> { let _ = x; None }
"#;
    assert_eq!(
        lower_err_codes(dup_target, &Options { claim: Some("good".into()), ..Options::default() }),
        ["E_ANNEAL_DUPLICATE_TARGET"]
    );

    // Derived claim collision still fails closed even when the collider has
    // unsupported types.
    let claim_collision = r#"
struct Foo;
#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]
fn good(x: u8) -> u8 { x }
#[cfg_attr(anneal, anneal::spec(claim = "good"))]
fn collider(x: &Foo) -> Option<u8> { let _ = x; None }
"#;
    assert_eq!(
        lower_err_codes(
            claim_collision,
            &Options { claim: Some("good".into()), ..Options::default() }
        ),
        ["E_ANNEAL_CLAIM_COLLISION"]
    );

    // File-level `cfg(anneal)` misuse still fails closed under `--claim`.
    let cfg_misuse = format!("#[cfg(anneal)]\nfn sneaky() {{}}\n{text}");
    assert_eq!(
        lower_err_codes(&cfg_misuse, &Options { claim: Some("good".into()), ..Options::default() }),
        ["E_ANNEAL_BARE_OR_COMPOUND_CFG"]
    );

    // Retired attribute still fails closed under `--claim`.
    let retired = format!("#[cfg_attr(anneal, anneal::trait_spec)]\nfn bad_attr() {{}}\n{text}");
    assert_eq!(
        lower_err_codes(&retired, &Options { claim: Some("good".into()), ..Options::default() }),
        ["E_ANNEAL_RETIRED_ATTRIBUTE"]
    );

    // Unselected `unsafe fn` with deferred unsupported types/clauses does NOT
    // emit a bogus safety-doc error when selecting another claim, while a
    // cleanly parsed unselected `unsafe fn` missing `/// # Safety` still fails
    // under `--safety-docs=error`.
    let unselected_unsupported_unsafe = r#"
struct Foo { size: usize }

#[cfg_attr(anneal, anneal::spec(claim = "good", ensures(|r| r == x)))]
pub fn good(x: u8) -> u8 { x }

#[cfg_attr(anneal, anneal::spec(claim = "wip", safety_requires(f.size > 0usize)))]
pub unsafe fn wip_unsafe(f: &Foo) -> usize { f.size }
"#;
    let ok = lower_ok(
        unselected_unsupported_unsafe,
        &Options {
            claim: Some("good".into()),
            safety_docs: SafetyDocsPolicy::Error,
            ..Options::default()
        },
    );
    assert!(ok.spec_lean.contains("rust-path-v1::good\""));
}

#[test]
fn external_spec_and_emit_checks_isolate_unselected_claims() {
    let ext = r#"
anneal::external_spec! {
    #[anneal::pure]
    fn ok_h(x: u8) -> bool { x > 0u8 }

    #[anneal::pure]
    fn bad_h(x: &[u8]) -> usize { x.len() }

    #[anneal::spec(claim = "good", requires(ok_h(x)), ensures(|r| r == x))]
    fn keep(x: u8) -> u8;

    impl Tr for S<u8> {
        #[anneal::spec(claim = "bad_impl", requires(x.field == 0))]
        fn f(self, x: &u8) -> Option<u8>;
    }

    #[anneal::spec(claim = "bad_quant", requires(forall(|i: Foo| i.valid())))]
    fn quant_bad(x: u8) -> u8;
}
"#;

    // 1. Lean lowering isolates `--claim good` in `external_spec!`.
    let lowered = lower_ok(ext, &Options { claim: Some("good".into()), ..Options::default() });
    assert!(lowered.spec_lean.contains("rust-path-v1::keep\""));
    assert!(lowered.spec_lean.contains("def pure_ok_h"));
    assert!(!lowered.spec_lean.contains("pure_bad_h"));
    assert!(lower(&[src("spec.rs", ext)]).is_err());

    // 2. `emit-checks` also isolates `--claim good` and `--target keep`, even
    //    with unsupported types, unsupported helpers, and an invalid quantifier
    //    on an
    //    unselected claim.
    let sources = [src("spec.rs", ext)];
    let emitted = emit_checks(
        &sources,
        &EmitChecksOptions { claim: Some("good".into()), ..EmitChecksOptions::default() },
    )
    .unwrap_or_else(|errs| {
        let rendered: String = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("emit_checks --claim good failed:\n{rendered}")
    });
    assert!(emitted.wrappers_rs.contains("fn checked_keep"));
    assert!(emitted.wrappers_rs.contains("fn __anneal_pure_ok__h"), "{}", emitted.wrappers_rs);
    assert!(!emitted.wrappers_rs.contains("__anneal_pure_bad__h"));
    assert!(!emitted.wrappers_rs.contains("quant_bad"));

    let by_target = emit_checks(
        &sources,
        &EmitChecksOptions { targets: vec!["keep".into()], ..EmitChecksOptions::default() },
    )
    .unwrap_or_else(|errs| {
        let rendered: String = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("emit_checks --target keep should succeed, got:\n{rendered}")
    });
    assert_eq!(by_target.wrappers_rs, emitted.wrappers_rs);

    // Full-file `emit_checks` and selecting `bad_quant` both fail closed.
    assert!(emit_checks(&sources, &EmitChecksOptions::default()).is_err());
    assert!(emit_checks(
        &sources,
        &EmitChecksOptions { claim: Some("bad_quant".into()), ..EmitChecksOptions::default() }
    )
    .is_err());
}

#[test]
fn cli_claim_flag_isolates_unselected_items_and_check_passes() {
    let dir =
        std::env::temp_dir().join(format!("anneal-claim-isolation-cli-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let rs = dir.join("lib.rs");
    let out_dir = dir.join("out");
    fs::write(
        &rs,
        r#"
struct Unlowered { n: usize }

#[cfg_attr(anneal, anneal::spec(claim = "good", ensures(|r| r == x)))]
pub fn good(x: u32) -> u32 { x }

#[cfg_attr(anneal, anneal::spec(claim = "other", requires(u.n > 0usize)))]
pub fn other(u: &Unlowered) -> Option<usize> { Some(u.n) }
"#,
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let write_out = Command::new(bin)
        .args(["--claim", "good", "--out-dir", out_dir.to_str().unwrap(), rs.to_str().unwrap()])
        .output()
        .expect("run anneal-spec-lower --claim good --out-dir");
    assert!(
        write_out.status.success(),
        "expected --claim good to succeed:\n{}",
        String::from_utf8_lossy(&write_out.stderr)
    );

    let check_out = Command::new(bin)
        .args(["--claim", "good", "--check", out_dir.to_str().unwrap(), rs.to_str().unwrap()])
        .output()
        .expect("run anneal-spec-lower --claim good --check");
    assert!(
        check_out.status.success(),
        "expected --claim good --check to succeed:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );

    // Without `--claim`, the CLI fails closed with exit 1 on `other`.
    let full_out = Command::new(bin)
        .args(["--out-dir", out_dir.to_str().unwrap(), rs.to_str().unwrap()])
        .output()
        .expect("run full-file anneal-spec-lower");
    assert_eq!(full_out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&full_out.stderr);
    assert!(stderr.contains("E_ANNEAL_UNSUPPORTED_TYPE"), "{stderr}");

    let _ = fs::remove_dir_all(&dir);
}
