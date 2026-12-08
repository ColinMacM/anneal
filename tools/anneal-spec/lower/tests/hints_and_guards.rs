// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::process::Command;

use anneal_spec_lower::{
    closure::parse_capture_json, hint_sites::HintSiteTable, hints::ExpandedHintsTable, lower,
    lower_with, Format, Options, Source,
};
use serde_json::{json, Value};

fn src(text: &str) -> Vec<Source> {
    vec![Source { label: "src/lib.rs".into(), text: text.into(), module: Vec::new() }]
}

fn u64_ty() -> Value {
    json!({ "kind": "int", "width": "i64", "signed": false })
}

fn minimal_capture_json(
    identity: &str,
    blocks: Vec<Value>,
    arg_count: usize,
    local_count: usize,
) -> String {
    let local_tys: Vec<Value> = (0..local_count)
        .map(|i| if i == 0 && arg_count == 0 { json!({ "kind": "unit" }) } else { u64_ty() })
        .collect();
    json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "test_crate",
            "panic_strategy": "unwind",
            "bodies": [
                {
                    "identity": identity,
                    "is_unsafe": false,
                    "is_external": false,
                    "arg_count": arg_count,
                    "local_tys": local_tys,
                    "blocks": blocks
                }
            ]
        }
    })
    .to_string()
}

fn single_block_capture_json(identity: &str) -> String {
    minimal_capture_json(
        identity,
        vec![json!({
            "statements": [{ "kind": "nop" }, { "kind": "nop" }, { "kind": "nop" }],
            "terminator": { "kind": "ret" }
        })],
        2,
        4,
    )
}

fn single_block_bool_capture_json(identity: &str) -> String {
    json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "test_crate",
            "panic_strategy": "unwind",
            "bodies": [{
                "identity": identity,
                "is_unsafe": false,
                "is_external": false,
                "arg_count": 1,
                "local_tys": [{ "kind": "unit" }, { "kind": "bool" }],
                "blocks": [{
                    "statements": [{ "kind": "nop" }],
                    "terminator": { "kind": "ret" }
                }]
            }]
        }
    })
    .to_string()
}

fn loop_blocks() -> Vec<Value> {
    vec![
        // bb0 -> bb1 (loop header)
        json!({
            "statements": [{ "kind": "nop" }, { "kind": "nop" }],
            "terminator": { "kind": "goto", "block": 1 }
        }),
        // bb1 (header) -> bb2 (loop body) or bb3 (exit)
        json!({
            "statements": [],
            "terminator": {
                "kind": "switch_int",
                "operand": { "kind": "constant" },
                "targets": [["0", 3]],
                "otherwise": 2
            }
        }),
        // bb2 (body) -> bb1 (backedge)
        json!({
            "statements": [{ "kind": "nop" }, { "kind": "nop" }, { "kind": "nop" }],
            "terminator": { "kind": "goto", "block": 1 }
        }),
        // bb3 (exit) -> return
        json!({
            "statements": [{ "kind": "nop" }],
            "terminator": { "kind": "ret" }
        }),
    ]
}

fn find_span(haystack: &str, needle: &str) -> (u32, u32) {
    let lo = haystack.find(needle).expect("needle in source");
    let hi = lo + needle.len();
    (lo as u32, hi as u32)
}

#[test]
fn dpol3_b_invariant_attr_and_raw_lean_in_spec_checks() {
    for unsupported_item in [
        "#[cfg_attr(anneal, anneal::invariant(bounds: self.0 <= self.1))]\npub struct Bounds(pub u32, pub u32);",
        "#[cfg_attr(anneal, anneal::invariant(true))]\npub enum Tag { A, B }",
        "#[cfg_attr(anneal, anneal::spec)]\npub trait Marker {}",
    ] {
        let full = format!("{unsupported_item}\n#[cfg_attr(anneal, anneal::spec)]\npub fn zero() {{}}\n");
        let errs = lower(&src(&full)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_ATTRIBUTE"),
            "expected E_ANNEAL_UNSUPPORTED_ATTRIBUTE for {unsupported_item}, got {:?}", errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }

    // Spec attribute on struct still fails with E_ANNEAL_IGNORED_ATTRIBUTE.
    let err_spec_on_struct = r#"
        #[cfg_attr(anneal, anneal::spec)]
        pub struct Bad;
        #[cfg_attr(anneal, anneal::spec)]
        pub fn ok() {}
    "#;
    let errs = lower(&src(err_spec_on_struct)).err().unwrap();
    assert!(errs.iter().any(|e| e.diag.code == "E_ANNEAL_IGNORED_ATTRIBUTE"));

    // Raw lean: "..." inside #[anneal::spec(...)] fails with
    // E_ANNEAL_RAW_LEAN_IN_SPEC.
    let err_raw_lean = r#"
        #[cfg_attr(anneal, anneal::spec(requires(true), lean: "fun _ => True"))]
        pub fn bad() {}
    "#;
    let errs = lower(&src(err_raw_lean)).err().unwrap();
    assert!(errs.iter().any(|e| e.diag.code == "E_ANNEAL_RAW_LEAN_IN_SPEC"));
}

#[test]
fn hint_macro_bans_and_import_guards() {
    for (code_src, expected) in [
        (
            "#[cfg_attr(anneal, anneal::spec)]\nfn f() { anneal::assume!(false); }\n",
            "E_ANNEAL_FORBIDDEN_ASSUME_HINT",
        ),
        (
            "#[cfg_attr(anneal, anneal::spec)]\nfn f() { anneal::assert!(true); }\n",
            "E_ANNEAL_UNKNOWN_HINT_MACRO",
        ),
        (
            "#[cfg_attr(anneal, anneal::spec)]\nfn f() { anneal::hint!(x); }\n",
            "E_ANNEAL_UNKNOWN_HINT_MACRO",
        ),
        (
            "use anneal::loop_invariant as inv;\n#[cfg_attr(anneal, anneal::spec)]\nfn f() {}\n",
            "E_ANNEAL_UNSUPPORTED_IMPORT",
        ),
        (
            "#[alias::invariant(true)]\nstruct S;\n#[cfg_attr(anneal, anneal::spec)]\nfn f() {}\n",
            "E_ANNEAL_UNSUPPORTED_IMPORT",
        ),
    ] {
        let errs = lower(&src(code_src)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == expected),
            "expected {expected}, got {:?}",
            errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }

    // Shim import bans with --hint-marker-path, while internal
    // `pub(crate) use { ... };` passes.
    let ok_shim = r#"
        mod anneal_hints {
            macro_rules! proof_assert { ($($tt:tt)*) => {{}}; }
            macro_rules! loop_invariant { ($($tt:tt)*) => {{}}; }
            macro_rules! snapshot { ($($tt:tt)*) => {{}}; }
            pub(crate) use {loop_invariant, proof_assert, snapshot};
        }
        #[cfg_attr(anneal, anneal::spec)]
        pub fn ok() {}
    "#;
    let mut opts = Options {
        hint_marker_paths: vec!["mycrate::anneal_hints::loop_invariant".into()],
        ..Options::default()
    };
    assert!(lower_with(&src(ok_shim), &opts).is_ok());

    for bad_use in [
        "use crate::anneal_hints::*;",
        "use crate::anneal_hints::{self, loop_invariant};",
        "use crate::anneal_hints as h;",
        "use crate::anneal_hints::loop_invariant as inv;",
        "use crate::anneal_hints::loop_invariant;",
    ] {
        let text = format!("{bad_use}\n#[cfg_attr(anneal, anneal::spec)]\npub fn f() {{}}");
        let errs = lower_with(&src(&text), &opts).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_IMPORT"),
            "for `{bad_use}`, got {:?}",
            errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }
    opts.hint_marker_paths.clear();
}

#[test]
fn body_scoped_ignored_hint_and_tail_position_and_macro_wrappers() {
    let text = "\
#[cfg_attr(anneal, anneal::spec)]
pub fn selected() {
    macro_rules! wrap { () => { anneal::loop_invariant!(true); }; }
    if true {
        anneal::proof_assert!(true)
    } else {
        anneal::loop_invariant! { true }
    }
}

pub fn unselected_sibling() {
    if true {
        anneal::loop_invariant!(true)
    } else {
        anneal::proof_assert! { true }
    }
}
";
    let (sel_lo, sel_hi) = find_span(
        text,
        "pub fn selected() {\n    macro_rules! wrap { () => { anneal::loop_invariant!(true); }; }\n    if true {\n        anneal::proof_assert!(true)\n    } else {\n        anneal::loop_invariant! { true }\n    }\n}",
    );
    let cap_raw = minimal_capture_json("rust-path-v1::selected", loop_blocks(), 0, 1);
    let span_map_json = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [
            { "body": "rust-path-v1::selected", "file": "src/lib.rs", "lo": sel_lo, "hi": sel_hi }
        ],
        "entries": []
    })
    .to_string();
    let opts = Options {
        capture: Some(parse_capture_json(&cap_raw).unwrap()),
        capture_raw_json: Some(cap_raw),
        hint_span_map: Some(HintSiteTable::from_json_str(&span_map_json).unwrap()),
        scope: anneal_spec_lower::Scope::Unit,
        ..Options::default()
    };
    let errs = lower_with(&src(text), &opts).err().unwrap();
    let codes: Vec<&str> = errs.iter().map(|e| e.diag.code).collect();
    // Inside selected(): macro_rules! transcriber MUST NOT trigger
    // E_ANNEAL_IGNORED_HINT, while both tail-position hints trigger
    // E_ANNEAL_HINT_TAIL_POSITION + E_ANNEAL_IGNORED_HINT, and
    // unselected_sibling() triggers ZERO diagnostics!
    assert_eq!(
        codes.iter().filter(|&&c| c == "E_ANNEAL_HINT_TAIL_POSITION").count(),
        2,
        "{codes:?}"
    );
    assert_eq!(codes.iter().filter(|&&c| c == "E_ANNEAL_IGNORED_HINT").count(), 2, "{codes:?}");
}

#[test]
fn lowers_hints_lean_with_dominating_snapshot_and_partial_move_field() {
    let text = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|r| r == n)))]
pub fn count_up(n: u64) -> u64 {
    let tup = (1u64, 2u64);
    let mut i = 0u64;
    crate::anneal_hints::snapshot!(n0 = n);
    while i < n {
        crate::anneal_hints::loop_invariant!(
            i <= n && i <= n0 && tup.1 >= 0,
            decreases: n - i,
        );
        i += 1;
    }
    crate::anneal_hints::proof_assert!(i == old(n));
    crate::anneal_hints::proof_assert!(i == n, by {
        crate::anneal_hints::snapshot!(i_snap = i);
        crate::anneal_hints::proof_assert!(i_snap <= n);
    });
    i
}
"#;
    let body_lo = text.find("pub fn count_up").unwrap() as u32;
    let body_hi = text.len() as u32;
    let s1 = find_span(text, "crate::anneal_hints::snapshot!(n0 = n);");
    let s2 = find_span(
        text,
        "crate::anneal_hints::loop_invariant!(\n            i <= n && i <= n0 && tup.1 >= 0,\n            decreases: n - i,\n        );",
    );
    let s4 = find_span(text, "crate::anneal_hints::proof_assert!(i == old(n));");
    let s5 = find_span(
        text,
        "crate::anneal_hints::proof_assert!(i == n, by {\n        crate::anneal_hints::snapshot!(i_snap = i);\n        crate::anneal_hints::proof_assert!(i_snap <= n);\n    });",
    );

    let locals_common = json!([
        { "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "tup", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 1, "is_arg": false, "arg_projection": null, "init_state": "partially_uninit", "uninit_projections": [".0"] },
        { "name": "i", "status": "ok", "local_id": 3, "ty_index": 3, "scope": 1, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
    ]);

    let entry = |block: usize, stmt: usize, (lo, hi): (u32, u32), macro_path: &str| {
        json!({
            "body": "rust-path-v1::count_up",
            "block": block,
            "stmt": stmt,
            "call_site": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": macro_path,
            "in_scope_locals": locals_common
        })
    };

    let span_map_json = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::count_up", "file": "src/lib.rs", "lo": body_lo, "hi": body_hi }],
        "entries": [
            entry(0, 1, s1, "mycrate::anneal_hints::snapshot"),
            entry(2, 2, s2, "mycrate::anneal_hints::loop_invariant"),
            entry(3, 0, s4, "mycrate::anneal_hints::proof_assert"),
            entry(3, 0, s5, "mycrate::anneal_hints::proof_assert"),
        ]
    })
    .to_string();

    let cap_raw = json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "mycrate",
            "panic_strategy": "unwind",
            "bodies": [
                {
                    "identity": "rust-path-v1::count_up",
                    "is_unsafe": false,
                    "is_external": false,
                    "arg_count": 1,
                    "local_tys": [
                        u64_ty(),
                        u64_ty(),
                        { "kind": "tuple", "fields": [u64_ty(), u64_ty()] },
                        u64_ty()
                    ],
                    "blocks": loop_blocks()
                }
            ]
        }
    })
    .to_string();

    let opts = Options {
        format: Format::V2Specs,
        capture: Some(parse_capture_json(&cap_raw).unwrap()),
        capture_raw_json: Some(cap_raw),
        hint_span_map: Some(HintSiteTable::from_json_str(&span_map_json).unwrap()),
        hint_marker_paths: vec![
            "mycrate::anneal_hints::snapshot".into(),
            "mycrate::anneal_hints::loop_invariant".into(),
            "mycrate::anneal_hints::proof_assert".into(),
        ],
        scope: anneal_spec_lower::Scope::Unit,
        ..Options::default()
    };

    let sources = src(text);
    let lowered = lower_with(&sources, &opts)
        .unwrap_or_else(|es| panic!("unexpected error: {}", es[0].render(&sources)));
    let hints = lowered.hints_lean.as_ref().expect("Hints.lean generated");

    // Verify 0-TCB Spec.lean isolation!
    assert!(!lowered.spec_lean.contains("StmtCheckpointV2"));
    assert!(!lowered.spec_lean.contains("hintLocalVal"));
    assert!(!lowered.spec_lean.contains("loop_invariant"));

    // Verify Hints.lean contents!
    assert!(hints.starts_with("-- Copyright"));
    assert!(hints.contains("\nprelude\n"));
    assert!(hints.contains("open Trusted.MirAst Trusted.MirSemantics Anneal.LoopInvV2"));
    assert!(hints.contains("noncomputable def hintStmtCheckpointV2"));
    assert!(hints.contains("noncomputable def hintLocalVal"));
    assert!(hints.contains("noncomputable def hintLocalTupleFieldVal"));
    assert!(hints.contains("{ _frame__anneal with locals := _l__anneal }"));
    assert!(hints.contains("hintWithSome"));
    assert!(hints.contains("| none => False"));
    assert!(hints.contains("| .ptr p | .boxPtr p none =>"));
    assert!(hints.contains("hintStmtCheckpointV2 callers _frame__anneal 2 2"));
    assert!(hints.contains("hintLocalTupleFieldVal _body__anneal { _frame__anneal with locals := _l__anneal } _m__anneal 2 [1]"));
    assert!(hints.contains("body0_snap_n0_eval"));
    assert!(hints.contains("body0_snap_n0_checkpoint"));
    assert!(hints.contains("(_snap_n0 : Int)"));
    assert!(hints.contains("body0_hint1_rank"));
    assert!(hints.contains("let _bsnap_0_i_snap : Int :="));
    assert!(hints.contains("[(2, 2), (3, 0)]"));
    assert!(hints.contains("Trusted.MirSemantics.getElem? _q__anneal.args 0"));
}

#[test]
fn cfg_local_uninit_old_and_macro_ordinal_fail_closed_checks() {
    let base_text = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|r| r == n)))]
pub fn count_up(n: u64) -> u64 {
    let mut i = 0u64;
    anneal::loop_invariant!(i <= n);
    anneal::loop_invariant!(decreases: n - i);
    anneal::loop_invariant!(decreases: n);
    anneal::proof_assert!(i == old(i));
    anneal::proof_assert!(tup.0 == 0);
    anneal::proof_assert!(poisoned == 0);
    anneal::proof_assert!(proj == 0);
    anneal::proof_assert!(cdbg == 0);
    anneal::proof_assert!(missing == 0);
    anneal::proof_assert!(later == 0);
    anneal::snapshot!(later = n);
    anneal::snapshot!(later = i);
    i
}
"#;
    let body_lo = 0u32;
    let body_hi = base_text.len() as u32;
    let locals = json!([
        { "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "i", "status": "ok", "local_id": 2, "ty_index": 1, "scope": 1, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "tup", "status": "ok", "local_id": 3, "ty_index": 2, "scope": 1, "is_arg": false, "arg_projection": null, "init_state": "partially_uninit", "uninit_projections": [".0"] },
        { "name": "poisoned", "status": "poisoned_macro_binding", "scope": 1 },
        { "name": "proj", "status": "unsupported_projection", "scope": 1 },
        { "name": "cdbg", "status": "const_debuginfo", "scope": 1 }
    ]);
    let entry = |block: usize, stmt: usize, needle: &str, path: &str, depth: u32| {
        let (lo, hi) = find_span(base_text, needle);
        json!({
            "body": "rust-path-v1::count_up",
            "block": block,
            "stmt": stmt,
            "call_site": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": depth,
            "macro_path": path,
            "in_scope_locals": locals
        })
    };

    let span_map_json = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::count_up", "file": "src/lib.rs", "lo": body_lo, "hi": body_hi }],
        "entries": [
            // bb0 is outside the bb1<->bb2 natural loop!
            entry(0, 0, "anneal::loop_invariant!(i <= n);", "anneal::loop_invariant", 1),
            entry(2, 0, "anneal::loop_invariant!(decreases: n - i);", "anneal::loop_invariant", 1),
            entry(2, 1, "anneal::loop_invariant!(decreases: n);", "anneal::loop_invariant", 1),
            entry(2, 1, "anneal::proof_assert!(i == old(i));", "anneal::proof_assert", 1),
            entry(2, 1, "anneal::proof_assert!(tup.0 == 0);", "anneal::proof_assert", 1),
            entry(2, 1, "anneal::proof_assert!(poisoned == 0);", "anneal::proof_assert", 1),
            entry(2, 1, "anneal::proof_assert!(proj == 0);", "anneal::proof_assert", 1),
            entry(2, 1, "anneal::proof_assert!(cdbg == 0);", "anneal::proof_assert", 1),
            entry(2, 1, "anneal::proof_assert!(missing == 0);", "anneal::proof_assert", 1),
            entry(2, 1, "anneal::proof_assert!(later == 0);", "anneal::proof_assert", 1),
            entry(3, 0, "anneal::snapshot!(later = n);", "anneal::snapshot", 1),
            entry(3, 0, "anneal::snapshot!(later = i);", "anneal::snapshot", 1),
        ]
    })
    .to_string();

    let cap_raw = minimal_capture_json("rust-path-v1::count_up", loop_blocks(), 1, 2);

    let opts = Options {
        format: Format::V2Specs,
        capture: Some(parse_capture_json(&cap_raw).unwrap()),
        capture_raw_json: Some(cap_raw.clone()),
        hint_span_map: Some(HintSiteTable::from_json_str(&span_map_json).unwrap()),
        scope: anneal_spec_lower::Scope::Unit,
        ..Options::default()
    };
    let errs = lower_with(&src(base_text), &opts).err().unwrap();
    let codes: Vec<&str> = errs.iter().map(|e| e.diag.code).collect();
    for expected in [
        "E_ANNEAL_INVARIANT_OUTSIDE_LOOP",
        "E_ANNEAL_DUPLICATE_DECREASES",
        "E_ANNEAL_OLD_NON_PARAM_LOCAL",
        "E_ANNEAL_HINT_MAYBE_UNINIT",
        "E_ANNEAL_HINT_AMBIGUOUS_MACRO_BINDING",
        "E_ANNEAL_HINT_UNSUPPORTED_DEBUG_PROJECTION",
        "E_ANNEAL_HINT_CONST_DEBUGINFO",
        "E_ANNEAL_HINT_UNKNOWN_LOCAL",
        "E_ANNEAL_SNAPSHOT_NOT_DOMINATING",
        "E_ANNEAL_SNAPSHOT_REASSIGN",
    ] {
        assert!(codes.contains(&expected), "missing {expected} in {codes:?}");
    }

    // Macro-generated hint (expansion_depth > 1): fails without
    // --expanded-specs, fails on ordinal count mismatch, and passes when
    // matched.
    let exp_src = r#"
        #[cfg_attr(anneal, anneal::spec)]
        pub fn count_up() {
            m!();
        }
    "#;
    let exp_cap = minimal_capture_json("rust-path-v1::count_up", loop_blocks(), 0, 1);
    let (lo, hi) = find_span(exp_src, "m!();");
    let exp_span_map = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::count_up", "file": "src/lib.rs", "lo": 0, "hi": exp_src.len() }],
        "entries": [
            {
                "body": "rust-path-v1::count_up",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 4, "col": 13 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 4, "col": 13 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 2,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": []
            }
        ]
    })
    .to_string();
    let opts_no_exp = Options {
        format: Format::V2Specs,
        capture: Some(parse_capture_json(&exp_cap).unwrap()),
        capture_raw_json: Some(exp_cap),
        hint_span_map: Some(HintSiteTable::from_json_str(&exp_span_map).unwrap()),
        scope: anneal_spec_lower::Scope::Unit,
        ..Options::default()
    };
    let errs = lower_with(&src(exp_src), &opts_no_exp).err().unwrap();
    assert!(errs.iter().any(|e| e.diag.code == "E_ANNEAL_MACRO_GENERATED_HINT_NEEDS_EXPAND"));

    let bad_exp = json!({ "schema_version": 1, "entries": [] }).to_string();
    let opts_bad_exp = Options {
        expanded_specs: Some(ExpandedHintsTable::parse(&bad_exp).unwrap()),
        ..opts_no_exp.clone()
    };
    let errs = lower_with(&src(exp_src), &opts_bad_exp).err().unwrap();
    assert!(errs.iter().any(|e| e.diag.code == "E_ANNEAL_MACRO_HINT_ORDINAL_MISMATCH"));

    let good_exp = json!({
        "schema_version": 1,
        "entries": [{
            "body": "rust-path-v1::count_up",
            "call_site": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 4, "col": 13 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 4, "col": 13 },
            "macro_ordinal": 0,
            "expanded_tokens": "anneal::proof_assert!(true);"
        }]
    })
    .to_string();
    let opts_good = Options {
        expanded_specs: Some(ExpandedHintsTable::parse(&good_exp).unwrap()),
        ..opts_no_exp
    };
    let exp_sources = src(exp_src);
    let l = lower_with(&exp_sources, &opts_good)
        .unwrap_or_else(|es| panic!("unexpected error: {}", es[0].render(&exp_sources)));
    assert!(l.hints_lean.as_deref().unwrap().contains("True"));
}

#[test]
fn cli_writes_and_checks_hints_out() {
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let tmp = std::env::temp_dir().join(format!("anneal-hints-cli-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let rs_text = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn f(n: u64) {
    anneal::proof_assert!(n >= 0);
}
"#;
    std::fs::write(tmp.join("lib.rs"), rs_text).unwrap();
    let (lo, hi) = find_span(rs_text, "anneal::proof_assert!(n >= 0);");
    let hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "lib.rs", "lo": 0, "hi": rs_text.len() }],
        "entries": [{
            "body": "rust-path-v1::f",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "lib.rs", "lo": lo, "hi": hi, "line": 4, "col": 5 },
            "hint_invocation_span": { "file": "lib.rs", "lo": lo, "hi": hi, "line": 4, "col": 5 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [
                { "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
            ]
        }]
    })
    .to_string();
    std::fs::write(tmp.join("mir_span_map.json"), hsm).unwrap();
    std::fs::write(tmp.join("capture.json"), single_block_capture_json("rust-path-v1::f")).unwrap();
    let out_dir = tmp.join("out");
    let hints_out = tmp.join("custom/Hints.lean");
    // Missing --capture-json alongside --hint-span-map fails closed (exit 2).
    let missing_cap = Command::new(bin)
        .args([
            "--src-root",
            tmp.to_str().unwrap(),
            "--hint-span-map",
            tmp.join("mir_span_map.json").to_str().unwrap(),
            "--hints-out",
            hints_out.to_str().unwrap(),
            "--out-dir",
            out_dir.to_str().unwrap(),
            "lib.rs",
        ])
        .output()
        .unwrap();
    assert_eq!(missing_cap.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing_cap.stderr)
        .contains("--hint-span-map requires --capture-json"));

    let st = Command::new(bin)
        .args([
            "--src-root",
            tmp.to_str().unwrap(),
            "--capture-json",
            tmp.join("capture.json").to_str().unwrap(),
            "--hint-span-map",
            tmp.join("mir_span_map.json").to_str().unwrap(),
            "--hints-out",
            hints_out.to_str().unwrap(),
            "--out-dir",
            out_dir.to_str().unwrap(),
            "lib.rs",
        ])
        .output()
        .unwrap();
    assert!(st.status.success(), "{}", String::from_utf8_lossy(&st.stderr));
    assert!(out_dir.join("Spec.lean").is_file());
    assert!(hints_out.is_file());

    let chk = Command::new(bin)
        .args([
            "--src-root",
            tmp.to_str().unwrap(),
            "--capture-json",
            tmp.join("capture.json").to_str().unwrap(),
            "--hint-span-map",
            tmp.join("mir_span_map.json").to_str().unwrap(),
            "--hints-out",
            hints_out.to_str().unwrap(),
            "--check",
            out_dir.to_str().unwrap(),
            "lib.rs",
        ])
        .output()
        .unwrap();
    assert!(chk.status.success(), "{}", String::from_utf8_lossy(&chk.stderr));
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn gate1_hardening_snapshots_types_helpers_imports_and_spans() {
    // 1. RPIT `use<'a>` and unrelated `use other::snapshot as s;` pass, while
    // `use crate::anneal_hints::{self as h};`, `#[anneal::trait_spec(...)]`,
    // and empty `#[anneal::law()]` fail.
    let ok_use = r#"
        use std::ops::Deref as s;
        pub fn iter<'a>(xs: &'a [u8]) -> impl Iterator<Item = &'a u8> + use<'a> {
            xs.iter()
        }
        #[cfg_attr(anneal, anneal::spec)]
        pub fn ok(x: u64) -> u64 { x }
    "#;
    let ok_sources = src(ok_use);
    assert!(
        lower(&ok_sources).is_ok(),
        "unexpected error: {:?}",
        lower(&ok_sources).err().map(|es| es[0].render(&ok_sources))
    );

    let bad_self_alias = "\
        mod anneal_hints { macro_rules! loop_invariant { ($($t:tt)*) => {{}}; } pub(crate) use loop_invariant; }\n\
        use crate::anneal_hints::{self as h};\n\
        #[cfg_attr(anneal, anneal::spec)]\n\
        pub fn f() {}\n";
    let mut shim_opts = Options {
        hint_marker_paths: vec!["mycrate::anneal_hints::loop_invariant".into()],
        ..Options::default()
    };
    let errs = lower_with(&src(bad_self_alias), &shim_opts).err().unwrap();
    assert!(errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_IMPORT"));
    shim_opts.hint_marker_paths.clear();

    for bad_attr in [
        "#[cfg_attr(anneal, anneal::trait_spec(extra))]\npub trait T {}\n#[cfg_attr(anneal, anneal::spec)]\npub fn f() {}\n",
        "#[cfg_attr(anneal, anneal::law())]\npub fn l() {}\n#[cfg_attr(anneal, anneal::spec)]\npub fn f() {}\n",
    ] {
        assert!(lower(&src(bad_attr)).is_err());
    }

    // 2. Hardened ExpandedHintsTable::parse fails closed on missing schema,
    // unknown keys, duplicate keys, and lo > hi.
    assert!(ExpandedHintsTable::parse(r#"{"entries":[]}"#).is_err());
    assert!(ExpandedHintsTable::parse(r#"{"schema_version":1,"extra":1,"entries":[]}"#).is_err());
    assert!(ExpandedHintsTable::parse(
        r#"{"schema_version":1,"entries":[{"body":"b","call_site":{"file":"f","lo":5,"hi":2,"line":1,"col":1},"hint_invocation_span":{"file":"f","lo":5,"hi":6,"line":1,"col":1},"macro_ordinal":0,"expanded_tokens":"x!(true)"}]}"#
    ).is_err());
    assert!(ExpandedHintsTable::parse(r#"{"schema_version":1,"schema_version":1,"entries":[]}"#)
        .is_err());

    // 3. RPO snapshot ordering (`bb2` dominates `bb1`, alphabetical `a` depends
    // on `z`), bool snapshots/locals + `b1 == b2`, `-128i8`, nested `t.0.1`,
    // `#[anneal::pure]` bool-arg helper under `--target` + `v2-module`, and
    // `old(*destructured)`.
    let rich_src = r#"
#[cfg_attr(anneal, anneal::pure)]
fn ok_pair(flag: bool, v: i32) -> bool {
    flag && v >= -128i32
}

#[cfg_attr(anneal, anneal::spec)]
pub fn target_fn(r_arg: u64) -> u64 {
    let mut x = 1u64;
    let b1 = true;
    let b2 = false;
    let tup = ((10u64, 20u64), 30u64);
    anneal::snapshot!(z = x);
    anneal::snapshot!(a = z + 1);
    anneal::snapshot!(bs = (x > 0));
    anneal::proof_assert!(ok_pair(bs, -128i8) && (b1 == b2) && b1 && bs && tup.0.1 == 20 && old(*r_arg) >= 0);
    anneal::proof_assert!(x <= a);
    x
}

#[cfg_attr(anneal, anneal::spec)]
pub fn unselected_fn() {}
"#;
    let s_z = find_span(rich_src, "anneal::snapshot!(z = x);");
    let s_a = find_span(rich_src, "anneal::snapshot!(a = z + 1);");
    let s_bs = find_span(rich_src, "anneal::snapshot!(bs = (x > 0));");
    let s_pa1 = find_span(
        rich_src,
        "anneal::proof_assert!(ok_pair(bs, -128i8) && (b1 == b2) && b1 && bs && tup.0.1 == 20 && old(*r_arg) >= 0);",
    );
    let s_pa2 = find_span(rich_src, "anneal::proof_assert!(x <= a);");
    let body_lo = rich_src.find("pub fn target_fn").unwrap() as u32;
    let body_hi = rich_src.find("pub fn unselected_fn").unwrap() as u32;

    // CFG: bb0 -> bb2 (snapshots z, a, bs) -> bb1 (proof_asserts) -> ret.
    let rpo_blocks = vec![
        json!({ "statements": [{"kind": "nop"}], "terminator": { "kind": "goto", "block": 2 } }),
        json!({ "statements": [{"kind": "nop"}, {"kind": "nop"}], "terminator": { "kind": "ret" } }),
        json!({ "statements": [{"kind": "nop"}, {"kind": "nop"}, {"kind": "nop"}], "terminator": { "kind": "goto", "block": 1 } }),
    ];
    let bool_ty = json!({ "kind": "bool" });
    let i8_ref = json!({ "kind": "ref", "pointee": u64_ty() });
    let nested_tup = json!({ "kind": "tuple", "fields": [{ "kind": "tuple", "fields": [u64_ty(), u64_ty()] }, u64_ty()] });
    let cap_rich = json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "mycrate",
            "panic_strategy": "unwind",
            "bodies": [{
                "identity": "rust-path-v1::target_fn",
                "is_unsafe": false,
                "is_external": false,
                "arg_count": 1,
                "local_tys": [u64_ty(), json!({"kind": "tuple", "fields": [u64_ty(), i8_ref]}), u64_ty(), bool_ty, bool_ty, nested_tup, i8_ref],
                "blocks": rpo_blocks
            }]
        }
    })
    .to_string();
    let rich_locals = json!([
        { "name": "x", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 0, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "b1", "status": "ok", "local_id": 3, "ty_index": 3, "scope": 0, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "b2", "status": "ok", "local_id": 4, "ty_index": 4, "scope": 0, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "tup", "status": "ok", "local_id": 5, "ty_index": 5, "scope": 0, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "r_arg", "status": "ok", "local_id": 6, "ty_index": 6, "scope": 0, "is_arg": true, "arg_projection": { "param_local": 1, "fields": [1] }, "init_state": "initialized", "uninit_projections": [] }
    ]);
    let mk_entry = |block: usize, stmt: usize, (lo, hi): (u32, u32), p: &str| {
        json!({
            "body": "rust-path-v1::target_fn",
            "block": block,
            "stmt": stmt,
            "call_site": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": p,
            "in_scope_locals": rich_locals
        })
    };
    let hsm_rich = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::target_fn", "file": "src/lib.rs", "lo": body_lo, "hi": body_hi }],
        "entries": [
            mk_entry(2, 0, s_z, "anneal::snapshot"),
            mk_entry(2, 1, s_a, "anneal::snapshot"),
            mk_entry(2, 2, s_bs, "anneal::snapshot"),
            mk_entry(1, 0, s_pa1, "anneal::proof_assert"),
            mk_entry(1, 1, s_pa2, "anneal::proof_assert"),
        ]
    })
    .to_string();
    let opts_rich = Options {
        format: Format::V2Module,
        crate_slug: Some("my_crate".into()),
        claim: Some("target_fn".into()),
        targets: vec!["target_fn".into()],
        capture: Some(parse_capture_json(&cap_rich).unwrap()),
        capture_raw_json: Some(cap_rich.clone()),
        hint_span_map: Some(HintSiteTable::from_json_str(&hsm_rich).unwrap()),
        scope: anneal_spec_lower::Scope::Unit,
        ..Options::default()
    };
    let sources_rich = src(rich_src);
    let out_rich = lower_with(&sources_rich, &opts_rich)
        .unwrap_or_else(|es| panic!("unexpected error: {}", es[0].render(&sources_rich)));
    let h_lean = out_rich.hints_lean.as_ref().unwrap();
    // Clean module import without guillemets; hint-only helper `ok_pair` is
    // emitted locally inside `Hints.lean` while `Spec.lean` stays byte-for-byte
    // invariant under `--hint-span-map`; `z` precedes `a`; ghost params
    // threaded; destructured local_id 6 used; no `= true` on Prop `bs`.
    assert!(h_lean.contains("module\nprelude\n"));
    assert!(h_lean.contains("public import Specs.my_crate.target_fn\n"));
    assert!(h_lean.contains("@[expose] public section\n"));
    assert!(h_lean.contains("namespace Proof.Hints.«my_crate».«target_fn»\n"));
    assert!(h_lean.ends_with("\nend Proof.Hints.«my_crate».«target_fn»\n\nend\n"));
    assert!(h_lean
        .lines()
        .filter(|l| l.starts_with("import ") || l.starts_with("public import "))
        .all(|l| !l.contains('«')));
    assert!(!out_rich.spec_lean.contains("ok_pair"), "{}", out_rich.spec_lean);
    assert!(h_lean.contains("noncomputable def pure_ok_pair"), "{h_lean}");
    assert!(h_lean.contains("Proof.Hints.«my_crate».«target_fn».pure_ok_pair"), "{h_lean}");
    let out_no_hints = lower_with(
        &sources_rich,
        &Options {
            format: Format::V2Module,
            crate_slug: Some("my_crate".into()),
            claim: Some("target_fn".into()),
            targets: vec!["target_fn".into()],
            capture: Some(parse_capture_json(&cap_rich).unwrap()),
            capture_raw_json: Some(cap_rich.clone()),
            hint_span_map: None,
            scope: anneal_spec_lower::Scope::Unit,
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| panic!("hint-free lowering failed: {}", es[0].render(&sources_rich)));
    assert_eq!(out_rich.spec_lean, out_no_hints.spec_lean);
    assert_eq!(out_rich.spec_closure, out_no_hints.spec_closure);
    assert_eq!(out_rich.span_map, out_no_hints.span_map);
    assert!(h_lean.contains("(Int.neg 128)"));
    assert!(h_lean.contains("hintDerefArgVal _body__anneal _q__anneal 6 _pv__anneal"));
    assert!(!h_lean.contains("(_snap_bs = true)"));
    let pos_z = h_lean.find("body0_snap_z_eval").unwrap();
    let pos_a = h_lean.find("body0_snap_a_eval").unwrap();
    assert!(pos_z < pos_a, "snapshot z must precede dependent snapshot a");

    // 4. `no_overflow_add` fails closed and multi-file diagnostic sets file=1.
    let no_ov_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn f(x: u64) {
    anneal::proof_assert!(no_overflow_add(x, 1));
}
"#;
    let ov_sp = find_span(no_ov_src, "anneal::proof_assert!(no_overflow_add(x, 1));");
    let hsm_ov = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::sub::f", "file": "src/sub.rs", "lo": 0, "hi": no_ov_src.len() }],
        "entries": [{
            "body": "rust-path-v1::sub::f",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/sub.rs", "lo": ov_sp.0, "hi": ov_sp.1, "line": 4, "col": 5 },
            "hint_invocation_span": { "file": "src/sub.rs", "lo": ov_sp.0, "hi": ov_sp.1, "line": 4, "col": 5 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": []
        }]
    })
    .to_string();
    let multi_sources = vec![
        Source {
            label: "src/lib.rs".into(),
            text: "mod sub;\n#[cfg_attr(anneal, anneal::spec)]\npub fn root() {}\n".into(),
            module: Vec::new(),
        },
        Source { label: "src/sub.rs".into(), text: no_ov_src.into(), module: vec!["sub".into()] },
    ];
    let errs_ov = lower_with(
        &multi_sources,
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::sub::f")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_ov).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert!(errs_ov.iter().any(|e| e.file == 1 && e.diag.code == "E_ANNEAL_SPEC_UNSUPPORTED_EXPR"));
}

#[test]
fn gate1_r2_hardening_coverage() {
    // 1. Ordinary attributes and `use crate::*;` with `--hint-marker-path`
    //    must not trigger false positives; block/closure shim imports fail.
    let ok_attrs_src = r#"
        #[derive(crate::model::MyTrait)]
        #[cfg_attr(unix, my_crate::feature::attr)]
        pub struct S;

        #[my_attr(foo::spec::Bar)]
        #[my_crate::feature::attr]
        pub fn g() {}

        mod inner {
            use crate::*;
            use crate::{self, S as AliasS};
            pub fn use_s(_: AliasS) {}
        }

        #[cfg_attr(anneal, anneal::spec)]
        pub fn ok(x: u64) -> u64 { x }
    "#;
    let marker_opts =
        Options { hint_marker_paths: vec!["crate::loop_invariant".into()], ..Options::default() };
    let ok_sources = src(ok_attrs_src);
    assert!(
        lower_with(&ok_sources, &marker_opts).is_ok(),
        "unexpected error: {:?}",
        lower_with(&ok_sources, &marker_opts).err().map(|es| es[0].render(&ok_sources))
    );

    let paren_use = r#"
        #[cfg_attr(anneal, anneal::spec)]
        pub fn bad() {
            let _ = ({ use crate::anneal_hints as h; 0 });
        }
    "#;
    let shim_opts = Options {
        hint_marker_paths: vec!["mycrate::anneal_hints::loop_invariant".into()],
        ..Options::default()
    };
    let errs_paren = lower_with(&src(paren_use), &shim_opts).err().unwrap();
    assert!(errs_paren.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_IMPORT"));

    let closure_use = r#"
        #[cfg_attr(anneal, anneal::spec)]
        pub fn bad2() {
            let _c = || { use anneal::*; 0 };
        }
    "#;
    let errs_closure = lower(&src(closure_use)).err().unwrap();
    assert!(errs_closure.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_IMPORT"));

    // 2. Fail-closed `*typo` / `*snap` deref, `.len()` on wrong/unknown locals,
    //    and line-accurate error spans.
    let hint_err_src = "// line 1\n// line 2\n// line 3\n#[cfg_attr(anneal, anneal::spec)]\npub fn check_errs() {\n    let k = 1u64;\n    anneal::snapshot!(s = k);\n    anneal::proof_assert!(*typo == 0);\n    anneal::proof_assert!(*s == 0);\n    anneal::proof_assert!(k.len() == 0);\n    anneal::proof_assert!(missing.len() == 0);\n}\n";
    let cap_err = json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "mycrate",
            "panic_strategy": "unwind",
            "bodies": [{
                "identity": "rust-path-v1::check_errs",
                "is_unsafe": false,
                "is_external": false,
                "arg_count": 1,
                "local_tys": [json!({"kind":"tuple","fields":[]}), json!({"kind":"ref","pointee":{"kind":"slice"}}), u64_ty()],
                "blocks": [{ "statements": [{"kind":"nop"},{"kind":"nop"},{"kind":"nop"},{"kind":"nop"},{"kind":"nop"}], "terminator": { "kind": "ret" } }]
            }]
        }
    }).to_string();
    let locs_err = json!([
        { "name": "xs", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "k", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 0, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
    ]);
    let mk_err_entry = |stmt: usize, pat: &str, macro_path: &str| {
        let sp = find_span(hint_err_src, pat);
        json!({
            "body": "rust-path-v1::check_errs",
            "block": 0,
            "stmt": stmt,
            "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": macro_path,
            "in_scope_locals": locs_err
        })
    };
    let hsm_err = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::check_errs", "file": "src/lib.rs", "lo": hint_err_src.find("pub fn check_errs").unwrap(), "hi": hint_err_src.len() }],
        "entries": [
            mk_err_entry(0, "anneal::snapshot!(s = k);", "anneal::snapshot"),
            mk_err_entry(1, "anneal::proof_assert!(*typo == 0);", "anneal::proof_assert"),
            mk_err_entry(2, "anneal::proof_assert!(*s == 0);", "anneal::proof_assert"),
            mk_err_entry(3, "anneal::proof_assert!(k.len() == 0);", "anneal::proof_assert"),
            mk_err_entry(4, "anneal::proof_assert!(missing.len() == 0);", "anneal::proof_assert"),
        ]
    }).to_string();
    let err_sources = src(hint_err_src);
    let hint_errs = lower_with(
        &err_sources,
        &Options {
            capture: Some(parse_capture_json(&cap_err).unwrap()),
            capture_raw_json: Some(cap_err.clone()),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_err).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    let codes: Vec<_> = hint_errs.iter().map(|e| e.diag.code).collect();
    assert!(codes.contains(&"E_ANNEAL_HINT_UNKNOWN_LOCAL"), "{codes:?}");
    assert!(codes.contains(&"E_ANNEAL_SPEC_TYPE_MISMATCH"), "{codes:?}");
    let unknown_render = hint_errs
        .iter()
        .find(|e| e.diag.code == "E_ANNEAL_HINT_UNKNOWN_LOCAL")
        .unwrap()
        .render(&err_sources);
    assert!(unknown_render.contains(":8:"), "expected line 8 span in:\n{unknown_render}");

    // 3. `let` bool inference + typed `let` validation.
    let let_ok_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn let_hints(x: u64, y: u64) {
    anneal::snapshot!(ok = { let flag = x > 0; flag });
    anneal::proof_assert!(({ let a = x > 0; a }) == ({ let b = y > 0; b }) && ok);
}
"#;
    let hsm_let_ok = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::let_hints", "file": "src/lib.rs", "lo": 0, "hi": let_ok_src.len() }],
        "entries": [
            {
                "body": "rust-path-v1::let_hints",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": find_span(let_ok_src, "anneal::snapshot!(ok = { let flag = x > 0; flag });").0, "hi": find_span(let_ok_src, "anneal::snapshot!(ok = { let flag = x > 0; flag });").1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": find_span(let_ok_src, "anneal::snapshot!(ok = { let flag = x > 0; flag });").0, "hi": find_span(let_ok_src, "anneal::snapshot!(ok = { let flag = x > 0; flag });").1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::snapshot",
                "in_scope_locals": [
                    { "name": "x", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
                    { "name": "y", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
                ]
            },
            {
                "body": "rust-path-v1::let_hints",
                "block": 0,
                "stmt": 1,
                "call_site": { "file": "src/lib.rs", "lo": find_span(let_ok_src, "anneal::proof_assert!(({ let a = x > 0; a }) == ({ let b = y > 0; b }) && ok);").0, "hi": find_span(let_ok_src, "anneal::proof_assert!(({ let a = x > 0; a }) == ({ let b = y > 0; b }) && ok);").1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": find_span(let_ok_src, "anneal::proof_assert!(({ let a = x > 0; a }) == ({ let b = y > 0; b }) && ok);").0, "hi": find_span(let_ok_src, "anneal::proof_assert!(({ let a = x > 0; a }) == ({ let b = y > 0; b }) && ok);").1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": [
                    { "name": "x", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
                    { "name": "y", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
                ]
            }
        ]
    }).to_string();
    let let_ok_sources = src(let_ok_src);
    let out_let_ok = lower_with(
        &let_ok_sources,
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::let_hints")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_let_ok).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| panic!("bool let-block lowering: {}", es[0].render(&let_ok_sources)));
    let h_let = out_let_ok.hints_lean.unwrap();
    assert!(h_let.contains("Option Prop"), "{h_let}");
    assert!(h_let.contains("| .array vs => some (Int.ofNat vs.length)"), "{h_let}");

    let let_bad_src = "#[cfg_attr(anneal, anneal::spec)]\npub fn let_bad() {\n    anneal::proof_assert!({ let k: bool = 5; k });\n}\n";
    let hsm_let_bad = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::let_bad", "file": "src/lib.rs", "lo": 0, "hi": let_bad_src.len() }],
        "entries": [{
            "body": "rust-path-v1::let_bad",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": find_span(let_bad_src, "anneal::proof_assert!({ let k: bool = 5; k });").0, "hi": find_span(let_bad_src, "anneal::proof_assert!({ let k: bool = 5; k });").1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": find_span(let_bad_src, "anneal::proof_assert!({ let k: bool = 5; k });").0, "hi": find_span(let_bad_src, "anneal::proof_assert!({ let k: bool = 5; k });").1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": []
        }]
    }).to_string();
    assert!(lower_with(
        &src(let_bad_src),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::let_bad")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_let_bad).unwrap()),
            ..Options::default()
        },
    )
    .is_err());

    // 4. Ambiguous suffix `macros.rs` vs `util/macros.rs` picks longest match.
    let multi = vec![
        Source { label: "macros.rs".into(), text: "pub fn a() {}\n".into(), module: vec!["macros".into()] },
        Source {
            label: "util/macros.rs".into(),
            text: "#[cfg_attr(anneal, anneal::spec)]\npub fn b(x: u64) {\n    anneal::proof_assert!(x == x);\n}\n".into(),
            module: vec!["util".into(), "macros".into()],
        },
    ];
    let sp_b = find_span(&multi[1].text, "anneal::proof_assert!(x == x);");
    let hsm_multi = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::util::macros::b", "file": "src/util/macros.rs", "lo": 0, "hi": multi[1].text.len() }],
        "entries": [{
            "body": "rust-path-v1::util::macros::b",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/util/macros.rs", "lo": sp_b.0, "hi": sp_b.1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/util/macros.rs", "lo": sp_b.0, "hi": sp_b.1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [{ "name": "x", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }]
        }]
    }).to_string();
    assert!(lower_with(
        &multi,
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::util::macros::b")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_multi).unwrap()),
            ..Options::default()
        },
    )
    .is_ok());

    // 5. Reject duplicate `local.name` and `is_arg` with `param_local == 0`.
    let dup_local_hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [],
        "entries": [{
            "body": "rust-path-v1::f",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": 0, "hi": 1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": 0, "hi": 1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [
                { "name": "x", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
                { "name": "x", "status": "ok", "local_id": 2, "ty_index": 1, "scope": 1, "is_arg": false, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
            ]
        }]
    }).to_string();
    assert!(HintSiteTable::from_json_str(&dup_local_hsm).is_err());

    let zero_param_hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [],
        "entries": [{
            "body": "rust-path-v1::f",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": 0, "hi": 1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": 0, "hi": 1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [
                { "name": "r", "status": "ok", "local_id": 0, "ty_index": 0, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
            ]
        }]
    }).to_string();
    assert!(HintSiteTable::from_json_str(&zero_param_hsm).is_err());

    // 6. Strict `proof_assert!(..., by { ... })` parsing rejects missing `!`
    //    and non-hint statements inside `by { ... }`.
    for bad_ab in [
        "anneal::proof_assert!(true, by { anneal::proof_assert(true); });",
        "anneal::proof_assert!(true, by { true; });",
        "anneal::proof_assert!(true, by { let x = 1; });",
    ] {
        let ab_err = anneal_spec_lower::parse::parse_hint_invocation_slice(
            bad_ab,
            anneal_spec_lower::ast::HintVerb::ProofAssert,
        )
        .unwrap_err();
        assert_eq!(ab_err.code, "E_ANNEAL_INVALID_PROOF_BY_STMT");
    }
}

#[test]
fn gate1_r3_hardening_coverage() {
    // 1. `&Vec<T>`, `old(&[T; N])`, `&str`, and hygienic `_hlet_*` binders.
    let len_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn seq_and_let(v: u64, arr_ref: u64, s: u64, x: u64) {
    anneal::proof_assert!(v.len() == 2 && old(arr_ref.len()) == 4 && s.len() == 3);
    anneal::proof_assert!({ let _hl_int_1 = 0; let Int = 1; x == _hl_int_1 + Int });
}
"#;
    let u8_ty = json!({ "kind": "uint", "bits": 8 });
    let cap_len = json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "mycrate",
            "panic_strategy": "unwind",
            "bodies": [{
                "identity": "rust-path-v1::seq_and_let",
                "is_unsafe": false,
                "is_external": false,
                "arg_count": 4,
                "local_tys": [
                    json!({"kind":"tuple","fields":[]}),
                    json!({"kind":"ref","pointee":{"kind":"vec","elem":u8_ty}}),
                    json!({"kind":"ref","pointee":{"kind":"array","elem":u8_ty,"len":4}}),
                    json!({"kind":"ref","pointee":{"kind":"str"}}),
                    u64_ty(),
                ],
                "blocks": [{ "statements": [{"kind":"nop"},{"kind":"nop"}], "terminator": { "kind": "ret" } }]
            }]
        }
    })
    .to_string();
    let len_locs = json!([
        { "name": "v", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "arr_ref", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "s", "status": "ok", "local_id": 3, "ty_index": 3, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "x", "status": "ok", "local_id": 4, "ty_index": 4, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
    ]);
    let sp_l1 = find_span(
        len_src,
        "anneal::proof_assert!(v.len() == 2 && old(arr_ref.len()) == 4 && s.len() == 3);",
    );
    let sp_l2 = find_span(
        len_src,
        "anneal::proof_assert!({ let _hl_int_1 = 0; let Int = 1; x == _hl_int_1 + Int });",
    );
    let hsm_len = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::seq_and_let", "file": "src/lib.rs", "lo": 0, "hi": len_src.len() }],
        "entries": [
            {
                "body": "rust-path-v1::seq_and_let",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp_l1.0, "hi": sp_l1.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_l1.0, "hi": sp_l1.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": len_locs
            },
            {
                "body": "rust-path-v1::seq_and_let",
                "block": 0,
                "stmt": 1,
                "call_site": { "file": "src/lib.rs", "lo": sp_l2.0, "hi": sp_l2.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_l2.0, "hi": sp_l2.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": len_locs
            }
        ]
    })
    .to_string();
    let len_sources = src(len_src);
    let out_len = lower_with(
        &len_sources,
        &Options {
            capture: Some(parse_capture_json(&cap_len).unwrap()),
            capture_raw_json: Some(cap_len),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_len).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| panic!("r3 seq_and_let: {}", es[0].render(&len_sources)));
    let h_len = out_len.hints_lean.unwrap();
    assert!(h_len.contains("hintLocalDerefVal _body__anneal"), "{h_len}");
    assert!(h_len.contains("hintDerefArgVal _body__anneal _q__anneal 2"), "{h_len}");
    assert!(h_len.contains("hintLocalVal _body__anneal"), "{h_len}");
    assert!(h_len.contains("_hlet_0__hl_int_1"), "{h_len}");
    assert!(h_len.contains("_hlet_1_Int"), "{h_len}");

    // 2. Incompatible MIR shapes (`*k`, `k.0`, `tup.9`) and shadowing fail.
    let bad_mir_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn bad_mir(k: u64, tup: u64) {
    anneal::snapshot!(k = k);
    anneal::proof_assert!(*k == 0);
    anneal::proof_assert!(k.0 == 0);
    anneal::proof_assert!(tup.9 == 0);
}
"#;
    let cap_bad_mir = json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "mycrate",
            "panic_strategy": "unwind",
            "bodies": [{
                "identity": "rust-path-v1::bad_mir",
                "is_unsafe": false,
                "is_external": false,
                "arg_count": 2,
                "local_tys": [json!({"kind":"tuple","fields":[]}), u64_ty(), json!({"kind":"tuple","fields":[u64_ty()]})],
                "blocks": [{ "statements": [{"kind":"nop"},{"kind":"nop"},{"kind":"nop"},{"kind":"nop"}], "terminator": { "kind": "ret" } }]
            }]
        }
    })
    .to_string();
    let bad_mir_locs = json!([
        { "name": "k", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "tup", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
    ]);
    let mk_bad = |stmt: usize, pat: &str, path: &str| {
        let sp = find_span(bad_mir_src, pat);
        json!({
            "body": "rust-path-v1::bad_mir",
            "block": 0,
            "stmt": stmt,
            "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": path,
            "in_scope_locals": bad_mir_locs
        })
    };
    let hsm_bad_mir = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::bad_mir", "file": "src/lib.rs", "lo": 0, "hi": bad_mir_src.len() }],
        "entries": [
            mk_bad(0, "anneal::snapshot!(k = k);", "anneal::snapshot"),
            mk_bad(1, "anneal::proof_assert!(*k == 0);", "anneal::proof_assert"),
            mk_bad(2, "anneal::proof_assert!(k.0 == 0);", "anneal::proof_assert"),
            mk_bad(3, "anneal::proof_assert!(tup.9 == 0);", "anneal::proof_assert"),
        ]
    })
    .to_string();
    let bad_mir_errs = lower_with(
        &src(bad_mir_src),
        &Options {
            capture: Some(parse_capture_json(&cap_bad_mir).unwrap()),
            capture_raw_json: Some(cap_bad_mir),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_bad_mir).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert_eq!(
        bad_mir_errs.iter().filter(|e| e.diag.code == "E_ANNEAL_SPEC_TYPE_MISMATCH").count(),
        3
    );
    assert!(bad_mir_errs.iter().any(|e| e.diag.code == "E_ANNEAL_SPEC_SHADOWING"));

    // 3. 2-segment `--hint-marker-verb mycrate::inv=loop_invariant`: `use` +
    //    `crate::inv!(...)` guards.
    let two_seg_ok = r#"
        mod m { use mycrate::*; pub fn touch() {} }
        #[cfg_attr(anneal, anneal::spec)]
        pub fn ok() {}
    "#;
    let two_seg_opts = Options {
        hint_marker_verbs: vec![(
            "mycrate::inv".into(),
            anneal_spec_lower::ast::HintVerb::LoopInvariant,
        )],
        ..Options::default()
    };
    assert!(lower_with(&src(two_seg_ok), &two_seg_opts).is_ok());

    let two_seg_bad_use =
        "use crate::inv as h;\n#[cfg_attr(anneal, anneal::spec)]\npub fn f() {}\n";
    let errs_use = lower_with(&src(two_seg_bad_use), &two_seg_opts).err().unwrap();
    assert!(errs_use.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_IMPORT"));

    let two_seg_tail =
        "#[cfg_attr(anneal, anneal::spec)]\npub fn f() {\n    crate::inv!(true)\n}\n";
    let hsm_empty = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": two_seg_tail.len() }],
        "entries": []
    })
    .to_string();
    let errs_tail = lower_with(
        &src(two_seg_tail),
        &Options {
            hint_marker_verbs: vec![(
                "mycrate::inv".into(),
                anneal_spec_lower::ast::HintVerb::LoopInvariant,
            )],
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_empty).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert!(errs_tail.iter().any(|e| e.diag.code == "E_ANNEAL_HINT_TAIL_POSITION"));

    // 4. `parse_hint_invocation_slice` rejects bad paths, retired verbs, and
    //    mismatched verbs.
    assert!(anneal_spec_lower::parse::parse_hint_invocation_slice(
        "a + b!(true)",
        anneal_spec_lower::ast::HintVerb::ProofAssert,
    )
    .is_err());
    let ret_err = anneal_spec_lower::parse::parse_hint_invocation_slice(
        "anneal::decreases!(1)",
        anneal_spec_lower::ast::HintVerb::ProofAssert,
    )
    .unwrap_err();
    assert_eq!(ret_err.code, "E_ANNEAL_RETIRED_HINT_MACRO");
    assert!(anneal_spec_lower::parse::parse_hint_invocation_slice(
        "anneal::loop_invariant!(true)",
        anneal_spec_lower::ast::HintVerb::ProofAssert,
    )
    .is_err());
}

#[test]
fn gate1_r4_hardening_coverage() {
    // 1. `"kind": "struct"` capture.json field projection +
    //    `projectMemoryLayoutV2` preamble + `LoopHeadV2` docstring.
    let struct_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn struct_pair(p: u64) {
    anneal::proof_assert!(p.1 == 7);
}
"#;
    let cap_struct = json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "mycrate",
            "panic_strategy": "unwind",
            "bodies": [{
                "identity": "rust-path-v1::struct_pair",
                "is_unsafe": false,
                "is_external": false,
                "arg_count": 1,
                "local_tys": [
                    json!({"kind": "tuple", "fields": []}),
                    json!({
                        "kind": "struct",
                        "layout": { "id": 1, "size": 16, "align_log2": 3, "field_offsets": [0, 8] },
                        "fields": [
                            {"kind": "box", "pointee": u64_ty()},
                            u64_ty()
                        ]
                    })
                ],
                "blocks": [{ "statements": [{"kind": "nop"}], "terminator": { "kind": "ret" } }]
            }]
        }
    })
    .to_string();
    let sp_st = find_span(struct_src, "anneal::proof_assert!(p.1 == 7);");
    let hsm_struct = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::struct_pair", "file": "src/lib.rs", "lo": 0, "hi": struct_src.len() }],
        "entries": [{
            "body": "rust-path-v1::struct_pair",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp_st.0, "hi": sp_st.1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_st.0, "hi": sp_st.1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [
                { "name": "p", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
            ]
        }]
    })
    .to_string();
    let st_sources = src(struct_src);
    let out_st = lower_with(
        &st_sources,
        &Options {
            capture: Some(parse_capture_json(&cap_struct).unwrap()),
            capture_raw_json: Some(cap_struct),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_struct).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| panic!("struct tuple projection failed: {}", es[0].render(&st_sources)));
    let h_st = out_st.hints_lean.unwrap();
    assert!(h_st.contains("projectMemoryLayoutV2"), "{h_st}");
    assert!(h_st.contains("Anneal.LoopInvV2.LoopHeadV2"), "{h_st}");
    assert!(!h_st.contains("Anneal.LoopInvV2.StmtCheckpointV2"), "{h_st}");

    // 2. Shadowing `let` binder over outer slice/ptr local fails closed on
    //    `.len()` and `*deref`.
    let shadow_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn shadow_let(xs: u64, ptr: u64) {
    anneal::proof_assert!({ let xs = 1; xs.len() == 0 });
    anneal::proof_assert!({ let ptr = 1; *ptr == 0 });
}
"#;
    let sp_s1 = find_span(shadow_src, "anneal::proof_assert!({ let xs = 1; xs.len() == 0 });");
    let sp_s2 = find_span(shadow_src, "anneal::proof_assert!({ let ptr = 1; *ptr == 0 });");
    let sh_locs = json!([
        { "name": "xs", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "ptr", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
    ]);
    let hsm_shadow = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::shadow_let", "file": "src/lib.rs", "lo": 0, "hi": shadow_src.len() }],
        "entries": [
            {
                "body": "rust-path-v1::shadow_let",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp_s1.0, "hi": sp_s1.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_s1.0, "hi": sp_s1.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": sh_locs
            },
            {
                "body": "rust-path-v1::shadow_let",
                "block": 0,
                "stmt": 1,
                "call_site": { "file": "src/lib.rs", "lo": sp_s2.0, "hi": sp_s2.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_s2.0, "hi": sp_s2.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": sh_locs
            }
        ]
    })
    .to_string();
    let sh_errs = lower_with(
        &src(shadow_src),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::shadow_let")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_shadow).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert_eq!(sh_errs.iter().filter(|e| e.diag.code == "E_ANNEAL_SPEC_TYPE_MISMATCH").count(), 2);

    // 3. Capture-less `let flag: bool = b; flag` succeeds without capture.json.
    let nocap_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn nocap_bool(b: bool) {
    anneal::proof_assert!({ let flag: bool = b; flag });
}
"#;
    let sp_nc = find_span(nocap_src, "anneal::proof_assert!({ let flag: bool = b; flag });");
    let hsm_nc = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::nocap_bool", "file": "src/lib.rs", "lo": 0, "hi": nocap_src.len() }],
        "entries": [{
            "body": "rust-path-v1::nocap_bool",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp_nc.0, "hi": sp_nc.1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_nc.0, "hi": sp_nc.1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [
                { "name": "b", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
            ]
        }]
    })
    .to_string();
    let nc_sources = src(nocap_src);
    assert!(
        lower_with(
            &nc_sources,
            &Options {
                capture_raw_json: Some(single_block_bool_capture_json("rust-path-v1::nocap_bool")),
                hint_span_map: Some(HintSiteTable::from_json_str(&hsm_nc).unwrap()),
                ..Options::default()
            },
        )
        .is_ok(),
        "capture-less typed bool let failed"
    );

    // 4. Macro ordinal count mismatch emits exactly one diagnostic per key.
    let mac_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn mac_fn() {}
"#;
    let hsm_mac = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [],
        "entries": [{
            "body": "rust-path-v1::mac_fn",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": 0, "hi": 10, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": 0, "hi": 10, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 2,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": []
        }]
    })
    .to_string();
    let exp_mac = json!({
        "schema_version": 1,
        "entries": [
            {
                "body": "rust-path-v1::mac_fn",
                "call_site": { "file": "src/lib.rs", "lo": 0, "hi": 10, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": 0, "hi": 10, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "expanded_tokens": "anneal::proof_assert!(true)"
            },
            {
                "body": "rust-path-v1::mac_fn",
                "call_site": { "file": "src/lib.rs", "lo": 0, "hi": 10, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": 0, "hi": 10, "line": 1, "col": 1 },
                "macro_ordinal": 1,
                "expanded_tokens": "anneal::proof_assert!(true)"
            }
        ]
    })
    .to_string();
    let mac_errs = lower_with(
        &src(mac_src),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::mac_fn")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_mac).unwrap()),
            expanded_specs: Some(ExpandedHintsTable::parse(&exp_mac).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert_eq!(
        mac_errs.iter().filter(|e| e.diag.code == "E_ANNEAL_MACRO_HINT_ORDINAL_MISMATCH").count(),
        1
    );
}

#[test]
fn gate1_r5_hardening_coverage() {
    // 1. Selected `--format v2-module` keeps hints & `#[anneal::pure]` helpers
    //    from unannotated safe callees in `capture.json`, while excluding
    //    unselected `#[anneal::spec]` bodies.
    let sel_src = r#"
#[cfg_attr(anneal, anneal::pure)]
pub fn callee_pure(x: u64) -> u64 {
    x
}

#[cfg_attr(anneal, anneal::pure)]
pub fn other_pure(x: u64) -> u64 {
    x
}

pub fn helper_callee(x: u64) -> u64 {
    anneal::proof_assert!(callee_pure(x) == x);
    x
}

#[cfg_attr(anneal, anneal::spec)]
pub fn entry(x: u64) -> u64 {
    helper_callee(x)
}

#[cfg_attr(anneal, anneal::spec)]
pub fn other(x: u64) -> u64 {
    anneal::proof_assert!(other_pure(x) == x);
    x
}
"#;
    let mk_body = |id: &str| {
        json!({
            "identity": id,
            "is_unsafe": false,
            "is_external": false,
            "arg_count": 1,
            "local_tys": [u64_ty(), u64_ty()],
            "blocks": [{ "statements": [{ "kind": "nop" }], "terminator": { "kind": "ret" } }]
        })
    };
    let cap_sel = json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "mycrate",
            "panic_strategy": "unwind",
            "bodies": [
                mk_body("rust-path-v1::entry"),
                mk_body("rust-path-v1::helper_callee"),
                mk_body("rust-path-v1::other")
            ]
        }
    })
    .to_string();
    let sp_callee = find_span(sel_src, "anneal::proof_assert!(callee_pure(x) == x);");
    let sp_other = find_span(sel_src, "anneal::proof_assert!(other_pure(x) == x);");
    let x_local = json!([{
        "name": "x",
        "status": "ok",
        "local_id": 1,
        "ty_index": 1,
        "scope": 0,
        "is_arg": true,
        "arg_projection": null,
        "init_state": "initialized",
        "uninit_projections": []
    }]);
    let hsm_sel = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [
            { "body": "rust-path-v1::entry", "file": "src/lib.rs", "lo": sel_src.find("pub fn entry(").unwrap(), "hi": sel_src.find("pub fn other(").unwrap() },
            { "body": "rust-path-v1::helper_callee", "file": "src/lib.rs", "lo": sel_src.find("pub fn helper_callee(").unwrap(), "hi": sel_src.find("pub fn entry(").unwrap() },
            { "body": "rust-path-v1::other", "file": "src/lib.rs", "lo": sel_src.find("pub fn other(").unwrap(), "hi": sel_src.len() }
        ],
        "entries": [
            {
                "body": "rust-path-v1::helper_callee",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp_callee.0, "hi": sp_callee.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_callee.0, "hi": sp_callee.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": x_local
            },
            {
                "body": "rust-path-v1::other",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp_other.0, "hi": sp_other.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_other.0, "hi": sp_other.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": x_local
            }
        ]
    })
    .to_string();
    let sel_sources = src(sel_src);
    let out_sel = lower_with(
        &sel_sources,
        &Options {
            targets: vec!["entry".into()],
            claim: Some("entry".into()),
            format: Format::V2Module,
            crate_slug: Some("mycrate".into()),
            capture: Some(parse_capture_json(&cap_sel).unwrap()),
            capture_raw_json: Some(cap_sel),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_sel).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| {
        panic!("selected safe callee hint failed: {}", es[0].render(&sel_sources))
    });
    assert!(!out_sel.spec_lean.contains("callee_pure"), "{}", out_sel.spec_lean);
    assert!(!out_sel.spec_lean.contains("other_pure"), "{}", out_sel.spec_lean);
    let h_sel = out_sel.hints_lean.unwrap();
    assert!(h_sel.contains("rust-path-v1::helper_callee"), "{h_sel}");
    assert!(h_sel.contains("noncomputable def pure_callee_pure"), "{h_sel}");
    assert!(h_sel.contains("Proof.Hints.«mycrate».«entry».pure_callee_pure"), "{h_sel}");
    assert!(!h_sel.contains("rust-path-v1::other"), "{h_sel}");
    assert!(!h_sel.contains("other_pure"), "{h_sel}");

    // 2. `partially_uninit` requires non-empty canonical `.N(.N)*` paths.
    let mk_partial = |projs: Value| {
        json!({
            "schema_version": 2,
            "hint_mode": "compact",
            "captured_body_spans": [],
            "entries": [{
                "body": "rust-path-v1::f",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": 0, "hi": 1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": 0, "hi": 1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": [{
                    "name": "p",
                    "status": "ok",
                    "local_id": 1,
                    "ty_index": 1,
                    "scope": 0,
                    "is_arg": false,
                    "arg_projection": null,
                    "init_state": "partially_uninit",
                    "uninit_projections": projs
                }]
            }]
        })
        .to_string()
    };
    for bad in [json!([]), json!(["0"]), json!([".a"]), json!([".0."]), json!([""])] {
        assert!(
            HintSiteTable::from_json_str(&mk_partial(bad.clone())).is_err(),
            "expected invalid uninit_projections {bad}"
        );
    }
    assert!(HintSiteTable::from_json_str(&mk_partial(json!([".0", ".1.2"]))).is_ok());

    // 3. `HintCheckConfig::resolve_verb` normalizes `crate::` / `r#` and
    //    rejects third-party `other::anneal::*` paths.
    let crate_shim = anneal_spec_lower::parse::HintCheckConfig {
        marker_paths: vec![anneal_spec_lower::parse::HintCheckConfig::split_marker_path(
            "crate::anneal_hints::r#loop_invariant",
        )],
        marker_verbs: vec![("crate::inv".into(), anneal_spec_lower::ast::HintVerb::LoopInvariant)],
    };
    assert_eq!(
        crate_shim.resolve_verb("mycrate::anneal_hints::loop_invariant"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(
        crate_shim.resolve_verb("crate::anneal_hints::r#loop_invariant"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(
        crate_shim.resolve_verb("anneal_hints::loop_invariant"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(
        crate_shim.resolve_verb("super::anneal_hints::loop_invariant"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(
        crate_shim.resolve_verb("mycrate::r#inv"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(crate_shim.resolve_verb("other::anneal::proof_assert"), None);
    assert_eq!(crate_shim.resolve_verb("mycrate::other_mod::loop_invariant"), None);

    let named_shim = anneal_spec_lower::parse::HintCheckConfig {
        marker_paths: vec![anneal_spec_lower::parse::HintCheckConfig::split_marker_path(
            "mycrate::anneal_hints::loop_invariant",
        )],
        marker_verbs: Vec::new(),
    };
    assert_eq!(
        named_shim.resolve_verb("crate::anneal_hints::loop_invariant"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(named_shim.resolve_verb("other_crate::anneal_hints::loop_invariant"), None);

    let default_cfg = anneal_spec_lower::parse::HintCheckConfig::default();
    assert_eq!(
        default_cfg.resolve_verb("::anneal::r#proof_assert"),
        Some(anneal_spec_lower::ast::HintVerb::ProofAssert)
    );
    assert_eq!(default_cfg.resolve_verb("other::anneal::proof_assert"), None);

    // 4. Misplaced attributes on structs/enums/trait methods fail closed with
    //    `E_ANNEAL_IGNORED_ATTRIBUTE`.
    for unlowered_item in [
        "#[cfg_attr(anneal, anneal::invariant(bounds: true))]\npub struct ValidS;",
        "#[cfg_attr(anneal, anneal::model(card = singleton, vacuous_ok = \"unit\"))]\npub struct ValidS2;",
        "#[cfg_attr(anneal, anneal::invariant(u8::MAX > 0))]\npub enum ValidE { A }",
        "#[cfg_attr(anneal, anneal::spec)]\npub trait ValidT {}",
        "#[cfg_attr(anneal, anneal::invariant(law_ok: true))]\npub trait ValidT2 {}",
        "pub trait ValidT3 {\n    #[cfg_attr(anneal, anneal::model(footprint = |self| self))]\n    fn m(&self);\n}",
    ] {
        let full = format!("{unlowered_item}\n#[cfg_attr(anneal, anneal::spec)]\npub fn anchor() {{}}\n");
        let errs = lower(&src(&full)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_ATTRIBUTE"),
            "expected E_ANNEAL_UNSUPPORTED_ATTRIBUTE for:\n{unlowered_item}\ngot: {:?}", errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }

    for bad_item in [
        "#[cfg_attr(anneal, anneal::spec)]\npub struct S;\n",
        "#[cfg_attr(anneal, anneal::pure)]\npub enum E { A }\n",
        "pub trait T {\n    #[cfg_attr(anneal, anneal::invariant(true))]\n    fn m(&self);\n}\n",
        "pub trait T {\n    #[cfg_attr(anneal, anneal::pure)]\n    fn m(&self);\n}\n",
    ] {
        let full = format!("{bad_item}\n#[cfg_attr(anneal, anneal::spec)]\npub fn ok() {{}}\n");
        let errs = lower(&src(&full))
            .err()
            .unwrap_or_else(|| panic!("expected misplaced attribute error for:\n{bad_item}"));
        let codes: Vec<_> = errs.iter().map(|e| e.diag.code).collect();
        assert!(
            codes.contains(&"E_ANNEAL_IGNORED_ATTRIBUTE"),
            "expected E_ANNEAL_IGNORED_ATTRIBUTE for:\n{bad_item}\ngot: {codes:?}"
        );
    }
}

#[test]
fn gate1_r6_hardening_coverage() {
    // 1. Macro-wrapped hints match `hint_invocation_span` for active branches,
    //    while inactive branches fail closed with `E_ANNEAL_IGNORED_HINT`.
    let active_wrap_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn wrapped(x: u64) {
    cfg_if! {
        if #[cfg(unix)] {
            anneal::proof_assert!(x == x);
        }
    }
}
"#;
    let cs_w = find_span(
        active_wrap_src,
        "cfg_if! {\n        if #[cfg(unix)] {\n            anneal::proof_assert!(x == x);\n        }\n    }",
    );
    let inv_w = find_span(active_wrap_src, "anneal::proof_assert!(x == x);");
    let x_loc = json!([{
        "name": "x",
        "status": "ok",
        "local_id": 1,
        "ty_index": 1,
        "scope": 0,
        "is_arg": true,
        "arg_projection": null,
        "init_state": "initialized",
        "uninit_projections": []
    }]);
    let hsm_wrap_ok = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::wrapped", "file": "src/lib.rs", "lo": 0, "hi": active_wrap_src.len() }],
        "entries": [{
            "body": "rust-path-v1::wrapped",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": cs_w.0, "hi": cs_w.1, "line": 4, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": inv_w.0, "hi": inv_w.1, "line": 6, "col": 13 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 2,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": x_loc
        }]
    })
    .to_string();
    let exp_wrap_ok = json!({
        "schema_version": 1,
        "entries": [{
            "body": "rust-path-v1::wrapped",
            "call_site": { "file": "src/lib.rs", "lo": cs_w.0, "hi": cs_w.1, "line": 4, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": inv_w.0, "hi": inv_w.1, "line": 6, "col": 13 },
            "macro_ordinal": 0,
            "expanded_tokens": "anneal::proof_assert!(x == x)"
        }]
    })
    .to_string();
    let wrap_sources = src(active_wrap_src);
    lower_with(
        &wrap_sources,
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::wrapped")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_wrap_ok).unwrap()),
            expanded_specs: Some(ExpandedHintsTable::parse(&exp_wrap_ok).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| {
        panic!("active macro-wrapped hint should lower cleanly: {}", es[0].render(&wrap_sources))
    });

    let inactive_wrap_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn wrapped_branch(x: u64) {
    cfg_if! {
        if #[cfg(unix)] {
            anneal::proof_assert!(x == x);
        } else {
            anneal::proof_assert!(x + 1 == x + 1);
        }
    }
}
"#;
    let cs_ib = find_span(
        inactive_wrap_src,
        "cfg_if! {\n        if #[cfg(unix)] {\n            anneal::proof_assert!(x == x);\n        } else {\n            anneal::proof_assert!(x + 1 == x + 1);\n        }\n    }",
    );
    let inv_ib = find_span(inactive_wrap_src, "anneal::proof_assert!(x == x);");
    let hsm_wrap_inactive = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::wrapped_branch", "file": "src/lib.rs", "lo": 0, "hi": inactive_wrap_src.len() }],
        "entries": [{
            "body": "rust-path-v1::wrapped_branch",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": cs_ib.0, "hi": cs_ib.1, "line": 4, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": inv_ib.0, "hi": inv_ib.1, "line": 6, "col": 13 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 2,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": x_loc
        }]
    })
    .to_string();
    let exp_wrap_inactive = json!({
        "schema_version": 1,
        "entries": [{
            "body": "rust-path-v1::wrapped_branch",
            "call_site": { "file": "src/lib.rs", "lo": cs_ib.0, "hi": cs_ib.1, "line": 4, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": inv_ib.0, "hi": inv_ib.1, "line": 6, "col": 13 },
            "macro_ordinal": 0,
            "expanded_tokens": "anneal::proof_assert!(x == x)"
        }]
    })
    .to_string();
    let inactive_errs = lower_with(
        &src(inactive_wrap_src),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::wrapped_branch")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_wrap_inactive).unwrap()),
            expanded_specs: Some(ExpandedHintsTable::parse(&exp_wrap_inactive).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert!(
        inactive_errs.iter().any(|e| e.diag.code == "E_ANNEAL_IGNORED_HINT"),
        "inactive branch hint must fail closed with E_ANNEAL_IGNORED_HINT"
    );

    // 2. 2-segment custom markers match `self::` / `super::` relative paths
    //    for imports, tail/ignored guards, and anchored lowering.
    let rel_opts = Options {
        hint_marker_verbs: vec![(
            "mycrate::inv".into(),
            anneal_spec_lower::ast::HintVerb::LoopInvariant,
        )],
        ..Options::default()
    };
    let rel_cfg = anneal_spec_lower::parse::HintCheckConfig {
        marker_paths: Vec::new(),
        marker_verbs: rel_opts.hint_marker_verbs.clone(),
    };
    assert_eq!(
        rel_cfg.resolve_verb("super::inv"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(
        rel_cfg.resolve_verb("self::inv"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(
        rel_cfg.resolve_verb("super::super::inv"),
        Some(anneal_spec_lower::ast::HintVerb::LoopInvariant)
    );
    assert_eq!(rel_cfg.resolve_verb("other_crate::inv"), None);

    let rel_use_src =
        "mod sub { use super::inv as h; }\n#[cfg_attr(anneal, anneal::spec)]\npub fn f() {}\n";
    let rel_use_errs = lower_with(&src(rel_use_src), &rel_opts).err().unwrap();
    assert!(rel_use_errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_IMPORT"));

    let rel_tail_src =
        "#[cfg_attr(anneal, anneal::spec)]\npub fn f() {\n    super::inv!(true)\n}\n";
    let hsm_rel_empty = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": rel_tail_src.len() }],
        "entries": []
    })
    .to_string();
    let rel_tail_errs = lower_with(
        &src(rel_tail_src),
        &Options {
            hint_marker_verbs: rel_opts.hint_marker_verbs.clone(),
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_rel_empty).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert!(rel_tail_errs.iter().any(|e| e.diag.code == "E_ANNEAL_HINT_TAIL_POSITION"));
    assert!(rel_tail_errs.iter().any(|e| e.diag.code == "E_ANNEAL_IGNORED_HINT"));

    let rel_ok_src =
        "#[cfg_attr(anneal, anneal::spec)]\npub fn rel_ok(x: u64) {\n    super::inv!(x == x);\n}\n";
    let sp_rel_ok = find_span(rel_ok_src, "super::inv!(x == x);");
    let cap_rel = minimal_capture_json("rust-path-v1::rel_ok", loop_blocks(), 1, 2);
    let hsm_rel_ok = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::rel_ok", "file": "src/lib.rs", "lo": 0, "hi": rel_ok_src.len() }],
        "entries": [{
            "body": "rust-path-v1::rel_ok",
            "block": 2,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp_rel_ok.0, "hi": sp_rel_ok.1, "line": 3, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_rel_ok.0, "hi": sp_rel_ok.1, "line": 3, "col": 5 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "mycrate::inv",
            "in_scope_locals": x_loc
        }]
    })
    .to_string();
    let rel_ok_sources = src(rel_ok_src);
    let out_rel_ok = lower_with(
        &rel_ok_sources,
        &Options {
            hint_marker_verbs: rel_opts.hint_marker_verbs.clone(),
            capture: Some(parse_capture_json(&cap_rel).unwrap()),
            capture_raw_json: Some(cap_rel),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_rel_ok).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| {
        panic!("2-seg super::inv lowering failed: {}", es[0].render(&rel_ok_sources))
    });
    assert!(out_rel_ok.hints_lean.unwrap().contains("loop_invariant"));

    // 3. `anneal::assume!` and unknown `anneal::<name>!` emit ONLY their
    //    specific diagnostic (no spurious `E_ANNEAL_BARE_OR_COMPOUND_CFG`).
    let assume_src =
        "#[cfg_attr(anneal, anneal::spec)]\npub fn f() {\n    anneal::assume!(true);\n}\n";
    let assume_errs = lower(&src(assume_src)).err().unwrap();
    let assume_codes: Vec<_> = assume_errs.iter().map(|e| e.diag.code).collect();
    assert_eq!(assume_codes, vec!["E_ANNEAL_FORBIDDEN_ASSUME_HINT"]);

    let unknown_src =
        "#[cfg_attr(anneal, anneal::spec)]\npub fn f() {\n    anneal::bogus_hint!(true);\n}\n";
    let unknown_errs = lower(&src(unknown_src)).err().unwrap();
    let unknown_codes: Vec<_> = unknown_errs.iter().map(|e| e.diag.code).collect();
    assert_eq!(unknown_codes, vec!["E_ANNEAL_UNKNOWN_HINT_MACRO"]);
}

#[test]
fn gate1_r7_hardening_coverage() {
    // 1. Raw-ident `r#` normalization for hints, `assume!`, and Cargo renames.
    let raw_ok_src = "#[cfg_attr(anneal, anneal::spec)]\npub fn raw_ok(x: u64) {\n    anneal::r#proof_assert!(x == x);\n}\n";
    let sp_raw = find_span(raw_ok_src, "anneal::r#proof_assert!(x == x);");
    let hsm_raw = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::raw_ok", "file": "src/lib.rs", "lo": 0, "hi": raw_ok_src.len() }],
        "entries": [{
            "body": "rust-path-v1::raw_ok",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp_raw.0, "hi": sp_raw.1, "line": 3, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_raw.0, "hi": sp_raw.1, "line": 3, "col": 5 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [{
                "name": "x",
                "status": "ok",
                "local_id": 1,
                "ty_index": 1,
                "scope": 0,
                "is_arg": true,
                "arg_projection": null,
                "init_state": "initialized",
                "uninit_projections": []
            }]
        }]
    })
    .to_string();
    let raw_sources = src(raw_ok_src);
    assert!(
        lower_with(
            &raw_sources,
            &Options {
                capture_raw_json: Some(single_block_capture_json("rust-path-v1::raw_ok")),
                hint_span_map: Some(HintSiteTable::from_json_str(&hsm_raw).unwrap()),
                ..Options::default()
            },
        )
        .is_ok(),
        "anneal::r#proof_assert! should lower cleanly"
    );

    let raw_assume_src =
        "#[cfg_attr(anneal, anneal::spec)]\npub fn f() {\n    anneal::r#assume!(true);\n}\n";
    let raw_assume_codes: Vec<_> =
        lower(&src(raw_assume_src)).err().unwrap().iter().map(|e| e.diag.code).collect();
    assert_eq!(raw_assume_codes, vec!["E_ANNEAL_FORBIDDEN_ASSUME_HINT"]);

    for raw_alias in [
        "#[alias::r#spec]\npub fn bad() {}\n",
        "#[alias::r#invariant(true)]\npub struct Bad;\n",
        "alias::r#external_spec! { fn ext(); }\n",
        "#[r#cfg_attr(all(), alias::spec(ensures(|r| r == 0)))]\npub fn bad() -> u8 { 0 }\n",
        "#[r#cfg_attr(all(), alias::assume_stub(reason = \"bypass\"))]\npub fn bad() {}\n",
        "#[r#cfg_attr(all(), r#cfg_attr(all(), alias::r#spec))]\npub fn bad() {}\n",
        "#[r#cfg_attr(all(), alias::vacuous_ok(reason = \"bypass\"))]\npub fn bad() {}\n",
    ] {
        let full = format!("{raw_alias}\n#[cfg_attr(anneal, anneal::spec)]\npub fn ok() {{}}\n");
        let codes: Vec<_> = lower(&src(&full)).err().unwrap().iter().map(|e| e.diag.code).collect();
        assert!(
            codes.contains(&"E_ANNEAL_UNSUPPORTED_IMPORT"),
            "expected E_ANNEAL_UNSUPPORTED_IMPORT for:\n{raw_alias}\ngot: {codes:?}"
        );
    }

    // 2. Leading-zero numeric field projections fail `HintSiteTable` schema.
    for bad_zero in [json!([".00"]), json!([".01"]), json!([".1.02"])] {
        let hsm_z = json!({
            "schema_version": 2,
            "hint_mode": "compact",
            "captured_body_spans": [],
            "entries": [{
                "body": "rust-path-v1::f",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": 0, "hi": 1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": 0, "hi": 1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": [{
                    "name": "p",
                    "status": "ok",
                    "local_id": 1,
                    "ty_index": 1,
                    "scope": 0,
                    "is_arg": false,
                    "arg_projection": null,
                    "init_state": "partially_uninit",
                    "uninit_projections": bad_zero
                }]
            }]
        })
        .to_string();
        assert!(HintSiteTable::from_json_str(&hsm_z).is_err(), "expected error for {bad_zero}");
    }

    // 3. `find_source_for_file` fails closed on equally-ambiguous short spans.
    let ambig_sources = vec![
        Source { label: "crates/foo/lib.rs".into(), text: String::new(), module: Vec::new() },
        Source { label: "bar/lib.rs".into(), text: String::new(), module: Vec::new() },
    ];
    assert_eq!(anneal_spec_lower::hints::find_source_for_file(&ambig_sources, "lib.rs"), None);
    assert_eq!(
        anneal_spec_lower::hints::find_source_for_file(&ambig_sources, "src/bar/lib.rs"),
        Some(1)
    );

    // 4. Match-arm comma-terminated hints trigger
    //    `E_ANNEAL_HINT_TAIL_POSITION`, while braced statement hints do not.
    let match_tail_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn match_tail(b: bool) {
    match b {
        true => anneal::proof_assert!(b),
        false => anneal::proof_assert!(!b),
    }
}
"#;
    let hsm_mt = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::match_tail", "file": "src/lib.rs", "lo": 0, "hi": match_tail_src.len() }],
        "entries": []
    })
    .to_string();
    let mt_errs = lower_with(
        &src(match_tail_src),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::match_tail")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_mt).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert_eq!(mt_errs.iter().filter(|e| e.diag.code == "E_ANNEAL_HINT_TAIL_POSITION").count(), 2);

    let match_braced_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn match_braced(b: bool) {
    match b {
        true => { anneal::proof_assert!(b); }
        false => {}
    }
}
"#;
    let sp_mb = find_span(match_braced_src, "anneal::proof_assert!(b);");
    let hsm_mb = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::match_braced", "file": "src/lib.rs", "lo": 0, "hi": match_braced_src.len() }],
        "entries": [{
            "body": "rust-path-v1::match_braced",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp_mb.0, "hi": sp_mb.1, "line": 5, "col": 19 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_mb.0, "hi": sp_mb.1, "line": 5, "col": 19 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [{
                "name": "b",
                "status": "ok",
                "local_id": 1,
                "ty_index": 1,
                "scope": 0,
                "is_arg": true,
                "arg_projection": null,
                "init_state": "initialized",
                "uninit_projections": []
            }]
        }]
    })
    .to_string();
    assert!(lower_with(
        &src(match_braced_src),
        &Options {
            capture_raw_json: Some(single_block_bool_capture_json("rust-path-v1::match_braced")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_mb).unwrap()),
            ..Options::default()
        },
    )
    .is_ok());
}

#[test]
fn gate1_r8_hardening_coverage() {
    // 1. `--format v1` emits non-module `Hints.lean`, whereas
    //    `--format v2-module` emits Lean 4 `module`-mode `Hints.lean`.
    let mod_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn f(x: u64) -> u64 {
    anneal::proof_assert!(x == x);
    x
}
"#;
    let sp = find_span(mod_src, "anneal::proof_assert!(x == x);");
    let hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": mod_src.len() }],
        "entries": [{
            "body": "rust-path-v1::f",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 4, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 4, "col": 5 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [{
                "name": "x",
                "status": "ok",
                "local_id": 1,
                "ty_index": 1,
                "scope": 0,
                "is_arg": true,
                "arg_projection": null,
                "init_state": "initialized",
                "uninit_projections": []
            }]
        }]
    })
    .to_string();
    let mod_sources = src(mod_src);
    let cap_mod = single_block_capture_json("rust-path-v1::f");
    let v1_out = lower_with(
        &mod_sources,
        &Options {
            format: Format::V1,
            capture_raw_json: Some(cap_mod.clone()),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| panic!("v1 hints failed: {}", es[0].render(&mod_sources)));
    let h_v1 = v1_out.hints_lean.unwrap();
    assert!(!h_v1.contains("\nmodule\n") && !h_v1.starts_with("module\n"));
    assert!(h_v1.contains("prelude\nimport Trusted.MirSemantics\n"));
    assert!(h_v1.contains("import Spec\n"));
    assert!(h_v1.ends_with("\nend Hints\n"));

    let v2_out = lower_with(
        &mod_sources,
        &Options {
            format: Format::V2Module,
            crate_slug: Some("my_crate".into()),
            claim: Some("f".into()),
            targets: vec!["f".into()],
            capture_raw_json: Some(cap_mod),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| panic!("v2-module hints failed: {}", es[0].render(&mod_sources)));
    assert_eq!(v2_out.hints_path.as_deref(), Some("Proof/Hints/my_crate/f.lean"));
    assert!(v2_out.outputs().iter().any(|(k, _)| *k == "Proof/Hints/my_crate/f.lean"));
    let h_v2 = v2_out.hints_lean.unwrap();
    assert!(h_v2.contains("module\nprelude\npublic import Trusted.MirSemantics\n"));
    assert!(h_v2.contains("public import Anneal.LoopInvV2\n"));
    assert!(h_v2.contains("public import Specs.my_crate.f\n"));
    assert!(h_v2.contains("@[expose] public section\n"));
    assert!(h_v2.contains("namespace Proof.Hints.«my_crate».«f»\n"));
    assert!(h_v2.ends_with("\nend Proof.Hints.«my_crate».«f»\n\nend\n"));

    // 2. CLI rejects `--expanded-specs` without `--hint-span-map` (exit 2).
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let out = Command::new(bin)
        .args(["--expanded-specs", "dummy.json", "--out-dir", "out", "src/lib.rs"])
        .output()
        .expect("run anneal-spec-lower");
    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("--expanded-specs requires --hint-span-map"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn gate1_r10_hardening_coverage() {
    // Bare and qualified type/trait attributes inside `external_spec!` fail
    // closed in both `lower()` and `parse::check_external_syntax()`.
    for misplaced in [
        "#[invariant(true)]",
        "#[anneal::invariant(true)]",
        "#[model]",
        "#[anneal::model(card = singleton)]",
    ] {
        let ext_body = format!("{misplaced}\n#[spec]\nfn target(x: u64) -> u64;");
        let stream: proc_macro2::TokenStream = ext_body.parse().unwrap();
        let syntax_err = anneal_spec_lower::parse::check_external_syntax(stream)
            .expect_err(&format!("check_external_syntax must reject {misplaced}"));
        assert_eq!(syntax_err.code, "E_ANNEAL_IGNORED_ATTRIBUTE");

        let full_src = format!("anneal::external_spec! {{\n    {ext_body}\n}}\n");
        let lower_errs =
            lower(&src(&full_src)).err().unwrap_or_else(|| panic!("lower must reject {misplaced}"));
        assert!(
            lower_errs.iter().any(|e| e.diag.code == "E_ANNEAL_IGNORED_ATTRIBUTE"),
            "expected E_ANNEAL_IGNORED_ATTRIBUTE for {misplaced}"
        );
    }
    for retired in [
        "#[trait_spec]",
        "#[anneal::trait_spec]",
        "#[law(true)]",
        "#[lender_footprint(|self| self)]",
        "#[vacuous_ok(reason = \"r\")]",
        "#[feature(foo)]",
    ] {
        let ext_body = format!("{retired}\n#[spec]\nfn target(x: u64) -> u64;");
        let stream: proc_macro2::TokenStream = ext_body.parse().unwrap();
        let syntax_err = anneal_spec_lower::parse::check_external_syntax(stream)
            .expect_err(&format!("check_external_syntax must reject retired {retired}"));
        assert_eq!(syntax_err.code, "E_ANNEAL_RETIRED_ATTRIBUTE");
    }
}

#[test]
fn surface_simplification_1111_acceptance_tests() {
    // 1. All 5 retired attributes emit `E_ANNEAL_RETIRED_ATTRIBUTE` with
    //    exact migration help (including under `#[cfg_attr(anneal, ...)]`).
    for (attr, needle) in [
        ("#[cfg_attr(anneal, anneal::trait_spec)]\npub trait T {}", "invariant"),
        ("#[cfg_attr(anneal, anneal::law(a: true))]\npub trait T {}", "invariant(name: Expr)"),
        (
            "pub trait T { #[cfg_attr(anneal, anneal::lender_footprint(|self| self))] fn m(&self); }",
            "model(footprint = |self| E)",
        ),
        (
            "#[cfg_attr(anneal, anneal::vacuous_ok(reason = \"r\"))]\n#[cfg_attr(anneal, anneal::spec)]\npub fn f() {}",
            "vacuous_ok = \"...\"",
        ),
        (
            "#[cfg_attr(anneal, anneal::feature(foo))]\n#[cfg_attr(anneal, anneal::spec)]\npub fn f() {}",
            "-Z",
        ),
    ] {
        let full = format!("{attr}\n#[cfg_attr(anneal, anneal::spec)]\npub fn anchor() {{}}\n");
        let errs = lower(&src(&full)).err().unwrap_or_else(|| panic!("expected error for:\n{attr}"));
        let d = errs.iter().find(|e| e.diag.code == "E_ANNEAL_RETIRED_ATTRIBUTE").unwrap_or_else(
            || panic!("missing E_ANNEAL_RETIRED_ATTRIBUTE for:\n{attr}\ngot: {:?}", errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()),
        );
        let rendered = d.render(&src(&full));
        assert!(rendered.contains(needle), "missing {needle:?} in:\n{rendered}");
    }

    // 2. Both retired hint macros emit `E_ANNEAL_RETIRED_HINT_MACRO`.
    for retired_hint in [
        "#[cfg_attr(anneal, anneal::spec)]\npub fn f() { anneal::decreases!(1); }",
        "#[cfg_attr(anneal, anneal::spec)]\npub fn f() { anneal::assert_by!(true, { anneal::proof_assert!(true); }); }",
    ] {
        let errs = lower(&src(retired_hint)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_RETIRED_HINT_MACRO"),
            "expected E_ANNEAL_RETIRED_HINT_MACRO for:\n{retired_hint}"
        );
    }

    // 3. `loop_invariant!` unified `decreases: R` parsing: valid forms and
    //    fail-closed on `()`, `(a,)`, `(a, b,)`, `P + lean:`, unparen tuple.
    for ok_inv in [
        "anneal::loop_invariant!(i <= n);",
        "anneal::loop_invariant!(i <= n, decreases: n - i);",
        "anneal::loop_invariant!(decreases: (a, b));",
        "anneal::loop_invariant!(decreases: (a + b) - i);",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => True\", decreases: (a, b));",
        "anneal::loop_invariant!(lean: \"fun l _ _ => l.length > 0 ∧ True\");",
        "anneal::loop_invariant!(decreases > 0);",
    ] {
        anneal_spec_lower::parse::parse_hint_invocation_slice(
            ok_inv,
            anneal_spec_lower::ast::HintVerb::LoopInvariant,
        )
        .unwrap_or_else(|d| panic!("expected ok for `{ok_inv}`, got {}: {}", d.code, d.message));
    }
    for bad_lean in [
        "anneal::loop_invariant!(lean: \"fun _ _ _ => True) axiom bad : False (\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => True]\");",
        "anneal::loop_invariant!(lean: \"(fun _ _ _ => True\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => True -- comment\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => /- block -/ True\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => -/ True\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => #eval 1\");",
        "anneal::loop_invariant!(lean: \"@[simp] fun _ _ _ => True\");",
        "anneal::loop_invariant!(lean: \"axiom bad : False\");",
        "anneal::loop_invariant!(lean: \"end Hints\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => sorry\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => sorryAx _ false\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => native_decide\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => \\\"unclosed\");",
        "anneal::loop_invariant!(lean: \"'\\\"' ) axiom bad : False (\");",
        "anneal::loop_invariant!(lean: \"«\\\"» ) axiom bad : False (\");",
        "anneal::loop_invariant!(lean: \"s!\\\"{(sorry : Nat)}\\\"\");",
        "anneal::loop_invariant!(lean: \"fun _ _ _ => by exact True.intro\");",
        "anneal::loop_invariant!(lean: \"run_cmd pure ()\");",
        "anneal::loop_invariant!(lean: \"run_tac pure ()\");",
        "anneal::loop_invariant!(lean: \"run_elab pure ()\");",
        "anneal::loop_invariant!(lean: \"elab_rules : term => pure ()\");",
        "anneal::loop_invariant!(lean: \"notation x => x\");",
        "anneal::loop_invariant!(lean: \"infix + => Nat.add\");",
        "anneal::loop_invariant!(lean: \"initialize pure ()\");",
    ] {
        let err = anneal_spec_lower::parse::parse_hint_invocation_slice(
            bad_lean,
            anneal_spec_lower::ast::HintVerb::LoopInvariant,
        )
        .expect_err(&format!("expected syntax error for `{bad_lean}`"));
        assert_eq!(err.code, "E_ANNEAL_SPEC_SYNTAX", "for `{bad_lean}`: {}", err.message);
    }
    for (bad_inv, want_code) in [
        ("anneal::loop_invariant!(decreases: ());", "E_ANNEAL_SPEC_SYNTAX"),
        ("anneal::loop_invariant!(decreases: (a,));", "E_ANNEAL_SPEC_SYNTAX"),
        ("anneal::loop_invariant!(decreases: (a, b,));", "E_ANNEAL_SPEC_SYNTAX"),
        ("anneal::loop_invariant!(decreases: (, a));", "E_ANNEAL_SPEC_SYNTAX"),
        ("anneal::loop_invariant!(i <= n, decreases: a, b);", "E_ANNEAL_SPEC_SYNTAX"),
        ("anneal::loop_invariant!(decreases: a, b);", "E_ANNEAL_SPEC_SYNTAX"),
        (
            "anneal::loop_invariant!(i <= n, lean: \"fun _ _ _ => True\");",
            "E_ANNEAL_LOOP_INV_BOTH_RUST_AND_LEAN",
        ),
        (
            "anneal::loop_invariant!(lean: \"fun _ _ _ => True\", i <= n);",
            "E_ANNEAL_LOOP_INV_BOTH_RUST_AND_LEAN",
        ),
        ("anneal::loop_invariant!(decreases: a, decreases: b);", "E_ANNEAL_DUPLICATE_DECREASES"),
    ] {
        let err = anneal_spec_lower::parse::parse_hint_invocation_slice(
            bad_inv,
            anneal_spec_lower::ast::HintVerb::LoopInvariant,
        )
        .unwrap_err();
        assert_eq!(err.code, want_code, "for `{bad_inv}`: {}", err.message);
    }

    // 4. `proof_assert!` unified `by { ... }` / `lean: "..."` + depth-1 cap +
    //    conflicting methods + loop_invariant! inside `by { ... }`.
    for ok_pa in [
        "anneal::proof_assert!(x == x);",
        "anneal::proof_assert!(x == x, lean: \"omega\");",
        "anneal::proof_assert!(x == x, by { anneal::snapshot!(s = x); anneal::proof_assert!(s == x); anneal::proof_assert!(s == x, lean: \"rfl\"); });",
    ] {
        anneal_spec_lower::parse::parse_hint_invocation_slice(
            ok_pa,
            anneal_spec_lower::ast::HintVerb::ProofAssert,
        )
        .unwrap_or_else(|d| panic!("expected ok for `{ok_pa}`, got {}: {}", d.code, d.message));
    }
    for (bad_pa, want_code) in [
        (
            "anneal::proof_assert!(true, by { anneal::proof_assert!(true, by {}); });",
            "E_ANNEAL_NESTED_PROOF_BY",
        ),
        (
            "anneal::proof_assert!(true, by { anneal::loop_invariant!(true); });",
            "E_ANNEAL_INVARIANT_OUTSIDE_LOOP",
        ),
        (
            "anneal::proof_assert!(true, by { anneal::proof_assert!(true); }, lean: \"rfl\");",
            "E_ANNEAL_CONFLICTING_PROOF_METHOD",
        ),
        (
            "anneal::proof_assert!(true, lean: \"rfl\", by { anneal::proof_assert!(true); });",
            "E_ANNEAL_CONFLICTING_PROOF_METHOD",
        ),
        ("anneal::proof_assert!(true, by { let y = 1; });", "E_ANNEAL_INVALID_PROOF_BY_STMT"),
        (
            "anneal::proof_assert!(true, by { anneal::decreases!(1); });",
            "E_ANNEAL_RETIRED_HINT_MACRO",
        ),
    ] {
        let err = anneal_spec_lower::parse::parse_hint_invocation_slice(
            bad_pa,
            anneal_spec_lower::ast::HintVerb::ProofAssert,
        )
        .unwrap_err();
        assert_eq!(err.code, want_code, "for `{bad_pa}`: {}", err.message);
    }

    // 5. Block-local `snapshot!` inside `proof_assert!(P, by { ... })`:
    //    - does NOT escape to downstream hints (`E_ANNEAL_HINT_UNKNOWN_LOCAL`),
    //    - rejects shadowing an outer snapshot (`E_ANNEAL_SNAPSHOT_REASSIGN`).
    let scope_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn scoped(x: u64) {
    anneal::snapshot!(outer = x);
    anneal::proof_assert!(x == x, by {
        anneal::snapshot!(inner = x);
        anneal::proof_assert!(inner == outer);
    });
    anneal::proof_assert!(inner == x);
}
"#;
    let sp_outer = find_span(scope_src, "anneal::snapshot!(outer = x);");
    let sp_by = find_span(
        scope_src,
        "anneal::proof_assert!(x == x, by {\n        anneal::snapshot!(inner = x);\n        anneal::proof_assert!(inner == outer);\n    });",
    );
    let sp_after = find_span(scope_src, "anneal::proof_assert!(inner == x);");
    let locals = json!([
        { "name": "x", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
    ]);
    let mk = |stmt: usize, sp: (u32, u32), p: &str| {
        json!({
            "body": "rust-path-v1::scoped",
            "block": 0,
            "stmt": stmt,
            "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": p,
            "in_scope_locals": locals
        })
    };
    let hsm_escape = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::scoped", "file": "src/lib.rs", "lo": 0, "hi": scope_src.len() }],
        "entries": [
            mk(0, sp_outer, "anneal::snapshot"),
            mk(1, sp_by, "anneal::proof_assert"),
            mk(2, sp_after, "anneal::proof_assert"),
        ]
    })
    .to_string();
    let errs_escape = lower_with(
        &src(scope_src),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::scoped")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_escape).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    let escape_codes: Vec<_> = errs_escape.iter().map(|e| e.diag.code).collect();
    assert!(
        escape_codes.contains(&"E_ANNEAL_HINT_UNKNOWN_LOCAL"),
        "block-local snapshot must not escape `by`: {escape_codes:?}"
    );
    assert!(
        !escape_codes.contains(&"E_ANNEAL_IGNORED_HINT"),
        "inner hints in `by` must not trigger false E_ANNEAL_IGNORED_HINT: {escape_codes:?}"
    );

    let shadow_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn shadowed(x: u64) {
    anneal::snapshot!(outer = x);
    anneal::proof_assert!(x == x, by {
        anneal::snapshot!(outer = x);
        anneal::proof_assert!(outer == x);
    });
}
"#;
    let sp_s0 = find_span(shadow_src, "anneal::snapshot!(outer = x);");
    let sp_s1 = find_span(
        shadow_src,
        "anneal::proof_assert!(x == x, by {\n        anneal::snapshot!(outer = x);\n        anneal::proof_assert!(outer == x);\n    });",
    );
    let hsm_shadow = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::shadowed", "file": "src/lib.rs", "lo": 0, "hi": shadow_src.len() }],
        "entries": [
            {
                "body": "rust-path-v1::shadowed",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp_s0.0, "hi": sp_s0.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_s0.0, "hi": sp_s0.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::snapshot",
                "in_scope_locals": locals
            },
            {
                "body": "rust-path-v1::shadowed",
                "block": 0,
                "stmt": 1,
                "call_site": { "file": "src/lib.rs", "lo": sp_s1.0, "hi": sp_s1.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_s1.0, "hi": sp_s1.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": locals
            }
        ]
    })
    .to_string();
    let errs_shadow = lower_with(
        &src(shadow_src),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::shadowed")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_shadow).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert!(errs_shadow.iter().any(|e| e.diag.code == "E_ANNEAL_SNAPSHOT_REASSIGN"));

    // 6. Pruned dead Profile-v1 placeholder clauses now route to
    //    `E_ANNEAL_UNKNOWN_CLAUSE`, while `modifies` / `ensures_unwind` /
    //    `after_expiry` remain `E_ANNEAL_UNSUPPORTED_CLAUSE`.
    for dead in [
        "cases(true)",
        "ensures_err(true)",
        "unwinds_if(true)",
        "decreases(x)",
        "witness(x)",
        "must_reject",
    ] {
        let s = format!("#[cfg_attr(anneal, anneal::spec({dead}))]\npub fn f(x: u8) {{}}\n");
        let errs = lower(&src(&s)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNKNOWN_CLAUSE"),
            "expected E_ANNEAL_UNKNOWN_CLAUSE for `{dead}`"
        );
    }
    for kept in ["modifies(x)", "ensures_unwind(true)", "after_expiry(true)"] {
        let s = format!("#[cfg_attr(anneal, anneal::spec({kept}))]\npub fn f(x: u8) {{}}\n");
        let errs = lower(&src(&s)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_CLAUSE"),
            "expected E_ANNEAL_UNSUPPORTED_CLAUSE for `{kept}`"
        );
    }

    // 7. In-body hint `.abs_diff(b)` lowers cleanly, while free-fn
    //    `abs_diff(a, b)` fails closed with `E_ANNEAL_USE_METHOD_SYNTAX`.
    let ad_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn diff_hint(a: u64, b: u64) {
    anneal::proof_assert!(a.abs_diff(b) >= 0);
}
"#;
    let sp_ad = find_span(ad_src, "anneal::proof_assert!(a.abs_diff(b) >= 0);");
    let ad_locals = json!([
        { "name": "a", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] },
        { "name": "b", "status": "ok", "local_id": 2, "ty_index": 2, "scope": 0, "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": [] }
    ]);
    let hsm_ad = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::diff_hint", "file": "src/lib.rs", "lo": 0, "hi": ad_src.len() }],
        "entries": [{
            "body": "rust-path-v1::diff_hint",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp_ad.0, "hi": sp_ad.1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_ad.0, "hi": sp_ad.1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": ad_locals
        }]
    })
    .to_string();
    let ad_sources = src(ad_src);
    let out_ad = lower_with(
        &ad_sources,
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::diff_hint")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_ad).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| panic!("unexpected error: {}", es[0].render(&ad_sources)));
    assert!(out_ad.hints_lean.as_deref().unwrap().contains("Int.natAbs"));

    let bad_ad_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn diff_hint_bad(a: u64, b: u64) {
    anneal::proof_assert!(abs_diff(a, b) >= 0);
}
"#;
    let sp_bad_ad = find_span(bad_ad_src, "anneal::proof_assert!(abs_diff(a, b) >= 0);");
    let hsm_bad_ad = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::diff_hint_bad", "file": "src/lib.rs", "lo": 0, "hi": bad_ad_src.len() }],
        "entries": [{
            "body": "rust-path-v1::diff_hint_bad",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp_bad_ad.0, "hi": sp_bad_ad.1, "line": 1, "col": 1 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_bad_ad.0, "hi": sp_bad_ad.1, "line": 1, "col": 1 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": ad_locals
        }]
    })
    .to_string();
    let errs_bad_ad = lower_with(
        &src(bad_ad_src),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::diff_hint_bad")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_bad_ad).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .unwrap();
    assert!(errs_bad_ad.iter().any(|e| e.diag.code == "E_ANNEAL_USE_METHOD_SYNTAX"));

    // 8. Gate-1 regression checks:
    //    - non-empty `#[anneal::spec(...)]` on traits and trait methods fail
    //      closed with `E_ANNEAL_IGNORED_ATTRIBUTE`,
    //    - `decreases == 0`, `decreases ==> true`, `decreases:*p`,
    //      `decreases:-x`, and `#[anneal::invariant(bounds:!self.empty)]`
    //      parse,
    //    - malformed `model(ty == Foo)` / `model(ty => Foo)` / duplicate
    //      `card = ...` fail closed,
    //    - `wrapping_add` / `a.wrapping_add(b)` / `no_overflow_neg` /
    //      `a.no_overflow_add(b)` in hints emit
    //      `E_ANNEAL_SPEC_UNSUPPORTED_EXPR`,
    //    - control characters in `mir_span_map.json` `body` fail closed.
    for silent_drop in [
        "#[cfg_attr(anneal, anneal::spec(ensures(true)))]\npub trait T {}\n",
        "pub trait T {\n    #[cfg_attr(anneal, anneal::spec(requires(true)))]\n    fn m(&self) {}\n}\n",
    ] {
        let full = format!("{silent_drop}\n#[cfg_attr(anneal, anneal::spec)]\npub fn ok() {{}}\n");
        let errs = lower(&src(&full)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_IGNORED_ATTRIBUTE"),
            "expected E_ANNEAL_IGNORED_ATTRIBUTE for:\n{silent_drop}"
        );
    }
    for ok_spacing in [
        "anneal::loop_invariant!(decreases == 0);",
        "anneal::loop_invariant!(decreases ==> true);",
        "anneal::loop_invariant!(decreases:*p);",
        "anneal::loop_invariant!(decreases:-x);",
    ] {
        anneal_spec_lower::parse::parse_hint_invocation_slice(
            ok_spacing,
            anneal_spec_lower::ast::HintVerb::LoopInvariant,
        )
        .unwrap_or_else(|d| {
            panic!("expected ok for `{ok_spacing}`, got {}: {}", d.code, d.message)
        });
    }
    let tight_inv = "#[cfg_attr(anneal, anneal::invariant(bounds:!self.empty))]\npub struct S { empty: bool }\n#[cfg_attr(anneal, anneal::spec)]\npub fn ok() {}\n";
    let tight_errs = lower(&src(tight_inv)).err().unwrap();
    // Syntax parses cleanly (no E_ANNEAL_SPEC_SYNTAX), then fails closed with
    // E_ANNEAL_UNSUPPORTED_ATTRIBUTE.
    assert!(
        tight_errs.iter().all(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_ATTRIBUTE"),
        "expected E_ANNEAL_UNSUPPORTED_ATTRIBUTE only, got: {:?}",
        tight_errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
    );

    for (bad_model, want_code) in [
        ("#[cfg_attr(anneal, anneal::model(ty == Foo))]\npub struct S;", "E_ANNEAL_SPEC_SYNTAX"),
        ("#[cfg_attr(anneal, anneal::model(ty => Foo))]\npub struct S;", "E_ANNEAL_SPEC_SYNTAX"),
        (
            "#[cfg_attr(anneal, anneal::model(card = singleton, card = empty))]\npub struct S;",
            "E_ANNEAL_DUPLICATE_CLAUSE",
        ),
    ] {
        let full = format!("{bad_model}\n#[cfg_attr(anneal, anneal::spec)]\npub fn ok() {{}}\n");
        let errs = lower(&src(&full)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == want_code),
            "expected {want_code} for `{bad_model}`"
        );
    }

    for hint_expr in [
        "wrapping_add(a, b) >= 0",
        "a.wrapping_add(b) >= 0",
        "no_overflow_neg(a)",
        "a.no_overflow_add(b)",
    ] {
        let h_src = format!(
            "#[cfg_attr(anneal, anneal::spec)]\npub fn h(a: u64, b: u64) {{\n    anneal::proof_assert!({hint_expr});\n}}\n"
        );
        let sp_h = find_span(&h_src, &format!("anneal::proof_assert!({hint_expr});"));
        let hsm_h = json!({
            "schema_version": 2,
            "hint_mode": "compact",
            "captured_body_spans": [{ "body": "rust-path-v1::h", "file": "src/lib.rs", "lo": 0, "hi": h_src.len() }],
            "entries": [{
                "body": "rust-path-v1::h",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp_h.0, "hi": sp_h.1, "line": 1, "col": 1 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_h.0, "hi": sp_h.1, "line": 1, "col": 1 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": ad_locals
            }]
        })
        .to_string();
        let errs_h = lower_with(
            &src(&h_src),
            &Options {
                capture_raw_json: Some(single_block_capture_json("rust-path-v1::h")),
                hint_span_map: Some(HintSiteTable::from_json_str(&hsm_h).unwrap()),
                ..Options::default()
            },
        )
        .err()
        .unwrap();
        assert!(
            errs_h.iter().any(|e| e.diag.code == "E_ANNEAL_SPEC_UNSUPPORTED_EXPR"),
            "expected E_ANNEAL_SPEC_UNSUPPORTED_EXPR for `{hint_expr}`, got {:?}",
            errs_h.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }

    let ctrl_hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::a\nb", "file": "src/lib.rs", "lo": 0, "hi": 1 }],
        "entries": []
    })
    .to_string();
    assert!(HintSiteTable::from_json_str(&ctrl_hsm).is_err());
}

#[test]
fn retired_positive_effect_defaults_fail_closed() {
    for kw in ["total", "terminates", "no_panic", "no_unwind", "no_abort"] {
        for form in [
            format!("#[cfg_attr(anneal, anneal::spec({kw}))]\npub fn f() {{}}\n"),
            format!(
                "#[cfg_attr(anneal, anneal::spec({kw}, ensures(|_| true)))]\npub fn f() {{}}\n"
            ),
            format!("#[cfg_attr(anneal, anneal::spec({kw}(1)))]\npub fn f() {{}}\n"),
        ] {
            let sources = src(&form);
            let errs = lower(&sources).err().unwrap_or_else(|| {
                panic!("expected E_ANNEAL_REDUNDANT_EFFECT_DEFAULT for `{form}`")
            });
            assert!(
                errs.iter().any(|e| {
                    e.diag.code == "E_ANNEAL_REDUNDANT_EFFECT_DEFAULT"
                        && e.diag.message.contains(&format!("`{kw}` is redundant"))
                        && e.diag
                            .help
                            .as_deref()
                            .is_some_and(|h| h.contains("bare `#[anneal::spec]`"))
                }),
                "unexpected diagnostics for `{form}`: {:?}",
                errs.iter()
                    .map(|e| (e.diag.code, &e.diag.message, &e.diag.help))
                    .collect::<Vec<_>>()
            );
        }
    }
    // Bare `#[anneal::spec]` remains the canonical total, panic-free default.
    let ok_sources = src("#[cfg_attr(anneal, anneal::spec)]\npub fn f() {}\n");
    let ok = lower(&ok_sources)
        .unwrap_or_else(|es| panic!("unexpected error: {}", es[0].render(&ok_sources)));
    assert!(ok
        .spec_lean
        .contains("effects := { terminates := true, noUnwind := true, noAbort := true }"));
}

#[test]
fn gate1_r2_subhint_semicolon_model_and_index_edges() {
    let locs = json!([{
        "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0,
        "is_arg": true, "arg_projection": null, "init_state": "initialized",
        "uninit_projections": []
    }]);

    // 1. Sub-hints inside `proof_assert!(..., by { ... })` must be
    //    `;`-terminated when lowered via `--hint-span-map`.
    for (bad_by, needle) in [
        (
            "#[cfg_attr(anneal, anneal::spec)]\npub fn f(n: u64) {\n    anneal::proof_assert!(n == n, by {\n        anneal::proof_assert!(n == n)\n    });\n}\n",
            "anneal::proof_assert!(n == n, by {\n        anneal::proof_assert!(n == n)\n    });",
        ),
        (
            "#[cfg_attr(anneal, anneal::spec)]\npub fn f(n: u64) {\n    anneal::proof_assert!(n == n, by {\n        anneal::snapshot!(n0 = n)\n        anneal::proof_assert!(n0 == n);\n    });\n}\n",
            "anneal::proof_assert!(n == n, by {\n        anneal::snapshot!(n0 = n)\n        anneal::proof_assert!(n0 == n);\n    });",
        ),
    ] {
        let sp = find_span(bad_by, needle);
        let hsm = json!({
            "schema_version": 2,
            "hint_mode": "compact",
            "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": bad_by.len() }],
            "entries": [{
                "body": "rust-path-v1::f", "block": 0, "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 3, "col": 5 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 3, "col": 5 },
                "macro_ordinal": 0, "macro_def_site": null, "expansion_depth": 1,
                "macro_path": "anneal::proof_assert", "in_scope_locals": locs
            }]
        })
        .to_string();
        let errs = lower_with(
            &src(bad_by),
            &Options {
                capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
                hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
                ..Options::default()
            },
        )
        .err()
        .expect("missing sub-hint semicolon must fail");
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_HINT_TAIL_POSITION"),
            "expected E_ANNEAL_HINT_TAIL_POSITION for `{bad_by}`, got {:?}",
            errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }

    // 2. Scalar `e@` lowers cleanly in `snapshot!` and `proof_assert!`, while
    //    `e[i]` fails closed with `E_ANNEAL_SPEC_UNSUPPORTED_EXPR` in both
    //    integer and boolean positions.
    let model_src = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn model_hint(n: u64) -> u64 {
    anneal::snapshot!(n0 = n@);
    anneal::proof_assert!(n0 == n@);
    n
}
"#;
    let sp_snap = find_span(model_src, "anneal::snapshot!(n0 = n@);");
    let sp_pa = find_span(model_src, "anneal::proof_assert!(n0 == n@);");
    let cap_m = json!({
        "program": {
            "mir_profile_version": 2,
            "scope": "unit",
            "crate_name": "mycrate",
            "panic_strategy": "unwind",
            "bodies": [{
                "identity": "rust-path-v1::model_hint",
                "is_unsafe": false,
                "is_external": false,
                "arg_count": 1,
                "local_tys": [u64_ty(), u64_ty()],
                "blocks": [{
                    "statements": [{"kind": "nop"}, {"kind": "nop"}],
                    "terminator": {"kind": "ret"}
                }]
            }]
        }
    })
    .to_string();
    let hsm_m = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::model_hint", "file": "src/lib.rs", "lo": 0, "hi": model_src.len() }],
        "entries": [
            {
                "body": "rust-path-v1::model_hint", "block": 0, "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp_snap.0, "hi": sp_snap.1, "line": 4, "col": 5 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_snap.0, "hi": sp_snap.1, "line": 4, "col": 5 },
                "macro_ordinal": 0, "macro_def_site": null, "expansion_depth": 1,
                "macro_path": "anneal::snapshot", "in_scope_locals": locs
            },
            {
                "body": "rust-path-v1::model_hint", "block": 0, "stmt": 1,
                "call_site": { "file": "src/lib.rs", "lo": sp_pa.0, "hi": sp_pa.1, "line": 5, "col": 5 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp_pa.0, "hi": sp_pa.1, "line": 5, "col": 5 },
                "macro_ordinal": 0, "macro_def_site": null, "expansion_depth": 1,
                "macro_path": "anneal::proof_assert", "in_scope_locals": locs
            }
        ]
    })
    .to_string();
    let m_sources = src(model_src);
    let m_out = lower_with(
        &m_sources,
        &Options {
            capture: Some(parse_capture_json(&cap_m).unwrap()),
            capture_raw_json: Some(cap_m),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm_m).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| panic!("expected `n@` in hint to lower: {}", es[0].render(&m_sources)));
    assert!(m_out.hints_lean.as_ref().unwrap().contains("body0_snap_n0_eval"));

    for idx_expr in ["n[0] == 0", "n[0]"] {
        let idx_src = format!(
            "#[cfg_attr(anneal, anneal::spec)]\npub fn f(n: u64) {{\n    anneal::proof_assert!({idx_expr});\n}}\n"
        );
        let sp = find_span(&idx_src, &format!("anneal::proof_assert!({idx_expr});"));
        let hsm = json!({
            "schema_version": 2,
            "hint_mode": "compact",
            "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": idx_src.len() }],
            "entries": [{
                "body": "rust-path-v1::f", "block": 0, "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 3, "col": 5 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 3, "col": 5 },
                "macro_ordinal": 0, "macro_def_site": null, "expansion_depth": 1,
                "macro_path": "anneal::proof_assert", "in_scope_locals": locs
            }]
        })
        .to_string();
        let errs = lower_with(
            &src(&idx_src),
            &Options {
                capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
                hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
                ..Options::default()
            },
        )
        .err()
        .expect("indexing in hint must fail closed");
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_SPEC_UNSUPPORTED_EXPR"),
            "expected E_ANNEAL_SPEC_UNSUPPORTED_EXPR for `{idx_expr}`, got {:?}",
            errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }

    // 3. `anneal::<hint>!(...)` inside a non-hint macro argument fails closed
    //    both with and without `--hint-span-map`.
    let mac_arg_src = "\
        macro_rules! m { ($p:ident :: $q:ident ! ()) => { #[cfg($p)] fn f() {} } }\n\
        m!(anneal::proof_assert!());\n\
        #[cfg_attr(anneal, anneal::spec)]\n\
        pub fn g() {}\n";
    let empty_hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [],
        "entries": []
    })
    .to_string();
    for with_hsm in [false, true] {
        let errs = lower_with(
            &src(mac_arg_src),
            &Options {
                capture_raw_json: with_hsm.then(|| single_block_capture_json("rust-path-v1::f")),
                hint_span_map: with_hsm.then(|| HintSiteTable::from_json_str(&empty_hsm).unwrap()),
                ..Options::default()
            },
        )
        .err()
        .expect("anneal hint inside non-hint macro arg must fail closed");
        assert!(
            errs.iter().any(|e| e.diag.code == "E_ANNEAL_IGNORED_ATTRIBUTE"),
            "expected E_ANNEAL_IGNORED_ATTRIBUTE (with_hsm={with_hsm}), got {:?}",
            errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }
}

#[test]
fn gate1_fail_closed_missing_cfg_and_proof_assert_lean() {
    let rs = r#"
#[cfg_attr(anneal, anneal::spec)]
pub fn f(n: u64) {
    anneal::proof_assert!(n == n, lean: "omega");
}
"#;
    let sp = find_span(rs, "anneal::proof_assert!(n == n, lean: \"omega\");");
    let hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": rs.len() }],
        "entries": [{
            "body": "rust-path-v1::f",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 4, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 4, "col": 5 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [{
                "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0,
                "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": []
            }]
        }]
    })
    .to_string();

    // 1. Missing body CFG in capture JSON fails closed
    // (E_ANNEAL_INVALID_HINT_SPAN_MAP / E_ANNEAL_MISSING_CAPTURE_CFG).
    let errs_cfg = lower_with(
        &src(rs),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::other_fn")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .expect("missing CFG must fail closed");
    assert!(
        errs_cfg.iter().any(|e| matches!(
            e.diag.code,
            "E_ANNEAL_INVALID_HINT_SPAN_MAP" | "E_ANNEAL_MISSING_CAPTURE_CFG"
        )),
        "got: {:?}",
        errs_cfg.iter().map(|e| e.diag.code).collect::<Vec<_>>()
    );

    // 2. `proof_assert!(P, lean: "...")` fails closed with
    // E_ANNEAL_UNSUPPORTED_HINT_CLAUSE.
    let errs_lean = lower_with(
        &src(rs),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .expect("proof_assert lean: must fail closed");
    assert!(
        errs_lean.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_HINT_CLAUSE"),
        "got: {:?}",
        errs_lean.iter().map(|e| e.diag.code).collect::<Vec<_>>()
    );
}

#[test]
fn gate1_r2_hints_namespace_macro_and_snapshot_validation() {
    // 1. Macro-wrapped `::anneal::proof_assert!` with a `by { ... }` sub-hint
    //    block is accepted when present in `hint_span_map`, and `macro_rules!`
    //    `$`-prefixed repetition groups `$( anneal::proof_assert!($p); )*` do
    //    not trigger false-positive `E_ANNEAL_IGNORED_ATTRIBUTE`.
    let rs = r#"
macro_rules! check_all {
    ($($p:expr),* $(,)?) => {
        $( anneal::proof_assert!($p); )*
    };
}
#[cfg_attr(anneal, anneal::spec)]
pub fn f(n: u64) {
    cfg_if::cfg_if! {
        if #[cfg(all())] {
            ::anneal::proof_assert!(n == n, by {
                anneal::snapshot!(s0 = n);
                ::anneal::proof_assert!(s0 == n);
            });
        }
    }
}
"#;
    let inv = "::anneal::proof_assert!(n == n, by {\n                anneal::snapshot!(s0 = n);\n                ::anneal::proof_assert!(s0 == n);\n            });";
    let sp = find_span(rs, inv);
    let hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": rs.len() }],
        "entries": [{
            "body": "rust-path-v1::f",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 11, "col": 13 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 11, "col": 13 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [{
                "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0,
                "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": []
            }]
        }]
    })
    .to_string();
    let out = lower_with(
        &src(rs),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
            ..Options::default()
        },
    )
    .unwrap_or_else(|es| {
        panic!("macro-wrapped leading-colon by-block failed: {}", es[0].render(&src(rs)))
    });
    assert!(out.hints_lean.is_some());

    // 2. Invalid/reserved `snapshot!` binder names fail closed.
    for (bad, expected_code) in [
        ("_", "E_ANNEAL_RESERVED_PARAM_NAME"),
        ("true", "E_ANNEAL_RESERVED_PARAM_NAME"),
        ("old", "E_ANNEAL_RESERVED_PARAM_NAME"),
        ("math", "E_ANNEAL_RESERVED_PARAM_NAME"),
        ("__anneal_x", "E_ANNEAL_RESERVED_PARAM_NAME"),
        ("α", "E_ANNEAL_SPEC_SYNTAX"),
        ("r#n0", "E_ANNEAL_SPEC_SYNTAX"),
        ("r#match", "E_ANNEAL_SPEC_SYNTAX"),
    ] {
        let bad_rs = format!(
            "#[cfg_attr(anneal, anneal::spec)]\npub fn f(n: u64) {{\n    anneal::snapshot!({bad} = n);\n}}\n"
        );
        let bsp = find_span(&bad_rs, &format!("anneal::snapshot!({bad} = n);"));
        let bhsm = json!({
            "schema_version": 2,
            "hint_mode": "compact",
            "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": bad_rs.len() }],
            "entries": [{
                "body": "rust-path-v1::f",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": bsp.0, "hi": bsp.1, "line": 3, "col": 5 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": bsp.0, "hi": bsp.1, "line": 3, "col": 5 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::snapshot",
                "in_scope_locals": [{
                    "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0,
                    "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": []
                }]
            }]
        })
        .to_string();
        let errs = lower_with(
            &src(&bad_rs),
            &Options {
                capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
                hint_span_map: Some(HintSiteTable::from_json_str(&bhsm).unwrap()),
                ..Options::default()
            },
        )
        .err()
        .unwrap_or_else(|| panic!("snapshot binder `{bad}` must be rejected"));
        assert!(
            errs.iter().any(|e| e.diag.code == expected_code),
            "binder `{bad}`: expected {expected_code}, got {:?}",
            errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
        );
    }
}

#[test]
fn model_syntax_preserves_commas_in_closures_and_generics() {
    for valid_model in [
        "#[cfg_attr(anneal, anneal::model(footprint = |self, idx| self, card = singleton))]\npub struct S;",
        "#[cfg_attr(anneal, anneal::model(footprint = || self, card = singleton))]\npub struct S;",
        "#[cfg_attr(anneal, anneal::model(footprint = |self| self < self, decode = |a, b| a > b))]\npub struct S;",
        "#[cfg_attr(anneal, anneal::model(footprint = |self| self | self, card = singleton))]\npub struct S;",
        "#[cfg_attr(anneal, anneal::model(ty = Map<K, V>, card = singleton))]\npub struct S;",
        "#[cfg_attr(anneal, anneal::model(ty = Outer<Inner<A, B>, fn(u8, u16) -> Map<K, V>>, card = singleton))]\npub struct S;",
        "#[cfg_attr(anneal, anneal::model(decode = |a, b| Foo::<X, Y>::bar(a, b), card = singleton))]\npub struct S;",
    ] {
        let full = format!("{valid_model}\n#[cfg_attr(anneal, anneal::spec)]\npub fn ok() {{}}\n");
        let errs = lower(&src(&full)).err().unwrap();
        assert!(
            errs.iter().all(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_ATTRIBUTE"),
            "valid model syntax `{valid_model}` must pass syntax check (got {:?})",
            errs.iter().map(|e| (e.diag.code, e.diag.message.as_str())).collect::<Vec<_>>()
        );
    }

    for (bad_model, want_code) in [
        (
            "#[cfg_attr(anneal, anneal::model(footprint = |self,| self))]\npub struct S;",
            "E_ANNEAL_SPEC_SYNTAX",
        ),
        (
            "#[cfg_attr(anneal, anneal::model(ty = Map<K, V, card = singleton))]\npub struct S;",
            "E_ANNEAL_SPEC_SYNTAX",
        ),
        (
            "#[cfg_attr(anneal, anneal::model(decode = |a, b))]\npub struct S;",
            "E_ANNEAL_SPEC_SYNTAX",
        ),
    ] {
        let full = format!("{bad_model}\n#[cfg_attr(anneal, anneal::spec)]\npub fn ok() {{}}\n");
        let errs = lower(&src(&full)).err().unwrap();
        assert!(
            errs.iter().any(|e| e.diag.code == want_code),
            "bad model `{bad_model}`: expected {want_code}, got {:?}",
            errs.iter().map(|e| (e.diag.code, e.diag.message.as_str())).collect::<Vec<_>>()
        );
    }
}

#[test]
fn top_level_proof_assert_lean_reports_predicate_errors() {
    let rs = "#[cfg_attr(anneal, anneal::spec)]\npub fn f(n: u64) {\n    anneal::proof_assert!(missing == n, lean: \"rfl\");\n}\n";
    let sp = find_span(rs, "anneal::proof_assert!(missing == n, lean: \"rfl\");");
    let hsm = json!({
        "schema_version": 2,
        "hint_mode": "compact",
        "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": rs.len() }],
        "entries": [{
            "body": "rust-path-v1::f",
            "block": 0,
            "stmt": 0,
            "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 3, "col": 5 },
            "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 3, "col": 5 },
            "macro_ordinal": 0,
            "macro_def_site": null,
            "expansion_depth": 1,
            "macro_path": "anneal::proof_assert",
            "in_scope_locals": [{
                "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0,
                "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": []
            }]
        }]
    })
    .to_string();
    let errs = lower_with(
        &src(rs),
        &Options {
            capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
            hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
            ..Options::default()
        },
    )
    .err()
    .expect("proof_assert!(missing == n, lean: ...) must fail");
    let codes: Vec<&str> = errs.iter().map(|e| e.diag.code).collect();
    assert!(
        codes.contains(&"E_ANNEAL_HINT_UNKNOWN_LOCAL"),
        "predicate diagnostic was dropped before raw_lean continue: {codes:?}"
    );
    assert!(
        codes.contains(&"E_ANNEAL_UNSUPPORTED_HINT_CLAUSE"),
        "expected E_ANNEAL_UNSUPPORTED_HINT_CLAUSE: {codes:?}"
    );
}

#[test]
fn unconfigured_multi_segment_hint_paths_fail_closed() {
    let cfg = anneal_spec_lower::parse::HintCheckConfig::default();

    // 1. Standalone slice parser rejects unconfigured multi-segment paths while
    //    accepting bare single-segment, `anneal::`, and `::anneal::` paths.
    for (bad_slice, verb) in [
        ("other::anneal::proof_assert!(x == x);", anneal_spec_lower::ast::HintVerb::ProofAssert),
        ("unrelated::snapshot!(s = x);", anneal_spec_lower::ast::HintVerb::Snapshot),
    ] {
        let err =
            anneal_spec_lower::parse::parse_hint_invocation_slice_with_cfg(bad_slice, verb, &cfg)
                .unwrap_err();
        assert_eq!(err.code, "E_ANNEAL_UNKNOWN_HINT_MACRO", "for `{bad_slice}`: {}", err.message);
    }
    for (ok_slice, verb) in [
        ("proof_assert!(x == x);", anneal_spec_lower::ast::HintVerb::ProofAssert),
        ("anneal::proof_assert!(x == x);", anneal_spec_lower::ast::HintVerb::ProofAssert),
        ("::anneal::proof_assert!(x == x);", anneal_spec_lower::ast::HintVerb::ProofAssert),
    ] {
        anneal_spec_lower::parse::parse_hint_invocation_slice_with_cfg(ok_slice, verb, &cfg)
            .unwrap_or_else(|d| {
                panic!("expected ok for `{ok_slice}`, got {}: {}", d.code, d.message)
            });
    }

    // 2. Inside `proof_assert!(..., by { ... })`, unconfigured multi-segment
    //    paths such as `other::anneal::proof_assert!` and
    //    `unrelated::snapshot!` fail closed during lowering (and
    //    `other::anneal::` is never marked handled by
    //    `record_handled_hint_macros_in_tokens`).
    for bad_sub in ["other::anneal::proof_assert!(n == n);", "unrelated::snapshot!(s = n);"] {
        let rs = format!(
            "#[cfg_attr(anneal, anneal::spec)]\npub fn f(n: u64) {{\n    anneal::proof_assert!(n == n, by {{\n        {bad_sub}\n    }});\n}}\n"
        );
        let inv = format!("anneal::proof_assert!(n == n, by {{\n        {bad_sub}\n    }});");
        let sp = find_span(&rs, &inv);
        let hsm = json!({
            "schema_version": 2,
            "hint_mode": "compact",
            "captured_body_spans": [{ "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 0, "hi": rs.len() }],
            "entries": [{
                "body": "rust-path-v1::f",
                "block": 0,
                "stmt": 0,
                "call_site": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 3, "col": 5 },
                "hint_invocation_span": { "file": "src/lib.rs", "lo": sp.0, "hi": sp.1, "line": 3, "col": 5 },
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": [{
                    "name": "n", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0,
                    "is_arg": true, "arg_projection": null, "init_state": "initialized", "uninit_projections": []
                }]
            }]
        })
        .to_string();
        let errs = lower_with(
            &src(&rs),
            &Options {
                capture_raw_json: Some(single_block_capture_json("rust-path-v1::f")),
                hint_span_map: Some(HintSiteTable::from_json_str(&hsm).unwrap()),
                ..Options::default()
            },
        )
        .err()
        .unwrap_or_else(|| panic!("sub-hint `{bad_sub}` must fail closed"));
        let codes: Vec<&str> = errs.iter().map(|e| e.diag.code).collect();
        assert!(
            codes.contains(&"E_ANNEAL_INVALID_PROOF_BY_STMT")
                || codes.contains(&"E_ANNEAL_IGNORED_ATTRIBUTE"),
            "sub-hint `{bad_sub}`: unexpected codes {codes:?}"
        );
    }

    // 3. Inside a `macro_rules!` RHS, `other::anneal::proof_assert!` is NOT
    //    exempted as a handled `anneal::` hint macro and fails closed with
    //    `E_ANNEAL_IGNORED_ATTRIBUTE`.
    let mac_rs = "macro_rules! wrap {\n    () => {\n        other::anneal::proof_assert!(true);\n    };\n}\n#[cfg_attr(anneal, anneal::spec)]\npub fn f(n: u64) {}\n";
    let mac_errs = lower(&src(mac_rs))
        .err()
        .expect("other::anneal::proof_assert! in macro_rules! must fail closed");
    assert!(
        mac_errs.iter().any(|e| e.diag.code == "E_ANNEAL_IGNORED_ATTRIBUTE"),
        "expected E_ANNEAL_IGNORED_ATTRIBUTE, got {:?}",
        mac_errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
    );
}
