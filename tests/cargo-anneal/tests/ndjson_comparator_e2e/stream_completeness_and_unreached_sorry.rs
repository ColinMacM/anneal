// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Negative-control tests pinning `verify_ndjson_structure` against
//! dependency-closed truncated proof streams omitting `Proof.verify` (which
//! standalone `nanoda_bin`, `con-ron --verified`, `con-leche`, and `lean4lean`
//! accept with exit code 0) and against injected unreached `sorryAx`
//! declarations under both `allow_sorry_in_proof = false` and
//! `allow_sorry_in_proof = true`.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    io::BufReader,
};

use cargo_anneal::ndjson_comparator::{
    CanonicalArena, StructuralCompareRequest, TargetConstOrigin, TargetOriginRole,
    parse_ndjson_reader, verify_ndjson_structure,
};

use super::*;

fn build_complete_proof_lines() -> Vec<String> {
    let mut lines = build_expected_ndjson_lines(false);
    lines.extend([
        r#"{"in":21,"str":{"pre":0,"str":"Proof"}}"#.to_owned(),
        r#"{"in":22,"str":{"pre":21,"str":"helper"}}"#.to_owned(),
        r#"{"in":23,"str":{"pre":21,"str":"verify"}}"#.to_owned(),
        r#"{"ie":20,"const":{"name":20,"us":[]}}"#.to_owned(),
        r#"{"thm":{"all":[22],"levelParams":[],"name":22,"type":10,"value":10}}"#.to_owned(),
        r#"{"thm":{"all":[23],"levelParams":[],"name":23,"type":20,"value":10}}"#.to_owned(),
    ]);
    lines
}

fn join_lines(lines: &[String]) -> String {
    lines.join("\n") + "\n"
}

fn assert_comparator_policy_err<T: std::fmt::Debug>(
    res: Result<T, cargo_anneal::Failure>,
    context: &str,
    expected_substr: &str,
) {
    let err = res.expect_err(context);
    assert_eq!((err.code, err.phase.as_str()), (1, "ndjson-comparator"), "{context}: {err}");
    assert!(
        err.message.contains(expected_substr),
        "{context}: expected `{expected_substr}` in `{err}`"
    );
}

fn default_sysroot_map_with_sorry() -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for ax in STANDARD_PERMITTED_AXIOMS {
        map.insert(ax.to_owned(), "Init.Core".to_owned());
    }
    map.insert("sorryAx".to_owned(), "Init.Prelude".to_owned());
    map
}

fn default_target_origins() -> BTreeMap<String, TargetConstOrigin> {
    let mk = |module: &str, role: TargetOriginRole| TargetConstOrigin {
        module: module.to_owned(),
        role,
        paired_unsafe_rec: false,
    };
    BTreeMap::from([
        (
            "Trusted.MirSemantics.UnitTheorem".to_owned(),
            mk("Trusted.MirSemantics", TargetOriginRole::Model),
        ),
        (
            "Trusted.MirSemantics.Crate.mk".to_owned(),
            mk("Trusted.MirSemantics", TargetOriginRole::Model),
        ),
        ("Captured.program".to_owned(), mk("Captured", TargetOriginRole::Capture)),
        ("Spec.specs".to_owned(), mk("Spec", TargetOriginRole::Specification)),
        ("Expected.claim".to_owned(), mk("Expected", TargetOriginRole::Expected)),
    ])
}

fn run_structural_compare(
    init_s: &str,
    pins_s: &str,
    expected_s: &str,
    proof_s: &str,
    allow_sorry_in_proof: bool,
) -> Result<cargo_anneal::StructuralCompareSummary, cargo_anneal::Failure> {
    let sysroot = default_sysroot_map_with_sorry();
    let origins = default_target_origins();
    let overrides = BTreeSet::new();
    let forbidden_expected_modules = BTreeSet::from(["Proof".to_owned()]);
    let known_target_modules = origins
        .values()
        .map(|o| o.module.clone())
        .chain(forbidden_expected_modules.iter().cloned())
        .collect();
    let req = StructuralCompareRequest {
        theorem_name: "Proof.verify",
        expected_module: "Expected",
        expected_declaration: "Expected.claim",
        canonical_root: "Trusted.MirSemantics.UnitTheorem",
        subject_declaration: "Captured.program",
        specification_declaration: "Spec.specs",
        allow_sorry_in_proof,
        forbidden_expected_roots: BTreeSet::from(["Anneal".to_owned(), "Proof".to_owned()]),
        forbidden_expected_modules,
        sysroot_const_to_module: &sysroot,
        target_const_origins: &origins,
        target_compiler_overrides: &overrides,
        known_target_modules,
    };
    let mut arena = CanonicalArena::new();
    let init_env = parse_ndjson_reader(BufReader::new(init_s.as_bytes()), &mut arena, "init")?;
    let pins_env = parse_ndjson_reader(BufReader::new(pins_s.as_bytes()), &mut arena, "pins")?;
    let expected_env =
        parse_ndjson_reader(BufReader::new(expected_s.as_bytes()), &mut arena, "expected")?;
    let proof_env = parse_ndjson_reader(BufReader::new(proof_s.as_bytes()), &mut arena, "proof")?;
    verify_ndjson_structure(&mut arena, &init_env, &pins_env, &expected_env, &proof_env, &req)
}

#[test]
fn verify_ndjson_structure_rejects_truncated_prefix_omitting_target_theorem() {
    let init_s = build_init_ndjson(None);
    let expected_lines = build_expected_ndjson_lines(false);
    let expected_s = join_lines(&expected_lines);
    let complete_lines = build_complete_proof_lines();
    let complete_s = join_lines(&complete_lines);

    // Positive control: the complete stream passes structural verification.
    let summary = run_structural_compare(&init_s, &init_s, &expected_s, &complete_s, false)
        .expect("complete proof stream must pass verify_ndjson_structure");
    assert!(summary.axioms.is_empty());
    assert!(!summary.sorry_used);
    assert_eq!(summary.checked_declarations, 7);

    // Dependency-closed prefixes that parse cleanly as NDJSON must still fail
    // closed in `verify_ndjson_structure`:
    // 1. Exact `expected_cone` prefix (omits all `Proof.*` declarations).
    // 2. Prefix including `Proof.helper` and interned `Proof.verify` name/expr,
    //    stopping right before `Proof.verify`'s `thm` record.
    // 3. Earlier prefix omitting `Expected.claim` as well.
    let before_verify_s = join_lines(&complete_lines[..complete_lines.len() - 1]);
    let before_claim_s = join_lines(&expected_lines[..expected_lines.len() - 1]);
    let mut parse_arena = CanonicalArena::new();
    for (label, truncated, expected_err) in [
        (
            "expected_only",
            expected_s.as_str(),
            "target theorem `Proof.verify` missing from proof export",
        ),
        (
            "before_verify",
            before_verify_s.as_str(),
            "target theorem `Proof.verify` missing from proof export",
        ),
        (
            "before_claim",
            before_claim_s.as_str(),
            "expected declaration `Expected.claim` missing from proof export",
        ),
    ] {
        parse_ndjson_reader(BufReader::new(truncated.as_bytes()), &mut parse_arena, label)
            .unwrap_or_else(|e| panic!("{label}: truncated prefix must parse cleanly: {e}"));
        assert_comparator_policy_err(
            run_structural_compare(&init_s, &init_s, &expected_s, truncated, false),
            label,
            expected_err,
        );
    }
}

#[test]
fn verify_ndjson_structure_rejects_unreached_sorry_ax_under_both_modes() {
    let init_s = build_init_ndjson(None);
    let pins_with_sorry = build_sysroot_pins_with_sorry();
    let expected_s = build_expected_ndjson(false);
    let clean_proof_lines = build_complete_proof_lines();
    let clean_proof_s = join_lines(&clean_proof_lines);

    // Positive baseline: clean proof without `sorryAx` passes under both
    // `allow_sorry_in_proof = false` and `allow_sorry_in_proof = true`.
    for allow_sorry in [false, true] {
        let summary = run_structural_compare(
            &init_s,
            &pins_with_sorry,
            &expected_s,
            &clean_proof_s,
            allow_sorry,
        )
        .expect("clean proof stream must pass");
        assert!(!summary.sorry_used, "allow_sorry={allow_sorry}");
        assert!(summary.sorry_declarations.is_empty(), "allow_sorry={allow_sorry}");
    }

    // Negative controls: (A) bare unreached `sorryAx` axiom, and (B) unreached
    // `sorryAx` referenced only by an unreached helper `Proof.unused_sorry`.
    let mut bare_unreached_sorry = clean_proof_lines;
    bare_unreached_sorry.extend([
        r#"{"in":30,"str":{"pre":0,"str":"sorryAx"}}"#.to_owned(),
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":30,"type":10}}"#.to_owned(),
    ]);
    let bare_unreached_sorry_s = join_lines(&bare_unreached_sorry);

    let mut helper_unreached_sorry = bare_unreached_sorry;
    helper_unreached_sorry.extend([
        r#"{"in":31,"str":{"pre":21,"str":"unused_sorry"}}"#.to_owned(),
        r#"{"ie":30,"const":{"name":30,"us":[]}}"#.to_owned(),
        r#"{"thm":{"all":[31],"levelParams":[],"name":31,"type":10,"value":30}}"#.to_owned(),
    ]);
    let helper_unreached_sorry_s = join_lines(&helper_unreached_sorry);

    for (label, stream) in [
        ("bare_unreached_sorry", bare_unreached_sorry_s.as_str()),
        ("helper_unreached_sorry", helper_unreached_sorry_s.as_str()),
    ] {
        assert_comparator_policy_err(
            run_structural_compare(&init_s, &pins_with_sorry, &expected_s, stream, false),
            &format!("{label} (allow_sorry=false)"),
            "unpermitted axiom `sorryAx` in proof export",
        );
        assert_comparator_policy_err(
            run_structural_compare(&init_s, &pins_with_sorry, &expected_s, stream, true),
            &format!("{label} (allow_sorry=true)"),
            "unpermitted unreached sorryAx declaration in proof export",
        );
    }

    // Positive contrast control: when `Proof.verify` actually reaches
    // `sorryAx`, `allow_sorry_in_proof = false` still rejects it while
    // `allow_sorry_in_proof = true` admits it with `sorry_used == true`. This
    // proves the `sysroot_pins` fixture is valid and the rejections above come
    // strictly from the unreached-`sorryAx` guard.
    let mut reached_sorry = build_expected_ndjson_lines(false);
    reached_sorry.extend([
        r#"{"in":21,"str":{"pre":0,"str":"Proof"}}"#.to_owned(),
        r#"{"in":23,"str":{"pre":21,"str":"verify"}}"#.to_owned(),
        r#"{"in":30,"str":{"pre":0,"str":"sorryAx"}}"#.to_owned(),
        r#"{"ie":20,"const":{"name":20,"us":[]}}"#.to_owned(),
        r#"{"ie":30,"const":{"name":30,"us":[]}}"#.to_owned(),
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":30,"type":10}}"#.to_owned(),
        r#"{"thm":{"all":[23],"levelParams":[],"name":23,"type":20,"value":30}}"#.to_owned(),
    ]);
    let reached_sorry_s = join_lines(&reached_sorry);

    assert_comparator_policy_err(
        run_structural_compare(&init_s, &pins_with_sorry, &expected_s, &reached_sorry_s, false),
        "reached_sorry (allow_sorry=false)",
        "unpermitted axiom `sorryAx` in proof export",
    );
    let summary_reached =
        run_structural_compare(&init_s, &pins_with_sorry, &expected_s, &reached_sorry_s, true)
            .expect("reached sorryAx must be admitted when allow_sorry_in_proof=true");
    assert!(summary_reached.sorry_used);
    assert_eq!(summary_reached.axioms, vec!["sorryAx"]);
    assert_eq!(summary_reached.sorry_declarations, vec!["Proof.verify"]);
}

/// Truncate a real `leanexport` NDJSON stream immediately before the target
/// theorem's declaration record, producing a syntactically valid,
/// dependency-closed prefix omitting `theorem_name`.
fn truncate_before_theorem(ndjson: &str, theorem_name: &str) -> String {
    let mut names: HashMap<u64, String> = HashMap::from([(0, String::new())]);
    let raw_lines: Vec<&str> = ndjson.lines().collect();
    let mut target_name_id: Option<u64> = None;
    let mut theorem_line_idx: Option<usize> = None;

    for (idx, line) in raw_lines.iter().enumerate() {
        let v: Value = serde_json::from_str(line).expect("valid ndjson line");
        if let Some(id) = v["in"].as_u64() {
            if let (Some(s), Some(pre)) =
                (v.get("str"), v["str"]["pre"].as_u64().and_then(|p| names.get(&p)))
            {
                let seg = s["str"].as_str().unwrap();
                let full = if pre.is_empty() { seg.to_owned() } else { format!("{pre}.{seg}") };
                if full == theorem_name {
                    target_name_id = Some(id);
                }
                names.insert(id, full);
            }
            continue;
        }
        if let Some(thm) = v.get("thm")
            && target_name_id.is_some()
            && thm["name"].as_u64() == target_name_id
        {
            theorem_line_idx = Some(idx);
            break;
        }
    }

    let cut = theorem_line_idx
        .unwrap_or_else(|| panic!("theorem `{theorem_name}` record not found in proof export"));
    assert!(cut > 1, "truncated prefix must keep metadata and earlier declarations");
    raw_lines[..cut].join("\n") + "\n"
}

/// Empirically pins the standalone-kernel boundary invariant on live Lean
/// `v4.35.0`: `nanoda_bin`, `con-ron --verified`, `con-leche`, and `lean4lean`
/// all exit `0` on a dependency-closed truncated prefix of `scalar`'s real
/// `proof_full.ndjson` that omits `Proof.verify`. Standalone kernels validate
/// only declarations present in the stream and must never be trusted without
/// `verify_ndjson_structure`.
#[test]
fn v435_standalone_kernels_accept_truncated_prefix_omitting_target_theorem() {
    let Some(lean) = require_or_skip_v435_lean(
        "v435_standalone_kernels_accept_truncated_prefix_omitting_target_theorem",
    ) else {
        return;
    };
    let tmp = TempDir::new().unwrap();
    let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, SCALAR_PROOF, false);
    let mut checker = new_v435_checker(&lean);
    checker.set_paranoid_quorum(true);
    checker.run_target(&req).expect("scalar NDJSON comparator must pass");

    let exported = fs::read_to_string(checker.stage().join("ndjson/proof_full.ndjson")).unwrap();
    let truncated = truncate_before_theorem(&exported, "Proof.verify");

    let mut arena = CanonicalArena::new();
    let parsed = parse_ndjson_reader(BufReader::new(truncated.as_bytes()), &mut arena, "truncated")
        .expect("truncated prefix of real proof_full.ndjson must parse cleanly");
    assert!(!parsed.const_order.is_empty(), "truncated prefix must still contain declarations");

    let truncated_path = tmp.path().join("truncated_prefix.ndjson");
    fs::write(&truncated_path, &truncated).unwrap();
    let verdicts = checker.run_ndjson_kernels(&truncated_path).unwrap();
    assert_eq!(
        verdicts.iter().map(|(k, _)| *k).collect::<Vec<_>>(),
        ["nanoda_bin", "con-ron", "con-leche", "lean4lean"]
    );
    for (kernel, verdict) in verdicts {
        assert!(
            verdict.is_ok(),
            "standalone {kernel} is expected to accept a dependency-closed truncated prefix \
             omitting Proof.verify (proving verify_ndjson_structure is mandatory): {verdict:?}"
        );
    }
}

#[cfg(unix)]
mod synthetic_pipeline_negative_controls {
    use super::{
        super::synthetic_comparator::{SyntheticComparatorHarness, SyntheticHarnessConfig},
        *,
    };

    fn run_pipeline_with_proof_export(
        proof_ndjson: String,
        allow_sorry_in_proof: bool,
    ) -> Result<Value, cargo_anneal::Failure> {
        let harness = SyntheticComparatorHarness::new(SyntheticHarnessConfig {
            proof_ndjson_override: Some(proof_ndjson),
            include_sorry_ax_sysroot_pin: true,
            allow_sorry_in_proof,
            permissive_kernel_stubs: true,
            ..Default::default()
        });
        let mut checker = harness.checker();
        checker.run_target(&harness.request)
    }

    #[test]
    fn checker_run_target_rejects_truncated_prefix_and_unreached_sorry_ax() {
        let complete_lines = build_complete_proof_lines();

        // Positive control: complete proof stream passes `Checker::run_target`.
        let report = run_pipeline_with_proof_export(join_lines(&complete_lines), false)
            .expect("complete synthetic proof stream must pass Checker::run_target");
        assert_eq!(report["auditMode"], json!("ndjson_comparator"));

        // 1. Truncated dependency-closed prefix omitting `Proof.verify` fails
        // closed even against worst-case permissive kernel stubs that exit 0.
        let truncated_s = join_lines(&complete_lines[..complete_lines.len() - 1]);
        assert_comparator_policy_err(
            run_pipeline_with_proof_export(truncated_s, false),
            "Checker::run_target truncated prefix",
            "target theorem `Proof.verify` missing from proof export",
        );

        // 2. Injected unreached `sorryAx` fails closed under both
        // `allow_sorry_in_proof = false` and `allow_sorry_in_proof = true`.
        let mut with_unreached_sorry = complete_lines;
        with_unreached_sorry.extend([
            r#"{"in":30,"str":{"pre":0,"str":"sorryAx"}}"#.to_owned(),
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":30,"type":10}}"#.to_owned(),
        ]);
        let unreached_sorry_s = join_lines(&with_unreached_sorry);

        assert_comparator_policy_err(
            run_pipeline_with_proof_export(unreached_sorry_s.clone(), false),
            "Checker::run_target unreached sorryAx (allow_sorry=false)",
            "unpermitted axiom `sorryAx` in proof export",
        );
        assert_comparator_policy_err(
            run_pipeline_with_proof_export(unreached_sorry_s, true),
            "Checker::run_target unreached sorryAx (allow_sorry=true)",
            "unpermitted unreached sorryAx declaration in proof export",
        );
    }
}
