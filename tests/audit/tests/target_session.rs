// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end session verifier regressions, seams S1-S3, reach-scoped lint
//! exactness, isolation canaries, and multi-obligation RSS probe for
//! `TrustedBoundary.lean` `"target-session"`.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_testkit::{LeanAuditFixture, OleanCachePolicy};
use cargo_anneal::{
    Checker, ImportEdge, Json, ModuleAdmission, ModuleArtifacts, PrefixOrigin, TargetAuditRequest,
    TargetBindings, TargetModule, TargetRole, is_prefix_module, sha256_bytes,
};

struct SessionFixture {
    inner: LeanAuditFixture,
    root: PathBuf,
    request: TargetAuditRequest,
}

impl SessionFixture {
    fn new(val: u8, proof: &str) -> Self {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let inner = LeanAuditFixture::with_cache_policy(
            &repo,
            "anneal-session-test-",
            None,
            true,
            OleanCachePolicy::Shared,
        )
        .unwrap();
        let root = inner.root().to_path_buf();
        let h = sha256_bytes(b"session fixture compilation");
        let mut f = Self {
            inner,
            root,
            request: TargetAuditRequest {
                modules: vec![],
                theorem_module: "Proof".into(),
                theorem_name: "Proof.verify".into(),
                expected_module: "Expected".into(),
                expected_declaration: "Expected.claim".into(),
                canonical_root: "Trusted.MirSemantics.UnitTheorem".into(),
                subject_declaration: "Captured.program".into(),
                specification_declaration: "Spec.specs".into(),
                allow_sorry_in_proof: false,
                family_claims: Vec::new(),
                bindings: TargetBindings {
                    request_sha256: h.clone(),
                    capture_sha256: h.clone(),
                    model_manifest_sha256: h.clone(),
                    specification_manifest_sha256: h,
                },
            },
        };
        f.set(
            "Model",
            TargetRole::Model,
            &format!(
                "prelude\nimport Init.Data.BitVec.Basic\n\
                 namespace Trusted.MirSemantics\n\
                 structure Crate where\n  \
                   program : BitVec 8\n  \
                   specs : BitVec 8 → Prop\n\
                 def UnitTheorem (c : Crate) : Prop :=\n  \
                   c.program.toNat = {val} ∧ c.specs c.program\n"
            ),
        );
        f.set(
            "Captured",
            TargetRole::Capture,
            &format!(
                "prelude\nimport Model\n\
                 def Captured.program : BitVec 8 := BitVec.ofNat 8 {val}\n"
            ),
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            "prelude\nimport Model\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        );
        f.set(
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
        );
        f.set("Proof", TargetRole::Proof, proof);
        f
    }

    fn set(&mut self, name: &str, role: TargetRole, source: &str) {
        let (path, expected_sha256) = self.inner.write_input_lean(name, source).unwrap();
        self.request.modules.retain(|m| m.module != name);
        self.request.modules.push(TargetModule {
            module: name.into(),
            source: path,
            expected_sha256,
            role,
        });
    }

    fn checker(&self) -> Checker {
        let env = self.inner.checker_env().unwrap();
        let mut checker = Checker::new_with_env(&self.root, None, env).unwrap();
        checker.set_use_olean_cache(true);
        if let Some(pb) = anneal_testkit::default_prebuilt_dir() {
            checker.set_prebuilt_olean_dir(Some(pb));
        }
        checker
    }
}

const VALID_PROOF: &str = "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
    macro \"audit_finish\" : tactic => `(tactic| exact And.intro rfl BitVec.and_self)\n\
    theorem Proof.verify : Expected.claim := by audit_finish\n";

fn run_lean_script(checker: &mut Checker, label: &str, script: &Path, source: &str) -> String {
    fs::write(script, source).unwrap();
    checker
        .process(
            label,
            &["-j1".into(), "-M4096".into(), "--run".into(), script.to_string_lossy().into()],
        )
        .unwrap()
}

fn canonical_json_bytes(val: &Json) -> String {
    serde_json::to_string(val).unwrap()
}

/// Push a dot-separated Lean `Name` into a `"target-export"` compact name pool
/// (`["a"]` for anonymous, `["s", preId, seg]` for string components).
fn push_export_name(names: &mut Vec<Json>, segs: &[&str]) -> usize {
    let mut cur = names
        .iter()
        .position(|e| e.as_array().is_some_and(|a| a.len() == 1 && a[0] == "a"))
        .unwrap_or_else(|| {
            let idx = names.len();
            names.push(serde_json::json!(["a"]));
            idx
        });
    for seg in segs {
        let idx = names.len();
        names.push(serde_json::json!(["s", cur, seg]));
        cur = idx;
    }
    cur
}

/// Session-of-1 exact byte identity against incumbent `"target-audit"` with
/// `selfCheck: true` enabled.
#[test]
fn target_session_single_obligation_matches_target_audit_byte_for_byte() {
    let f = SessionFixture::new(7, VALID_PROOF);
    let mut c = f.checker();
    let ob = c.prepare_target_session_obligation("ob0", &f.request).unwrap();
    let isolated = c.inspect_target(&f.request).unwrap();

    let mut session_checker = f.checker();
    let res = session_checker.inspect_target_session(&[ob], true).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), 1);
    assert_eq!(obs[0]["obligationId"], "ob0");
    assert_eq!(obs[0]["status"], "ok");
    assert_eq!(obs[0]["ok"], true);
    assert_eq!(obs[0]["isolated"], false);
    assert_eq!(
        canonical_json_bytes(&obs[0]["report"]),
        canonical_json_bytes(&isolated),
        "session-of-1 report must be byte-identical to isolated target-audit"
    );
    assert!(
        res["prefixCacheSize"].as_u64().unwrap() > 0,
        "expected cached library prefix declarations in session: {res}"
    );
}

/// Seam S1 (`ModuleAdmission::Sealed` fails closed in Phase 1) and Seam S2
/// (`isPrefixModule` parity between Rust and `TrustedBoundary.lean`).
#[test]
fn target_session_seam_s1_sealed_rejected_and_s2_classifier_parity() {
    // S1: `"sealed"` admission fails closed.
    let f = SessionFixture::new(7, VALID_PROOF);
    let mut c = f.checker();
    let mut ob = c.prepare_target_session_obligation("ob_sealed", &f.request).unwrap();
    ob.module_admissions.insert("Model".into(), ModuleAdmission::Sealed);

    let mut session_checker = f.checker();
    let res = session_checker.inspect_target_session(&[ob], true).unwrap();
    let entry = &res["obligations"].as_array().unwrap()[0];
    assert_eq!(entry["obligationId"], "ob_sealed");
    assert_eq!(entry["status"], "rejected");
    assert_eq!(entry["ok"], false);
    assert_eq!(entry["isolated"], false);
    assert_eq!(entry["category"], "policy");
    assert!(
        entry["message"]
            .as_str()
            .unwrap()
            .contains("sealed module admission is not supported for Model"),
        "unexpected S1 rejection: {entry}"
    );

    // S2: Cross-language parity check for `isPrefixModule`.
    let origins = [
        ("foundation", PrefixOrigin::Foundation, "TargetOrigin.foundation"),
        ("library", PrefixOrigin::Library, "TargetOrigin.library"),
        ("model", PrefixOrigin::Source(TargetRole::Model), "TargetOrigin.source TargetRole.model"),
        (
            "capture",
            PrefixOrigin::Source(TargetRole::Capture),
            "TargetOrigin.source TargetRole.capture",
        ),
        (
            "specification",
            PrefixOrigin::Source(TargetRole::Specification),
            "TargetOrigin.source TargetRole.specification",
        ),
        (
            "expected",
            PrefixOrigin::Source(TargetRole::Expected),
            "TargetOrigin.source TargetRole.expected",
        ),
        ("proof", PrefixOrigin::Source(TargetRole::Proof), "TargetOrigin.source TargetRole.proof"),
    ];
    let modules = [
        "Init.Core",
        "Init.Data.BitVec.Lemmas",
        "Trusted",
        "Trusted.MirSemantics",
        "TrustedExtra",
        "Model",
        "Anneal",
        "Anneal.MirWp",
        "AnnealExtra",
        "Proof",
        "Spec",
        "Expected",
        "Captured",
    ];
    let mut lean_checks = String::from(
        "import TrustedBoundary\n\
         open TrustedBoundary in\n\
         #eval show IO Unit from do\n",
    );
    for (o_label, _, o_lean) in &origins {
        for m in &modules {
            lean_checks.push_str(&format!(
                "  IO.println s!\"{o_label}|{m}|{{isPrefixModule ({o_lean}) (\"{m}\".toName)}}\"\n"
            ));
        }
    }
    let script = c.stage().join("CheckPrefixParity.lean");
    let tb_olean = c.stage().join("control");
    let lean_path = format!(
        "{}:{}",
        tb_olean.to_string_lossy(),
        c.admitted().unwrap().prefix.join("lib/lean").to_string_lossy()
    );
    fs::write(&script, &lean_checks).unwrap();
    let out = Command::new(c.lean())
        .env("LEAN_PATH", &lean_path)
        .args(["-j1", "-M2048"])
        .arg(&script)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "parity script failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut checked = 0usize;
    for line in stdout.lines() {
        let parts: Vec<&str> = line.split('|').collect();
        assert_eq!(parts.len(), 3, "unexpected parity line: {line}");
        let origin = origins.iter().find(|(l, _, _)| *l == parts[0]).unwrap().1;
        let lean_val = match parts[2] {
            "true" => true,
            "false" => false,
            other => panic!("unexpected bool {other}"),
        };
        assert_eq!(
            is_prefix_module(origin, parts[1]),
            lean_val,
            "S2 parity mismatch for ({:?}, {})",
            origin,
            parts[1]
        );
        checked += 1;
    }
    assert_eq!(checked, origins.len() * modules.len());
}

/// Canary (e): 3 good obligations + 1 bad obligation (unapproved `sorryAx`) in
/// one session. Only the bad obligation fails with exact attribution; all 3
/// good obligations match isolated `"target-audit"` JSON byte-for-byte.
#[test]
fn target_session_canary_e_attribution_and_isolation() {
    let f0 = SessionFixture::new(7, VALID_PROOF);
    let f1 = SessionFixture::new(
        8,
        "prelude\nimport Expected\n\
         theorem Proof.verify : Expected.claim := sorry\n",
    );
    let f2 = SessionFixture::new(9, VALID_PROOF);
    let f3 = SessionFixture::new(11, VALID_PROOF);

    let mut c0 = f0.checker();
    let mut c1 = f1.checker();
    let mut c2 = f2.checker();
    let mut c3 = f3.checker();

    let ob0 = c0.prepare_target_session_obligation("good_0", &f0.request).unwrap();
    let ob1 = c1.prepare_target_session_obligation("bad_sorry_1", &f1.request).unwrap();
    let ob2 = c2.prepare_target_session_obligation("good_2", &f2.request).unwrap();
    let ob3 = c3.prepare_target_session_obligation("good_3", &f3.request).unwrap();

    let iso0 = c0.inspect_target(&f0.request).unwrap();
    let iso2 = c2.inspect_target(&f2.request).unwrap();
    let iso3 = c3.inspect_target(&f3.request).unwrap();

    let mut session_checker = f0.checker();
    let res = session_checker.inspect_target_session(&[ob0, ob1, ob2, ob3], true).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), 4);

    assert_eq!(obs[0]["obligationId"], "good_0");
    assert_eq!(obs[0]["status"], "ok");
    assert_eq!(canonical_json_bytes(&obs[0]["report"]), canonical_json_bytes(&iso0));

    assert_eq!(obs[1]["obligationId"], "bad_sorry_1");
    assert_eq!(obs[1]["status"], "rejected");
    assert_eq!(obs[1]["ok"], false);
    assert_eq!(obs[1]["isolated"], false);
    assert_eq!(obs[1]["category"], "policy");
    assert_eq!(obs[1]["phase"], "target-audit");
    assert!(
        obs[1]["message"].as_str().unwrap().contains("sorryAx"),
        "expected sorryAx attribution: {}",
        obs[1]
    );

    assert_eq!(obs[2]["obligationId"], "good_2");
    assert_eq!(obs[2]["status"], "ok");
    assert_eq!(canonical_json_bytes(&obs[2]["report"]), canonical_json_bytes(&iso2));

    assert_eq!(obs[3]["obligationId"], "good_3");
    assert_eq!(obs[3]["status"], "ok");
    assert_eq!(canonical_json_bytes(&obs[3]["report"]), canonical_json_bytes(&iso3));
}

/// Canary S73_e (fresh suffix replay): multiple obligations define the same
/// `Proof.verify` name. A valid `ob0` must never mask a bogus `ob1` (wrong
/// theorem type `True.intro`) or a forged `ob2` (claimed type `Expected.claim`
/// with forged body `True.intro`).
#[test]
fn target_session_canary_s73e_fresh_suffix_replay_same_proof_name() {
    let f0 = SessionFixture::new(7, VALID_PROOF);
    let f1 = SessionFixture::new(
        7,
        "prelude\nimport Expected\n\
         theorem Proof.verify : True := True.intro\n",
    );
    let f2 = SessionFixture::new(7, VALID_PROOF);

    let mut c0 = f0.checker();
    let mut c1 = f1.checker();
    let mut c2 = f2.checker();

    let ob0 = c0.prepare_target_session_obligation("valid_proof", &f0.request).unwrap();
    let ob1 = c1.prepare_target_session_obligation("wrong_type_proof", &f1.request).unwrap();
    let mut ob2 = c2.prepare_target_session_obligation("forged_body_proof", &f2.request).unwrap();

    // Mutate `ob2`'s proof-export JSON so `Proof.verify` keeps type
    // `Expected.claim` while its proof value is replaced with `True.intro`.
    let raw_export = fs::read_to_string(&ob2.proof_export_path).unwrap();
    let mut export_json: Json = serde_json::from_str(&raw_export).unwrap();
    let intro_name_idx =
        push_export_name(export_json["names"].as_array_mut().unwrap(), &["True", "intro"]);
    let exprs = export_json["exprs"].as_array_mut().unwrap();
    let true_intro_expr_idx = exprs.len();
    exprs.push(serde_json::json!(["c", intro_name_idx, []]));

    let mut patched = false;
    for m in export_json["modules"].as_array_mut().unwrap() {
        for ci in m["constants"].as_array_mut().unwrap() {
            if let Some(arr) = ci.as_array_mut()
                && arr.first().and_then(Json::as_str) == Some("thm")
            {
                arr[4] = serde_json::json!(true_intro_expr_idx);
                patched = true;
            }
        }
    }
    assert!(patched, "expected thm entry in proof export");
    let forged_export_path = c2.stage().join("forged-proof-export.json");
    fs::write(&forged_export_path, serde_json::to_vec(&export_json).unwrap()).unwrap();
    ob2.proof_export_path = forged_export_path;
    ob2.refresh_test_digests().unwrap();

    let mut session_checker = f0.checker();
    let res = session_checker.inspect_target_session(&[ob0, ob1, ob2], true).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), 3);

    assert_eq!(obs[0]["status"], "ok");
    assert_eq!(obs[1]["status"], "rejected");
    assert_eq!(obs[1]["category"], "policy");
    assert!(
        obs[1]["message"].as_str().unwrap().contains("target theorem type differs from Expected"),
        "expected theorem type mismatch for ob1: {}",
        obs[1]
    );
    assert_eq!(obs[2]["status"], "rejected");
    assert!(
        obs[2]["message"]
            .as_str()
            .unwrap()
            .contains("kernel replay rejected target dependency"),
        "expected kernel replay rejection for forged ob2: {}",
        obs[2]
    );
}

/// Canary (c): `ob0` reaches bundled `Anneal.Good` (caching it in
/// `prefixKenv`); `ob1`'s `Spec` imports `Anneal.Good` -> `ob1` is rejected by
/// the role-graph separation loop even though `Anneal.Good` is already cached.
#[test]
fn target_session_canary_c_spec_cannot_import_bundled_theory() {
    let anneal_good =
        "prelude\nimport Init.Prelude\ntheorem Anneal.Good.lemma : True := True.intro\n";
    let proof_using_anneal = "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
        import Anneal.Good\n\
        theorem Proof.verify : Expected.claim :=\n  \
          let _ := Anneal.Good.lemma\n  \
          And.intro rfl BitVec.and_self\n";

    let mut f0 = SessionFixture::new(7, proof_using_anneal);
    f0.set("Anneal.Good", TargetRole::Proof, anneal_good);
    let mut c0 = f0.checker();
    let ob0 = c0.prepare_target_session_obligation("ob0_uses_anneal", &f0.request).unwrap();

    // Prepare `ob1` with `Anneal.Good` compiled, then inject a
    // `Spec -> Anneal.Good` edge into `ob1`'s admitted graph so the verifier's
    // own role-graph separation loop is exercised directly in session mode.
    let mut f1 = SessionFixture::new(7, proof_using_anneal);
    f1.set("Anneal.Good", TargetRole::Proof, anneal_good);
    let mut c1 = f1.checker();
    let mut ob1 = c1.prepare_target_session_obligation("ob1_spec_imports_anneal", &f1.request).unwrap();
    ob1.graph.get_mut("Spec").unwrap().push(ImportEdge {
        module: "Anneal.Good".into(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    });

    let mut session_checker = f0.checker();
    let res = session_checker.inspect_target_session(&[ob0, ob1], true).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs[0]["status"], "ok");
    assert!(res["prefixCacheSize"].as_u64().unwrap() > 0);
    assert_eq!(obs[1]["status"], "rejected");
    assert_eq!(obs[1]["category"], "policy");
    assert!(
        obs[1]["message"]
            .as_str()
            .unwrap()
            .contains("target authority violation Spec imports Anneal.Good"),
        "expected role-graph rejection for ob1: {}",
        obs[1]
    );
}

/// Canary (d): cross-obligation import isolation. Neither an authored helper
/// (`HelperA.fact`) nor a bundled theory constant cached in `prefixKenv`
/// (`Anneal.OnlyA.fact`) from `ob0` may be referenced by `ob1` without `ob1`
/// importing that module.
#[test]
fn target_session_canary_d_cross_obligation_import_isolation() {
    let mut f0 = SessionFixture::new(
        7,
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         import HelperA\nimport Anneal.OnlyA\n\
         theorem Proof.verify : Expected.claim :=\n  \
           let _ := HelperA.fact\n  \
           let _ := Anneal.OnlyA.fact\n  \
           And.intro rfl BitVec.and_self\n",
    );
    f0.set(
        "HelperA",
        TargetRole::Proof,
        "prelude\nimport Init.Prelude\ntheorem HelperA.fact : True := True.intro\n",
    );
    f0.set(
        "Anneal.OnlyA",
        TargetRole::Proof,
        "prelude\nimport Init.Prelude\ntheorem Anneal.OnlyA.fact : True := True.intro\n",
    );
    let mut c0 = f0.checker();
    let ob0 = c0.prepare_target_session_obligation("ob0_with_helpers", &f0.request).unwrap();

    // Helper closure that builds an `ob1` whose proof export references a
    // constant (`mod_name.fact`) absent from `ob1`'s admitted modules.
    let make_unimported_ref_ob = |id: &str, mod_name: &[&str], decl_name: &str| {
        let f = SessionFixture::new(7, VALID_PROOF);
        let mut c = f.checker();
        let mut ob = c.prepare_target_session_obligation(id, &f.request).unwrap();
        let raw_export = fs::read_to_string(&ob.proof_export_path).unwrap();
        let mut export_json: Json = serde_json::from_str(&raw_export).unwrap();
        let mut full_segs: Vec<&str> = mod_name.to_vec();
        full_segs.push(decl_name);
        let fact_idx = push_export_name(export_json["names"].as_array_mut().unwrap(), &full_segs);
        let true_idx = push_export_name(export_json["names"].as_array_mut().unwrap(), &["True"]);
        let dummy_idx = push_export_name(export_json["names"].as_array_mut().unwrap(), &["_ref"]);

        let old_val_idx = export_json["modules"][0]["constants"]
            .as_array()
            .unwrap()
            .iter()
            .find(|ci| ci.as_array().and_then(|a| a.first()).and_then(Json::as_str) == Some("thm"))
            .unwrap()[4]
            .as_u64()
            .unwrap();
        let exprs = export_json["exprs"].as_array_mut().unwrap();
        let true_expr_idx = exprs.len();
        exprs.push(serde_json::json!(["c", true_idx, []]));
        let fact_expr_idx = exprs.len();
        exprs.push(serde_json::json!(["c", fact_idx, []]));
        let let_expr_idx = exprs.len();
        exprs.push(serde_json::json!([
            "e",
            dummy_idx,
            true_expr_idx,
            fact_expr_idx,
            old_val_idx,
            false
        ]));
        for ci in export_json["modules"][0]["constants"].as_array_mut().unwrap() {
            if let Some(arr) = ci.as_array_mut()
                && arr.first().and_then(Json::as_str) == Some("thm")
            {
                arr[4] = serde_json::json!(let_expr_idx);
            }
        }
        let mutated = c.stage().join(format!("{id}-mutated-export.json"));
        fs::write(&mutated, serde_json::to_vec(&export_json).unwrap()).unwrap();
        ob.proof_export_path = mutated;
        ob.refresh_test_digests().unwrap();
        (f, c, ob)
    };

    let (_f1, _c1, ob1_authored) = make_unimported_ref_ob("ob1_ref_helper_a", &["HelperA"], "fact");
    let (_f2, _c2, ob1_bundled) =
        make_unimported_ref_ob("ob2_ref_anneal_only_a", &["Anneal", "OnlyA"], "fact");

    let mut session_checker = f0.checker();
    let res = session_checker
        .inspect_target_session(&[ob0, ob1_authored, ob1_bundled], true)
        .unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs[0]["status"], "ok");
    for (idx, expected) in [(1, "HelperA.fact"), (2, "Anneal.OnlyA.fact")] {
        assert_eq!(obs[idx]["status"], "rejected", "ob[{idx}] should fail: {}", obs[idx]);
        assert!(
            obs[idx]["message"].as_str().unwrap().contains(&format!("missing origin for {expected}")),
            "expected missing origin for {expected}, got: {}",
            obs[idx]
        );
    }
}

/// Prefix shape mismatch isolation AND suffix-vs-prefix homonym isolation:
/// - `ob0` uses a genuine `TargetRole::Model` prefix module
///   `Trusted.PrefixHelper` (`isPrefixModule = true`) defining
///   `ZZZZPrefixHelper.val : Nat := 1`, caching it in `PrefixEnv`.
/// - `ob1` supplies `Trusted.PrefixHelper` with `ZZZZPrefixHelper.val := 2`
///   -> `ob1` is cleanly isolated, while subsequent `ob2` (matching `ob0`)
///   still succeeds.
/// - `ob3` shares the identical `Trusted.MirSemantics` model, does not import
///   `Trusted.PrefixHelper`, and declares a suffix constant with the exact name
///   `ZZZZPrefixHelper.val` inside `Proof.lean` -> `ob3` is cleanly isolated.
#[test]
fn target_session_prefix_mismatch_and_homonym_isolation() {
    let base_model = "prelude\nimport Init.Data.BitVec.Basic\n\
        namespace Trusted.MirSemantics\n\
        structure Crate where\n  \
          program : BitVec 8\n  \
          specs : BitVec 8 → Prop\n\
        def UnitTheorem (c : Crate) : Prop :=\n  \
          c.program.toNat = 7 ∧ c.specs c.program\n\
        end Trusted.MirSemantics\n";
    let build_with_prefix_helper = |id: &str, helper_val: Option<u64>, proof_src: &str| {
        let mut f = SessionFixture::new(7, proof_src);
        f.request.modules.clear();
        if let Some(val) = helper_val {
            f.set(
                "Trusted.PrefixHelper",
                TargetRole::Model,
                &format!("prelude\nimport Init.Prelude\ndef ZZZZPrefixHelper.val : Nat := {val}\n"),
            );
        }
        f.set("Trusted.MirSemantics", TargetRole::Model, base_model);
        f.set(
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Trusted.MirSemantics\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            "prelude\nimport Trusted.MirSemantics\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        );
        f.set(
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Trusted.MirSemantics\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
        );
        f.set("Proof", TargetRole::Proof, proof_src);
        let mut c = f.checker();
        let ob = c.prepare_target_session_obligation(id, &f.request).unwrap();
        (f, c, ob)
    };

    let helper_proof = "prelude\nimport Expected\nimport Trusted.PrefixHelper\n\
        import Init.Data.BitVec.Lemmas\n\
        theorem Proof.verify : Expected.claim :=\n  \
          let _ := ZZZZPrefixHelper.val\n  \
          And.intro rfl BitVec.and_self\n";
    let (f0, _c0, ob0) = build_with_prefix_helper("ob0_prefix_v1", Some(1), helper_proof);
    let (_f1, _c1, ob1_forged) =
        build_with_prefix_helper("ob1_prefix_forged_v2", Some(2), helper_proof);
    let (_f2, _c2, ob2_good) =
        build_with_prefix_helper("ob2_prefix_v1_again", Some(1), helper_proof);

    // Suffix homonym: `ob3` shares `Trusted.MirSemantics`, does NOT import
    // `Trusted.PrefixHelper`, and its authored `Proof` declares
    // `def ZZZZPrefixHelper.val : Nat := 99` used in `Proof.verify`.
    let homonym_proof = "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
        def ZZZZPrefixHelper.val : Nat := 99\n\
        theorem Proof.verify : Expected.claim :=\n  \
          let _ := ZZZZPrefixHelper.val\n  \
          And.intro rfl BitVec.and_self\n";
    let (_f3, _c3, ob3_homonym) =
        build_with_prefix_helper("ob3_suffix_homonym", None, homonym_proof);

    let mut session_checker = f0.checker();
    let res = session_checker
        .inspect_target_session(&[ob0, ob1_forged, ob2_good, ob3_homonym], false)
        .unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), 4);

    assert_eq!(obs[0]["status"], "ok", "ob0 failed: {}", obs[0]);

    assert_eq!(obs[1]["obligationId"], "ob1_prefix_forged_v2");
    assert_eq!(obs[1]["status"], "isolated");
    assert_eq!(obs[1]["isolated"], true);
    assert_eq!(obs[1]["ok"], false);
    assert!(
        obs[1]["reason"]
            .as_str()
            .unwrap()
            .contains("prefix constant shape mismatch for ZZZZPrefixHelper.val"),
        "unexpected isolation reason for ob1: {}",
        obs[1]
    );

    assert_eq!(obs[2]["obligationId"], "ob2_prefix_v1_again");
    assert_eq!(obs[2]["status"], "ok", "ob2 should succeed after ob1 isolation: {}", obs[2]);

    assert_eq!(obs[3]["obligationId"], "ob3_suffix_homonym");
    assert_eq!(obs[3]["status"], "isolated");
    assert_eq!(obs[3]["isolated"], true);
    assert!(
        obs[3]["reason"]
            .as_str()
            .unwrap()
            .contains(
                "suffix declaration ZZZZPrefixHelper.val collides with cached session prefix"
            ),
        "unexpected isolation reason for ob3: {}",
        obs[3]
    );
}

/// F7 reach-scoped lint exactness: `ob0` uses bundled `Trusted.MirSemantics`
/// (`isPrefixModule = true`) and reaches both
/// `Trusted.MirSemantics.Specs.safety` and
/// `Trusted.MirSemantics.Specs.property`, caching both in `prefixKenv`.
/// `ob1` shares the identical `Trusted.MirSemantics` module but its canonical
/// root (`CrateTheorem`) reaches only `Specs.safety` (never `Specs.property`),
/// with a vacuous `safety := fun _ _ => False`. Without reach-scoped lookups,
/// `mirSpecShape?` would see `ob0`'s cached `Specs.property` and emit spurious
/// `specWarnings` on `ob1`. With F7 + `selfCheck: true`, `ob1` matches isolated
/// `"target-audit"` byte-for-byte.
#[test]
fn target_session_f7_reach_scoped_lint_exactness() {
    let trusted_model = "prelude\nimport Init.Data.BitVec.Basic\n\
        namespace Trusted.MirAst\n\
        structure Program where\n  \
          bodies : List Nat\n  \
          pointerWidthBits : Nat\n  \
          mirProfileVersion : Nat\n  \
          entryDefId : Nat\n  \
          scope : Nat\n  \
          overflowChecks : Bool\n  \
          panicStrategy : Nat\n  \
          hasLocalPanicHandler : Bool\n\
        end Trusted.MirAst\n\
        namespace Trusted.MirSemantics\n\
        structure Val where\n  raw : Nat\n\
        structure Specs where\n  \
          safety : String → List Val → Prop\n  \
          property : Trusted.MirAst.Program → Prop\n\
        structure Crate where\n  \
          program : Trusted.MirAst.Program\n  \
          specs : Specs\n\
        def UnitTheorem (c : Crate) : Prop :=\n  \
          (c.specs.safety \"\" [] ∨ True) ∧ (c.specs.property c.program ∨ True)\n\
        def CrateTheorem (c : Crate) : Prop :=\n  \
          c.specs.safety \"\" [] ∨ True\n\
        end Trusted.MirSemantics\n";

    let build_f7_fixture = |canonical_root: &str, spec_src: &str, proof_src: &str| {
        let mut f = SessionFixture::new(7, proof_src);
        f.request.modules.clear();
        f.request.canonical_root = canonical_root.into();
        f.set("Trusted.MirSemantics", TargetRole::Model, trusted_model);
        f.set(
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Trusted.MirSemantics\n\
             def Captured.program : Trusted.MirAst.Program :=\n  \
               ⟨[], 64, 1, 0, 0, false, 0, false⟩\n",
        );
        f.set("Spec", TargetRole::Specification, spec_src);
        f.set(
            "Expected",
            TargetRole::Expected,
            &format!(
                "prelude\nimport Trusted.MirSemantics\nimport Captured\nimport Spec\n\
                 def Expected.claim : Prop :=\n  \
                   {canonical_root}\n    \
                     (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n"
            ),
        );
        f.set("Proof", TargetRole::Proof, proof_src);
        f
    };

    // ob0: `UnitTheorem` reaches BOTH `Specs.safety` and `Specs.property`,
    // caching both in `prefixKenv`.
    let f0 = build_f7_fixture(
        "Trusted.MirSemantics.UnitTheorem",
        "prelude\nimport Trusted.MirSemantics\n\
         def Spec.specs : Trusted.MirSemantics.Specs :=\n  \
           ⟨fun _ _ => False, fun _ => True⟩\n",
        "prelude\nimport Expected\n\
         theorem Proof.verify : Expected.claim := ⟨.inr trivial, .inr trivial⟩\n",
    );
    // ob1: `CrateTheorem` reaches ONLY `Specs.safety` (never `Specs.property`).
    let f1 = build_f7_fixture(
        "Trusted.MirSemantics.CrateTheorem",
        "prelude\nimport Trusted.MirSemantics\n\
         def Spec.specs : Trusted.MirSemantics.Specs :=\n  \
           ⟨fun _ _ => False, fun _ => True⟩\n",
        "prelude\nimport Expected\n\
         theorem Proof.verify : Expected.claim := .inr trivial\n",
    );

    let mut c0 = f0.checker();
    let mut c1 = f1.checker();
    let ob0 = c0.prepare_target_session_obligation("ob0_both_fields", &f0.request).unwrap();
    let ob1 = c1.prepare_target_session_obligation("ob1_safety_only", &f1.request).unwrap();

    let iso0 = c0.inspect_target(&f0.request).unwrap();
    let iso1 = c1.inspect_target(&f1.request).unwrap();

    // Non-vacuity check: `ob0` genuinely triggers `unsatisfiable_safety` +
    // `trivial_property`, while isolated `ob1` emits `[]` because
    // `Specs.property` is outside `ob1`'s reach closure.
    assert!(
        iso0["specWarnings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|w| w["code"] == "unsatisfiable_safety"),
        "expected ob0 to trigger unsatisfiable_safety: {iso0}"
    );
    assert_eq!(
        iso1["specWarnings"],
        serde_json::json!([]),
        "expected isolated ob1 to have empty specWarnings: {iso1}"
    );

    let mut session_checker = f0.checker();
    let res = session_checker.inspect_target_session(&[ob0, ob1], true).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs[0]["status"], "ok");
    assert_eq!(obs[1]["status"], "ok");
    assert_eq!(
        canonical_json_bytes(&obs[0]["report"]),
        canonical_json_bytes(&iso0),
        "ob0 session report differs from isolated"
    );
    assert_eq!(
        canonical_json_bytes(&obs[1]["report"]),
        canonical_json_bytes(&iso1),
        "ob1 session report differs from isolated (F7 leak)"
    );
    assert_eq!(obs[1]["report"]["specWarnings"], serde_json::json!([]));
}

/// R2 RSS probe: run a 6-obligation session sharing library, bundled
/// `Trusted.*` model, and bundled `Anneal.*` theory prefixes, verifying all 6
/// obligations pass and measuring peak RSS via `/usr/bin/time -v` when
/// available.
#[test]
fn target_session_r2_rss_probe_multi_obligation() {
    let trusted_model = "prelude\nimport Init.Data.BitVec.Basic\n\
        namespace Trusted.MirSemantics\n\
        structure Crate where\n  \
          program : BitVec 8\n  \
          specs : BitVec 8 → Prop\n\
        def UnitTheorem (c : Crate) : Prop :=\n  \
          c.specs c.program\n\
        end Trusted.MirSemantics\n";
    let anneal_theory = "prelude\nimport Init.Data.BitVec.Lemmas\n\
        theorem Anneal.Shared.bitvec_and_self (x : BitVec 8) : BitVec.and x x = x :=\n  \
          BitVec.and_self\n";

    let count: u8 = 6;
    let mut fixtures = Vec::new();
    let mut checkers = Vec::new();
    let mut obligations = Vec::new();
    for i in 0u8..count {
        let mut f = SessionFixture::new(
            i,
            "prelude\nimport Expected\nimport Anneal.Shared\n\
             theorem Proof.verify : Expected.claim := Anneal.Shared.bitvec_and_self _\n",
        );
        f.request.modules.clear();
        f.set("Trusted.MirSemantics", TargetRole::Model, trusted_model);
        f.set(
            "Captured",
            TargetRole::Capture,
            &format!(
                "prelude\nimport Trusted.MirSemantics\n\
                 def Captured.program : BitVec 8 := BitVec.ofNat 8 {i}\n"
            ),
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            "prelude\nimport Trusted.MirSemantics\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        );
        f.set(
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Trusted.MirSemantics\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
        );
        f.set("Anneal.Shared", TargetRole::Proof, anneal_theory);
        f.set(
            "Proof",
            TargetRole::Proof,
            "prelude\nimport Expected\nimport Anneal.Shared\n\
             theorem Proof.verify : Expected.claim := Anneal.Shared.bitvec_and_self _\n",
        );
        let mut c = f.checker();
        let mut ob = c.prepare_target_session_obligation(format!("ob{i}"), &f.request).unwrap();
        if i < 2 {
            ob.self_check = true;
        }
        fixtures.push(f);
        checkers.push(c);
        obligations.push(ob);
    }

    let mut session_checker = fixtures[0].checker();
    let res = session_checker.inspect_target_session(&obligations, false).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), usize::from(count));
    for (i, entry) in obs.iter().enumerate() {
        assert_eq!(entry["obligationId"], format!("ob{i}"));
        assert_eq!(entry["status"], "ok", "ob{i} failed: {entry}");
    }
    let cache_size = res["prefixCacheSize"].as_u64().unwrap();
    assert!(cache_size > 0, "expected non-empty prefix cache: {res}");

    // Measure actual Lean process peak RSS (`Maximum resident set size`) for
    // 1-obligation vs 6-obligation sessions via `/usr/bin/time -v`.
    let time_bin = Path::new("/usr/bin/time");
    if time_bin.exists() {
        let adm = session_checker.admitted().unwrap();
        let foundation_mods = adm.foundation_modules();
        let foundation_set: std::collections::BTreeSet<&str> =
            foundation_mods.iter().copied().collect();
        let foundation_arts: Vec<Json> = adm
            .artifacts
            .iter()
            .filter(|(k, _)| foundation_set.contains(k.as_str()))
            .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
            .collect();
        let tb_dir = session_checker.stage().join("control");
        let entry_lean = session_checker.stage().join("RssProbeEntry.lean");
        fs::write(&entry_lean, "import TrustedBoundary\n").unwrap();
        let lean_path = format!(
            "{}:{}",
            tb_dir.to_string_lossy(),
            adm.prefix.join("lib/lean").to_string_lossy()
        );

        let measure_rss_kib = |count: usize| -> u64 {
            let ob_jsons: Vec<Json> = obligations[..count]
                .iter()
                .map(|ob| {
                    let arts: Vec<Json> = ob
                        .non_proof_artifacts
                        .iter()
                        .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
                        .collect();
                    let mods: Vec<Json> = ob
                        .request
                        .modules
                        .iter()
                        .map(|m| {
                            serde_json::json!({
                                "module": m.module,
                                "expectedSha256": m.expected_sha256,
                                "role": m.role,
                                "isModule": ob.is_modules[&m.module],
                                "admission": "replayed",
                            })
                        })
                        .collect();
                    let mut m = serde_json::Map::new();
                    m.insert("obligationId".into(), serde_json::json!(ob.obligation_id));
                    m.insert("artifacts".into(), Json::Array(arts));
                    m.insert("libraries".into(), serde_json::json!(ob.libraries));
                    m.insert("graph".into(), serde_json::json!(ob.graph));
                    m.insert("axioms".into(), serde_json::json!(ob.axioms));
                    m.insert(
                        "proofExportPath".into(),
                        serde_json::json!(ob.proof_export_path.to_string_lossy()),
                    );
                    m.insert(
                        "target".into(),
                        serde_json::json!({
                            "modules": mods,
                            "theoremModule": ob.request.theorem_module,
                            "theoremName": ob.request.theorem_name,
                            "expectedModule": ob.request.expected_module,
                            "expectedDeclaration": ob.request.expected_declaration,
                            "canonicalRoot": ob.request.canonical_root,
                            "subjectDeclaration": ob.request.subject_declaration,
                            "specificationDeclaration": ob.request.specification_declaration,
                            "allowSorryInProof": ob.request.allow_sorry_in_proof,
                            "bindings": ob.request.bindings,
                        }),
                    );
                    if let Some(pf_mods) = &ob.spec_preflight_mods {
                        m.insert("specPreflightMods".into(), serde_json::json!(pf_mods));
                    }
                    if let Some(pf_decls) = &ob.spec_preflight_decls {
                        m.insert("specPreflightDecls".into(), serde_json::json!(pf_decls));
                    }
                    Json::Object(m)
                })
                .collect();
            let req = serde_json::json!({
                "mode": "target-session",
                "sysroot": adm.prefix.to_string_lossy(),
                "foundation": foundation_mods,
                "artifacts": foundation_arts,
                "axioms": adm.axioms,
                "selfCheck": false,
                "obligations": ob_jsons,
            });
            let req_path = session_checker.stage().join(format!("rss-req-{count}.json"));
            let res_path = session_checker.stage().join(format!("rss-res-{count}.json"));
            fs::write(&req_path, serde_json::to_vec(&req).unwrap()).unwrap();
            let out = Command::new(time_bin)
                .arg("-v")
                .arg(session_checker.lean())
                .env("LEAN_PATH", &lean_path)
                .args(["-j1", "-M4096", "--run"])
                .arg(&entry_lean)
                .arg(&req_path)
                .arg(&res_path)
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "RSS probe ({count}) failed: {stderr}");
            let rss_line = stderr
                .lines()
                .find(|l| l.contains("Maximum resident set size"))
                .expect("expected Maximum resident set size in /usr/bin/time -v output");
            rss_line
                .rsplit(':')
                .next()
                .unwrap()
                .trim()
                .parse::<u64>()
                .unwrap()
        };

        let rss1_kib = measure_rss_kib(1);
        let rss_n_kib = measure_rss_kib(usize::from(count));
        let rss1_mib = rss1_kib as f64 / 1024.0;
        let rss_n_mib = rss_n_kib as f64 / 1024.0;
        let delta_per_ob_mib =
            (rss_n_kib.saturating_sub(rss1_kib) as f64 / 1024.0) / f64::from(count - 1);
        eprintln!(
            "[real measurement] target-session RSS probe: 1-ob={rss1_mib:.1} MiB, \
             {count}-ob={rss_n_mib:.1} MiB, delta/ob={delta_per_ob_mib:.2} MiB, \
             prefixCacheSize={cache_size}"
        );
        assert!(
            rss_n_mib < 4096.0,
            "{count}-obligation session peak RSS {rss_n_mib:.1} MiB exceeded 4096 MiB session cap"
        );
        assert!(
            delta_per_ob_mib < 512.0,
            "per-obligation RSS growth {delta_per_ob_mib:.2} MiB exceeded 512 MiB sanity bound"
        );
    }
}

/// Rust session wrapper hardening:
/// 1. Smuggling `Proof.olean` under a non-proof artifact key (`"Model"`) is
///    rejected by stage/relpath confinement before the inspector runs.
/// 2. An artifact or proof-export path outside the preparing checker's stage
///    directory is rejected fail-closed.
/// 3. Empty `specPreflightMods` / `specPreflightDecls` (emitted on cache miss)
///    fails closed in `resolveAuthoredSpecDefs`.
/// 4. Forged non-sysroot `.library` modules, tampered admitted graphs, and
///    unexpected non-target artifacts are rejected by `inspect_target_session`.
#[test]
fn target_session_stage_confinement_and_stale_spec_cache_fail_closed() {
    let f = SessionFixture::new(7, VALID_PROOF);
    let mut c = f.checker();
    let base_ob = c.prepare_target_session_obligation("ob_base", &f.request).unwrap();
    let mut session_checker = f.checker();

    // 1. Smuggle `Proof.olean` under the `"Model"` artifact key.
    let mut smuggled = base_ob.clone();
    smuggled.non_proof_artifacts.insert(
        "Model".into(),
        ModuleArtifacts {
            olean_parts: vec![c.stage().join("lib/Proof.olean").to_string_lossy().into_owned()],
            ir_parts: vec![],
        },
    );
    let err = session_checker.inspect_target_session(&[smuggled], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("does not match module Model"),
        "expected module relpath confinement error: {err}"
    );

    // 2. Artifact path escaping the obligation's `stage/lib` directory.
    let mut escaped_art = base_ob.clone();
    escaped_art.non_proof_artifacts.insert(
        "Model".into(),
        ModuleArtifacts {
            olean_parts: vec![f.root.join("Model.olean").to_string_lossy().into_owned()],
            ir_parts: vec![],
        },
    );
    let err = session_checker.inspect_target_session(&[escaped_art], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("escapes obligation stage/lib"),
        "expected stage/lib confinement error: {err}"
    );

    // 3. Proof-export path escaping the obligation's stage directory.
    let mut escaped_export = base_ob.clone();
    escaped_export.proof_export_path = f.root.join("outside-export.json");
    let err = session_checker.inspect_target_session(&[escaped_export], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("escapes obligation stage"),
        "expected proof-export stage confinement error: {err}"
    );

    // 4. Empty spec-preflight metadata (emitted on cache miss) fails closed.
    let mut stale_ob = base_ob.clone();
    stale_ob.obligation_id = "ob_stale_spec".into();
    stale_ob.spec_preflight_mods = Some(Vec::new());
    stale_ob.spec_preflight_decls = Some(Vec::new());
    let res = session_checker.inspect_target_session(&[stale_ob], false).unwrap();
    let entry = &res["obligations"].as_array().unwrap()[0];
    assert_eq!(entry["status"], "rejected");
    assert!(
        entry["message"]
            .as_str()
            .unwrap()
            .contains("unpreflighted specification module Spec"),
        "expected stale spec cache fail-closed rejection: {entry}"
    );

    // 5. TOCTOU digest mismatch on a modified proof-export file fails closed.
    let mut tampered_export_ob = base_ob.clone();
    let alt_export = c.stage().join("tampered-toctou-export.json");
    fs::write(&alt_export, b"{}").unwrap();
    tampered_export_ob.proof_export_path = alt_export;
    let err = session_checker.inspect_target_session(&[tampered_export_ob], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("session proof export digest changed before staging"),
        "expected TOCTOU proof-export digest rejection: {err}"
    );

    // 6. RSS-bounded obligation cap fails closed above
    // `max_session_obligations`.
    let cap = session_checker.max_session_obligations(false);
    assert!(cap >= 1, "expected positive session obligation cap");
    let over_cap: Vec<_> = (0..=cap).map(|_| base_ob.clone()).collect();
    let err = session_checker.inspect_target_session(&over_cap, false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("exceeds RSS-bounded cap"),
        "expected RSS-bounded obligation cap rejection: {err}"
    );

    // 7. Lexical `..` traversal rooted at `sysroot_prefix` and unadmitted
    // sysroot paths (e.g. `Lean/Elab.olean`) cannot bypass stage confinement.
    let sysroot_prefix = c.admitted().unwrap().prefix.clone();
    let proof_olean = c.stage().join("lib/Proof.olean");
    let mut traversal = sysroot_prefix.clone();
    for _ in 0..8 {
        traversal.push("..");
    }
    traversal.push(proof_olean.strip_prefix("/").unwrap());
    let mut traversal_ob = base_ob.clone();
    traversal_ob.non_proof_artifacts.insert(
        "Model".into(),
        ModuleArtifacts {
            olean_parts: vec![traversal.to_string_lossy().into_owned()],
            ir_parts: vec![],
        },
    );
    let err = session_checker.inspect_target_session(&[traversal_ob], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("escapes obligation stage/lib"),
        "expected lexical sysroot traversal rejection: {err}"
    );

    let mut bad_sysroot_ob = base_ob.clone();
    let elab_path = sysroot_prefix.join("lib/lean/Lean/Elab.olean");
    bad_sysroot_ob.non_proof_artifacts.insert(
        "Model".into(),
        ModuleArtifacts {
            olean_parts: vec![elab_path.to_string_lossy().into_owned()],
            ir_parts: vec![],
        },
    );
    let err = session_checker.inspect_target_session(&[bad_sysroot_ob], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("escapes obligation stage/lib"),
        "expected unadmitted sysroot artifact rejection: {err}"
    );

    // 8. Replacing a foundation artifact with a non-sysroot path fails closed.
    let mut forged_found_ob = base_ob.clone();
    forged_found_ob.non_proof_artifacts.insert(
        "Init.Core".into(),
        ModuleArtifacts {
            olean_parts: vec![c.stage().join("lib/Model.olean").to_string_lossy().into_owned()],
            ir_parts: vec![],
        },
    );
    let err = session_checker.inspect_target_session(&[forged_found_ob], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("foundation artifact mismatch for Init.Core"),
        "expected foundation artifact mismatch rejection: {err}"
    );

    // 9. Forged non-sysroot `.library` module cannot be smuggled into
    // `inspect_target_session`.
    let mut forged_lib_ob = base_ob.clone();
    forged_lib_ob.libraries.push("ZZZZPrefixLib".into());
    forged_lib_ob.non_proof_artifacts.insert(
        "ZZZZPrefixLib".into(),
        ModuleArtifacts {
            olean_parts: vec![c.stage().join("lib/Model.olean").to_string_lossy().into_owned()],
            ir_parts: vec![],
        },
    );
    let err = session_checker.inspect_target_session(&[forged_lib_ob], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("unadmitted library module ZZZZPrefixLib"),
        "expected unadmitted library rejection: {err}"
    );

    // 10. Tampering with an admitted foundation graph entry fails closed.
    let mut forged_graph_ob = base_ob.clone();
    forged_graph_ob.graph.insert("Init.Core".into(), Vec::new());
    let err = session_checker.inspect_target_session(&[forged_graph_ob], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("admitted graph mismatch for Init.Core"),
        "expected admitted graph mismatch rejection: {err}"
    );

    // 11. Unexpected non-target artifact fails closed.
    let mut extra_art_ob = base_ob.clone();
    extra_art_ob.non_proof_artifacts.insert(
        "BogusMod".into(),
        ModuleArtifacts {
            olean_parts: vec![c.stage().join("lib/Model.olean").to_string_lossy().into_owned()],
            ir_parts: vec![],
        },
    );
    let err = session_checker.inspect_target_session(&[extra_art_ob], false).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message.contains("unexpected non-target artifact BogusMod"),
        "expected unexpected artifact rejection: {err}"
    );
}

/// Strict structural equality (`Expr.equal`) for `PrefixEnv` and foundation
/// checks:
/// 1. Two obligations with `Trusted.MirSemantics` differing only in
///    `BinderInfo` (`{x : Nat}` vs `(x : Nat)`) or constructor binder name
///    (`program` vs `progRenamed`) are `Expr.eqv`-equal, yet `ob1` must
///    isolate under `sameStrictConstantShape` rather than reusing `ob0`'s
///    cached prefix declaration.
/// 2. A foundation theorem whose header matches (`sameRealizedThmHeader`)
///    while its proof body differs from the session's `baseKenv` must isolate
///    in `"target-session"`.
#[test]
fn target_session_strict_prefix_binder_and_foundation_body_isolation() {
    let model_a = "prelude\nimport Init.Data.BitVec.Basic\n\
        namespace Trusted.MirSemantics\n\
        def tag {x : Nat} : Nat := x\n\
        structure Crate where\n  \
          program : BitVec 8\n  \
          specs : BitVec 8 → Prop\n\
        def UnitTheorem (c : Crate) : Prop :=\n  \
          tag (x := 0) = 0 ∧ c.specs c.program\n\
        end Trusted.MirSemantics\n";
    let model_b = "prelude\nimport Init.Data.BitVec.Basic\n\
        namespace Trusted.MirSemantics\n\
        def tag (x : Nat) : Nat := x\n\
        structure Crate where\n  \
          program : BitVec 8\n  \
          specs : BitVec 8 → Prop\n\
        def UnitTheorem (c : Crate) : Prop :=\n  \
          tag 0 = 0 ∧ c.specs c.program\n\
        end Trusted.MirSemantics\n";
    let model_c = "prelude\nimport Init.Data.BitVec.Basic\n\
        namespace Trusted.MirSemantics\n\
        def tag {x : Nat} : Nat := x\n\
        structure Crate where\n  \
          progRenamed : BitVec 8\n  \
          specs : BitVec 8 → Prop\n\
        def UnitTheorem (c : Crate) : Prop :=\n  \
          tag (x := 0) = 0 ∧ c.specs c.progRenamed\n\
        end Trusted.MirSemantics\n";

    let build_ob = |id: &str, model_src: &str| {
        let mut f = SessionFixture::new(
            7,
            "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
        );
        f.request.modules.clear();
        f.set("Trusted.MirSemantics", TargetRole::Model, model_src);
        f.set(
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Trusted.MirSemantics\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            "prelude\nimport Trusted.MirSemantics\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        );
        f.set(
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Trusted.MirSemantics\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
        );
        f.set(
            "Proof",
            TargetRole::Proof,
            "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
        );
        let mut c = f.checker();
        let ob = c.prepare_target_session_obligation(id, &f.request).unwrap();
        (f, c, ob)
    };

    let (f0, c0, ob0) = build_ob("ob0_implicit_binder", model_a);
    let (_f1, _c1, ob1_binder_info) = build_ob("ob1_default_binder", model_b);
    let (_f2, _c2, ob2_binder_name) = build_ob("ob2_renamed_ctor_field", model_c);

    let mut session_checker = f0.checker();
    let res = session_checker
        .inspect_target_session(&[ob0.clone(), ob1_binder_info, ob2_binder_name], false)
        .unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs[0]["status"], "ok");
    assert_eq!(obs[1]["status"], "isolated", "BinderInfo drift must isolate: {}", obs[1]);
    assert!(
        obs[1]["reason"]
            .as_str()
            .unwrap()
            .contains("prefix constant shape mismatch for Trusted.MirSemantics.tag"),
        "unexpected isolation reason for ob1: {}",
        obs[1]
    );
    assert_eq!(obs[2]["status"], "isolated", "ctor binder-name drift must isolate: {}", obs[2]);
    assert!(
        obs[2]["reason"]
            .as_str()
            .unwrap()
            .contains("prefix constant shape mismatch for Trusted.MirSemantics.Crate.mk"),
        "unexpected isolation reason for ob2: {}",
        obs[2]
    );

    // 2. Foundation body drift with identical theorem header must isolate in
    // `TrustedBoundary.lean` `"target-session"`.
    let adm = c0.admitted().unwrap();
    let tb_dir = session_checker.stage().join("control");
    let lean_path = format!(
        "{}:{}",
        tb_dir.to_string_lossy(),
        adm.prefix.join("lib/lean").to_string_lossy()
    );
    let found_dir = session_checker.stage().join("found-drift");
    fs::create_dir_all(&found_dir).unwrap();
    let found_base = found_dir.join("ZZZZFoundBase.olean");
    let found_alt = found_dir.join("ZZZZFoundAlt.olean");
    let forge_script = found_dir.join("ForgeFoundDrift.lean");
    let forge_src = format!(
        "import Lean\n\
         open Lean in\n\
         def main : IO Unit := do\n  \
           let thmBase : ConstantInfo := .thmInfo {{\n    \
             name := `ZZZZFound.t, levelParams := [],\n    \
             type := .const `True [],\n    \
             value := .letE `_p (.const `True []) (.const `True.intro []) \
               (.const `True.intro []) false,\n    \
             all := [`ZZZZFound.t] }}\n  \
           let thmAlt : ConstantInfo := .thmInfo {{\n    \
             name := `ZZZZFound.t, levelParams := [],\n    \
             type := .const `True [],\n    \
             value := .const `True.intro [],\n    \
             all := [`ZZZZFound.t] }}\n  \
           saveModuleData (System.FilePath.mk {:?}) `ZZZZFound {{\n    \
             isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
             constNames := #[`ZZZZFound.t], constants := #[thmBase],\n    \
             extraConstNames := #[], entries := #[] }}\n  \
           saveModuleData (System.FilePath.mk {:?}) `ZZZZFound {{\n    \
             isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
             constNames := #[`ZZZZFound.t], constants := #[thmAlt],\n    \
             extraConstNames := #[], entries := #[] }}\n",
        found_base.to_string_lossy(),
        found_alt.to_string_lossy(),
    );
    fs::write(&forge_script, &forge_src).unwrap();
    let forge_out = Command::new(session_checker.lean())
        .env("LEAN_PATH", &lean_path)
        .args(["-j1", "-M2048", "--run"])
        .arg(&forge_script)
        .output()
        .unwrap();
    assert!(
        forge_out.status.success(),
        "forge foundation drift failed:\n{}\n{}",
        String::from_utf8_lossy(&forge_out.stdout),
        String::from_utf8_lossy(&forge_out.stderr)
    );

    let mut foundation_mods: Vec<String> =
        adm.foundation_modules().into_iter().map(str::to_owned).collect();
    foundation_mods.push("ZZZZFound".into());
    let mut base_arts: Vec<Json> = adm
        .artifacts
        .iter()
        .filter(|(k, _)| adm.foundation_graph.contains_key(*k))
        .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
        .collect();
    base_arts.push(serde_json::json!(["ZZZZFound", [[found_base.to_string_lossy()], []]]));

    let mut ob_arts: Vec<Json> = ob0
        .non_proof_artifacts
        .iter()
        .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
        .collect();
    ob_arts.push(serde_json::json!(["ZZZZFound", [[found_alt.to_string_lossy()], []]]));
    let mut ob_graph = ob0.graph.clone();
    ob_graph.insert(
        "ZZZZFound".into(),
        vec![ImportEdge {
            module: "Init.Core".into(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        }],
    );
    let ob_mods: Vec<Json> = ob0
        .request
        .modules
        .iter()
        .map(|m| {
            serde_json::json!({
                "module": m.module,
                "expectedSha256": m.expected_sha256,
                "role": m.role,
                "isModule": ob0.is_modules[&m.module],
                "admission": "replayed",
            })
        })
        .collect();
    let req = serde_json::json!({
        "mode": "target-session",
        "sysroot": adm.prefix.to_string_lossy(),
        "foundation": foundation_mods,
        "artifacts": base_arts,
        "axioms": adm.axioms,
        "selfCheck": false,
        "obligations": [{
            "obligationId": "ob_found_body_drift",
            "artifacts": ob_arts,
            "libraries": ob0.libraries,
            "graph": ob_graph,
            "axioms": ob0.axioms,
            "proofExportPath": ob0.proof_export_path.to_string_lossy(),
            "specPreflightMods": ob0.spec_preflight_mods,
            "specPreflightDecls": ob0.spec_preflight_decls,
            "target": {
                "modules": ob_mods,
                "theoremModule": ob0.request.theorem_module,
                "theoremName": ob0.request.theorem_name,
                "expectedModule": ob0.request.expected_module,
                "expectedDeclaration": ob0.request.expected_declaration,
                "canonicalRoot": ob0.request.canonical_root,
                "subjectDeclaration": ob0.request.subject_declaration,
                "specificationDeclaration": ob0.request.specification_declaration,
                "allowSorryInProof": ob0.request.allow_sorry_in_proof,
                "bindings": ob0.request.bindings,
            }
        }],
    });
    let entry_lean = found_dir.join("FoundDriftEntry.lean");
    let req_path = found_dir.join("found-drift-req.json");
    let res_path = found_dir.join("found-drift-res.json");
    fs::write(&entry_lean, "import TrustedBoundary\n").unwrap();
    fs::write(&req_path, serde_json::to_vec(&req).unwrap()).unwrap();
    let run_out = Command::new(session_checker.lean())
        .env("LEAN_PATH", &lean_path)
        .args(["-j1", "-M4096", "--run"])
        .arg(&entry_lean)
        .arg(&req_path)
        .arg(&res_path)
        .output()
        .unwrap();
    assert!(
        run_out.status.success(),
        "foundation drift session failed:\n{}\n{}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    let resp: Json = serde_json::from_str(&fs::read_to_string(&res_path).unwrap()).unwrap();
    let entry = &resp["result"]["obligations"].as_array().unwrap()[0];
    assert_eq!(entry["status"], "isolated", "foundation body drift must isolate: {entry}");
    assert!(
        entry["reason"]
            .as_str()
            .unwrap()
            .contains("foundation constant shape mismatch for ZZZZFound.t"),
        "unexpected foundation isolation reason: {entry}"
    );
}

/// Regression for cached-prefix raw-`UInt64` metadata validation:
/// `ob0` caches `Trusted.MirSemantics.prefixVal := 1337` in `PrefixEnv`.
/// `ob1` supplies a byte-tampered `Trusted.MirSemantics.olean` whose
/// `Expr.lit (.natVal 1337)` has bit 32 of `Expr.data` (`approxDepth`) flipped
/// so `Expr.equal` still returns `true` while `validateConstantsCachedMetadata`
/// fails. `"target-session"` must reject `ob1` (matching isolated
/// `"target-audit"` under `selfCheck: true`) rather than accepting via the
/// cached prefix shape hit.
#[test]
fn target_session_cached_prefix_corrupt_metadata_rejected() {
    let build_ob = |id: &str| {
        let model_src = "prelude\nimport Init.Data.BitVec.Basic\n\
            namespace Trusted.MirSemantics\n\
            def prefixVal : Nat := 1337\n\
            structure Crate where\n  \
              program : BitVec 8\n  \
              specs : BitVec 8 → Prop\n\
            def UnitTheorem (c : Crate) : Prop :=\n  \
              prefixVal = 1337 ∧ c.specs c.program\n\
            end Trusted.MirSemantics\n";
        let proof_src = "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
            theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n";
        let mut f = SessionFixture::new(7, proof_src);
        f.request.modules.clear();
        f.set("Trusted.MirSemantics", TargetRole::Model, model_src);
        f.set(
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Trusted.MirSemantics\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            "prelude\nimport Trusted.MirSemantics\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        );
        f.set(
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Trusted.MirSemantics\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
        );
        f.set("Proof", TargetRole::Proof, proof_src);
        let mut c = f.checker();
        let ob = c.prepare_target_session_obligation(id, &f.request).unwrap();
        (f, c, ob)
    };

    let (f0, _c0, ob0) = build_ob("ob0_clean_prefix");
    let (_f1, mut c1, mut ob1) = build_ob("ob1_corrupt_meta");

    // Flip bit 32 of `Expr.lit (.natVal 1337)`'s `Expr.data` word inside
    // `ob1`'s `Trusted/MirSemantics.olean` (leaving 32-bit hash & AST intact
    // so `Expr.equal` still returns `true`).
    let olean_path = PathBuf::from(&ob1.non_proof_artifacts["Trusted.MirSemantics"].olean_parts[0]);
    let probe_out = c1.stage().join("expr-data-word.txt");
    let probe_script = c1.stage().join("ExprDataProbe.lean");
    run_lean_script(
        &mut c1,
        "expr-data-probe",
        &probe_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let e : Expr := .lit (.natVal 1337)\n  \
               IO.FS.writeFile (System.FilePath.mk {:?}) (toString e.data.toNat)\n",
            probe_out.to_string_lossy(),
        ),
    );
    let data_word: u64 = fs::read_to_string(&probe_out).unwrap().trim().parse().unwrap();
    let needle = data_word.to_le_bytes();
    let flipped = (data_word ^ (1u64 << 32)).to_le_bytes();
    let mut bytes = fs::read(&olean_path).unwrap();
    let mut patched = 0usize;
    let mut pos = 0usize;
    while pos + 8 <= bytes.len() {
        if bytes[pos..pos + 8] == needle {
            bytes[pos..pos + 8].copy_from_slice(&flipped);
            patched += 1;
            pos += 8;
        } else {
            pos += 1;
        }
    }
    assert!(patched >= 1, "expected Expr.data word {data_word} in {}", olean_path.display());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&olean_path, fs::Permissions::from_mode(0o644)).unwrap();
    }
    fs::write(&olean_path, &bytes).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&olean_path, fs::Permissions::from_mode(0o444)).unwrap();
    }
    ob1.refresh_test_digests().unwrap();

    let mut session_checker = f0.checker();
    let res = session_checker.inspect_target_session(&[ob0, ob1], true).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), 2);
    assert_eq!(obs[0]["status"], "ok", "ob0 failed: {}", obs[0]);
    assert_eq!(obs[1]["status"], "rejected", "corrupted prefix metadata must reject: {}", obs[1]);
    assert!(
        obs[1]["message"].as_str().unwrap().contains("cached metadata mismatch"),
        "expected cached metadata mismatch rejection: {}",
        obs[1]
    );
}

/// Regression for foundation `imports` and module-count parity against
/// `PrefixEnv.baseModData`: if top-level `"target-session"` `artifacts`
/// transitively load an extra foundation module `ZZZZFoundExtra` that is absent
/// from an obligation's foundation `ZZZZFound`, the obligation must isolate
/// rather than letting `ZZZZFoundExtra` leak into `baseKenv` / `inReachScope`.
#[test]
fn target_session_foundation_imports_and_module_count_isolation() {
    let f = SessionFixture::new(7, VALID_PROOF);
    let mut c = f.checker();
    let ob0 = c.prepare_target_session_obligation("ob_found_imports", &f.request).unwrap();
    let adm = c.admitted().unwrap().clone();

    let found_dir = c.stage().join("found-imports-drift");
    let extra_olean = found_dir.join("ZZZZFoundExtra.olean");
    let found_base_olean = found_dir.join("base/ZZZZFound.olean");
    let found_ob_olean = found_dir.join("ob/ZZZZFound.olean");
    fs::create_dir_all(found_base_olean.parent().unwrap()).unwrap();
    fs::create_dir_all(found_ob_olean.parent().unwrap()).unwrap();

    let synth_script = found_dir.join("SynthFoundImports.lean");
    run_lean_script(
        &mut c,
        "synth-found-imports",
        &synth_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let extraCi : ConstantInfo := .defnInfo {{\n    \
                 name := `ZZZZFoundExtra.x, levelParams := [],\n    \
                 type := .const `Nat [], value := .lit (.natVal 1),\n    \
                 hints := .abbrev, safety := .safe, all := [`ZZZZFoundExtra.x] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `ZZZZFoundExtra {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[`ZZZZFoundExtra.x], constants := #[extraCi],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `ZZZZFound {{\n    \
                 isModule := false,\n    \
                 imports := #[{{ module := `Init.Core }}, {{ module := `ZZZZFoundExtra }}],\n    \
                 constNames := #[], constants := #[],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `ZZZZFound {{\n    \
                 isModule := false, imports := #[{{ module := `Init.Core }}],\n    \
                 constNames := #[], constants := #[],\n    \
                 extraConstNames := #[], entries := #[] }}\n",
            extra_olean.to_string_lossy(),
            found_base_olean.to_string_lossy(),
            found_ob_olean.to_string_lossy(),
        ),
    );

    let tb_dir = c.stage().join("control");
    let lean_path = format!(
        "{}:{}",
        tb_dir.to_string_lossy(),
        adm.prefix.join("lib/lean").to_string_lossy()
    );

    let mut foundation_mods: Vec<String> =
        adm.foundation_modules().into_iter().map(str::to_owned).collect();
    foundation_mods.push("ZZZZFound".into());
    let mut base_arts: Vec<Json> = adm
        .artifacts
        .iter()
        .filter(|(k, _)| adm.foundation_graph.contains_key(*k))
        .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
        .collect();
    base_arts.push(serde_json::json!(["ZZZZFoundExtra", [[extra_olean.to_string_lossy()], []]]));
    base_arts.push(serde_json::json!(["ZZZZFound", [[found_base_olean.to_string_lossy()], []]]));

    let mut ob_arts: Vec<Json> = ob0
        .non_proof_artifacts
        .iter()
        .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
        .collect();
    ob_arts.push(serde_json::json!(["ZZZZFound", [[found_ob_olean.to_string_lossy()], []]]));
    let mut ob_graph = ob0.graph.clone();
    ob_graph.insert(
        "ZZZZFound".into(),
        vec![ImportEdge {
            module: "Init.Core".into(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        }],
    );
    let ob_mods: Vec<Json> = ob0
        .request
        .modules
        .iter()
        .map(|m| {
            serde_json::json!({
                "module": m.module,
                "role": match m.role {
                    TargetRole::Model => "model",
                    TargetRole::Capture => "capture",
                    TargetRole::Specification => "specification",
                    TargetRole::Expected => "expected",
                    TargetRole::Proof => "proof",
                },
                "isModule": ob0.is_modules.get(&m.module).copied().unwrap_or(false),
                "admission": "replayed",
            })
        })
        .collect();
    let req = serde_json::json!({
        "mode": "target-session",
        "sysroot": adm.prefix.to_string_lossy(),
        "foundation": foundation_mods,
        "artifacts": base_arts,
        "axioms": adm.axioms,
        "selfCheck": false,
        "obligations": [{
            "obligationId": "ob_found_imports_drift",
            "artifacts": ob_arts,
            "libraries": ob0.libraries,
            "graph": ob_graph,
            "axioms": ob0.axioms,
            "proofExportPath": ob0.proof_export_path.to_string_lossy(),
            "specPreflightMods": ob0.spec_preflight_mods,
            "specPreflightDecls": ob0.spec_preflight_decls,
            "target": {
                "modules": ob_mods,
                "theoremModule": ob0.request.theorem_module,
                "theoremName": ob0.request.theorem_name,
                "expectedModule": ob0.request.expected_module,
                "expectedDeclaration": ob0.request.expected_declaration,
                "canonicalRoot": ob0.request.canonical_root,
                "subjectDeclaration": ob0.request.subject_declaration,
                "specificationDeclaration": ob0.request.specification_declaration,
                "allowSorryInProof": ob0.request.allow_sorry_in_proof,
                "bindings": ob0.request.bindings,
            }
        }],
    });
    let entry_lean = found_dir.join("FoundImportsEntry.lean");
    let req_path = found_dir.join("found-imports-req.json");
    let res_path = found_dir.join("found-imports-res.json");
    fs::write(&entry_lean, "import TrustedBoundary\n").unwrap();
    fs::write(&req_path, serde_json::to_vec(&req).unwrap()).unwrap();
    let run_out = Command::new(c.lean())
        .env("LEAN_PATH", &lean_path)
        .args(["-j1", "-M4096", "--run"])
        .arg(&entry_lean)
        .arg(&req_path)
        .arg(&res_path)
        .output()
        .unwrap();
    assert!(
        run_out.status.success(),
        "foundation imports drift session failed:\n{}\n{}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    let resp: Json = serde_json::from_str(&fs::read_to_string(&res_path).unwrap()).unwrap();
    let entry = &resp["result"]["obligations"].as_array().unwrap()[0];
    assert_eq!(entry["status"], "isolated", "foundation imports drift must isolate: {entry}");
    assert!(
        entry["reason"]
            .as_str()
            .unwrap()
            .contains("foundation module inventory mismatch for ZZZZFound"),
        "unexpected foundation isolation reason: {entry}"
    );
}

/// Regression for fresh unpinned `Checker::inspect_target_session`: calling
/// `inspect_target_session` on a fresh unpinned `Checker` must initialize the
/// unpinned sysroot foundation and library closure via `admit_unpinned_sysroot`
/// instead of failing closed on empty `foundation_graph`.
#[test]
fn target_session_unpinned_fresh_checker_succeeds() {
    let f = SessionFixture::new(7, VALID_PROOF);
    let lean_bin = f.checker().lean().to_path_buf();
    let env = f.inner.checker_env().unwrap();

    let mut prep_checker = Checker::new_with_env(&f.root, Some(&lean_bin), env.clone()).unwrap();
    prep_checker.set_use_olean_cache(true);
    prep_checker.set_allow_unpinned_lean(true);
    let ob0 = prep_checker.prepare_target_session_obligation("ob_unpinned", &f.request).unwrap();
    assert!(prep_checker.admitted().unwrap().unpinned, "expected unpinned prep checker");

    let mut fresh_unpinned = Checker::new_with_env(&f.root, Some(&lean_bin), env).unwrap();
    fresh_unpinned.set_use_olean_cache(true);
    fresh_unpinned.set_allow_unpinned_lean(true);
    let res = fresh_unpinned.inspect_target_session(&[ob0], true).unwrap();
    assert!(fresh_unpinned.admitted().unwrap().unpinned, "expected unpinned session checker");
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), 1);
    assert_eq!(obs[0]["status"], "ok", "fresh unpinned session failed: {}", obs[0]);
}

/// Regression for Gate-2 R3 findings:
/// 1. A suffix module (`ZZSuffixModel`, sorting after `Trusted.MirSemantics`)
///    that overwrites a realized theorem `Trusted.MirSemantics.f.eq_1` with a
///    distinct proof body (`sameRealizedThmHeader`) must be classified as
///    suffix via `storedOriginMap` so it never poisons `PrefixEnv` for a
///    subsequent clean obligation `ob1`.
/// 2. Omitting top-level `"artifacts"` in a direct `"target-session"` request
///    must initialize `PrefixEnv` lazily inside the per-obligation try/catch
///    so a malformed `ob0` (missing `"artifacts"`) is attributed as rejected
///    without aborting or poisoning `ob1`.
#[test]
fn target_session_suffix_realized_overwrite_and_omitted_top_artifacts() {
    let model_src = "prelude\nimport Init.Data.BitVec.Basic\n\
        namespace Trusted.MirSemantics\n\
        def f : Nat → Nat\n  \
          | 0 => 0\n  \
          | n + 1 => n\n\
        theorem useEq : f 0 = 0 := f.eq_1\n\
        structure Crate where\n  \
          program : BitVec 8\n  \
          specs : BitVec 8 → Prop\n\
        def UnitTheorem (c : Crate) : Prop :=\n  \
          f 0 = 0 ∧ c.specs c.program\n\
        end Trusted.MirSemantics\n";
    let proof_src = "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
        theorem Proof.verify : Expected.claim :=\n  \
          And.intro Trusted.MirSemantics.f.eq_1 BitVec.and_self\n";

    let build_ob = |id: &str, with_suffix_mod: bool| {
        let mut f = SessionFixture::new(7, proof_src);
        f.request.modules.clear();
        f.set("Trusted.MirSemantics", TargetRole::Model, model_src);
        if with_suffix_mod {
            f.set(
                "ZZSuffixModel",
                TargetRole::Model,
                "prelude\nimport Trusted.MirSemantics\n\
                 def ZZSuffixModel.tag : Nat := 1\n",
            );
        }
        f.set(
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Trusted.MirSemantics\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            "prelude\nimport Trusted.MirSemantics\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        );
        let exp_src = if with_suffix_mod {
            "prelude\nimport Trusted.MirSemantics\nimport ZZSuffixModel\n\
             import Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n"
        } else {
            "prelude\nimport Trusted.MirSemantics\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n"
        };
        f.set("Expected", TargetRole::Expected, exp_src);
        f.set("Proof", TargetRole::Proof, proof_src);
        let mut c = f.checker();
        let ob = c.prepare_target_session_obligation(id, &f.request).unwrap();
        (f, c, ob)
    };

    let (f0, mut c0, mut ob0) = build_ob("ob0_suffix_overwrite", true);
    let (_f1, _c1, ob1_clean) = build_ob("ob1_clean_after_overwrite", false);

    // Rewrite `ob0`'s `ZZSuffixModel.olean` so it also exports realized
    // theorem `Trusted.MirSemantics.f.eq_1` with a distinct proof body
    // (`let _ : True := True.intro; <orig_proof>`), overwriting
    // `Trusted.MirSemantics`'s copy in `env.checked` while keeping
    // `sameRealizedThmHeader` true.
    let suffix_olean = PathBuf::from(&ob0.non_proof_artifacts["ZZSuffixModel"].olean_parts[0]);
    let model_olean =
        PathBuf::from(&ob0.non_proof_artifacts["Trusted.MirSemantics"].olean_parts[0]);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&suffix_olean, fs::Permissions::from_mode(0o644)).unwrap();
    }
    let rewrite_script = c0.stage().join("RewriteSuffixRealized.lean");
    run_lean_script(
        &mut c0,
        "rewrite-suffix-realized",
        &rewrite_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let (mData, _) ← readModuleData (System.FilePath.mk {:?})\n  \
               let some eqCi := mData.constants.find? (·.name == `Trusted.MirSemantics.f.eq_1)\n    \
                 | throw (IO.userError \"missing Trusted.MirSemantics.f.eq_1\")\n  \
               let .thmInfo ti := eqCi\n    \
                 | throw (IO.userError \"expected thmInfo\")\n  \
               let altVal : Expr := .letE `_ov (.const `True []) (.const `True.intro []) ti.value false\n  \
               let altCi : ConstantInfo := .thmInfo {{ ti with value := altVal }}\n  \
               let (sData, _) ← readModuleData (System.FilePath.mk {:?})\n  \
               saveModuleData (System.FilePath.mk {:?}) `ZZSuffixModel {{\n    \
                 isModule := sData.isModule,\n    \
                 imports := sData.imports,\n    \
                 constNames := sData.constNames.push `Trusted.MirSemantics.f.eq_1,\n    \
                 constants := sData.constants.push altCi,\n    \
                 extraConstNames := sData.extraConstNames,\n    \
                 entries := sData.entries }}\n",
            model_olean.to_string_lossy(),
            suffix_olean.to_string_lossy(),
            suffix_olean.to_string_lossy(),
        ),
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&suffix_olean, fs::Permissions::from_mode(0o444)).unwrap();
    }
    ob0.refresh_test_digests().unwrap();

    // Part 1: `ob0` succeeds without poisoning `PrefixEnv`, and `ob1_clean`
    // succeeds with `selfCheck: true`.
    let mut session_checker = f0.checker();
    let res = session_checker.inspect_target_session(&[ob0, ob1_clean.clone()], true).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), 2);
    assert_eq!(obs[0]["status"], "ok", "ob0 should succeed: {}", obs[0]);
    assert_eq!(
        obs[1]["status"], "ok",
        "ob1_clean must not be poisoned by ob0 suffix realized overwrite: {}",
        obs[1]
    );

    // Part 2: Direct `"target-session"` IPC omitting top-level `"artifacts"`
    // with a malformed `ob0` (missing `"artifacts"`) must attribute rejection
    // to `ob0` and still verify `ob1_clean` cleanly.
    let adm = session_checker.admitted().unwrap().clone();
    let tb_dir = session_checker.stage().join("control");
    let lean_path = format!(
        "{}:{}",
        tb_dir.to_string_lossy(),
        adm.prefix.join("lib/lean").to_string_lossy()
    );
    let omit_dir = session_checker.stage().join("omit-top-arts");
    fs::create_dir_all(&omit_dir).unwrap();
    let ob1_arts: Vec<Json> = ob1_clean
        .non_proof_artifacts
        .iter()
        .map(|(k, parts)| serde_json::json!([k, parts.to_wire()]))
        .collect();
    let ob1_mods: Vec<Json> = ob1_clean
        .request
        .modules
        .iter()
        .map(|m| {
            serde_json::json!({
                "module": m.module,
                "role": match m.role {
                    TargetRole::Model => "model",
                    TargetRole::Capture => "capture",
                    TargetRole::Specification => "specification",
                    TargetRole::Expected => "expected",
                    TargetRole::Proof => "proof",
                },
                "isModule": ob1_clean.is_modules.get(&m.module).copied().unwrap_or(false),
                "admission": "replayed",
            })
        })
        .collect();
    let req = serde_json::json!({
        "mode": "target-session",
        "sysroot": adm.prefix.to_string_lossy(),
        "foundation": adm.foundation_modules(),
        "axioms": adm.axioms,
        "selfCheck": false,
        "obligations": [
            {
                "obligationId": "ob0_missing_artifacts",
                "libraries": [],
                "graph": {},
                "proofExportPath": ob1_clean.proof_export_path.to_string_lossy(),
                "target": {
                    "modules": ob1_mods,
                    "theoremModule": ob1_clean.request.theorem_module,
                    "theoremName": ob1_clean.request.theorem_name,
                    "expectedModule": ob1_clean.request.expected_module,
                    "expectedDeclaration": ob1_clean.request.expected_declaration,
                    "canonicalRoot": ob1_clean.request.canonical_root,
                    "subjectDeclaration": ob1_clean.request.subject_declaration,
                    "specificationDeclaration": ob1_clean.request.specification_declaration,
                    "allowSorryInProof": ob1_clean.request.allow_sorry_in_proof,
                    "bindings": ob1_clean.request.bindings,
                }
            },
            {
                "obligationId": "ob1_valid_lazy_base",
                "artifacts": ob1_arts,
                "libraries": ob1_clean.libraries,
                "graph": ob1_clean.graph,
                "axioms": ob1_clean.axioms,
                "proofExportPath": ob1_clean.proof_export_path.to_string_lossy(),
                "specPreflightMods": ob1_clean.spec_preflight_mods,
                "specPreflightDecls": ob1_clean.spec_preflight_decls,
                "target": {
                    "modules": ob1_mods,
                    "theoremModule": ob1_clean.request.theorem_module,
                    "theoremName": ob1_clean.request.theorem_name,
                    "expectedModule": ob1_clean.request.expected_module,
                    "expectedDeclaration": ob1_clean.request.expected_declaration,
                    "canonicalRoot": ob1_clean.request.canonical_root,
                    "subjectDeclaration": ob1_clean.request.subject_declaration,
                    "specificationDeclaration": ob1_clean.request.specification_declaration,
                    "allowSorryInProof": ob1_clean.request.allow_sorry_in_proof,
                    "bindings": ob1_clean.request.bindings,
                }
            }
        ],
    });
    let entry_lean = omit_dir.join("OmitTopArtsEntry.lean");
    let req_path = omit_dir.join("omit-top-arts-req.json");
    let res_path = omit_dir.join("omit-top-arts-res.json");
    fs::write(&entry_lean, "import TrustedBoundary\n").unwrap();
    fs::write(&req_path, serde_json::to_vec(&req).unwrap()).unwrap();
    let run_out = Command::new(session_checker.lean())
        .env("LEAN_PATH", &lean_path)
        .args(["-j1", "-M4096", "--run"])
        .arg(&entry_lean)
        .arg(&req_path)
        .arg(&res_path)
        .output()
        .unwrap();
    assert!(
        run_out.status.success(),
        "omitted top-level artifacts session must not abort on bad ob0:\n{}\n{}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    let resp: Json = serde_json::from_str(&fs::read_to_string(&res_path).unwrap()).unwrap();
    let resp_obs = resp["result"]["obligations"].as_array().unwrap();
    assert_eq!(resp_obs.len(), 2);
    assert_eq!(resp_obs[0]["obligationId"], "ob0_missing_artifacts");
    assert_eq!(resp_obs[0]["status"], "rejected", "bad ob0 should be rejected: {}", resp_obs[0]);
    assert_eq!(resp_obs[1]["obligationId"], "ob1_valid_lazy_base");
    assert_eq!(
        resp_obs[1]["status"], "ok",
        "ob1 should succeed after bad ob0 with omitted top artifacts: {}",
        resp_obs[1]
    );
}

/// Regression for Gate-2 R4 findings on post-`#333` unreached-authored replay:
/// 1. `ob0` defines a reached `structure LocalBox` in `Proof.lean` whose
///    kernel-generated `LocalBox.rec` is not referenced by `Proof.verify`.
///    `inOwnReplayed` must recognize `LocalBox.rec` as generated by `ob0`'s
///    own suffix replay rather than spuriously isolating `ob0`.
/// 2. `ob0` caches prefix constants `Trusted.MirSemantics.innerVal := 0` and
///    `Trusted.MirSemantics.wrapVal := innerVal`. `ob1` does not reach either
///    in `Proof.verify`, changes `innerVal := 1` while keeping `wrapVal`
///    unchanged, and defines an unreached `theorem Proof.goodWrap :
///    Trusted.MirSemantics.wrapVal = 1 := rfl`. The unreached-authored BFS
///    must follow `wrapVal -> innerVal` transitively and isolate `ob1` on
///    `innerVal` rather than falsely rejecting `Proof.goodWrap` against
///    `ob0`'s cached `innerVal := 0`.
#[test]
fn target_session_unreached_authored_transitive_prefix_and_suffix_structure_rec() {
    let build_ob = |id: &str, inner_val: u64, reach_wrap: bool, proof_extra: &str| {
        let model_src = format!(
            "prelude\nimport Init.Data.BitVec.Basic\n\
             namespace Trusted.MirSemantics\n\
             def innerVal : Nat := {inner_val}\n\
             def wrapVal : Nat := innerVal\n\
             structure Crate where\n  \
               program : BitVec 8\n  \
               specs : BitVec 8 → Prop\n\
             def UnitTheorem (c : Crate) : Prop :=\n  \
               c.program.toNat = 7 ∧ c.specs c.program\n\
             end Trusted.MirSemantics\n"
        );
        let proof_src = if reach_wrap {
            format!(
                "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
                 {proof_extra}\n\
                 theorem Proof.verify : Expected.claim :=\n  \
                   let _ := Trusted.MirSemantics.wrapVal\n  \
                   let b : LocalBox := ⟨7⟩\n  \
                   let _ := b.x\n  \
                   And.intro rfl BitVec.and_self\n"
            )
        } else {
            format!(
                "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
                 {proof_extra}\n\
                 theorem Proof.verify : Expected.claim :=\n  \
                   And.intro rfl BitVec.and_self\n"
            )
        };
        let mut f = SessionFixture::new(7, &proof_src);
        f.request.modules.clear();
        f.set("Trusted.MirSemantics", TargetRole::Model, &model_src);
        f.set(
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Trusted.MirSemantics\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            "prelude\nimport Trusted.MirSemantics\n\
             def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        );
        f.set(
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Trusted.MirSemantics\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem\n    \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
        );
        f.set("Proof", TargetRole::Proof, &proof_src);
        let mut c = f.checker();
        let ob = c.prepare_target_session_obligation(id, &f.request).unwrap();
        (f, c, ob)
    };

    let (f0, _c0, ob0) = build_ob(
        "ob0_struct_rec_and_prefix_cache",
        0,
        true,
        "structure LocalBox where\n  x : Nat",
    );
    let (_f1, _c1, ob1) = build_ob(
        "ob1_unreached_transitive_inner_drift",
        1,
        false,
        "theorem Proof.goodWrap : Trusted.MirSemantics.wrapVal = 1 := rfl",
    );

    let mut session_checker = f0.checker();
    let res = session_checker.inspect_target_session(&[ob0, ob1], true).unwrap();
    let obs = res["obligations"].as_array().unwrap();
    assert_eq!(obs.len(), 2);
    assert_eq!(
        obs[0]["status"], "ok",
        "ob0 with reached Proof structure (unreached LocalBox.rec) must not isolate: {}",
        obs[0]
    );
    assert_eq!(
        obs[1]["status"], "isolated",
        "ob1 unreached transitive prefix drift must isolate rather than reject: {}",
        obs[1]
    );
    assert!(
        obs[1]["reason"]
            .as_str()
            .unwrap()
            .contains("unreached authored dependency Trusted.MirSemantics.innerVal collides"),
        "unexpected isolation reason for ob1: {}",
        obs[1]
    );
}
