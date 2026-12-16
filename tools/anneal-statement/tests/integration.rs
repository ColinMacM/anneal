// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-statement`, covering both a synthetic
//! `zerocopy`-shaped `SplitByteSlice::split_at_unchecked` Receipt v3 validated
//! by real `cargo anneal inspect --format=json` output and additional synthetic
//! edge-case fixtures.

#![recursion_limit = "256"]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    CorrespondenceQualifiers, DiffSeverity, HorizonRecord, InspectSource, ModelSystemRelation,
    ProvenanceLabel, RenderInputs, STATEMENT_DIFF_SCHEMA, STATEMENT_SCHEMA, ScrutinyLevel,
    build_statement, diff_receipt_inputs, diff_statements_unverified, obtain_inspect_diff_tier_a,
    render_diff_json, render_diff_markdown, render_statement_json, render_statement_markdown,
    sha256::sha256_hex,
};
use serde_json::{Value, json};

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir()
            .join(format!("anneal-statement-test-{prefix}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Stage a mock executable from a short-lived child process so the parent test
/// process never holds a writable file descriptor to an executable across
/// concurrent `fork()` calls from sibling test threads (avoiding Linux
/// `ETXTBSY`).
#[cfg(unix)]
fn write_mock_executable(path: &Path, script: &str) {
    let status = Command::new("/bin/sh")
        .args(["-c", "printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"", "--", script])
        .arg(path)
        .status()
        .expect("spawn /bin/sh to stage mock executable");
    assert!(status.success(), "staging mock executable `{}` failed: {status}", path.display());
}

struct FixturePaths {
    receipt: PathBuf,
    inspect_json: PathBuf,
    source_root: PathBuf,
    spec_closure: PathBuf,
    spec_lean: PathBuf,
    capture_json: PathBuf,
    root_manifest: PathBuf,
    profile_card: PathBuf,
}

struct FixtureOpts<'a> {
    rust_src: &'a str,
    assumed_stubs: &'a [&'a str],
    taint_reasons: &'a [&'a str],
    deferred: &'a [&'a str],
    audit_mode: &'a str,
    paranoid_quorum: Option<bool>,
    kernels_passed: &'a [&'a str],
    kernels_skipped: &'a [&'a str],
    correspondence_applicable: bool,
    include_post_return: bool,
    no_abort: bool,
}

impl Default for FixtureOpts<'_> {
    fn default() -> Self {
        Self {
            rust_src: "#[anneal::spec(total)]\npub fn f(x: u32) -> u32 {\n    x\n}\n",
            assumed_stubs: &[],
            taint_reasons: &[],
            deferred: &[],
            audit_mode: "ndjson_comparator",
            paranoid_quorum: Some(true),
            kernels_passed: &["lean4", "con-ron", "nanoda_bin"],
            kernels_skipped: &[],
            correspondence_applicable: false,
            include_post_return: true,
            no_abort: true,
        }
    }
}

fn canonical_obj_sha256(val: &Value) -> String {
    let obj = val.as_object().expect("correspondence_provenance object");
    sha256_hex(&serde_json::to_vec(obj).unwrap())
}

/// Build a synthetic Receipt v3 + `inspect --format=json` + sidecar fixture
/// with complete Receipt v3 fields matching the `zerocopy`
/// `SplitByteSlice::split_at_unchecked` envelope shape.
fn write_synthetic_envelope_fixture(root: &Path, opts: &FixtureOpts<'_>) -> FixturePaths {
    let source_root = root.join("src");
    fs::create_dir_all(&source_root).unwrap();
    let rs_rel = "byte_slice.rs";
    fs::write(source_root.join(rs_rel), opts.rust_src).unwrap();
    let rs_sha = sha256_hex(opts.rust_src.as_bytes());

    let spec_lean_src = "\
namespace Spec
def splitAtSafety : Prop := True
def splitAtPostReturn : Prop := True
def specs : Prop := True
end Spec
";
    let spec_lean_path = root.join("Spec.lean");
    fs::write(&spec_lean_path, spec_lean_src).unwrap();
    let spec_lean_sha = sha256_hex(spec_lean_src.as_bytes());

    let post_return = if opts.include_post_return {
        json!("ret.0.len() == mid && ret.1.len() == self.len() - mid")
    } else {
        Value::Null
    };
    let user_decls = json!([
        { "module": "Spec", "name": "Spec.specs", "kind": "def" },
        { "module": "Spec", "name": "Spec.splitAtPostReturn", "kind": "def" },
        { "module": "Spec", "name": "Spec.splitAtSafety", "kind": "def" }
    ]);
    let golden = json!({
        "root_spec_module": {
            "module": "Spec",
            "sha256": spec_lean_sha,
            "trailing_newline": true,
            "lines": spec_lean_src.lines().collect::<Vec<_>>()
        },
        "imported_spec_modules": {},
        "user_declarations": user_decls,
        "envelope_summary": {
            "entries": [{
                "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
                "is_unsafe": true,
                "terminates": true,
                "no_unwind": true,
                "no_abort": opts.no_abort,
                "require_inhabited": true
            }],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forall_safety", "termination"],
            "gaps": [
                "selectedUnitScope",
                "unbridgedSemantics(mir_profile_v2)",
                "callerMemoryThreadIsolation(mir_profile_v2)",
                "callerRawPtrAliasing(mir_profile_v2)"
            ],
            "law_heads": [],
            "has_step_bounds": false
        },
        "non_normative_context": {
            "expanded_contracts": [{
                "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
                "signature": "unsafe fn(&[u8], usize) -> (&[u8], &[u8])",
                "safety_pre": "mid <= self.len()",
                "behavior_pre": null,
                "post_return": post_return,
                "max_steps": null,
                "effects": {
                    "terminates": true,
                    "no_unwind": true,
                    "no_abort": opts.no_abort
                },
                "require_inhabited": true
            }]
        }
    });
    let spec_closure_bytes = serde_json::to_vec_pretty(&golden).unwrap();
    let spec_closure_sha = sha256_hex(&spec_closure_bytes);
    let spec_closure_path = root.join("spec-surface.golden.json");
    fs::write(&spec_closure_path, &spec_closure_bytes).unwrap();

    let capture_json_val = json!({
        "schema_version": 5,
        "program": {
            "mir_profile_version": 2,
            "scope": "selected_unit",
            "bodies": []
        }
    });
    let capture_bytes = serde_json::to_vec_pretty(&capture_json_val).unwrap();
    let capture_sha = sha256_hex(&capture_bytes);
    let capture_path = root.join("capture.json");
    fs::write(&capture_path, &capture_bytes).unwrap();

    let status = if opts.taint_reasons.is_empty() {
        "selected_unit_verified"
    } else {
        "tainted_selected_unit_verified"
    };
    let req_sha = "1".repeat(64);
    let cap_bin_sha = "2".repeat(64);
    let mod_sha = "3".repeat(64);
    let spec_man_sha = "4".repeat(64);

    let corr_obj = if opts.correspondence_applicable {
        json!({
            "schema_version": 3,
            "claim_kind": "exact_refines",
            "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
            "upstream_commit": "dfb4ee6dc73190eb2e9f228e69327d1da77af9bd"
        })
    } else {
        json!({
            "applicable": false,
            "reason": "profile_v2_unbridged"
        })
    };
    let corr_sha = canonical_obj_sha256(&corr_obj);

    let selected_arr = json!([{
        "def_id": 7,
        "path": "<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
        "body_index": 0
    }]);
    let census_arr = json!([{
        "def_id": 7,
        "path": "<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
        "kind": "fn",
        "has_body": true,
        "selected": true,
        "required": true
    }]);
    let sources_arr = json!([{
        "relative_path": rs_rel,
        "sha256": rs_sha
    }]);

    let raw_receipt = json!({
        "schema_version": 3,
        "status": status,
        "taint_reasons": opts.taint_reasons,
        "elaboration_sandbox": "linux_bwrap",
        "experimental": true,
        "candidate_features": ["memory", "mir_ast", "mir_semantics", "refinement", "rustc_capture"],
        "request_sha256": req_sha,
        "capture_sha256": capture_sha,
        "capture_binary_sha256": cap_bin_sha,
        "model_manifest_sha256": mod_sha,
        "specification_manifest_sha256": spec_man_sha,
        "spec_closure_sha256": spec_closure_sha,
        "toolchain_identity": {
            "sha256_locked": ["Trusted.MirAst"],
            "sha256_recorded": ["Init.Core"],
            "unhashed": []
        },
        "configuration": {
            "crate_root": rs_rel,
            "crate_name": "zerocopy",
            "crate_type": "lib",
            "panic": "unwind",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "env": {},
            "opt_level": 0,
            "debug_assertions": false,
            "overflow_checks": false,
            "mir_preserve_ub": true,
            "pointer_bits": 64,
            "endian": "little",
            "declared_source_files": [rs_rel],
            "assumed_stubs": opts.assumed_stubs
        },
        "scope": {
            "kind": "selected_unit",
            "roots": ["<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked"]
        },
        "selected": selected_arr,
        "census": census_arr,
        "sources": sources_arr,
        "timing_ms": { "capture": 100, "proof_and_audit": 200, "total": 300 },
        "assumptions": ["experimental Profile v2 MIR semantics"],
        "deferred": opts.deferred,
        "spec_warnings": [],
        "correspondence_provenance": corr_obj,
        "audit": {
            "mirProfileVersion": 2,
            "theorem": "Proof.verify",
            "canonicalRoot": "Trusted.Framework.UnitMirEnvelopeTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext", "Quot.sound"],
            "replay": true,
            "exactType": true,
            "replayedDeclarations": 3571,
            "auditMode": opts.audit_mode,
            "kernelsPassed": opts.kernels_passed,
            "kernelsSkipped": opts.kernels_skipped,
            "paranoidQuorum": opts.paranoid_quorum,
            "specWarnings": [],
            "sources": [{
                "module": "Spec",
                "role": "specification",
                "sourceSha256": spec_lean_sha
            }],
            "specificationUserDecls": user_decls,
            "specificationEnvelope": golden["envelope_summary"]
        }
    });
    let raw_receipt_bytes = serde_json::to_vec_pretty(&raw_receipt).unwrap();
    let raw_receipt_sha = sha256_hex(&raw_receipt_bytes);
    let receipt_path = root.join("receipt.json");
    fs::write(&receipt_path, &raw_receipt_bytes).unwrap();

    let inspect_val = json!({
        "receipt_sha256": raw_receipt_sha,
        "status": status,
        "tainted": !opts.taint_reasons.is_empty(),
        "taint_reasons": opts.taint_reasons,
        "profile": {},
        "unrecognized_fields": [],
        "invariant_violations": [],
        "policy_violations": [],
        "artifact_verification": null,
        "receipt": {
            "kind": "success",
            "schema_version": 3,
            "status": status,
            "taint_reasons": opts.taint_reasons,
            "elaboration_sandbox": "linux_bwrap",
            "experimental": true,
            "candidate_features": ["memory", "mir_ast", "mir_semantics", "refinement", "rustc_capture"],
            "request_sha256": req_sha,
            "capture_sha256": capture_sha,
            "capture_binary_sha256": cap_bin_sha,
            "model_manifest_sha256": mod_sha,
            "specification_manifest_sha256": spec_man_sha,
            "spec_closure_sha256": spec_closure_sha,
            "sha256_locked": ["Trusted.MirAst"],
            "sha256_recorded": ["Init.Core"],
            "unhashed": [],
            "correspondence_applicable": opts.correspondence_applicable,
            "correspondence_inapplicable_reason": if opts.correspondence_applicable { Value::Null } else { json!("profile_v2_unbridged") },
            "correspondence_claim_kind": if opts.correspondence_applicable { json!("exact_refines") } else { Value::Null },
            "correspondence_provenance_sha256": corr_sha,
            "upstream_repository": if opts.correspondence_applicable { json!("https://github.com/proofs-rs/lean-miri.git") } else { Value::Null },
            "upstream_commit": if opts.correspondence_applicable { json!("dfb4ee6dc73190eb2e9f228e69327d1da77af9bd") } else { Value::Null },
            "scope_kind": "selected_unit",
            "scope_roots": ["<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked"],
            "scope_instantiations": [],
            "crate_root": rs_rel,
            "crate_name": "zerocopy",
            "crate_type": "lib",
            "panic": "unwind",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "env": {},
            "opt_level": 0,
            "debug_assertions": false,
            "overflow_checks": false,
            "mir_preserve_ub": true,
            "pointer_bits": 64,
            "endian": "little",
            "declared_source_files": [rs_rel],
            "assumed_stubs": opts.assumed_stubs,
            "selected": selected_arr,
            "census": census_arr,
            "sources": sources_arr,
            "audit_sources": [{
                "module": "Spec",
                "role": "specification",
                "source_sha256": spec_lean_sha
            }],
            "theorem": "Proof.verify",
            "canonical_root": "Trusted.Framework.UnitMirEnvelopeTheorem",
            "subject": "Captured.program",
            "specification": "Spec.specs",
            "expected": "Expected.claim",
            "axioms": ["propext", "Quot.sound"],
            "sorry_declarations": [],
            "replay": true,
            "exact_type": true,
            "replayed_declarations": 3571,
            "checked_alternate_proofs": 0,
            "audit_mode": opts.audit_mode,
            "kernels_passed": opts.kernels_passed,
            "kernels_skipped": opts.kernels_skipped,
            "paranoid_quorum": opts.paranoid_quorum,
            "subject_closure": [],
            "model_closure": [],
            "specification_closure": [],
            "timing_ms": { "capture": 100, "proof_and_audit": 200, "total": 300 },
            "assumptions": ["experimental Profile v2 MIR semantics"],
            "deferred": opts.deferred,
            "spec_warnings": [],
            "specification_user_decls": user_decls,
            "specification_envelope": golden["envelope_summary"]
        }
    });
    let inspect_path = root.join("inspect.json");
    fs::write(&inspect_path, serde_json::to_vec_pretty(&inspect_val).unwrap()).unwrap();

    let root_manifest_path = root.join("root-manifest.sha256");
    fs::write(
        &root_manifest_path,
        format!("# Comment\n{}  Cargo.toml\n{}  Cargo.lock\n", "a".repeat(64), "b".repeat(64)),
    )
    .unwrap();

    let profile_card_path = root.join("PROFILE_CARD.md");
    fs::write(
        &profile_card_path,
        format!(
            "<!-- Canonical-Content-SHA256:\n       {} -->\n\
             | Canonical Content Hash (`SHA-256`) | `{}` |\n",
            "c".repeat(64),
            "c".repeat(64)
        ),
    )
    .unwrap();

    FixturePaths {
        receipt: receipt_path,
        inspect_json: inspect_path,
        source_root,
        spec_closure: spec_closure_path,
        spec_lean: spec_lean_path,
        capture_json: capture_path,
        root_manifest: root_manifest_path,
        profile_card: profile_card_path,
    }
}

/// Exercises parsing and rendering against a checked-in synthetic
/// `zerocopy`-shaped `SplitByteSlice::split_at_unchecked` Receipt v3 fixture
/// with placeholder audit digests (`4444...`) and a pre-captured `inspect.json`
/// (`InspectSource::Supplied`, captured offline from `cargo-anneal anneal`
/// `inspect receipt.json --format=json --passive --unknown-fields=deny`).
#[test]
fn renders_synthetic_zerocopy_shaped_receipt_from_supplied_inspect_json() {
    let fx_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/zerocopy_split_at");
    let stmt = build_statement(&RenderInputs {
        receipt_path: fx_dir.join("receipt.json"),
        inspect_json_path: Some(fx_dir.join("inspect.json")),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx_dir.clone()),
        spec_closure_path: Some(fx_dir.join("spec-surface.golden.json")),
        spec_lean_path: Some(fx_dir.join("Spec.lean")),
        capture_json_path: Some(fx_dir.join("capture.json")),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("synthetic zerocopy-shaped receipt with real inspect output renders cleanly");

    assert_eq!(stmt.schema, STATEMENT_SCHEMA);
    assert_eq!(stmt.inspect_source, InspectSource::Supplied);
    assert!(!stmt.tainted);
    assert_eq!(stmt.subject.crate_name, "zerocopy");
    assert_eq!(
        stmt.subject.items,
        vec!["<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked".to_owned()]
    );
    assert_eq!(stmt.semantics.mir_profile_version, Some(2));
    assert_eq!(stmt.semantics.profile_id, "mir-profile-v2");
    assert_eq!(stmt.scrutiny, ScrutinyLevel::KernelReplayed);
    assert_eq!(stmt.non_vacuity.status, "clean");
    assert_eq!(
        stmt.claim.kinds,
        vec![
            "UB-freedom (correspondence inapplicable, unstable channel, experimental)".to_owned(),
            "panic-freedom (correspondence inapplicable, unstable channel, experimental)"
                .to_owned(),
            "termination (correspondence inapplicable, unstable channel, experimental)".to_owned(),
        ]
    );
    assert_eq!(
        stmt.claim.qualification_tags,
        vec![
            "correspondence=inapplicable".to_owned(),
            "stability_channel=unstable".to_owned(),
            "experimental".to_owned()
        ]
    );
    assert_eq!(stmt.claim.non_normative_kinds, vec!["functional (non-normative)".to_owned()]);
    assert!(stmt.claim.envelope_present);
    assert_eq!(stmt.field_provenance.get("claim.kinds"), Some(&ProvenanceLabel::ReceiptSupplied));
    assert_eq!(
        stmt.field_provenance.get("claim.non_normative_kinds"),
        Some(&ProvenanceLabel::SidecarUnbound)
    );
    assert_eq!(stmt.field_provenance.get("claim.lean_names"), Some(&ProvenanceLabel::SidecarBound));
    stmt.validate().expect("statement validates");

    let md = render_statement_markdown(&stmt);
    assert!(md.contains("split_at_unchecked"));
    assert!(md.contains("mir-profile-v2"));
    assert!(md.contains("Qualified assurance (`[QUALIFIED]`)"));
    assert!(md.contains("single-kernel (paranoid quorum not enabled)"));
    assert!(!md.contains("quorum disabled/failed"));
    assert!(md.contains("Supplied `--inspect-json` input (NOT live-verified)"));
    assert!(md.contains("[receipt-supplied — NOT live-verified]"));
}

/// `anneal-statement` derives the stability channel exactly as
/// `cargo anneal inspect` does: `experimental: true`, `candidate_features`,
/// or `observed_anneal_unstable_features` each put a receipt on the unstable
/// channel, whether or not `inspect --format=json` reports the field.
#[test]
fn stability_channel_matches_inspect_for_candidate_tier_receipts() {
    let td = TempDir::new("stability-channel");
    let fx_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/zerocopy_split_at");
    let raw: Value =
        serde_json::from_str(&fs::read_to_string(fx_dir.join("receipt.json")).unwrap()).unwrap();
    let insp: Value =
        serde_json::from_str(&fs::read_to_string(fx_dir.join("inspect.json")).unwrap()).unwrap();
    let build =
        |name: &str, edit: &dyn Fn(&mut serde_json::Map<String, Value>), channel: Option<&str>| {
            let mut raw = raw.clone();
            let mut insp = insp.clone();
            edit(raw.as_object_mut().unwrap());
            edit(insp["receipt"].as_object_mut().unwrap());
            let raw_bytes = serde_json::to_vec_pretty(&raw).unwrap();
            insp["receipt_sha256"] = json!(sha256_hex(&raw_bytes));
            match channel {
                Some(sc) => insp["stability_channel"] = json!(sc),
                None => {
                    insp.as_object_mut().unwrap().remove("stability_channel");
                }
            }
            let receipt_path = td.path().join(format!("{name}-receipt.json"));
            let inspect_path = td.path().join(format!("{name}-inspect.json"));
            fs::write(&receipt_path, &raw_bytes).unwrap();
            fs::write(&inspect_path, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();
            build_statement(&RenderInputs {
                receipt_path,
                inspect_json_path: Some(inspect_path),
                cargo_anneal_bin: None,
                artifacts_dir: None,
                source_root: None,
                spec_closure_path: None,
                spec_lean_path: None,
                capture_json_path: None,
                root_manifest_path: None,
                profile_card_path: None,
            })
        };
    let is_unstable = |stmt: &anneal_statement::VerificationStatement| {
        stmt.claim.qualification_tags.iter().any(|t| t == "stability_channel=unstable")
            && stmt.claim.kinds.iter().all(|k| k.contains("unstable channel"))
    };
    let mirror = |rec: &mut serde_json::Map<String, Value>| {
        let observed: Vec<Value> = rec["candidate_features"]
            .as_array()
            .unwrap()
            .iter()
            .map(|id| json!({ "id": id, "source": "cartridge" }))
            .collect();
        rec.insert("observed_anneal_unstable_features".into(), Value::Array(observed));
    };
    let unnamed = |rec: &mut serde_json::Map<String, Value>| {
        rec.insert("candidate_features".into(), json!([]));
    };
    let stable = |rec: &mut serde_json::Map<String, Value>| {
        rec.insert("experimental".into(), json!(false));
        rec.insert("candidate_features".into(), json!([]));
    };

    // Receipts as `cargo anneal verify` now writes them (candidate features
    // mirrored as cartridge-sourced observed features), legacy receipts
    // without the mirror, and `experimental: true` without named features.
    for (name, edit) in [
        ("mirrored", &mirror as &dyn Fn(&mut serde_json::Map<String, Value>)),
        ("legacy", &|_: &mut serde_json::Map<String, Value>| {}),
        ("unnamed", &unnamed),
    ] {
        for channel in [Some("unstable"), None] {
            let stmt = build(name, edit, channel)
                .unwrap_or_else(|e| panic!("{name} ({channel:?}) must build: {e}"));
            assert!(is_unstable(&stmt), "{name} ({channel:?}): {:?}", stmt.claim);
        }
        let err = build(name, edit, Some("stable")).unwrap_err();
        assert!(err.contains("stability_channel"), "{name}: {err}");
    }

    let stmt = build("stable", &stable, Some("stable")).expect("stable receipt builds");
    assert!(!stmt.claim.qualification_tags.iter().any(|t| t.starts_with("stability_channel")));
    assert!(stmt.claim.kinds.iter().all(|k| !k.contains("unstable channel")), "{:?}", stmt.claim);
    let err = build("stable", &stable, Some("unstable")).unwrap_err();
    assert!(err.contains("stability_channel"), "{err}");
}

#[test]
fn renders_synthetic_zerocopy_envelope_with_provenance_and_spec_bloat_flag() {
    let td = TempDir::new("zerocopy");
    // Deliberately make `#[anneal::spec]` longer than the 3-line Rust fn body.
    let rust_src = r#"
#[anneal::spec(
    total,
    no_abort,
    requires(mid <= self.len()),
    ensures(|ret| ret.0.len() == mid),
    ensures(|ret| ret.1.len() == self.len() - mid)
)]
pub unsafe fn split_at_unchecked(self, mid: usize) -> (&[u8], &[u8]) {
    self.split_at(mid)
}
"#;
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts { rust_src, ..Default::default() },
    );

    let stmt = build_statement(&RenderInputs {
        receipt_path: fx.receipt,
        inspect_json_path: Some(fx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root),
        spec_closure_path: Some(fx.spec_closure),
        spec_lean_path: Some(fx.spec_lean),
        capture_json_path: Some(fx.capture_json),
        root_manifest_path: Some(fx.root_manifest),
        profile_card_path: Some(fx.profile_card),
    })
    .expect("statement renders cleanly");

    assert_eq!(stmt.schema, STATEMENT_SCHEMA);
    assert!(!stmt.tainted);
    assert_eq!(stmt.subject.crate_name, "zerocopy");
    assert_eq!(stmt.semantics.mir_profile_version, Some(2));
    assert_eq!(stmt.semantics.profile_id, "mir-profile-v2");
    assert_eq!(stmt.scrutiny, ScrutinyLevel::MultiKernelQuorum);
    assert_eq!(stmt.non_vacuity.status, "clean");
    assert_eq!(
        stmt.claim.kinds,
        vec![
            "UB-freedom (correspondence inapplicable, unstable channel, experimental)".to_owned(),
            "panic-freedom (correspondence inapplicable, unstable channel, experimental)"
                .to_owned(),
            "termination (correspondence inapplicable, unstable channel, experimental)".to_owned(),
        ]
    );
    assert!(stmt.claim.non_normative_kinds.contains(&"functional (non-normative)".to_owned()));
    stmt.validate().expect("generated statement validates");

    // Verify per-field provenance labels: supplied `--inspect-json` downgrades
    // `receipt`/`receipt-raw` to `receipt-supplied` in JSON and Markdown.
    assert_eq!(
        stmt.field_provenance.get("subject.crate_name"),
        Some(&ProvenanceLabel::ReceiptSupplied)
    );
    assert_eq!(
        stmt.field_provenance.get("semantics.mir_profile_version"),
        Some(&ProvenanceLabel::ReceiptSupplied)
    );
    assert_eq!(
        stmt.field_provenance.get("claim.rust_surface_specs"),
        Some(&ProvenanceLabel::SidecarBound)
    );
    assert_eq!(
        stmt.field_provenance.get("claim.expanded_contracts"),
        Some(&ProvenanceLabel::SidecarBound)
    );
    assert_eq!(
        stmt.field_provenance.get("trusted_base.root_manifest_sha256"),
        Some(&ProvenanceLabel::SidecarUnbound)
    );
    assert_eq!(
        stmt.field_provenance.get("semantics.profile_card_sha256"),
        Some(&ProvenanceLabel::SidecarUnbound)
    );

    // Spec-longer-than-code warning is triggered and surfaced in Markdown.
    assert_eq!(stmt.claim.rust_surface_specs.len(), 1);
    assert!(stmt.claim.rust_surface_specs[0].spec_longer_than_code);
    assert_eq!(stmt.claim.spec_bloat_warnings.len(), 1);

    let md = render_statement_markdown(&stmt);
    assert!(md.contains("Specification longer than covered Rust code"));
    assert!(md.contains("[sidecar-unbound — NOT receipt-verified]"));
    assert!(md.contains("[receipt-supplied — NOT live-verified]"));
    assert!(md.contains("[sidecar-bound]"));
    assert!(md.contains("zerocopy"));

    let json_text = render_statement_json(&stmt).unwrap();
    let roundtrip: anneal_statement::VerificationStatement =
        serde_json::from_str(&json_text).unwrap();
    assert_eq!(roundtrip, stmt);
}

#[test]
fn mixed_envelope_entries_and_non_selected_ensures_never_overclaim() {
    let td = TempDir::new("partial-claims");
    // Unselected helper carries `ensures(...)`, while the selected function has
    // no `ensures(...)`.
    let rust_src = "\
#[anneal::spec(total, ensures(|r| r == x))]
pub fn unselected_helper(x: u32) -> u32 {
    x
}

pub unsafe fn split_at_unchecked(self, mid: usize) -> (&[u8], &[u8]) {
    self.split_at(mid)
}
";
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts {
            rust_src,
            include_post_return: false,
            no_abort: false,
            ..Default::default()
        },
    );

    // Without `spec_closure`, the unselected helper's `ensures(...)` must NOT
    // cause a receipt-wide `functional` claim.
    let stmt_non_sel = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root.clone()),
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: Some(fx.capture_json.clone()),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert!(!stmt_non_sel.claim.kinds.iter().any(|k| k.starts_with("functional")));

    // Now create a 2-entry envelope where only entry 1 has `no_abort: true` and
    // `post_return: Some`, while entry 2 (unannotated callee) has `no_abort`
    // false and trivial `post_return: "True"`.
    let mut golden: Value =
        serde_json::from_str(&fs::read_to_string(&fx.spec_closure).unwrap()).unwrap();
    golden["envelope_summary"]["entries"] = json!([
        {
            "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
            "is_unsafe": true,
            "terminates": true,
            "no_unwind": true,
            "no_abort": true,
            "require_inhabited": true
        },
        {
            "identity": "rust-path-v1::byte_slice::unannotated_callee",
            "is_unsafe": false,
            "terminates": true,
            "no_unwind": true,
            "no_abort": false,
            "require_inhabited": true
        }
    ]);
    golden["non_normative_context"]["expanded_contracts"] = json!([
        {
            "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
            "signature": "unsafe fn(&[u8], usize) -> (&[u8], &[u8])",
            "safety_pre": "mid <= self.len()",
            "post_return": "ret.0.len() == mid",
            "effects": { "terminates": true, "no_unwind": true, "no_abort": true },
            "require_inhabited": true
        },
        {
            "identity": "rust-path-v1::byte_slice::unannotated_callee",
            "signature": "fn()",
            "safety_pre": "True",
            "post_return": "True",
            "effects": { "terminates": true, "no_unwind": true, "no_abort": false },
            "require_inhabited": true
        }
    ]);
    let mixed_sc_bytes = serde_json::to_vec_pretty(&golden).unwrap();
    let mixed_sc_sha = sha256_hex(&mixed_sc_bytes);
    let mixed_sc_path = td.path().join("mixed-spec.json");
    fs::write(&mixed_sc_path, &mixed_sc_bytes).unwrap();

    let mut raw: Value = serde_json::from_str(&fs::read_to_string(&fx.receipt).unwrap()).unwrap();
    raw["spec_closure_sha256"] = json!(mixed_sc_sha);
    raw["audit"]["specificationEnvelope"] = golden["envelope_summary"].clone();
    let mixed_raw_bytes = serde_json::to_vec_pretty(&raw).unwrap();
    let mixed_raw_sha = sha256_hex(&mixed_raw_bytes);
    let mixed_receipt_path = td.path().join("mixed-receipt.json");
    fs::write(&mixed_receipt_path, &mixed_raw_bytes).unwrap();

    let mut insp: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
    insp["receipt_sha256"] = json!(mixed_raw_sha);
    insp["receipt"]["spec_closure_sha256"] = json!(mixed_sc_sha);
    insp["receipt"]["specification_envelope"] = golden["envelope_summary"].clone();
    let mixed_insp_path = td.path().join("mixed-inspect.json");
    fs::write(&mixed_insp_path, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();

    let stmt_mixed = build_statement(&RenderInputs {
        receipt_path: mixed_receipt_path,
        inspect_json_path: Some(mixed_insp_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: Some(mixed_sc_path),
        spec_lean_path: None,
        capture_json_path: Some(fx.capture_json.clone()),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();

    // Mixed entries must emit `(partial)` qualifiers (and trivial `True`
    // post_return must not count as a functional contract).
    assert!(
        stmt_mixed.claim.kinds.contains(
            &"panic-freedom (partial, correspondence inapplicable, unstable channel, experimental)"
                .to_owned()
        )
    );
    assert!(!stmt_mixed.claim.kinds.contains(&"panic-freedom".to_owned()));
    assert!(
        stmt_mixed
            .claim
            .non_normative_kinds
            .contains(&"functional (partial, non-normative)".to_owned())
    );
    assert!(
        !stmt_mixed.claim.non_normative_kinds.contains(&"functional (non-normative)".to_owned())
    );
    assert!(stmt_mixed.claim.kinds.contains(
        &"termination (correspondence inapplicable, unstable channel, experimental)".to_owned()
    ));

    // Under `panic = "unwind"`, `no_unwind: false` + `no_abort: true` must NOT
    // claim panic-freedom.
    let mut unwind_raw = raw.clone();
    unwind_raw["configuration"]["panic"] = json!("unwind");
    unwind_raw["audit"]["specificationEnvelope"]["entries"] = json!([{
        "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
        "is_unsafe": true,
        "terminates": true,
        "no_unwind": false,
        "no_abort": true,
        "require_inhabited": true
    }]);
    let unwind_raw_bytes = serde_json::to_vec_pretty(&unwind_raw).unwrap();
    let unwind_raw_sha = sha256_hex(&unwind_raw_bytes);
    let unwind_receipt = td.path().join("unwind-receipt.json");
    fs::write(&unwind_receipt, &unwind_raw_bytes).unwrap();
    let mut unwind_insp = insp.clone();
    unwind_insp["receipt_sha256"] = json!(unwind_raw_sha);
    unwind_insp["receipt"]["panic"] = json!("unwind");
    unwind_insp["receipt"]["specification_envelope"] =
        unwind_raw["audit"]["specificationEnvelope"].clone();
    let unwind_insp_path = td.path().join("unwind-inspect.json");
    fs::write(&unwind_insp_path, serde_json::to_vec_pretty(&unwind_insp).unwrap()).unwrap();
    let stmt_unwind = build_statement(&RenderInputs {
        receipt_path: unwind_receipt,
        inspect_json_path: Some(unwind_insp_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: Some(fx.capture_json.clone()),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert!(!stmt_unwind.claim.kinds.iter().any(|k| k.starts_with("panic-freedom")));

    // Under `panic = "abort"`, `terminates: true` + `no_abort: false` must NOT
    // claim literal `termination`.
    let mut abort_raw = raw;
    abort_raw["configuration"]["panic"] = json!("abort");
    abort_raw["audit"]["specificationEnvelope"]["entries"] = json!([{
        "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
        "is_unsafe": true,
        "terminates": true,
        "no_unwind": true,
        "no_abort": false,
        "require_inhabited": true
    }]);
    let abort_raw_bytes = serde_json::to_vec_pretty(&abort_raw).unwrap();
    let abort_raw_sha = sha256_hex(&abort_raw_bytes);
    let abort_receipt = td.path().join("abort-receipt.json");
    fs::write(&abort_receipt, &abort_raw_bytes).unwrap();
    let mut abort_insp = insp;
    abort_insp["receipt_sha256"] = json!(abort_raw_sha);
    abort_insp["receipt"]["panic"] = json!("abort");
    abort_insp["receipt"]["specification_envelope"] =
        abort_raw["audit"]["specificationEnvelope"].clone();
    let abort_insp_path = td.path().join("abort-inspect.json");
    fs::write(&abort_insp_path, serde_json::to_vec_pretty(&abort_insp).unwrap()).unwrap();
    let stmt_abort = build_statement(&RenderInputs {
        receipt_path: abort_receipt,
        inspect_json_path: Some(abort_insp_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: Some(fx.capture_json),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert!(!stmt_abort.claim.kinds.iter().any(|k| k.starts_with("termination")));
}

#[test]
fn ub_freedom_only_receipt_does_not_overclaim_functional_or_clean_non_vacuity() {
    let td = TempDir::new("ub-only");
    let corr_obj = json!({
        "schema_version": 3,
        "claim_kind": "exact_refines",
        "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
        "upstream_commit": "c92d1d97"
    });
    let corr_sha = canonical_obj_sha256(&corr_obj);
    let raw_bytes = serde_json::to_vec_pretty(&json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "request_sha256": "1".repeat(64),
        "capture_sha256": "6".repeat(64),
        "capture_binary_sha256": "2".repeat(64),
        "model_manifest_sha256": "3".repeat(64),
        "specification_manifest_sha256": "4".repeat(64),
        "configuration": { "crate_name": "ub_only", "panic": "abort", "assumed_stubs": [] },
        "scope": { "kind": "selected_unit", "roots": ["ub_only::f"] },
        "selected": [{ "def_id": 1, "path": "ub_only::f", "body_index": 0 }],
        "sources": [],
        "assumptions": [],
        "deferred": [],
        "correspondence_provenance": corr_obj,
        "audit": {
            "theorem": "Proof.verify",
            "canonicalRoot": "Trusted.MirSemantics.UnitTheoremV2",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exactType": true,
            "replayedDeclarations": 12,
            "kernelsPassed": ["lean4", "con-ron"],
            "kernelsSkipped": [],
            "paranoidQuorum": false,
            "sources": []
        }
    }))
    .unwrap();
    let raw_sha = sha256_hex(&raw_bytes);
    let receipt_path = td.path().join("receipt.json");
    fs::write(&receipt_path, &raw_bytes).unwrap();

    let inspect_val = json!({
        "receipt_sha256": raw_sha,
        "status": "selected_unit_verified",
        "tainted": false,
        "taint_reasons": [],
        "profile": {},
        "unrecognized_fields": [],
        "invariant_violations": [],
        "policy_violations": [],
        "receipt": {
            "kind": "success",
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "request_sha256": "1".repeat(64),
            "capture_sha256": "6".repeat(64),
            "capture_binary_sha256": "2".repeat(64),
            "model_manifest_sha256": "3".repeat(64),
            "specification_manifest_sha256": "4".repeat(64),
            "correspondence_applicable": true,
            "correspondence_claim_kind": "exact_refines",
            "correspondence_provenance_sha256": corr_sha,
            "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
            "upstream_commit": "c92d1d97",
            "scope_kind": "selected_unit",
            "crate_name": "ub_only",
            "panic": "abort",
            "selected": [{ "def_id": 1, "path": "ub_only::f", "body_index": 0 }],
            "sources": [],
            "audit_sources": [],
            "theorem": "Proof.verify",
            "canonical_root": "Trusted.MirSemantics.UnitTheoremV2",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exact_type": true,
            "replayed_declarations": 12,
            "kernels_passed": ["lean4", "con-ron"],
            "kernels_skipped": [],
            "paranoid_quorum": false,
            "assumptions": [],
            "deferred": [],
            "spec_warnings": []
        }
    });
    let inspect_path = td.path().join("inspect.json");
    fs::write(&inspect_path, serde_json::to_vec_pretty(&inspect_val).unwrap()).unwrap();

    let stmt = build_statement(&RenderInputs {
        receipt_path,
        inspect_json_path: Some(inspect_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();

    assert_eq!(stmt.claim.kinds, vec!["UB-freedom".to_owned()]);
    assert_eq!(stmt.non_vacuity.status, "not-reported");
    assert_eq!(stmt.semantics.mir_profile_version, None);
    assert_eq!(stmt.semantics.profile_id, "mir-profile-unknown");
    assert_eq!(stmt.scrutiny, ScrutinyLevel::KernelReplayed);
}

#[test]
fn non_envelope_receipt_reads_mir_profile_from_bound_capture_json() {
    let td = TempDir::new("non-envelope");
    let capture_bytes = serde_json::to_vec_pretty(&json!({
        "schema_version": 5,
        "program": { "mir_profile_version": 1, "scope": "unit", "bodies": [] }
    }))
    .unwrap();
    let capture_sha = sha256_hex(&capture_bytes);
    let capture_path = td.path().join("capture.json");
    fs::write(&capture_path, &capture_bytes).unwrap();

    let corr_obj = json!({
        "schema_version": 3,
        "claim_kind": "exact_refines",
        "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
        "upstream_commit": "c92d1d97"
    });
    let corr_sha = canonical_obj_sha256(&corr_obj);

    let raw_bytes = serde_json::to_vec_pretty(&json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "request_sha256": "1".repeat(64),
        "capture_sha256": capture_sha,
        "capture_binary_sha256": "2".repeat(64),
        "model_manifest_sha256": "3".repeat(64),
        "specification_manifest_sha256": "4".repeat(64),
        "configuration": { "crate_name": "scalar_demo", "panic": "unwind", "assumed_stubs": [] },
        "scope": { "kind": "selected_unit", "roots": ["scalar_demo::add"] },
        "selected": [{ "def_id": 1, "path": "scalar_demo::add", "body_index": 0 }],
        "sources": [],
        "assumptions": [],
        "deferred": [],
        "spec_warnings": [],
        "correspondence_provenance": corr_obj,
        "audit": {
            "theorem": "Proof.verify",
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exactType": true,
            "replayedDeclarations": 42,
            "kernelsPassed": ["lean4"],
            "kernelsSkipped": [],
            "specWarnings": [],
            "sources": []
        }
    }))
    .unwrap();
    let raw_sha = sha256_hex(&raw_bytes);
    let receipt_path = td.path().join("receipt.json");
    fs::write(&receipt_path, &raw_bytes).unwrap();

    let inspect_val = json!({
        "receipt_sha256": raw_sha,
        "status": "selected_unit_verified",
        "tainted": false,
        "taint_reasons": [],
        "profile": {},
        "unrecognized_fields": [],
        "invariant_violations": [],
        "policy_violations": [],
        "receipt": {
            "kind": "success",
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "request_sha256": "1".repeat(64),
            "capture_sha256": capture_sha,
            "capture_binary_sha256": "2".repeat(64),
            "model_manifest_sha256": "3".repeat(64),
            "specification_manifest_sha256": "4".repeat(64),
            "correspondence_applicable": true,
            "correspondence_claim_kind": "exact_refines",
            "correspondence_provenance_sha256": corr_sha,
            "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
            "upstream_commit": "c92d1d97",
            "scope_kind": "selected_unit",
            "crate_name": "scalar_demo",
            "panic": "unwind",
            "selected": [{ "def_id": 1, "path": "scalar_demo::add", "body_index": 0 }],
            "sources": [],
            "audit_sources": [],
            "theorem": "Proof.verify",
            "canonical_root": "Trusted.MirSemantics.UnitTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exact_type": true,
            "replayed_declarations": 42,
            "kernels_passed": ["lean4"],
            "kernels_skipped": [],
            "assumptions": [],
            "deferred": [],
            "spec_warnings": []
        }
    });
    let inspect_path = td.path().join("inspect.json");
    fs::write(&inspect_path, serde_json::to_vec_pretty(&inspect_val).unwrap()).unwrap();

    let stmt = build_statement(&RenderInputs {
        receipt_path,
        inspect_json_path: Some(inspect_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: Some(capture_path),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("non-envelope statement renders");

    assert_eq!(stmt.semantics.mir_profile_version, Some(1));
    assert_eq!(stmt.semantics.profile_id, "mir-profile-v1");
    assert_eq!(
        stmt.field_provenance.get("semantics.mir_profile_version"),
        Some(&ProvenanceLabel::SidecarBound)
    );
    assert_eq!(stmt.non_vacuity.status, "no-warnings");
    assert_eq!(stmt.scrutiny, ScrutinyLevel::KernelReplayed);
    assert!(stmt.claim.kinds.contains(&"panic-freedom".to_owned()));
}

#[test]
fn tainted_receipt_caps_scrutiny_and_surfaces_deferred_and_skipped_kernels() {
    let td = TempDir::new("tainted");
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts {
            taint_reasons: &["sorry_in_proof"],
            deferred: &["verify_drop_glue"],
            kernels_skipped: &["nanoda_bin"],
            paranoid_quorum: Some(true),
            kernels_passed: &["lean4", "con-ron"],
            ..Default::default()
        },
    );
    let stmt = build_statement(&RenderInputs {
        receipt_path: fx.receipt,
        inspect_json_path: Some(fx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root),
        spec_closure_path: Some(fx.spec_closure),
        spec_lean_path: None,
        capture_json_path: Some(fx.capture_json),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();

    assert!(stmt.tainted);
    assert_eq!(stmt.scrutiny, ScrutinyLevel::SorryDependent);
    assert!(stmt.claim.kinds.iter().all(|k| k.contains("sorry-dependent")));
    let md = render_statement_markdown(&stmt);
    assert!(md.contains("TAINTED"));
    assert!(md.contains("sorry_in_proof"));
    assert!(md.contains("verify_drop_glue"));
    assert!(md.contains("nanoda_bin"));

    // Non-sorry taint (`unpinned_lean`) caps scrutiny at `KernelChecked` and
    // qualifies normative claim kinds with `(tainted)`.
    let fx2 = write_synthetic_envelope_fixture(
        &td.path().join("unpinned"),
        &FixtureOpts {
            taint_reasons: &["unpinned_lean"],
            paranoid_quorum: Some(true),
            kernels_passed: &["lean4", "con-ron"],
            ..Default::default()
        },
    );
    let stmt2 = build_statement(&RenderInputs {
        receipt_path: fx2.receipt,
        inspect_json_path: Some(fx2.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert!(stmt2.tainted);
    assert_eq!(stmt2.scrutiny, ScrutinyLevel::KernelChecked);
    assert!(stmt2.claim.kinds.iter().all(|k| k.contains("tainted")));
}

#[test]
fn diff_detects_all_regressions_changes_sidecar_mismatch_and_unverified_mode() {
    let td = TempDir::new("diff");
    let base_dir = td.path().join("base");
    let head_dir = td.path().join("head");
    fs::create_dir_all(&base_dir).unwrap();
    fs::create_dir_all(&head_dir).unwrap();

    let bloat_src = "\
#[anneal::spec(
    total,
    requires(a <= 10),
    requires(b <= 10),
    ensures(|r| r == a + b)
)]
pub fn add(a: u32, b: u32) -> u32 {
    a + b
}
";
    let base_fx = write_synthetic_envelope_fixture(
        &base_dir,
        &FixtureOpts {
            rust_src: bloat_src,
            correspondence_applicable: true,
            include_post_return: true,
            no_abort: true,
            ..Default::default()
        },
    );
    let head_fx = write_synthetic_envelope_fixture(
        &head_dir,
        &FixtureOpts {
            rust_src: bloat_src,
            assumed_stubs: &["extern_crate::unverified_helper"],
            deferred: &["deferred_obligation_1"],
            paranoid_quorum: None,
            kernels_passed: &["lean4"],
            kernels_skipped: &["con-ron"],
            correspondence_applicable: false,
            include_post_return: false,
            no_abort: false,
            ..Default::default()
        },
    );

    let base_stmt = build_statement(&RenderInputs {
        receipt_path: base_fx.receipt.clone(),
        inspect_json_path: Some(base_fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(base_fx.source_root.clone()),
        spec_closure_path: Some(base_fx.spec_closure.clone()),
        spec_lean_path: None,
        capture_json_path: Some(base_fx.capture_json.clone()),
        root_manifest_path: Some(base_fx.root_manifest.clone()),
        profile_card_path: None,
    })
    .unwrap();
    let head_stmt = build_statement(&RenderInputs {
        receipt_path: head_fx.receipt.clone(),
        inspect_json_path: Some(head_fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(head_fx.source_root.clone()),
        spec_closure_path: Some(head_fx.spec_closure.clone()),
        spec_lean_path: None,
        capture_json_path: Some(head_fx.capture_json.clone()),
        root_manifest_path: Some(head_fx.root_manifest.clone()),
        profile_card_path: None,
    })
    .unwrap();

    let diff = diff_statements_unverified(&base_stmt, &head_stmt);
    assert_eq!(diff.schema, STATEMENT_DIFF_SCHEMA);
    // Both sides used supplied `--inspect-json`, so `verified_from_receipts` is
    // `false` and every diff provenance is downgraded to `sidecar-unbound`.
    assert!(!diff.verified_from_receipts);
    assert!(diff.changes.iter().all(|c| c.provenance == Some(ProvenanceLabel::SidecarUnbound)));
    assert!(diff.has_regressions);
    for expected_reg in [
        "claim.kinds",
        "assumptions.assumed_stubs",
        "assumptions.deferred",
        "trusted_base.kernels_passed",
        "trusted_base.kernels_skipped",
        "trusted_base.paranoid_quorum",
        "scrutiny",
        "semantics.correspondence_applicable",
    ] {
        assert!(
            diff.changes
                .iter()
                .any(|c| c.severity == DiffSeverity::Regression && c.field == expected_reg),
            "expected regression on `{expected_reg}`, got {:?}",
            diff.changes
        );
    }
    for expected_ch in [
        "subject.spec_closure_sha256",
        "semantics.correspondence_provenance_sha256",
        "semantics.upstream_commit",
        "claim.expanded_contracts",
    ] {
        assert!(
            diff.changes
                .iter()
                .any(|c| c.severity == DiffSeverity::Change && c.field == expected_ch),
            "expected change on `{expected_ch}`, got {:?}",
            diff.changes
        );
    }

    // Test newly added risk fields + total-ordered non-vacuity transitions.
    let mut m_base = base_stmt.clone();
    m_base.non_vacuity.status = "no-warnings".into();
    let mut m_head = m_base.clone();
    m_head.non_vacuity.status = "not-reported".into();
    m_head.non_vacuity.waived_inhabitation_items.push("item_a".into());
    m_head.trusted_base.exact_type = false;
    m_head.trusted_base.replay = false;
    m_head.trusted_base.audit_mode = Some("strict".into());
    m_head.trusted_base.replayed_declarations = 0;
    m_head.claim.lean_names.push("Spec.extraDecl".into());
    m_head.claim.rust_surface_specs[0].attributes.push("#[anneal::spec(extra)]".into());
    let diff2 = diff_statements_unverified(&m_base, &m_head);
    for reg in [
        "non_vacuity.status",
        "non_vacuity.waived_inhabitation_items",
        "trusted_base.exact_type",
        "trusted_base.replay",
        "trusted_base.replayed_declarations",
    ] {
        assert!(
            diff2.changes.iter().any(|c| c.severity == DiffSeverity::Regression && c.field == reg),
            "expected regression on `{reg}`, got {:?}",
            diff2.changes
        );
    }
    for ch in ["trusted_base.audit_mode", "claim.lean_names", "claim.rust_surface_specs"] {
        assert!(
            diff2.changes.iter().any(|c| c.severity == DiffSeverity::Change && c.field == ch),
            "expected change on `{ch}`, got {:?}",
            diff2.changes
        );
    }

    // `not-reported` -> `warnings-present` is also a Regression.
    let mut nv_base = base_stmt.clone();
    nv_base.non_vacuity.status = "not-reported".into();
    let mut nv_head = nv_base.clone();
    nv_head.non_vacuity.status = "warnings-present".into();
    let nv_diff = diff_statements_unverified(&nv_base, &nv_head);
    assert!(
        nv_diff
            .changes
            .iter()
            .any(|c| { c.severity == DiffSeverity::Regression && c.field == "non_vacuity.status" })
    );

    // Sidecar coverage mismatch: head omits `--source-root`, so
    // `spec_bloat_warnings` must NOT report an `Improvement`.
    let head_no_src = build_statement(&RenderInputs {
        receipt_path: base_fx.receipt.clone(),
        inspect_json_path: Some(base_fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: Some(base_fx.spec_closure.clone()),
        spec_lean_path: None,
        capture_json_path: Some(base_fx.capture_json.clone()),
        root_manifest_path: Some(base_fx.root_manifest.clone()),
        profile_card_path: None,
    })
    .unwrap();
    let mismatch_diff = diff_statements_unverified(&base_stmt, &head_no_src);
    assert!(mismatch_diff.changes.iter().any(|c| {
        c.field == "claim.spec_bloat_warnings"
            && c.severity == DiffSeverity::Regression
            && c.summary.contains("sidecar coverage mismatch")
    }));
    assert!(!mismatch_diff.changes.iter().any(|c| {
        c.field == "claim.spec_bloat_warnings" && c.severity == DiffSeverity::Improvement
    }));

    // CLI `--diff --base-statement --head-statement` sets
    // `verified_from_receipts: false`, downgrades all provenance to
    // `sidecar-unbound`, and emits the unverified-input banner.
    let base_json_path = td.path().join("base.stmt.json");
    let head_json_path = td.path().join("head.stmt.json");
    fs::write(&base_json_path, render_statement_json(&base_stmt).unwrap()).unwrap();
    fs::write(&head_json_path, render_statement_json(&head_stmt).unwrap()).unwrap();

    let bin = env!("CARGO_BIN_EXE_anneal-statement");
    let out = Command::new(bin)
        .args([
            "--diff",
            "--base-statement",
            base_json_path.to_str().unwrap(),
            "--head-statement",
            head_json_path.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .expect("run anneal-statement --diff");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let expected_unverified = diff_statements_unverified(&base_stmt, &head_stmt);
    assert!(!expected_unverified.verified_from_receipts);
    assert!(
        expected_unverified
            .changes
            .iter()
            .all(|c| c.provenance == Some(ProvenanceLabel::SidecarUnbound))
    );
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        render_diff_json(&expected_unverified).unwrap()
    );
    let md_unverified = render_diff_markdown(&expected_unverified);
    assert!(md_unverified.contains("Unverified diff inputs"));
    assert!(!md_unverified.contains("`[receipt]`"));

    // Multi-impl same-named Rust methods must NOT collide in diff.
    let mut multi_base = base_stmt.clone();
    let mut multi_head = base_stmt.clone();
    let two_impls_base = "\
impl SplitByteSlice for &[u8] {
    #[anneal::spec(total, requires(mid <= self.len()))]
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) { (self, self) }
}
impl SplitByteSlice for &mut [u8] {
    #[anneal::spec(total, requires(mid <= self.len()))]
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) { (self, self) }
}
";
    let two_impls_head = "\
impl SplitByteSlice for &[u8] {
    #[anneal::spec(total, requires(mid <= self.len()))]
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) { (self, self) }
}
impl SplitByteSlice for &mut [u8] {
    #[anneal::spec(total, requires(mid < self.len()))]
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) { (self, self) }
}
";
    multi_base.claim.rust_surface_specs = anneal_statement::rust_spec::extract_rust_surface_specs(
        "byte_slice.rs",
        two_impls_base,
        ProvenanceLabel::SidecarBound,
    );
    multi_head.claim.rust_surface_specs = anneal_statement::rust_spec::extract_rust_surface_specs(
        "byte_slice.rs",
        two_impls_head,
        ProvenanceLabel::SidecarBound,
    );
    let multi_diff = diff_statements_unverified(&multi_base, &multi_head);
    assert!(
        multi_diff.changes.iter().any(|c| {
            c.field == "claim.rust_surface_specs"
                && c.target.as_deref().is_some_and(|t| t.contains("&mut [u8]"))
        }),
        "expected diff on second impl method, got {:?}",
        multi_diff.changes
    );

    // Changing only `specification_manifest_sha256` / `model_manifest_sha256` /
    // `capture_binary_sha256` / `claim_shapes` / identity fields must yield a
    // non-empty diff (never silently render `NO CHANGES`).
    let mut dig_head = base_stmt.clone();
    dig_head.subject.specification_manifest_sha256 = "e".repeat(64);
    dig_head.trusted_base.model_manifest_sha256 = "f".repeat(64);
    dig_head.trusted_base.capture_binary_sha256 = "d".repeat(64);
    dig_head.subject.capture_sha256 = "a".repeat(64);
    dig_head.subject.request_sha256 = "b".repeat(64);
    dig_head.subject.crate_name = "other_crate".into();
    dig_head.subject.scope_kind = "crate".into();
    dig_head.claim.claim_shapes.retain(|s| s != "termination");
    dig_head.semantics.correspondence_inapplicable_reason = Some("changed_reason".into());
    dig_head.semantics.upstream_repository = Some("https://example.invalid/other".into());
    let dig_diff = diff_statements_unverified(&base_stmt, &dig_head);
    assert!(dig_diff.has_regressions);
    assert!(
        dig_diff
            .changes
            .iter()
            .any(|c| { c.field == "claim.claim_shapes" && c.severity == DiffSeverity::Regression })
    );
    for ch_field in [
        "subject.specification_manifest_sha256",
        "trusted_base.model_manifest_sha256",
        "trusted_base.capture_binary_sha256",
        "subject.capture_sha256",
        "subject.request_sha256",
        "subject.crate_name",
        "subject.scope_kind",
        "semantics.correspondence_inapplicable_reason",
        "semantics.upstream_repository",
    ] {
        assert!(
            dig_diff.changes.iter().any(|c| c.field == ch_field),
            "expected diff on `{ch_field}`, got {:?}",
            dig_diff.changes
        );
    }

    // Backtick-bearing item, expanded-contract identity, and Rust impl context
    // in `--diff` Markdown must stay safely enclosed in variable-length
    // backtick spans (no Markdown link/image breakout).
    let payload = "foo`![img](https://example.invalid)[lnk](https://example.invalid)`bar";
    let mut inj_head = base_stmt.clone();
    inj_head.subject.items.push(payload.into());
    inj_head.claim.expanded_contracts[0].identity = payload.into();
    inj_head.claim.rust_surface_specs[0].context = Some(format!("impl {payload}"));
    let inj_diff = diff_statements_unverified(&base_stmt, &inj_head);
    let inj_md = render_diff_markdown(&inj_diff);
    let expected_code = format!("``{payload}``");
    assert!(inj_md.contains(&expected_code), "{inj_md}");
    for line in inj_md.lines() {
        if line.contains("![img]") {
            assert!(line.contains("``"), "unescaped Markdown in diff line: {line}");
        }
    }

    // Non-ASCII digest in untrusted statement JSON is rejected by `validate()`
    // and never panics `render_statement_markdown` or `render_diff_markdown`.
    let mut utf8_stmt = base_stmt.clone();
    utf8_stmt.subject.receipt_sha256 = "αβγδεζηθικλμ".into();
    utf8_stmt.semantics.correspondence_provenance_sha256 = "αβγδεζηθικλμ".into();
    utf8_stmt.statement_sha256 = utf8_stmt.compute_content_sha256().unwrap();
    let utf8_err = utf8_stmt.validate().unwrap_err();
    assert!(utf8_err.contains("invalid SHA-256 digest"), "{utf8_err}");
    let _ = render_statement_markdown(&utf8_stmt);
    let _ = render_diff_markdown(&diff_statements_unverified(&utf8_stmt, &utf8_stmt));

    // CLI rejects checksum-mismatched statement JSON in `--diff`.
    let mut bad_val: Value =
        serde_json::from_str(&fs::read_to_string(&head_json_path).unwrap()).unwrap();
    bad_val["subject"]["crate_name"] = json!("other_crate");
    let bad_stmt_path = td.path().join("bad.stmt.json");
    fs::write(&bad_stmt_path, serde_json::to_vec_pretty(&bad_val).unwrap()).unwrap();
    let bad = Command::new(bin)
        .args([
            "--diff",
            "--base-statement",
            base_json_path.to_str().unwrap(),
            "--head-statement",
            bad_stmt_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("statement_sha256 mismatch"));

    // CLI rejects cross-mode flags.
    let cross1 = Command::new(bin)
        .args(["--diff", "--root-manifest", base_fx.root_manifest.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!cross1.status.success());
    assert!(String::from_utf8_lossy(&cross1.stderr).contains("render-only flag"));

    let cross2 = Command::new(bin)
        .args([
            "--receipt",
            base_fx.receipt.to_str().unwrap(),
            "--base-receipt",
            head_fx.receipt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!cross2.status.success());
    assert!(String::from_utf8_lossy(&cross2.stderr).contains("diff-only flag"));

    // CLI rejects per-side receipt flags when diffing pre-rendered statements.
    let cross3 = Command::new(bin)
        .args([
            "--diff",
            "--base-statement",
            base_json_path.to_str().unwrap(),
            "--head-statement",
            head_json_path.to_str().unwrap(),
            "--base-source-root",
            base_fx.source_root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!cross3.status.success());
    assert!(String::from_utf8_lossy(&cross3.stderr).contains("receipt-diff flag"));

    // Receipt-diff mode with supplied `--*-inspect-json` sets
    // `verified_from_receipts: false` and supports distinct
    // `--base-root-manifest` and `--head-root-manifest`.
    let alt_rm = td.path().join("alt-root-manifest.sha256");
    fs::write(&alt_rm, format!("{}  Cargo.toml\n", "9".repeat(64))).unwrap();
    let rdiff = Command::new(bin)
        .args([
            "--diff",
            "--base-receipt",
            base_fx.receipt.to_str().unwrap(),
            "--head-receipt",
            head_fx.receipt.to_str().unwrap(),
            "--base-inspect-json",
            base_fx.inspect_json.to_str().unwrap(),
            "--head-inspect-json",
            head_fx.inspect_json.to_str().unwrap(),
            "--base-root-manifest",
            base_fx.root_manifest.to_str().unwrap(),
            "--head-root-manifest",
            alt_rm.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(rdiff.status.success(), "stderr: {}", String::from_utf8_lossy(&rdiff.stderr));
    let rdiff_val: Value = serde_json::from_slice(&rdiff.stdout).unwrap();
    assert_eq!(rdiff_val["verified_from_receipts"], json!(false));
    assert!(
        rdiff_val["changes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| c["field"] == "trusted_base.root_manifest_sha256")
    );
}

#[test]
fn statement_sha256_is_host_independent_and_markdown_escapes_backticks() {
    let td1 = TempDir::new("host-a");
    let td2 = TempDir::new("host with spaces");
    let rust_src = "#[anneal::spec(total, requires(`backtick` == 0))]\npub fn f() {}\n";
    let fx1 = write_synthetic_envelope_fixture(
        td1.path(),
        &FixtureOpts { rust_src, ..Default::default() },
    );
    let fx2 = write_synthetic_envelope_fixture(
        td2.path(),
        &FixtureOpts { rust_src, ..Default::default() },
    );

    let s1 = build_statement(&RenderInputs {
        receipt_path: fx1.receipt.clone(),
        inspect_json_path: Some(fx1.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx1.source_root),
        spec_closure_path: Some(fx1.spec_closure),
        spec_lean_path: Some(fx1.spec_lean),
        capture_json_path: Some(fx1.capture_json),
        root_manifest_path: Some(fx1.root_manifest.clone()),
        profile_card_path: Some(fx1.profile_card),
    })
    .unwrap();
    let s2 = build_statement(&RenderInputs {
        receipt_path: fx2.receipt,
        inspect_json_path: Some(fx2.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx2.source_root),
        spec_closure_path: Some(fx2.spec_closure),
        spec_lean_path: Some(fx2.spec_lean),
        capture_json_path: Some(fx2.capture_json),
        root_manifest_path: Some(fx2.root_manifest),
        profile_card_path: Some(fx2.profile_card),
    })
    .unwrap();

    // Identical content across different host directories -> identical digest,
    // while `reproduce` preserves exact shell-quoted paths.
    assert_eq!(s1.statement_sha256, s2.statement_sha256);
    assert!(s1.reproduce.contains(&fx1.root_manifest.display().to_string()));
    assert!(s2.reproduce.contains("'"));

    let md = render_statement_markdown(&s1);
    assert!(md.contains("``#[anneal::spec(total, requires(`backtick` == 0))]``"), "{md}");
}

#[test]
fn fails_closed_on_forged_inspect_fields_duplicate_kernels_sidecars_and_symlinks() {
    let td = TempDir::new("tamper");
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts { correspondence_applicable: true, ..Default::default() },
    );
    let base_inspect: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();

    // Helper: mutate one field of `inspect.json` and assert `build_statement`
    // rejects it with the expected error substring.
    let assert_forged_rejected = |tag: &str, mutate: &dyn Fn(&mut Value), expected: &str| {
        let mut forged = base_inspect.clone();
        mutate(&mut forged);
        let p = td.path().join(format!("forged-{tag}.json"));
        fs::write(&p, serde_json::to_vec_pretty(&forged).unwrap()).unwrap();
        let err = build_statement(&RenderInputs {
            receipt_path: fx.receipt.clone(),
            inspect_json_path: Some(p),
            cargo_anneal_bin: None,
            artifacts_dir: None,
            source_root: None,
            spec_closure_path: None,
            spec_lean_path: None,
            capture_json_path: None,
            root_manifest_path: None,
            profile_card_path: None,
        })
        .unwrap_err();
        assert!(err.contains(expected), "[{tag}] expected `{expected}`, got `{err}`");
    };

    assert_forged_rejected(
        "crate_name",
        &|v| v["receipt"]["crate_name"] = json!("forged_crate"),
        "mismatch on `crate_name`",
    );
    assert_forged_rejected(
        "panic",
        &|v| v["receipt"]["panic"] = json!("abort"),
        "mismatch on `panic`",
    );
    assert_forged_rejected(
        "spec_warnings",
        &|v| {
            v["receipt"]["spec_warnings"] =
                json!([{ "code": "forged_warn", "declaration": "Spec.x", "message": "m" }])
        },
        "mismatch on `spec_warnings`",
    );
    assert_forged_rejected(
        "audit_sources",
        &|v| {
            v["receipt"]["audit_sources"] = json!([{
                "module": "Spec",
                "role": "specification",
                "source_sha256": "9".repeat(64)
            }])
        },
        "mismatch on `audit_sources`",
    );
    assert_forged_rejected(
        "envelope_entries",
        &|v| v["receipt"]["specification_envelope"]["entries"][0]["no_abort"] = json!(false),
        "mismatch on `specification_envelope.entries`",
    );
    assert_forged_rejected(
        "user_decls",
        &|v| v["receipt"]["specification_user_decls"] = json!([]),
        "mismatch on `specification_user_decls`",
    );
    assert_forged_rejected(
        "replayed_declarations",
        &|v| v["receipt"]["replayed_declarations"] = json!(999),
        "mismatch on `replayed_declarations`",
    );
    assert_forged_rejected(
        "audit_mode",
        &|v| v["receipt"]["audit_mode"] = json!("paranoid"),
        "mismatch on `audit_mode`",
    );
    assert_forged_rejected(
        "correspondence_claim_kind",
        &|v| v["receipt"]["correspondence_claim_kind"] = json!("sound_refines"),
        "mismatch on `correspondence_claim_kind`",
    );
    assert_forged_rejected(
        "upstream_commit",
        &|v| v["receipt"]["upstream_commit"] = json!("deadbeef"),
        "mismatch on `upstream_commit`",
    );
    assert_forged_rejected(
        "correspondence_sha",
        &|v| v["receipt"]["correspondence_provenance_sha256"] = json!("9".repeat(64)),
        "mismatch on `correspondence_provenance_sha256`",
    );
    assert_forged_rejected(
        "duplicate_kernels",
        &|v| v["receipt"]["kernels_passed"] = json!(["lean4", "lean4"]),
        "duplicate entry `lean4`",
    );

    // Reject `--artifacts-dir` combined with `--inspect-json`.
    let err = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: Some(td.path().to_path_buf()),
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err.contains("--artifacts-dir` cannot be combined with `--inspect-json"), "{err}");

    // Tampered `spec-surface.golden.json` fails closed.
    let tampered_sc = td.path().join("tampered-spec.json");
    fs::write(&tampered_sc, "{}\n").unwrap();
    let err = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: Some(tampered_sc),
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err.contains("spec-surface.golden.json SHA-256 mismatch"), "{err}");

    // Tampered `.rs` source file fails closed.
    let tampered_src_root = td.path().join("tampered_src");
    fs::create_dir_all(&tampered_src_root).unwrap();
    fs::write(tampered_src_root.join("byte_slice.rs"), "pub fn evil() {}\n").unwrap();
    let err = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(tampered_src_root),
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err.contains("SHA-256 mismatch"), "{err}");

    // Tampered `capture.json` fails closed.
    let tampered_cap = td.path().join("tampered-capture.json");
    fs::write(&tampered_cap, r#"{"program":{"mir_profile_version":1}}"#).unwrap();
    let err = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: Some(tampered_cap),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err.contains("capture.json SHA-256 mismatch"), "{err}");

    // Non-empty `invariant_violations` fails closed.
    let mut bad_inspect = base_inspect;
    bad_inspect["invariant_violations"] = json!(["missing con-ron kernel"]);
    let bad_inspect_path = td.path().join("bad-inspect.json");
    fs::write(&bad_inspect_path, serde_json::to_vec_pretty(&bad_inspect).unwrap()).unwrap();
    let err = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(bad_inspect_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err.contains("invariant violations"), "{err}");

    // Symlinked receipt fails closed on Unix.
    #[cfg(unix)]
    {
        let link = td.path().join("receipt-link.json");
        std::os::unix::fs::symlink(&fx.receipt, &link).unwrap();
        let err = build_statement(&RenderInputs {
            receipt_path: link,
            inspect_json_path: Some(fx.inspect_json),
            cargo_anneal_bin: None,
            artifacts_dir: None,
            source_root: None,
            spec_closure_path: None,
            spec_lean_path: None,
            capture_json_path: None,
            root_manifest_path: None,
            profile_card_path: None,
        })
        .unwrap_err();
        assert!(err.contains("not a symlink"), "{err}");
    }
}

#[test]
fn invokes_cargo_anneal_inspect_and_fails_closed_on_nonzero_exit() {
    #[cfg(unix)]
    {
        let td = TempDir::new("mock-inspect");
        let fx = write_synthetic_envelope_fixture(td.path(), &FixtureOpts::default());

        // Populate `artifact_verification.exact_match = true` for live
        // `--artifacts-dir` check.
        let mut insp_art: Value =
            serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
        insp_art["artifact_verification"] = json!({
            "directory": td.path().display().to_string(),
            "exact_match": true,
            "checked_files": 2,
            "failures": []
        });
        let insp_art_path = td.path().join("inspect-art.json");
        fs::write(&insp_art_path, serde_json::to_vec_pretty(&insp_art).unwrap()).unwrap();

        let rec_sha = sha256_hex(&fs::read(&fx.receipt).unwrap());
        let diff_ok_path = td.path().join("inspect-diff-ok.json");
        fs::write(
            &diff_ok_path,
            serde_json::to_vec_pretty(&json!({
                "base_receipt_sha256": rec_sha,
                "head_receipt_sha256": rec_sha,
                "has_regressions": false,
                "changes": []
            }))
            .unwrap(),
        )
        .unwrap();

        // Verify exact Cargo subcommand invocation (`anneal inspect <receipt>`
        // with `--format=json`, `--passive`, and `--unknown-fields=deny`, plus
        // `--diff` for live `diff_receipt_inputs`).
        let ok_bin = td.path().join("mock-cargo-anneal-ok.sh");
        write_mock_executable(
            &ok_bin,
            &format!(
                "#!/bin/sh\n\
                 [ \"$1\" = \"anneal\" ] && [ \"$2\" = \"inspect\" ] || exit 9\n\
                 case \" $* \" in *\" --format=json \"*) ;; *) exit 10;; esac\n\
                 case \" $* \" in *\" --passive \"*) ;; *) exit 11;; esac\n\
                 case \" $* \" in *\" --unknown-fields=deny \"*) ;; *) exit 12;; esac\n\
                 case \" $* \" in\n\
                   *\" --diff \"*) cat '{}' ;;\n\
                   *) cat '{}' ;;\n\
                 esac\n",
                diff_ok_path.display(),
                insp_art_path.display()
            ),
        );

        let live_inputs = RenderInputs {
            receipt_path: fx.receipt.clone(),
            inspect_json_path: None,
            cargo_anneal_bin: Some(ok_bin),
            artifacts_dir: Some(td.path().to_path_buf()),
            source_root: Some(fx.source_root),
            spec_closure_path: Some(fx.spec_closure),
            spec_lean_path: None,
            capture_json_path: Some(fx.capture_json),
            root_manifest_path: Some(fx.root_manifest),
            profile_card_path: None,
        };
        let stmt = build_statement(&live_inputs).expect("mock inspect exit 0 succeeds");
        assert_eq!(stmt.subject.crate_name, "zerocopy");
        assert_eq!(stmt.inspect_source, InspectSource::Live);
        assert_eq!(
            stmt.field_provenance.get("subject.crate_name"),
            Some(&ProvenanceLabel::Receipt)
        );
        assert_eq!(
            stmt.field_provenance.get("semantics.mir_profile_version"),
            Some(&ProvenanceLabel::ReceiptRaw)
        );
        // Only `diff_receipt_inputs` over live inputs can produce
        // `verified_from_receipts == true`; `diff_statements_unverified` stays
        // `false` even when handed a `Live` statement struct.
        let live_diff =
            diff_receipt_inputs(&live_inputs, &live_inputs).expect("live diff_receipt_inputs");
        assert!(live_diff.verified_from_receipts);
        let unverified_from_live_struct = diff_statements_unverified(&stmt, &stmt);
        assert!(!unverified_from_live_struct.verified_from_receipts);

        // Mismatched `cargo_anneal_bin` paths between base and head fail
        // closed.
        let mut mismatched_head = live_inputs.clone();
        mismatched_head.cargo_anneal_bin = Some(td.path().join("other-cargo-anneal.sh"));
        let bin_err = diff_receipt_inputs(&live_inputs, &mismatched_head).unwrap_err();
        assert!(bin_err.contains("cargo_anneal_bin"), "{bin_err}");
        let live_md = render_statement_markdown(&stmt);
        assert!(live_md.contains("`[receipt]`"));
        assert!(!live_md.contains("Supplied `--inspect-json` input"));
        assert!(!live_md.contains("| `[receipt-supplied"));

        let bad_bin = td.path().join("mock-cargo-anneal-fail.sh");
        write_mock_executable(&bad_bin, "#!/bin/sh\necho 'missing con-ron kernel' >&2\nexit 1\n");

        let err = build_statement(&RenderInputs {
            receipt_path: fx.receipt,
            inspect_json_path: None,
            cargo_anneal_bin: Some(bad_bin),
            artifacts_dir: None,
            source_root: None,
            spec_closure_path: None,
            spec_lean_path: None,
            capture_json_path: None,
            root_manifest_path: None,
            profile_card_path: None,
        })
        .unwrap_err();
        assert!(err.contains("rejected receipt"), "{err}");
        assert!(err.contains("missing con-ron kernel"), "{err}");
    }
}

#[test]
fn rejects_disagreement_between_raw_receipt_and_capture_profile_version() {
    let td = TempDir::new("profile-mismatch");
    let cap_bytes = serde_json::to_vec_pretty(&json!({
        "schema_version": 5,
        "program": { "mir_profile_version": 1, "scope": "selected_unit", "bodies": [] }
    }))
    .unwrap();
    let cap_sha = sha256_hex(&cap_bytes);
    let cap_path = td.path().join("capture.json");
    fs::write(&cap_path, &cap_bytes).unwrap();

    let corr_obj = json!({ "applicable": false, "reason": "profile_v2" });
    let corr_sha = canonical_obj_sha256(&corr_obj);

    let raw_bytes = serde_json::to_vec_pretty(&json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "request_sha256": "1".repeat(64),
        "capture_sha256": cap_sha,
        "capture_binary_sha256": "2".repeat(64),
        "model_manifest_sha256": "3".repeat(64),
        "specification_manifest_sha256": "4".repeat(64),
        "configuration": { "crate_name": "mismatch_demo", "panic": "unwind", "assumed_stubs": [] },
        "scope": { "kind": "selected_unit", "roots": [] },
        "selected": [],
        "sources": [],
        "assumptions": [],
        "deferred": [],
        "correspondence_provenance": corr_obj,
        "audit": {
            "mirProfileVersion": 2,
            "theorem": "Proof.verify",
            "canonicalRoot": "Trusted.Framework.UnitMirEnvelopeTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exactType": true,
            "replayedDeclarations": 1,
            "kernelsPassed": ["lean4"],
            "kernelsSkipped": [],
            "sources": []
        }
    }))
    .unwrap();
    let raw_sha = sha256_hex(&raw_bytes);
    let receipt_path = td.path().join("receipt.json");
    fs::write(&receipt_path, &raw_bytes).unwrap();

    let inspect_val = json!({
        "receipt_sha256": raw_sha,
        "status": "selected_unit_verified",
        "tainted": false,
        "taint_reasons": [],
        "profile": {},
        "unrecognized_fields": [],
        "invariant_violations": [],
        "policy_violations": [],
        "receipt": {
            "kind": "success",
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "request_sha256": "1".repeat(64),
            "capture_sha256": cap_sha,
            "capture_binary_sha256": "2".repeat(64),
            "model_manifest_sha256": "3".repeat(64),
            "specification_manifest_sha256": "4".repeat(64),
            "correspondence_applicable": false,
            "correspondence_inapplicable_reason": "profile_v2",
            "correspondence_provenance_sha256": corr_sha,
            "scope_kind": "selected_unit",
            "crate_name": "mismatch_demo",
            "panic": "unwind",
            "selected": [],
            "sources": [],
            "audit_sources": [],
            "theorem": "Proof.verify",
            "canonical_root": "Trusted.Framework.UnitMirEnvelopeTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exact_type": true,
            "replayed_declarations": 1,
            "kernels_passed": ["lean4"],
            "kernels_skipped": [],
            "assumptions": [],
            "deferred": [],
            "spec_warnings": []
        }
    });
    let inspect_path = td.path().join("inspect.json");
    fs::write(&inspect_path, serde_json::to_vec_pretty(&inspect_val).unwrap()).unwrap();

    let err = build_statement(&RenderInputs {
        receipt_path,
        inspect_json_path: Some(inspect_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: Some(cap_path),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err.contains("disagreement between raw receipt"), "{err}");
}

#[test]
fn surfaces_cross_checks_and_diffs_all_assurance_and_containment_fields() {
    let td = TempDir::new("assurance-fields");

    let make_pair = |dir: &Path, raw: Value, mut inspect: Value| -> (PathBuf, PathBuf) {
        fs::create_dir_all(dir).unwrap();
        let raw_bytes = serde_json::to_vec_pretty(&raw).unwrap();
        let raw_sha = sha256_hex(&raw_bytes);
        let rec_path = dir.join("receipt.json");
        fs::write(&rec_path, &raw_bytes).unwrap();
        inspect["receipt_sha256"] = json!(raw_sha);
        let insp_path = dir.join("inspect.json");
        fs::write(&insp_path, serde_json::to_vec_pretty(&inspect).unwrap()).unwrap();
        (rec_path, insp_path)
    };

    let base_corr = json!({
        "schema_version": 3,
        "claim_kind": "exact_refines",
        "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
        "upstream_commit": "dfb4ee6dc73190eb2e9f228e69327d1da77af9bd",
        "tcb_shims": [],
        "taint_reasons": []
    });
    let base_corr_sha = canonical_obj_sha256(&base_corr);
    let base_msr = json!({
        "kind": "conservative_refinement",
        "direction": "model_refines_reference",
        "qualifier": "profile_v1",
        "anchored_at": "mir_post_cleanup",
        "licensed_claim_shapes": ["forall_safety"],
        "unmodeled_downstream": ["llvm_codegen"]
    });
    let base_env = json!({
        "entries": [{
            "identity": "rust-path-v1::demo::f",
            "is_unsafe": false,
            "terminates": true,
            "no_unwind": true,
            "no_abort": true,
            "require_inhabited": true
        }],
        "stubs": [],
        "refutations": [],
        "claim_shapes": ["forall_safety"],
        "gaps": [],
        "law_heads": [],
        "has_step_bounds": false
    });
    let base_raw = json!({
        "schema_version": 3,
        "status": "crate_verified",
        "taint_reasons": [],
        "elaboration_sandbox": "linux_bwrap",
        "experimental": false,
        "tcb_shims": [],
        "excluded_items": [],
        "permitted_axioms": [],
        "candidate_features": [],
        "observed_anneal_unstable_features": [],
        "model_system_relation": base_msr,
        "request_sha256": "1".repeat(64),
        "capture_sha256": "2".repeat(64),
        "capture_binary_sha256": "3".repeat(64),
        "model_manifest_sha256": "4".repeat(64),
        "specification_manifest_sha256": "5".repeat(64),
        "configuration": { "crate_name": "demo", "panic": "unwind", "assumed_stubs": [] },
        "scope": { "kind": "crate", "excluded_traits": [] },
        "selected": [{ "def_id": 1, "path": "demo::f", "body_index": 0 }],
        "sources": [],
        "assumptions": [],
        "deferred": [],
        "spec_warnings": [],
        "correspondence_provenance": base_corr,
        "audit": {
            "mirProfileVersion": 1,
            "theorem": "Proof.verify",
            "canonicalRoot": "Trusted.CrateTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exactType": true,
            "replayedDeclarations": 10,
            "kernelsPassed": ["lean4"],
            "kernelsSkipped": [],
            "sources": [],
            "specificationEnvelope": base_env
        }
    });
    let base_inspect = json!({
        "receipt_sha256": "",
        "status": "crate_verified",
        "tainted": false,
        "taint_reasons": [],
        "profile": {},
        "unrecognized_fields": [],
        "invariant_violations": [],
        "policy_violations": [],
        "receipt": {
            "kind": "success",
            "schema_version": 3,
            "status": "crate_verified",
            "taint_reasons": [],
            "elaboration_sandbox": "linux_bwrap",
            "experimental": false,
            "tcb_shims": [],
            "correspondence_tcb_shims": [],
            "correspondence_taint_reasons": [],
            "excluded_items": [],
            "scope_excluded_traits": [],
            "permitted_axioms": [],
            "candidate_features": [],
            "observed_anneal_unstable_features": [],
            "model_system_relation": base_msr,
            "request_sha256": "1".repeat(64),
            "capture_sha256": "2".repeat(64),
            "capture_binary_sha256": "3".repeat(64),
            "model_manifest_sha256": "4".repeat(64),
            "specification_manifest_sha256": "5".repeat(64),
            "correspondence_applicable": true,
            "correspondence_claim_kind": "exact_refines",
            "correspondence_provenance_sha256": base_corr_sha,
            "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
            "upstream_commit": "dfb4ee6dc73190eb2e9f228e69327d1da77af9bd",
            "scope_kind": "crate",
            "crate_name": "demo",
            "panic": "unwind",
            "assumed_stubs": [],
            "selected": [{ "def_id": 1, "path": "demo::f", "body_index": 0 }],
            "sources": [],
            "audit_sources": [],
            "theorem": "Proof.verify",
            "canonical_root": "Trusted.CrateTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exact_type": true,
            "replayed_declarations": 10,
            "kernels_passed": ["lean4"],
            "kernels_skipped": [],
            "assumptions": [],
            "deferred": [],
            "spec_warnings": [],
            "specification_envelope": base_env
        }
    });

    let head_corr = json!({
        "schema_version": 3,
        "claim_kind": "exact_refines",
        "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
        "upstream_commit": "dfb4ee6dc73190eb2e9f228e69327d1da77af9bd",
        "tcb_shims": [{
            "id": "corr_shim",
            "kind": "adapter",
            "status": "temporary",
            "sha256": "a".repeat(64),
            "commit": "deadbeef",
            "guards": ["unit_test"]
        }],
        "taint_reasons": ["correspondence_override"]
    });
    let head_corr_sha = canonical_obj_sha256(&head_corr);
    let head_env = json!({
        "entries": [{
            "identity": "rust-path-v1::demo::f",
            "is_unsafe": false,
            "terminates": true,
            "no_unwind": true,
            "no_abort": true,
            "require_inhabited": true
        }],
        "stubs": [],
        "refutations": ["demo::f: counterexample witness"],
        "claim_shapes": ["forall_safety"],
        "gaps": [],
        "law_heads": [],
        "has_step_bounds": false
    });
    let head_raw = json!({
        "schema_version": 3,
        "status": "tainted_crate_verified",
        "taint_reasons": ["experimental_feature"],
        "elaboration_sandbox": "none",
        "experimental": true,
        "tcb_shims": [{
            "id": "top_shim",
            "kind": "capture",
            "status": "temporary",
            "sha256": "b".repeat(64),
            "commit": "cafebabe",
            "guards": ["nightly"]
        }],
        "excluded_items": [{ "path": "demo::skipped", "reason": "unsupported" }],
        "permitted_axioms": ["Classical.choice"],
        "candidate_features": ["mir_semantics"],
        "observed_anneal_unstable_features": [{ "id": "unstable_x", "reason": "opt-in" }],
        "request_sha256": "1".repeat(64),
        "capture_sha256": "2".repeat(64),
        "capture_binary_sha256": "3".repeat(64),
        "model_manifest_sha256": "4".repeat(64),
        "specification_manifest_sha256": "5".repeat(64),
        "configuration": { "crate_name": "demo", "panic": "unwind", "assumed_stubs": [] },
        "scope": { "kind": "crate", "excluded_traits": ["core::fmt::Debug"] },
        "selected": [{ "def_id": 1, "path": "demo::f", "body_index": 0 }],
        "sources": [],
        "assumptions": [],
        "deferred": [],
        "spec_warnings": [],
        "correspondence_provenance": head_corr,
        "audit": {
            "mirProfileVersion": 1,
            "theorem": "Proof.verify",
            "canonicalRoot": "Trusted.CrateTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exactType": true,
            "replayedDeclarations": 10,
            "kernelsPassed": ["lean4"],
            "kernelsSkipped": [],
            "sources": [],
            "specificationEnvelope": head_env
        }
    });
    let head_inspect = json!({
        "receipt_sha256": "",
        "status": "tainted_crate_verified",
        "tainted": true,
        "taint_reasons": ["experimental_feature"],
        "profile": {},
        "unrecognized_fields": [],
        "invariant_violations": [],
        "policy_violations": [],
        "receipt": {
            "kind": "success",
            "schema_version": 3,
            "status": "tainted_crate_verified",
            "taint_reasons": ["experimental_feature"],
            "elaboration_sandbox": "none",
            "experimental": true,
            "tcb_shims": [{
            "id": "top_shim",
            "kind": "capture",
            "status": "temporary",
            "sha256": "b".repeat(64),
            "commit": "cafebabe",
            "guards": ["nightly"]
        }],
            "correspondence_tcb_shims": [{
                "id": "corr_shim",
                "kind": "adapter",
                "status": "temporary",
                "sha256": "a".repeat(64),
                "commit": "deadbeef",
                "guards": ["unit_test"]
            }],
            "correspondence_taint_reasons": ["correspondence_override"],
            "excluded_items": [{ "path": "demo::skipped", "reason": "unsupported" }],
            "scope_excluded_traits": ["core::fmt::Debug"],
            "permitted_axioms": ["Classical.choice"],
            "candidate_features": ["mir_semantics"],
            "observed_anneal_unstable_features": [{ "id": "unstable_x", "reason": "opt-in" }],
            "request_sha256": "1".repeat(64),
            "capture_sha256": "2".repeat(64),
            "capture_binary_sha256": "3".repeat(64),
            "model_manifest_sha256": "4".repeat(64),
            "specification_manifest_sha256": "5".repeat(64),
            "correspondence_applicable": true,
            "correspondence_claim_kind": "exact_refines",
            "correspondence_provenance_sha256": head_corr_sha,
            "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
            "upstream_commit": "dfb4ee6dc73190eb2e9f228e69327d1da77af9bd",
            "scope_kind": "crate",
            "crate_name": "demo",
            "panic": "unwind",
            "assumed_stubs": [],
            "selected": [{ "def_id": 1, "path": "demo::f", "body_index": 0 }],
            "sources": [],
            "audit_sources": [],
            "theorem": "Proof.verify",
            "canonical_root": "Trusted.CrateTheorem",
            "specification": "Spec.specs",
            "axioms": ["propext"],
            "replay": true,
            "exact_type": true,
            "replayed_declarations": 10,
            "kernels_passed": ["lean4"],
            "kernels_skipped": [],
            "assumptions": [],
            "deferred": [],
            "spec_warnings": [],
            "specification_envelope": head_env
        }
    });

    let (base_rec, base_insp) = make_pair(&td.path().join("base"), base_raw, base_inspect);
    let (head_rec, head_insp) =
        make_pair(&td.path().join("head"), head_raw.clone(), head_inspect.clone());

    let mk_inputs = |r: PathBuf, i: PathBuf| RenderInputs {
        receipt_path: r,
        inspect_json_path: Some(i),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    };

    let base_stmt = build_statement(&mk_inputs(base_rec, base_insp)).expect("base builds");
    let head_stmt = build_statement(&mk_inputs(head_rec, head_insp)).expect("head builds");

    assert!(!base_stmt.trusted_base.experimental);
    assert_eq!(base_stmt.trusted_base.elaboration_sandbox, "linux_bwrap");
    assert!(base_stmt.semantics.model_system_relation.is_some());
    assert!(head_stmt.trusted_base.experimental);
    assert_eq!(head_stmt.trusted_base.elaboration_sandbox, "none");
    assert!(head_stmt.semantics.model_system_relation.is_none());
    assert_eq!(head_stmt.assumptions.tcb_shims.len(), 2);
    assert_eq!(head_stmt.assumptions.excluded_items, vec!["demo::skipped"]);
    assert_eq!(head_stmt.assumptions.scope_excluded_traits, vec!["core::fmt::Debug"]);
    assert_eq!(head_stmt.assumptions.permitted_axioms, vec!["Classical.choice"]);
    assert_eq!(head_stmt.assumptions.candidate_features, vec!["mir_semantics"]);
    assert_eq!(head_stmt.assumptions.observed_anneal_unstable_features, vec!["unstable_x"]);
    assert_eq!(head_stmt.assumptions.correspondence_taint_reasons, vec!["correspondence_override"]);
    assert_eq!(head_stmt.non_vacuity.refutations, vec!["demo::f: counterexample witness"]);
    assert_eq!(head_stmt.non_vacuity.status, "refutations-present");

    let head_md = render_statement_markdown(&head_stmt);
    for needle in [
        "top_shim",
        "corr_shim",
        "demo::skipped",
        "core::fmt::Debug",
        "Classical.choice",
        "mir_semantics",
        "unstable_x",
        "correspondence_override",
        "experimental=true",
        "sandbox=none",
        "refutations-present",
    ] {
        assert!(head_md.contains(needle), "head markdown missing `{needle}`:\n{head_md}");
    }

    let diff = diff_statements_unverified(&base_stmt, &head_stmt);
    assert!(diff.has_regressions);
    for field in [
        "tainted",
        "trusted_base.experimental",
        "trusted_base.elaboration_sandbox",
        "semantics.model_system_relation",
        "assumptions.tcb_shims",
        "assumptions.excluded_items",
        "assumptions.scope_excluded_traits",
        "assumptions.permitted_axioms",
        "assumptions.candidate_features",
        "assumptions.observed_anneal_unstable_features",
        "assumptions.correspondence_taint_reasons",
        "non_vacuity.refutations",
        "non_vacuity.status",
    ] {
        assert!(
            diff.changes.iter().any(|c| c.field == field && c.severity == DiffSeverity::Regression),
            "expected Regression on `{field}` in {:?}",
            diff.changes
        );
    }

    // Raw-vs-inspect forgery checks: mutating each inspect field while keeping
    // raw receipt fixed must fail closed.
    type InspectMutator = fn(&mut Value);
    let tamper_cases: Vec<(&str, InspectMutator)> = vec![
        ("tcb_shims", |v| v["receipt"]["tcb_shims"] = json!([])),
        ("correspondence_tcb_shims", |v| v["receipt"]["correspondence_tcb_shims"] = json!([])),
        ("excluded_items", |v| v["receipt"]["excluded_items"] = json!([])),
        ("scope_excluded_traits", |v| v["receipt"]["scope_excluded_traits"] = json!([])),
        ("experimental", |v| v["receipt"]["experimental"] = json!(false)),
        ("permitted_axioms", |v| v["receipt"]["permitted_axioms"] = json!([])),
        ("observed_anneal_unstable_features", |v| {
            v["receipt"]["observed_anneal_unstable_features"] = json!([])
        }),
        ("candidate_features", |v| v["receipt"]["candidate_features"] = json!([])),
        ("elaboration_sandbox", |v| v["receipt"]["elaboration_sandbox"] = json!("linux_bwrap")),
        ("correspondence_taint_reasons", |v| {
            v["receipt"]["correspondence_taint_reasons"] = json!([])
        }),
        ("model_system_relation", |v| {
            v["receipt"]["model_system_relation"] = json!({
                "kind": "forged",
                "direction": "forged"
            });
        }),
    ];
    for (idx, (label, mutate)) in tamper_cases.into_iter().enumerate() {
        let mut tampered = head_inspect.clone();
        mutate(&mut tampered);
        let (r, i) =
            make_pair(&td.path().join(format!("tamper-{idx}")), head_raw.clone(), tampered);
        let err = build_statement(&mk_inputs(r, i))
            .expect_err(&format!("expected mismatch error for `{label}`"));
        assert!(err.contains("mismatch"), "unexpected error for `{label}`: {err}");
    }
}

#[test]
fn non_vacuity_transition_to_not_reported_is_regression_and_diff_md_labels_unverified() {
    let td = TempDir::new("non-vacuity-order");
    let fx = write_synthetic_envelope_fixture(td.path(), &FixtureOpts::default());
    let base = build_statement(&RenderInputs {
        receipt_path: fx.receipt,
        inspect_json_path: Some(fx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();

    for (from_status, to_status, expected) in [
        ("warnings-present", "not-reported", DiffSeverity::Regression),
        ("refutations-present", "not-reported", DiffSeverity::Regression),
        ("clean", "not-reported", DiffSeverity::Regression),
        ("no-warnings", "not-reported", DiffSeverity::Regression),
        ("not-reported", "warnings-present", DiffSeverity::Regression),
        ("not-reported", "refutations-present", DiffSeverity::Regression),
        ("not-reported", "no-warnings", DiffSeverity::Improvement),
        ("not-reported", "clean", DiffSeverity::Improvement),
        ("refutations-present", "warnings-present", DiffSeverity::Improvement),
    ] {
        let mut a = base.clone();
        let mut b = base.clone();
        a.non_vacuity.status = from_status.to_owned();
        b.non_vacuity.status = to_status.to_owned();
        let d = diff_statements_unverified(&a, &b);
        let entry = d
            .changes
            .iter()
            .find(|c| c.field == "non_vacuity.status")
            .expect("status change present");
        assert_eq!(
            entry.severity, expected,
            "{from_status} -> {to_status}: got {:?}",
            entry.severity
        );
        if expected == DiffSeverity::Regression {
            assert!(d.has_regressions, "{from_status} -> {to_status} must flag has_regressions");
        }
    }

    // Diff built from supplied `--inspect-json` has
    // `verified_from_receipts == false`, and Markdown accurately reports
    // unverified inputs (not claiming pre-rendered statements only).
    let d_supplied = diff_statements_unverified(&base, &base);
    assert!(!d_supplied.verified_from_receipts);
    let md = render_diff_markdown(&d_supplied);
    assert!(
        md.contains("no (unverified inputs: pre-rendered statements or supplied inspect JSON)"),
        "unexpected diff md:\n{md}"
    );
}

#[test]
fn cfg_attr_specs_unrecognized_fields_and_sidecar_parity_behavior() {
    let td = TempDir::new("cfg-attr-and-parity");
    let rust_src = "\
impl SplitByteSlice for &[u8] {
    #[cfg_attr(
        anneal,
        anneal::spec(
            total,
            requires(mid <= self.len()),
            ensures(|ret| ret.0.len() == mid)
        )
    )]
    pub unsafe fn split_at_unchecked(self, mid: usize) -> (&[u8], &[u8]) {
        (self, self)
    }
}
";
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts { rust_src, include_post_return: false, ..Default::default() },
    );

    // 1. `#[cfg_attr(anneal, anneal::spec(...))]` is extracted, triggers
    //    `spec_bloat_warnings`, and infers `functional (non-normative)` when
    //    `--source-root` is supplied without expanded postconditions.
    let with_src = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root.clone()),
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("cfg_attr spec statement builds");
    assert_eq!(with_src.claim.rust_surface_specs.len(), 1);
    assert_eq!(with_src.claim.rust_surface_specs[0].item_name, "split_at_unchecked");
    assert!(with_src.claim.rust_surface_specs[0].spec_longer_than_code);
    assert_eq!(with_src.claim.spec_bloat_warnings.len(), 1);
    assert!(with_src.claim.non_normative_kinds.iter().any(|k| k == "functional (non-normative)"));
    assert_eq!(
        with_src.field_provenance.get("claim.kinds"),
        Some(&ProvenanceLabel::ReceiptSupplied)
    );
    assert_eq!(
        with_src.field_provenance.get("claim.non_normative_kinds"),
        Some(&ProvenanceLabel::SidecarUnbound)
    );

    // 2. Omitting `--source-root` on base vs supplying it on head produces a
    //    sidecar coverage mismatch `Change` on `claim.non_normative_kinds` and
    //    skips the value diff (no spurious `added` / `removed` claim kind).
    let without_sidecars = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("receipt-only statement builds");
    let asym_diff = diff_statements_unverified(&without_sidecars, &with_src);
    assert!(!asym_diff.has_regressions, "adding sidecars on head must not regress: {asym_diff:?}");
    assert!(
        asym_diff.changes.iter().any(|c| c.field == "claim.non_normative_kinds"
            && c.severity == DiffSeverity::Change
            && c.summary.contains("skipping value diff")),
        "expected claim.non_normative_kinds parity Change: {:?}",
        asym_diff.changes
    );
    assert!(
        !asym_diff.changes.iter().any(|c| {
            (c.field == "claim.kinds" || c.field == "claim.non_normative_kinds")
                && (c.summary.starts_with("added ") || c.summary.starts_with("removed "))
        }),
        "must not emit spurious added/removed claim kind: {:?}",
        asym_diff.changes
    );

    // 3. Adding bound `--spec-lean` on head moves `claim.lean_names` from
    //    `receipt` to `sidecar-bound`, which must be `Change` (never a
    //    false-positive `Regression`).
    let with_bound_lean = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: Some(fx.spec_lean.clone()),
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("bound Spec.lean statement builds");
    assert_eq!(
        without_sidecars.field_provenance.get("claim.lean_names"),
        Some(&ProvenanceLabel::ReceiptSupplied)
    );
    assert_eq!(
        with_bound_lean.field_provenance.get("claim.lean_names"),
        Some(&ProvenanceLabel::SidecarBound)
    );
    let lean_diff = diff_statements_unverified(&without_sidecars, &with_bound_lean);
    assert!(
        !lean_diff.has_regressions,
        "adding bound --spec-lean on head must not regress: {:?}",
        lean_diff.changes
    );
    assert!(
        lean_diff
            .changes
            .iter()
            .any(|c| c.field == "claim.lean_names" && c.severity == DiffSeverity::Change)
    );

    // 4. Non-empty `unrecognized_fields` in inspect JSON fails closed.
    let mut bad_insp: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
    bad_insp["unrecognized_fields"] = json!(["/mystery_extension"]);
    let bad_insp_path = td.path().join("inspect-unrecognized.json");
    fs::write(&bad_insp_path, serde_json::to_vec_pretty(&bad_insp).unwrap()).unwrap();
    let err = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(bad_insp_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err.contains("unrecognized field"), "{err}");

    // 5. Scope narrowing `crate -> selected_unit` and correspondence claim_kind
    //    weakening are classified as `Regression`, and `--no-regressions` exits
    //    1 when regressions exist and 0 when clean.
    let mut crate_stmt = without_sidecars.clone();
    crate_stmt.subject.scope_kind = "crate".into();
    crate_stmt.semantics.correspondence_claim_kind = Some("exact_refines".into());
    crate_stmt.statement_sha256 = crate_stmt.compute_content_sha256().unwrap();

    let mut narrowed_stmt = without_sidecars.clone();
    narrowed_stmt.subject.scope_kind = "selected_unit".into();
    narrowed_stmt.semantics.correspondence_claim_kind = Some("domain_relativized".into());
    narrowed_stmt.semantics.correspondence_inapplicable_reason =
        Some("bad `reason` | <script>".into());
    narrowed_stmt.statement_sha256 = narrowed_stmt.compute_content_sha256().unwrap();

    // `correspondence_inapplicable_reason` is safely fenced as inline code.
    let md_reason = render_statement_markdown(&narrowed_stmt);
    assert!(
        md_reason.contains("inapplicable (``bad `reason` \\| <script>``)"),
        "inapplicable reason not safely code-fenced:\n{md_reason}"
    );

    let scope_diff = diff_statements_unverified(&crate_stmt, &narrowed_stmt);
    assert!(scope_diff.has_regressions);
    assert!(
        scope_diff
            .changes
            .iter()
            .any(|c| c.field == "subject.scope_kind" && c.severity == DiffSeverity::Regression)
    );
    assert!(scope_diff.changes.iter().any(|c| {
        c.field == "semantics.correspondence_claim_kind" && c.severity == DiffSeverity::Regression
    }));

    let bin = env!("CARGO_BIN_EXE_anneal-statement");
    let crate_json = td.path().join("crate_stmt.json");
    let narrowed_json = td.path().join("narrowed_stmt.json");
    fs::write(&crate_json, render_statement_json(&crate_stmt).unwrap()).unwrap();
    fs::write(&narrowed_json, render_statement_json(&narrowed_stmt).unwrap()).unwrap();

    // `--no-regressions` must fail closed on unverified statement-JSON diffs
    // (`verified_from_receipts == false`) so CI gates cannot pass on unverified
    // or hand-crafted statement files.
    let unverified_gate = Command::new(bin)
        .args([
            "--diff",
            "--no-regressions",
            "--base-statement",
            crate_json.to_str().unwrap(),
            "--head-statement",
            crate_json.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(!unverified_gate.status.success(), "expected fail-closed exit on unverified gate");
    assert!(
        String::from_utf8_lossy(&unverified_gate.stderr).contains("live receipt-diff mode"),
        "stderr: {}",
        String::from_utf8_lossy(&unverified_gate.stderr)
    );
    let bad_flag = Command::new(bin)
        .args(["--receipt", fx.receipt.to_str().unwrap(), "--no-regressions"])
        .output()
        .unwrap();
    assert!(!bad_flag.status.success());
    assert!(String::from_utf8_lossy(&bad_flag.stderr).contains("diff-only flag"));
}

#[test]
fn live_receipt_diff_tier_a_merge_spec_warnings_quorum_and_envelope_presence() {
    #[cfg(unix)]
    {
        let td = TempDir::new("live-diff-and-p2s");
        // 1. `paranoid_quorum: None` with >=2 passed kernels must render
        //    `>=2 kernels passed (no paranoid flag)`, matching
        //    `MultiKernelQuorum` scrutiny.
        let fx_base = write_synthetic_envelope_fixture(
            &td.path().join("base"),
            &FixtureOpts {
                paranoid_quorum: None,
                kernels_passed: &["lean4", "con-ron"],
                ..Default::default()
            },
        );
        let base_stmt = build_statement(&RenderInputs {
            receipt_path: fx_base.receipt.clone(),
            inspect_json_path: Some(fx_base.inspect_json.clone()),
            cargo_anneal_bin: None,
            artifacts_dir: None,
            source_root: None,
            spec_closure_path: None,
            spec_lean_path: None,
            capture_json_path: None,
            root_manifest_path: None,
            profile_card_path: None,
        })
        .unwrap();
        assert_eq!(base_stmt.scrutiny, ScrutinyLevel::MultiKernelQuorum);
        let base_md = render_statement_markdown(&base_stmt);
        assert!(base_md.contains(">=2 kernels passed (no paranoid flag)"), "{base_md}");
        assert!(!base_md.contains("single-kernel"), "{base_md}");

        // 2. `spec_warnings` retain declaration identity & multiplicity so
        //    adding the same code/message on a second declaration or
        //    increasing warning multiplicity triggers `Regression`.
        let mut w1 = base_stmt.clone();
        w1.assumptions.spec_warnings = vec!["W001 @ Spec.foo: vacuous".into()];
        w1.non_vacuity.spec_warning_count = 1;
        let mut w2 = base_stmt.clone();
        w2.assumptions.spec_warnings =
            vec!["W001 @ Spec.foo: vacuous".into(), "W001 @ Spec.bar: vacuous".into()];
        w2.non_vacuity.spec_warning_count = 2;
        let wdiff = diff_statements_unverified(&w1, &w2);
        assert!(wdiff.has_regressions);
        assert!(wdiff.changes.iter().any(|c| {
            c.field == "assumptions.spec_warnings" && c.severity == DiffSeverity::Regression
        }));
        assert!(wdiff.changes.iter().any(|c| {
            c.field == "non_vacuity.spec_warning_count" && c.severity == DiffSeverity::Regression
        }));

        // Multiplicity increase on an identical formatted warning also
        // regresses.
        let mut w_dup = w1.clone();
        w_dup.assumptions.spec_warnings.push("W001 @ Spec.foo: vacuous".into());
        w_dup.non_vacuity.spec_warning_count = 2;
        let dup_diff = diff_statements_unverified(&w1, &w_dup);
        assert!(dup_diff.has_regressions);
        assert!(dup_diff.changes.iter().any(|c| {
            c.field == "assumptions.spec_warnings" && c.severity == DiffSeverity::Regression
        }));

        // 3. Envelope receipt with empty `claim_shapes` and asymmetric
        //    `mir_profile_version` still diffs envelope-derived `claim.kinds`.
        let mut env_a = base_stmt.clone();
        env_a.claim.envelope_present = true;
        env_a.claim.claim_shapes.clear();
        env_a.semantics.mir_profile_version = None;
        env_a.claim.kinds = vec!["UB-freedom".into(), "panic-freedom".into()];
        let mut env_b = env_a.clone();
        env_b.semantics.mir_profile_version = Some(2);
        env_b.claim.kinds = vec!["UB-freedom".into()];
        let env_diff = diff_statements_unverified(&env_a, &env_b);
        assert!(env_diff.has_regressions);
        assert!(
            env_diff
                .changes
                .iter()
                .any(|c| c.field == "claim.kinds" && c.severity == DiffSeverity::Regression)
        );

        // 4. Live receipt-diff path (`obtain_inspect_diff_tier_a` +
        //    `merge_inspect_diff_tier_a`) via a mock `cargo-anneal` binary
        //    that dispatches on `--diff` vs single-receipt inspect.
        let rec_sha = sha256_hex(&fs::read(&fx_base.receipt).unwrap());
        let diff_json_ok = td.path().join("inspect-diff-ok.json");
        fs::write(
            &diff_json_ok,
            serde_json::to_vec_pretty(&json!({
                "base_receipt_sha256": rec_sha,
                "head_receipt_sha256": rec_sha,
                "has_regressions": true,
                "changes": [{
                    "tier": "tier_a",
                    "field": "configuration.mir_preserve_ub",
                    "base": "true",
                    "head": "false",
                    "note": "mir_preserve_ub disabled in head"
                }]
            }))
            .unwrap(),
        )
        .unwrap();

        let mock_bin = td.path().join("mock-cargo-anneal-diff.sh");
        write_mock_executable(
            &mock_bin,
            &format!(
                "#!/bin/sh\n\
                 if [ \"$3\" = \"--diff\" ]; then\n\
                   cat '{}'\n\
                 else\n\
                   cat '{}'\n\
                 fi\n",
                diff_json_ok.display(),
                fx_base.inspect_json.display()
            ),
        );

        let bin = env!("CARGO_BIN_EXE_anneal-statement");
        let out = Command::new(bin)
            .args([
                "--diff",
                "--no-regressions",
                "--base-receipt",
                fx_base.receipt.to_str().unwrap(),
                "--head-receipt",
                fx_base.receipt.to_str().unwrap(),
                "--cargo-anneal",
                mock_bin.to_str().unwrap(),
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        let dval: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(dval["verified_from_receipts"], json!(true));
        assert_eq!(dval["has_regressions"], json!(true));
        assert!(dval["changes"].as_array().unwrap().iter().any(|c| {
            c["field"] == "inspect_diff.configuration.mir_preserve_ub"
                && c["severity"] == "regression"
                && c["provenance"] == "receipt"
        }));

        // Negative cases for `obtain_inspect_diff_tier_a`: SHA mismatch and
        // non-empty base/head invariant violations or unrecognized fields must
        // fail closed.
        let err_sha = obtain_inspect_diff_tier_a(
            &fx_base.receipt,
            &fx_base.receipt,
            Some(&mock_bin),
            &"0".repeat(64),
            &rec_sha,
        )
        .unwrap_err();
        assert!(err_sha.contains("SHA-256 mismatch"), "{err_sha}");

        let diff_json_inv = td.path().join("inspect-diff-inv.json");
        fs::write(
            &diff_json_inv,
            serde_json::to_vec_pretty(&json!({
                "base_receipt_sha256": rec_sha,
                "head_receipt_sha256": rec_sha,
                "has_regressions": false,
                "base_invariant_violations": ["broken digest"],
                "changes": []
            }))
            .unwrap(),
        )
        .unwrap();
        let mock_inv = td.path().join("mock-diff-inv.sh");
        write_mock_executable(
            &mock_inv,
            &format!("#!/bin/sh\ncat '{}'\n", diff_json_inv.display()),
        );
        let err_inv = obtain_inspect_diff_tier_a(
            &fx_base.receipt,
            &fx_base.receipt,
            Some(&mock_inv),
            &rec_sha,
            &rec_sha,
        )
        .unwrap_err();
        assert!(err_inv.contains("base_invariant_violations"), "{err_inv}");

        // Live `--no-regressions` exits 0 when live `inspect --diff` is clean.
        let diff_json_clean = td.path().join("inspect-diff-clean.json");
        fs::write(
            &diff_json_clean,
            serde_json::to_vec_pretty(&json!({
                "base_receipt_sha256": rec_sha,
                "head_receipt_sha256": rec_sha,
                "has_regressions": false,
                "changes": []
            }))
            .unwrap(),
        )
        .unwrap();
        let mock_clean = td.path().join("mock-cargo-anneal-clean.sh");
        write_mock_executable(
            &mock_clean,
            &format!(
                "#!/bin/sh\n\
                 if [ \"$3\" = \"--diff\" ]; then\n\
                   cat '{}'\n\
                 else\n\
                   cat '{}'\n\
                 fi\n",
                diff_json_clean.display(),
                fx_base.inspect_json.display()
            ),
        );
        let ok_gate = Command::new(bin)
            .args([
                "--diff",
                "--no-regressions",
                "--base-receipt",
                fx_base.receipt.to_str().unwrap(),
                "--head-receipt",
                fx_base.receipt.to_str().unwrap(),
                "--cargo-anneal",
                mock_clean.to_str().unwrap(),
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        assert!(ok_gate.status.success(), "stderr: {}", String::from_utf8_lossy(&ok_gate.stderr));

        // Fail closed when `changes` is missing or when `has_regressions` is
        // true with zero `tier_a` entries.
        for (tag, payload, needle) in [
            (
                "missing-changes",
                json!({
                    "base_receipt_sha256": rec_sha,
                    "head_receipt_sha256": rec_sha,
                    "has_regressions": false
                }),
                "/changes",
            ),
            (
                "empty-tier-a",
                json!({
                    "base_receipt_sha256": rec_sha,
                    "head_receipt_sha256": rec_sha,
                    "has_regressions": true,
                    "changes": []
                }),
                "zero `tier_a`",
            ),
        ] {
            let p = td.path().join(format!("inspect-diff-{tag}.json"));
            fs::write(&p, serde_json::to_vec_pretty(&payload).unwrap()).unwrap();
            let sh = td.path().join(format!("mock-diff-{tag}.sh"));
            write_mock_executable(&sh, &format!("#!/bin/sh\ncat '{}'\n", p.display()));
            let err = obtain_inspect_diff_tier_a(
                &fx_base.receipt,
                &fx_base.receipt,
                Some(&sh),
                &rec_sha,
                &rec_sha,
            )
            .unwrap_err();
            assert!(err.contains(needle), "{tag}: {err}");
        }
    }
}

#[test]
fn model_system_relation_ordering_and_trusted_base_config_regressions() {
    let td = TempDir::new("rel-and-cfg-regressions");
    let fx = write_synthetic_envelope_fixture(&td.path().join("base"), &FixtureOpts::default());
    let base_stmt = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();

    // 1. Structured `model_system_relation` downgrades are `Regression` and
    //    upgrades are `Improvement`, matching trusted `inspect --diff`.
    let strong_rel = ModelSystemRelation {
        kind: "simulation".into(),
        direction: "bidirectional".into(),
        qualifier: Some("lock_step".into()),
        anchored_at: Some("mir_profile_v1".into()),
        licensed_claim_shapes: vec!["forall_safety".into(), "termination".into()],
        unmodeled_downstream: vec!["llvm_codegen".into()],
    };
    let mut strong_stmt = base_stmt.clone();
    strong_stmt.semantics.model_system_relation = Some(strong_rel.clone());

    let downgrades: Vec<(&str, Option<ModelSystemRelation>)> = vec![
        ("removed", None),
        (
            "kind_drop",
            Some(ModelSystemRelation { kind: "homomorphism".into(), ..strong_rel.clone() }),
        ),
        (
            "qualifier_drop",
            Some(ModelSystemRelation { qualifier: Some("stutter".into()), ..strong_rel.clone() }),
        ),
        (
            "direction_drop",
            Some(ModelSystemRelation { direction: "forward".into(), ..strong_rel.clone() }),
        ),
        (
            "anchor_change",
            Some(ModelSystemRelation {
                anchored_at: Some("other_anchor".into()),
                ..strong_rel.clone()
            }),
        ),
        (
            "dropped_claim_shape",
            Some(ModelSystemRelation {
                licensed_claim_shapes: vec!["forall_safety".into()],
                ..strong_rel.clone()
            }),
        ),
        (
            "added_unmodeled",
            Some(ModelSystemRelation {
                unmodeled_downstream: vec!["llvm_codegen".into(), "linker".into()],
                ..strong_rel.clone()
            }),
        ),
    ];
    for (label, weaker) in downgrades {
        let mut head = strong_stmt.clone();
        head.semantics.model_system_relation = weaker;
        let d = diff_statements_unverified(&strong_stmt, &head);
        assert!(d.has_regressions, "{label} should regress");
        assert!(
            d.changes.iter().any(|c| {
                c.field == "semantics.model_system_relation"
                    && c.severity == DiffSeverity::Regression
            }),
            "{label}: {:?}",
            d.changes
        );
    }
    let mut weak_stmt = base_stmt.clone();
    weak_stmt.semantics.model_system_relation =
        Some(ModelSystemRelation { kind: "homomorphism".into(), ..strong_rel });
    let upgrade_diff = diff_statements_unverified(&weak_stmt, &strong_stmt);
    assert!(!upgrade_diff.has_regressions);
    assert!(upgrade_diff.changes.iter().any(|c| {
        c.field == "semantics.model_system_relation" && c.severity == DiffSeverity::Improvement
    }));

    // 2. `sorry_declarations`, `unhashed`, `mir_preserve_ub`, `opt_level`,
    //    `debug_assertions`, and `correspondence_permitted_axioms` are
    //    cross-checked, rendered, and regressed on diff.
    let mut raw_v: Value = serde_json::from_str(&fs::read_to_string(&fx.receipt).unwrap()).unwrap();
    let mut insp_v: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
    raw_v["configuration"]["mir_preserve_ub"] = json!(false);
    raw_v["configuration"]["opt_level"] = json!(2);
    raw_v["configuration"]["debug_assertions"] = json!(true);
    raw_v["toolchain_identity"]["unhashed"] = json!(["Rust compiler and sysroot"]);
    raw_v["audit"]["sorryDeclarations"] = json!(["Proof.hole"]);
    raw_v["sorry_declarations"] = json!(["Proof.hole"]);
    let corr_with_ax = json!({
        "schema_version": 3,
        "claim_kind": "exact_refines",
        "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
        "upstream_commit": "dfb4ee6dc73190eb2e9f228e69327d1da77af9bd",
        "permitted_axioms": ["Classical.choice"]
    });
    let corr_sha = canonical_obj_sha256(&corr_with_ax);
    raw_v["correspondence_provenance"] = corr_with_ax;

    let raw_bytes = serde_json::to_vec_pretty(&raw_v).unwrap();
    let raw_sha = sha256_hex(&raw_bytes);
    let rec2_path = td.path().join("receipt-regressed.json");
    fs::write(&rec2_path, &raw_bytes).unwrap();

    insp_v["receipt_sha256"] = json!(raw_sha);
    insp_v["receipt"]["mir_preserve_ub"] = json!(false);
    insp_v["receipt"]["opt_level"] = json!(2);
    insp_v["receipt"]["debug_assertions"] = json!(true);
    insp_v["receipt"]["unhashed"] = json!(["Rust compiler and sysroot"]);
    insp_v["receipt"]["sorry_declarations"] = json!(["Proof.hole"]);
    insp_v["receipt"]["correspondence_applicable"] = json!(true);
    insp_v["receipt"]["correspondence_inapplicable_reason"] = Value::Null;
    insp_v["receipt"]["correspondence_claim_kind"] = json!("exact_refines");
    insp_v["receipt"]["upstream_repository"] = json!("https://github.com/proofs-rs/lean-miri.git");
    insp_v["receipt"]["upstream_commit"] = json!("dfb4ee6dc73190eb2e9f228e69327d1da77af9bd");
    insp_v["receipt"]["correspondence_provenance_sha256"] = json!(corr_sha);
    insp_v["receipt"]["correspondence_permitted_axioms"] = json!(["Classical.choice"]);
    let insp2_path = td.path().join("inspect-regressed.json");
    fs::write(&insp2_path, serde_json::to_vec_pretty(&insp_v).unwrap()).unwrap();

    let reg_stmt = build_statement(&RenderInputs {
        receipt_path: rec2_path.clone(),
        inspect_json_path: Some(insp2_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert!(!reg_stmt.trusted_base.mir_preserve_ub);
    assert_eq!(reg_stmt.trusted_base.opt_level, 2);
    assert!(reg_stmt.trusted_base.debug_assertions);
    assert_eq!(reg_stmt.trusted_base.sorry_declarations, vec!["Proof.hole"]);
    assert_eq!(reg_stmt.trusted_base.unhashed, vec!["Rust compiler and sysroot"]);
    assert!(reg_stmt.assumptions.permitted_axioms.contains(&"Classical.choice".to_owned()));

    let reg_md = render_statement_markdown(&reg_stmt);
    assert!(reg_md.contains("Proof.hole"), "{reg_md}");
    assert!(reg_md.contains("Rust compiler and sysroot"), "{reg_md}");
    assert!(reg_md.contains("mir_preserve_ub=false"), "{reg_md}");
    assert!(reg_md.contains("opt_level=2"), "{reg_md}");
    assert!(reg_md.contains("debug_assertions=true"), "{reg_md}");

    let cfg_diff = diff_statements_unverified(&base_stmt, &reg_stmt);
    assert!(cfg_diff.has_regressions);
    for field in [
        "trusted_base.mir_preserve_ub",
        "trusted_base.opt_level",
        "trusted_base.debug_assertions",
        "trusted_base.sorry_declarations",
        "trusted_base.unhashed",
        "assumptions.permitted_axioms",
    ] {
        assert!(
            cfg_diff
                .changes
                .iter()
                .any(|c| c.field == field && c.severity == DiffSeverity::Regression),
            "missing Regression for {field}: {:?}",
            cfg_diff.changes
        );
    }

    // 3. `correspondence_claim_kind` ranking matches trusted `inspect --diff`
    //    (`pure_spec_agreement < sound_refines < exact_refines`, and absent
    //    counts as `exact_refines`).
    for (base_ck, head_ck, expected_sev) in [
        (Some("sound_refines"), Some("pure_spec_agreement"), DiffSeverity::Regression),
        (None, Some("sound_refines"), DiffSeverity::Regression),
        (None, Some("pure_spec_agreement"), DiffSeverity::Regression),
        (Some("exact_refines"), None, DiffSeverity::Regression),
        (Some("pure_spec_agreement"), Some("sound_refines"), DiffSeverity::Improvement),
        (Some("sound_refines"), Some("exact_refines"), DiffSeverity::Improvement),
    ] {
        let mut b = base_stmt.clone();
        b.semantics.correspondence_claim_kind = base_ck.map(str::to_owned);
        let mut h = base_stmt.clone();
        h.semantics.correspondence_claim_kind = head_ck.map(str::to_owned);
        let d = diff_statements_unverified(&b, &h);
        assert_eq!(
            d.has_regressions,
            expected_sev == DiffSeverity::Regression,
            "{base_ck:?} -> {head_ck:?}"
        );
        assert!(
            d.changes.iter().any(|c| {
                c.field == "semantics.correspondence_claim_kind" && c.severity == expected_sev
            }),
            "{base_ck:?} -> {head_ck:?}: {:?}",
            d.changes
        );
    }

    // 4. Checked-in `zerocopy_split_at` fixture `Spec.lean` emits qualified
    //    `Spec.*` names matching `specification_user_decls` with zero
    //    unqualified duplicates.
    let zc_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/zerocopy_split_at");
    let zc_stmt = build_statement(&RenderInputs {
        receipt_path: zc_dir.join("receipt.json"),
        inspect_json_path: Some(zc_dir.join("inspect.json")),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(zc_dir.clone()),
        spec_closure_path: Some(zc_dir.join("spec-surface.golden.json")),
        spec_lean_path: Some(zc_dir.join("Spec.lean")),
        capture_json_path: Some(zc_dir.join("capture.json")),
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert!(
        !zc_stmt.claim.lean_names.is_empty()
            && zc_stmt.claim.lean_names.iter().all(|n| n.starts_with("Spec.")),
        "expected only qualified Spec.* decls with no unqualified duplicates: {:?}",
        zc_stmt.claim.lean_names
    );

    // Cross-check rejects mismatch on `mir_preserve_ub`.
    let mut bad_insp = insp_v.clone();
    bad_insp["receipt"]["mir_preserve_ub"] = json!(true);
    let bad_path = td.path().join("inspect-bad-cfg.json");
    fs::write(&bad_path, serde_json::to_vec_pretty(&bad_insp).unwrap()).unwrap();
    let err = build_statement(&RenderInputs {
        receipt_path: rec2_path,
        inspect_json_path: Some(bad_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err.contains("mir_preserve_ub"), "{err}");
}

#[test]
fn horizon_stage_qualifiers_overflow_partial_upgrade_and_sorry_scrutiny() {
    let td = TempDir::new("horizon-qualifiers-sorry");
    let fx = write_synthetic_envelope_fixture(&td.path().join("base"), &FixtureOpts::default());
    let base_stmt = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();

    // 1. Bounded horizon + assurance_stage + overflow_checks +
    //    correspondence_qualifiers are cross-checked, rendered with WARNING
    //    banner & qualified claim kinds, and diffed accurately.
    let mut raw_v: Value = serde_json::from_str(&fs::read_to_string(&fx.receipt).unwrap()).unwrap();
    let mut insp_v: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
    raw_v["horizon"] = json!({"kind": "bounded", "k": 12});
    raw_v["assurance_stage"] = json!("stage1_audited");
    raw_v["configuration"]["overflow_checks"] = json!(true);
    let corr_qual = json!({
        "schema_version": 3,
        "claim_kind": "exact_refines",
        "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
        "upstream_commit": "dfb4ee6dc73190eb2e9f228e69327d1da77af9bd",
        "qualifiers": {
            "choice_total": false,
            "assumed_seams": ["ffi_seam_a"],
            "scope_kind": "partial_gate"
        }
    });
    let corr_sha = canonical_obj_sha256(&corr_qual);
    raw_v["correspondence_provenance"] = corr_qual;
    let raw_bytes = serde_json::to_vec_pretty(&raw_v).unwrap();
    let raw_sha = sha256_hex(&raw_bytes);
    let rec_b_path = td.path().join("receipt-bounded.json");
    fs::write(&rec_b_path, &raw_bytes).unwrap();

    insp_v["receipt_sha256"] = json!(raw_sha);
    insp_v["receipt"]["horizon"] = json!({"kind": "bounded", "k": 12});
    insp_v["receipt"]["assurance_stage"] = json!("stage1_audited");
    insp_v["receipt"]["overflow_checks"] = json!(true);
    insp_v["receipt"]["correspondence_applicable"] = json!(true);
    insp_v["receipt"]["correspondence_inapplicable_reason"] = Value::Null;
    insp_v["receipt"]["correspondence_claim_kind"] = json!("exact_refines");
    insp_v["receipt"]["upstream_repository"] = json!("https://github.com/proofs-rs/lean-miri.git");
    insp_v["receipt"]["upstream_commit"] = json!("dfb4ee6dc73190eb2e9f228e69327d1da77af9bd");
    insp_v["receipt"]["correspondence_provenance_sha256"] = json!(corr_sha);
    insp_v["receipt"]["correspondence_qualifiers"] = json!({
        "choice_total": false,
        "assumed_seams": ["ffi_seam_a"],
        "scope_kind": "partial_gate"
    });
    let insp_b_path = td.path().join("inspect-bounded.json");
    fs::write(&insp_b_path, serde_json::to_vec_pretty(&insp_v).unwrap()).unwrap();

    let bounded_stmt = build_statement(&RenderInputs {
        receipt_path: rec_b_path.clone(),
        inspect_json_path: Some(insp_b_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert_eq!(bounded_stmt.claim.horizon, Some(HorizonRecord::Bounded { k: 12 }));
    assert_eq!(bounded_stmt.trusted_base.assurance_stage.as_deref(), Some("stage1_audited"));
    assert!(bounded_stmt.trusted_base.overflow_checks);
    assert_eq!(
        bounded_stmt.claim.kinds,
        vec![
            "UB-freedom (bounded k=12, provenance qualified, unstable channel, experimental)"
                .to_owned(),
            "panic-freedom (bounded k=12, provenance qualified, unstable channel, experimental)"
                .to_owned(),
            "termination (bounded k=12, provenance qualified, unstable channel, experimental)"
                .to_owned(),
        ]
    );
    let md = render_statement_markdown(&bounded_stmt);
    assert!(md.contains("Verification horizon is restricted"), "{md}");
    assert!(md.contains("bounded (k=12)"), "{md}");
    assert!(md.contains("qualified:"), "{md}");
    assert!(md.contains("overflow_checks=true"), "{md}");
    assert!(md.contains("stage1_audited"), "{md}");

    // Narrowing None -> bounded(12) and adding qualified provenance regress.
    let d_narrow = diff_statements_unverified(&base_stmt, &bounded_stmt);
    assert!(d_narrow.has_regressions);
    assert!(
        d_narrow
            .changes
            .iter()
            .any(|c| c.field == "claim.horizon" && c.severity == DiffSeverity::Regression)
    );
    assert!(d_narrow.changes.iter().any(|c| {
        c.field == "semantics.correspondence_qualifiers" && c.severity == DiffSeverity::Regression
    }));
    assert!(
        d_narrow.changes.iter().any(
            |c| c.field == "trusted_base.overflow_checks" && c.severity == DiffSeverity::Change
        )
    );

    // Stage downgrade (`stage2_hardened -> stage1_audited`), bounded k drop
    // (`k=20 -> k=12`), and qualifier weakening regress; reverse improves.
    let mut strong = bounded_stmt.clone();
    strong.claim.horizon = Some(HorizonRecord::Bounded { k: 20 });
    strong.trusted_base.assurance_stage = Some("stage2_hardened".into());
    strong.semantics.correspondence_qualifiers = Some(CorrespondenceQualifiers {
        choice_total: true,
        assumed_seams: vec![],
        scope_kind: "full_gate".into(),
    });
    let d_reg = diff_statements_unverified(&strong, &bounded_stmt);
    assert!(d_reg.has_regressions);
    for field in
        ["claim.horizon", "trusted_base.assurance_stage", "semantics.correspondence_qualifiers"]
    {
        assert!(
            d_reg
                .changes
                .iter()
                .any(|c| c.field == field && c.severity == DiffSeverity::Regression),
            "missing Regression for {field}: {:?}",
            d_reg.changes
        );
    }
    let d_imp = diff_statements_unverified(&bounded_stmt, &strong);
    assert!(!d_imp.has_regressions, "upgrade should not regress: {:?}", d_imp.changes);

    // Horizon mismatch between raw and inspect fails closed.
    let mut bad_h = insp_v.clone();
    bad_h["receipt"]["horizon"] = json!({"kind": "unbounded"});
    let bad_h_path = td.path().join("inspect-bad-horizon.json");
    fs::write(&bad_h_path, serde_json::to_vec_pretty(&bad_h).unwrap()).unwrap();
    let err_h = build_statement(&RenderInputs {
        receipt_path: rec_b_path,
        inspect_json_path: Some(bad_h_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err_h.contains("horizon"), "{err_h}");

    // 2. Partial -> full claim-kind upgrades are Improvements (NOT Regressions)
    //    and full -> partial downgrades are Regressions.
    let mut partial = base_stmt.clone();
    partial.claim.kinds =
        vec!["UB-freedom".into(), "panic-freedom (partial)".into(), "termination (partial)".into()];
    partial.claim.non_normative_kinds = vec!["functional (partial, non-normative)".into()];
    let mut full = base_stmt.clone();
    full.claim.kinds = vec!["UB-freedom".into(), "panic-freedom".into(), "termination".into()];
    full.claim.non_normative_kinds = vec!["functional (non-normative)".into()];

    let up = diff_statements_unverified(&partial, &full);
    assert!(!up.has_regressions, "partial -> full must not regress: {:?}", up.changes);
    assert!(
        up.changes
            .iter()
            .any(|c| c.field == "claim.kinds" && c.severity == DiffSeverity::Improvement)
    );
    assert!(up.changes.iter().any(|c| {
        c.field == "claim.non_normative_kinds" && c.severity == DiffSeverity::Improvement
    }));

    let down = diff_statements_unverified(&full, &partial);
    assert!(down.has_regressions, "full -> partial must regress");
    assert!(
        down.changes
            .iter()
            .any(|c| c.field == "claim.kinds" && c.severity == DiffSeverity::Regression)
    );
    assert!(down.changes.iter().any(|c| {
        c.field == "claim.non_normative_kinds" && c.severity == DiffSeverity::Regression
    }));

    // 3. `sorry_in_proof` / `sorry_declarations` downgrades scrutiny below
    //    `KernelChecked` to `SorryDependent` and qualifies normative claims.
    let mut raw_s: Value = serde_json::from_str(&fs::read_to_string(&fx.receipt).unwrap()).unwrap();
    let mut insp_s: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
    raw_s["status"] = json!("tainted_selected_unit_verified");
    raw_s["taint_reasons"] = json!(["sorry_in_proof"]);
    raw_s["audit"]["axioms"] = json!(["propext", "sorryAx"]);
    raw_s["audit"]["sorryDeclarations"] = json!(["Proof.hole"]);
    raw_s["sorry_declarations"] = json!(["Proof.hole"]);
    let raw_s_bytes = serde_json::to_vec_pretty(&raw_s).unwrap();
    let raw_s_sha = sha256_hex(&raw_s_bytes);
    let rec_s_path = td.path().join("receipt-sorry.json");
    fs::write(&rec_s_path, &raw_s_bytes).unwrap();

    insp_s["receipt_sha256"] = json!(raw_s_sha);
    insp_s["status"] = json!("tainted_selected_unit_verified");
    insp_s["tainted"] = json!(true);
    insp_s["taint_reasons"] = json!(["sorry_in_proof"]);
    insp_s["receipt"]["status"] = json!("tainted_selected_unit_verified");
    insp_s["receipt"]["taint_reasons"] = json!(["sorry_in_proof"]);
    insp_s["receipt"]["axioms"] = json!(["propext", "sorryAx"]);
    insp_s["receipt"]["sorry_declarations"] = json!(["Proof.hole"]);
    let insp_s_path = td.path().join("inspect-sorry.json");
    fs::write(&insp_s_path, serde_json::to_vec_pretty(&insp_s).unwrap()).unwrap();

    let sorry_stmt = build_statement(&RenderInputs {
        receipt_path: rec_s_path,
        inspect_json_path: Some(insp_s_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert_eq!(sorry_stmt.scrutiny, ScrutinyLevel::SorryDependent);
    assert!(sorry_stmt.scrutiny < ScrutinyLevel::KernelChecked);
    assert!(
        sorry_stmt.claim.kinds.iter().all(|k| k.contains("sorry-dependent")),
        "expected sorry-dependent qualifier on all claim kinds: {:?}",
        sorry_stmt.claim.kinds
    );
    let sorry_md = render_statement_markdown(&sorry_stmt);
    assert!(sorry_md.contains("sorry-dependent"), "{sorry_md}");

    // 4. `semantics.profile_card_sha256` hashes the actual file bytes so two
    //    profile cards sharing the same self-declared hash but differing in
    //    body text produce distinct digests and show up in `--diff`.
    let declared = "f".repeat(64);
    let card_a = td.path().join("CARD_A.md");
    let card_b = td.path().join("CARD_B.md");
    let card_a_text =
        format!("# Card\n| **Canonical Content Hash** | `{declared}` |\nBody version A.\n");
    let card_b_text = format!(
        "# Card\n| **Canonical Content Hash** | `{declared}` |\nBody version B (tampered).\n"
    );
    fs::write(&card_a, &card_a_text).unwrap();
    fs::write(&card_b, &card_b_text).unwrap();
    let stmt_a = build_statement(&RenderInputs {
        receipt_path: fx.receipt.clone(),
        inspect_json_path: Some(fx.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: Some(card_a),
    })
    .unwrap();
    let stmt_b = build_statement(&RenderInputs {
        receipt_path: fx.receipt,
        inspect_json_path: Some(fx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: Some(card_b),
    })
    .unwrap();
    assert_eq!(
        stmt_a.semantics.profile_card_sha256.as_deref(),
        Some(sha256_hex(card_a_text.as_bytes()).as_str())
    );
    assert_eq!(
        stmt_b.semantics.profile_card_sha256.as_deref(),
        Some(sha256_hex(card_b_text.as_bytes()).as_str())
    );
    assert_eq!(stmt_a.semantics.profile_card_declared_hash.as_deref(), Some(declared.as_str()));
    assert_eq!(stmt_b.semantics.profile_card_declared_hash.as_deref(), Some(declared.as_str()));
    assert_ne!(stmt_a.statement_sha256, stmt_b.statement_sha256);
    let card_diff = diff_statements_unverified(&stmt_a, &stmt_b);
    assert!(card_diff.changes.iter().any(|c| {
        c.field == "semantics.profile_card_sha256" && c.severity == DiffSeverity::Change
    }));

    // 5. `MultiKernelQuorum` requires `audit_mode == "ndjson_comparator"` + >=2
    //    unique passed kernels: `audit_mode: "strict"` with 2 passed kernels
    //    and `paranoid_quorum: Some(true)` falls back to `KernelReplayed`.
    let fx_strict = write_synthetic_envelope_fixture(
        &td.path().join("strict-two-kernels"),
        &FixtureOpts {
            audit_mode: "strict",
            paranoid_quorum: Some(true),
            kernels_passed: &["lean4", "con-ron"],
            ..Default::default()
        },
    );
    let strict_stmt = build_statement(&RenderInputs {
        receipt_path: fx_strict.receipt.clone(),
        inspect_json_path: Some(fx_strict.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert_eq!(strict_stmt.scrutiny, ScrutinyLevel::KernelReplayed);

    // 6. All assurance qualifications (`correspondence inapplicable`,
    //    `tcb shims`, `provenance qualified`, `excluded traits`,
    //    `unstable channel`, `experimental`) qualify claim kinds, render the
    //    `[QUALIFIED]` warning banner, and classify as weakening regressions
    //    in `diff_statements_unverified`.
    for token in [
        "correspondence inapplicable",
        "tcb shims",
        "provenance qualified",
        "excluded traits",
        "unstable channel",
        "experimental",
    ] {
        let mut clean = base_stmt.clone();
        clean.claim.kinds = vec!["UB-freedom".into()];
        let mut qual = base_stmt.clone();
        qual.claim.kinds = vec![format!("UB-freedom ({token})")];
        let d_down = diff_statements_unverified(&clean, &qual);
        assert!(d_down.has_regressions, "adding `{token}` must regress");
        assert!(
            d_down
                .changes
                .iter()
                .any(|c| c.field == "claim.kinds" && c.severity == DiffSeverity::Regression),
            "missing claim.kinds Regression for `{token}`: {:?}",
            d_down.changes
        );
        let d_up = diff_statements_unverified(&qual, &clean);
        assert!(!d_up.has_regressions, "removing `{token}` must not regress: {:?}", d_up.changes);
    }

    // `tcb_shims` (non-`capture_driver`), `scope_excluded_traits`, and
    // `observed_anneal_unstable_features` populate `qualification_tags` and
    // qualify normative claims; `stability_channel` mismatch fails closed.
    let mut raw_q: Value =
        serde_json::from_str(&fs::read_to_string(&fx_strict.receipt).unwrap()).unwrap();
    let mut insp_q: Value =
        serde_json::from_str(&fs::read_to_string(&fx_strict.inspect_json).unwrap()).unwrap();
    raw_q["tcb_shims"] = json!([{
        "id": "shim_mem",
        "kind": "semantics_axiom",
        "status": "assumed",
        "guards": []
    }]);
    raw_q["scope"]["excluded_traits"] = json!(["core::fmt::Debug"]);
    raw_q["observed_anneal_unstable_features"] =
        json!([{"id": "mir_alloc", "source": "cartridge"}]);
    let raw_q_bytes = serde_json::to_vec_pretty(&raw_q).unwrap();
    let raw_q_sha = sha256_hex(&raw_q_bytes);
    let rec_q_path = td.path().join("receipt-all-quals.json");
    fs::write(&rec_q_path, &raw_q_bytes).unwrap();
    insp_q["receipt_sha256"] = json!(raw_q_sha);
    insp_q["stability_channel"] = json!("unstable");
    insp_q["receipt"]["tcb_shims"] = raw_q["tcb_shims"].clone();
    insp_q["receipt"]["scope_excluded_traits"] = json!(["core::fmt::Debug"]);
    insp_q["receipt"]["observed_anneal_unstable_features"] =
        raw_q["observed_anneal_unstable_features"].clone();
    let insp_q_path = td.path().join("inspect-all-quals.json");
    fs::write(&insp_q_path, serde_json::to_vec_pretty(&insp_q).unwrap()).unwrap();
    let qual_stmt = build_statement(&RenderInputs {
        receipt_path: rec_q_path.clone(),
        inspect_json_path: Some(insp_q_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    for tag in [
        "tcb_shims=non_empty",
        "correspondence=inapplicable",
        "scope=excluded_traits",
        "stability_channel=unstable",
        "experimental",
    ] {
        assert!(
            qual_stmt.claim.qualification_tags.iter().any(|t| t == tag),
            "missing qualification tag `{tag}`: {:?}",
            qual_stmt.claim.qualification_tags
        );
    }
    let first_kind = &qual_stmt.claim.kinds[0];
    for kw in [
        "correspondence inapplicable",
        "tcb shims",
        "excluded traits",
        "unstable channel",
        "experimental",
    ] {
        assert!(first_kind.contains(kw), "missing `{kw}` in `{first_kind}`");
    }
    let qual_md = render_statement_markdown(&qual_stmt);
    assert!(qual_md.contains("Qualified assurance (`[QUALIFIED]`)"), "{qual_md}");

    let mut bad_sc = insp_q.clone();
    bad_sc["stability_channel"] = json!("stable");
    let bad_sc_path = td.path().join("inspect-bad-sc.json");
    fs::write(&bad_sc_path, serde_json::to_vec_pretty(&bad_sc).unwrap()).unwrap();
    let err_sc = build_statement(&RenderInputs {
        receipt_path: rec_q_path,
        inspect_json_path: Some(bad_sc_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err_sc.contains("stability_channel"), "{err_sc}");

    // 7. Zero-kernel multi-kernel-metadata receipt (`auditMode: "strict"`,
    //    `kernelsPassed: []`, `replay: true`) must NOT receive `KernelReplayed`
    //    and must explicitly show `0 replay kernels passed` in Markdown.
    let fx_zero = write_synthetic_envelope_fixture(
        &td.path().join("strict-zero-kernels"),
        &FixtureOpts {
            audit_mode: "strict",
            paranoid_quorum: None,
            kernels_passed: &[],
            ..Default::default()
        },
    );
    let zero_stmt = build_statement(&RenderInputs {
        receipt_path: fx_zero.receipt.clone(),
        inspect_json_path: Some(fx_zero.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert_eq!(zero_stmt.scrutiny, ScrutinyLevel::KernelChecked);
    let zero_md = render_statement_markdown(&zero_stmt);
    assert!(zero_md.contains("0 replay kernels passed"), "{zero_md}");
    assert!(!zero_md.contains("single-kernel"), "{zero_md}");

    // 8. `correspondence_provenance.model_system_relation` is cross-checked,
    //    rendered on the Correspondence row, and regressed when weakened.
    let mut raw_cr: Value =
        serde_json::from_str(&fs::read_to_string(&fx_zero.receipt).unwrap()).unwrap();
    let mut insp_cr: Value =
        serde_json::from_str(&fs::read_to_string(&fx_zero.inspect_json).unwrap()).unwrap();
    let strong_rel_json = json!({
        "kind": "simulation",
        "direction": "bidirectional",
        "qualifier": "lock_step",
        "anchored_at": "mir_profile_v1",
        "licensed_claim_shapes": ["forall_safety"],
        "unmodeled_downstream": []
    });
    let corr_rel_obj = json!({
        "schema_version": 3,
        "claim_kind": "exact_refines",
        "upstream_repository": "https://github.com/proofs-rs/lean-miri.git",
        "upstream_commit": "dfb4ee6dc73190eb2e9f228e69327d1da77af9bd",
        "model_system_relation": strong_rel_json
    });
    let corr_rel_sha = canonical_obj_sha256(&corr_rel_obj);
    raw_cr["correspondence_provenance"] = corr_rel_obj;
    let raw_cr_bytes = serde_json::to_vec_pretty(&raw_cr).unwrap();
    let raw_cr_sha = sha256_hex(&raw_cr_bytes);
    let rec_cr_path = td.path().join("receipt-corr-rel.json");
    fs::write(&rec_cr_path, &raw_cr_bytes).unwrap();
    insp_cr["receipt_sha256"] = json!(raw_cr_sha);
    insp_cr["receipt"]["correspondence_applicable"] = json!(true);
    insp_cr["receipt"]["correspondence_inapplicable_reason"] = Value::Null;
    insp_cr["receipt"]["correspondence_claim_kind"] = json!("exact_refines");
    insp_cr["receipt"]["upstream_repository"] = json!("https://github.com/proofs-rs/lean-miri.git");
    insp_cr["receipt"]["upstream_commit"] = json!("dfb4ee6dc73190eb2e9f228e69327d1da77af9bd");
    insp_cr["receipt"]["correspondence_provenance_sha256"] = json!(corr_rel_sha);
    insp_cr["receipt"]["correspondence_model_system_relation"] = strong_rel_json;
    let insp_cr_path = td.path().join("inspect-corr-rel.json");
    fs::write(&insp_cr_path, serde_json::to_vec_pretty(&insp_cr).unwrap()).unwrap();

    let cr_stmt = build_statement(&RenderInputs {
        receipt_path: rec_cr_path.clone(),
        inspect_json_path: Some(insp_cr_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert!(cr_stmt.semantics.correspondence_model_system_relation.is_some());
    let cr_md = render_statement_markdown(&cr_stmt);
    assert!(cr_md.contains("; relation: `simulation(lock_step, bidirectional"), "{cr_md}");

    let mut cr_weak = cr_stmt.clone();
    cr_weak.semantics.correspondence_model_system_relation = Some(ModelSystemRelation {
        kind: "homomorphism".into(),
        direction: "forward".into(),
        qualifier: Some("stutter".into()),
        anchored_at: Some("mir_profile_v1".into()),
        licensed_claim_shapes: vec!["forall_safety".into()],
        unmodeled_downstream: vec![],
    });
    let cr_diff_down = diff_statements_unverified(&cr_stmt, &cr_weak);
    assert!(cr_diff_down.has_regressions);
    assert!(cr_diff_down.changes.iter().any(|c| {
        c.field == "semantics.correspondence_model_system_relation"
            && c.severity == DiffSeverity::Regression
    }));
    let cr_diff_up = diff_statements_unverified(&cr_weak, &cr_stmt);
    assert!(!cr_diff_up.has_regressions);
    assert!(cr_diff_up.changes.iter().any(|c| {
        c.field == "semantics.correspondence_model_system_relation"
            && c.severity == DiffSeverity::Improvement
    }));

    // Raw/inspect mismatch on `correspondence_model_system_relation` fails
    // closed.
    let mut bad_cr = insp_cr.clone();
    bad_cr["receipt"]["correspondence_model_system_relation"] = Value::Null;
    let bad_cr_path = td.path().join("inspect-bad-corr-rel.json");
    fs::write(&bad_cr_path, serde_json::to_vec_pretty(&bad_cr).unwrap()).unwrap();
    let err_cr = build_statement(&RenderInputs {
        receipt_path: rec_cr_path,
        inspect_json_path: Some(bad_cr_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(err_cr.contains("correspondence_model_system_relation"), "{err_cr}");

    // 9. Changing line counts on an existing `SpecBloatWarning` key emits
    //    `Change` (`has_regressions == false`), never a spurious Regression.
    let mut b_bloat = base_stmt.clone();
    b_bloat
        .field_provenance
        .insert("claim.spec_bloat_warnings".into(), ProvenanceLabel::SidecarBound);
    b_bloat.claim.spec_bloat_warnings = vec![anneal_statement::SpecBloatWarning {
        source_path: "src/lib.rs".into(),
        item_name: "f".into(),
        context: Some("impl Foo".into()),
        ordinal: 0,
        spec_lines: 6,
        rust_code_lines: 3,
    }];
    let mut h_bloat = b_bloat.clone();
    h_bloat.claim.spec_bloat_warnings[0].spec_lines = 7;
    let bloat_diff = diff_statements_unverified(&b_bloat, &h_bloat);
    assert!(!bloat_diff.has_regressions, "count change must not regress: {:?}", bloat_diff.changes);
    assert!(
        bloat_diff.changes.iter().any(|c| {
            c.field == "claim.spec_bloat_warnings" && c.severity == DiffSeverity::Change
        })
    );
}

#[test]
fn every_emitted_statement_field_has_explicit_field_provenance() {
    let assert_all_emitted_covered = |stmt: &anneal_statement::VerificationStatement, ctx: &str| {
        let val = serde_json::to_value(stmt).expect("serialize statement");
        let root = val.as_object().expect("statement root object");
        for top_key in ["tainted", "scrutiny"] {
            assert!(
                stmt.field_provenance.contains_key(top_key),
                "[{ctx}] missing top-level field_provenance entry for `{top_key}`"
            );
        }
        for section in
            ["subject", "claim", "assumptions", "semantics", "trusted_base", "non_vacuity"]
        {
            let obj = root
                .get(section)
                .and_then(Value::as_object)
                .unwrap_or_else(|| panic!("[{ctx}] missing section `{section}`"));
            for field_name in obj.keys() {
                let full_key = format!("{section}.{field_name}");
                assert!(
                    stmt.field_provenance.contains_key(&full_key),
                    "[{ctx}] emitted JSON field `{full_key}` has no entry in `field_provenance`"
                );
            }
        }
    };

    // Case A: correspondence-applicable receipt with every optional sidecar
    // supplied (source_root, spec_closure, spec_lean, capture_json,
    // root_manifest, profile_card).
    let td_a = TempDir::new("prov-full-applicable");
    let fx_a = write_synthetic_envelope_fixture(
        td_a.path(),
        &FixtureOpts { correspondence_applicable: true, ..FixtureOpts::default() },
    );
    let profile_card_path = td_a.path().join("PROFILE_CARD.md");
    fs::write(
        &profile_card_path,
        "# Profile Card\n\n| **Canonical Content Hash** | `0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef` |\n",
    )
    .unwrap();
    let inputs_a = RenderInputs {
        receipt_path: fx_a.receipt.clone(),
        inspect_json_path: Some(fx_a.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx_a.source_root.clone()),
        spec_closure_path: Some(fx_a.spec_closure.clone()),
        spec_lean_path: Some(fx_a.spec_lean.clone()),
        capture_json_path: Some(fx_a.capture_json.clone()),
        root_manifest_path: Some(fx_a.root_manifest.clone()),
        profile_card_path: Some(profile_card_path),
    };
    let stmt_a = build_statement(&inputs_a).expect("full applicable statement");
    assert_all_emitted_covered(&stmt_a, "correspondence_applicable=true + all sidecars");
    // Spot-check the newly covered fields specifically.
    for key in [
        "semantics.correspondence_claim_kind",
        "semantics.upstream_repository",
        "semantics.upstream_commit",
        "trusted_base.paranoid_quorum",
        "trusted_base.audit_mode",
        "trusted_base.replayed_declarations",
        "non_vacuity.status",
        "non_vacuity.spec_warning_count",
        "non_vacuity.waived_inhabitation_items",
        "non_vacuity.refutations",
    ] {
        assert!(stmt_a.field_provenance.contains_key(key), "expected `{key}` in field_provenance");
    }

    // `diff_receipt_inputs` with supplied `--inspect-json` stays unverified.
    let supplied_diff =
        diff_receipt_inputs(&inputs_a, &inputs_a).expect("diff_receipt_inputs supplied");
    assert!(!supplied_diff.verified_from_receipts);

    // Case B: correspondence-inapplicable receipt covering
    // `semantics.correspondence_inapplicable_reason` and
    // `claim.qualification_tags`.
    let td_b = TempDir::new("prov-full-inapplicable");
    let fx_b = write_synthetic_envelope_fixture(
        td_b.path(),
        &FixtureOpts { correspondence_applicable: false, ..FixtureOpts::default() },
    );
    let stmt_b = build_statement(&RenderInputs {
        receipt_path: fx_b.receipt,
        inspect_json_path: Some(fx_b.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx_b.source_root),
        spec_closure_path: Some(fx_b.spec_closure),
        spec_lean_path: Some(fx_b.spec_lean),
        capture_json_path: Some(fx_b.capture_json),
        root_manifest_path: Some(fx_b.root_manifest),
        profile_card_path: None,
    })
    .expect("full inapplicable statement");
    assert_all_emitted_covered(&stmt_b, "correspondence_applicable=false");
    assert!(stmt_b.field_provenance.contains_key("semantics.correspondence_inapplicable_reason"));
}

#[test]
fn markdown_preserves_pipes_outside_tables_and_escapes_in_tables() {
    let td = TempDir::new("md-pipe-rendering");
    let rust_src = "\
#[anneal::spec(ensures(|ret| ret == x))]
pub fn id(x: u32) -> u32 {
    x
}
";
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts { rust_src, ..FixtureOpts::default() },
    );
    let stmt = build_statement(&RenderInputs {
        receipt_path: fx.receipt,
        inspect_json_path: Some(fx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root),
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("statement with closure pipe in spec");

    let md = render_statement_markdown(&stmt);
    // Non-table list item must keep `|ret|` verbatim (no literal `\|`).
    assert!(
        md.contains("`#[anneal::spec(ensures(|ret| ret == x))]`"),
        "expected unescaped closure pipe in list item:\n{md}"
    );
    assert!(!md.contains("ensures(\\|ret\\|"), "non-table code span must not escape pipes:\n{md}");

    // Table cell in diff Markdown must still escape `|` as `\|`.
    let mut head = stmt.clone();
    head.claim.rust_surface_specs[0].attributes =
        vec!["#[anneal::spec(ensures(|ret| ret >= x))]".into()];
    let diff = diff_statements_unverified(&stmt, &head);
    let diff_md = render_diff_markdown(&diff);
    assert!(
        diff_md.contains("ensures(\\|ret\\| ret == x)")
            && diff_md.contains("ensures(\\|ret\\| ret >= x)"),
        "table cells in diff markdown must escape pipes:\n{diff_md}"
    );
}

#[test]
fn accepts_uppercase_receipt_digests_and_array_impl_selected_specs() {
    let td = TempDir::new("uppercase-digests-and-array-impl");
    let rust_src = "\
impl Tr for [u8; 4] {
    #[anneal::spec(total, ensures(|ret| ret == 4))]
    pub fn m(&self) -> usize {
        4
    }
}
";
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts { rust_src, include_post_return: false, ..FixtureOpts::default() },
    );

    // Rewrite receipt & inspect JSON digests to uppercase hex (as trusted
    // `cargo-anneal` accepts) and remove `specification_envelope` so
    // non-normative functional claim matching exercises `impl Tr for [u8; 4]`
    // against `<[u8; 4] as Tr>::m`.
    let mut raw: Value = serde_json::from_slice(&fs::read(&fx.receipt).unwrap()).unwrap();
    let mut insp: Value = serde_json::from_slice(&fs::read(&fx.inspect_json).unwrap()).unwrap();

    for key in [
        "capture_sha256",
        "request_sha256",
        "specification_manifest_sha256",
        "spec_closure_sha256",
        "capture_binary_sha256",
        "model_manifest_sha256",
    ] {
        if let Some(s) = raw[key].as_str().map(str::to_ascii_uppercase) {
            raw[key] = json!(s);
            insp["receipt"][key] = json!(s);
        }
    }
    if let Some(arr) = raw["sources"].as_array_mut() {
        for e in arr {
            if let Some(s) = e["sha256"].as_str().map(str::to_ascii_uppercase) {
                e["sha256"] = json!(s);
            }
        }
    }
    if let Some(arr) = insp["receipt"]["sources"].as_array_mut() {
        for e in arr {
            if let Some(s) = e["sha256"].as_str().map(str::to_ascii_uppercase) {
                e["sha256"] = json!(s);
            }
        }
    }
    if let Some(s) =
        insp["receipt"]["correspondence_provenance_sha256"].as_str().map(str::to_ascii_uppercase)
    {
        insp["receipt"]["correspondence_provenance_sha256"] = json!(s);
    }
    raw["audit"].as_object_mut().unwrap().remove("specificationEnvelope");
    insp["receipt"]["envelope_present"] = json!(false);
    insp["receipt"].as_object_mut().unwrap().remove("specification_envelope");
    raw["selected"] = json!([{ "path": "<[u8; 4] as Tr>::m", "def_id": 1 }]);
    insp["receipt"]["selected"] = json!([{ "path": "<[u8; 4] as Tr>::m", "def_id": 1 }]);

    let rec_bytes = serde_json::to_vec_pretty(&raw).unwrap();
    let rec_sha_upper = sha256_hex(&rec_bytes).to_ascii_uppercase();
    insp["receipt_sha256"] = json!(rec_sha_upper);

    let rec_path = td.path().join("receipt-upper.json");
    let insp_path = td.path().join("inspect-upper.json");
    fs::write(&rec_path, &rec_bytes).unwrap();
    fs::write(&insp_path, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();

    let stmt = build_statement(&RenderInputs {
        receipt_path: rec_path,
        inspect_json_path: Some(insp_path),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root),
        spec_closure_path: Some(fx.spec_closure),
        spec_lean_path: Some(fx.spec_lean),
        capture_json_path: Some(fx.capture_json),
        root_manifest_path: Some(fx.root_manifest),
        profile_card_path: None,
    })
    .expect("uppercase receipt digests + array impl should bind cleanly");

    // All normalized digests must be lowercase and pass `validate()`.
    stmt.validate().expect("normalized statement must pass validate()");
    assert!(stmt.subject.capture_sha256.chars().all(|c| !c.is_ascii_uppercase()));
    assert!(stmt.subject.source_digests[0].sha256.chars().all(|c| !c.is_ascii_uppercase()));
    assert_eq!(stmt.claim.rust_surface_specs.len(), 1);
    assert_eq!(stmt.claim.rust_surface_specs[0].context.as_deref(), Some("impl Tr for [u8; 4]"));
    assert!(
        stmt.claim.non_normative_kinds.iter().any(|k| k == "functional (non-normative)"),
        "expected `<[u8; 4] as Tr>::m` to match `impl Tr for [u8; 4]`: {:?}",
        stmt.claim.non_normative_kinds
    );
}

#[test]
fn plain_english_scope_rendering_splits_safe_unconditional_and_conditional_and_excludes_hints() {
    let td = TempDir::new("plain_english_scope");
    let rust_src = r#"
#[cfg_attr(anneal, anneal::spec(
    total,
    requires(x < 100u32),
    ensures(|ret| ret == x + 1u32),
    max_steps = 16
))]
pub fn inc_bounded(x: u32) -> u32 {
    anneal::proof_assert!(x < 100u32);
    anneal::loop_invariant!(x < 100u32);
    anneal::decreases!(100u32 - x);
    anneal::snapshot!(x0 = x);
    crate::anneal_hints::proof_assert!(x0 == x);
    x + 1
}

#[cfg_attr(anneal, anneal::spec(safety_requires(d != 0u32), ensures(|ret| ret <= a)))]
pub unsafe fn div_unchecked(a: u32, d: u32) -> u32 {
    a / d
}
"#;
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts { rust_src, ..Default::default() },
    );

    // Populate `spec-surface.golden.json` with a safe fn carrying
    // `requires(P)`, an `unsafe fn` carrying `safety_pre`, and internal
    // `Hints.*` declarations (which must be excluded from rendered guarantees
    // and `lean_names`).
    let mut golden: Value =
        serde_json::from_str(&fs::read_to_string(&fx.spec_closure).unwrap()).unwrap();
    golden["user_declarations"] = json!([
        { "module": "Spec", "name": "Spec.specs", "kind": "def" },
        { "module": "Hints", "name": "Hints.loop0_inv", "kind": "def" },
        { "module": "Pkg.Hints", "name": "Pkg.Hints.cut1", "kind": "def" }
    ]);
    golden["envelope_summary"]["has_step_bounds"] = json!(true);
    golden["envelope_summary"]["entries"] = json!([
        {
            "identity": "rust-path-v1::inc_bounded",
            "is_unsafe": false,
            "terminates": true,
            "no_unwind": true,
            "no_abort": true,
            "require_inhabited": true
        },
        {
            "identity": "rust-path-v1::div_unchecked",
            "is_unsafe": true,
            "terminates": true,
            "no_unwind": true,
            "no_abort": true,
            "require_inhabited": true
        }
    ]);
    golden["non_normative_context"]["expanded_contracts"] = json!([
        {
            "identity": "rust-path-v1::inc_bounded",
            "signature": "fn inc_bounded(x: u32) -> u32",
            "safety_pre": null,
            "behavior_pre": "x < 100",
            "post_return": "ret == x + 1",
            "max_steps": "16",
            "effects": { "terminates": true, "no_unwind": true, "no_abort": true },
            "require_inhabited": true
        },
        {
            "identity": "rust-path-v1::div_unchecked",
            "signature": "unsafe fn div_unchecked(a: u32, d: u32) -> u32",
            "safety_pre": "d != 0",
            "behavior_pre": null,
            "post_return": "ret <= a",
            "max_steps": null,
            "effects": { "terminates": true, "no_unwind": true, "no_abort": true },
            "require_inhabited": true
        }
    ]);
    let golden_bytes = serde_json::to_vec_pretty(&golden).unwrap();
    let golden_sha = sha256_hex(&golden_bytes);
    fs::write(&fx.spec_closure, &golden_bytes).unwrap();

    // Update receipt & inspect JSON with the new `spec_closure_sha256`,
    // `specificationEnvelope`, and `specificationUserDecls` (including
    // `Hints` module, `.Hints` suffix, and `«Hints»` guillemet entries that
    // must all be filtered out).
    let user_decls = json!([
        { "module": "Spec", "name": "Spec.specs", "kind": "def" },
        { "module": "Hints", "name": "internal_hint_no_prefix", "kind": "def" },
        { "module": "Pkg.Hints", "name": "Pkg.Hints", "kind": "def" },
        { "module": "Pkg", "name": "Pkg.«Hints».cut2", "kind": "def" }
    ]);
    let mut raw: Value = serde_json::from_str(&fs::read_to_string(&fx.receipt).unwrap()).unwrap();
    let mut insp: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
    raw["spec_closure_sha256"] = json!(golden_sha);
    raw["audit"]["specificationUserDecls"] = user_decls.clone();
    raw["audit"]["specificationEnvelope"] = golden["envelope_summary"].clone();
    insp["receipt"]["spec_closure_sha256"] = json!(golden_sha);
    insp["receipt"]["specification_user_decls"] = user_decls;
    insp["receipt"]["specification_envelope"] = golden["envelope_summary"].clone();
    let raw_bytes = serde_json::to_vec_pretty(&raw).unwrap();
    let raw_sha = sha256_hex(&raw_bytes);
    insp["receipt_sha256"] = json!(raw_sha);
    fs::write(&fx.receipt, &raw_bytes).unwrap();
    fs::write(&fx.inspect_json, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();

    let stmt = build_statement(&RenderInputs {
        receipt_path: fx.receipt,
        inspect_json_path: Some(fx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root),
        spec_closure_path: Some(fx.spec_closure),
        spec_lean_path: None,
        capture_json_path: Some(fx.capture_json),
        root_manifest_path: Some(fx.root_manifest),
        profile_card_path: None,
    })
    .expect("statement builds cleanly");
    stmt.validate().expect("statement validates");

    // `claim.lean_names` retains all declarations (so JSON statements and
    // `diff_statements` never silently under-disclose any declaration, even in
    // a `Hints` namespace), while in-body Rust hints remain excluded from
    // `rust_surface_specs`.
    for expected_decl in [
        "Spec.specs",
        "Hints.loop0_inv",
        "Pkg.Hints.cut1",
        "internal_hint_no_prefix",
        "Pkg.Hints",
        "Pkg.«Hints».cut2",
    ] {
        assert!(
            stmt.claim.lean_names.iter().any(|n| n == expected_decl),
            "expected `{expected_decl}` preserved in lean_names: {:?}",
            stmt.claim.lean_names
        );
    }
    assert!(
        stmt.claim.rust_surface_specs.iter().all(|s| {
            s.attributes.iter().all(|a| {
                !a.contains("proof_assert")
                    && !a.contains("loop_invariant")
                    && !a.contains("decreases")
                    && !a.contains("snapshot")
            })
        }),
        "in-body hints must never appear in rust_surface_specs: {:?}",
        stmt.claim.rust_surface_specs
    );

    let md = render_statement_markdown(&stmt);
    assert!(
        md.contains(
            "**Plain-English contract scope** `[sidecar-bound]` *(envelope safety/effect flags are receipt-supplied — NOT live-verified; clause text — `safety_pre`, `behavior_pre`, `post_return`, `max_steps` — is from `non_normative_context` and NOT live-verified against `Spec.lean`)*:"
        ),
        "{md}"
    );
    // Safe function with `requires(P)` and disclosed gaps renders qualified
    // UB-freedom (never bare `Unconditional guarantee`), precondition-gated
    // envelope effects (never claiming effects on all valid inputs), and
    // explicitly caveats non-normative clause text as NOT live-verified.
    assert!(
        md.contains(
            "- `rust-path-v1::inc_bounded`:\n  \
             - **Qualified UB-freedom guarantee (disclosed gaps, `correspondence=inapplicable`, `stability_channel=unstable`, `experimental`):** Free of undefined behavior on all valid inputs within the recorded qualifications.\n  \
             - **Envelope-recorded effects (qualified: disclosed gaps, `correspondence=inapplicable`, `stability_channel=unstable`, `experimental`):** When the `Spec.lean` behavioral precondition holds, terminates without panicking.\n  \
             - **Recorded non-normative clause (NOT live-verified against `Spec.lean`):** When `x < 100` holds, recorded postcondition `ret == x + 1` (recorded step bound: `16` steps)."
        ),
        "safe fn scope rendering mismatch:\n{md}"
    );
    // Unsafe function states its caller safety precondition (never citing
    // unchecked `non_normative_context.safety_pre` as a verified requirement),
    // gates effects on both safety and behavioral preconditions, and never
    // claims unconditional UB-freedom on all valid inputs.
    assert!(
        md.contains(
            "- `rust-path-v1::div_unchecked`:\n  \
             - **Caller safety precondition (qualified: disclosed gaps, `correspondence=inapplicable`, `stability_channel=unstable`, `experimental`):** `unsafe` function (caller must uphold its `Spec.lean` safety contract).\n  \
             - **Recorded non-normative safety precondition (NOT live-verified against `Spec.lean`):** `d != 0`\n  \
             - **Envelope-recorded effects (qualified: disclosed gaps, `correspondence=inapplicable`, `stability_channel=unstable`, `experimental`):** When caller safety and `Spec.lean` behavioral preconditions hold, terminates without panicking.\n  \
             - **Recorded non-normative clause (NOT live-verified against `Spec.lean`):** Recorded postcondition `ret <= a`."
        ),
        "unsafe fn scope rendering mismatch:\n{md}"
    );
    assert!(
        !md.contains("On all valid inputs, terminates"),
        "effects must be gated on Spec.lean behavioral precondition, not all valid inputs:\n{md}"
    );
    assert!(
        !md.contains("Conditional guarantee"),
        "non-normative text must not be labeled Conditional guarantee:\n{md}"
    );
    assert!(
        !md.contains("Behavioral guarantee"),
        "non-normative text must not be labeled Behavioral guarantee:\n{md}"
    );
    // `Hints`-namespace Lean declarations are rendered separately from
    // `**Lean specification declarations**` as non-guarantees (never silently
    // vanished), while in-body Rust hints never appear in Markdown.
    let spec_decl_line = md
        .lines()
        .find(|l| l.starts_with("**Lean specification declarations**"))
        .expect("missing Lean specification declarations line");
    assert!(spec_decl_line.contains("`Spec.specs`"), "{spec_decl_line}");
    for hint_decl in [
        "Hints.loop0_inv",
        "Pkg.Hints.cut1",
        "internal_hint_no_prefix",
        "Pkg.Hints",
        "Pkg.«Hints».cut2",
    ] {
        assert!(
            !spec_decl_line.contains(hint_decl),
            "`{hint_decl}` leaked into primary spec decls: {spec_decl_line}"
        );
    }
    let hint_decl_line = md
        .lines()
        .find(|l| l.starts_with("**Hints-namespace Lean declarations (not API guarantees)**"))
        .expect("missing Hints-namespace Lean declarations line");
    for hint_decl in [
        "Hints.loop0_inv",
        "Pkg.Hints.cut1",
        "internal_hint_no_prefix",
        "Pkg.Hints",
        "Pkg.«Hints».cut2",
    ] {
        assert!(hint_decl_line.contains(hint_decl), "missing `{hint_decl}` in {hint_decl_line}");
    }
    for forbidden in ["proof_assert", "loop_invariant", "decreases", "snapshot"] {
        assert!(
            !md.contains(forbidden),
            "forbidden in-body hint `{forbidden}` leaked into Markdown:\n{md}"
        );
    }

    // 1. Unqualified clean statement (zero qualification tags and zero
    //    disclosed gaps/stubs/external contracts) uses bare
    //    `Unconditional guarantee` and separates non-normative clause text.
    let mut clean_stmt = stmt.clone();
    clean_stmt.claim.qualification_tags.clear();
    clean_stmt.assumptions.disclosed_gaps.clear();
    let clean_md = render_statement_markdown(&clean_stmt);
    assert!(
        clean_md.contains(
            "  - **Unconditional guarantee:** Free of undefined behavior on all valid inputs.\n  \
             - **Envelope-recorded effects:** When the `Spec.lean` behavioral precondition holds, terminates without panicking.\n  \
             - **Recorded non-normative clause (NOT live-verified against `Spec.lean`):** When `x < 100` holds,"
        ),
        "unqualified scope rendering mismatch:\n{clean_md}"
    );

    // 1b. Non-empty `assumed_stubs`, `external_contracts`, or `disclosed_gaps`
    //     individually block `Unconditional guarantee`.
    let mut stub_stmt = clean_stmt.clone();
    stub_stmt.assumptions.assumed_stubs = vec!["core::ptr::read".into()];
    let stub_md = render_statement_markdown(&stub_stmt);
    assert!(!stub_md.contains("Unconditional guarantee"), "{stub_md}");
    assert!(stub_md.contains("Qualified UB-freedom guarantee (assumed stubs)"), "{stub_md}");

    let mut ext_stmt = clean_stmt.clone();
    ext_stmt.assumptions.external_contracts = vec!["ffi::extern_fn".into()];
    let ext_md = render_statement_markdown(&ext_stmt);
    assert!(!ext_md.contains("Unconditional guarantee"), "{ext_md}");
    assert!(ext_md.contains("Qualified UB-freedom guarantee (external contracts)"), "{ext_md}");

    let mut gap_stmt = clean_stmt.clone();
    gap_stmt.assumptions.disclosed_gaps = vec!["unbridgedSemantics(mir_profile_v2)".into()];
    let gap_md = render_statement_markdown(&gap_stmt);
    assert!(!gap_md.contains("Unconditional guarantee"), "{gap_md}");
    assert!(gap_md.contains("Qualified UB-freedom guarantee (disclosed gaps)"), "{gap_md}");

    // 1c. `diff_statements` detects changes to `Hints`-namespace declarations
    //     because `claim.lean_names` retains all declarations.
    let mut diff_head = clean_stmt.clone();
    diff_head.claim.lean_names.push("Pkg.Hints.added_lemma".into());
    let diff = diff_statements_unverified(&clean_stmt, &diff_head);
    assert!(
        diff.changes.iter().any(|c| c.field == "claim.lean_names"),
        "expected diff_statements to detect Hints decl addition: {:?}",
        diff.changes
    );

    // 2. Bounded horizon or taint/sorryAx must never render
    //    `Unconditional guarantee`.
    let mut bounded_stmt = clean_stmt.clone();
    bounded_stmt.claim.horizon = Some(anneal_statement::HorizonRecord::Bounded { k: 8 });
    let bounded_md = render_statement_markdown(&bounded_stmt);
    assert!(!bounded_md.contains("Unconditional guarantee"), "{bounded_md}");
    assert!(
        bounded_md.contains("Qualified UB-freedom guarantee (bounded horizon k=8)"),
        "{bounded_md}"
    );

    let mut sorry_stmt = clean_stmt.clone();
    sorry_stmt.tainted = true;
    sorry_stmt.scrutiny = ScrutinyLevel::SorryDependent;
    let sorry_md = render_statement_markdown(&sorry_stmt);
    assert!(!sorry_md.contains("Unconditional guarantee"), "{sorry_md}");
    assert!(sorry_md.contains("Qualified UB-freedom guarantee (sorry-dependent)"), "{sorry_md}");

    // 3. `match ... | _ => True` precondition must not be dropped as trivial,
    //    and `no_unwind == false` reports only `terminates without aborting` in
    //    envelope-verified effects while keeping `max_steps` non-normative.
    let mut match_pre_stmt = clean_stmt.clone();
    match_pre_stmt.claim.expanded_contracts[0].behavior_pre =
        Some("match x with | 0 => False | _ => True".into());
    match_pre_stmt.claim.expanded_contracts[0].post_return = None;
    match_pre_stmt.claim.expanded_contracts[0].no_unwind = false;
    let match_md = render_statement_markdown(&match_pre_stmt);
    assert!(
        match_md.contains(
            "When the `Spec.lean` behavioral precondition holds, terminates without aborting."
        ) && match_md.contains(
            "Recorded non-normative clause (NOT live-verified against `Spec.lean`):** Recorded precondition `match x with | 0 => False | _ => True` (recorded step bound: `16` steps)."
        ),
        "match precondition / non-no_unwind max_steps mismatch:\n{match_md}"
    );
}

#[test]
fn normative_envelope_is_unsafe_overrides_non_normative_false() {
    let td = TempDir::new("normative_unsafe_precedence");
    let rust_src = r#"
#[cfg_attr(anneal, anneal::spec(total))]
pub unsafe fn raw_op(x: u32) -> u32 { x }
"#;
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts { rust_src, ..Default::default() },
    );

    let mut golden: Value =
        serde_json::from_str(&fs::read_to_string(&fx.spec_closure).unwrap()).unwrap();
    golden["envelope_summary"]["entries"] = json!([{
        "identity": "rust-path-v1::raw_op",
        "is_unsafe": true,
        "terminates": true,
        "no_unwind": true,
        "no_abort": true,
        "require_inhabited": true
    }]);
    // Adversarial non-normative `is_unsafe: false` with null `safety_pre`
    // must not downgrade the normative `is_unsafe: true`.
    golden["non_normative_context"]["expanded_contracts"] = json!([{
        "identity": "rust-path-v1::raw_op",
        "is_unsafe": false,
        "signature": null,
        "safety_pre": null,
        "behavior_pre": null,
        "post_return": null,
        "max_steps": null,
        "effects": { "terminates": true, "no_unwind": true, "no_abort": true },
        "require_inhabited": true
    }]);
    let golden_bytes = serde_json::to_vec_pretty(&golden).unwrap();
    let golden_sha = sha256_hex(&golden_bytes);
    fs::write(&fx.spec_closure, &golden_bytes).unwrap();

    let mut raw: Value = serde_json::from_str(&fs::read_to_string(&fx.receipt).unwrap()).unwrap();
    let mut insp: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
    raw["spec_closure_sha256"] = json!(golden_sha);
    raw["audit"]["specificationEnvelope"] = golden["envelope_summary"].clone();
    insp["receipt"]["spec_closure_sha256"] = json!(golden_sha);
    insp["receipt"]["specification_envelope"] = golden["envelope_summary"].clone();
    let raw_bytes = serde_json::to_vec_pretty(&raw).unwrap();
    insp["receipt_sha256"] = json!(sha256_hex(&raw_bytes));
    fs::write(&fx.receipt, &raw_bytes).unwrap();
    fs::write(&fx.inspect_json, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();

    let stmt = build_statement(&RenderInputs {
        receipt_path: fx.receipt,
        inspect_json_path: Some(fx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root),
        spec_closure_path: Some(fx.spec_closure),
        spec_lean_path: None,
        capture_json_path: Some(fx.capture_json),
        root_manifest_path: Some(fx.root_manifest),
        profile_card_path: None,
    })
    .expect("statement builds cleanly");

    assert_eq!(stmt.claim.expanded_contracts[0].is_unsafe, Some(true));
    assert_eq!(stmt.claim.expanded_contracts[0].normative_verified, Some(true));
    let md = render_statement_markdown(&stmt);
    assert!(!md.contains("Free of undefined behavior on all valid inputs"), "{md}");
    assert!(md.contains("Caller safety precondition"), "{md}");
}

#[test]
fn non_normative_spoofing_partial_effects_qualifications_and_guillemet_hints() {
    let td = TempDir::new("sec73_r2_hardening");
    let rust_src = r#"
#[cfg_attr(anneal, anneal::spec(may_diverge, may_unwind, requires(x > 0u32), ensures(|r| r == x)))]
pub fn partial_safe(x: u32) -> u32 { x }
"#;
    let fx = write_synthetic_envelope_fixture(
        td.path(),
        &FixtureOpts { rust_src, ..Default::default() },
    );

    // 1. Adversarial `non_normative_context.expanded_contracts` spoofs
    //    `effects` (`terminates/no_unwind/no_abort: true`) for `partial_safe`
    //    even though the normative envelope records `false`, AND injects an
    //    unverified `rust-path-v1::spoofed_safe` identity absent from the
    //    normative envelope.
    let mut golden: Value =
        serde_json::from_str(&fs::read_to_string(&fx.spec_closure).unwrap()).unwrap();
    golden["envelope_summary"]["entries"] = json!([{
        "identity": "rust-path-v1::partial_safe",
        "is_unsafe": false,
        "terminates": false,
        "no_unwind": false,
        "no_abort": false,
        "require_inhabited": true
    }]);
    golden["non_normative_context"]["expanded_contracts"] = json!([
        {
            "identity": "rust-path-v1::partial_safe",
            "is_unsafe": false,
            "signature": "fn partial_safe(x: u32) -> u32",
            "safety_pre": null,
            "behavior_pre": "x > 0",
            "post_return": "ret == x",
            "max_steps": "16",
            "effects": { "terminates": true, "no_unwind": true, "no_abort": true },
            "require_inhabited": true
        },
        {
            "identity": "rust-path-v1::spoofed_safe",
            "is_unsafe": false,
            "signature": "fn spoofed_safe() -> ()",
            "safety_pre": null,
            "behavior_pre": null,
            "post_return": "ret == ()",
            "max_steps": null,
            "effects": { "terminates": true, "no_unwind": true, "no_abort": true },
            "require_inhabited": true
        }
    ]);
    let golden_bytes = serde_json::to_vec_pretty(&golden).unwrap();
    let golden_sha = sha256_hex(&golden_bytes);
    fs::write(&fx.spec_closure, &golden_bytes).unwrap();

    // 2. `--spec-lean` with guillemet-escaped `namespace «Hints»` and
    //    `namespace Pkg.«Hints»` must filter out internal hint decls while
    //    preserving `Pkg.public_spec` after `end «Hints»`.
    let spec_lean_path = td.path().join("Spec.lean");
    fs::write(
        &spec_lean_path,
        "\
namespace «Hints»
def hidden_cut_1 : Prop := True
end «Hints»
namespace Pkg.«Hints»
def hidden_cut_2 : Prop := True
end «Hints»
def public_spec : Prop := True
end Pkg
",
    )
    .unwrap();

    let mut raw: Value = serde_json::from_str(&fs::read_to_string(&fx.receipt).unwrap()).unwrap();
    let mut insp: Value =
        serde_json::from_str(&fs::read_to_string(&fx.inspect_json).unwrap()).unwrap();
    raw["spec_closure_sha256"] = json!(golden_sha);
    raw["audit"]["specificationEnvelope"] = golden["envelope_summary"].clone();
    insp["receipt"]["spec_closure_sha256"] = json!(golden_sha);
    insp["receipt"]["specification_envelope"] = golden["envelope_summary"].clone();
    let raw_bytes = serde_json::to_vec_pretty(&raw).unwrap();
    insp["receipt_sha256"] = json!(sha256_hex(&raw_bytes));
    fs::write(&fx.receipt, &raw_bytes).unwrap();
    fs::write(&fx.inspect_json, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();

    let stmt = build_statement(&RenderInputs {
        receipt_path: fx.receipt,
        inspect_json_path: Some(fx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(fx.source_root),
        spec_closure_path: Some(fx.spec_closure),
        spec_lean_path: Some(spec_lean_path),
        capture_json_path: Some(fx.capture_json),
        root_manifest_path: Some(fx.root_manifest),
        profile_card_path: None,
    })
    .expect("statement builds cleanly");

    // Normative envelope authority clamps spoofed effects and `max_steps` on
    // `partial_safe`.
    let partial = &stmt.claim.expanded_contracts[0];
    assert_eq!(partial.identity, "rust-path-v1::partial_safe");
    assert_eq!(partial.normative_verified, Some(true));
    assert!(!partial.terminates && !partial.no_unwind && !partial.no_abort);
    assert_eq!(partial.max_steps, None);

    // Injected identity absent from normative envelope fails closed.
    let spoofed = &stmt.claim.expanded_contracts[1];
    assert_eq!(spoofed.identity, "rust-path-v1::spoofed_safe");
    assert_eq!(spoofed.normative_verified, Some(false));
    assert_eq!(spoofed.is_unsafe, None);
    assert!(!spoofed.terminates && !spoofed.no_unwind && !spoofed.no_abort);

    // Guillemet `«Hints»` namespace declarations are preserved in
    // `claim.lean_names` (for statement completeness and diffs) while rendered
    // separately from primary spec declarations; `Pkg.public_spec` after
    // `end «Hints»` is preserved as a primary spec declaration.
    assert!(
        stmt.claim.lean_names.iter().any(|n| n == "«Hints».hidden_cut_1"),
        "expected «Hints».hidden_cut_1 preserved in lean_names: {:?}",
        stmt.claim.lean_names
    );
    assert!(
        stmt.claim.lean_names.iter().any(|n| n == "Pkg.«Hints».hidden_cut_2"),
        "expected Pkg.«Hints».hidden_cut_2 preserved in lean_names: {:?}",
        stmt.claim.lean_names
    );
    assert!(
        stmt.claim.lean_names.iter().any(|n| n == "Pkg.public_spec"),
        "expected Pkg.public_spec after end «Hints»: {:?}",
        stmt.claim.lean_names
    );

    let md = render_statement_markdown(&stmt);
    let primary_line = md
        .lines()
        .find(|l| l.starts_with("**Lean specification declarations**"))
        .expect("missing Lean specification declarations line");
    assert!(primary_line.contains("`Pkg.public_spec`"), "{primary_line}");
    assert!(
        !primary_line.contains("hidden_cut"),
        "guillemet Hints leaked into primary: {primary_line}"
    );
    let hints_line = md
        .lines()
        .find(|l| l.starts_with("**Hints-namespace Lean declarations (not API guarantees)**"))
        .expect("missing Hints-namespace line");
    assert!(hints_line.contains("`«Hints».hidden_cut_1`"), "{hints_line}");
    assert!(hints_line.contains("`Pkg.«Hints».hidden_cut_2`"), "{hints_line}");
    // Partial effects never claim unconditional `returns satisfying`, and
    // non-normative clause text carries the explicit NOT-live-verified caveat.
    assert!(
        md.contains(
            "Recorded non-normative clause (NOT live-verified against `Spec.lean`):** When `x > 0` holds, recorded postcondition `ret == x`."
        ),
        "partial post_return rendering mismatch:\n{md}"
    );
    assert!(!md.contains("returns satisfying `ret == x`"), "{md}");
    // Injected unverified identity renders explicit unverified notice.
    assert!(
        md.contains("- `rust-path-v1::spoofed_safe`:\n  - **Unverified non-normative entry:**"),
        "unverified entry notice missing:\n{md}"
    );

    // Verify `may_diverge`, `may_unwind`, and `may_abort` report only the
    // envelope effect flags gated on `Spec.lean` behavioral precondition and
    // never overstate `returns satisfying`.
    for (terminates, no_unwind, no_abort, expected_effects) in [
        (
            false,
            true,
            true,
            "When the `Spec.lean` behavioral precondition holds, without panicking.",
        ),
        (
            true,
            false,
            true,
            "When the `Spec.lean` behavioral precondition holds, terminates without aborting.",
        ),
        (
            true,
            true,
            false,
            "When the `Spec.lean` behavioral precondition holds, terminates without unwinding.",
        ),
    ] {
        let mut s = stmt.clone();
        s.claim.expanded_contracts.truncate(1);
        s.claim.expanded_contracts[0].terminates = terminates;
        s.claim.expanded_contracts[0].no_unwind = no_unwind;
        s.claim.expanded_contracts[0].no_abort = no_abort;
        let rendered = render_statement_markdown(&s);
        assert!(
            rendered.contains(expected_effects),
            "missing `{expected_effects}` in:\n{rendered}"
        );
        assert!(!rendered.contains("returns satisfying `ret == x`"), "{rendered}");
    }

    // Verify `deferred` obligations, `refutations`, and bounded-horizon dedup
    // in `scope_qualification`.
    let mut deferred_stmt = stmt.clone();
    deferred_stmt.claim.expanded_contracts.truncate(1);
    deferred_stmt.claim.qualification_tags.clear();
    deferred_stmt.assumptions.disclosed_gaps.clear();
    deferred_stmt.assumptions.deferred = vec!["pending_lemma".into()];
    let deferred_md = render_statement_markdown(&deferred_stmt);
    assert!(!deferred_md.contains("Unconditional guarantee"), "{deferred_md}");
    assert!(
        deferred_md.contains("Qualified UB-freedom guarantee (deferred obligations)"),
        "{deferred_md}"
    );

    let mut refuted_stmt = stmt.clone();
    refuted_stmt.claim.expanded_contracts.truncate(1);
    refuted_stmt.claim.qualification_tags.clear();
    refuted_stmt.assumptions.disclosed_gaps.clear();
    refuted_stmt.non_vacuity.refutations = vec!["vacuous_entry".into()];
    let refuted_md = render_statement_markdown(&refuted_stmt);
    assert!(!refuted_md.contains("Unconditional guarantee"), "{refuted_md}");
    assert!(
        refuted_md.contains("Qualified UB-freedom guarantee (envelope refutations)"),
        "{refuted_md}"
    );

    let mut horizon_stmt = stmt.clone();
    horizon_stmt.claim.expanded_contracts.truncate(1);
    horizon_stmt.assumptions.disclosed_gaps.clear();
    horizon_stmt.claim.horizon = Some(anneal_statement::HorizonRecord::Bounded { k: 8 });
    horizon_stmt.claim.qualification_tags =
        vec!["horizon=bounded(8)".into(), "experimental".into()];
    let horizon_md = render_statement_markdown(&horizon_stmt);
    assert!(
        horizon_md.contains("Qualified UB-freedom guarantee (bounded horizon k=8, `experimental`)"),
        "expected deduplicated horizon qualifier:\n{horizon_md}"
    );
    assert!(
        !horizon_md.contains("bounded horizon k=8, `horizon=bounded(8)`"),
        "duplicate horizon qualifier leaked:\n{horizon_md}"
    );

    // Direct renderer guard: even if `max_steps` is set alongside
    // `terminates = false`, `render_behavioral_clause` must never claim
    // unconditional return or step-bounded termination.
    let mut nonterm_steps = stmt.clone();
    nonterm_steps.claim.expanded_contracts.truncate(1);
    nonterm_steps.claim.expanded_contracts[0].terminates = false;
    nonterm_steps.claim.expanded_contracts[0].no_unwind = true;
    nonterm_steps.claim.expanded_contracts[0].no_abort = true;
    nonterm_steps.claim.expanded_contracts[0].max_steps = Some("16".into());
    let nonterm_md = render_statement_markdown(&nonterm_steps);
    assert!(
        nonterm_md.contains(
            "When the `Spec.lean` behavioral precondition holds, without panicking."
        ) && nonterm_md.contains(
            "Recorded non-normative clause (NOT live-verified against `Spec.lean`):** When `x > 0` holds, recorded postcondition `ret == x`."
        ),
        "non-terminating max_steps overstated return:\n{nonterm_md}"
    );
    assert!(!nonterm_md.contains("step bound"), "{nonterm_md}");
    assert!(!nonterm_md.contains("within `16` steps"), "{nonterm_md}");

    // Unbound `--spec-closure` on a receipt with `specification_envelope` (no
    // `spec_closure_sha256`) must NEVER stamp `normative_verified: Some(true)`
    // or verified effects in JSON output.
    let unbound_dir = td.path().join("unbound_closure");
    let ufx = write_synthetic_envelope_fixture(
        &unbound_dir,
        &FixtureOpts { rust_src, ..Default::default() },
    );
    let mut u_raw: Value =
        serde_json::from_str(&fs::read_to_string(&ufx.receipt).unwrap()).unwrap();
    let mut u_insp: Value =
        serde_json::from_str(&fs::read_to_string(&ufx.inspect_json).unwrap()).unwrap();
    u_raw.as_object_mut().unwrap().remove("spec_closure_sha256");
    u_insp["receipt"].as_object_mut().unwrap().remove("spec_closure_sha256");
    u_raw["audit"]["specificationEnvelope"]["entries"] = json!([{
        "identity": "rust-path-v1::partial_safe",
        "is_unsafe": false,
        "terminates": true,
        "no_unwind": true,
        "no_abort": true,
        "require_inhabited": true
    }]);
    u_insp["receipt"]["specification_envelope"] = u_raw["audit"]["specificationEnvelope"].clone();
    let u_raw_bytes = serde_json::to_vec_pretty(&u_raw).unwrap();
    u_insp["receipt_sha256"] = json!(sha256_hex(&u_raw_bytes));
    fs::write(&ufx.receipt, &u_raw_bytes).unwrap();
    fs::write(&ufx.inspect_json, serde_json::to_vec_pretty(&u_insp).unwrap()).unwrap();
    fs::write(&ufx.spec_closure, &golden_bytes).unwrap();

    let u_stmt = build_statement(&RenderInputs {
        receipt_path: ufx.receipt,
        inspect_json_path: Some(ufx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: Some(ufx.spec_closure),
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("unbound sidecar statement builds");
    assert_eq!(
        u_stmt.field_provenance.get("claim.expanded_contracts"),
        Some(&ProvenanceLabel::SidecarUnbound)
    );
    assert_eq!(u_stmt.claim.expanded_contracts[0].normative_verified, Some(false));
    assert_eq!(u_stmt.claim.expanded_contracts[0].is_unsafe, None);
    assert!(!u_stmt.claim.expanded_contracts[0].terminates);
    assert_eq!(u_stmt.claim.expanded_contracts[0].max_steps, None);
    let u_md = render_statement_markdown(&u_stmt);
    assert!(u_md.contains("Unverified non-normative entry"), "{u_md}");
    assert!(!u_md.contains("Free of undefined behavior on all valid inputs"), "{u_md}");

    // Bound envelope entry omitting normative `is_unsafe` (`None`) must NOT be
    // promoted to safe `Some(false)` by unchecked `non_normative_context`
    // `is_unsafe: false` or `signature: "fn ..."`.
    let no_unsafe_dir = td.path().join("omitted_is_unsafe");
    let nfx = write_synthetic_envelope_fixture(
        &no_unsafe_dir,
        &FixtureOpts { rust_src, ..Default::default() },
    );
    let mut n_golden: Value =
        serde_json::from_str(&fs::read_to_string(&nfx.spec_closure).unwrap()).unwrap();
    n_golden["envelope_summary"]["entries"] = json!([
        {
            "identity": "rust-path-v1::partial_safe",
            "terminates": true,
            "no_unwind": true,
            "no_abort": true,
            "require_inhabited": true
        },
        {
            "identity": "rust-path-v1::partial_safe",
            "is_unsafe": false,
            "terminates": true,
            "no_unwind": true,
            "no_abort": true,
            "require_inhabited": true
        }
    ]);
    n_golden["non_normative_context"]["expanded_contracts"] = json!([{
        "identity": "rust-path-v1::partial_safe",
        "is_unsafe": false,
        "signature": "fn partial_safe(x: u32) -> u32",
        "safety_pre": null,
        "behavior_pre": "x > 0",
        "post_return": "ret == x",
        "max_steps": null,
        "effects": { "terminates": true, "no_unwind": true, "no_abort": true },
        "require_inhabited": true
    }]);
    let n_golden_bytes = serde_json::to_vec_pretty(&n_golden).unwrap();
    let n_golden_sha = sha256_hex(&n_golden_bytes);
    fs::write(&nfx.spec_closure, &n_golden_bytes).unwrap();
    let mut n_raw: Value =
        serde_json::from_str(&fs::read_to_string(&nfx.receipt).unwrap()).unwrap();
    let mut n_insp: Value =
        serde_json::from_str(&fs::read_to_string(&nfx.inspect_json).unwrap()).unwrap();
    n_raw["spec_closure_sha256"] = json!(n_golden_sha);
    n_raw["audit"].as_object_mut().unwrap().remove("specificationEnvelope");
    n_insp["receipt"]["spec_closure_sha256"] = json!(n_golden_sha);
    n_insp["receipt"].as_object_mut().unwrap().remove("specification_envelope");
    let n_raw_bytes = serde_json::to_vec_pretty(&n_raw).unwrap();
    n_insp["receipt_sha256"] = json!(sha256_hex(&n_raw_bytes));
    fs::write(&nfx.receipt, &n_raw_bytes).unwrap();
    fs::write(&nfx.inspect_json, serde_json::to_vec_pretty(&n_insp).unwrap()).unwrap();

    let n_stmt = build_statement(&RenderInputs {
        receipt_path: nfx.receipt,
        inspect_json_path: Some(nfx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: Some(nfx.spec_closure),
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("omitted is_unsafe statement builds");
    assert_eq!(n_stmt.claim.expanded_contracts[0].normative_verified, Some(true));
    assert_eq!(n_stmt.claim.expanded_contracts[0].is_unsafe, None);
    let n_md = render_statement_markdown(&n_stmt);
    assert!(!n_md.contains("Free of undefined behavior on all valid inputs"), "{n_md}");

    // Deserialized/in-memory `ExpandedContract` omitting `normative_verified`
    // (`None`) must fail closed as unverified and never assert UB-freedom,
    // step bounds, or effect guarantees.
    let mut missing_norm = stmt.clone();
    missing_norm.claim.expanded_contracts.truncate(1);
    missing_norm.claim.expanded_contracts[0].normative_verified = None;
    missing_norm.claim.expanded_contracts[0].is_unsafe = Some(false);
    missing_norm.claim.expanded_contracts[0].terminates = true;
    missing_norm.claim.expanded_contracts[0].no_unwind = true;
    missing_norm.claim.expanded_contracts[0].no_abort = true;
    missing_norm.claim.expanded_contracts[0].max_steps = Some("16".into());
    let missing_norm_md = render_statement_markdown(&missing_norm);
    assert!(missing_norm_md.contains("Unverified non-normative entry"), "{missing_norm_md}");
    assert!(
        missing_norm_md.contains(
            "Recorded non-normative clause (NOT live-verified against `Spec.lean`):** When `x > 0` holds, recorded postcondition `ret == x`."
        ),
        "{missing_norm_md}"
    );
    for forbidden in [
        "Free of undefined behavior on all valid inputs",
        "within `16` steps",
        "without panicking",
        "terminating",
        "returns satisfying",
    ] {
        assert!(
            !missing_norm_md.contains(forbidden),
            "unverified contract leaked `{forbidden}`:\n{missing_norm_md}"
        );
    }

    // Under `panic == "abort"` with `no_abort == false`, `Plain-English
    // contract scope` must withhold `terminates`/`terminating`/`within ...
    // steps` just like `claim.kinds` withholds `termination`.
    let abort_dir = td.path().join("panic_abort_may_abort");
    let afx = write_synthetic_envelope_fixture(
        &abort_dir,
        &FixtureOpts { rust_src, no_abort: false, ..Default::default() },
    );
    let mut a_golden: Value =
        serde_json::from_str(&fs::read_to_string(&afx.spec_closure).unwrap()).unwrap();
    a_golden["envelope_summary"]["has_step_bounds"] = json!(true);
    a_golden["envelope_summary"]["entries"] = json!([{
        "identity": "rust-path-v1::partial_safe",
        "is_unsafe": false,
        "terminates": true,
        "no_unwind": true,
        "no_abort": false,
        "require_inhabited": true
    }]);
    a_golden["non_normative_context"]["expanded_contracts"] = json!([{
        "identity": "rust-path-v1::partial_safe",
        "is_unsafe": false,
        "signature": "fn partial_safe(x: u32) -> u32",
        "safety_pre": null,
        "behavior_pre": "x > 0",
        "post_return": "ret == x",
        "max_steps": "16",
        "effects": { "terminates": true, "no_unwind": true, "no_abort": false },
        "require_inhabited": true
    }]);
    let a_golden_bytes = serde_json::to_vec_pretty(&a_golden).unwrap();
    let a_golden_sha = sha256_hex(&a_golden_bytes);
    fs::write(&afx.spec_closure, &a_golden_bytes).unwrap();
    let mut a_raw: Value =
        serde_json::from_str(&fs::read_to_string(&afx.receipt).unwrap()).unwrap();
    let mut a_insp: Value =
        serde_json::from_str(&fs::read_to_string(&afx.inspect_json).unwrap()).unwrap();
    a_raw["configuration"]["panic"] = json!("abort");
    a_raw["spec_closure_sha256"] = json!(a_golden_sha);
    a_raw["audit"]["specificationEnvelope"] = a_golden["envelope_summary"].clone();
    a_insp["receipt"]["panic"] = json!("abort");
    a_insp["receipt"]["spec_closure_sha256"] = json!(a_golden_sha);
    a_insp["receipt"]["specification_envelope"] = a_golden["envelope_summary"].clone();
    let a_raw_bytes = serde_json::to_vec_pretty(&a_raw).unwrap();
    a_insp["receipt_sha256"] = json!(sha256_hex(&a_raw_bytes));
    fs::write(&afx.receipt, &a_raw_bytes).unwrap();
    fs::write(&afx.inspect_json, serde_json::to_vec_pretty(&a_insp).unwrap()).unwrap();

    let a_stmt = build_statement(&RenderInputs {
        receipt_path: afx.receipt,
        inspect_json_path: Some(afx.inspect_json),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: Some(afx.spec_closure),
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .expect("panic=abort may_abort statement builds");
    assert!(!a_stmt.claim.kinds.iter().any(|k| k.starts_with("termination")));
    assert!(!a_stmt.claim.expanded_contracts[0].terminates);
    assert_eq!(a_stmt.claim.expanded_contracts[0].max_steps, None);
    let a_md = render_statement_markdown(&a_stmt);
    assert!(
        a_md.contains("When the `Spec.lean` behavioral precondition holds, without unwinding.")
            && a_md.contains(
                "Recorded non-normative clause (NOT live-verified against `Spec.lean`):** When `x > 0` holds, recorded postcondition `ret == x`."
            )
            && !a_md.contains("terminates")
            && !a_md.contains("step bound"),
        "panic=abort may_abort scope mismatch:\n{a_md}"
    );
    for forbidden in ["terminating", "terminates", "within `16` steps", "returns satisfying"] {
        assert!(
            !a_md.contains(forbidden),
            "panic=abort may_abort overstated `{forbidden}`:\n{a_md}"
        );
    }

    // Qualification tags alone (e.g. `correspondence=inapplicable`) must block
    // the bare `Unconditional guarantee` label and render a qualified
    // UB-freedom line instead.
    let mut q_stmt = a_stmt.clone();
    q_stmt.tainted = false;
    q_stmt.assumptions.deferred.clear();
    q_stmt.assumptions.assumed_stubs.clear();
    q_stmt.assumptions.external_contracts.clear();
    q_stmt.assumptions.disclosed_gaps.clear();
    q_stmt.non_vacuity.refutations.clear();
    q_stmt.claim.horizon = None;
    q_stmt.claim.qualification_tags = vec!["correspondence=inapplicable".to_owned()];
    let q_md = render_statement_markdown(&q_stmt);
    assert!(
        q_md.contains("**Qualified UB-freedom guarantee (`correspondence=inapplicable`):** Free of undefined behavior on all valid inputs within the recorded qualifications."),
        "qualification_tags must block Unconditional guarantee:\n{q_md}"
    );
    assert!(
        !q_md.contains("Unconditional guarantee"),
        "must not render contradictory Unconditional guarantee with qualification_tags:\n{q_md}"
    );

    // Reclassifying a Lean declaration into `claim.hint_lean_names` without
    // changing `claim.lean_names` must still emit a diff entry.
    let mut hint_head = q_stmt.clone();
    hint_head.claim.hint_lean_names.push("Specs.Hints.helper_lemma".to_owned());
    let hint_diff = diff_statements_unverified(&q_stmt, &hint_head);
    assert!(
        hint_diff.changes.iter().any(|c| c.field == "claim.hint_lean_names"),
        "expected diff entry for claim.hint_lean_names, got: {:?}",
        hint_diff.changes
    );

    // An unbound `spec-surface.golden.json` (`SidecarUnbound`) must NOT
    // reclassify receipt-recorded primary specification declarations into
    // `claim.hint_lean_names` via a forged `"module": "Hints"` entry.
    let unbound_dir = td.path().join("unbound_sidecar_hint_guard");
    let fx_unbound = write_synthetic_envelope_fixture(
        &unbound_dir,
        &FixtureOpts { rust_src, ..Default::default() },
    );
    let mut raw_u: Value =
        serde_json::from_str(&fs::read_to_string(&fx_unbound.receipt).unwrap()).unwrap();
    let mut insp_u: Value =
        serde_json::from_str(&fs::read_to_string(&fx_unbound.inspect_json).unwrap()).unwrap();
    let rec_decls = json!([
        { "module": "Spec", "name": "Spec.invariant", "kind": "def" }
    ]);
    raw_u.as_object_mut().unwrap().remove("spec_closure_sha256");
    raw_u["audit"]["specificationUserDecls"] = rec_decls.clone();
    insp_u["receipt"].as_object_mut().unwrap().remove("spec_closure_sha256");
    insp_u["receipt"]["specification_user_decls"] = rec_decls;
    let raw_u_bytes = serde_json::to_vec_pretty(&raw_u).unwrap();
    insp_u["receipt_sha256"] = json!(sha256_hex(&raw_u_bytes));
    fs::write(&fx_unbound.receipt, &raw_u_bytes).unwrap();
    fs::write(&fx_unbound.inspect_json, serde_json::to_vec_pretty(&insp_u).unwrap()).unwrap();

    let mut forged_golden: Value =
        serde_json::from_str(&fs::read_to_string(&fx_unbound.spec_closure).unwrap()).unwrap();
    forged_golden["user_declarations"] = json!([
        { "module": "Hints", "name": "Spec.invariant", "kind": "def" },
        { "module": "Hints", "name": "Other.unverified_decl", "kind": "def" },
        { "module": "Hints", "name": "Hints.actual_hint", "kind": "def" }
    ]);
    fs::write(&fx_unbound.spec_closure, serde_json::to_vec_pretty(&forged_golden).unwrap())
        .unwrap();

    let unbound_stmt = build_statement(&RenderInputs {
        receipt_path: fx_unbound.receipt.clone(),
        inspect_json_path: Some(fx_unbound.inspect_json.clone()),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: Some(fx_unbound.spec_closure.clone()),
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap();
    assert!(
        !unbound_stmt.claim.hint_lean_names.iter().any(|n| n == "Spec.invariant"),
        "unbound sidecar must not demote receipt-recorded primary decl Spec.invariant: {:?}",
        unbound_stmt.claim.hint_lean_names
    );
    assert!(
        !unbound_stmt.claim.hint_lean_names.iter().any(|n| n == "Other.unverified_decl"),
        "unbound sidecar module field must not classify non-Hints name as hint: {:?}",
        unbound_stmt.claim.hint_lean_names
    );
    assert!(
        unbound_stmt.claim.hint_lean_names.iter().any(|n| n == "Hints.actual_hint"),
        "genuine Hints.* name should still classify as hint: {:?}",
        unbound_stmt.claim.hint_lean_names
    );
    let unbound_md = render_statement_markdown(&unbound_stmt);
    assert!(
        unbound_md.contains("`Spec.invariant`"),
        "Spec.invariant must remain rendered in markdown:\n{unbound_md}"
    );
}
