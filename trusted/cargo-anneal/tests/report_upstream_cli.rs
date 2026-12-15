// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end CLI tests for `cargo anneal report-upstream`.

use std::{
    fs,
    io::Write as _,
    process::{Command, Stdio},
};

use serde_json::Value;
use tempfile::TempDir;

const BIN: &str = env!("CARGO_BIN_EXE_cargo-anneal");

fn run_status(env_val: Option<&str>, extra_env: &[(&str, &str)]) -> Value {
    let mut cmd = Command::new(BIN);
    cmd.args(["anneal", "report-upstream", "status", "--json"]);
    cmd.env_remove("ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM");
    cmd.env_remove("DO_NOT_TRACK");
    if let Some(v) = env_val {
        cmd.env("ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM", v);
    }
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    let output = cmd.output().expect("spawn cargo-anneal status");
    assert!(
        output.status.success(),
        "status failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).expect("valid status JSON")
}

#[test]
fn status_cli_covers_all_modes_and_ignores_dnt() {
    // Unset with DO_NOT_TRACK=1 -> still `ask` + suggest_setting_env=true.
    let unset = run_status(None, &[("DO_NOT_TRACK", "1")]);
    assert_eq!(unset["mode"], "ask");
    assert_eq!(unset["source"], "unset");
    assert_eq!(unset["suggest_setting_env"], true);
    assert!(unset.get("warning").is_none());

    // `always` with DO_NOT_TRACK=1 -> still `always`.
    let always = run_status(Some("ALWAYS"), &[("DO_NOT_TRACK", "1")]);
    assert_eq!(always["mode"], "always");
    assert_eq!(always["source"], "env");
    assert_eq!(always["suggest_setting_env"], false);

    // `ask`
    let ask = run_status(Some(" ask "), &[]);
    assert_eq!(ask["mode"], "ask");
    assert_eq!(ask["source"], "env");
    assert_eq!(ask["suggest_setting_env"], false);

    // `never`
    let never = run_status(Some("never"), &[]);
    assert_eq!(never["mode"], "never");
    assert_eq!(never["source"], "env");
    assert_eq!(never["suggest_setting_env"], false);

    // Unrecognized value -> fail closed to `never` with warning.
    let bad = run_status(Some("sometimes"), &[]);
    assert_eq!(bad["mode"], "never");
    assert_eq!(bad["source"], "invalid_fail_closed");
    assert_eq!(bad["suggest_setting_env"], false);
    assert!(bad["warning"].as_str().unwrap_or("").contains("failing closed"));
}

#[test]
fn cli_check_stage_and_handoff_pipeline_end_to_end() {
    let ws = TempDir::new().expect("workspace tempdir");
    fs::write(
        ws.path().join("Cargo.toml"),
        "[package]\nname = \"private-crate-demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::create_dir_all(ws.path().join("src")).unwrap();
    fs::write(ws.path().join("src/lib.rs"), "pub struct SecretDomainType;\n").unwrap();

    let state_parent = TempDir::new().expect("outside state tempdir");
    let state_dir = state_parent.path().join("anneal-state");

    let clean_draft = "## Summary\nSynthetic reproducer.\n```rust\nfn repro() {}\n```\n";

    // 1. `check --input -` succeeds on clean draft.
    let mut check_child = Command::new(BIN)
        .args([
            "report-upstream",
            "check",
            "--mode",
            "synthetic",
            "--workspace",
            ws.path().to_str().unwrap(),
            "--input",
            "-",
            "--json",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn check");
    check_child.stdin.take().unwrap().write_all(clean_draft.as_bytes()).unwrap();
    let check_out = check_child.wait_with_output().unwrap();
    assert!(
        check_out.status.success(),
        "check failed: {}",
        String::from_utf8_lossy(&check_out.stdout)
    );
    let check_json: Value = serde_json::from_slice(&check_out.stdout).unwrap();
    assert_eq!(check_json["ok"], true);
    let sha = check_json["canonical_sha256"].as_str().unwrap().to_owned();

    // 2. `stage --input - --fingerprint ...` writes 0600 file outside git.
    let mut stage_child = Command::new(BIN)
        .args([
            "report-upstream",
            "stage",
            "--input",
            "-",
            "--mode",
            "synthetic",
            "--workspace",
            ws.path().to_str().unwrap(),
            "--signal",
            "demo-signal",
            "--fingerprint",
            "capture:unsupported:demo",
            "--state-dir",
            state_dir.to_str().unwrap(),
            "--json",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn stage");
    stage_child.stdin.take().unwrap().write_all(clean_draft.as_bytes()).unwrap();
    let stage_out = stage_child.wait_with_output().unwrap();
    assert!(
        stage_out.status.success(),
        "stage failed: {}",
        String::from_utf8_lossy(&stage_out.stdout)
    );
    let stage_json: Value = serde_json::from_slice(&stage_out.stdout).unwrap();
    assert_eq!(stage_json["ok"], true);
    assert_eq!(stage_json["staged"], true);
    assert_eq!(stage_json["duplicate"], false);
    assert_eq!(stage_json["canonical_sha256"], sha);
    let draft_path = stage_json["draft_path"].as_str().unwrap().to_owned();

    // 2b. Repeat `stage` with same fingerprint deduplicates cleanly.
    let mut dup_child = Command::new(BIN)
        .args([
            "report-upstream",
            "stage",
            "--input",
            "-",
            "--mode",
            "synthetic",
            "--workspace",
            ws.path().to_str().unwrap(),
            "--signal",
            "demo-signal",
            "--fingerprint",
            "capture:unsupported:demo",
            "--state-dir",
            state_dir.to_str().unwrap(),
            "--json",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn duplicate stage");
    dup_child.stdin.take().unwrap().write_all(clean_draft.as_bytes()).unwrap();
    let dup_out = dup_child.wait_with_output().unwrap();
    assert!(dup_out.status.success());
    let dup_json: Value = serde_json::from_slice(&dup_out.stdout).unwrap();
    assert_eq!(dup_json["ok"], true);
    assert_eq!(dup_json["staged"], false);
    assert_eq!(dup_json["duplicate"], true);

    // 3. `handoff --kind issue` verifies SHA-256 and emits Tier-1b URL.
    let handoff_out = Command::new(BIN)
        .args([
            "report-upstream",
            "handoff",
            "--kind",
            "issue",
            "--draft",
            &draft_path,
            "--template",
            "anneal_usability_and_perf.yml",
            "--labels",
            "agent-report,agent-report:usability-perf",
            "--title",
            "[agent-report][cli_unmapped_diagnostic] Synthetic issue title",
            "--mode",
            "synthetic",
            "--workspace",
            ws.path().to_str().unwrap(),
            "--expected-sha256",
            &sha,
            "--json",
        ])
        .output()
        .expect("run handoff");
    assert!(
        handoff_out.status.success(),
        "handoff failed: {}",
        String::from_utf8_lossy(&handoff_out.stdout)
    );
    let handoff_json: Value = serde_json::from_slice(&handoff_out.stdout).unwrap();
    assert_eq!(handoff_json["ok"], true);
    assert_eq!(handoff_json["kind"], "issue");
    assert_eq!(handoff_json["tier"], "1b");
    assert!(handoff_json["url"].as_str().unwrap().starts_with(
        "https://github.com/google/anneal/issues/new?template=anneal_usability_and_perf.yml&labels="
    ));

    // 3b. `handoff --kind discussion --category agent-reports` Tier 1b and
    //     Tier 1a overflow.
    let disc_out = Command::new(BIN)
        .args([
            "report-upstream",
            "handoff",
            "--kind",
            "discussion",
            "--draft",
            &draft_path,
            "--category",
            "agent-reports",
            "--title",
            "[agent-report][theory_lemma_candidate] Synthetic discussion title",
            "--mode",
            "synthetic",
            "--workspace",
            ws.path().to_str().unwrap(),
            "--expected-sha256",
            &sha,
            "--json",
        ])
        .output()
        .expect("run discussion handoff");
    assert!(
        disc_out.status.success(),
        "discussion handoff failed: {}",
        String::from_utf8_lossy(&disc_out.stdout)
    );
    let disc_json: Value = serde_json::from_slice(&disc_out.stdout).unwrap();
    assert_eq!(disc_json["ok"], true);
    assert_eq!(disc_json["kind"], "discussion");
    assert_eq!(disc_json["tier"], "1b");
    assert!(disc_json["url"].as_str().unwrap().starts_with(
        "https://github.com/google/anneal/discussions/new?category=agent-reports&title="
    ));

    let large_body = "Synthetic reproducer line with spaces & symbols (a + b = c).\n".repeat(120);
    let large_draft_path = state_parent.path().join("large_draft.md");
    fs::write(&large_draft_path, &large_body).unwrap();
    let disc_overflow = Command::new(BIN)
        .args([
            "report-upstream",
            "handoff",
            "--kind",
            "discussion",
            "--draft",
            large_draft_path.to_str().unwrap(),
            "--category",
            "agent-reports",
            "--title",
            "[agent-report][theory_lemma_candidate] Overflow discussion",
            "--mode",
            "synthetic",
            "--workspace",
            ws.path().to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run discussion overflow handoff");
    assert!(disc_overflow.status.success());
    let disc_ov_json: Value = serde_json::from_slice(&disc_overflow.stdout).unwrap();
    assert_eq!(disc_ov_json["ok"], true);
    assert_eq!(disc_ov_json["kind"], "discussion");
    assert_eq!(disc_ov_json["tier"], "1a");
    assert_eq!(disc_ov_json["fallback_reason"], "url_exceeds_7500_bytes");
    assert_eq!(
        disc_ov_json["url"],
        "https://github.com/google/anneal/discussions/new?category=agent-reports"
    );

    // 4. `check` exits non-zero on workspace symbol leak.
    let leaky = "Found bug in SecretDomainType\n";
    let mut bad_child = Command::new(BIN)
        .args([
            "report-upstream",
            "check",
            "--mode",
            "synthetic",
            "--workspace",
            ws.path().to_str().unwrap(),
            "--input",
            "-",
            "--json",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn leaky check");
    bad_child.stdin.take().unwrap().write_all(leaky.as_bytes()).unwrap();
    let bad_out = bad_child.wait_with_output().unwrap();
    assert!(!bad_out.status.success(), "leaky check must exit non-zero");
    let bad_json: Value = serde_json::from_slice(&bad_out.stdout).unwrap();
    assert_eq!(bad_json["ok"], false);
}
