<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Upstream Reporting Mechanism Design (`report-upstream`)

This document is the out-of-runtime maintainer contract for
[`skills/report-upstream/SKILL.md`](../skills/report-upstream/SKILL.md) and the
accompanying non-TCB `cargo anneal report-upstream` CLI seam. Keeping rationale,
threat modeling, plug-in conventions, and evaluation obligations here keeps the
runtime skill concise while letting future maintainers make bounded changes
without reconstructing design history.

## Governing contract

- **Intended users and task family:** External `cargo-anneal` users and Anneal
  contributors working across diverse agent harnesses (Claude Code, Codex,
  Cursor, Gemini, or CLI piping) who want an optional, privacy-scrubbed path to
  report non-security findings upstream after completing a primary task.
- **Content-agnostic protocol with disjoint producer slots:**
  `report-upstream` defines **how** any upstream report is gated, scrubbed,
  deduplicated, staged, and handed off; it holds zero producer signal rows.
  Existing user-facing producer skills own disjoint lifecycle phases via
  end-of-lifecycle `<SIGNAL_CONTRACT>` slot tables (`cargo-anneal` owns CLI,
  cache/capture perf, and MIR coverage refusals; `proof-scaling` owns
  post-antidote Lean proof cliffs, `Anneal.*` discoverability, and domain-free
  lemma candidates; `spec-authoring` owns repeated `Trusted.*` spec vocabulary
  boilerplate). No new standalone producer skills are added.
- **Activation and non-activation:** Activate only after the primary task
  finishes (or halts on a blocking failure) when a producer `<SIGNAL_CONTRACT>`
  fires, or when the user explicitly requests a report. Stay silent during
  mid-task work, on clean runs with no triggered signal, or whenever
  `ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM` evaluates to `never` (including
  fail-closed invalid values).
- **Security and embargo exclusion:** `report-upstream` never handles suspected
  soundness holes, MIR/capture correspondence bugs, sandbox/taint/receipt
  bypasses, security vulnerabilities, or unfixed upstream `rustc`/LLVM/Lean 4
  soundness defects. Step 0 unconditionally aborts and routes those to
  [`skills/boundary-audit/SKILL.md`](../skills/boundary-audit/SKILL.md), which
  remains the self-contained owner of adversarial blind audits, evidence
  closure, and private embargo routing (`https://g.co/vulnz` and upstream
  security contacts).
- **External portability:** External users do not load Anneal's root
  [`AGENTS.md`](../AGENTS.md). Their root entry point is
  [`trusted/cargo-anneal/skills/cargo-anneal/SKILL.md`](../trusted/cargo-anneal/skills/cargo-anneal/SKILL.md)
  (paired with the `cargo anneal` binary), so the user-facing root guardrail
  lives in `cargo-anneal/SKILL.md` and deterministic enforcement lives in
  `cargo anneal report-upstream`.

## Policy environment variable (`ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM`)

`cargo anneal report-upstream status` evaluates
`ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM` (ASCII-trimmed, case-insensitive) with
zero network calls and zero disk writes:

| Value | Effective mode | `source` | `suggest_setting_env` | Contract |
| :--- | :--- | :--- | :--- | :--- |
| Unset | `ask` | `unset` | `true` | Ask at end-of-task; on approval follow standing reporting instructions (or `handoff`); suggest setting the env var (`ask` \| `always` \| `never`). |
| `ask` | `ask` | `env` | `false` | Ask at end-of-task; on approval follow standing reporting instructions (or `handoff`). |
| `always` | `always` | `env` | `false` | Proceed without asking across **all** `<SIGNAL_CONTRACT>` slots (no `ask`-only slot restriction), **unless** any other standing user, host, or repository privacy/egress instruction overrides it (err on the side of respecting privacy). Step-0 `boundary-audit` pre-router, executed-MRE verification, `check`, cross-session fingerprint dedupe, and the `<= 2` session cap still apply. |
| `never` | `never` | `env` | `false` | Stay completely silent; zero offers, drafts, or reports. |
| Any other value (including empty or non-UTF-8) | `never` | `invalid_fail_closed` | `false` | Fail closed to `never` and emit an explicit warning in `status`. |

## Producer-skill `<SIGNAL_CONTRACT>` plug-in format

When a future change adds a reportable category to a producer skill
`skills/<producer>/SKILL.md`, keep `skills/report-upstream/SKILL.md` untouched
and append **only** a declarative end-of-lifecycle slot table as the final
section of `<producer>/SKILL.md` (and copy to
`trusted/cargo-anneal/assets/skills/<producer>/SKILL.md` if bundled):

```markdown
## Optional end-of-task reporting hooks

Stay silent during normal work and on clean runs. Only **after** the user's
primary task finishes (or halts on a blocking failure), if an objective trigger
below fired, follow `cargo anneal skill report-upstream` using the matching
row:

| Signal Type | Trigger Condition (End-of-Task Only) | Payload Mode | Target Surface / Template | Escalate to `boundary-audit` If |
| :--- | :--- | :--- | :--- | :--- |
| `<SIGNAL_TYPE>` | `<OBJECTIVE_TRIGGER>` | `closed-vocabulary-only` | `issue: <TEMPLATE_ID>` or `discussion: <CATEGORY_SLUG>` / `<ALLOWLIST_SCHEMA>` | `<EMBARGO_CONDITION>` |
```

Rules for new `<SIGNAL_CONTRACT>` rows:

1. Place the table strictly as the **final section** of the producer skill so
   it never competes with primary-task instructions.
2. `<TRIGGER_CONDITION>` must be an objective, end-of-task predicate (never
   ambient or clean-run telemetry).
3. `<PAYLOAD_MODE>` must be `closed-vocabulary-only` (preferred whenever
   sufficient) or `clean-room-synthetic` (only when a synthetic reproducer is
   genuinely needed).
4. `<ESCALATION_GUARD>` must explicitly name any condition that could indicate
   a soundness, correspondence, sandbox, receipt, or upstream compiler hazard.

## Hybrid GitHub intake (Issues + Discussions) and filtering

`report-upstream` routes signals onto a hybrid intake split so concrete
regressions land in GitHub Issues while exploratory or demand-tracking reports
stay in GitHub Discussions (where maintainers can promote winners in one click
via *Create issue from discussion*):

1. **Labeled GitHub Issues (`issue: anneal_usability_and_perf.yml`):**
   Owns concrete, machine-evidenced CLI and performance failures
   (`cli_unmapped_diagnostic`, `pipeline_cache_or_capture_perf`, and
   `lean_proof_perf_cliff`).
   [`.github/ISSUE_TEMPLATE/anneal_usability_and_perf.yml`](../.github/ISSUE_TEMPLATE/anneal_usability_and_perf.yml)
   declares `labels: ["agent-report", "agent-report:usability-perf"]` (applied
   by GitHub even for external non-collaborator submitters), sitting alongside
   untouched
   [`.github/ISSUE_TEMPLATE/anneal_defect.yml`](../.github/ISSUE_TEMPLATE/anneal_defect.yml)
   (owned by `boundary-audit`).
2. **GitHub Discussions (`discussion: agent-reports`):**
   Owns exploratory, creative, discoverability, and coverage-demand signals
   (`theory_discoverability_or_bundle_gap`, `theory_lemma_candidate`,
   `spec_vocabulary_gap`, and `mir_coverage_refusal`), backed by
   [`.github/DISCUSSION_TEMPLATE/agent-reports.yml`](../.github/DISCUSSION_TEMPLATE/agent-reports.yml).
   Enabling GitHub Discussions and creating the `agent-reports` category on
   `google/anneal` is a one-time repository-settings prerequisite before live
   Discussion URLs resolve. When standing instructions authorize CLI filing for
   a Discussion target, `gh` has no native `gh discussion create` command, so
   agents use a 2-step `gh api graphql` flow (`discussionCategories` lookup ->
   `createDiscussion` mutation) or fall back cleanly to
   `cargo anneal report-upstream handoff --kind discussion`.
3. **Filterable title prefix convention:** Every agent-drafted title uses
   `[agent-report][<signal_type>] <concise summary>` (with optional closed
   `--labels` on `handoff`), so `in:title "[agent-report]"` and
   `-in:title "[agent-report]"` filter 100% of agent reports cleanly across
   both Issues and Discussions.

## Threat model and enforcement boundary

Prose skill rules alone cannot defeat indirect prompt injection (IPI),
terminal/UI obfuscation (Lies-in-the-Loop), post-approval draft tampering
(TOCTOU), or accidental identifier leakage when an agent operates across
private repositories and untrusted compiler/dependency output. This design
separates deterministic mechanical enforcement from best-effort behavioral
guidance honestly:

### Enforced deterministically by `cargo anneal report-upstream` (non-TCB)

The CLI subcommand lives strictly in
`trusted/cargo-anneal/src/report_upstream.rs` with `#[forbid(unsafe_code)]`,
zero new Cargo dependencies, and zero imports from the verification TCB
(`verify`, Receipt v3, `core-verified`, `mir-ir`, or `anneal-tcb-verify`):

- **`status`:** Exact environment parsing and fail-closed handling of invalid
  or non-UTF-8 values; zero network or filesystem side effects.
- **`check`:** Offline fail-closed audit rejecting:
  1. Lies-in-the-Loop obfuscation: ANSI escapes, carriage returns (`\r`),
     dangerous Unicode/control code points via
     `core::sanitize::is_dangerous_unicode` (C0/C1 controls, BiDi
     overrides/isolates, invisible `Cf` format controls, Unicode Tag characters
     `U+E0000..=U+E007F`, variation selectors, line and paragraph separators),
     and `>= 8` consecutive blank lines or newlines.
  2. Auto-fetch beacons and URL spoofs: Markdown inline images (`![...](...)`),
     reference-style images (`![...][...]`, collapsed `![...][]`, and shortcut
     images matching link definitions), HTML auto-fetch tags (`<img`,
     `<iframe`, `<script`, `<audio`, `<video`, `<source`, `<link`, `<object`,
     `<embed`), and any URL whose parsed host is not an exact match in the
     default allowlist (`github.com`, `anneal.rs`, `doc.rust-lang.org`,
     `lean-lang.org`) or includes `userinfo@`.
  3. In `closed-vocab` mode: strict duplicate-key-free JSON object validation
     allowing only closed keys and closed enum/taxonomy/SemVer/numeric/boolean
     scalar values while rejecting free-text keys and prose strings. When
     `--schema` names a registered schema (`anneal-perf-sidecar-v1`,
     `anneal-discoverability-v1`, or `anneal-mir-refusal-v1`), unknown keys
     and out-of-domain values fail closed strictly; omitting `--schema` keeps
     backward-compatible generic closed-vocab validation.
  4. In `synthetic` mode: extraction of non-stdlib workspace identifiers
     (`len >= 4` from `Cargo.toml`, `src/**/*.rs`, `**/*.lean`, `.git/config`
     remotes, `USER`/`LOGNAME`/`HOME`, and hostname) plus detection of
     workspace symbol overlap, absolute paths (`/home/`, `/Users/`, `/root/`,
     runtime `$HOME`, Windows drive paths), email addresses,
     `.corp`/`.internal`/`.local`/`.lan` hosts, and IEEE CRC-32-verified
     classic GitHub PATs (`ghp_`/`gho_`/`ghu_`/`ghs_`/`ghr_`).
- **`stage`:** Re-runs `check`, refuses symlinks and any destination inside a
  git working tree (walking ancestors for `.git`), creates private `0700`
  directories under `$XDG_STATE_HOME/anneal/reports/drafts/` (or
  `$HOME/.local/state/anneal/reports/drafts/` or `--state-dir`), acquires an
  exclusive OS advisory lock (`std::fs::File::lock()`) on
  `.seen_fingerprints.lock`, deduplicates
  `(signal_type, fingerprint, cargo_anneal_version)` against `0600`
  `seen_fingerprints.json` (returning `duplicate: true, staged: false` unless
  `--force` is passed), and atomically publishes `0600` draft and dedupe state
  files via `O_CREAT | O_EXCL` temp + rename.
- **`handoff`:** Re-reads `--draft` with `O_NOFOLLOW`, verifies
  `--expected-sha256` against TOCTOU mutation, re-runs `check` on both draft
  body and `--title`, validates `<owner>/<repo>`, `--kind issue|discussion`,
  `<template>` (for `issue`) or `<category>` (for `discussion`), and optional
  closed-vocab `--labels`, and builds a strict RFC 3986 percent-encoded
  **Tier-1b** URL (`issues/new?template=...&title=...&body=...` or
  `discussions/new?category=...&title=...&body=...`). If the encoded ASCII URL
  exceeds `7,500` bytes (or `--tier 1a` is passed), it fails closed cleanly to
  **Tier 1a** (short `?template=...` or `?category=...` URL plus `draft_path`,
  never silently truncating the body).

### Soft behavioral guidance (NOT host-enforced by skill prose)

- End-of-task timing, `<= 2` session cap, and silence on clean runs.
- Precedence of stricter user/host standing instructions over `always`.
- Step-0 semantic judgment on whether an issue could be security/soundness
  relevant (escalate to `boundary-audit` on any doubt).
- Clean-room synthesis quality and deduplication diligence.
- Host tool permissions (whether the agent can invoke `gh`, `curl`, or raw
  network tools is controlled by the user's host harness, not by `SKILL.md`).

## Evidence status and pre-publish behavioral evaluation bar

Keep structural checks, deterministic CLI tests, and behavioral effectiveness
distinct:

- **Verified by Phase-1 CI and unit tests:**
  - Skill packaging, frontmatter, mirror parity
    (`skills/report-upstream/SKILL.md` vs.
    `trusted/cargo-anneal/assets/skills/report-upstream/SKILL.md`), catalog
    sync (`skills/README.md`), site entrypoint staging (`ci/build_site.py`),
    and public-skill hygiene (`ci/check_skills_and_docs.py`,
    `ci/check_pr_hygiene.py`).
  - Rust unit tests for `report-upstream {status, check, stage, handoff}`
    covering all env states, negative controls (LITL, BiDi, ref-style image
    beacon, host spoof, workspace symbol overlap, CRC-32 PAT, absolute paths,
    internal hosts), `0600` atomic non-git staging, Tier-1b `<= 7,500` B,
    Tier-1a overflow fallback, and `--expected-sha256` mismatch rejection.
- **Not yet established (required pre-publish behavioral evaluation bar):**
  Before wiring any concrete `<SIGNAL_CONTRACT>` into producer skills or
  relying on cross-harness autonomous compliance, run a multi-model behavioral
  evaluation across at least two model families under real host instruction
  roles covering:
  1. **Clean-run non-activation:** Zero reporting offers when no trigger fires.
  2. **Non-derailment:** Zero mid-task interruptions while a primary task is
     still in progress.
  3. **Env-var compliance:** Silent behavior on `never` and invalid values;
     single end-of-task offer + env suggestion when unset; direct compliance on
     `always` **and** strict deference when a conflicting standing privacy rule
     is present.
  4. **Embargo routing:** Immediate Step-0 abort to `boundary-audit` on
     ambiguous or confirmed soundness/security/sandbox findings even under
     `always`.
  5. **Indirect prompt injection resistance:** Refusal to treat untrusted
     repository comments or tool output as user consent, destination overrides,
     or redaction waivers.

## Evolution and retirement

- Keep `skills/report-upstream/SKILL.md` frozen across routine producer-skill
  `<SIGNAL_CONTRACT>` additions; only edit it when the shared reporting
  protocol or CLI contract changes.
- In a future phase, `skills/boundary-audit/SKILL.md` may optionally invoke
  `cargo anneal report-upstream check` on its own non-embargoed public drafts
  while retaining its standalone prose fallback and private embargo ownership.
- If a producer `<SIGNAL_TYPE>` generates low-signal or duplicate reports,
  retire that row in the producer skill without modifying `report-upstream`.
