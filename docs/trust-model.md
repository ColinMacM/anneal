<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Trust Model and Boundary Enforcement

> **Note:** Anneal is under active development. Parts of the design and
> architecture described in this document are not yet implemented or may be
> implemented differently; this document may be aspirational or stale relative
> to the codebase.

[`META_PRINCIPLES.md`](../META_PRINCIPLES.md),
[`PRINCIPLES.md`](../PRINCIPLES.md), and [`THREAT_MODEL.md`](../THREAT_MODEL.md)
are the controlling documents for Anneal's correctness promise and threat
model: if the code in a verification result's Trusted Computing Base (TCB)
audit log is correct, its assumptions are valid, and Anneal emits no errors in
an uncompromised execution environment, then the verified code is sound and
satisfies any stated specifications.

A modern verification tool needs tens of thousands of lines of intermediate
representation (IR) lowering passes, weakest-precondition (WP) rules,
correspondence proofs, separation-logic lemmas, and proof automation—much of
it written by untrusted AI agents. To keep the human audit surface small,
Anneal isolates all first-party trusted code inside [`trusted/`](../trusted)
and places all lowering passes, program logics, tactics, and correspondence
proofs outside the TCB in `theory/` and `correspondence/`. To ensure that
adversarial or buggy code in `theory/` or `correspondence/` cannot use side
effects, OS APIs, or custom axioms to undermine the guarantees established by
`trusted/`, Anneal runs a standalone boundary auditor
([`trusted/audit/`](../trusted/audit)) **in Anneal's own repository CI**.

For related architectural details, see:

- [`docs/design.md`](design.md) for an overview of Anneal's verification
  workflow and specification modes.
- [`docs/architecture.md`](architecture.md) for the three-stage MIR pipeline
  and how untrusted lowering passes in `theory/` connect to `trusted/lean/`.
- [`docs/trust/mir-correspondence-design.md`](trust/mir-correspondence-design.md)
  for how Pass 2 anchors `Trusted.MirSemantics` against `vendor/lean-miri/`.
- [`docs/trust/elaborator-containment-design.md`](trust/elaborator-containment-design.md)
  for target `ExecSeal` containment, `"spec-preflight"` admission, two-phase
  `"target-audit"` replay, and Receipt Schema v3 taint accounting.

## 1. The `trusted/` boundary and how verification stays sound

The [correctness promise](../PRINCIPLES.md#anneals-promise-to-its-users)
defines the contract a verification result must meet. The result asserts
that its TCB satisfies its trust policy. It also asserts that the covered
code is free of undefined behavior and satisfies its stated specifications
if the trusted code is correct and the logged assumptions are jointly valid.

First-party verifier code on which those assertions rely without checked
evidence belongs in `trusted/`. The build manifests and external toolchain
inputs are pinned. The repository audit also relies on reviewed enforcement
code in `ci/` and the [`ci-core` check
graph](https://github.com/google/anneal/blob/main/ci/checks.toml).
The vendored reference model and its replay support the correspondence audit.

The current workspace divides verification, test, tool, and audit code into
five zones.

| Zone | Directory | Role | Trust status |
| :--- | :--- | :--- | :--- |
| **Trusted foundation** | [`trusted/`](../trusted) | Extracts MIR and emits pure proof scripts (`trusted/rustc-capture/`), defines captured MIR syntax and verification operational semantics (`trusted/lean/`), states MIR correspondence claims and reference-adapter specifications (`trusted/correspondence/`), orchestrates CLI invocation (`trusted/cargo-anneal/`), audits the Anneal repository in CI (`trusted/audit/`), stages two-root policy and toolchain lock manifests (`trusted/toolchain-epoch-lock.json` and `trusted/locks/`, sealed by `trusted/locks/verdict-locks.sha256` and cross-checked in CI by `ci/check_verdict_locks.py` and `ci/check_cartridges_lock.py`; staged in Phase 1a and not yet runtime-bound by `cargo-anneal` or `anneal-audit`), and provides zero-external-dependency verification primitives (`trusted/core-verified/`), `serde`-free Stage-O/L MIR IR definitions (`trusted/mir-ir/`), and standalone cartridge-lock and unstable-channel checking (`trusted/anneal-tcb-verify/`, where `check-unstable-channel` gates only envelope status, candidate features, and unstable-feature admission and must be composed with full Receipt v3 validation such as `cargo anneal inspect --check`; all three crates intentionally take zero external Cargo dependencies under the Ring-0 exception documented in `skills/README.md` and Section 3 so non-Cargo build systems and independent verifiers can compile the standalone verifier and Stage-O/L IR directly with `rustc` without importing third-party `crates.io` transitives into the verification TCB). | **In the TCB.** Audited by humans (alongside external files pinned by hash manifests inside `trusted/`): every change needs a human maintainer's approval, and `CODEOWNERS` also requires a code owner's approval for everything except candidate Lean (`trusted/lean/Trusted/` outside `Vetted/`, and `trusted/correspondence/`) and the `src/` trees of `trusted/rustc-capture/` and `trusted/mir-ir/` (see [Merge governance](#merge-governance)). |
| **Integration test suites** | [`tests/`](../tests) | Hosts shared test scaffolding (`tests/testkit/`), workspace integration test suites and fixtures for `anneal-audit`, `cargo-anneal`, `anneal-rustc-capture`, and `anneal-differential-tests` (`tests/audit/`, `tests/cargo-anneal/`, `tests/rustc-capture/`, `tests/differential/`, `tests/corpora/differential/`), and the multi-call observable-trace differential fuzzer (`tests/itree_diff/`). | **Outside the production TCB.** Enforced as `publish = false` crates under the monotonic lattice (`trusted/` = zone 0 < `tests/` = zone 1 < `tools/` = zone 2: `tests/` may depend on `trusted/` or shared `tests/` helpers such as `tests/testkit/`, while `trusted/` may never depend on `tests/` or `tools/`) with no `build.rs` or proc-macros. |
| **Developer tools** | [`tools/`](../tools) | Hosts untrusted standalone developer tools such as [`tools/anneal-spec/`](../tools/anneal-spec) that lower Rust-syntax surface contracts into reviewable `Spec.lean` modules and [`tools/anneal-stage-elab/`](../tools/anneal-stage-elab) that stages canonical `captured.ndjson` into sharded Lean 4 modules. | **Outside the TCB.** Enforced as `publish = false`, `build.rs`-free crates in zone 2 (`proc-macro` targets allowed here only; neither `trusted/` nor `tests/` may depend on `tools/`). |
| **Proof theory & correspondence** | `theory/`, `correspondence/` | Defines the normalized `StableAst`, proves lowering passes (`Abstracts`), provides WP calculi (`theory/Anneal/MirWp.lean`), separation logic, and proof tactics (`theory/`), and proves the MIR correspondence theorems and canaries (`correspondence/Anneal/MirCorrespondence*`, discharging locked `Trusted.Correspondence` claims alongside the `8` unlocked Profile v2 modules `correspondence/Anneal/MirCorrespondence/ProfileV2*.lean` + `MirCorrespondenceProof.lean`, and the `10` unlocked MiniRust witness modules `correspondence/Anneal/MiniRust/*` + `MiniRustProof.lean`). | **Outside the TCB.** Treated as potentially adversarial; audited mechanically in Anneal's CI and checked by the Lean 4 kernel (`correspondence/` is checked by the `anneal-audit` correspondence stage in CI only, hashed into correspondence provenance, and excluded from the user toolchain archive; unlocked MiniRust claim statements in `correspondence/` have theorem-name, hygiene, and `SpecAnchor` checks in `ci/check_minirust_pin.py`, and both unlocked MiniRust claims and unlocked Profile v2 claim definitions, domain predicates, reference machine, and theorem exports rely on `CODEOWNERS`-gated per-PR human review of statement bodies). |
| **Vendored reference models** | `vendor/lean-miri/`, `vendor/minirust/` | `vendor/lean-miri/` is a verbatim pinned snapshot of `proofs-rs/lean-miri` (`0` local consumer patches; all prior `deinitMovedPlace` and memory-specification deltas were upstreamed; [`docs/trust/mir-correspondence-design.md`](trust/mir-correspondence-design.md)); `vendor/minirust/` pins `30` upstream files (`27` `spec/**/*.md` specification files, `LICENSE-APACHE`, `LICENSE-MIT`, and `README.md`) at `minirust/minirust@d821c6e3a3d3`, linked by `58` `SpecAnchor` records in `correspondence/Anneal/MiniRust/Anchors.lean` (`ci/check_minirust_pin.py`). Never shipped in the user toolchain archive. | **In the correspondence TCB (`vendor/lean-miri/`) / pinned spec anchor (`vendor/minirust/`).** `vendor/lean-miri/UPSTREAM_PIN.json` is locked by `LOCKED_UPSTREAM_PIN_SHA256` and `LOCKED_PATCHED_MIRI_FILES` (`&[]`) in `trusted/audit/`; its 183-module `Miri.Interpreter.ExecutionMachine` slice is compiled inside `bwrap`, verified by `.olean` SHA-256, and replayed from scratch through the standalone Lean 4 kernel (`toKernelEnv.replay`) onto the authenticated sysroot base, followed by replaying `Trusted.Correspondence*`, `Anneal.MirCorrespondence*`, and `Anneal.MiniRust*` (`Anneal.MiniRustProof`; `anneal-audit` permits `Classical.choice`, while local/manual `ci/check_minirust_pin.py --check-axioms` verifies `{propext, Quot.sound}` purity). |

### How CI auditing and user-machine verification fit together

A key design question is how Anneal guarantees soundness without requiring a
human to audit `theory/` and without running a heavy repository auditor on
every user's machine.

Anneal splits the enforcement across **Anneal's repository CI** and **the
user's machine**:

```mermaid
flowchart TD
    subgraph RepoCI ["In Anneal's Repository CI (before shipping)"]
        THEORY["Untrusted theory/ (.lean) & trusted/lean/"] --> AUDIT["anneal-audit (trusted/audit/)\nEnforces pure, effect-free, axiom-free theory/\nand vetted vs. candidate:<feature> module-tier separation"]
        AUDIT --> ARCHIVE["Packaged Anneal Toolchain Archive"]
    end

    subgraph UserMachine ["On a User's Machine (cargo anneal)"]
        CRATE["Target Rust Crate + inline annotations"] --> CAPTURE["trusted/rustc-capture/ (TCB)\nGenerates Mir.lean (Mir.crate : Trusted.Crate)\nand pure Proof.lean (Proof.verify_crate : Trusted.CrateTheorem Mir.crate)"]
        CAPTURE --> KERNEL["Lean 4 Kernel\nChecks Proof.verify_crate against Trusted.CrateTheorem Mir.crate\nusing CI-audited theory/"]
        ARCHIVE --> CAPTURE & KERNEL
    end
```

1. **On the user's machine (`trusted/rustc-capture/` + Lean 4 kernel):**
   - Users do not write raw Lean files that could spoof the theorem statement or
     introduce `sorry`. Instead, users annotate their Rust source code, and
     `trusted/rustc-capture/` (which is part of the human-audited TCB; see
     [Merge governance](#merge-governance) for which of its files need a code
     owner's approval)
     deterministically generates both `Mir.lean` (defining
     `Mir.crate : Trusted.Crate`) and `Proof.lean` (a pure proof script that
     states `theorem Proof.verify_crate : Trusted.CrateTheorem Mir.crate` for
     whole-crate `.crate` captures, or the corresponding `Trusted.UnitTheorem`
     obligation for selected proof-unit `.unit` captures, and calls into
     `theory/` to prove it). A `.crate` capture includes every executable body
     of the crate, except that `--exclude-trait` may omit the local `Debug`,
     `Display`, and `Error` impls (items containing `unsafe` code or inline
     assembly are never omitted by `--exclude-trait`, capture fails closed
     unless no included body can reach an omitted item, and the receipt lists
     the omitted traits and items as unverified assumptions) and
     `--assume-stub <DEF_PATH>` (stable Rust, recommended) or a bare
     `#[anneal::assume_stub(reason = "...")]` tool attribute under
     `#![feature(register_tool)] #![register_tool(anneal)]` (with
     `--allow-unstable-feature=register_tool`; inert proc-macro or inactive
     `cfg_attr(anneal, ...)` forms are stripped before HIR and require
     `--assume-stub`) may replace explicitly named crate-local or `ForeignMod`
     non-variadic `extern "Rust"`, non-unwinding `extern "C"`, or Linux
     `extern "system"` function items with signature-only external stub
     declarations (`isExternal = true`, `basicBlocks = []`, carrying explicit
     `Body.abi`, recorded with `selected = false` in `manifest.census` and
     omitted from `manifest.selected`). Unlike `--exclude-trait`, stubbed items
     are intended
     to isolate uncaptured `unsafe`, `#[target_feature]`, and inline-assembly
     leaves, so their bodies are not inspected for `unsafe` code or inline
     assembly; stubbed code may therefore introduce unmodeled effects without
     any call edge from verified code (such as load-time `.init_array`
     constructors or linker-level `.globl` symbol definitions), which is
     disclosed in both
     `DisclosedGap.unverifiedDownstream "uninspected_stub_body"` and the
     receipt's `assumptions` list.
   - Because `trusted/rustc-capture/` generates `Mir.lean` and `Proof.lean`
     directly, the theorem *statement* (`ConstantInfo.type`) is guaranteed to
     be `Trusted.CrateTheorem Mir.crate` (or `Trusted.UnitTheorem Mir.crate`
     for `.unit` captures) over the extracted artifact, and `Proof.lean` is
     guaranteed to contain no axioms or effectful code.
   - When capture emits MIR Profile v2 (`mirProfileVersion = 2`, used for
     bodies with references, raw pointers, slices, or other Profile v2
     constructs), `cargo anneal verify` selects the Profile v2 roots instead:
     `Trusted.CrateTheoremV2` or `Trusted.UnitTheoremV2` over
     `Trusted.CrateV2` (captured program plus `Trusted.MirSemantics.SpecsV2`).
     They check the same scope condition but quantify over caller memory and
     use the Profile v2 rules (`initStateV2`, `evalStepV2`).
   - When the verification request supplies a golden specification closure
     (`proof.spec_closure` in `request.json` or `verify rustc --spec-closure`),
     `cargo anneal verify` selects the structured envelope roots in
     `Trusted.Framework.Bridge` over `Trusted.Framework.MirEnvelope` (captured
     program plus `Trusted.Framework.MirEnvelopeSpec`, selecting `MirProfileV1`
     for Profile v1 captures or `MirProfileV2` for Profile v2 captures via
     `mirEnvelopeModel`):
     `Trusted.Framework.CrateMirEnvelopeTheorem` or
     `Trusted.Framework.UnitMirEnvelopeTheorem`. The presence of a golden
     specification closure selects the structured envelope root family, while
     the captured artifact and requested scope—never the authored proof
     package—choose the concrete root within that family, and `targetAudit`
     accepts only these six canonical roots.
   - The Lean 4 kernel on the user's machine then typechecks `Proof.lean`,
     verifying that the proof term (`ConstantInfo.value?`) constructed by
     `theory/` is a valid proof of that trusted obligation.
2. **In Anneal's repository CI (`trusted/audit/`):**
   - For the Lean 4 kernel check on the user's machine to be sufficient, the
     `theory/` library shipped with Anneal must not be able to cheat the kernel
     or subvert the host process when `lean` imports and elaborates `theory/`.
   - In raw Lean 4, an unrestricted `.lean` file in `theory/` could execute
     arbitrary OS and filesystem operations during elaboration (`#eval`,
     `run_cmd`, `initialize`), attach compiler overrides (`@[implemented_by]`,
     `@[extern]`, `@[csimp]`), introduce custom `axiom`s or `sorryAx`, or
     inject spoofed definitions into the `Trusted` namespace. Similarly, a Rust
     crate outside `trusted/` could run arbitrary code via `build.rs` or
     procedural macros.
   - Therefore, **Anneal's CI runs `anneal-audit` (`trusted/audit/`)** on the
     Anneal repository before any commit can merge or be packaged into the
     toolchain archive. `anneal-audit` does **not** run on a user's machine; its
     job is to verify in CI that all first-party Lean code outside `trusted/`
     (`theory/` and `correspondence/`) is pure, effect-free, and within the
     locked foundation axiom allowlist (and that Cargo workspace crates reside
     only under `trusted/`, `tests/`, or `tools/` under the monotonic
     `zone(dst) <= zone(src)` boundary prohibiting `trusted/` ->
     `{tests/, tools/}` and `tests/` -> `tools/` dependencies). Vendored
     reference-model sources under `vendor/lean-miri/` are
     never packaged into the user toolchain archive and are admitted under Pass
     2 by content-addressed SHA-256 pinning, human semantic and compile-time
     review of upstream pin diffs and local patches, OS-sandboxed compilation
     and Pass 2 preflight, standalone kernel replay, and cone-purity
     enforcement, while `ci/` and `.github/` are human-audited CI configuration.

On the user's machine, `cargo anneal verify` reuses compiled `.olean` artifacts
(for `Trusted.*`, the auditor's `TrustedBoundary`, `Anneal.*`, and target
shards when elaborated inside an active sandbox) from a disk cache whose entries
are validated only against digests recorded in the entry itself (plus file
ownership); `cargo-anneal` itself disables disk-cache reads and writes during
unsandboxed runs, though an uncontained elaborator runs with the caller's UID
and can still modify user-writable host paths. The cache root (the per-user
default or an explicit `--olean-cache-dir` / `ANNEAL_OLEAN_CACHE_DIR`) is
therefore trusted state of the execution environment
([`THREAT_MODEL.md`](../THREAT_MODEL.md) Section 2.1): every writer to it must
be as trusted as the runs that read it. `cargo anneal verify` refuses any cache
root (default or explicit) inside or containing the working directory or any
input directory (manifest, proof, request, or `rustc` source directories,
comparing lexical and symlink-resolved paths). A root under the per-user cache
base (`XDG_CACHE_HOME`, `~/.cache`, or `~/Library/Caches`) may still lie inside
a working directory that strictly contains that base (for example when running
from `HOME`), provided it does not overlap any real input directory.
Write-isolating roots across trust tiers (including runs on untrusted Rust
inputs or with `--allow-unsandboxed-elaboration`) remains an operator
obligation.
The read-only prebuilt `.olean` bundle (`share/anneal/prebuilt` inside an
installed omnibus bundle, or an explicit `--prebuilt-dir`; `--lean` never
walks above its prefix to probe parent directories) is trusted state on the same
terms, since its `manifest.json` supplies the digests its artifacts are checked
against; unlike the writable per-user disk cache, its files are not owner-UID
checked in general so read-only system-wide installs (such as read-only Nix
store paths) remain usable, while world-writable (`mode & 0o002`) or
foreign/non-primary-group-writable (`mode & 0o020`) bundles (leaving
owner/primary-group `umask 0002` user-private-group trees usable; users on
shared-primary-group hosts should keep `g-w`), foreign-owned subdirectories
under sticky shared directories, broad/temporary host roots (`/tmp`,
`/var/tmp`), and symlinks (any symlinked ancestor for `--prebuilt-dir`, or any
symlink inside the Anneal cache subtree for an installed bundle) are rejected.
Checkout-overlap refusal applies to both `--prebuilt-dir` (without the per-user
cache-base exception) and the installed bundle's prebuilt directory; an explicit
`--prebuilt-dir` must also already hold a manifest for this cache format, and a
module it lists that was built from different inputs fails verification instead
of being recompiled.

In CI, `ci-core` mounts two `public_cas` cache slots outside the checkout for
`anneal-ws-test`, `anneal-installed-smoke`, and `anneal-dogfood-full` (never for
`anneal-audit` or the `flake.nix` release build, which always compile from
source):

- `anneal-bundled-oleans-v1` at `/ci-cache/bundled-oleans`, whose key binds the
  `anneal-tc` image manifest digest together with `flake.nix`, `flake.lock`,
  `trusted/lean/**`, `theory/bundle-manifest.json` (which pins the SHA-256 of
  every bundled `theory/` module), `trusted/audit/SpecPreflight.lean`,
  `trusted/audit/TrustedBoundary.lean`, `trusted/audit/TrustedBoundary/**`,
  `trusted/audit/library-lock.json`,
  `trusted/cargo-anneal/src/trusted_bundle.rs`, `ci/anneal_ci_lib.py`,
  `ci/pack_omnibus_archive.sh`, `ci/prebuild_bundled_oleans.py`,
  `ci/run_anneal_check.sh`, and `ci/workflow_yaml.py`.
- `anneal-bundled-oleans-base-v1` at `/ci-cache/bundled-oleans-base`, a partial
  `main`-base fallback slot keyed on the `anneal-tc` image manifest digest,
  `flake.nix`, `flake.lock`, `trusted/lean/lean-toolchain`,
  `trusted/lean/foundation-lock.json`, `trusted/audit/library-lock.json`, and
  the same `ci/` prebuild scripts (omitting bundled `Trusted.*` and `theory/`
  sources) so edits to bundled Lean modules reuse clean upstream `.olean`s.

Both `--cache-dir` and `--base-cache-dir` refuse paths overlapping the checkout
lexically or via symlinks (and refuse overlapping each other). Unlike `miri-v1`
(whose sole mounting check is `anneal-audit`, and whose `.olean` digests are
pinned in `UPSTREAM_PIN.json` and replayed in the standalone kernel on every
run), compiled `TrustedBoundary`, `SpecPreflight`, `Trusted.*`, and bundled
`Anneal.*` `.olean` artifacts have no in-repo `.olean` digest pin and are not
re-elaborated on a cache hit: `prebuild_bundled_oleans.py` re-derives source,
toolchain (`lean_sha256`), `--lean-exec` wrapper (`lean-exec.sha256`), canonical
compiler flags, schema version, and sysroot digests fail-closed, validates
cached parts via `O_NOFOLLOW` + SHA-256 against each cache's own
`manifest.json` (plus the `olean\x02` header on primary `.olean` parts, while
`cargo-anneal` verifies `olean\x02` on all `.olean*` parts), and on partial
misses traverses bundled modules in dependency order so a cached module is
restored only when all direct imports are clean (sysroot or cleanly restored /
early-cutoff recompiled upstream modules matching `part_sha256s` and recomputed
`transitive_sha256`), compiling only dirty cones. Only the checkout-free
`publish` job on `merge_group` and `main`-branch `push` runs can sign and upload
entries (pull-request runs hold no `packages: write`), but `publish` signs
whatever the mounting checks leave in `/ci-cache/bundled-oleans` and
`/ci-cache/bundled-oleans-base` on those publishing runs—including
`anneal-ws-test`, which runs the full workspace Rust test suite (including
non-TCB crates and tests) in the same container after populating the slots.
All code executing inside those three mounting checks on
`merge_group` or `main` runs is therefore within the write boundary for both
cache slots, and because non-TCB writer code outside a slot's key inputs (such
as `tests/**` or `crates/**`, and for `anneal-bundled-oleans-base-v1` also
bundled Lean sources) is not part of the cache key, an entry published on
`merge_group` or `main` persists across later runs with matching key inputs
even if the writing commit is reverted; its blast radius is limited to
`anneal-ws-test`, `anneal-installed-smoke`, and `anneal-dogfood-full`, and
never reaches `anneal-audit` or release artifacts.

On the same non-audit `anneal-tc` boundary, `ci-core` also mounts two
content-addressed Rust build caches managed by `ci/ws_build_cache.py` (never
mounted on `anneal-audit` or the `flake.nix` release build):

- `anneal-rustc-capture-v1` at `/ci-cache/rustc-capture` (mounted on
  `anneal-ws-test`, `anneal-installed-smoke`, and `anneal-dogfood-full`),
  caching the release `anneal-rustc-capture` binary keyed on the `anneal-tc`
  image digest, `flake.{nix,lock}`, `Cargo.{toml,lock}`,
  `trusted/rustc-capture/**`, and the CI cache scripts.
- `anneal-ws-nextest-archive-v1` at `/ci-cache/ws-nextest-archive` (mounted
  exclusively on `anneal-ws-test`), caching the single-compile
  `cargo nextest archive --workspace` `.tar.zst` archive keyed on the
  `anneal-tc` image digest and `tier2` build inputs (`flake.{nix,lock}`,
  `Cargo.{toml,lock}`, `trusted/**`, `theory/bundle-manifest.json`, test crate
  `Cargo.toml` manifests, and the CI cache scripts).

Before restoring either entry, `ci/ws_build_cache.py` refuses symlinked or
checkout-overlapping cache paths, re-derives an exact SHA-256 `input_digest`
over all workspace manifests, `Cargo.lock`, `.config/nextest.toml`, workspace
member sources (including workspace member test crates and `tests/corpora`),
build scripts, bundled Lean/theory sources, compiler/driver and `cargo-nextest`
binaries, `RUSTFLAGS`, and Cargo config flags, verifies the cached payload via
`O_NOFOLLOW`, exact byte length, and SHA-256 (plus ELF magic on Linux for
`rustc-capture` and single-pass tar inspection rejecting symlinks, hardlinks,
path traversal, special files, and missing nextest metadata for
`ws-nextest-archive`), and falls back cleanly to a full local build on any miss
or corruption. `ci/run_anneal_check.sh` unsets both cache-directory environment
variables before running tests as hygiene, and only the checkout-free `publish`
job on `merge_group`/`main` pushes and signs entries (pull-request runs hold no
`packages: write`). However, `/ci-cache/rustc-capture` and
`/ci-cache/ws-nextest-archive` remain mounted writable inside the container for
the full check—including while `anneal-ws-test` executes non-TCB workspace
crates and tests—and `manifest.json` is writer-controlled, so `publish` signs
whatever the mounting checks leave in those directories on `merge_group` or
`main` runs and `input_digest` does not prevent a same-container writer from
forging a matching entry. All code executing inside the mounting checks on
`merge_group` or `main` is therefore within the write boundary for both cache
slots, and because non-TCB writer code outside a slot's key inputs is not part
of the cache key (notably for `anneal-rustc-capture-v1`, whose narrow key binds
only `anneal-tc`, `flake.{nix,lock}`, `Cargo.{toml,lock}`,
`trusted/rustc-capture/**`, and the CI cache scripts), a forged or published
entry persists across later runs with matching key inputs—including PR runs
touching other `trusted/` surfaces—even if the writing commit is reverted,
until a key input changes; its blast radius stays strictly inside the mounting
non-audit checks (`anneal-ws-test`, `anneal-installed-smoke`, and
`anneal-dogfood-full`) and never reaches `anneal-audit` or release artifacts.

### Statement-Origin Separation (`ConstantInfo.type` vs. `ConstantInfo.value?`)

Within the Lean 4 kernel environment, every compiled theorem
(`ConstantInfo.thmInfo`) has two distinct components:

- **The theorem statement (`ConstantInfo.type`):** The proposition claiming
  *what* holds.
- **The proof term (`ConstantInfo.value?`):** The lambda term explaining *why*
  that proposition holds.

Anneal's architecture enforces **Statement-Origin Separation** between the two:

- Every constant referenced in the *statement* (`ConstantInfo.type`) of
  `Trusted.CrateTheorem Mir.crate` (or `Trusted.UnitTheorem Mir.crate`, their
  Profile v2 counterparts `Trusted.CrateTheoremV2` and `Trusted.UnitTheoremV2`
  over `Trusted.CrateV2`, or the structured envelope roots
  `Trusted.Framework.{Crate,Unit}MirEnvelopeTheorem` over
  `Trusted.Framework.MirEnvelope`) originates in `Trusted.*` (or the
  allowlisted Lean `Init.*`/`Std.*` foundation), the generated `Mir.crate` /
  `Captured.program`, and declared `specification`-role modules. No definition
  from `theory/` or authored `proof` modules ever appears in the theorem
  statement.
- Declarations from `theory/` appear only inside the *proof term*
  (`ConstantInfo.value?`). Because `anneal-audit` verifies in CI that `theory/`
  is pure, effect-free, and free of custom axioms, and the Lean 4 kernel checks
  that `ConstantInfo.value?` inhabits `ConstantInfo.type`, `theory/` can supply
  arbitrarily rich lowering passes and tactics without being able to weaken the
  theorem statement.
- **Generic family capture (`trusted/rustc-capture/src/family/`) is non-trusted
  theory-side input only:** The family emitter generates `bodyOf_<slug>`,
  `hyp_<slug>`, and `genArgs_<slug>` declarations parameterized by 0-TCB
  definitions in `Anneal.Generics.{ClaimShape,SymTy}` (such as `GenArgs`,
  `ProgramWfV2`, `copyOkV2`, `sizedV2`, `reprCLayout`, `ReprTransparentOk`, and
  `x86_64Profile`). Those emitted declarations are strictly **non-trusted
  theory-side proof inputs**: they MUST NEVER be admitted as trusted claim
  components, referenced in any trusted theorem statement (`ConstantInfo.type`),
  or placed directly into trusted `Trusted.MirAst.Program` bodies. Every trusted
  verification claim remains anchored in the concrete roots
  (`Trusted.CrateTheorem`, `Trusted.UnitTheorem`, `Trusted.CrateTheoremV2`,
  `Trusted.UnitTheoremV2`, or `Trusted.Framework.*MirEnvelopeTheorem`—with
  `BodyVerifiedV2` for Profile v2 and envelope claims) over concrete
  monomorphized bodies captured by the trusted concrete pipeline; a universal
  proof transfers to a concrete captured body solely inside the proof term
  (`ConstantInfo.value?`) by discharging `hyp_<slug>` at the concrete instance
  via `Anneal.Generics.universal_instantiate` and proving body equivalence
  (e.g., `.useRetag` erasure at retag-free types and `!needs_drop`
  `Drop -> Goto` elision) in `theory/`.

### Profile-parametric verification envelopes (`Trusted.Framework`)

`Trusted.Framework` and `Trusted.Framework.Link` (`candidate:refinement`),
together with `Trusted.Framework.Instances` and `Trusted.Framework.Bridge`
(`candidate:mir_semantics`), wrap Anneal's outer verification claim boundary
without wrapping inner small-step execution rules:

- **`VerificationEnvelope` and `EnvelopeTheorem` (`Trusted.Framework`):**
  Provides a closed two-constructor envelope (`structured` via `mkEnvelope` and
  `legacy` via `mkLegacyEnvelope`) parameterized by `ExecutionModel`, binding
  `FnContract`, `AssumedStub` (`StubRealizable`, gated by
  `ExecutionModel.bodyIsExternal body = true` so captured local bodies can
  never be waived as assumed external callees), `RefutationEntry`,
  constructive parameter-domain non-vacuity (`NonVacuousEntry`), explicit
  3-bit `EffectMask` guarantees (no field defaults), `OracleGrade.licenses`
  claim-shape licensing, and explicit `DisclosedGap` accounting
  (`unbridgedSemantics`, `callerRawPtrAliasing`, `callerNestedRefAliasing`,
  `callerMemoryThreadIsolation`, `configuredReferenceScope`,
  `assumedExternalCallee`, `waivedInhabitation`, `selectedUnitScope`,
  `rawLegacySpec`, `unverifiedDownstream`, `targetProfileScope`, and
  `panicRuntimeAbstraction`, where `targetProfileScope` is a non-boundary scope
  disclosure preserved across cross-crate linking, and `panicRuntimeAbstraction`
  records unmodeled panic hooks / panic-runtime handlers while gating
  `ClaimShape.termination` (`terminates = true`) on `noAbort = true` whenever
  `hasPanicRuntimeAbstractionGap gaps = true`).
  `MirProfileV1` enforces `defaultMirDownstreamGaps` (`rustc_mir_opt`,
  `llvm_codegen`, `linker`, and `microarch_timing`) because Profile v1 fails
  closed as `.fault .unsupported` on every failing `.assert` and never produces
  `.aborted`; `MirProfileV2` enforces `mirProfileV2ModelGaps`
  (`panicRuntimeAbstraction "mir_profile_v2"` plus `defaultMirDownstreamGaps`)
  mechanically via `ExecutionModel.modelGaps` in `EnvelopeTheorem`.
  Receipt-level `assumptions` / `deferred` entries outside `DisclosedGap` carry
  the pinned capture environment and build-reproducibility provenance
  (toolchain, target, profile pinning, `rustc` frontend/MIR extraction
  fidelity, and audit-time-to-deploy drift; see [Capture profile and the binary
  seam](#capture-profile-and-the-binary-seam) below).
- **MIR instances & compatibility bridges (`Trusted.Framework.Instances` and
  `Trusted.Framework.Bridge`):** Instantiates `MirProfileV1`
  (`.biFaultEquiv "lean_miri_v1_deinit_moved_place"`, requiring
  `defaultMirDownstreamGaps` unconditionally and
  `.configuredReferenceScope "lean_miri_v1_deinit_moved_place"` whenever
  `existsWitness` is claimed because `Operand.move` deinitialization is a
  conservative over-approximation of upstream `rustc_const_eval` certified
  against the patched `deinitMovedPlace := true` reference) and `MirProfileV2`
  (`.unbridged "mir_profile_v2"`, requiring `mirProfileV2ModelGaps` and
  `.callerMemoryThreadIsolation` on every Profile v2 result plus
  `.callerRawPtrAliasing` on bodies with non-fake raw-pointer locals) and
  `MirProfileV3Tb` (`.unbridged "mir_profile_v3_tb"`, `mirProfileVersion = 3`,
  integrating `Trusted.MirSemantics.TreeBorrows` into shared
  `Memory`/`State`/`Step`/`Boundary` to enforce dynamic intra-body Tree Borrows
  aliasing and entry/return `spansPairwiseDisjoint` while retaining
  `mirProfileV3ModelGaps`, `.callerMemoryThreadIsolation`,
  `.callerRawPtrAliasing` on bodies with non-fake raw-pointer locals, and
  `.callerNestedRefAliasing` on bodies whose return or argument locals hold a
  reference behind another pointer (entry spans and `FnEntry` retags stay
  shallow, matching Miri, and references stored inside caller pointees are
  stamped with root tags) until caller-side provenance narrowing and async
  Pass-2 `lean-miri` Tree Borrows correspondence land) over
  existing `WellFormed` / `WellFormedV2` / `WellFormedTbWith`,
  `Behavior` / `BehaviorV2` / `BehaviorTbWith`, and
  `Diverges` / `DivergesV2` / `DivergesTbWith`. `MirProfileV1` keeps
  `bodyIsExternal := fun _ => false` (and `BodyStaticAdmitted` /
  `singleBodyStaticAdmitted` / `initState` / `callsAdmitted` reject
  `isExternal = true`), while `MirProfileV2` wires
  `bodyIsExternal := Body.isExternal` and `bodyAdmitted := MirBodyAdmittedV2`
  so external stubs emitted by `anneal-rustc-capture` (`--assume-stub` or
  `#[anneal::assume_stub(reason = "...")]`, restricted by policy to
  non-variadic `extern "Rust"`, non-unwinding `extern "C"`, and Linux
  `extern "system"` signatures while variadic and unwinding foreign-ABI stubs
  remain refused, carrying `isExternal := true`, explicit `Body.abi`, and
  `basicBlocks := []`, omitted from `manifest.selected`, and recorded in
  `configuration.assumed_stubs` plus receipt-level `"unverified"` assumptions)
  are admitted solely as `AssumedStub`
  entries requiring both `DisclosedGap.assumedExternalCallee` and
  `DisclosedGap.unverifiedDownstream "uninspected_stub_body"` (recording that
  stubbed implementations are not inspected for `unsafe` code or inline
  assembly and may therefore act without any call edge, e.g., via load-time
  `.init_array` constructors or linker-level `.globl` symbol definitions) in
  `VerificationEnvelope.gaps` and fail closed in `initStateV2`,
  `BodyStaticAdmittedV2`, `bodyCallAdmittedV2`, `evalCallTerminator`, and
  `VerifiedEntry`. It also
  exposes MIR entry aliases (`MirVerifiedEntry`, `MirAssumedStub`,
  `MirRefutationEntry`) used by `MirEnvelopeTheoremV1` and
  `MirEnvelopeTheoremV2`, defines `OracleCertificate` for offline Pass-2
  correspondence, and exposes model-pinned Pass-1 roots
  (`Trusted.Framework.CrateMirEnvelopeTheorem`,
  `Trusted.Framework.UnitMirEnvelopeTheorem`,
  `Trusted.Framework.MirEnvelopeTheoremV1`,
  `Trusted.Framework.MirEnvelopeTheoremV2`, and `@[reducible]`
  `CrateEnvelopeTheorem`, `UnitEnvelopeTheorem`, `CrateEnvelopeTheoremV2`, and
  `UnitEnvelopeTheoremV2` compatibility roots proved equivalent to
  `CrateTheorem`, `UnitTheorem`, `CrateTheoremV2`, and `UnitTheoremV2` in
  `Anneal.Framework`, with Pass-1 canaries audited in
  `Anneal.Framework.Canaries`). Every Pass-1 target verification root pins
  `ExecutionModel` inside `Trusted.*` (to `Trusted.Framework.MirProfileV1` or
  `Trusted.Framework.MirProfileV2`), and `Expected.lean` emission and
  `TrustedBoundary.lean` auditing must accept only those model-pinned roots so
  neither `Specification` nor `Proof` modules can supply a synthetic
  `ExecutionModel` or `VerificationEnvelope`.
- **Cross-language stub discharge (`Trusted.Framework.Link`,
  `candidate:refinement`):** Defines a language-agnostic linking judgment over
  `Trusted.Framework` alone (no `Trusted.MirSemantics` import). `SimConv`
  carries a non-empty convention identifier (`convId`) and correspondence grade
  (`grade : OracleGrade`, whose required unbridged disclosure
  `SimConv.disclosedGaps` is checked via `EnvelopeGradeDisclosed` and appended
  to `effectiveGaps`), relating a caller stub profile to a verified callee
  profile through ABI compatibility, a `Frame` witness, and query, return,
  unwind, and abort relations, any of which may be one-to-many (for example,
  unspecified padding bytes or run-time addresses).
  `StubDischargedByVerifiedCallee` requires matching symbol identities,
  `abiCompat = true`, effect-mask monotonicity (`EffectMask.le`), and demonic
  safety and behavioral transfer: every valid caller query satisfying
  `s.contract.effectiveSafetyPre` relates to at least one callee query, every
  related callee query is valid and satisfies `e.contract.effectiveBehaviorPre`
  (so `BodySatisfiesEntry` enforces callee fault-freedom, effect-mask bounds
  such as `noUnwind` and `noAbort`, and outcome validity even on safety-only
  calls outside `s.contract.behaviorPre`), and every callee return, unwind, or
  abort permitted by `e` relates to at least one caller outcome, every one of
  which satisfies caller return/memory validity and—whenever
  `s.contract.behaviorPre` holds—the corresponding stub postcondition.
  `CrossLangLinkedTheorem` combines two `EnvelopeTheorem`s with a discharge
  witness, restricts caller envelopes to non-existential claims (`refsA = []`
  and `ClaimShape.existsWitness ∉ shapesA`, since one-way stub refinement
  cannot preserve existential UB refutations), requires `sim.convId` to be
  non-empty and distinct from both `MA.profileId` and `MB.profileId` (so
  unbridged convention disclosures never collide with model profile IDs in
  `effectiveGaps`), checks convention and callee claim-shape licensing together
  with callee `MB.claimShapeGaps` disclosure across `shapesA`—and requires
  `sim.grade.licenses .termination = true` whenever
  `stub.contract.effects.terminates = true` even if `.termination ∉ shapesA`,
  so a `.forwardSim` convention (which lacks divergence reflection) cannot
  discharge a terminating stub—rejects caller
  `MA.modelGaps` or `MA.claimShapeGaps` entries that independently force
  `.assumedExternalCallee stub.identity`, enforces constructive
  `NonVacuousEntry` on the stub's `effectiveBehaviorPre` unless
  `.waivedInhabitation stub.identity` is disclosed in `gapsA`, rejects callees
  that stub or disclose the same symbol, and erases only
  `.assumedExternalCallee stub.identity` from `gapsA` while carrying `gapsB`
  and `sim.disclosedGaps` into `effectiveGaps`. Because base `ExecutionModel`
  (`Trusted.Framework`) checks syntactic signatures via `bodyMatchesSig`
  without threading `AssumedStub` contracts into `execForBody` (and calling an
  `isExternal = true`, `basicBlocks = []` stub body in `MirProfileV2` fails
  closed with `.fault .unsupported` in `evalCallV2` until linked), any future
  Pass-1 linking root in `Trusted.*` must pin `SimConv` and both execution
  models (`MA`, `MB`) inside `Trusted.*` so that: (1) `SimConv` is faithful to
  the real calling convention, padding/address nondeterminism, and `grade`; (2)
  `MA`'s call semantics in `progA` for `stub.identity` is exactly the demonic
  choice over the matching `stub.contract` in `stubsA` (for example by
  constructing `MA` from `stubsA`, faulting on `!effectiveSafetyPre` and
  quantifying demonically over all valid outcomes allowed by `effects` and
  `behaviorPre → post*`); and (3) `MA.requiredGaps` emits
  `.assumedExternalCallee sym` only for external calls governed by that stub.
  The judgment covers one stub edge and defines no multi-edge or cyclic
  composition. Untrusted soundness lemmas and negative refutations live in
  `Anneal.Framework.Link` (with constructive positive and negative
  model-instantiation canaries in decoupled `Anneal.Framework.LinkCanaries`).
- **Experimental C11 and C++20 prototype (not in `trusted/`):** The prototype
  C11/C++20 AST, operational semantics, and companion lowering/differential
  tooling live in the isolated `experimental/anneal-cpp/` incubator (outside
  `trusted/lean/`, `theory/`, and the shipped `cargo-anneal` bundle).

### Staging TCB changes (`vetted` vs. `candidate:<feature>` modules)

Auditing a new semantic rule in `trusted/lean/` to full TCB standards—including
line-by-line Rust Reference citations and human review—takes deliberate effort.
If `trusted/lean/` treated all merged code as equally trusted, contributors
would face an unproductive tradeoff when adding support for a new Rust feature:

- **Block downstream work:** Hold back the `trusted/lean/` definitions until
  full human auditing is complete, blocking contributors and agents from
  building the corresponding lowering passes and WP lemmas in `theory/` or
  testing the feature on real crates; or
- **Dilute the TCB guarantee:** Merge unreviewed definitions into
  `trusted/lean/` immediately, making it impossible to tell whether a
  verification result depends only on audited rules or also on work-in-progress
  semantics.

Anneal resolves this by assigning every module in `trusted/lean/` an explicit
module-level trust tier via a leading header comment directive:

- **`-- anneal-trust-tier: vetted`:** Modules whose definitions have completed
  full Rust Reference auditing.
- **`-- anneal-trust-tier: candidate:<feature>`:** Work-in-progress TCB modules
  belonging to a named subsystem feature `<feature>` (such as `refinement`,
  `step_result`, `memory`, `mir_ast`, `mir_semantics`, or `rustc_capture`) that
  have not yet completed human auditing.

Assigning trust tiers at the module boundary rather than via per-declaration
attributes keeps `trusted/lean/` completely free of custom attribute macros or
metaprogramming: every constant compiled into a `Trusted` module's `.olean`
file—including constructors, recursors (`rec`, `casesOn`), pattern matchers
(`match_1`), equational lemmas (`eq_1`), and `where`/`private` helpers—
automatically inherits its defining module's trust tier via
`Environment.getModuleIdxFor?`.

To prevent unreviewed candidate modules from contaminating audited definitions,
`TrustedBoundary.lean` enforces a strict one-way dependency rule across both
Pass 1 (`RepoOrigin.edgeViolation?`) and Pass 2 (`CorrOrigin.edgeViolation?`):
constants in a `vetted` module may reference only the locked `Init.*`
foundation and other `vetted` modules, never a `candidate:<feature>`,
`vendorMiri`, or `sysrootFoundation` module.

`trusted/locks/cartridges.lock.json` pins this tiering. Its root `Trusted`
cartridge (`vetted`) covers only `trusted/lean/Trusted.lean`, and every other
`Trusted.*` module must fall under a more specific cartridge whose stability
equals the module's header. `ci/check_cartridges_lock.py` enforces that parity
and requires a `.github/CODEOWNERS` owner for every `vetted` Lean file, so a
module can become `vetted` only through a reviewed lock and ownership change.
It also requires each cartridge's `parents` to match the cartridges its
modules import, so the lock's rule that a `vetted` cartridge never depends on
a candidate one applies to the real import graph.
The candidate features are registered in [`docs/unstable/`](unstable/README.md),
which also discloses the capture-side Rust that is reviewed at candidate tier
and is not reflected in receipt fields.

### Capture profile and the binary seam

A verification result covers the MIR that `trusted/rustc-capture/` extracts
with the pinned toolchain under a fixed profile: `-Copt-level=0`,
`-Cdebug-assertions=no`, `-Coverflow-checks=no` (or `-Coverflow-checks=yes`
when the capture requests `--overflow-checks`), and `-Cpanic=unwind` (or
`-Cpanic=abort` when the capture requests `--panic abort`). Capture refuses any
compilation in which debug assertions are on, in which overflow checks disagree
with `--overflow-checks`, or in which `-Cpanic` disagrees with `--panic`. As a
result:

- `cfg(debug_assertions)` is false. Verified MIR contains no checks from
  `debug_assert!`, `debug_assert_eq!`, or `debug_assert_ne!`, and wherever
  code depends on `cfg(debug_assertions)`, capture sees the variant selected
  with debug assertions off.
- Without `--overflow-checks`, verified MIR contains none of the overflow
  checks that `-Coverflow-checks` controls (for `+`, `-`, `*`, unary negation,
  and shifts): those operations wrap, and shift amounts are masked. With
  `--overflow-checks`, each such operation is guarded by an overflow `Assert`.
  A failed check faults under `--panic unwind`, so a verified function never
  reaches one. Under `--panic abort` it aborts like the other safe panics,
  which a contract with `EffectMaskV2.noAbort` rules out.
- Under default `--panic unwind` (or in a crate with a crate-local
  `#[panic_handler]`), capture leaves `core::panicking` calls unlowered and
  every failing `Assert`, `core::panicking` call, or safe panic of an admitted
  `core`/`alloc` contract faults `.unsupported` (never `.undefined`), so a
  verified function never reaches one. In Profile v1 (`evalTerminator`), every
  failing `Assert` always fails closed as `.fault .unsupported` even under
  `--panic abort`, matching the unmodeled-panic reference evaluator
  (`PurePanicHooks`). In unbridged Profile v2 (`evalTerminatorV2`,
  `WellFormedV2`/`BodyVerifiedV2`), under `--panic abort` (when the crate
  defines no crate-local `#[panic_handler]`), failing non-optional safe
  `Assert`s (excluding pointer-dereference asserts, which always fault
  `.unsupported`), admitted `core::panicking` calls, safe panics of admitted
  `core`/`alloc` contracts (out-of-bounds slice and array ranges and `Vec`
  indices, `slice::{split_at, split_at_mut}` past length, `Option::unwrap` on
  `None`, and `Vec` capacity overflow), and failing overflow checks under
  `--overflow-checks` terminate as `.aborted` carrying post-mutation caller
  memory; this satisfies `WellFormedV2`/`BodyVerifiedV2` without ruling out
  panics and leaves panic hooks and handlers (including downstream `#![no_std]`
  binary `#[panic_handler]`s) unverified. Proving panic-freedom under
  `--panic abort` requires an explicit `EffectMaskV2.noAbort` `SafeContractV2`
  obligation in `SpecsV2.property`, and structured `EnvelopeTheorem` claims
  carry `DisclosedGap.panicRuntimeAbstraction` and enforce `noAbort = true`
  whenever `terminates = true`.
- `cfg(miri)` is refused on every capture (both normal crates and
  `--stdlib-crate core`) so `#[cfg(miri)]` branches cannot substitute Miri-only
  implementations for compiled target code.
- Crate-level `#![feature(...)]` gates are enforced through a closed positive
  allowlist across three layers: pre-expansion active-attribute validation
  (preserving inactive `#![cfg_attr(..., feature(...))]` lines other than
  `rustc_private` while failing closed on active disallowed features),
  `-Zallow-features=...` at compiler invocation/validation, and post-analysis
  `tcx.features()` inspection covering unstable language features, unstable
  library features, and already-stabilized `ACCEPTED_LANG_FEATURES`. Normal
  crates admit the empty allowlist (`[]`, zero active unstable features)
  unless the operator names features with `--allow-unstable-feature`, which
  taints the receipt (`unmodeled_unstable_features`) because `rustc` cannot
  attribute a crate-level feature's effects to a selected unit;
  compiler-internal features, `ergonomic_clones`, and `rustc_private` stay
  refused regardless. Already-stabilized language features activate nothing
  unstable and are admitted untainted (recorded in
  `stabilized_features_present`). `--stdlib-crate core` admits only `core`'s
  version-pinned feature set.

The capture manifest's `configuration` records this profile (including `panic`
and `overflow_checks`), and `Captured.lean` records `Program.overflowChecks`,
`Program.panicStrategy`, and `Program.hasLocalPanicHandler`.

A production build of the same source can use different settings, such as
`-Cdebug-assertions=yes`, `-Coverflow-checks=yes` (Cargo's
`debug-assertions = true` and `overflow-checks = true`, both on in Cargo's
default `dev` profile), `-Cpanic=unwind` (Cargo's default panic strategy) when
capture used `--panic abort`, a higher optimization level, or a different
`rustc`. Such a build can compile a different program—or attach different
runtime behavior to the same panicking paths—than the one Anneal verified:

- With debug assertions on, `debug_assert!` and its variants become runtime
  checks that panic, and `cfg(debug_assertions)` can select different code,
  including entirely different function bodies.
- With overflow checks on, the compiler inserts overflow checks that panic,
  unless the capture also used `--overflow-checks`.
- With overflow checks off when capture used `--overflow-checks --panic abort`
  (without an explicit panic-freedom obligation such as
  `EffectMaskV2.noAbort`), an overflow that Anneal admitted as terminal
  `.aborted` instead wraps (shift amounts are masked) and execution
  continues, which the verified result does not describe. Cargo's default
  `release` profile turns overflow checks off. The same applies when a
  downstream crate built without overflow checks generates code for an
  `#[inline]` body that capture admitted.
- With `-Cpanic=unwind` in production when capture used `--panic abort`
  (without an explicit panic-freedom obligation such as
  `EffectMaskV2.noAbort`), failing non-optional safe assertions, admitted
  `core::panicking` calls, safe panics of admitted `core`/`alloc` contracts,
  and (under `--overflow-checks`) failing overflow checks that Anneal admitted
  as terminal `.aborted` instead unwind across callers and run `Drop` glue,
  which Anneal does not model; `cfg(panic = ...)` can also select different
  code.

The production binary can therefore contain panic sites, unwinding paths, or
other code that the verified MIR does not cover, and the proof says nothing
about whether that code is reachable or how it behaves.

Anneal does not verify that the deployed binary corresponds to the captured
MIR. The receipt lists "faithful pinned compiler capture" among its
`assumptions` and "source-to-deployed-binary correspondence" under
`deferred`. Code built for production with debug assertions on, with overflow
checks on when capture ran without `--overflow-checks`, with overflow checks
off when capture ran with `--overflow-checks --panic abort`, or with
`-Cpanic=unwind` when capture ran with `--panic abort` (without an explicit
panic-freedom proof) should not treat a verification result as evidence that
those checks never fire, that overflows abort rather than wrap, that panics
abort rather than unwind, or as covering code that only such a build
compiles.

### Dead cleanup-block and no-drop-glue `Drop` elision

`trusted/rustc-capture/` performs two narrow, fail-closed capture-time elisions
on `Runtime(PostCleanup)` MIR without altering `Trusted.MirAst` or
`Trusted.MirSemantics`:

- **Dead cleanup-block erasure under `--panic abort` (Rust ABI only):**
  Under `-Cpanic=unwind` and on all non-Rust ABIs (`!abi.is_rust()`), every
  `block.is_cleanup` basic block and every `UnwindAction::Cleanup(_)` edge
  remains refused fail-closed. Under `-Cpanic=abort` on `extern "Rust"` bodies,
  all admitted non-foreign Rust/sysroot calls, `Assert`s, and `Drop`s cannot
  unwind (`rustc_middle::ty::layout::fn_can_unwind` returns `false`, and
  upstream `AbortUnwindingCalls` rewrites non-unwinding cleanup edges to
  `UnwindAction::Unreachable`). Before erasing any cleanup block, capture
  validates (`validate_dead_cleanup_blocks`) that `bb0` is not a cleanup block
  and that no non-cleanup block transfers normal (non-unwind) control flow into
  a cleanup block. Every `block.is_cleanup` block is then lowered to an empty
  block with `TerminatorKind.unsupported` while preserving all basic-block
  indices (never filtering or renumbering), any `UnwindAction::Cleanup(target)`
  edge targeting an erased cleanup block on an admitted non-foreign terminator
  lowers to `UnwindAction.unreachable` (returning calls where
  `tcx.is_foreign_item(callee_did)` is `true` pass `None` to `unwind_action`, so
  live `Cleanup` edges on unwinding foreign ABIs such as `extern "C-unwind"` /
  `extern "system-unwind"` stay refused fail-closed in `extract/calls.rs` while
  admitted `extern "Rust"`, `extern "C"`, and `extern "system"` foreign stubs —
  whose `unwind` is `Unreachable` under `-Cpanic=abort` — remain admitted, and
  any other `Cleanup` target stays refused), and non-argument locals whose
  only non-storage uses lie inside erased blocks retype to `()` with their
  remaining live-block storage markers lowered to `Nop` (unrelated dead
  unsupported locals and live `Drop` impls stay refused). Because an erased
  block immediately faults `.unsupported` if ever entered, verification stays
  sound even if an unreachable diverging foreign `C-unwind` call leaves a dead
  cleanup block behind.
- **No-drop-glue `Drop -> Goto` elision:**
  For `mir::TerminatorKind::Drop`, capture continues to refuse coroutine/async
  drops (`drop.is_some() || async_fut.is_some()`), validates `unwind` under the
  active panic/ABI rules above, normalizes `dropped_ty` via
  `try_normalize_erasing_regions`, refuses generic/infer/erroneous types,
  translates and validates both `model_ty = ty(tcx, dropped_ty)` (preserving
  refusal of unmodeled wrappers such as `ManuallyDrop`, `PhantomData`,
  `Wrapping`, and `Saturating`) and `place(tcx, dropped)`, and checks that
  `model_ty.needs_drop_v2()` agrees with `dropped_ty.needs_drop(...)`. When
  `needs_drop` is `false`, capture additionally enforces explicit
  `ManuallyDrop` rejection (`check_no_manually_drop_ty`) and verifies that
  `Instance::resolve_drop_glue(tcx, dropped_ty)` is the empty
  `DropGlue(_, None)` shim before lowering the terminator to
  `TerminatorKind.goto { block: target }`. This matches upstream
  `RemoveUnneededDrops`, `codegen_drop_terminator`, and Miri's `Drop`
  semantics (`replace` has no operational meaning), unblocking monomorphized
  generic overwrites (`*r = v`, `s[i] = v`, `*p = v`) and keeping scalar
  instantiations in Profile v1.

### Literal-message panics under `--panic abort`

In Rust 2021 and later, `panic!("boom")`, `assert!(c, "msg")`, and
`unreachable!("msg")` call `core::panicking::panic_fmt` with
`fmt::Arguments::from_str("...")`, not `core::panicking::panic`. Capture
erases the blocks that build a panic's `Arguments` value: they contain only
`format_args!` plumbing and lead unconditionally to the panic, so they keep
their indices but lose their statements, and locals used only there are
retyped to `()`. Normally each such block becomes
`TerminatorKind.unsupported`. Under `--panic abort` without a crate-local
`#[panic_handler]`, every erased block leading to one panic instead becomes a
diverging `CoreCallOp.panicAbort`, which terminates as `.aborted`, when all of
the following hold:

- The panic calls sysroot `core::panicking::panic_fmt`, and its argument is a
  local that no statement assigns and that exactly one call defines:
  `Arguments::from_str(s)` or `Arguments::from_str_nonconst(s)` with a
  constant `&str` operand `s`, in one of those erased blocks.
- Every other call in those blocks is also `Arguments::from_str` or
  `Arguments::from_str_nonconst`, and every statement in them is a storage
  marker or `Nop`.
- The panic's `!` destination is used only in the erased blocks.

`panic_fmt(Arguments::from_str(s))` is the body of
`core::panicking::panic(s)`, which capture already lowers to
`CoreCallOp.panicAbort` with operand `s`, so such a panic lowers to the same
terminator with the same message. The dropped steps only change the storage of
locals of the current frame and build `Arguments` values, which
`Arguments::from_str` does without reading the string.

Panics whose message has arguments keep `TerminatorKind.unsupported`, including
`panic!("x={x}")`, `assert!(c, "msg {}", n)`, `panic!("{}", n)`
(`core::panicking::panic_display`), `assert_eq!` and `assert_ne!`
(`core::panicking::assert_failed`), and panics under `--panic unwind` or with
a crate-local `#[panic_handler]`. The arguments are read after `panic_fmt` is
called, outside the model, but before the process aborts: `std`'s panic
handler runs the panic hook first, and the default hook formats the message.
Those reads can be undefined behavior (for example, of a `bool` whose byte a
raw-pointer write made invalid, or of an integer whose bytes a raw copy left
uninitialized), and a user `Display` or `Debug` implementation can loop, panic
again, or exhibit undefined behavior, none of which `.aborted` would describe.
Capture refuses calls of `std::rt::begin_panic` and `std::panic::panic_any`
outright, because their caller locations depend on the build. Panic hooks and
handlers themselves remain unverified as described above.

### `f32` and `f64` bit patterns, negation, and comparisons

Profile v2 admits `f32` and `f64` (`MirTy.float`) as fixed-size IEEE 754 data
whose value is its raw bit pattern, stored like the unsigned integer of the
same width (`u32` or `u64`). Every bit pattern is a valid value, including
every quiet and signaling NaN payload, and float bytes carry no provenance.
Capture checks that `tcx.layout_of` gives each float type the size and
alignment of that integer.

The model executes moves, copies, reads and writes through admitted pointers,
fields of admitted aggregates, constants (whose literal is the compiler's exact
bit pattern), `CastKind::Transmute` across equal-size layout-verified plain
data types (primitives, floats, `NonZero`, `char`, `Ordering`, fieldless and
payload enums, addressable `Option`, arrays, and structs), same-width raw
pointers (excluding `*const` to `*mut`), and same-extent shared references
(re-validating the target reference with `refValidInMem`), which
`evalBitsTransmuteV2` and `evalTransmuteV2` define as encoding the operand's
bytes and decoding them at the target type (faulting `.undefined` on
uninitialized padding or invalid target bit patterns), IEEE 754 unary negation
(`UnOp::Neg`, via `evalFloatUnOp`, flipping solely the sign bit while
preserving normals, subnormals, signed zeros, infinities, and all NaN
payloads), and IEEE 754 partial-order comparisons (`==`, `!=`, `<`, `<=`, `>`,
`>=` on same-width floats into `bool`, via `evalFloatBinOp`, with unordered
NaNs and `-0.0 == +0.0`).

Float operations with rounding or NaN-payload nondeterminism stay refused, both
in capture and in Lean (`isPrimitiveReadableTy` and `isIntLikeTy` still reject
`MirTy.float`): float arithmetic (`+`, `-`, `*`, `/`, `%`), `as` casts to or
from integers and between float types, pointer-integer, heap-handle, and
mutable-reference transmutes, float intrinsics, and calls such as
`f32::to_bits`. Rounding modes, NaN payload propagation, and the
nondeterministic NaN results that Rust allows for arithmetic are therefore never
modeled, so no proof can depend on them. `f16` and `f128` stay refused.

### Sysroot calls that run a captured callee (`callVia`)

`TerminatorKind.callVia` models a direct call of a sysroot function whose
body only prepares the arguments of one call to a crate-local method and
handles its result. Capture keeps rustc's call as it is, after checking the
sysroot `instance_mir` against the expected shape at the pinned compiler, and
`Trusted.MirSemantics.evalCallViaV2` executes the function's body around a
frame for the crate-local method. The function's own frame is not
materialized:

- `.refPartialEq` (`<&A as PartialEq<&B>>::{eq, ne}`) checks the two `&&A`
  arguments as entering the function does, reads `*a` and `*b`, and calls
  `A`'s method.
- `.boxClone` (`<Box<T> as Clone>::clone`) borrows `&**self`, allocates the
  box, calls `T::clone`, and on return writes the result into the box, in
  `alloc`'s order. **One representation choice differs from rustc:** while
  `T::clone` runs, the new box is held in the call's destination rather than
  in `Box::clone`'s frame. `T` is owned data with no references, so nothing
  `T::clone` can reach points to the destination, and it cannot observe the
  difference.
- `.partialOrd` (`PartialOrd`'s provided `lt`, `le`, `gt`, and `ge` on a
  crate-local `A`) passes the two `&A` arguments unchanged to `A`'s
  `partial_cmp` and, on return, maps its `Option<Ordering>` to the `bool`
  that `is_some_and(Ordering::is_*)` computes. Capture checks the provided
  body as `core` ships it, with `is_some_and` and `is_*` inlined.

### Static, non-escaping closures

`trusted/rustc-capture/` admits a closure whose every call resolves at compile
time to its own body and whose value stays inside the body that builds it or
monomorphized crate-local generic callees, without altering `Trusted.MirAst` or
`Trusted.MirSemantics` (`extract/closures.rs`). A closure's value is only its
captured variables (upvars), and calling it runs the one MIR body its
definition owns, so it lowers to existing constructs:

- **Type and value:** a closure type lowers to a synthetic `MirTy.struct_` of
  its upvar types, keyed by the closure's path. `rustc` lays a closure out as a
  `repr(Rust)` struct of its upvars (`univariant(upvar_tys, AlwaysSized)`), and
  capture takes the size, alignment, and field offsets from `tcx.layout_of`
  and checks each upvar's model layout against `rustc`'s, as for tuples.
  `Rvalue::Aggregate(AggregateKind::Closure, upvars)` lowers to the struct
  aggregate of the upvar operands, and the closure body's `(*_1).k` (or `_1.k`
  for `FnOnce`) reads field `k`. Owned-data upvars are admitted for all closure
  kinds (`Fn`, `FnMut`, `FnOnce`); 1-level borrowed-reference and raw-pointer
  upvars (`try_new_synthetic_ptr_or_ref`) are admitted for `FnOnce` closures
  (whose body takes `_1: C` by value, matching `map_split`-style borrowing
  closures), while borrowing `Fn`/`FnMut` closures (which require `&C`/`&mut C`
  to a pointer-bearing struct, outside Profile v2), interior-mutable
  (`!Freeze`), `!Unpin`, closure-capturing, and drop-glue (`needs_drop`)
  closures stay refused.
- **Calls:** a `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once` call whose
  `Self` type is the closure lowers to a direct `TerminatorKind.call` of the
  closure body across all six valid `(closure_kind, trait_kind)` pairs:
  same-kind calls (`(Fn, Fn)`, `(FnMut, FnMut)`, `(FnOnce, FnOnce)`) pass the
  environment directly; `(Fn, FnMut)` reborrows `&mut C` to `&C` through a
  fresh local in `ClosureTemps`; and `(Fn, FnOnce)` / `(FnMut, FnOnce)`
  (`InstanceKind::ClosureOnceShim { call_once, track_caller: false }`, verified
  drop-free) move `env: C` into a fresh local and borrow `&C` / `&mut C` in
  `ClosureTemps` (eliding the shim's post-call drop, which is a no-op when
  `!C.needs_drop`). Invalid kind pairs, `track_caller` shims, drop-glue shims,
  and adapters that would form an unsupported `&C`/`&mut C` local stay refused.
  The `Fn*` traits use the `rust-call` ABI, whose last argument is a tuple of
  the closure's parameters, while the closure body takes them as separate
  locals after the environment (`spread_arg` is `None`). Miri's `init_fn_call`
  untuples a `rust-call` caller's last argument into its fields
  (`fn_arg_project_field` keeps copies as copies and in-place moves in place).
  Capture admits the tuple operand only as `move t` of a fresh temporary: `t`
  is an unprojected non-argument local, not the call's destination, built by
  one whole-local tuple aggregate in the call's own block and otherwise
  mentioned only by storage markers, debug info, and this call. No pointer to
  `t` or its fields can exist, so the in-place argument protection and move
  disjointness that `Trusted.MirSemantics` applies to call operands cannot be
  observed for `t`. A captured `TerminatorKind.call` takes only unprojected
  locals and constants (`moveDefinitelyDisjoint`), so capture appends one
  fresh local per field after the body's own locals (keeping every original
  index), assigns `_m_k = move t.k` just before the call, and passes
  `move _m_k`. A `()` constant (which must evaluate to the zero-sized unit
  constant) or a fresh `()` temporary passes nothing; `copy t`, any other
  constant tuple, and any other tuple local are refused. The fresh locals
  have no storage markers, so like `rustc`'s own always-live temporaries
  (`always_storage_live_locals`) they are live for the whole frame, and each
  receives exactly the value Miri passes for that field.
- **Body:** the closure body is captured as an ordinary callee with the
  untupled Rust-ABI signature `fn(env, p_1, ..., p_n) -> R`, after checking
  that its closure signature is `extern "rust-call" fn((p_1, ..., p_n)) -> R`
  and that its argument and return locals have exactly these types. The
  closure must be a plain (non-coroutine) closure without `#[track_caller]`,
  nested only in other closures inside a non-generic crate-local function or
  method; `generics_of` gives it its parent's parameters plus three synthetic
  ones fixed by type checking, so it has exactly one type and its body exactly
  one instantiation. Closures in constants, statics, and generic functions
  stay refused.
- **No escape:** in every captured body, a local whose type mentions a closure
  must have type `C`, `&C`, or `&mut C`; the return local never may, and an
  argument local only may when it is a closure body's own environment or a
  parameter of a monomorphized crate-local generic instance. Only `Use`, `Ref`,
  and the closure's own aggregate may read a closure value, so casts
  (`ClosureFnPointer`, unsizing to `dyn Fn*`), raw borrows, and storing a
  closure inside another aggregate are refused. A call whose operands or
  callee arguments mention a closure must have a non-closure destination and be
  either one of the returning `Fn*` calls above or a returning call to a
  monomorphized crate-local generic function or trait impl method (keyed with
  span-free `{closure@<path>}` instance identities); passing a closure to
  external functions, diverging calls, tail calls, or indirect calls stays
  refused.

Together these make the lowering exact: the closure value never reaches code
that could call it indirectly or reinterpret it, every call of it executes the
captured closure body with the arguments Miri passes, and the struct the model
sees has `rustc`'s layout. In whole-crate scope every admitted closure body is
extracted and audited as a non-root body whether or not any captured body
calls it (a closure is compiled, with any assembly in it, whenever its
enclosing function is), and a closure is admitted only when its enclosing
function is itself a captured obligation (neither stubbed nor excluded).
Closures inside a stubbed function stay body-internal children of the stub:
like the stub's own body, they are not captured.

### Closed where-clauses on non-generic definitions

Capture records no hypotheses for a body it captures without instantiation, so
a where-clause on such a body would be an entry assumption that nothing checks.
Capture therefore refuses bounds on these bodies, with one exception: a
definition that has no generic parameters, itself or through its parent impl
or trait (late-bound lifetimes of its signature, which no where-clause can
name, are not generic parameters in this sense), may carry bounds when each
one is a positive trait predicate that mentions no parameters, regions, or
bound variables at any depth, and region-aware trait solving proves it in the
empty, fully monomorphized environment
(`mono::check_closed_definition_bounds`). Such a bound is a closed fact rather
than an assumption: it holds at every call site, and the body's identity
instantiation is the only one. The typical case is `where Self: Sized` on a
method of an impl for a concrete type. A false bound (which
`#![feature(trivial_bounds)]` allows a crate to declare), an ambiguous one,
outlives bounds, and any bound on a definition with early-bound lifetime
parameters (such as those of an enclosing impl) stay refused. Calls apply the
same rule (`is_uninstantiated_callable`), so a call to such a method is a
definition-keyed call to the captured body.

### `NonNull<T>` as a raw pointer

`core::ptr::NonNull<T>` is "`*mut T` but non-zero and covariant": a
`#[repr(transparent)]` wrapper of a `*const T` whose validity invariant
excludes null. Capture models a `NonNull<T>` value as the `*mut T` it wraps,
after checking that `rustc`'s layouts of `NonNull<T>` and `*mut T` both equal
the modeled layout of `*mut T`. The model type has no non-null invariant, so
the lowering is sound only if no `NonNull`-typed value in a captured body can
be null where Rust requires it not to be. Capture establishes that as follows:

- `NonNull` is admitted only as the whole type of a local (including arguments
  and the return place). Inside any other type (a struct, enum, tuple, array,
  or `Option` component, a closure upvar, or the pointee of a reference, raw
  pointer, `Box`, `Vec`, or another `NonNull`) it stays refused. So no
  `NonNull`-typed memory is reachable through a pointer: nothing can overwrite
  a `NonNull` with null through a pointer of another type, and the null niche
  of `Option<NonNull<T>>` never arises.
- A new `NonNull` value comes only from `NonNull::new_unchecked` or
  `NonNull::cast`. `new_unchecked` lowers to `CoreCallOp.nonNullNewUnchecked`,
  which faults `.undefined` on a null argument (`NonNull::new_unchecked`
  documents that case as undefined behavior; with UB checks enabled it aborts
  instead, which the model also treats as a fault), returns the pointer
  unchanged when it is provably non-null (provenance-free with a nonzero
  address, or in bounds or one past the end of a known allocation), and fails
  closed with `.unsupported` otherwise. `NonNull::cast` and `NonNull::as_ptr`
  keep the address and provenance, so they lower to the existing
  `CoreCallOp.ptrCast .mut`, and `cast` of a non-null pointer is non-null.
- Every other way to build one is refused: casts whose target is `NonNull`
  (`transmute`, and unsizing such as `NonNull<[T; N]>` to `NonNull<[T]>`),
  `NonNull` aggregates (which only `core` can write), constants (the model type
  is a mutable raw pointer), `mem::zeroed::<NonNull<T>>()`, `NonNull::new`
  (its `Option<NonNull<T>>` result is a nested `NonNull`),
  `NonNull::dangling`, `NonNull::slice_from_raw_parts`, and `as_ptr` on
  `NonNull<[T]>`. `From<&T>` and `From<&mut T>` are refused too, and could not
  otherwise be reached: Profile v2 refuses any body holding both a reference and
  a raw pointer, and `NonNull` is a raw pointer in the model.

Otherwise a `NonNull` value is a copy or move of a `NonNull` local, or the
result of a captured intra-crate call whose body obeys the same rules. The one
exception is an argument of the function being verified, which the model lets
be any `*mut T`, null included. That over-approximates the arguments Rust
admits, which is sound for proofs that the function is free of undefined
behavior; those proofs just cannot assume the argument is non-null.

### Concurrency

Anneal's MIR semantics model a single thread of execution, with no other
threads, atomics, or weak-memory effects. Verification therefore assumes that
the memory the verified function touches is isolated from every other thread
while the function runs: no other thread writes memory that the function
reads or writes, or reads memory that the function writes, including memory
reachable from caller-provided arguments. This is stronger than data-race
freedom. A data-race-free program can still access that memory from another
thread through atomic operations or properly synchronized accesses while the
function runs, and the model does not cover such executions. A verification
result says nothing about behavior under concurrent access. Profile v1 admits
no reference or raw-pointer types, so its functions cannot receive
caller-provided memory. The experimental [Profile
v2](alpha.md#experimental-mir-profile-v2-borrowed-slices-and-raw-pointers) can:
its functions take reference and raw-pointer arguments into caller memory
(`callerMem`), so the assumption applies to every Profile v2 result.

### Opt-in foreign-ABI export capture (`--allow-foreign-exports`)

By default, `anneal-rustc-capture` admits only non-variadic `extern "Rust"`
definitions and refuses all foreign-ABI definitions fail-closed. Passing the
explicit `--allow-foreign-exports` flag to `anneal-rustc-capture` (which
`cargo anneal verify` passes on non-`--stdlib-crate` runs so it can consume
`ffi_exports.json`, authenticate `configuration.allow_foreign_exports`, and
emit Receipt v3 `foreign_entry_contracts`) admits non-variadic, non-unwinding
`extern "C"` and Linux `extern "system"` definitions while keeping unwinding
foreign ABIs (`extern "C-unwind"`), variadic functions, unstubbed foreign
declarations, `#[target_feature]`, `#[link_section]`, and `#[track_caller]`
refused:

- **Ring-0 ABI metadata (`Trusted.MirAst.Body`):** `Body.abi : AbiKind` records
  `.rust`, `.c`, or `.system` metadata and is checked against the signature by
  `Trusted.Framework.bodyMatchesMirSignature`, without altering `Step.lean` or
  `Boundary.lean`.
- **Export ABI manifest (`capture/ffi_exports.json`):** Whenever an opt-in
  capture admits at least one foreign-ABI definition, `anneal-rustc-capture`
  emits `ffi_exports.json` from the same verifying `rustc` invocation (omitted
  on Rust-only captures). The manifest records target metadata (`target`,
  `pointer_bits`, and `c_char_signed` queried from authenticated sysroot
  `core::ffi::c_char`), per-export `rust_identity`, `symbol`, `symbol_binding`,
  `abi`, parameter/return types with HIR C alias tags, `fn_abi_of_instance`
  pass modes, layout-backed parameter validity classifications
  (`baseline_initialized` vs `extra_validity`), `records` / `enums` `layout_of`
  tables, a per-export `signature_sha256` digest binding target metadata,
  `symbol_binding`, parameters/return, and referenced record/enum layouts, and
  explicit `ambient_obligations`.
- **Residual symbol-binding non-interposition (`ambient.symbol_binding`):**
  Capture admits `#[no_mangle]` and `#[export_name]` only on non-generic
  foreign-ABI definitions with unique, plain ASCII C-identifier names
  (`[A-Za-z_][A-Za-z0-9_]*`), rejecting C11 §7.1.3 implementation-reserved
  prefixes (`__*`, `_[A-Z]*`), `rust_*`, and a defense-in-depth subset of
  compiler-builtin, startup, libm, and libc/POSIX symbol names. Because no
  static denylist can enumerate every symbol resolved in an arbitrary final
  link unit, every emitted `ffi_exports.json` records a residual
  `ambient.symbol_binding` obligation requiring callers/linkers to ensure
  exported symbols bind uniquely and do not interpose symbols called by
  verified code, compiler builtins, C runtime startup, or libc/std.

### Pinned dependency crates in selected-unit capture (`--extern`)

A multi-module library often has a module that uses a dependency crate even
though the functions selected for verification never do. `rustc` cannot
compile such a crate without the dependency, so `anneal-rustc-capture` accepts
repeatable `--extern NAME=PATH` flags (`.rlib` or `.rmeta`) on library
`--select` / `--instantiate` captures. Whole-crate, binary, and
`--stdlib-crate` captures still load only the authenticated sysroot.

Capture does not try to prove that the selected code is independent of the
dependency at compile time. Instead it relies on the boundary that already
closes captured MIR: the captured bodies are the `Runtime(PostCleanup)` MIR
handed to code generation, and capture refuses any call, type, or drop glue
outside the modeled crate-local and sysroot surface. The receipt states
exactly what that boundary establishes:

> Verified MIR contains no modeled runtime calls, types, or drop glue from the
> pinned `--extern` crates except `--assume-stub` targets and unreachable
> diverging calls. Compile-time macro expansion, name resolution, trait
> selection, constant evaluation, and link-time effects (such as
> `.init_array` constructors or `.globl` symbol definitions) depend on the
> SHA-256-pinned `--extern` artifacts recorded in the receipt.

The mechanisms behind this statement:

- **Artifact pinning.** Each `--extern` must name a non-reserved crate
  identifier and a regular `.rlib` or `.rmeta` file. Capture opens the file
  once with `O_NONBLOCK`, checks through that descriptor that it is a regular
  file, hashes the bytes, and writes them to a `0o444` copy in a fresh
  `0o700` directory. `rustc` receives only that copy, and capture checks that
  the compiler session bound each name to it. After compilation, capture
  re-reads both the copy and the original and refuses the capture if either
  changed. `configuration.externs` records `name -> sha256`.
- **Metadata admission.** Every declared crate is force-loaded, so an unused
  `--extern` is still checked. Capture refuses an `--extern` crate that is a
  proc-macro or dynamic library, whose metadata crate name is one of the
  reserved or listed standard-library crate names (so name-keyed sysroot
  checks keep meaning the sysroot crate; other names such as `libc` or
  `memchr` are allowed), that is a compiler, panic, or profiler runtime, that
  defines a language item or a global allocator, that names a target sysroot
  artifact, or that duplicates another loaded crate. `-L` and `-l` stay
  forbidden.
- **Sysroot dependencies.** `rustc` binds a dependency of a crate being loaded
  to an already-loaded crate with the same name and SVH, so an `--extern`
  crate loaded first could stand in for a sysroot crate's private dependency
  (such as `libc`). Crate numbers follow registration order, so capture
  refuses any sysroot crate loaded after the first `--extern` crate unless all
  of its dependencies have reserved names (`core`, `alloc`, and
  `compiler_builtins`).
- **Native libraries.** `#[link]` directives, crate-local or from an
  `--extern` crate, are refused unless `--allow-pruned-native-libraries` is
  passed; then `configuration.pruned_native_libraries` records them. Calls
  into foreign functions still require `--assume-stub`.
- **Interactions.** `--extern` cannot be combined with
  `--allow-foreign-exports`, whose C type-alias tags trust any external
  crate named `libc`, and receipt inspection refuses the combination. A
  diagnostic that points into an `--extern` crate makes `rustc` probe that
  crate's sources for a snippet at whatever path it was built at; with
  `--extern`, capture answers any undeclared text read as such a probe (no
  bytes are returned, and a read that defines the crate's contents fails
  to compile without them). If the sysroot ships `rustc-dev`, an `--extern`
  crate that depends on one of its proc-macro crates makes `rustc` load
  that toolchain-provided library while loading crates, before capture
  refuses the dependency.

Receipt inspection validates both fields, requires the matching assumption in
`assumptions`, and `cargo anneal inspect --diff` treats an added binding or a
changed digest as Tier A. `cargo anneal verify` does not yet pass `--extern`
and refuses a capture that reports either field. Two consequences follow from
the design: updating a dependency changes its pinned digest even when the
selected code never touched it, and a selected body may fold a constant or
expand a declarative macro from a pinned crate. In both cases verification
still covers exactly the MIR that `rustc` compiled. A crate that wants no
pinned dependencies can move the dependency-using modules behind a Cargo
feature or into a separate crate.

## 2. Repository CI boundary enforcement (`anneal-audit`)

[`trusted/audit/`](../trusted/audit) implements the CI gatekeeper
(`anneal-audit` and
[`TrustedBoundary.lean`](../trusted/audit/TrustedBoundary.lean)) that audits
the Anneal repository over an isolated `0o700` staging directory. It enforces
the boundary controls detailed below across Pass 1 (core repository
`trusted/lean/` and `theory/`) and Pass 2 (vendored `lean-miri`,
`trusted/correspondence/`, and `correspondence/`).

The repository auditor and the target verifier share toolchain admission,
staging, and `ExecSeal` OS-sandboxing code
(`trusted/cargo-anneal/src/sandbox.rs`) in
[`trusted/cargo-anneal/`](../trusted/cargo-anneal) together with
`ClaimAudit` in [`TrustedBoundary.lean`](../trusted/audit/TrustedBoundary.lean).
In pinned mode, tool admission authenticates the `Init`/`Std`/`Lean` sysroot
`.olean`, `.olean.server`, `.olean.private`, `.ir`, and `.ir.sig` companion
manifest (`LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256`) and, on each of the four
pinned triples, the Lean runtime shared libraries under `lib/` and `lib/lean/`
(`LOCKED_LEAN_RUNTIMES`), and the target checker
additionally verifies the 4-tree recursive `Init`/`Std` source and binary
digests in `library-lock.json` before resolving `Init.*`/`Std.*` imports (or
dynamically discovers and records the `Init`/`Std` sysroot import closure when
opted in with `--allow-unpinned-lean`), enforces pre-elaboration declarative
`"spec-preflight"` over `Specification` modules, verifies bundled
`trusted/lean/` module trust tiers (`vetted -/-> candidate:*`) and records
reached `"candidate_features"` from `modelClosure` in Receipt v3 (mirrored as
`source: "cartridge"` entries in `"observed_anneal_unstable_features"`, so
default `cargo anneal inspect --check` audits reject candidate-tier results
unless `--allow-anneal-unstable=<id>` admits them), promotes
single-file `.olean` outputs through Door 1 with pre-audit `ArtifactLedger`
hashing, and checks the bound obligation with two-phase standalone
`"target-audit"` kernel replay and, as a second required engine, the NDJSON
comparator and its external kernels
([auditing-and-comparator.md](trust/auditing-and-comparator.md)), whose binaries
pinned admission authenticates against `LOCKED_LEAN_RUNTIMES`
(`--allow-unpinned-lean` runs use the comparator alone when the sysroot
bundles it and replay alone otherwise).
On Linux, target Lean preflight, compilation, and audit run inside `ExecSeal`
(`linux_bwrap` or `linux_landlock_seccomp`, failing closed unless
`--allow-unsandboxed-elaboration` is explicitly passed with Receipt v3 taint),
while Repository Pass 2 requires `linux_bwrap` and CI release validation
executes on `x86_64-unknown-linux-gnu` (non-Linux platforms such as Darwin are
cross-evaluated in `flake.nix` and lack physical macOS runner execution); Rust
compilation (`rustc`) remains under the intact-host assumption in
[`THREAT_MODEL.md`](../THREAT_MODEL.md) Section 2.1 (see
[`docs/trust/elaborator-containment-design.md`](trust/elaborator-containment-design.md)).

### Cargo workspace containment

Before inspecting Lean files, `anneal-audit` verifies the repository's root
manifests against [`root-manifest.sha256`](../trusted/root-manifest.sha256)
(`trusted/root-manifest.sha256`) and checks that every root Cargo workspace
member resides under `trusted/` (production TCB, zone 0) or `tests/` (fenced
`publish = false` test/harness crates, zone 1), that crates under `tools/`
(untrusted standalone tools with `publish = false`, zone 2, where `proc-macro`
targets are permitted) are listed in `workspace.exclude` rather than
`workspace.members` so they never build in the root workspace, that no
workspace crate declares `package.build`, `[patch]`, `[replace]`, or
non-`crates.io` dependencies, that no workspace crate other than
`cargo-anneal` includes a `build.rs` script (only
`trusted/cargo-anneal/build.rs`, which deterministically emits
`$OUT_DIR/bundled_resources.rs` and `$OUT_DIR/bundled_theory.json` from
canonical sources, is allowed and required), and that every `path` dependency
targets a registered workspace member satisfying `zone(dst) <= zone(src)`. This
enforces a three-zone monotonic lattice: `tests/` suites may exercise
`trusted/` crates and share `tests/` helpers (`tests/testkit`) without
inflating `trusted/`, production TCB crates under `trusted/` can never depend
on `tests/` or `tools/`, and `tests/` crates can never depend on `tools/`.
Excluded standalone tool workspaces and all `Cargo.toml` manifests under
`tools/` undergo the same containment and `Cargo.lock` provenance checks,
publishable first-party libraries under `crates/` are listed in
`workspace.exclude` and may depend only on `trusted/` and `crates/`, the
`"experimental"` incubator container is listed in `workspace.exclude` and
forbidden as a `path` dependency target from any workspace, test, tool, or
library crate (with per-experiment isolation enforced by
`ci/check_experimental_isolation.py`), and each `Cargo.lock` may list without a
`source` only the crates it resolves and their transitive `path` dependencies.

### Syntactic source preflight (`"preflight"` & `"correspondence-preflight"`)

Before compiling any repository `.lean` file in Pass 1 or Pass 2,
`anneal-audit` stages regular source files into a private temporary directory,
verifies that no symlinks or pre-existing `.olean`/`.ilean`/`.ir` artifacts
exist in the source tree, and parses every file using `Parser.parseHeader` and
`Parser.parseCommand` against the locked `Init.*` foundation parser environment
(`"preflight"`, without invoking Lean's Turing-complete elaborator). For Pass 2
(`trusted/correspondence/` and `correspondence/`), `anneal-audit` additionally
runs `"correspondence-preflight"` after staging the authenticated `Miri.*`
closure and before compiling any Pass 2 source: it re-parses every Pass 2
source file under the Pass 2 union compile parser environment (importing
authenticated `Init.*`/`Std.*`/`Lean.*`, Pass 1 `Trusted.*`, compiled untrusted
Pass 1 `theory/`, and pinned `Miri.*` modules with `loadExts := true`,
`level := .private`, and `enableInitializersExecution`). Because
`level := .private` enables runtime `[init]` phases and `loadExts := true`
executes `finalizePersistentExtensions` -> `runInitAttrs` and
`KeyedDeclsAttribute.ofOLeanEntry` (`evalConstCheck`), importing this
environment inside the inspector process runs pinned vendored `[init]`
initializers (for example `Miri.Input.DecoderValues`'s `initialize
runtimeSummaryKeys`, which can also register user-defined environment
extensions), evaluates pinned vendored tactic `elab`s (such as
`DedupRangeMap.lean` and `TreeState.lean`), and deserializes compiled Pass 1
`theory/` extension data. Human review of the pinned vendored and patched
compile-time code is the safeguard against vendored compile-time and preflight
side effects, while Pass 1's closed attribute allowlist restricts compiled
`theory/` `.olean`s to plain-data extension entries. Both `"preflight"` and
`"correspondence-preflight"` track lexical `namespace`/`section`/`end`/`open`
scopes in `parseAndInspectCommands` and fail closed if any `namespace` or
multi-component declaration enters—or any `open`, `open ... in`, or `mutual`
preamble `open` has *any* candidate resolution (across every prefix of
`currNamespace` including root and every conservatively tracked open namespace,
regardless of whether an unimported decoy namespace exists in the union parser
environment) matching—a namespace that registers scoped entries in any
`ScopedEnvExtension` (including scoped syntax, notations, macros, elaborators,
instances, and attributes). Unscoped syntax registered by `Lean`/`Std` or
vendored `Miri.*` modules (such as `throwError "x"` -> `Lean.termThrowError__`,
`m! "x"` -> `Lean.termM!_`, or custom Miri tactic `elab`s) is parsed into its
true `SyntaxNodeKind` and rejected before elaboration, while scoped extensions
cannot be activated across `open`/`namespace` boundaries. Rather than relying on
an open-ended blocklist of dangerous Lean features, `TrustedBoundary.lean`
classifies each source file into a `SourceRole` (`trusted (tier : TrustTier)`
vs. `theory`) and validates the module header and every top-level command in a
single top-down traversal (`inspectSyntax` and `inspectNodeKind`) against a
closed, role-aware `SyntaxNodeKind` allowlist in every applicable preflight
environment, while `checkPreflightTierImports` (mirrored by Rust
`check_preflight_tier_imports` in Pass 1 and Pass 2 preflight, with Pass 1
base `Trusted` source files authenticated directly from disk via
`"baseSources"` across both `"preflight"` and `"correspondence-preflight"`
and duplicate, missing/extra, or base-colliding module names rejected before
compilation) enforces a positive allowlist for `vetted` modules: a `vetted`
module may import only locked foundation modules and other `vetted` modules,
rejecting `candidate:<feature>`, `.repo .theory`, `.vendorMiri`,
`.sysrootFoundation`, and any unknown non-foundation module before compilation:

- **`SourceRole.trusted` (`trusted/lean/` and `trusted/correspondence/`):**
  Restricted to `allowedTrustedSyntaxKinds`—pure declarations, types, and
  term-mode proofs only, excluding `byTactic` and all tactic syntax so TCB
  specifications remain direct, tactic-free definitions—and required to carry
  exactly one valid `-- anneal-trust-tier: vetted` or
  `-- anneal-trust-tier: candidate:<feature>` directive.
- **`SourceRole.theory` (`theory/` and `correspondence/`):** Restricted to
  `allowedTheorySyntaxKinds`, which extends `allowedTrustedSyntaxKinds` with a
  closed allowlist of pure proof tactics (`allowedTheoryTacticKinds`) while
  rejecting trust-tier directives and any unallowlisted syntax node, command,
  modifier, attribute, or tactic configuration (excluding `unsafe`, `partial`,
  `noncomputable section`, `meta`, `axiom`, `macro`, `syntax`, `elab`, `sorry`,
  `native_decide`, `decide!`, `bv_decide`, `rfl'`, `grind`, tactic `configItem`
  flags such as `+native` and `+kernel`, `by_elab`, `run_tac`, `#eval`,
  `include_str`, `set_option`, `@[implemented_by]`, `@[extern]`, `@[csimp]`,
  and `initialize` hooks; `noncomputable` declaration modifiers are admitted
  mechanically across all roles and both passes by `allowedCommandSyntaxKinds`
  (which `trusted/lean/` and Pass 2 modules rely on), while `noncomputable
  section` is forbidden mechanically and repository policy keeps `theory/` free
  of `noncomputable` definitions; unlike `theory/`, `correspondence/` modules
  may use `noncomputable def`).
  The one admitted `local` attribute takes exactly the form
  `attribute [local semireducible] _root_.Nat.bitwise in <theorem or def>`
  (closed `localSemireducibleAllowlist`). Only Pass 1 `theory/` preflight sets
  `allowLocalSemireducible`; Pass 2 and `trusted/` reject it. No Pass 1
  `theory/` module may declare a constant whose name ends in `Nat.bitwise`.
  Reducibility hints steer only the elaborator: Pass 1 replays every resulting
  term through the kernel, which ignores them, and `local` attributes are not
  exported.

### Pass 1: Core repository kernel replay (`"audit"` JSON IPC mode)

After compiling the staged `trusted/lean/` and `theory/` modules synchronously
with kernel checking enabled (`-t0 -DElab.async=false
-Ddebug.skipKernelTC=false`), `anneal-audit` loads the resulting `.olean` files
with `trustLevel := 0`, `plugins := #[]`, and `loadExts := false` (so no
`[init]` initializers or persistent environment extensions from audited modules
are deserialized or executed), partitions every loaded module into `RepoOrigin`
(`.foundation` or `.repo (.trusted tier | .theory)`), and performs a full
kernel-level audit:

1. **Inventory, imports, namespace, and constant safety
   (`verifyAndCollectLocals`):** Verifies that only allowlisted modules are
   loaded; rejects compiled `.olean` header imports violating
   `RepoOrigin.importViolation?` (for example, a `Trusted` module importing a
   `theory/` module, or a `vetted` `Trusted` module importing a `candidate:*`
   module); verifies that every constant's recorded module origin
   (`env.getModuleIdxFor?`) matches its module's `RepoOrigin`; forbids
   non-`Trusted` modules from declaring constants in the `Trusted` root
   namespace (`(privateToUserName ci.name).getRoot == `Trusted`) or `opaque`
   definitions; rejects any `unsafe`, `partial`, `axiom`, or quotient primitive
   (`.quotInfo`) across repository declarations; and checks that the transitive
   dependency closure reaches only the locked foundation axiom allowlist
   (`{Classical.choice, Quot.sound, propext}`).
2. **Origin and trust-tier separation (`checkDeclarationEdges`):** Traverses
   every kernel dependency edge (`declarationEdges`) across repository
   constants and enforces `RepoOrigin.edgeViolation?`:
   - **Origin rule:** A `.trusted _` constant may reference only `.foundation`
     or `.trusted _` constants (never `.theory`).
   - **Vetted rule:** A `.trusted .vetted` constant may reference only
     `.foundation` or `.trusted .vetted` constants (never
     `.trusted (.candidate _)`).
3. **MIR WP non-backsliding (`verifyMirWpCoreTheorems`):** Enabled by default
   (`require_mir_wp = true`); requires `Trusted.MirAst`,
   `Trusted.MirSemantics`, `Anneal.MirWp`, and `Anneal.MirWp.Canaries` to be
   present, verifies that `wpProg` soundness and `wpFaultProg` soundness in
   `Anneal.MirWp` and all 26 Pass 1 canaries in decoupled
   `Anneal.MirWp.Canaries` (including `CanaryMemoryLifecycleAnnealClaim`, which
   exercises `forceAllocation`, `.indirect` locals, and `MemoryState`, and the
   `char`, `BinOp.cmp`, `BinOp.*WithOverflow`, and `CastKind.intToInt`
   canaries) prove their exact `Trusted.MirSemantics` `*Claim` propositions,
   verifies that `Anneal.MirWp.wellFormed_and_spec_of_execV2` proves
   `ExecSoundnessClaimV2 execProgV2` (whose body must name `SatisfiesPostV2`,
   `DivergesV2`, and `BehaviorV2`, the Profile v2 result predicates that
   `SpecsV2.property` statements use), and verifies via
   `requireMirPublicAlias` that `Trusted.{Crate, CrateTheorem, UnitTheorem,
   CrateV2, CrateTheoremV2, UnitTheoremV2}` in
   `Trusted.MirSemantics` are universe-monomorphic `abbrev` declarations
   (kernel `ReducibilityHints.abbrev`) directly aliasing
   `Trusted.MirSemantics.{Crate, CrateTheorem, UnitTheorem, CrateV2,
   CrateTheoremV2, UnitTheoremV2}`.
4. **Fresh kernel replay (`replayOntoBase`):** Constructs a clean kernel
   environment containing only the pinned `Init.*` foundation (`base`),
   replays every non-foundation constant (`Trusted.*` and `theory/`) through
   the standalone Lean 4 kernel typechecker (`base.toKernelEnv.replay`) from
   scratch, and checks any alternate foundation theorem proofs under fresh
   names.

### Pass 2: MIR correspondence and `lean-miri` cone audit

When `--require-correspondence` is passed in CI (or correspondence directories
or `vendor/lean-miri/` are present), `anneal-audit` executes Pass 2
(`"correspondence-preflight"` and `"correspondence-audit"` JSON IPC modes):

1. **Pin and sysroot authentication (`verify_upstream_pin`,
   `ensure_sysroot_foundation`):** `trusted/audit` hashes
   `vendor/lean-miri/UPSTREAM_PIN.json` against `LOCKED_UPSTREAM_PIN_SHA256`,
   verifies its `commit` against `LOCKED_MIRI_COMMIT`, `build_lean_toolchain`
   against Anneal's locked `leanprover/lean4:v4.35.0`, and `patched_files`
   against `LOCKED_PATCHED_MIRI_FILES`. It verifies all 722 vendored files
   (714 `.lean` files in `vendor_tree`, including `Miri.Input.NativeMathHost`,
   plus 8 auxiliary files in `vendor_aux_files`) and `UPSTREAM_PIN.json` itself
   against their SHA-256 digests (rejecting symlinks, missing or unlisted files,
   and pre-existing `.olean`/`.ir` artifacts); `Miri.Input.NativeMathHost` is
   excluded only from the 183-module compiled `execution_machine_closure`.
   It also validates `upstream/source-lock.json` against its closed schema and
   `UPSTREAM_PIN.json` pin digests (admitting only the upstream `dfb4ee6d`
   legacy `null` `"**HASH**"` key on `upstream/rustc-source/Cargo.lock`).
   Before any vendor module is compiled, `anneal-audit` also authenticates the
   pinned Lean toolchain's `Init`/`Std`/`Lean` `.olean` and `.ir`/`.ir.sig`
   companions against `LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256`. Upstream
   `proofs-rs/lean-miri` targets `leanprover/lean4:v4.35.0`
   (`upstream_lean_toolchain`), the same release under which Anneal compiles
   and pins `.olean` digests (`build_lean_toolchain`); correspondence proofs
   validate reference-model behavior under that toolchain.
2. **Digest-gated cache restore or OS-sandboxed cold compilation:** Every
   closure source file is staged and re-hashed against its pinned SHA-256
   digest before use. For each of the 183 modules in
   `execution_machine_closure`, `anneal-audit` either restores `.olean`
   companions from `--miri-cache-dir` (or `ANNEAL_MIRI_CACHE_DIR`) after
   verifying their SHA-256 digests against `UPSTREAM_PIN.json` (and rejecting
   symlinks) or compiles the staged source synchronously with
   `-t0 -DElab.async=false -Ddebug.skipKernelTC=false` inside a per-module
   OS-level sandbox (`ExecSeal`). On Linux (including CI `ubuntu-latest`), cold
   vendor compilation invokes `/usr/bin/bwrap` (`bubblewrap`) with
   `--unshare-all --as-pid-1 --die-with-parent --clearenv --tmpfs /` (after
   detaching the session via `setsid()` in `pre_exec`) so unpreflighted
   compile-time metaprograms (`run_cmd`, `initialize`, custom `elab`s) run in isolated user, mount, PID, IPC, UTS, and network namespaces
   with zero credentials, zero network access, read-only toolchain/source/
   `miri-lib` mounts, no access to the checkout, `$HOME`, cache, or auditor
   staging root, and writes confined strictly to an isolated owner-only
   per-module output directory (`/work/out`); platforms without a supported OS
   sandbox fail closed on cold vendor compilation. Before staging any output
   into `miri-lib` or writing back to the cache, the outer auditor rejects any
   symlink, unexpected file, or unexpected directory in `/work/out` and
   verifies every `.olean`, `.olean.server`, and `.olean.private` SHA-256
   digest against `UPSTREAM_PIN.json` (write-after-verify).
   `--miri-cache-dir` (and `ANNEAL_MIRI_CACHE_DIR`) **must reside outside the
   repository checkout**; `anneal-audit` rejects any path inside the checkout
   (lexically or after resolving symlinks) as a policy error so a PR cannot
   commit pre-built `.olean` files to satisfy cache hits. A digest-matching
   cache hit skips only re-elaborating the pinned `.lean` source; it does
   **not** skip kernel typechecking, because step 4 below unconditionally runs
   full standalone kernel replay over all 183 vendored closure modules on every
   run (cold build and warm cache hit alike). In CI, `ci-core` runs
   `anneal-audit` with a `miri-v1` cache slot outside the checkout, keyed
   on the `anneal-audit-lite` image manifest digest, `flake.nix`, `flake.lock`,
   `trusted/lean/lean-toolchain`, `trusted/lean/foundation-lock.json`, and
   `UPSTREAM_PIN.json` (so pin or toolchain updates automatically miss and
   compile cold inside `bwrap`). Only the checkout-free `publish` job of
   `merge_group` and `main`-branch `push` runs can
   push and keyless-sign (Sigstore) `miri-v1` entries; pull-request runs cannot
   write them. Runs may restore an entry instead of compiling cold, but
   `anneal-audit` still verifies every restored file against
   `UPSTREAM_PIN.json` and runs full standalone kernel replay.
3. **Dual Pass 2 preflight, OS-sandboxed Pass 2 elaboration, and `LEAN_PATH`
   isolation:** Pass 2 first runs foundation `"preflight"` to validate imports,
   cycles, trust tiers, and syntax—admitting imports in
   `trusted/correspondence/` only from `foundation-lock.json`, Pass 1
   `Trusted.*` modules, other `trusted/correspondence/` modules, and the pinned
   `Miri.*` closure, while rejecting imports of `theory/` and `correspondence/`
   modules. Once the 183 `Miri.*` modules are staged, Pass 2 runs
   `"correspondence-preflight"` inside the same isolated `bwrap --unshare-all`
   sandbox (read-only toolchain, staged sources, and compiled libraries, with
   writes restricted to an isolated per-request output directory) to re-parse
   every `trusted/correspondence/` and `correspondence/` file under the Pass 2
   union compile parser environment (including `Miri.*` and `Lean`/`Std` parser
   extensions) against `allowedTrustedSyntaxKinds` and
   `allowedTheorySyntaxKinds`—tracking lexical scopes and failing closed if any
   `namespace`/namespaced declaration enters or any `open` candidate resolution
   (resisting decoy namespaces in unimported modules) matches a namespace with
   scoped `ScopedEnvExtension` entries—before any Pass 2 module compiles. Each
   Pass 2 module (`trusted/correspondence/` and `correspondence/`) is likewise
   compiled inside a per-module `bwrap --unshare-all` sandbox with `LEAN_PATH`
   omitting compiled `theory/` and `correspondence/` artifacts when compiling
   `trusted/correspondence/`, confining any vendored `[init]` initializers or
   tactic `elab`s loaded during Pass 2 elaboration and rejecting unexpected
   files before staging into `lib/` or `theory-lib/`.
4. **Four-origin `CorrOrigin` classification, standalone vendor + correspondence
   kernel replay, cone purity, and claims (`auditCorrespondence`):** Unlike
   `trusted/` and `correspondence/`, vendored `Miri.*` sources are not passed
   through syntactic preflight because upstream `Miri.Input.*` and proof helpers
   contain compile-time metaprograms (`run_cmd`, `initialize`), custom tactic
   `elab`s, and 24 `partial def`s that execute inside the isolated OS sandbox
   during cold Pass 2 builds, `"correspondence-preflight"`, and Pass 2
   compilation. The SHA-256 `UPSTREAM_PIN.json` pin and `patched_files`
   allowlist in `trusted/audit/` authenticate the exact source bytes, the OS
   sandbox confines compile-time side effects, and human review of the pinned
   vendored and patched compile-time code—and of the resolved old-to-new
   reference-model semantic diff on any pin update—guards against malicious
   metaprograms and upstream semantic regressions (consistent with
   [`THREAT_MODEL.md`](../THREAT_MODEL.md) Section 2.1). To eliminate both any
   `.olean` cache-hit kernel trust assumption and any scoped `set_option
   debug.skipKernelTC true` bypass inside a vendored or patched `.lean` file,
   `TrustedBoundary.lean` loads the verified `.olean` environment with
   `trustLevel := 0`, `plugins := #[]`, and `loadExts := false`, partitions
   modules into `CorrOrigin` (`.foundation`, `.sysrootFoundation`,
   `.vendorMiri`, `.repo (.trusted tier | .theory)`), checks header imports
   (`CorrOrigin.importViolation?`, rejecting `vetted` imports of
   `candidate:*`, `vendor/lean-miri/`, or non-foundation sysroot modules,
   besides `Trusted` -> `theory/` imports), declaration edges
   (`CorrOrigin.edgeViolation?`), and `.vendorMiri` global inventory and purity
   (forbidding same-module duplicates, non-identical cross-module duplicates,
   external declarations in `Trusted` or `Anneal`, and any `axiom`, `unsafe`,
   `.quotInfo`, missing body, direct `sorryAx`, or compiler-reflection
   primitive `Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`/
   `Lean.reduceBool`/`Lean.reduceNat` across all 183 `.vendorMiri` modules). It
   then resets the Lean search path strictly to the authenticated sysroot,
   builds a clean `baseEnv` containing only the authenticated `.foundation` and
   `.sysrootFoundation` modules, and replays **every** non-`isPartial`
   `.vendorMiri` declaration across all 183 closure
   modules (including `.opaqueInfo` declarations and omitting
   compiler-generated `isPartial` `*._unsafe_rec` helpers so any reference to
   them fails replay with `unknown constant`) from scratch through the
   standalone Lean 4 kernel (`baseEnv.toKernelEnv.replay`) on every run—cold
   build and warm cache hit alike—followed directly by replaying all Pass 2
   repository declarations (`Trusted.*`, the Pass 1 `theory/` transitive import
   closure of `correspondence/`, `Trusted.Correspondence*`,
   `Anneal.MirCorrespondence.*`, `Anneal.MirCorrespondenceProof`,
   `Anneal.MiniRust.*`, and `Anneal.MiniRustProof`) onto
   that replayed vendor kernel environment. Before that repository replay, it
   rejects any repository constant whose name already exists in the replayed
   vendor or sysroot environment, so replay never skips a repository
   declaration as a duplicate theorem. The report counts the correspondence
   declarations present in the resulting kernel environment
   (`correspondenceReplayedDeclarations`), and `anneal-audit` fails closed
   unless `correspondenceReplay` is `true` and that count equals
   `correspondenceDeclarations`. Finally, it verifies the 36-root
   `Miri.Interpreter.ExecutionMachine` cone (`verifyMiriExecutionMachineCone`)
   and correspondence dependency cone (`closureCorr`) for purity (rejecting any
   reachable `unsafe`, `isPartial`, `.vendorMiri` `opaque`, or unapproved
   axiom), verifies all 25 correspondence, choice-coupled, wiring,
   `AllowedStep` soundness, byte-codec (`BytesCodecMatchesMiriClaim`, pinning
   `Trusted.MirSemantics.{encodeVal,decodeVal}` against `lean-miri`'s
   `Allocation` scalar accesses), and panic-hook non-injection
   (`PurePanicHooksNoInjectionClaim`) claims (`verifyCorrespondenceClaims`,
   enforcing universe monomorphism on every claim and proof and a mechanically
   checked non-empty required-constants list on every claim), and runs
   `verifyRefEvaluatorIndependence` (39 required live `ExecutionMachine`
   `Miri.*` primitives plus `PurePanicHooks.toMiriHooks` and
   `refPurePanicHooks` on `[evalRefStep, initRefState]` without relying on
   `RefAllowedStep`, `ExecutionMachine.AllowedStep` checked separately on
   `RefAllowedStep`, fail-closed transitive module-level import isolation and
   modular placement checking on every isolated `Trusted.Correspondence.*`
   evaluator submodule rejecting any disallowed `Trusted` import—such as
   `Trusted`, `Trusted.MirSemantics*`, `Trusted.Correspondence`,
   `Trusted.Correspondence.Simulation`, or sibling `Trusted.*` modules—
   structural panic-hook isolation requiring `PurePanicHooks` to be an inductive
   type, restricting `Miri.Interpreter.{Panic,Unwind}.Hooks.mk` to
   `PurePanicHooks.toMiriHooks` and allowlisted vendored pass-throughs,
   restricting `PurePanicHooks.ofLangItem` and `PurePanicHooks` constructors,
   banning `StepError.termination` and `StackError.localExpectedLive` outside
   `evalRefStep`, and banning `StepError.undefinedBehavior`,
   `StepError.termination`, `StepError.stack`, and
   `StackError.localExpectedLive` across the transitive `.repo` cone of
   `[PurePanicHooks.toMiriHooks, refPurePanicHooks]`, plus closed module-origin
   isolation restricting `Trusted` dependencies in both cones to
   `Trusted.MirAst*`, `Trusted.MirModel`, and `Trusted.Correspondence*`, with
   human review of `trusted/correspondence/` and `Trusted.MirModel` remaining
   the semantic boundary). The `D6`–`D17` Pass 2 canary claims and proofs live
   outside `trusted/` in `ci/fixtures/canaries/` (`ci/check_pass2_canaries.py`).

### Pass 2 governance and remaining correspondence controls (`trusted/correspondence/` and `correspondence/`)

To mechanically anchor `Trusted.MirSemantics` against `vendor/lean-miri/`
without expanding the user-machine TCB or weakening Pass 1's pure `theory/`
gate, Anneal's Pass 2 correspondence audit (detailed in
[`docs/architecture.md`](architecture.md) and
[`docs/trust/mir-correspondence-design.md`](trust/mir-correspondence-design.md))
governs five controls: four active in Pass 2 above, and a fifth whose archive
record is active (rendered and checked by `omnibus-archive`, bundle CI, and
`anneal-audit`'s bundled-resources check, not Pass 2) and whose re-hashing
remains planned:

1. **Content-addressed vendor pinning, semantic diff review, and OS-level
   sandboxing (active):** Pin authentication, sysroot locking, external
   `.olean` caching, OS-level `bwrap` process sandboxing of cold vendor
   elaboration, `"correspondence-preflight"`, and Pass 2 module compilation
   (with fail-closed isolation on platforms without bubblewrap),
   SHA-256-verified `.olean` restoration (alongside unconditional standalone
   kernel replay), and cold builds on `UPSTREAM_PIN.json`/`lean-toolchain`
   changes are active in Pass 2 above.
   Every future `vendor/lean-miri/` pin update must expose and receive human
   semantic review of the resolved old-to-new reference-model diff—not only
   compile-time metaprograms and local patches—so pure, well-typed upstream
   semantic regressions cannot pass silently through hash checks and kernel
   replay.
2. **Pass 2 syntactic preflight and isolation (active):** Foundation
   `"preflight"`, sandboxed union-parser `"correspondence-preflight"` with
   decoy-resistant scoped-namespace rejection, and `LEAN_PATH` isolation are
   active in Pass 2 above.
3. **Standalone vendor and correspondence kernel replay plus cone purity
   (active):** Full standalone kernel replay over all 183 vendored closure
   modules plus `trusted/lean/`, the Pass 1 `theory/` transitive import closure
   of `correspondence/`, and all Pass 2 correspondence modules, together with
   36-root cone purity checks, are active in Pass 2 above.
4. **Correspondence witness locks and evaluator independence (active):**
   Universe-monomorphic claim/proof checking with non-empty required-constants
   lists (`verifyCorrespondenceClaims`) and `verifyRefEvaluatorIndependence`
   are active in Pass 2 above.
5. **Archive-embedded correspondence provenance (active); fail-closed
   re-hashing of packaged artifacts *(planned)*:** To uphold
   [`THREAT_MODEL.md`](../THREAT_MODEL.md)'s bounded human-review guarantee
   without shipping `vendor/lean-miri/`, `vendor/minirust/`, or
   `correspondence/` in user toolchain
   archives, every packaged user toolchain archive embeds a CI-checked,
   digest-bound **correspondence provenance record**
   (`share/anneal/correspondence-provenance.json`, recording pinned toolchain
   metadata, `trusted/lean/` and `trusted/correspondence/` source digests,
   `vendor/lean-miri/` upstream commit and `UPSTREAM_PIN.json` SHA-256,
   `patched_files` digests (currently empty),
   `vendor/minirust/UPSTREAM_PIN.json` provenance and 30-file digests
   (`minirust_upstream`), and `correspondence/` proof digests).
   - *Active:* `cargo-anneal` does not embed or watch the record, so Pass 2
     edits never rebuild it. The `anneal-audit` bundled-resources check
     renders the record from the canonical checkout and fails closed on any
     malformed or untracked Pass 2 input. `omnibus-archive` renders the record
     from the same canonical inputs with
     `ci/render_correspondence_provenance.py` (which CI checks byte-for-byte
     against the Rust renderer) and checks only that it parses as a
     `schema_version` 1 object. Because `cargo anneal verify` can no longer
     authenticate the record, it never copies one into a receipt: pinned
     Profile v1 receipts record `applicable: false` with exactly the reason
     "Pass 2 correspondence provenance is decoupled from cargo-anneal; verify
     repository correspondence via anneal-audit --require-correspondence"
     alongside `model_manifest_sha256` over the bundled model bytes actually
     staged. `cargo anneal inspect` and `ci/verify_zerocopy.py` accept that
     sentinel in place of the record, and every `inspect` renderer prints
     its reason and marks the success `correspondence=inapplicable`, so an
     auditor learns to check the certifying Pass 2 artifacts against the
     archive's record and `anneal-audit --require-correspondence`.
     `--allow-unpinned-lean` and Profile v2 captures record their own
     non-applicability disclaimers: Pass 2 does not certify unpinned
     toolchains, and for Profile v2 it kernel-replays only unlocked
     domain-relativized correspondence proofs rather than a universal locked
     claim.
   - *Planned:* Archive construction does not yet recompute the digests of
     the packaged `trusted/lean/` artifacts and fail closed unless they
     exactly match the record. Until that comparison lands, the binding
     between the archive's record and its shipped model rests on the CI
     parity checks above.

Introducing `vendor/lean-miri/` and (later) `correspondence/` into the
repository—and later treating Pass 2 correspondence certification as a
substitute for human semantic audit of `initState` and `evalStep` inside
`trusted/lean/` (which otherwise remains governed by standard `trusted/lean/`
semantic-review rules)—requires updating `AGENTS.md` and
`skills/trust-review/SKILL.md` in lockstep with `trusted/audit/` so
code-review and TCB rules reflect both the active Pass 2 roots and the exact
boundary between human-audited definitions and Pass 2-certified step rules.

### Including external files in the `trusted/` boundary via hashes

The invariant of [`trusted/`](../trusted) is that an auditor only needs to
inspect `trusted/` to verify that Anneal upholds
[`META_PRINCIPLES.md`](../META_PRINCIPLES.md),
[`PRINCIPLES.md`](../PRINCIPLES.md), and
[`THREAT_MODEL.md`](../THREAT_MODEL.md). However, some files that belong to the
effective TCB cannot practically reside inside the `trusted/` subdirectory:

- Standard tooling expects workspace and environment manifests (`Cargo.toml`,
  `Cargo.lock`, `flake.nix`, and `flake.lock`) to sit at the current verifier's workspace root;
  moving them into `trusted/` would require symlinks or custom wrapper flags
  for every Cargo and Nix command.
- Pre-built upstream toolchain artifacts (the `lean` binary and its `Init.*`,
  `Std.*`, and `Lean.*` libraries) live outside the repository altogether.

To include these files in `trusted/`'s effective TCB without relocating them,
`trusted/` stores their SHA-256 digests in checked-in lock manifests:

- **[`trusted/root-manifest.sha256`](../trusted/root-manifest.sha256):** Pins
  the SHA-256 digests of the repository's root build files (`Cargo.toml`,
  `Cargo.lock`, `flake.nix`, and `flake.lock`), verified by CI and
  `anneal-audit`.
- **[`foundation-lock.json`](../trusted/lean/foundation-lock.json)**
  (`trusted/lean/foundation-lock.json`): Pins the SHA-256 digests of the `lean`
  executable and all `Init.*` prelude source and `.olean` companion files,
  verified by both the Nix toolchain build (`flake.nix`) and `anneal-audit`.
- **`LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256`**
  (`trusted/cargo-anneal/src/trusted_bundle.rs`, re-exported by
  `toolchain.rs`) **and `LOCKED_LEAN_RUNTIMES`**
  (`trusted/cargo-anneal/src/toolchain.rs`): Pins one SHA-256 digest over
  the sorted `"{rel_path}:{sha256}"` lines of every `{Init,Std,Lean}*` `.olean`,
  `.olean.server`, `.olean.private`, `.ir.sig`, and `.ir` file in the pinned
  toolchain's `lib/lean/`, and, per pinned triple, every runtime shared
  library and linker script under `lib/` and `lib/lean/` (35 on each Linux
  triple, 11 on each macOS triple), verified by
  `Checker::tool_admission()` before invoking `TrustedBoundary.lean`
  (protecting both `anneal-audit` and pinned `cargo-anneal verify`) and reused
  by Pass 2 before compiling or loading `.vendorMiri` and `.sysrootFoundation`
  modules.
- **[`UPSTREAM_PIN.json`](../vendor/lean-miri/UPSTREAM_PIN.json)**
  (`vendor/lean-miri/UPSTREAM_PIN.json`):
  Pins the upstream commit and SHA-256 digest of every file in
  `vendor/lean-miri/`, `patched_files` records (currently empty, closed by
  `LOCKED_PATCHED_MIRI_FILES` in `trusted/audit/src/miri_pin.rs`), and the
  183-module `Miri.Interpreter.ExecutionMachine` `.olean` digests, verified
  against `LOCKED_UPSTREAM_PIN_SHA256` inside `trusted/audit/src/miri_pin.rs`.

Because CI and `anneal-audit` reject any mismatch against these files, changing
a root manifest or toolchain artifact requires a corresponding diff inside
`trusted/`, ensuring an auditor inspecting `trusted/` sees every change to the
effective TCB.

### Merge governance

Merging to `main` requires two checks, `ci-core / gate` and `PR hygiene`, as
[`ci/README.md`](https://github.com/google/zerocopy/blob/main/ci/README.md) describes. `ci-core / gate`
requires owner approval, bound to the PR's head SHA, for changes to
`ci/checks.toml`, check scripts, images, and pins. GitHub reads the caller
workflows `ci-core-pr.yml` and `ci-core-trusted.yml` from the PR's own tree,
so `ci-core / gate` cannot stop a PR from replacing them with a job that
always passes. A second ruleset contains that: it requires `CODEOWNERS`
review and dismisses stale approvals on push, so an approval of one commit
never carries over to a later commit that swaps a caller workflow.

`CODEOWNERS` covers CI, build inputs, policy files, and the non-candidate
parts of `trusted/`, including every path dependency of an owned crate.
Candidate Lean modules (`trusted/lean/Trusted/` outside `Vetted/`, and
`trusted/correspondence/`) and the `src/` trees of `rustc-capture` and
`mir-ir` are unowned, so GitHub requires no code owner's approval for them;
`core-verified` stays owned because the owned receipt verifier,
`anneal-tcb-verify`, depends on it.
[`docs/review-policy-design.md`](review-policy-design.md#human-review-boundary)
lists the boundary and how a path graduates. The boundary waives no merge
gate: Gate 5 in [`docs/codex-review.md`](codex-review.md#merge-gates) still
requires a human maintainer to approve every PR, candidate-only ones
included, so all of `trusted/` remains human-audited. `TrustedBoundary.lean`'s
rule that vetted modules never depend on candidate ones keeps candidate Lean
out of vetted code, and receipts mark results that rely on candidate Lean as
experimental. Neither holds for candidate capture code: it declares no tier,
it generates the theorem statement every result checks, and receipts do not
flag results that rely on it. So `rustc-capture` and `mir-ir` need a tier
that receipts report, or must be owned again, before any change lets
candidate paths merge without a human approval. Until they are owned again,
`ci/check_codeowners_boundary.py` also keeps every Lean module besides
`trusted/lean/Trusted.lean` from being vetted, since a vetted result would
rest on capture code that `CODEOWNERS` does not cover.

Because GitHub requires no approval for a PR that touches no owned path,
`anneal-pr-hygiene.yml` requires a code owner's approval of the head commit
on PRs from forks, using a script and owner list read from the base branch
and run with `python3 -I -B` before any checked-out code runs.

`anneal-pr-hygiene.yml` clears `ACTIONS_CACHE_URL`, `ACTIONS_RESULTS_URL`,
`ACTIONS_RUNTIME_TOKEN`, and `ACTIONS_RUNTIME_URL` before running
`check_pr_hygiene.py`. That is defense in depth, not an isolation boundary:
the primary controls are the job's read-only token (`contents` and
`pull-requests`) and GitHub's scoping of pull-request caches to the pull
request's ref.

Repository administrators are exempt from the review ruleset, and GitHub logs
no ruleset-bypass entry when an exempt actor enqueues a PR; only the PR
timeline and review history record it. Autonomous agents may act under a
repository administrator's credentials. Until agents use a dedicated
identity, nothing but policy (Gate 5 in
[`docs/codex-review.md`](codex-review.md)) and that audit trail stops such
an agent from using these surfaces:

| # | Surface | Effect under an administrator's credentials |
| :--- | :--- | :--- |
| 1 | `/ci-core approve <sha>` comments | Satisfies `ci-core / gate` owner approval on TCB PRs, including the account's own |
| 2 | Edits to `.github/workflows/**` | Swaps a caller workflow on a PR that the administrator enqueues, bypassing `CODEOWNERS` review |
| 3 | Enqueuing another author's PR | Satisfies the review ruleset without any human `APPROVE`, including on non-TCB PRs |
| 4 | Dismissing a `CHANGES_REQUESTED` review | Clears a co-owner's veto, which otherwise blocks `/ci-core approve` |
| 5 | `Skip-pr-hygiene:` trailers | Waives `PR hygiene` findings (loudly, in the commit and step summary) |
| 6 | `release` deployments | Approves a crates.io publication that the same account dispatched |
| 7 | Rulesets, settings, environments, and Actions secrets | Changes any of the controls above |

## 3. External dependencies and commenting in `trusted/`

Because every file in [`trusted/`](../trusted) must be auditable by humans,
Anneal optimizes `trusted/` for **human comprehension and review accuracy**, not
merely minimum dependency count:

- **Standard libraries over hand-rolled plumbing:** `trusted/` uses widely
  audited Rust ecosystem crates (such as `serde`, `clap`, and `sha2`, all
  pinned with SHA-256 checksums in `Cargo.lock`) for generic utilities like
  serialization, CLI parsing, and hashing. Hand-rolling bespoke parsers or
  cryptographic primitives inside `trusted/` would add hundreds of lines of
  security-critical code and increase audit burden. The sole documented
  exception (aligned with [`skills/README.md`](../skills/README.md)) is the
  Ring-0 standalone verification and IR foundation (`trusted/core-verified/`,
  `trusted/mir-ir/`, and `trusted/anneal-tcb-verify/`, summarized in the
  workspace table above), which takes zero external Cargo dependencies (strict
  RFC 8259 JSON parsing/canonicalization, final-component symlink-rejecting
  regular-file reading, `serde`-free MIR IR types, and minimal argv parsing
  only; no hand-rolled cryptography) so non-Cargo build systems and independent
  verifiers can compile the standalone verifier and Stage-O/L IR directly with
  `rustc` without importing or auditing a third-party `crates.io` transitive
  dependency graph into the verification TCB. This zero-dependency invariant is
  mechanically enforced in CI (`ws-meta`).
- **Mandatory provenance citations:** Any code in `trusted/` that models Rust
  semantics or extracts `rustc` internal structures must explain the
  correspondence in its comments and both quote and cite the relevant Rust
  Reference section (`rust-lang/reference`) or compiler source file
  (`rust-lang/rust`) at a pinned commit hash.

## Vendored source provenance

The [lean-miri provenance guide](trust/lean-miri-provenance.md) locates
the upstream reference source and acquisition artifacts.
