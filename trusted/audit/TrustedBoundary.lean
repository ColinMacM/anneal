-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import TrustedBoundary.Types
import TrustedBoundary.Preflight
import TrustedBoundary.KernelAudit
import TrustedBoundary.RepoAudit
import TrustedBoundary.SpecLint
import TrustedBoundary.TargetAudit

/-!
# Offline Repository Audit & Legacy Target Inspector (`TrustedBoundary.lean`)

Provides offline repository Pass 1 (`"preflight"`, `"audit"`), Pass 2
`lean-miri` correspondence (`"vendor-headers"`, `"correspondence-preflight"`,
`"correspondence-audit"`), and pinned `"target-export"` / `"target-audit"`
replay.

When `cargo-anneal verify` runs on Lean `v4.35.0+` with
`--allow-unpinned-lean` and the bundled comparator binaries, it does NOT
compile or execute `TrustedBoundary.lean`. It uses
`trusted/audit/SpecPreflight.lean` instead: the parser-only `"headers"`
mode; `"spec-preflight"`, which parses specifications with the sysroot's
parser tables and loads no target `.olean`; `"resolve-imports"`, which
imports sysroot `.olean`s to emit their import graph; and `"sysroot-consts"`
and `"target-consts"`, which import the admitted sysroot and the compiled
`Model`, `Capture`, `Specification`, and `Expected` `.olean`s (never a
`Proof` `.olean`) to build constant-to-module indices. These pair with the
pure-Rust Universal NDJSON Comparator
(`trusted/cargo-anneal/src/ndjson_comparator.rs`) backed by `nanoda_bin` and
`con-ron`, so no Lean process produces the verdict. Every other run uses the
`"target-export"` / `"target-audit"` blocks below; pinned Lean `v4.35.0` runs
then also require the comparator to accept.

Pinned to Lean 4.35.0, commit
`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `anneal-audit`
(`trusted/audit/`) and pinned `cargo-anneal verify` invoke this file
across eleven JSON IPC modes (`run` and `main`):

- **`"headers"` (target import discovery before elaboration):**
  Parses only module headers via `Parser.parseHeader`, reporting each module's
  `isModule` flag and `imports` while admitting Lean 4 module-system headers
  (`module`) across target roles (`Model`, `Capture`, `Specification`,
  `Expected`, and `Proof`), rejecting `import all` outside `Anneal.NatBitwise`
  importing `Init.Data.Nat.Bitwise.Basic`, non-exported imports on non-module
  sources, `meta import` (except Lean 4's synthetic `!hasPrelude`
  `Init(isMeta = true)` paired with non-meta `Init`), and `Lean.*`/`Lake.*`
  imports so `cargo-anneal verify` can validate target module roles, admit the
  requested `library-lock.json` or unpinned `Init`/`Std` closure, and reject
  import cycles before compiling any target source.
- **`"vendor-headers"` (pinned `vendor/lean-miri` DAG discovery):**
  Parses only module `module`/`prelude`/`import` headers via
  `Parser.parseHeader` without loading `.olean` files or elaborating commands
  so `anneal-audit` can schedule cold `vendor/lean-miri` compilation along the
  full import DAG (including Lean 4 `module`-system sources and `Lean.*`
  imports validated separately by `UPSTREAM_PIN.json` and Pass 2
  `"correspondence-audit"`).
- **`"spec-preflight"` (target specification syntactic admission):**
  Parses every `TargetRole::Specification` source against the authenticated
  `Init` + `Std` parser environment only (zero target `.olean`s loaded, zero
  command elaboration, zero tactic allowlist on `proof/`), enforcing a closed
  14-command allowlist, arity-independent fail-closed modifiers, resolved
  lexical scope tracking across all five `open` forms (banning `Lean`, `Lake`,
  `IO`, `BaseIO`, `EIO`, `EST`, `ST`, `Task`, and `System` except
  `System.Platform.{numBits, getNumBits, numBits_eq}`), closed attributes,
  deriving, and `set_option` rules, a dynamic fail-closed pure-spec tactic
  allowlist, and exact term/quotation guards (`include_str`, `by_elab`,
  `sorry`, debug/meta forms, and quotations).
- **`"resolve-imports"` (unpinned sysroot import-DAG discovery):**
  Imports requested sysroot modules with `trustLevel := 0`, `plugins := #[]`,
  and `loadExts := false` (no initializers or extension callbacks) and emits
  the sorted compiled `.olean` import DAG so `cargo-anneal` can enforce
  `Init`/`Std`-only sysroot admission and partition the `{Init.Prelude,
  Init.Core}` foundation closure in unpinned host mode.
- **`"preflight"` (foundation-parser syntactic admission before compilation):**
  Lean elaboration is Turing-complete and effectful: commands such as `#eval`
  and tactics/terms such as `run_tac`, `by_elab`, `native_decide`, and
  `include_str` can execute arbitrary code or read host files during
  compilation, while attributes such as `@[implemented_by]` and `@[extern]`
  alter code generation without appearing in kernel proof terms. `"preflight"`
  parses every Anneal repository `.lean` source using `Parser.parseHeader` and
  `Parser.parseCommand`—without elaborating the inspected commands—against the
  authenticated `foundation-lock.json` parser environment. Building this
  environment executes authenticated foundation initializers and parser
  extensions, which belong to the runtime TCB. Preflight enforces a closed,
  role-aware `SyntaxNodeKind` allowlist (`allowedTrustedSyntaxKinds` for
  tactic-free `trusted/` specifications and `allowedTheorySyntaxKinds` for
  `theory/` and `correspondence/` proofs) together with closed attribute and
  identifier grammars, and extracts each `Trusted` module's
  `-- anneal-trust-tier: <tier>` directive before `lean` compiles any file.
- **`"correspondence-preflight"` (Pass 2 compile-environment syntactic
  admission):**
  Pass 2 modules (`trusted/correspondence/` and `correspondence/`) compile
  against `vendor/lean-miri`, which transitively imports `Lean` and `Std` and
  registers additional parser syntax (for example `throwError` ->
  `Lean.termThrowError__`, `m!` -> `Lean.termM!_`, and vendor tactic `elab`s)
  that would parse as ordinary function applications under the foundation-only
  parser. Before compiling any Pass 2 module, `"correspondence-preflight"`
  loads the Pass 2 union compile environment (authenticated `foundation`, Pass
  1 `trusted/`, compiled untrusted Pass 1 `theory/`, and SHA-256-pinned
  `vendorMiri`, with `loadExts := true`, `level := .private`, and
  `enableInitializersExecution`), checks closed `CorrOrigin` module
  classification, and parses every Pass 2 source file against that parser
  environment under the same closed
  `allowedTrustedSyntaxKinds`/`allowedTheorySyntaxKinds` allowlists. Because
  `level := .private` enables runtime `[init]` phases and `loadExts := true`
  runs `finalizePersistentExtensions` -> `runInitAttrs` and
  `KeyedDeclsAttribute.ofOLeanEntry` (`evalConstCheck`), importing this
  environment executes pinned vendored `[init]` initializers (which can also
  register user-defined environment extensions), evaluates pinned vendored
  tactic `elab`s, and deserializes compiled Pass 1 `theory/` extension data
  inside the inspector process. `anneal-audit` executes
  `"correspondence-preflight"` inside an isolated OS-level `bwrap` sandbox
  (read-only toolchain, staged sources, and compiled libraries, with writes
  restricted to an isolated per-request output directory) alongside human
  review of pinned vendored and patched compile-time code against vendored
  compile-time and preflight side effects, while Pass 1's closed attribute
  allowlist restricts `theory/` `.olean`s to plain-data extension entries. Both
  `"preflight"` and `"correspondence-preflight"` track lexical
  `namespace`/`section`/`end`/`open` scopes and fail closed if any `namespace`
  or namespaced declaration enters—or any `open` has any candidate resolution
  (across every prefix of `currNamespace` including root and every
  conservatively tracked open namespace, regardless of whether an unimported
  decoy namespace exists in the union parser environment) matching—a namespace
  registering scoped entries in any `ScopedEnvExtension` (including scoped
  syntax, notations, macros, elaborators, instances, and attributes).
- **`"audit"` (Pass 1 repository `.olean` inspection and kernel replay):**
  Loads the compiled `trusted/lean/` and `theory/` `.olean` files with
  `trustLevel := 0`, `plugins := #[]`, and `loadExts := false` (skipping module
  initializers and persistent extension-state reconstruction callbacks). It
  partitions all loaded modules into `RepoOrigin` (`.foundation | .repo role`),
  verifies `.olean` header imports (`RepoOrigin.importViolation?`) and kernel
  declaration edges (`RepoOrigin.edgeViolation?`), `Trusted` namespace hygiene,
  the foundation axiom allowlist, core weakest-precondition and canary theorem
  non-backsliding (`verifyMirWpCoreTheorems`), and fresh kernel replay of every
  repository constant against `foundation-lock.json`
  (`base.toKernelEnv.replay`).
- **`"correspondence-audit"` (Pass 2 MIR correspondence and `lean-miri` full
  standalone kernel replay and cone audit):**
  Loads `Trusted.Correspondence`, `Anneal.MirCorrespondenceProof`, and the
  183-module `Miri.Interpreter.ExecutionMachine` closure at `trustLevel := 0`
  with `plugins := #[]` and `loadExts := false`. It classifies every loaded
  module into a closed partition (`CorrOrigin`), validates `.vendorMiri` and
  `.repo` inventory/origin integrity, enforces `Trusted`/`Anneal` namespace
  isolation and `CorrOrigin` import/edge separation, rejects any `axiom`,
  `unsafe`, quotient primitive, missing body, direct `sorryAx`, or direct
  compiler-reflection reference (`Lean.ofReduceBool`, `Lean.ofReduceNat`,
  `Lean.trustCompiler`, `Lean.reduceBool`, `Lean.reduceNat`) in `.vendorMiri`,
  replays EVERY non-`isPartial` `.vendorMiri` declaration from scratch through
  the standalone Lean kernel onto the authenticated `.foundation` and
  `.sysrootFoundation` base on every run (cold build and cache hit alike),
  replays all repository declarations (including `trusted/correspondence/` and
  `correspondence/`) directly on top of that replayed vendor kernel
  environment, checks that the 36-root `Miri.Interpreter.ExecutionMachine` cone
  and correspondence cone are free of `unsafe`, `partial`, `.vendorMiri`
  `opaque`, and unapproved axioms, and verifies all 25 Pass 2 correspondence,
  wiring, `AllowedStep` soundness, byte-codec, and `PurePanicHooks` claims plus
  reference-evaluator independence checks.
- **`"target-export"` (isolated structural proof-artifact exporter):**
  Runs in a dedicated sandboxed child process with no write access to the
  verdict output of `"target-audit"`. It imports the compiled target artifacts
  at `trustLevel := 0` with `loadExts := false`, validates cached `Name.hash`,
  `Level.data`, and `Expr.data` words on every exported proof constant, and
  emits a pure structural DAG JSON stream (`names`, `levels`, `exprs`,
  `modules`, `compilerOverrides`) containing zero heap pointers and zero cached
  metadata words.
- **`"target-audit"` (external target crate verification):**
  Loads only the trusted/preflighted non-proof artifacts (`foundation`,
  `libraries`, and non-`Proof` target roles) with `trustLevel := 0`,
  `plugins := #[]`, and `loadExts := false`, never opening or mapping any
  untrusted authored `Proof` `.olean` in the verdict-producing process. Proof
  declarations are reconstructed fresh from the `"target-export"` structural
  JSON stream using safe Lean constructors (recomputing all cached metadata).
  It verifies `TargetOrigin.allows` over compiled declaration edges, reconciles
  diamond theorem exports across `library-lock.json`, validates cached
  `Name.hash`/`Level.data`/`Expr.data` words before replaying all logically
  reached declarations and alternate proofs onto `foundation-lock.json`, checks
  definitional equality of both `Expected` and the submitted proof theorem
  against the canonical `CrateTheorem`/`UnitTheorem` kernel application, and
  rejects `@[implemented_by]`, `@[extern]`, and `@[csimp]` metadata on logically
  reached declarations authored by target modules (`Proof` modules via
  `proofExport.overrides` and other non-foundation/non-library modules via
  `collectModuleCompilerOverrides`), plus any authored `@[export]`,
  `@[init]`/`@[builtin_init]`, `@[cpass]`, `ConstantFold`, or
  `postponedCompileDeclsExt` entry in those modules. These checks read the
  serialized entries of every `.olean*` and `.ir*` part that the importer loads
  for a module, with `loadExts := false` and without `ofOLeanEntry`. The
  repository `"audit"` and `"correspondence-audit"` passes apply all nine checks
  to `.repo` modules.
- **`"target-session"` (multi-obligation target verification):**
  Runs multiple `"target-audit"` obligations inside one Lean process sharing a
  single imported `foundation` base (`PrefixEnv.baseModData` / `baseKenv`) and
  a monotone `PrefixEnv` cache of kernel-replayed prefix declarations
  (`.library`, `Trusted.*` models, and bundled `Anneal.*` theory modules). Every
  obligation still runs all incumbent role-graph, DAG, inventory,
  compiler-override, cached-metadata, alternate-proof, canonical-root, and
  reach-scoped lint checks, isolates on strict foundation/prefix mismatch or
  suffix-vs-prefix homonyms, and replays suffix declarations onto a fresh
  per-obligation branch without ever calling `freeRegions`.

## Module origin partitions and authority relations

Every kernel constant `c` has a unique defining module (`origin env c`, read
directly from `env.getModuleIdxFor? c` in the `.olean`), including
compiler-generated constructors, recursors (`rec`, `casesOn`, `recOn`,
`noConfusion`, `below`, `brecOn`), projections, pattern matchers (`match_1`),
equation lemmas (`eq_1`), and `where`/`private` helpers. Each audit pass maps
defining modules into a closed origin sum type equipped with an explicit, total,
pure authority check over kernel declaration edges (`RepoOrigin.edgeViolation?`,
`CorrOrigin.edgeViolation?`, and `TargetOrigin.edgeViolation?`). The repository
passes also check compiled `.olean` header imports with
`RepoOrigin.importViolation?` and `CorrOrigin.importViolation?`:

- **Pass 1 (`RepoOrigin`):** `.foundation` (`foundation-lock.json`) and
  `.repo (.trusted .vetted | .trusted (.candidate f) | .theory)`.
  `library-lock.json` is never admitted in repository audits.
- **Pass 2 (`CorrOrigin`):** `.foundation`, `.sysrootFoundation` (authenticated
  sysroot `{Init,Std,Lean}*`), `.vendorMiri` (`UPSTREAM_PIN.json`), and
  `.repo role`.
- **Target Pass (`TargetOrigin`):** `.foundation`, `.library`
  (`library-lock.json`, replayed onto `foundation` when logically reached), and
  `.source role` (`TargetRole`).
-/

open Lean

namespace TrustedBoundary

/-- Dispatch a repository or target inspection request. -/
def run (j : Json) : IO Json := do
  let mode ← field (α := String) j "mode"
  let sysrootStr ← field (α := String) j "sysroot"
  match mode with
  | "headers" =>
    initHermeticSearchPath sysrootStr
    let sources ← field (α := Array (String × String)) j "sources"
    let headers ← sources.mapM fun (n, p) => inspectHeader n.toName p
    return Json.mkObj [("headers", .arr headers)]
  | "vendor-headers" =>
    initHermeticSearchPath sysrootStr
    let sources ← field (α := Array (String × String)) j "sources"
    let headers ← sources.mapM fun (n, p) => inspectVendorHeader n.toName p
    return Json.mkObj [("headers", .arr headers)]
  | "spec-preflight" =>
    let foundation ← names j "foundation"
    initHermeticSearchPath sysrootStr
    preflightSpecs j foundation
  | "resolve-imports" =>
    initHermeticSearchPath sysrootStr
    let mods ← names j "modules"
    let env ← importCorrEnv mods
    let entries := (env.header.modules.zip env.header.moduleData).qsort
      fun (m₁, _) (m₂, _) => m₁.module.toString < m₂.module.toString
    let sortedGraph := Json.mkObj <| entries.toList.map fun (m, d) =>
      (m.module.toString, toJson d.imports)
    return Json.mkObj [("graph", sortedGraph)]
  | "preflight" =>
    let foundation ← names j "foundation"
    let foundationSet : NameSet := .ofList foundation.toList
    initHermeticSearchPath sysrootStr
    let env ← importEnv j foundation true
    validateGraph j env
    let scopedNamespaces ← collectScopedExtensionNamespaces env
    let scopedPrefixes := collectScopedNamespacePrefixes scopedNamespaces
    let (baseTiers, reservedModules) ←
      inspectPreflightBaseSources j scopedNamespaces scopedPrefixes env
        foundationSet
    let sources ← field (α := Array (String × String)) j "sources"
    -- Set only by Pass 1 (see `localSemireducibleAllowlist`).
    let allowLocalSemireducible ← field (α := Bool) j "allowLocalSemireducible"
    let inspected ←
      sources.mapM fun (n, p) =>
        inspectSource scopedNamespaces scopedPrefixes env n.toName p
          (allowLocalSemireducible := allowLocalSemireducible)
    checkPreflightTierImports inspected foundationSet baseTiers reservedModules
    return Json.mkObj [
      ("headers", .arr (inspected.map InspectedSource.renderJson)),
      ("graph", graph env)]
  | "correspondence-preflight" =>
    let foundation ← names j "foundation"
    let spRaw ← field (α := Array String) j "searchPath"
    initHermeticSearchPath sysrootStr (spRaw.toList.map System.FilePath.mk)
    preflightCorrespondence j sysrootStr foundation
  | "audit" =>
    let foundation ← names j "foundation"
    initHermeticSearchPath sysrootStr
    let trusted ← names j "trusted"
    let theory ← names j "theory"
    let arts ← artifacts j
    let expectedIsMod ← parseModuleIsModule j (trusted ++ theory)
    validateRepoArtifactsPreImport arts (trusted ++ theory) expectedIsMod
    let env ← importEnv j (foundation ++ trusted ++ theory)
    audit j env foundation trusted theory expectedIsMod
  | "target-export" =>
    let foundation ← names j "foundation"
    initHermeticSearchPath sysrootStr
    targetExport j foundation
  | "target-audit" =>
    let foundation ← names j "foundation"
    initHermeticSearchPath sysrootStr
    targetAudit j foundation
  | "target-session" =>
    let foundation ← names j "foundation"
    initHermeticSearchPath sysrootStr
    targetSession j foundation
  | "correspondence-audit" =>
    let foundation ← names j "foundation"
    let spRaw ← field (α := Array String) j "searchPath"
    initHermeticSearchPath sysrootStr (spRaw.toList.map System.FilePath.mk)
    auditCorrespondence j sysrootStr spRaw foundation
  | _ => throw <| IO.userError s!"unknown inspector mode {mode}"

end TrustedBoundary

/-- Run the inspector via `lean --run` (either directly on
`TrustedBoundary.lean` or through a thin `import TrustedBoundary` runner with
precompiled `TrustedBoundary.olean`), writing a JSON envelope to `<res.json>`
and returning exit code `0` (success), `1` (policy rejection), or `2`
(operational failure). -/
def main (args : List String) : IO UInt32 := do
  let [request, output] := args
    | IO.eprintln "expected request and result files"; return 2
  try
    let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile request)
    let mode := (j.getObjValAs? String "mode").toOption.getD ""
    let result ← TrustedBoundary.run j
    let payload := Json.mkObj [("ok", toJson true), ("result", result)]
    -- Use compact JSON for `"target-export"` DAG pools so large proof
    -- modules stay compact and fast across the process boundary.
    IO.FS.writeFile output <|
      if mode == "target-export" then payload.compress else payload.pretty
    return 0
  catch error =>
    let message := error.toString
    let category :=
      if message.startsWith "policy:" then "policy" else "operational"
    IO.FS.writeFile output <|
      (Json.mkObj [
        ("ok", toJson false), ("category", toJson category),
        ("message", toJson message)]).pretty
    IO.eprintln message
    return if category == "policy" then 1 else 2
