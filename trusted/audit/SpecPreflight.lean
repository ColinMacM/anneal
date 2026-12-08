-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean.Elab.Import
import Lean.Elab.Term
import Lean.Parser.Tactic
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr
import Lean.Util.PtrSet

/-!
# Runtime Target Preflight and Module Index (`SpecPreflight.lean`)

Provides the minimal runtime Lean surface needed by `cargo-anneal` on Lean
`v4.35.0+` (where target theorem auditing runs exclusively through the
pure-Rust Universal NDJSON Comparator `5a`/`5b`/`5c` backed by `nanoda_bin` and
`con-ron`, so no Lean process ever produces the verdict and no `Proof` `.olean`
is ever loaded outside the sandboxed `5b` exporter):

- **`"headers"` (target import discovery before elaboration):**
  Parses only module `prelude`/`module`/`import` headers via
  `Parser.parseHeader`, admitting Lean 4 `module`-system headers across target
  roles (`import all` confined to `Anneal.NatBitwise` on
  `Init.Data.Nat.Bitwise.Basic`) and rejecting `Lean.*`/`Lake.*` and disallowed
  `meta` imports.
- **`"spec-preflight"` (target specification syntactic admission):**
  Parses every `TargetRole::Specification` source against the authenticated
  `Init` + `Std` parser environment (`trustLevel := 0`, `plugins := #[]`,
  `extensions := true` for foundation parser tables, zero target `.olean`s
  loaded, zero command elaboration), enforcing a closed 14-command allowlist,
  arity-independent fail-closed modifiers, resolved lexical scope tracking
  across all five `open` forms, closed attributes, deriving, `set_option`, and
  declaration-root rules, a dynamic fail-closed pure-spec tactic allowlist,
  and exact term/quotation guards.
- **`"resolve-imports"` (unpinned sysroot import-DAG discovery):**
  Imports requested `Init`/`Std` sysroot modules with `trustLevel := 0`,
  `plugins := #[]`, and `loadExts := false` and emits the sorted compiled
  `.olean` import DAG for unpinned host admission.
- **`"sysroot-consts"` (authenticated sysroot constant-to-module index):**
  Imports the already-admitted `Init`/`Std` sysroot closure with
  `trustLevel := 0`, `plugins := #[]`, and `loadExts := false` (zero target
  `.olean`s loaded) and emits `[moduleName, [constName, ...]]` entries for
  pure-Rust Action `5c` `moduleIdentities` provenance and the clean-sysroot
  content pinning of every sysroot-named constant.
- **`"target-consts"` (retained non-`Proof` target module index):**
  Imports the admitted sysroot closure plus the compiled `Model`, `Capture`,
  `Specification`, and `Expected` `.olean`s (never a `Proof` `.olean`) with
  `trustLevel := 0`, `plugins := #[]`, and `loadExts := false` after
  validating each target `.olean*` sequence before import, validates companion
  `.olean*` inventories and every serialized `Lean.aliasExtension` entry across
  all `.olean*`/`.ir*` parts and `"targetRoles"`, and emits each target
  module's exact constant inventory from its own `ModuleData` (so Action `5c`
  attributes compiler-generated constants to their defining module), paired
  `p._unsafe_rec` auxiliaries, and `@[implemented_by]`, `@[extern]`, and
  `@[csimp]` subjects across all serialized parts.

Repository Pass 1 (`"preflight"`, `"audit"`) and Pass 2 (`lean-miri`
`"correspondence-preflight"`, `"correspondence-audit"`) offline checks remain
isolated in `trusted/audit/TrustedBoundary.lean` and are never compiled or
executed during `v4.35.0+` target verification.
-/

open Lean

namespace SpecPreflight

/-! ## JSON IPC and sysroot parser-environment helpers -/

/-- Throw a policy-rejection error prefixed with `"policy:"` (exit code 1). -/
def fail (message : String) : IO α :=
  throw <| IO.userError s!"policy:{message}"

/-- Extract and deserialize required field `key` from JSON object `j`. -/
def field [FromJson α] (j : Json) (key : String) : IO α :=
  IO.ofExcept <| j.getObjValAs? α key

/-- Extract an array of dot-separated Lean `Name`s from JSON field `key`. -/
def names (j : Json) (key : String) : IO (Array Name) := do
  return (← field (α := Array String) j key).map String.toName

/-- Build the explicit module-to-artifact map (`NameMap ImportArtifacts`) from
`"artifacts"`, rejecting duplicate module entries. -/
def artifacts (j : Json) : IO (NameMap ImportArtifacts) := do
  let entries ← field (α := Array (String × Array (Array String))) j "artifacts"
  entries.foldlM (init := {}) fun acc (n, parts) => do
    let modName := n.toName
    if (acc.find? modName).isSome then
      fail s!"duplicate artifact module {n}"
    return acc.insert modName
      (.ofArrays (parts.map (·.map System.FilePath.mk)))

/-- Serialize the compiled module header import DAG of `env` as JSON. -/
def graph (env : Environment) : Json :=
  Json.mkObj <|
    (env.header.modules.zip env.header.moduleData).toList.map fun (m, d) =>
      (m.module.toString, toJson d.imports)

/-- Verify every `(k, ci)` entry in `env.checked.get.constants` satisfies
`!k.isAnonymous && !ci.name.isAnonymous && k == ci.name`. -/
def verifyCheckedEnvKeys (env : Environment)
    (ctx : String := "environment") : IO Unit := do
  for (k, ci) in env.checked.get.constants do
    if k.isAnonymous || ci.name.isAnonymous || k != ci.name then
      fail s!"mismatched checked environment key {k} for {ci.name} in {ctx}"

/-- Verify module/data header alignment and checked-environment keys on an
imported `Environment` and disable exporting. -/
def finalizeImportedEnv (env : Environment) : IO Environment := do
  unless env.header.modules.size == env.header.moduleData.size do
    throw <| IO.userError "module/data array alignment failure"
  verifyCheckedEnvKeys env "imported environment"
  return env.setExporting false

/-- Import `roots` from the explicit artifact map in `j` at `trustLevel := 0`
with `plugins := #[]` and `level := .private`.

- In `"spec-preflight"`, `extensions := true` loads the authenticated `Init` +
  `Std` sysroot's parser extensions and initializers (`trustLevel := 0`, zero
  target `.olean`s). Parsing specification commands never elaborates them,
  and this imported sysroot parser code is trusted.
- In `"sysroot-consts"` and `"target-consts"`, `extensions := false` skips
  module initializers and extension callbacks so only compiled `.olean`
  headers and constant-to-module indices are read.
  https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Environment.lean -/
def importEnv (j : Json) (roots : Array Name)
    (extensions := false) : IO Environment := do
  let arts ← artifacts j
  if extensions then unsafe enableInitializersExecution
  let env ← importModules
    (roots.map fun n => { module := n, importAll := true }) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := extensions)
    (level := .private) (arts := arts)
  finalizeImportedEnv env

/-- Import `roots` at `trustLevel := 0` with `plugins := #[]` and
`loadExts := false` using the configured sysroot search path
(`"resolve-imports"`). -/
def importSysrootEnv (roots : Array Name) : IO Environment := do
  let env ← importModules
    (roots.map fun n => { module := n, importAll := true }) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false)
    (level := .private)
  finalizeImportedEnv env

/-- Verify that the import DAG recorded in the `.olean` headers of `env` is
identical to the admitted `"graph"` from `"headers"` or `"resolve-imports"`. -/
def validateGraph (j : Json) (env : Environment) : IO Unit := do
  let expected ← field (α := Json) j "graph"
  unless graph env == expected do
    fail "compiled module/import DAG differs from admitted DAG"

/-- Initialize `Lean.searchPathRef` from `leanSysroot` and explicit staged
directories `sp`, ignoring ambient `LEAN_PATH` (which is used only to bootstrap
the precompiled `SpecPreflight.olean` module). -/
def initHermeticSearchPath (leanSysroot : System.FilePath)
    (sp : SearchPath := ∅) : IO Unit := do
  searchPathRef.set (sp ++ (← getBuiltinSearchPath leanSysroot))

/-! ## Header and specification syntactic preflight -/

/-- Lists the module header syntax kinds permitted in target source files.
`moduleTk`, `public`, and `all` are permitted syntactically so `inspectHeader`
and `validateTargetImports` can enforce role-scoped module and import-modifier
policies (`meta` remains excluded at the syntax-kind level). -/
def allowedHeaderKinds : List Name := [
  ``Parser.Module.header, ``Parser.Module.moduleTk, ``Parser.Module.prelude,
  ``Parser.Module.import, ``Parser.Module.public, ``Parser.Module.all]

/-- Lists the base pure tactic syntax kinds inherited by
`allowedSpecTacticKinds`. -/
def allowedTheoryTacticKinds : List Name := [
  ``Parser.Term.byTactic, ``Parser.Term.binderTactic,
  `Lean.Parser.Tactic.apply, `Lean.Parser.Tactic.cases,
  `Lean.Parser.Tactic.change, `Lean.Parser.Tactic.constructor,
  `Lean.Parser.Tactic.decide, `Lean.Parser.Tactic.dsimp,
  `Lean.Parser.Tactic.elimTarget, `Lean.Parser.Tactic.exact,
  `Lean.Parser.Tactic.first, `Lean.Parser.Tactic.induction,
  `Lean.Parser.Tactic.inductionAlt, `Lean.Parser.Tactic.inductionAltLHS,
  `Lean.Parser.Tactic.inductionAlts, `Lean.Parser.Tactic.injection,
  `Lean.Parser.Tactic.intro, `Lean.Parser.Tactic.left,
  `Lean.Parser.Tactic.location, `Lean.Parser.Tactic.locationHyp,
  `Lean.Parser.Tactic.optConfig, `Lean.Parser.Tactic.paren,
  `Lean.Parser.Tactic.refine, `Lean.Parser.Tactic.revert,
  `Lean.Parser.Tactic.right, `Lean.Parser.Tactic.rwRule,
  `Lean.Parser.Tactic.rwRuleSeq, `Lean.Parser.Tactic.rwSeq,
  `Lean.Parser.Tactic.simp, `Lean.Parser.Tactic.simpLemma,
  `Lean.Parser.Tactic.subst, `Lean.Parser.Tactic.tacticHave__,
  `Lean.Parser.Tactic.tacticLet__, `Lean.Parser.Tactic.«tacticNomatch_,,»,
  `Lean.Parser.Tactic.tacticRepeat_, `Lean.Parser.Tactic.tacticRfl,
  `Lean.Parser.Tactic.tacticSeq, `Lean.Parser.Tactic.tacticSeq1Indented,
  `Lean.Parser.Tactic.«tactic_<;>_», `Lean.Parser.Tactic.unfold,
  `tacticFunext___]

/-- Return `true` if `id` is a non-anonymous user-written identifier with
non-empty string components, no macro scopes, and no `_root_` namespace
escape. -/
def isValidSourceIdent (id : Name) : Bool :=
  !id.isAnonymous &&
    !id.hasMacroScopes && id.eraseMacroScopes == id &&
    !id.toString.isEmpty &&
    id.components.all fun
      | .str .anonymous seg => !seg.isEmpty && seg != "_root_"
      | _ => false

/-- Validate a parsed module header syntax tree against `allowedHeaderKinds`
without allowing missing recovery placeholders or malformed identifiers. -/
partial def inspectHeaderSyntax (s : Syntax) (requirePrelude := false) :
    IO Unit := do
  match s with
  | .missing => fail "unexpected missing syntax node"
  | .atom _ _ => pure ()
  | .ident _ _ val _ =>
    unless isValidSourceIdent val do
      fail s!"invalid identifier {val}"
  | .node _ k args =>
    unless k == nullKind || allowedHeaderKinds.contains k do
      fail s!"unsupported syntax kind {k}"
    -- `Parser.Module.header` is `$[module]? $[prelude]? $imports*`, so
    -- `args[1]` is the optional `prelude` wrapped in a `nullKind` node.
    if requirePrelude && k == ``Parser.Module.header then
      unless !(args[1]?.map Syntax.getArgs |>.getD #[]).isEmpty do
        fail "missing explicit `prelude` in module header"
    for child in args do
      inspectHeaderSyntax child requirePrelude


/-- Return all candidate namespaces or qualified targets that `id` can resolve
to from `(currNs, openDecls)` (including `OpenDecl.explicit aliasId target`
alias expansions from `export` and `open renaming`).

Checking every candidate—instead of stopping at the innermost existing
namespace in the union `parserEnv` as `resolveNamespaceUsingScope?` does—closes
decoy-namespace shadowing when an unimported module declares a namespace with
the same suffix as a forbidden namespace. -/
def candidateOpenNamespaces (currNs : Name) (openDecls : List OpenDecl)
    (id : Name) : List Name :=
  let rec scopeCandidates : Name → List Name
    | .anonymous => [id.replacePrefix rootNamespace .anonymous]
    | ns@(.str p _) => (ns ++ id) :: scopeCandidates p
    | _ => []
  let baseCands := scopeCandidates currNs
  let simpleCands := openDecls.filterMap fun
    | OpenDecl.simple ns _ => some (ns ++ id)
    | _ => none
  let expandExplicit (inputs : List Name) : List Name :=
    openDecls.foldl (init := inputs) fun acc od =>
      match od with
      | OpenDecl.explicit aliasId target =>
        let hits := inputs.filterMap fun cand =>
          if cand == aliasId then some target
          else if aliasId.isPrefixOf cand then
            some (target ++ cand.replacePrefix aliasId .anonymous)
          else none
        acc ++ hits
      | _ => acc
  let rec expandFixpoint : Nat → List Name → List Name
    | 0, cur => cur
    | fuel + 1, cur =>
      let next := (expandExplicit cur).eraseDups
      if next.length == cur.length then cur
      else expandFixpoint fuel next
  expandFixpoint (openDecls.length + 1) (baseCands ++ simpleCands).eraseDups

/-- Lexical scope frame tracked by `parseAndInspectCommands`, mirroring Lean's
`Elab.Command.Scope` (`header`, `currNamespace`, `openDecls`) so
`Parser.parseCommand` sees the same lexical namespace and `open` context as
compilation while preflight rejects activating any namespace in
`scopedNamespaces`. -/
structure ParseScope where
  header : String
  currNamespace : Name
  openDecls : List OpenDecl
  deriving Inhabited

/-- Record `export` aliases created in namespace `exportNs` onto every frame
of `scopes` under their absolute exported name `exportNs ++ aliasId` so
`export` aliases survive `section ... end`, `namespace ... end` (including
nested partial closes followed by reopening or `open`), `... in ...`, and
`mutual ... end`. -/
def persistExportsAcrossScopes (exportNs : Name) (exported : List OpenDecl)
    (scopes : List ParseScope) : List ParseScope :=
  if exported.isEmpty then scopes
  else
    let qualified := exported.map fun
      | OpenDecl.explicit aliasId target =>
        OpenDecl.explicit (exportNs ++ aliasId) target
      | other => other
    scopes.map fun s =>
      { s with openDecls := qualified ++ s.openDecls }

/-- Compose the names of up to the innermost `n` scopes in `ss`, truncating at
an unnamed scope, matching `Lean.Elab.Command.nameOfScopes`. -/
def nameOfParseScopes : List ParseScope → Nat → Name
  | _, 0 => .anonymous
  | [], _ => .anonymous
  | s :: ss, n + 1 =>
    if s.header == "" then .anonymous
    else .str (nameOfParseScopes ss n) s.header

/-- Extract the user-supplied declaration identifier from an allowlisted
`Parser.Command.declaration` syntax node, if present. -/
def declarationIdent? (stx : Syntax) : Option Name :=
  let decl := stx[1]
  if decl.getKind == ``Parser.Command.instance then
    if decl[3].isNone then none else some decl[3][0][0].getId
  else
    some decl[1][0].getId

/-- Return `true` iff `moduleName` belongs to the `Trusted` root namespace. -/
def isTrustedModuleName (moduleName : Name) : Bool :=
  moduleName == `Trusted || moduleName.getRoot == `Trusted

/-- Return `true` iff `moduleName` belongs to the bundled `Anneal` theory
namespace (`Anneal` or `Anneal.*`). -/
def isAnnealModuleName (moduleName : Name) : Bool :=
  moduleName == `Anneal || moduleName.getRoot == `Anneal

/-- Foundation modules that `Anneal.NatBitwise` may open via `import all` in
Lean 4 `module` mode. -/
def allowedTheoryImportAllModules : List Name :=
  [`Init.Data.Nat.Bitwise.Basic]

/-- Pure-signature debug, pointer-identity/reference-count inspection,
dynamic-library loading, and file-embedding identifiers rejected explicitly in
`"spec-preflight"`, closing `Init/Util.lean`'s `lean_dbg_*` and
`lean_ptr_addr`/`lean_is_exclusive_obj` externs (`withPtrAddr`, `withPtrEq`,
`withPtrEqDecEq`), `Lean.LoadDynlib` / `loadDynlib` / `loadPlugin`, and
`includeStr`. -/
def forbiddenPureIdentifiers : List Name := [
  `dbgTrace, `dbgTraceVal, `dbgTraceIfShared,
  `dbgStackTrace, `dbgStackTraceIf, `dbgSleep,
  `lean_dbg_trace, `lean_dbg_trace_if_shared,
  `lean_dbg_stack_trace, `lean_dbg_sleep,
  `withPtrAddr, `withPtrEq, `withPtrEqDecEq,
  `ptrAddrUnsafe, `withPtrAddrUnsafe, `withPtrEqUnsafe,
  `ptrEq, `ptrEqList, `isExclusiveUnsafe,
  `lean_ptr_addr, `lean_is_exclusive_obj,
  `loadDynlib, `loadPlugin,
  `lean_load_dynlib, `lean_load_plugin,
  `lean_dynlib_load, `lean_dynlib_get, `lean_dynlib_symbol_run_as_init,
  `includeStr]

/-- Root namespaces forbidden in pure source preflight and specifications (`IO`,
`BaseIO`, `EIO`, `EST`, `ST`, `Task`, `System`, `Lake`, plus `Lean` in
specifications). -/
def forbiddenPureRootNamespaces : List Name := [
  `Lake, `IO, `BaseIO, `EIO, `EST, `ST, `Task, `System]

/-- Sub-namespaces exposing filesystem, system, UV event-loop, dynamic
library loading, or metaprogramming/syntax construction primitives beneath
otherwise-admitted roots (`Init`, `Std`, `Lean`). -/
def forbiddenSysUvPrefixes : List Name := [
  `Init.System, `Init.Dynamic, `Dynamic, `TypeName, `TypeNameData,
  `Std.Internal.UV, `Internal.UV, `Std.Async, `Std.Http, `Std.Sync,
  `Std.Net, `Std.Time,
  `Lean.LoadDynlib, `Lean.loadDynlib, `Lean.loadPlugin, `Lean.Dynlib,
  `Dynlib,
  `Lean.Syntax, `Lean.TSyntax, `Lean.TSyntaxArray, `Lean.SourceInfo,
  `Lean.SyntaxNodeKind, `Lean.mkAtom, `Lean.mkIdent, `Lean.mkNode,
  `Lean.mkCIdent, `Lean.mkCIdentFrom, `Lean.mkNullNode,
  `Lean.Name, `Lean.NameMap, `Lean.NameSet,
  `Lean.Macro, `Lean.Elab, `Lean.Meta, `Lean.Core, `Lean.Parser,
  `Lean.Environment, `Lean.Compiler, `Lean.Internal,
  `Lean.ConstantInfo, `Lean.Expr, `Lean.Level, `Lean.Exception, `Lean.Eval,
  `Lean.MonadEnv, `Lean.EnvExtension, `Lean.SimplePersistentEnvExtension,
  `Lean.PersistentEnvExtension, `Lean.ScopedEnvExtension,
  `Lean.AttributeImpl, `Lean.registerBuiltinAttribute]

/-- Strip all leading `_root_` prefixes from `n`. -/
partial def stripLeadingRootPrefix (n : Name) : Name :=
  if n == rootNamespace then .anonymous
  else if rootNamespace.isPrefixOf n then
    stripLeadingRootPrefix (n.replacePrefix rootNamespace .anonymous)
  else n

/-- Strip one leading `_private.<module>.<idx>` prefix (for any `Nat` index,
matching `CanonicalArena::parts_without_private` in `ndjson_comparator.rs`). -/
def stripOnePrivatePrefix (n : Name) : Name :=
  let rec go : Name → Option Name
    | .anonymous => none
    | .num p idx =>
      match go p with
      | some rest => some (.num rest idx)
      | none =>
        if p.getRoot == privateHeader then some .anonymous
        else none
    | .str p seg =>
      match go p with
      | some rest => some (.str rest seg)
      | none => none
  (go n).getD n

/-- Iteratively strip arbitrary leading `_root_` and `_private.<module>.<idx>`
prefixes from `n` until reaching a fixpoint (matching
`CanonicalArena::user_parts` in `ndjson_comparator.rs`). -/
partial def stripRootAndPrivatePrefixes (n : Name) : Name :=
  let s := stripLeadingRootPrefix n
  let p := stripOnePrivatePrefix (privateToUserName s)
  if p == s then s
  else stripRootAndPrivatePrefixes p

/-- Return `true` when `n` contains any empty `Name.str _ ""` component. -/
def hasEmptyStrComponent : Name → Bool
  | .anonymous => false
  | .str p s => s.isEmpty || hasEmptyStrComponent p
  | .num p _ => hasEmptyStrComponent p

/-- Return `true` when normalized constant or alias name `u` (after
`stripRootAndPrivatePrefixes`) is empty, embeds an empty `Name.str` component,
retains a malformed `_private` prefix without a numeric module separator, or
embeds a non-leading `_root_` component. -/
def hasMalformedRootOrPrivate (u : Name) : Bool :=
  u.isAnonymous || hasEmptyStrComponent u || isPrivateName u ||
    u.getRoot == privateHeader || u.components.any (· == rootNamespace)

/-- Return `true` when `n` (ignoring `_root_` and `_private` prefixes) names
`autoParam` (matching `CanonicalArena::is_auto_param_const`). -/
def isAutoParamConst (n : Name) : Bool :=
  stripRootAndPrivatePrefixes n == ``autoParam

/-- Return `true` when `n` (ignoring `_root_`) matches or is nested beneath a
forbidden I/O, `Init.System.*`, `Std.Internal.UV.*`, `Lean.LoadDynlib`, or
effectful root namespace. -/
def isForbiddenPureNamespace (n : Name) (banLeanRoot : Bool := false) : Bool :=
  let u := stripLeadingRootPrefix n
  let r := u.getRoot
  forbiddenPureRootNamespaces.contains r ||
    (banLeanRoot && r == `Lean) ||
    forbiddenSysUvPrefixes.any fun pre => u == pre || pre.isPrefixOf u

/-- Return `true` when imported module `m` belongs to `Lean.*`, `Lake.*`,
`Init.System.*`, `Init.Meta.*`, `Init.Dynamic.*`, `Std`, `Std.Internal`,
`Std.Async.*`, `Std.Http.*`, `Std.Sync.*`, `Std.Net.*`, `Std.Time.*`, or
`Std.Internal.UV.*`. -/
def isForbiddenPureImport (m : Name) : Bool :=
  let r := m.getRoot
  r == `Lean || r == `Lake ||
    m == `Init.System || (`Init.System).isPrefixOf m ||
    m == `Std.Internal.UV || (`Std.Internal.UV).isPrefixOf m ||
    m == `Init.Meta || (`Init.Meta).isPrefixOf m ||
    m == `Std || m == `Std.Internal ||
    m == `Std.Async || (`Std.Async).isPrefixOf m ||
    m == `Std.Http || (`Std.Http).isPrefixOf m ||
    m == `Std.Sync || (`Std.Sync).isPrefixOf m ||
    m == `Init.Dynamic || (`Init.Dynamic).isPrefixOf m ||
    m == `Std.Net || (`Std.Net).isPrefixOf m ||
    m == `Std.Time || (`Std.Time).isPrefixOf m

/-- Return `true` when a transitive sysroot library module `m` exposes `Lean.*`,
`Lake.*`, `Std` umbrella, `Std.Internal` umbrella, `Std.Internal.UV.*`,
`Std.Async.*`, `Std.Http.*`, `Std.Sync.*`, `Std.Net.*`, or `Std.Time.*`.
(`Init.System.*`, `Init.Meta.*`, and `Init.Dynamic.*` are excluded from this
transitive check because `Init` and `Init.Data.*` / `Std.Data.*` reach them
via pure helpers, whereas `isForbiddenPureImport` blocks direct imports and
`forbiddenSysUvPrefixes` blocks references.) -/
def isForbiddenTransitiveLibrary (m : Name) : Bool :=
  !(m == `Init.System || (`Init.System).isPrefixOf m ||
    m == `Init.Dynamic || (`Init.Dynamic).isPrefixOf m ||
    m == `Init.Meta || (`Init.Meta).isPrefixOf m) &&
    isForbiddenPureImport m

/-- Validate target module import edges (`"headers"` and `"spec-preflight"`):
- Non-module targets (`allowModule = false`) reject `import all` and
  non-exported imports unconditionally.
- Lean 4 `module` targets (`allowModule = true`) allow private
  (non-exported) imports across target roles, and permit `import all`
  strictly when `allowTheoryImportAll = true` (the `Anneal.NatBitwise` bridge
  module) and the imported module is in `allowedTheoryImportAllModules`.
- Every target rejects `Lean.*`/`Lake.*`, `Init.System.*`, and
  `Std.Internal.UV.*` imports, and any `isMeta` edge other than Lean 4's
  synthetic `!hasPrelude` `Init(isMeta = true)` paired with a non-meta
  `Init` edge. -/
def validateTargetImports (context : String) (imports : Array Import)
    (allowModule : Bool := false) (allowTheoryImportAll : Bool := false) :
    IO Unit := do
  let hasNonMetaInit := imports.any fun imp =>
    imp.module == `Init && !imp.isMeta
  for imp in imports do
    if imp.importAll then
      let ok := allowModule && allowTheoryImportAll &&
        allowedTheoryImportAllModules.contains imp.module
      unless ok do
        fail s!"import modifiers are unsupported in {context}"
    if !imp.isExported && !allowModule then
      fail s!"import modifiers are unsupported in {context}"
    if imp.isMeta then
      unless imp.module == `Init && hasNonMetaInit do
        fail s!"meta import {imp.module} is unsupported in {context}"
    if isForbiddenPureImport imp.module then
      fail s!"disallowed sysroot import {imp.module} in {context}"

/-- Read and validate a target source header (`"headers"`), admitting Lean 4
`module`-system headers across target modules while keeping `import all`
confined strictly to the bundled `Anneal.NatBitwise` bridge module. -/
def inspectHeader (moduleName : Name) (path : System.FilePath) : IO Json := do
  let text ← IO.FS.readFile path
  let ctx := Parser.mkInputContext text path.toString
  let (header, state, messages) ← Parser.parseHeader ctx
  if messages.hasErrors || state.recovering then
    fail s!"header parser error in {moduleName}"
  let isModule := Elab.HeaderSyntax.isModule header
  inspectHeaderSyntax header.raw (requirePrelude := false)
  let imports := Elab.HeaderSyntax.imports header
  validateTargetImports moduleName.toString imports
    (allowModule := isModule)
    (allowTheoryImportAll := moduleName == `Anneal.NatBitwise)
  return Json.mkObj [
    ("module", toJson moduleName),
    ("imports", toJson imports),
    ("isModule", toJson isModule)]

/-! ## Phase 1b: Specification syntactic preflight (`"spec-preflight"`) -/

/-- Closed 14-command allowlist permitted in `TargetRole::Specification`
modules. -/
def allowedSpecCommandKinds : List Name := [
  ``Parser.Command.declaration, ``Parser.Command.namespace,
  ``Parser.Command.section, ``Parser.Command.end,
  ``Parser.Command.universe, ``Parser.Command.variable,
  ``Parser.Command.open, ``Parser.Command.export,
  ``Parser.Command.mutual, ``Parser.Command.in,
  ``Parser.Command.attribute, ``Parser.Command.deriving,
  ``Parser.Command.set_option, ``Parser.Command.moduleDoc]

/-- Commands allowed on the left-hand side of `Command.in` inside a target
specification. -/
def allowedSpecInLhsKinds : List Name := [
  ``Parser.Command.open, ``Parser.Command.variable,
  ``Parser.Command.universe, ``Parser.Command.set_option,
  ``Parser.Command.attribute]

/-- Return `true` when `k` is allowed inside a `mutual` block or on the RHS of
`Command.in` inside a specification (the 14-command allowlist minus scoping and
nested `mutual`). -/
def isAllowedSpecNestedCommand (k : SyntaxNodeKind) : Bool :=
  allowedSpecCommandKinds.contains k &&
    ![``Parser.Command.namespace, ``Parser.Command.section,
      ``Parser.Command.end, ``Parser.Command.mutual].contains k

/-- Closed 7-declaration allowlist permitted inside `Parser.Command.declaration`
in specifications (`opaque`, `axiom`, `example`, and `coinductive` excluded). -/
def allowedSpecDeclarationKinds : List Name := [
  ``Parser.Command.definition, ``Parser.Command.abbrev,
  ``Parser.Command.theorem, ``Parser.Command.structure,
  ``Parser.Command.inductive, ``Parser.Command.classInductive,
  ``Parser.Command.instance]

/-- Non-empty modifier kinds permitted inside `Parser.Command.declModifiers`
in specifications (arity-independent fail-closed check). -/
def allowedSpecDeclModifierKinds : List Name := [
  ``Parser.Command.docComment, ``Parser.Term.attributes,
  ``Parser.Command.private, ``Parser.Command.protected,
  ``Parser.Command.noncomputable]

/-- Return `true` iff modifier kind `k` is allowed inside
`Parser.Command.declModifiers` for a specification (`isModule` additionally
permits `Parser.Command.public`). -/
def isAllowedSpecDeclModifierKind (isModule : Bool) (k : Name) : Bool :=
  allowedSpecDeclModifierKinds.contains k ||
    (isModule && k == ``Parser.Command.public)

/-- Modifier and fixpoint kinds unconditionally rejected anywhere in a
specification AST (`Parser.Term.scoped` closes `scoped instance` as well as
`@[scoped ...]`; `Parser.Command.public` is rejected in non-`module`
specifications by `inspectSpecSyntax` and declaration modifier checks). -/
def forbiddenSpecModifierKinds : List Name := [
  ``Parser.Command.meta, ``Parser.Command.unsafe,
  ``Parser.Command.partial,
  ``Parser.Term.unsafe, ``Parser.Term.scoped,
  `Lean.Parser.Termination.partialFixpoint,
  `Lean.Parser.Termination.coinductiveFixpoint,
  `Lean.Parser.Termination.inductiveFixpoint]

/-- Root namespaces forbidden in specification lexical scopes and references
(except `System.Platform.{numBits, getNumBits, numBits_eq}`). -/
def forbiddenSpecRootNamespaces : List Name :=
  `Lean :: forbiddenPureRootNamespaces

/-- Top-level namespaces reserved for the Lean kernel, standard library,
bundled model, and proof modules (`forbiddenSpecRootNamespaces` plus `Trusted`,
`Anneal`, `Proof`, and every `reservedKernelRoots` root, including `Init` and
`Std`). Target specifications may reference standard types (`Nat`, `String`,
etc.) in terms, but may never open `namespace <Root>` or declare constants
beneath them. -/
def forbiddenSpecDeclRootNamespaces : List Name :=
  forbiddenSpecRootNamespaces ++ [
    `Trusted, `Anneal, `Proof, `Expected, `Captured,
    `IncorrectnessCheck, `IncorrectnessExpected,
    `SpecPreflight, `TrustedBoundary, `Init, `Std,
    `Nat, `String, `Char, `Bool, `Int, `Int8, `Int16, `Int32, `Int64, `ISize,
    `UInt8, `UInt16, `UInt32, `UInt64, `USize, `BitVec, `Float, `Float32,
    `ByteArray, `Subarray, `Array, `List, `Option, `Sum, `Prod, `Fin, `Subtype,
    `Eq, `HEq, `Quot, `Classical, `LeanExport, `LeanIR, `Thunk, `Unit, `PUnit,
    `Empty, `PEmpty, `True, `False, `And, `Or, `Not, `Iff, `Exists, `Sigma,
    `PSigma, `Decidable, `Nonempty, `Ordering, `Rat, `Except, `EStateM, `StateM,
    `Specs]

/-- Identifier components forbidden anywhere in specification references,
dot-projections, `open`, and `export` declarations (`autoParam` evaluates a
stored `Lean.Syntax` tactic script during elaboration, bypassing syntactic
tactic inspection; `panic*`/`outOfBounds`/`sliceOrPanic` carry runtime panic
side effects; `repeatM` implements partial unbounded `while`/`repeat`
loops). -/
def forbiddenSpecIdentifierComponents : List String := [
  "autoParam", "panic", "panicCore", "panicWithPos", "panicWithPosWithDecl",
  "outOfBounds", "repeatM", "sliceOrPanic", "sorryAx"]

/-- Root-level and extern identifiers forbidden in specifications (`autoParam`
evaluates a stored `Lean.Syntax` tactic script during elaboration, bypassing
syntactic tactic inspection; `panic*` constants carry runtime panic side
effects; `sorryAx` directly constructs an unproven term; and
`forbiddenPureIdentifiers` covers debug, dynamic-library, and `includeStr`
externs). -/
def forbiddenSpecIdentifiers : List Name :=
  [`autoParam, `optParam, `sorryAx,
   `panic, `panicCore, `panicWithPos, `panicWithPosWithDecl] ++
    forbiddenPureIdentifiers

/-- Exact `System.Platform` declarations admitted in target specifications. -/
def allowedSystemPlatformDecls : List Name := [
  `System.Platform.numBits,
  `System.Platform.getNumBits,
  `System.Platform.numBits_eq]

/-- Simple attributes permitted inside `@[...]` in target specifications. -/
def allowedSpecSimpleAttrs : List Name := [
  `reducible, `semireducible, `irreducible, `inline, `match_pattern]

/-- Attribute names permitted in `attribute [-attr]` inside specifications. -/
def allowedSpecEraseAttrs : List Name := [
  `simp, `instance, `ext, `specialize,
  `reducible, `semireducible, `irreducible, `inline, `match_pattern]

/-- Typeclasses permitted in `deriving` clauses and `deriving instance` commands
inside target specifications. -/
def allowedSpecDerivingClasses : List Name := [
  `BEq, `DecidableEq, `Repr, `Inhabited, `Ord, `Hashable, `Nonempty]

/-- Pure non-tactic parser categories in `Init`/`Std`. Every other category
registered in `Parser.parserExtension` (including `tactic`, `conv`, `grind*`,
`sym_*`, `m*Pat`, `vcgenDischarge`, `stx`, `rawStx`, and future solver
categories) is treated as tactic-like and gated by `allowedSpecTacticKinds`. -/
def nonTacticSpecCategories : List Name := [
  `attr, `binderPred, `command, `doElem, `level, `prec, `prio,
  `structInstFieldDecl, `term]

/-- Pure `Init` specification, proof, and termination tactics permitted inside
`TargetRole::Specification` modules. Excludes `bv_decide`, `bv_check`,
`native_decide`, `decide_cbv`, `cbv`, `grind`, `rfl'`, `sorry`, `admit`,
`run_tac`, `sleep`, `dbg_trace`, `Tactic.{open,set_option}`, `conv`, `sym`,
`mvcgen`, and interactive suggestion tactics. -/
def allowedSpecTacticKinds : NameSet :=
  .ofList <| allowedTheoryTacticKinds ++ [
    `Lean.cdot, `Lean.calcTactic,
    `Lean.Parser.Tactic.tacticSeqBracketed,
    `Lean.Parser.Tactic.nestedTactic,
    `Lean.Parser.Tactic.focus, `Lean.Parser.Tactic.case,
    `Lean.Parser.Tactic.case', `Lean.Parser.Tactic.caseArg,
    `Lean.Parser.Tactic.«tacticNext_=>_»,
    `Lean.Parser.Tactic.allGoals, `Lean.Parser.Tactic.anyGoals,
    `Lean.Parser.Tactic.skip, `Lean.Parser.Tactic.done,
    `Lean.Parser.Tactic.tacticTry_, `Lean.Parser.Tactic.tacticIterate____,
    `Lean.Parser.Tactic.repeat', `Lean.Parser.Tactic.repeat1',
    `Lean.Parser.Tactic.tacIfThenElse, `Lean.Parser.Tactic.tacDepIfThenElse,
    `Lean.Parser.Tactic.rotateLeft, `Lean.Parser.Tactic.rotateRight,
    `Lean.Parser.Tactic.assumption, `Lean.Parser.Tactic.contradiction,
    `Lean.Parser.Tactic.tacticTrivial, `Lean.Parser.Tactic.tacticExfalso,
    `Lean.Parser.Tactic.tacticNofun, `Lean.Parser.Tactic.eqRefl,
    `Lean.Parser.Tactic.acRfl, `Lean.Parser.Tactic.applyRfl,
    `Lean.Parser.Tactic.symm, `Lean.Parser.Tactic.congr,
    `Lean.Parser.Tactic.split, `Lean.Parser.Tactic.clear,
    `Lean.Parser.Tactic.clearValue, `Lean.Parser.Tactic.generalize,
    `Lean.Parser.Tactic.rename, `Lean.Parser.Tactic.renameI,
    `Lean.Parser.Tactic.replace, `Lean.Parser.Tactic.specialize,
    `Lean.Parser.Tactic.intros, `Lean.Parser.Tactic.introMatch,
    `Lean.Parser.Tactic.injections, `Lean.Parser.Tactic.substEqs,
    `Lean.Parser.Tactic.substVars, `Lean.Parser.Tactic.delta,
    `Lean.Parser.Tactic.rewriteSeq, `Lean.Parser.Tactic.tacticErw___,
    `Lean.Parser.Tactic.tacticRwa__, `Lean.Parser.Tactic.show,
    `Lean.Parser.Tactic.tacticSuffices_, `Lean.Parser.Tactic.«tacticExists_,,»,
    `Lean.Parser.Tactic.tacticAnd_intros, `Lean.Parser.Tactic.tacticHave',
    `Lean.Parser.Tactic.tacticHaveI__, `Lean.Parser.Tactic.tacticLet'__,
    `Lean.Parser.Tactic.tacticLetI__, `Lean.Parser.Tactic.letToHave,
    `Lean.Parser.Tactic.tacticInfer_instance, `Lean.Parser.Tactic.refine',
    `Lean.Parser.Tactic.falseOrByContra, `Lean.Parser.Tactic.classical,
    `Lean.Parser.Tactic.match, `«tacticBy_cases_:_»,
    `Lean.Parser.Tactic.simpAll, `Lean.Parser.Tactic.simpArith,
    `Lean.Parser.Tactic.simpAllArith, `Lean.Parser.Tactic.simpa,
    `Lean.Parser.Tactic.simpaArgsRest, `Lean.Parser.Tactic.tacticSimpa!_,
    `Lean.Parser.Tactic.tacticSimpa!__1, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.locationType,
    `Lean.Parser.Tactic.locationWildcard, `Lean.Parser.Tactic.discharger,
    `Lean.Parser.Tactic.configItem, `Lean.Parser.Tactic.posConfigItem,
    `Lean.Parser.Tactic.negConfigItem,
    `Lean.Parser.Tactic.omega, `Lean.Parser.Tactic.tacticBv_omega,
    `tacticDecreasing_tactic, `tacticDecreasing_trivial,
    `tacticDecreasing_trivial_pre_omega, `tacticDecreasing_with_,
    `tacticSimp_wf, `tacticClean_wf,
    `tacticGet_elem_tactic, `tacticGet_elem_tactic_trivial,
    `Array.tacticArray_get_dec, `Array.tacticArray_mem_dec,
    `List.tacticSizeOf_list_dec,
    `Lean.Parser.Tactic.funCases, `Lean.Parser.Tactic.funInduction,
    `Lean.Parser.Tactic.rcases, `Lean.Parser.Tactic.rintro,
    `Lean.Parser.Tactic.obtain,
    `Lean.Parser.Tactic.rcasesPatLo, `Lean.Parser.Tactic.rcasesPatMed,
    `Lean.Parser.Tactic.rcasesPat.ignore, `Lean.Parser.Tactic.rcasesPat.paren,
    `Lean.Parser.Tactic.rcasesPat.clear, `Lean.Parser.Tactic.rcasesPat.explicit,
    `Lean.Parser.Tactic.rcasesPat.tuple, `Lean.Parser.Tactic.rcasesPat.one,
    `Lean.Parser.Tactic.rintroPat.one, `Lean.Parser.Tactic.rintroPat.binder]

/-- Term, `doElem`, and declaration-value meta/debug/panic/contract/quotation
syntax kinds rejected anywhere in a target specification.

`Lean.includeStr` and `Lean.byElab` use double-backtick resolution so renames
in `Init` fail inspector compilation. This denylist is an interim guard pending
migration of specification term/`doElem` inspection to a closed allowlist
mirroring Pass 1 (`allowedTrustedSyntaxKinds`). -/
def forbiddenSpecTermKinds : NameSet := .ofList [
  ``Lean.includeStr, ``Lean.byElab,
  ``Parser.Term.sorry, ``Parser.Term.unsafe,
  ``Parser.Term.quotedName, ``Parser.Term.doubleQuotedName,
  ``Parser.Term.binderTactic,
  `Lean.modCast,
  `Lean.Parser.Term.panic, `Lean.Parser.Term.unreachable,
  `Lean.Parser.Term.assert, `Lean.Parser.Term.debugAssert,
  `Lean.Parser.Term.doAssert, `Lean.Parser.Term.doAssertion,
  `Lean.Parser.Term.doDebugAssert,
  `«term__[_]_!»,
  `Lean.Parser.Term.doWhile, `Lean.Parser.Term.doRepeat,
  `Lean.Parser.Term.doRepeatUntil,
  `Lean.Parser.Command.contractDeclVal,
  `Lean.Parser.Command.requiresClause,
  `Lean.Parser.Command.ensuresClause,
  `Lean.Parser.Command.computedFields,
  `Lean.Parser.Command.computedField,
  `«term∎»,
  `Std.DTreeMap.Internal.Impl.«term✓»,
  `Lean.Parser.Term.dbgTrace, `Lean.Parser.Term.idbg,
  `Lean.Parser.Term.doDbgTrace, `Lean.Parser.Term.doIdbg,
  `Lean.Parser.Term.matchExpr, `Lean.Parser.Term.letExpr,
  `Lean.Parser.Term.doMatchExpr, `Lean.Parser.Term.doLetExpr,
  `Lean.Parser.Term.doLetMetaExpr, `Lean.Parser.Term.showTermElabImpl,
  `Lean.Parser.Tactic.showTermElab, `Lean.Parser.Term.declName,
  `Lean.Parser.Term.withDeclName, `Lean.Parser.Term.privateDecl,
  `Lean.Parser.Term.leading_parser, `Lean.Parser.Term.trailing_parser,
  `Lean.Parser.Term.elabToSyntax, `Lean.«termMacro.trace[_]_»,
  `Lean.Parser.Syntax.exact?, `Lean.termEval_prec_, `Lean.termEval_prio_,
  `termPrintln!__, `Lean.Parser.Term.dynamicQuot,
  `Lean.Parser.Term.precheckedQuot,
  `Lean.Parser.Term.logNamedErrorMacro,
  `Lean.Parser.Term.logNamedErrorAtMacro,
  `Lean.Parser.Term.logNamedWarningMacro,
  `Lean.Parser.Term.logNamedWarningAtMacro,
  `Lean.Parser.Term.throwNamedErrorMacro,
  `Lean.Parser.Term.throwNamedErrorAtMacro,
  `Lean.Parser.Term.defaultOrOfNonempty,
  `Lean.Parser.Term.valueOf,
  `Lean.Parser.Term.letMVar,
  `Lean.Parser.Term.waitIfTypeMVar,
  `Lean.Parser.Term.waitIfTypeContainsMVar,
  `Lean.Parser.Term.waitIfContainsMVar,
  `Lean.Parser.Term.waitForExpectedType,
  `Lean.Parser.Term.clear,
  `Lean.Parser.Term.noErrorIfUnused,
  `Lean.Parser.Term.typeOf,
  `Lean.Parser.Term.ensureTypeOf,
  `Lean.Parser.Term.ensureExpectedType,
  `Lean.Parser.Term.noImplicitLambda,
  `Lean.Parser.Term.structInstDefault,
  `Lean.Parser.Term.forInMacro,
  `Lean.Parser.Term.forInMacro']

/-- Return `true` when `k` is a syntax quotation node (`*.quot`/`*.quotSeq`). -/
def isQuotationKind (k : SyntaxNodeKind) : Bool :=
  match k with
  | .str _ "quot" | .str _ "quotSeq" => true
  | _ => false

/-- Return `true` when any component of `id` is `"_unsafe_rec"`. -/
def hasUnsafeRecComponent (id : Name) : Bool :=
  id.components.any fun
    | .str .anonymous seg => seg == "_unsafe_rec"
    | _ => false

/-- Return `true` when any string component of `id` contains `'!'` (blocking
panicking partial helpers such as `head!`, `get!`, `getElem!`, `back!`,
`getLast!`, `tail!`, `get!Internal`, etc.). -/
def hasBangComponent (id : Name) : Bool :=
  id.components.any fun
    | .str .anonymous seg => seg.contains '!'
    | _ => false

/-- Return `true` when any string component of `id` belongs to
`forbiddenSpecIdentifierComponents` (catching bare references, qualified
paths, dot-projections such as `pos.sliceOrPanic`, and `open`/`export`
items). -/
def hasForbiddenSpecIdentComponent (id : Name) : Bool :=
  id.components.any fun
    | .str .anonymous seg => forbiddenSpecIdentifierComponents.contains seg
    | _ => false

/-- Extract `(commandLikeKinds, tacticLikeKinds)` dynamically from
`Parser.parserExtension` on `env`. -/
def collectSpecParserSets (env : Environment) : IO (NameSet × NameSet) := do
  let cats := (Parser.parserExtension.getState env).categories
  let some cmdCat := cats.find? `command
    | throw <| IO.userError "missing command parser category"
  let commandLikeKinds : NameSet :=
    cmdCat.kinds.foldl (init := {}) fun acc k _ => acc.insert k
  let tacticLikeKinds : NameSet :=
    cats.foldl (init := {}) fun acc catName cat =>
      if nonTacticSpecCategories.contains catName then acc
      else cat.kinds.foldl (init := acc) fun inner k _ => inner.insert k
  return (commandLikeKinds, tacticLikeKinds)

/-- Return `true` if `s` is an empty `null` node or a single priority literal
(`num`, `prioHigh`, `prioLow`, `prioDefault`, `prioMid`). -/
def isSpecPrioOpt (s : Syntax) : Bool :=
  if s.isOfKind nullKind && s.getArgs.isEmpty then true
  else if s.isOfKind nullKind && s.getArgs.size == 1 then
    let k := s.getArgs[0]!.getKind
    k == numLitKind ||
      [`prioHigh, `prioLow, `prioDefault, `prioMid].contains k
  else false

/-- Validate a `Parser.Term.attrInstance` node inside a target specification:
permit only empty or `local` `attrKind` (never `scoped`), permit global
`@[expose]` strictly in `module` mode, and dispatch strictly over the allowed
attribute kinds. -/
def validateSpecAttrInstance (args : Array Syntax) (isModule : Bool := false) :
    IO Unit := do
  unless args.size == 2 do
    fail "unsupported attribute instance shape in specification"
  let attrKind := args[0]!
  unless attrKind.isOfKind ``Parser.Term.attrKind &&
      attrKind.getArgs.size == 1 do
    fail "unsupported attribute kind in specification"
  let kindOpt := attrKind.getArgs[0]!
  unless kindOpt.isOfKind nullKind &&
      (kindOpt.getArgs.isEmpty ||
        (kindOpt.getArgs.size == 1 &&
          kindOpt.getArgs[0]!.isOfKind ``Parser.Term.local)) do
    fail "only global or local attributes are allowed in specification"
  let attr := args[1]!
  let ak := attr.getKind
  if ak == ``Parser.Attr.simple then
    let attrName := attr[0].getId
    let ok := allowedSpecSimpleAttrs.contains attrName ||
      (isModule && attrName == `expose && kindOpt.getArgs.isEmpty)
    unless ok do
      fail s!"unsupported attribute {attrName} in specification"
    unless attr[1].isOfKind nullKind && attr[1].getArgs.isEmpty do
      fail s!"unsupported arguments on attribute {attrName} in specification"
  else if ak == `Lean.Parser.Attr.simp then
    let aArgs := attr.getArgs
    unless aArgs.size == 4 do
      fail "unsupported simp attribute shape in specification"
    let okPost := aArgs[1]!.isOfKind nullKind &&
      (aArgs[1]!.getArgs.isEmpty ||
        (aArgs[1]!.getArgs.size == 1 &&
          match aArgs[1]!.getArgs[0]! with
          | .atom _ "↓" | .atom _ "↑" => true
          | _ => false))
    let okInv := aArgs[2]!.isOfKind nullKind &&
      (aArgs[2]!.getArgs.isEmpty ||
        (aArgs[2]!.getArgs.size == 1 &&
          match aArgs[2]!.getArgs[0]! with
          | .atom _ "←" | .atom _ "<-" => true
          | _ => false))
    unless okPost && okInv && isSpecPrioOpt aArgs[3]! do
      fail "unsupported arguments on simp attribute in specification"
  else if ak == ``Parser.Attr.instance then
    unless attr.getArgs.size == 2 && isSpecPrioOpt attr[1] do
      fail "unsupported arguments on instance attribute in specification"
  else if ak == ``Parser.Attr.ext then
    let aArgs := attr.getArgs
    unless aArgs.size >= 1 &&
        (aArgs.extract 1 aArgs.size).all fun c =>
          isSpecPrioOpt c ||
            (c.isOfKind nullKind && c.getArgs.size == 1 &&
              match c.getArgs[0]! with
              | .atom _ "flat" => true
              | _ => false) do
      fail "unsupported arguments on ext attribute in specification"
  else if ak == ``Parser.Attr.specialize then
    unless attr.getArgs.size == 2 && attr[1].isOfKind nullKind &&
        attr[1].getArgs.all fun c =>
          c.isOfKind numLitKind ||
            (c.isIdent && isValidSourceIdent c.getId &&
              !hasUnsafeRecComponent c.getId &&
              !hasBangComponent c.getId &&
              !hasForbiddenSpecIdentComponent c.getId &&
              !forbiddenSpecRootNamespaces.contains c.getId.getRoot) do
      fail "unsupported arguments on specialize attribute in specification"
  else
    fail s!"unsupported attribute kind {ak} in specification"

/-- Validate a `Parser.Command.sectionHeader` arity-independently: in
non-`module` specifications every child must be `null #[]` or
`null #[atom "noncomputable"]`; `module`-mode specifications additionally admit
`public` and `@[expose]`. -/
def validateSpecSectionHeader (args : Array Syntax)
    (isModule : Bool := false) : IO Unit := do
  for child in args do
    let ok := child.isOfKind nullKind &&
      (child.getArgs.isEmpty ||
        (child.getArgs.size == 1 &&
          match child.getArgs[0]! with
          | .atom _ "noncomputable" => true
          | .atom _ "public" => isModule
          | _ => false) ||
        (isModule && child.getArgs.size == 3 &&
          match child.getArgs[0]!, child.getArgs[1]!, child.getArgs[2]! with
          | .atom _ "@[", .atom _ "expose", .atom _ "]" => true
          | _, _, _ => false))
    unless ok do
      fail "unsupported section/namespace modifier in specification"

/-- Validate `Command.set_option` (`args.size == 4`) or `Term.set_option`
(`args.size == 6`) against the closed specification option policy. -/
def validateSpecSetOption (args : Array Syntax) : IO Unit := do
  unless args.size == 4 || args.size == 6 do
    fail "unsupported set_option shape in specification"
  unless args[2]!.isOfKind nullKind && args[2]!.getArgs.isEmpty do
    fail "unsupported set_option shape in specification"
  let optName := args[1]!.getId
  let valStx := args[3]!
  if optName == `maxHeartbeats || optName == `maxRecDepth then
    unless valStx.isOfKind numLitKind do
      fail s!"option {optName} requires a numeric literal in specification"
  else if (`linter).isPrefixOf optName then
    let isBoolLit := match valStx with
      | .atom _ "true" | .atom _ "false" => true
      | .ident _ _ `true _ | .ident _ _ `false _ => true
      | _ => false
    unless isBoolLit do
      fail s!"option {optName} requires a boolean literal in specification"
  else
    fail s!"unsupported option {optName} in specification"

/-- Validate `Lean.Parser.Tactic.decide` config items: admit bare `decide` or
only `+kernel`, `-kernel`, `+revert`, and `-revert` (rejecting `+native`,
`-native`, and `(config := ...)`). -/
def validateSpecDecideTactic (args : Array Syntax) : IO Unit := do
  unless args.size == 2 && args[1]!.isOfKind `Lean.Parser.Tactic.optConfig &&
      args[1]!.getArgs.size == 1 do
    fail "unsupported decide tactic shape in specification"
  for item in args[1]![0].getArgs do
    unless item.isOfKind `Lean.Parser.Tactic.configItem &&
        item.getArgs.size == 1 do
      fail "unsupported decide config item in specification"
    let inner := item[0]
    let ik := inner.getKind
    unless (ik == `Lean.Parser.Tactic.posConfigItem ||
        ik == `Lean.Parser.Tactic.negConfigItem) && inner.getArgs.size == 2 do
      fail "unsupported decide config modifier in specification"
    let opt := inner[1].getId
    unless opt == `kernel || opt == `revert do
      fail s!"unsupported decide config option {opt} in specification"

/-- Reject `ns` if its root belongs to `forbiddenSpecRootNamespaces` or is a
forbidden `Init.System.*` / `Std.Internal.UV.*` / `Lean.LoadDynlib`
sub-scope. -/
def rejectForbiddenSpecNamespace (how : String) (ns : Name) : IO Unit := do
  if isForbiddenPureNamespace ns (banLeanRoot := true) then
    fail s!"cannot {how} forbidden namespace {ns} in specification"

/-- Reject `ns` whenever `rejectForbiddenSpecNamespace` rejects it (forbidden
pure roots, `Lean`, and `forbiddenSysUvPrefixes` sub-scopes such as
`Init.System` or `Internal.UV`), or when its root belongs to
`forbiddenSpecDeclRootNamespaces`. Both checks strip a leading `_root_`. -/
def rejectForbiddenSpecDeclNamespace (how : String) (ns : Name) : IO Unit := do
  rejectForbiddenSpecNamespace how ns
  let u := stripLeadingRootPrefix ns
  if forbiddenSpecDeclRootNamespaces.contains u.getRoot then
    fail s!"cannot {how} reserved namespace {ns} in specification"

/-- Validate one resolved `(ns, itemId)` reference introduced by `openOnly`,
`openRenaming`, or `export` inside a specification (`full := ns ++ itemId`). -/
def checkSpecQualifiedItem (how : String) (ns itemId : Name) : IO Unit := do
  if ns == `System.Platform then
    let full := ns ++ itemId
    unless allowedSystemPlatformDecls.contains full do
      fail s!"disallowed {how} item {full} in specification"
  else
    rejectForbiddenSpecNamespace how ns
    let full := ns ++ itemId
    if hasUnsafeRecComponent full || hasBangComponent full ||
        hasForbiddenSpecIdentComponent full ||
        forbiddenSpecIdentifiers.contains full ||
        isForbiddenPureNamespace full (banLeanRoot := true) then
      unless allowedSystemPlatformDecls.contains full do
        fail s!"disallowed {how} item {full} in specification"

/-- Validate an alias identifier `rawAlias` created by `export`
(`currNs ++ itemId`) or `open ... renaming fromId -> toId` (`toId`) in a
specification against `rejectForbiddenSpecDeclNamespace` (on every prefix)
and `forbiddenSpecIdentifiers`. -/
def validateSpecAliasTarget (how : String) (rawAlias : Name) : IO Unit := do
  let rec checkPrefixes : Name → IO Unit
    | .anonymous => pure ()
    | n@(.str p _) => do
      checkPrefixes p
      rejectForbiddenSpecDeclNamespace s!"{how} alias" n
    | n => rejectForbiddenSpecDeclNamespace s!"{how} alias" n
  let aliasName := stripLeadingRootPrefix rawAlias
  checkPrefixes aliasName
  if forbiddenSpecIdentifiers.contains aliasName then
    fail s!"disallowed {how} alias {aliasName} in specification"

/-- Validate an `open` declaration node (`openSimple`, `openOnly`, `openHiding`,
`openRenaming`, `openScoped`) against `forbiddenSpecRootNamespaces`, allowing
`open System.Platform (numBits ...)` strictly for `allowedSystemPlatformDecls`,
and return the updated `(parserEnv, openDecls)`. -/
def validateSpecOpenDecl (currNs : Name) (openDecls : List OpenDecl)
    (parserEnv : Environment) (openDecl : Syntax) :
    IO (Environment × List OpenDecl) := do
  let hasSimple (ods : List OpenDecl) (ns : Name) : Bool :=
    ods.any fun
      | OpenDecl.simple existing _ => existing == ns
      | _ => false
  let addSimple (ods : List OpenDecl) (ns : Name) : List OpenDecl :=
    if hasSimple ods ns then ods else OpenDecl.simple ns [] :: ods
  let k := openDecl.getKind
  if k == ``Parser.Command.openSimple then
    let mut env := parserEnv
    let mut ods := openDecls
    for idStx in openDecl[0].getArgs do
      let id := idStx.getId
      unless isValidSourceIdent id && !hasUnsafeRecComponent id do
        fail s!"invalid open identifier {id} in specification"
      let candidates := candidateOpenNamespaces currNs ods id
      let mut added := false
      for ns in candidates do
        rejectForbiddenSpecNamespace "open" ns
        if env.isNamespace ns then
          ods := addSimple ods ns
          env := Parser.parserExtension.activateScoped env ns
          added := true
      if !added then
        let stripped := id.replacePrefix rootNamespace .anonymous
        rejectForbiddenSpecNamespace "open" stripped
        ods := addSimple ods stripped
    return (env, ods)
  else if k == ``Parser.Command.openOnly then
    let nsId := openDecl[0].getId
    unless isValidSourceIdent nsId && !hasUnsafeRecComponent nsId do
      fail s!"invalid open namespace {nsId} in specification"
    let itemIds := openDecl[2].getArgs.map Syntax.getId
    for itemId in itemIds do
      unless isValidSourceIdent itemId && !hasUnsafeRecComponent itemId &&
          !hasBangComponent itemId &&
          !hasForbiddenSpecIdentComponent itemId do
        fail s!"invalid open item {itemId} in specification"
    let candidates := candidateOpenNamespaces currNs openDecls nsId
    let mut ods := openDecls
    for ns in candidates do
      if ns == `System.Platform && itemIds.isEmpty then
        fail "cannot open System.Platform without explicit allowed items"
      else if itemIds.isEmpty then
        rejectForbiddenSpecNamespace "open" ns
      for itemId in itemIds do
        checkSpecQualifiedItem "open" ns itemId
        ods := OpenDecl.explicit itemId (ns ++ itemId) :: ods
    return (parserEnv, ods)
  else if k == ``Parser.Command.openHiding then
    let nsId := openDecl[0].getId
    unless isValidSourceIdent nsId && !hasUnsafeRecComponent nsId do
      fail s!"invalid open namespace {nsId} in specification"
    for idStx in openDecl[2].getArgs do
      let hid := idStx.getId
      unless isValidSourceIdent hid && !hasUnsafeRecComponent hid do
        fail s!"invalid open hiding identifier {hid} in specification"
    let candidates := candidateOpenNamespaces currNs openDecls nsId
    let mut env := parserEnv
    let mut ods := openDecls
    let mut added := false
    for ns in candidates do
      rejectForbiddenSpecNamespace "open" ns
      if env.isNamespace ns then
        ods := addSimple ods ns
        env := Parser.parserExtension.activateScoped env ns
        added := true
    if !added then
      let stripped := nsId.replacePrefix rootNamespace .anonymous
      rejectForbiddenSpecNamespace "open" stripped
      ods := addSimple ods stripped
    return (env, ods)
  else if k == ``Parser.Command.openRenaming then
    let nsId := openDecl[0].getId
    unless isValidSourceIdent nsId && !hasUnsafeRecComponent nsId do
      fail s!"invalid open namespace {nsId} in specification"
    let mut pairs : Array (Name × Name) := #[]
    for itemStx in openDecl[2].getSepArgs do
      unless itemStx.isOfKind ``Parser.Command.openRenamingItem &&
          itemStx.getNumArgs >= 3 &&
          itemStx[0].isIdent && itemStx[2].isIdent do
        fail "invalid open renaming item in specification"
      let fromId := itemStx[0].getId
      let toId := itemStx[2].getId
      unless isValidSourceIdent fromId && !hasUnsafeRecComponent fromId &&
          !hasBangComponent fromId &&
          !hasForbiddenSpecIdentComponent fromId &&
          isValidSourceIdent toId && !hasUnsafeRecComponent toId &&
          !hasBangComponent toId &&
          !hasForbiddenSpecIdentComponent toId do
        fail (s!"invalid open renaming item {fromId} -> {toId} " ++
          "in specification")
      validateSpecAliasTarget "open renaming" toId
      pairs := pairs.push (fromId, toId)
    let candidates := candidateOpenNamespaces currNs openDecls nsId
    let mut ods := openDecls
    let mut added := false
    for ns in candidates do
      if pairs.isEmpty then
        rejectForbiddenSpecNamespace "open" ns
      for (fromId, toId) in pairs do
        checkSpecQualifiedItem "open" ns fromId
        if parserEnv.isNamespace ns then
          ods := OpenDecl.explicit toId (ns ++ fromId) :: ods
          added := true
    if !added then
      let stripped := nsId.replacePrefix rootNamespace .anonymous
      if pairs.isEmpty then
        rejectForbiddenSpecNamespace "open" stripped
      for (fromId, toId) in pairs do
        checkSpecQualifiedItem "open" stripped fromId
        ods := OpenDecl.explicit toId (stripped ++ fromId) :: ods
    return (parserEnv, ods)
  else if k == ``Parser.Command.openScoped then
    let mut env := parserEnv
    for idStx in openDecl[1].getArgs do
      let id := idStx.getId
      unless isValidSourceIdent id && !hasUnsafeRecComponent id do
        fail s!"invalid open scoped identifier {id} in specification"
      let candidates := candidateOpenNamespaces currNs openDecls id
      for ns in candidates do
        rejectForbiddenSpecNamespace "open scoped" ns
        if env.isNamespace ns then
          env := Parser.parserExtension.activateScoped env ns
    return (env, openDecls)
  else
    fail s!"unsupported open form {k} in specification"

/-- Resolve `targetName` through foundation/imported `Lean.aliasExtension`
entries and lexical `OpenDecl.explicit` aliases (both exact matches and
prefix-renamed namespace aliases such as
`open Std renaming Stream -> Bar.S`), returning every reachable target name
starting with `targetName`. -/
def resolveSpecExportTargets (parserEnv : Environment)
    (openDecls : List OpenDecl) (targetName : Name) : List Name :=
  let root := targetName.replacePrefix rootNamespace .anonymous
  Id.run do
    let mut resolvedTargets : List Name := []
    let mut openSeen : NameSet := {}
    let mut openQueue : List Name := [root]
    while !openQueue.isEmpty do
      let cur :: rest := openQueue | break
      openQueue := rest
      if openSeen.contains cur then
        continue
      openSeen := openSeen.insert cur
      resolvedTargets := cur :: resolvedTargets
      for aliasTarget in Lean.getAliases parserEnv cur false do
        let nextName := aliasTarget.replacePrefix rootNamespace .anonymous
        if !openSeen.contains nextName then
          openQueue := nextName :: openQueue
      let u := stripLeadingRootPrefix cur
      for od in openDecls do
        match od with
        | OpenDecl.explicit aliasId resolved =>
          let aliasUser := stripLeadingRootPrefix aliasId
          let next? : Option Name :=
            if aliasUser == u then
              some (resolved.replacePrefix rootNamespace .anonymous)
            else if aliasUser != u && aliasUser.isPrefixOf u then
              let suffix := u.replacePrefix aliasUser .anonymous
              some ((resolved ++ suffix).replacePrefix rootNamespace .anonymous)
            else
              none
          if let some nextName := next? then
            if !openSeen.contains nextName then
              openQueue := nextName :: openQueue
        | _ => pure ()
    return resolvedTargets.reverse

/-- Validate `export ns (id1 ...)` in a specification using the same namespace
and `System.Platform` policy as `openOnly`, plus metadata and transitive
non-theorem dependency validation when the resolved declaration exists in
`parserEnv`. -/
def validateSpecExport (parserEnv : Environment) (currNs : Name)
    (openDecls : List OpenDecl) (args : Array Syntax) : IO Unit := do
  unless args.size == 5 do
    fail "unsupported export shape in specification"
  let nsId := args[1]!.getId
  unless isValidSourceIdent nsId && !hasUnsafeRecComponent nsId do
    fail s!"invalid export namespace {nsId} in specification"
  let itemIds := args[3]!.getArgs.map Syntax.getId
  for itemId in itemIds do
    unless isValidSourceIdent itemId && !hasUnsafeRecComponent itemId &&
        !hasBangComponent itemId &&
        !hasForbiddenSpecIdentComponent itemId do
      fail s!"invalid export item {itemId} in specification"
  let badExportName (banOptParam : Bool) (cand : Name) : Bool :=
    let u := stripRootAndPrivatePrefixes cand
    let idHit := if banOptParam then forbiddenSpecIdentifiers.contains u
      else forbiddenPureIdentifiers.contains u || u == `sorryAx
    hasMalformedRootOrPrivate u ||
      (!(allowedSystemPlatformDecls.contains u) &&
        (isForbiddenPureNamespace u (banLeanRoot := true) || idHit ||
          hasForbiddenSpecIdentComponent u || hasBangComponent u ||
          hasUnsafeRecComponent u || isAutoParamConst u))
  let isAllowedSysPlatTransitive (u : Name) : Bool :=
    u.getRoot == `System &&
      allowedSystemPlatformDecls.any fun ok => u == ok || ok.isPrefixOf u
  let badTransitiveDepConst (cand : Name) : Bool :=
    let u := stripRootAndPrivatePrefixes cand
    hasMalformedRootOrPrivate u ||
      (!isAllowedSysPlatTransitive u &&
        (isForbiddenPureNamespace u (banLeanRoot := true) ||
          forbiddenPureIdentifiers.contains u || u == `repeatM ||
          isAutoParamConst u))
  let exportNss := candidateOpenNamespaces currNs openDecls nsId
  for ns in exportNss do
    if ns == `System.Platform && itemIds.isEmpty then
      fail "cannot export System.Platform without explicit allowed items"
    else if itemIds.isEmpty then
      rejectForbiddenSpecNamespace "export" ns
    for itemId in itemIds do
      checkSpecQualifiedItem "export" ns itemId
  for ns in exportNss do
    for itemId in itemIds do
      let targetName := (ns ++ itemId).replacePrefix rootNamespace .anonymous
      let resolvedTargets :=
        resolveSpecExportTargets parserEnv openDecls targetName
      for resolvedTarget in resolvedTargets do
        -- Syntactic `ns ++ itemId` checks ran in `checkSpecQualifiedItem`;
        -- validate alias-resolved targets here so that guard stays distinct.
        if resolvedTarget != targetName && badExportName true resolvedTarget then
          fail s!"disallowed export target {resolvedTarget} in specification"
        if let some ci := parserEnv.find? resolvedTarget then
          let checkConstMeta (depCi : ConstantInfo) (suffix : String) : IO Unit := do
            let subj :=
              if resolvedTarget == targetName then s!"{targetName}{suffix}"
              else s!"{targetName} (resolving to {resolvedTarget}){suffix}"
            if depCi.isUnsafe then
              fail s!"disallowed unsafe export target {subj} in specification"
            if depCi.isPartial then
              fail s!"disallowed partial export target {subj} in specification"
            let depUser := stripRootAndPrivatePrefixes depCi.name
            if depCi matches .axiomInfo _ &&
                !(depUser == ``propext ||
                  depUser == ``Classical.choice ||
                  depUser == ``Quot.sound) then
              fail s!"disallowed axiom export target {subj} in specification"
            if depCi matches .opaqueInfo _ &&
                !allowedSystemPlatformDecls.contains depUser then
              fail s!"disallowed opaque export target {subj} in specification"
          checkConstMeta ci ""
          if badExportName true ci.name then
            fail s!"disallowed export target {resolvedTarget} in specification"
          for used in ci.type.getUsedConstants do
            if badExportName false used then
              fail (s!"disallowed export target {resolvedTarget} referencing " ++
                s!"{used} in specification")
          unless allowedSystemPlatformDecls.contains resolvedTarget do
            let mut seen : NameSet := {}
            let mut queue : List Name := [resolvedTarget]
            while !queue.isEmpty do
              let cur :: rest := queue | break
              queue := rest
              if seen.contains cur then
                continue
              seen := seen.insert cur
              if let some depCi := parserEnv.find? cur then
                if cur != resolvedTarget then
                  checkConstMeta depCi s!" referencing {cur}"
                  if badTransitiveDepConst cur then
                    fail (s!"disallowed export target {resolvedTarget} referencing " ++
                      s!"{cur} in specification")
                for used in depCi.type.getUsedConstants do
                  if !seen.contains used then
                    queue := used :: queue
                if !(depCi matches .thmInfo _) then
                  if let some val := depCi.value? (allowOpaque := false) then
                    for used in val.getUsedConstants do
                      if !seen.contains used then
                        queue := used :: queue
  for itemId in itemIds do
    validateSpecAliasTarget "export" (currNs ++ itemId)

/-- Return `true` when normalized compiled alias name `aliasUser`
(`stripRootAndPrivatePrefixes aliasName`) violates
`TargetRole::Specification` namespace or identifier restrictions. -/
def isForbiddenSpecAliasUser (aliasUser : Name) : Bool :=
  forbiddenSpecDeclRootNamespaces.contains aliasUser.getRoot ||
    isForbiddenPureNamespace aliasUser (banLeanRoot := true) ||
    forbiddenSpecIdentifiers.contains aliasUser ||
    hasForbiddenSpecIdentComponent aliasUser ||
    hasBangComponent aliasUser ||
    hasUnsafeRecComponent aliasUser

/-- Return `true` when `u` lies beneath a child module of `specModName`. -/
def isShadowedByOtherTargetMod (otherTargetMods : Array Name)
    (specModName u : Name) : Bool :=
  otherTargetMods.any fun other =>
    other != specModName && specModName.isPrefixOf other &&
      (other == u || other.isPrefixOf u)

/-- Return `true` iff `ns` sits on `specModName`'s `Specs.*` namespace path
without overlapping a child target module in `otherTargetMods`. -/
def isOwnSpecsNs (specModName ns : Name)
    (otherTargetMods : Array Name := #[]) : Bool :=
  let u := stripLeadingRootPrefix ns
  specModName.getRoot == `Specs && specModName != `Specs &&
    !isShadowedByOtherTargetMod otherTargetMods specModName u &&
    (u.isPrefixOf specModName || specModName.isPrefixOf u)

/-- Return `true` iff `decl` lies under `specModName` (`Specs.*`) and not under
any child target module in `otherTargetMods`. -/
def isOwnSpecsDecl (specModName decl : Name)
    (otherTargetMods : Array Name := #[]) : Bool :=
  let u := stripLeadingRootPrefix decl
  specModName.getRoot == `Specs && specModName != `Specs &&
    !isShadowedByOtherTargetMod otherTargetMods specModName u &&
    specModName.isPrefixOf u

/-- Push `namespace`/`section` scopes for `"spec-preflight"`, rejecting every
namespace refused by `rejectForbiddenSpecDeclNamespace` (except `specModName`'s
own `Specs.*` namespace path) and activating scoped parser extensions when
entering an existing (non-reserved) namespace. -/
def pushSpecScopes (isNewNamespace : Bool) (header : Name)
    (parserEnv : Environment) (scopes : List ParseScope)
    (specModName : Name := .anonymous)
    (otherTargetMods : Array Name := #[]) :
    IO (Environment × List ParseScope) := do
  match header with
  | .anonymous => return (parserEnv, scopes)
  | .str p seg =>
    let (parserEnv, scopes) ←
      pushSpecScopes isNewNamespace p parserEnv scopes specModName
        otherTargetMods
    let top := scopes.head!
    let newNs := if isNewNamespace then Name.mkStr top.currNamespace seg
      else top.currNamespace
    if isNewNamespace then
      unless isOwnSpecsNs specModName newNs otherTargetMods do
        rejectForbiddenSpecDeclNamespace "enter" newNs
    let mut env := parserEnv.registerNamespace newNs
    env := Parser.parserExtension.pushScope env
    if isNewNamespace && parserEnv.isNamespace newNs then
      env := Parser.parserExtension.activateScoped env newNs
    let newScope : ParseScope :=
      { top with header := seg, currNamespace := newNs }
    return (env, newScope :: scopes)
  | _ => fail s!"invalid scope name {header}"

/-- Check that declaration identifier `id` and every namespace prefix of `id`
pass `rejectForbiddenSpecDeclNamespace` (permitting `specModName`'s own
`Specs.*` claim declarations), and register each prefix in `parserEnv`. -/
def checkSpecDeclNamespace (currNs : Name) (id : Name)
    (parserEnv : Environment) (specModName : Name := .anonymous)
    (otherTargetMods : Array Name := #[]) :
    IO Environment := do
  if (`_root_).isPrefixOf id then
    fail s!"invalid _root_ declaration identifier {id} in specification"
  let fullDecl := (currNs ++ id).replacePrefix rootNamespace .anonymous
  let rec walkPrefix (ns : Name) (env : Environment) :
      IO (Name × Environment) := do
    match ns with
    | .anonymous => return (currNs, env)
    | .str p seg =>
      let (base, env) ← walkPrefix p env
      let full := Name.mkStr base seg
      unless isOwnSpecsNs specModName full otherTargetMods do
        rejectForbiddenSpecDeclNamespace "declare in" full
      return (full, env.registerNamespace full)
    | _ => fail s!"invalid declaration namespace {id} in specification"
  match id with
  | .str .anonymous seg =>
    let full := Name.mkStr currNs seg
    unless isOwnSpecsDecl specModName full otherTargetMods do
      rejectForbiddenSpecDeclNamespace "declare" full
    return parserEnv
  | .str pre _ =>
    let (_, env) ← walkPrefix pre parserEnv
    unless isOwnSpecsDecl specModName fullDecl otherTargetMods do
      rejectForbiddenSpecDeclNamespace "declare" fullDecl
    return env
  | _ => return parserEnv

/-- Return `true` if `openDecl` activates scoped parser extensions in Lean 4
(`open N`, `open N hiding ...`, and `open scoped N`). -/
def openActivatesScoped (openDecl : Syntax) : Bool :=
  openDecl.isOfKind ``Parser.Command.openSimple ||
    openDecl.isOfKind ``Parser.Command.openHiding ||
    openDecl.isOfKind ``Parser.Command.openScoped

/-- Collect `OpenDecl.explicit` alias entries introduced by `export` commands
(including inside nested `Command.in` and `Command.mutual` wrappers) under
lexical scope `(currNs, openDecls, parserEnv)`. -/
partial def collectSpecExportDecls (currNs : Name) (openDecls : List OpenDecl)
    (parserEnv : Environment) (stx : Syntax) : IO (List OpenDecl) := do
  let k := stx.getKind
  if k == ``Parser.Command.export then
    let nsId := stx[1].getId
    let itemIds := stx[3].getArgs.map Syntax.getId
    let mut exported : List OpenDecl := []
    for ns in candidateOpenNamespaces currNs openDecls nsId do
      for itemId in itemIds do
        for target in
            resolveSpecExportTargets parserEnv openDecls (ns ++ itemId) do
          exported := OpenDecl.explicit itemId target :: exported
    return exported
  else if k == ``Parser.Command.in then
    let (tmpEnv, tmpOpen) ←
      if stx[0].isOfKind ``Parser.Command.open then
        validateSpecOpenDecl currNs openDecls parserEnv stx[0][1]
      else
        pure (parserEnv, openDecls)
    collectSpecExportDecls currNs tmpOpen tmpEnv stx[2]
  else if k == ``Parser.Command.mutual then
    let mut mutEnv := parserEnv
    let mut mutOpen := openDecls
    let mut exported : List OpenDecl := []
    for child in stx[1].getArgs do
      if child.isOfKind ``Parser.Command.open then
        let (nextEnv, nextOpen) ←
          validateSpecOpenDecl currNs mutOpen mutEnv child[1]
        mutEnv := nextEnv
        mutOpen := nextOpen
      else
        let childExports ← collectSpecExportDecls currNs mutOpen mutEnv child
        mutOpen := childExports ++ mutOpen
        exported := childExports ++ exported
    return exported
  else
    return []

/-- Recursively validate a specification AST node `s` under lexical scope
`(currNs, openDecls)` and dynamic `(commandLikeKinds, tacticLikeKinds)`. -/
partial def inspectSpecSyntax (commandLikeKinds tacticLikeKinds : NameSet)
    (parserEnv : Environment) (currNs : Name) (openDecls : List OpenDecl)
    (s : Syntax) (isModule : Bool := false)
    (specModName : Name := .anonymous)
    (otherTargetMods : Array Name := #[]) : IO Unit := do
  match s with
  | .missing => fail "unexpected missing syntax node in specification"
  | .atom _ _ => pure ()
  | .ident _ _ val _ =>
    unless isValidSourceIdent val do
      fail s!"invalid identifier {val} in specification"
    if hasUnsafeRecComponent val then
      fail s!"disallowed _unsafe_rec identifier {val} in specification"
    let checkSpecIdent (cand : Name) : IO Unit := do
      if hasForbiddenSpecIdentComponent cand || hasBangComponent cand then
        fail s!"disallowed identifier {val} in specification"
      if forbiddenSpecIdentifiers.contains cand then
        fail s!"disallowed identifier {val} in specification"
      if isForbiddenPureNamespace cand (banLeanRoot := true) then
        unless allowedSystemPlatformDecls.contains cand do
          fail s!"disallowed reference {val} in specification"
    checkSpecIdent val
    for cand in candidateOpenNamespaces currNs openDecls val do
      checkSpecIdent cand
  | .node _ k args =>
    if k != nullKind then
      if forbiddenSpecModifierKinds.contains k ||
          (!isModule && k == ``Parser.Command.public) then
        fail s!"disallowed modifier {k} in specification"
      if forbiddenSpecTermKinds.contains k || isQuotationKind k then
        fail s!"disallowed syntax {k} in specification"
      if commandLikeKinds.contains k then
        unless allowedSpecCommandKinds.contains k do
          fail s!"unsupported command {k} in specification"
      if tacticLikeKinds.contains k || (`Lean.Parser.Tactic).isPrefixOf k then
        unless allowedSpecTacticKinds.contains k do
          fail s!"unsupported tactic {k} in specification"
    -- Structural checks and scope-aware subtrees.
    if k == hygieneInfoKind then
      unless args.size == 1 && args[0]!.isIdent &&
          args[0]!.getId.isAnonymous && !args[0]!.getId.hasMacroScopes do
        fail "invalid hygieneInfo syntax node in specification"
    else if k == ``Parser.Command.sectionHeader then
      validateSpecSectionHeader args isModule
    else if k == ``Parser.Command.declModifiers then
      for child in args do
        unless child.isOfKind nullKind && child.getArgs.isEmpty do
          let ck := child.getKind
          if ck == nullKind then
            for inner in child.getArgs do
              unless isAllowedSpecDeclModifierKind isModule inner.getKind do
                fail (s!"unsupported declaration modifier {inner.getKind} " ++
                  "in specification")
              inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
                currNs openDecls inner isModule specModName otherTargetMods
          else
            unless isAllowedSpecDeclModifierKind isModule ck do
              fail s!"unsupported declaration modifier {ck} in specification"
            inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
              currNs openDecls child isModule specModName otherTargetMods
    else if k == ``Parser.Command.declaration then
      unless args.size == 2 &&
          args[0]!.isOfKind ``Parser.Command.declModifiers do
        fail "unsupported declaration shape in specification"
      let declKind := args[1]!.getKind
      unless allowedSpecDeclarationKinds.contains declKind do
        fail s!"unsupported declaration kind {declKind} in specification"
      if let some id := declarationIdent? s then
        if hasUnsafeRecComponent id then
          fail s!"disallowed _unsafe_rec declaration {id} in specification"
        discard <| checkSpecDeclNamespace currNs id parserEnv specModName
          otherTargetMods
      else if !currNs.isAnonymous &&
          !isOwnSpecsDecl specModName currNs otherTargetMods then
        rejectForbiddenSpecDeclNamespace "declare in" currNs
      for child in args do
        inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
          currNs openDecls child isModule specModName otherTargetMods
    else if k == ``Parser.Command.mutual then
      unless args.size == 3 &&
          args[1]!.getArgs.all (isAllowedSpecNestedCommand ·.getKind) do
        fail "unsupported mutual-block shape in specification"
      let mut mutEnv := parserEnv
      let mut mutOpen := openDecls
      let mut mutCmds := commandLikeKinds
      let mut mutTacs := tacticLikeKinds
      for child in args[1]!.getArgs do
        inspectSpecSyntax mutCmds mutTacs mutEnv currNs mutOpen child isModule
          specModName otherTargetMods
        if child.isOfKind ``Parser.Command.open then
          let (nextEnv, nextOpen) ←
            validateSpecOpenDecl currNs mutOpen mutEnv child[1]
          mutEnv := nextEnv
          mutOpen := nextOpen
          if openActivatesScoped child[1] then
            let (nc, nt) ← collectSpecParserSets mutEnv
            mutCmds := nc
            mutTacs := nt
        else if child.isOfKind ``Parser.Command.export ||
            child.isOfKind ``Parser.Command.in then
          let childExports ← collectSpecExportDecls currNs mutOpen mutEnv child
          mutOpen := childExports ++ mutOpen
    else if k == ``Parser.Command.in then
      unless args.size == 3 do
        fail "unsupported command-wrapper shape in specification"
      unless allowedSpecInLhsKinds.contains args[0]!.getKind do
        fail s!"unsupported command on LHS of `in`: {args[0]!.getKind}"
      unless isAllowedSpecNestedCommand args[2]!.getKind do
        fail s!"unsupported command inside `in`: {args[2]!.getKind}"
      inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
        currNs openDecls args[0]! isModule specModName otherTargetMods
      let (tmpEnv, tmpOpen) ←
        if args[0]!.isOfKind ``Parser.Command.open then
          validateSpecOpenDecl currNs openDecls parserEnv args[0]![1]
        else
          pure (parserEnv, openDecls)
      let (tmpCmds, tmpTacs) ←
        if args[0]!.isOfKind ``Parser.Command.open &&
            openActivatesScoped args[0]![1] then
          collectSpecParserSets tmpEnv
        else
          pure (commandLikeKinds, tacticLikeKinds)
      inspectSpecSyntax tmpCmds tmpTacs tmpEnv currNs tmpOpen args[2]! isModule
        specModName otherTargetMods
    else if k == ``Parser.Command.open then
      unless args.size == 2 do
        fail "unsupported open command shape in specification"
      discard <| validateSpecOpenDecl currNs openDecls parserEnv args[1]!
    else if k == ``Parser.Term.open then
      unless args.size == 4 do
        fail "unsupported term open shape in specification"
      let (tmpEnv, tmpOpen) ←
        validateSpecOpenDecl currNs openDecls parserEnv args[1]!
      let (tmpCmds, tmpTacs) ←
        if openActivatesScoped args[1]! then
          collectSpecParserSets tmpEnv
        else
          pure (commandLikeKinds, tacticLikeKinds)
      inspectSpecSyntax tmpCmds tmpTacs tmpEnv currNs tmpOpen args[3]! isModule
        specModName otherTargetMods
    else if k == ``Parser.Command.export then
      validateSpecExport parserEnv currNs openDecls args
    else if k == ``Parser.Term.attrInstance then
      validateSpecAttrInstance args isModule
    else if k == ``Parser.Command.eraseAttr then
      let attrName := args[1]?.map Syntax.getId |>.getD .anonymous
      unless allowedSpecEraseAttrs.contains attrName do
        fail s!"unsupported attribute removal {attrName} in specification"
    else if k == ``Parser.Command.deriving then
      unless args.size == 6 && args[1]!.isOfKind nullKind &&
          args[1]!.getArgs.isEmpty do
        fail "unsupported deriving command modifier in specification"
      if !currNs.isAnonymous &&
          !isOwnSpecsDecl specModName currNs otherTargetMods then
        rejectForbiddenSpecDeclNamespace "declare in" currNs
      for child in args do
        inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
          currNs openDecls child isModule specModName otherTargetMods
    else if k == ``Parser.Command.derivingClass then
      unless args.size == 2 && args[0]!.isOfKind nullKind &&
          args[0]!.getArgs.isEmpty do
        fail "unsupported deriving modifier in specification"
      let cls := args[1]!.getId
      unless allowedSpecDerivingClasses.contains cls do
        fail s!"unsupported deriving class {cls} in specification"
    else if k == ``Parser.Command.set_option then
      validateSpecSetOption args
    else if k == ``Parser.Term.set_option then
      validateSpecSetOption args
      inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
        currNs openDecls args[5]! isModule specModName otherTargetMods
    else if k == `Lean.Parser.Tactic.decide then
      validateSpecDecideTactic args
    else
      for child in args do
        inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
          currNs openDecls child isModule specModName otherTargetMods

/-- Update lexical scope state `(parserEnv, scopes)` after validating a
specification command `stx`. -/
partial def applySpecScope (parserEnv : Environment)
    (scopes : List ParseScope) (stx : Syntax)
    (specModName : Name := .anonymous)
    (otherTargetMods : Array Name := #[]) :
    IO (Environment × List ParseScope) := do
  let k := stx.getKind
  if k == ``Parser.Command.namespace then
    pushSpecScopes true stx[1].getId parserEnv scopes specModName
      otherTargetMods
  else if k == ``Parser.Command.section then
    if stx[2].isNone then
      let top := scopes.head!
      let parserEnv := Parser.parserExtension.pushScope parserEnv
      return (parserEnv, { top with header := "" } :: scopes)
    else
      pushSpecScopes false stx[2][0].getId parserEnv scopes specModName
        otherTargetMods
  else if k == ``Parser.Command.end then
    let header? := if stx[1].isNone then none else some stx[1][0].getId
    let endSize := match header? with
      | none => 1
      | some n => n.getNumParts
    if scopes.length <= 1 then
      fail "unexpected `end` command with no active scope"
    match header? with
    | none =>
      if scopes.head!.header != "" then
        fail s!"missing scope name `{scopes.head!.header}` after `end`"
    | some header =>
      if endSize >= scopes.length then
        fail s!"`end {header}` closes more scopes than are open"
      let expected := nameOfParseScopes scopes endSize
      if expected != header then
        fail s!"mismatched `end {header}` (expected `{expected}`)"
    let mut env := parserEnv
    for _ in [:endSize] do
      env := Parser.parserExtension.popScope env
    return (env, scopes.drop endSize)
  else if k == ``Parser.Command.open then
    let top := scopes.head!
    let (nextEnv, nextOpen) ←
      validateSpecOpenDecl top.currNamespace top.openDecls parserEnv stx[1]
    return (nextEnv, { top with openDecls := nextOpen } :: scopes.tail!)
  else if k == ``Parser.Command.export then
    let top := scopes.head!
    let exported ←
      collectSpecExportDecls top.currNamespace top.openDecls parserEnv stx
    return (parserEnv,
      persistExportsAcrossScopes top.currNamespace exported scopes)
  else if k == ``Parser.Command.in then
    let top := scopes.head!
    let exported ←
      collectSpecExportDecls top.currNamespace top.openDecls parserEnv stx
    let tmpEnv := Parser.parserExtension.pushScope parserEnv
    let (tmpEnv, tmpScopes) ←
      applySpecScope tmpEnv (top :: scopes) stx[0] specModName otherTargetMods
    let (tmpEnv, _) ←
      applySpecScope tmpEnv tmpScopes stx[2] specModName otherTargetMods
    return (Parser.parserExtension.popScope tmpEnv,
      persistExportsAcrossScopes top.currNamespace exported scopes)
  else if k == ``Parser.Command.mutual then
    let top := scopes.head!
    let exported ←
      collectSpecExportDecls top.currNamespace top.openDecls parserEnv stx
    let mut tmpEnv := Parser.parserExtension.pushScope parserEnv
    let mut tmpScopes := top :: scopes
    for child in stx[1].getArgs do
      (tmpEnv, tmpScopes) ←
        applySpecScope tmpEnv tmpScopes child specModName otherTargetMods
    return (Parser.parserExtension.popScope tmpEnv,
      persistExportsAcrossScopes top.currNamespace exported scopes)
  else if k == ``Parser.Command.declaration then
    match declarationIdent? stx with
    | some id =>
      let env ← checkSpecDeclNamespace scopes.head!.currNamespace id parserEnv
        specModName otherTargetMods
      return (env, scopes)
    | none => return (parserEnv, scopes)
  else
    return (parserEnv, scopes)

/-- Encode a `Name` unambiguously for `"sysroot-consts"` and `"target-consts"`
(`#anon` for `.anonymous`, `#<num>` for numeric components; `\\` escapes `\\`,
`.`, and `#` inside string components). -/
def encodeCanonName : Name → String
  | .anonymous => "#anon"
  | .str p s =>
    let esc := s.foldl (init := "") fun acc c =>
      if c == '\\' || c == '.' || c == '#' then
        (acc.push '\\').push c
      else acc.push c
    match p with
    | .anonymous => esc
    | _ => s!"{encodeCanonName p}.{esc}"
  | .num p i =>
    match p with
    | .anonymous => s!"#{i}"
    | _ => s!"{encodeCanonName p}.#{i}"

/-- Map a `Parser.Command.declaration` inner syntax node `stx[1]` to its
canonical `SpecUserDecl.kind` string (`class ... where` parses as
`Parser.Command.structure` headed by `classTk`). -/
def specDeclKindTag? (decl : Syntax) : Option String :=
  match decl.getKind with
  | ``Parser.Command.definition => some "def"
  | ``Parser.Command.abbrev => some "abbrev"
  | ``Parser.Command.theorem => some "theorem"
  | ``Parser.Command.structure =>
    if decl[0].isOfKind ``Parser.Command.classTk then some "classInductive"
    else some "structure"
  | ``Parser.Command.inductive => some "inductive"
  | ``Parser.Command.classInductive => some "classInductive"
  | ``Parser.Command.instance => some "instance"
  | _ => none

/-- Return `true` when `declModifiers` carries an explicit `private` token. -/
def declModifiersHasPrivate (declMods : Syntax) : Bool :=
  declMods.getArgs.any fun child =>
    child.isOfKind ``Parser.Command.private ||
      (child.isOfKind nullKind &&
        child.getArgs.any (·.isOfKind ``Parser.Command.private))

/-- Recursively collect `where` and `let rec` (`Parser.Term.letRecDecl`)
helper definitions nested inside `declPrefix` (`definition`, `abbrev`,
`theorem`, or named `instance`), tracking each binding's elaborated
`<declPrefix>.<letId>` constant path. Header binders and types elaborate under
`declPrefix`, while value/equation bodies and termination suffixes elaborate
under `<declPrefix>.<letId>`. Bindings inside tactic or termination clauses
(`byTactic`, `byTactic'`, `tacticSeq`, `Termination.suffix`, `terminationBy`,
or `decreasingBy`) carry `isOptional := true` because conditional tactics or
unused termination clauses on non-recursive functions may leave them
unelaborated. -/
partial def collectLetRecSpecDecls (modStr : String) (declPrefix : Name)
    (isPriv : Bool) (inTactic : Bool) (stx : Syntax) (acc : Array Json)
    (extraFields : List (String × Json) := []) :
    Array Json :=
  let k := stx.getKind
  if k == ``Parser.Term.byTactic || k == ``Parser.Term.byTactic' ||
      k == ``Parser.Termination.suffix ||
      k == ``Parser.Termination.terminationBy ||
      k == ``Parser.Termination.decreasingBy ||
      k == ``Parser.Tactic.tacticSeq then
    stx.getArgs.foldl
      (fun a c =>
        collectLetRecSpecDecls modStr declPrefix isPriv true c a extraFields)
      acc
  else if k == ``Parser.Term.letRecDecl then
    let letInner := stx[2][0]
    let isLetId := letInner.isOfKind ``Parser.Term.letIdDecl
    let isLetEqns := letInner.isOfKind ``Parser.Term.letEqnsDecl
    if (isLetId || isLetEqns) &&
        letInner[0].isOfKind ``Parser.Term.letId &&
        letInner[0][0].isIdent then
      let recId := letInner[0][0].getId
      let fullRec :=
        (declPrefix ++ recId).replacePrefix rootNamespace .anonymous
      let fields : List (String × Json) := [
        ("module", Json.str modStr),
        ("name", Json.str (encodeCanonName fullRec)),
        ("kind", Json.str "def"),
        ("isPrivate", Json.bool isPriv)
      ]
      let fields :=
        (if inTactic then fields ++ [("isOptional", Json.bool true)]
          else fields) ++ extraFields
      let acc' := acc.push (Json.mkObj fields)
      let acc' := collectLetRecSpecDecls modStr declPrefix isPriv inTactic
        stx[0] acc' extraFields
      let acc' := collectLetRecSpecDecls modStr declPrefix isPriv inTactic
        stx[1] acc' extraFields
      let acc' := collectLetRecSpecDecls modStr declPrefix isPriv inTactic
        letInner[1] acc' extraFields
      let acc' := collectLetRecSpecDecls modStr declPrefix isPriv inTactic
        letInner[2] acc' extraFields
      let bodyIdx := if isLetId then 4 else 3
      let acc' := collectLetRecSpecDecls modStr fullRec isPriv inTactic
        letInner[bodyIdx] acc' extraFields
      if stx.getNumArgs > 3 then
        collectLetRecSpecDecls modStr fullRec isPriv inTactic stx[3] acc'
          extraFields
      else
        acc'
    else
      stx.getArgs.foldl
        (fun a c =>
          collectLetRecSpecDecls modStr declPrefix isPriv inTactic c a
            extraFields)
        acc
  else
    stx.getArgs.foldl
      (fun a c =>
        collectLetRecSpecDecls modStr declPrefix isPriv inTactic c a extraFields)
      acc

/-- Collect named `Parser.Command.declaration` items from a validated top-level
command AST (covering direct declarations, `mutual` blocks, `Command.in`
wrappers under active lexical namespace `currNs`, nested `where` / `let rec`
definitions, and `where` / `let rec` helpers inside anonymous instances). -/
partial def collectCommandSpecDecls (modStr : String) (currNs : Name)
    (stx : Syntax) (acc : Array Json) : Array Json :=
  let k := stx.getKind
  if k == ``Parser.Command.declaration then
    match specDeclKindTag? stx[1], declarationIdent? stx with
    | some kindStr, some id =>
      let fullUser := (currNs ++ id).replacePrefix rootNamespace .anonymous
      let isPriv := declModifiersHasPrivate stx[0]
      let acc' := acc.push <| Json.mkObj [
        ("module", Json.str modStr),
        ("name", Json.str (encodeCanonName fullUser)),
        ("kind", Json.str kindStr),
        ("isPrivate", Json.bool isPriv)
      ]
      if kindStr == "def" || kindStr == "abbrev" ||
          kindStr == "theorem" || kindStr == "instance" then
        collectLetRecSpecDecls modStr fullUser isPriv false stx[1] acc'
      else if kindStr == "structure" || kindStr == "classInductive" then
        collectLetRecSpecDecls modStr fullUser isPriv true stx[1] acc'
      else
        acc'
    | some "instance", none =>
      let isPriv := declModifiersHasPrivate stx[0]
      let nsPrefix := currNs.replacePrefix rootNamespace .anonymous
      collectLetRecSpecDecls modStr .anonymous isPriv false stx[1] acc [
        ("isAnonInstHelper", Json.bool true),
        ("anonInstNs", Json.str (encodeCanonName nsPrefix))
      ]
    | _, _ => acc
  else if k == ``Parser.Command.mutual then
    stx[1].getArgs.foldl (fun a c => collectCommandSpecDecls modStr currNs c a)
      acc
  else if k == ``Parser.Command.in then
    collectCommandSpecDecls modStr currNs stx[2] acc
  else
    acc

/-- Parse and validate all commands in a `TargetRole::Specification` module
against the authenticated `Init`/`Std` parser environment without elaborating
any command, returning authored `userDeclarations`. -/
partial def parseAndInspectSpecCommandsDecls (ctx : Parser.InputContext)
    (commandLikeKinds tacticLikeKinds : NameSet) (parserEnv : Environment)
    (scopes : List ParseScope) (moduleName : Name)
    (state : Parser.ModuleParserState) (messages : MessageLog)
    (isModule : Bool := false) (userDecls : Array Json := #[])
    (otherTargetMods : Array Name := #[]) :
    IO (Array Json) := do
  let previous := state.pos
  let top := scopes.head!
  let pmctx : Parser.ParserModuleContext := {
    env := parserEnv
    options := {}
    currNamespace := top.currNamespace
    openDecls := top.openDecls
  }
  let (stx, nextState, nextMessages) :=
    Parser.parseCommand ctx pmctx state messages
  if nextMessages.hasErrors || nextState.recovering then
    fail s!"command parser error in specification {moduleName}"
  if stx.isOfKind ``Parser.Command.eoi then
    return userDecls
  if nextState.pos <= previous then
    throw <| IO.userError "parser made no progress"
  unless allowedSpecCommandKinds.contains stx.getKind do
    fail s!"unsupported command {stx.getKind} in specification {moduleName}"
  inspectSpecSyntax commandLikeKinds tacticLikeKinds parserEnv
    top.currNamespace top.openDecls stx isModule moduleName otherTargetMods
  let nextDecls :=
    collectCommandSpecDecls moduleName.toString top.currNamespace stx userDecls
  let (nextEnv, nextScopes) ←
    applySpecScope parserEnv scopes stx moduleName otherTargetMods
  let (nextCmds, nextTacs) ←
    if stx.isOfKind ``Parser.Command.namespace ||
        stx.isOfKind ``Parser.Command.end ||
        (stx.isOfKind ``Parser.Command.open &&
          openActivatesScoped stx[1]) then
      collectSpecParserSets nextEnv
    else
      pure (commandLikeKinds, tacticLikeKinds)
  parseAndInspectSpecCommandsDecls ctx nextCmds nextTacs nextEnv nextScopes
    moduleName nextState nextMessages isModule nextDecls otherTargetMods

/-- Parse and validate all commands in a `TargetRole::Specification` module
against the authenticated `Init`/`Std` parser environment without elaborating
any command. -/
def parseAndInspectSpecCommands (ctx : Parser.InputContext)
    (commandLikeKinds tacticLikeKinds : NameSet) (parserEnv : Environment)
    (scopes : List ParseScope) (moduleName : Name)
    (state : Parser.ModuleParserState) (messages : MessageLog)
    (isModule : Bool := false)
    (otherTargetMods : Array Name := #[]) : IO Unit := do
  let _ ← parseAndInspectSpecCommandsDecls ctx commandLikeKinds tacticLikeKinds
    parserEnv scopes moduleName state messages isModule #[] otherTargetMods

/-- Execute batched fail-closed `"spec-preflight"` across all
`TargetRole::Specification` modules against the authenticated `Init` + `Std`
parser environment (`extensions := true`, zero target `.olean`s loaded). -/
def preflightSpecs (j : Json) (foundation : Array Name) : IO Json := do
  let libraries ← names j "libraries"
  for lib in libraries do
    if isForbiddenTransitiveLibrary lib then
      fail s!"disallowed transitive sysroot import {lib} in specification"
  let sources ← field (α := Array (String × String)) j "sources"
  let allTargetMods : Array Name ← match j.getObjVal? "allTargetModules" with
    | .error _ => pure (sources.map (·.1.toName))
    | .ok val =>
      let strs ← IO.ofExcept (fromJson? (α := Array String) val)
      pure (strs.map String.toName)
  let env ← importEnv j (foundation ++ libraries) true
  validateGraph j env
  let (commandLikeKinds, tacticLikeKinds) ← collectSpecParserSets env
  let mut checked : Array Json := #[]
  let mut userDecls : Array Json := #[]
  for (modStr, pathStr) in sources do
    let moduleName := modStr.toName
    let text ← IO.FS.readFile pathStr
    let ctx := Parser.mkInputContext text pathStr
    let (header, initial, log) ← Parser.parseHeader ctx
    if log.hasErrors || initial.recovering then
      fail s!"header parser error in specification {moduleName}"
    let isModule := Elab.HeaderSyntax.isModule header
    inspectHeaderSyntax header.raw (requirePrelude := false)
    let imports := Elab.HeaderSyntax.imports header
    validateTargetImports moduleName.toString imports (allowModule := isModule)
    let rootScope : ParseScope :=
      { header := "", currNamespace := .anonymous, openDecls := [] }
    let modDecls ←
      parseAndInspectSpecCommandsDecls ctx commandLikeKinds tacticLikeKinds env
        [rootScope] moduleName initial log (isModule := isModule)
        (otherTargetMods := allTargetMods)
    checked := checked.push (toJson moduleName)
    userDecls := userDecls ++ modDecls
  return Json.mkObj [
    ("checked", .arr checked),
    ("userDeclarations", .arr userDecls)
  ]

/-- Top-level namespaces reserved for the Lean kernel and standard library.
Non-sysroot modules cannot declare definitions or arbitrary theorems under
these roots because Lean's C++ kernel accelerates primitives such as `Nat.gcd`,
`Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, and
`String.ofList` by name; shadowing an unimported kernel-accelerated name can
prove `False` with zero axioms or trigger ill-typed kernel WHNF reduction. -/
def reservedKernelRoots : List Name :=
  [`Nat, `String, `Char, `Bool, `Int, `Int8, `Int16, `Int32, `Int64, `ISize,
   `UInt8, `UInt16, `UInt32, `UInt64, `USize, `BitVec, `Float, `Float32,
   `ByteArray, `Subarray, `Array, `List, `Option, `Sum, `Prod, `Fin, `Subtype,
   `Eq, `HEq, `Quot, `Classical, `Lean, `Init, `Std, `Lake, `LeanExport,
   `LeanIR, `System, `IO, `Task, `Thunk, `Unit, `PUnit, `Empty, `PEmpty, `True,
   `False, `And, `Or, `Not, `Iff, `Exists, `Sigma, `PSigma, `Decidable,
   `Nonempty, `Ordering, `Rat, `Except, `EStateM, `StateM,
   `Expected, `Captured, `Proof, `IncorrectnessCheck, `IncorrectnessExpected,
   `SpecPreflight, `TrustedBoundary]

/-- Return `true` when `n` (ignoring private prefixes) names `Lean.Syntax` or a
declaration beneath `Lean.Syntax`. -/
def isLeanSyntaxConst (n : Name) : Bool :=
  let u := stripRootAndPrivatePrefixes n
  u == `Lean.Syntax || (`Lean.Syntax).isPrefixOf u

/-- Return `true` when `n` (ignoring private prefixes) names one of Lean's
runtime panic primitives or panicking partial helpers (such as `outOfBounds`,
`GetElem?.getElem!`, `List.head!`, `Option.get!`, `Array.back!`,
`List.getLast!`, `List.tail!`, `Array.get!Internal`,
`String.Pos.sliceOrPanic`, or `String.Slice.Pos.sliceOrPanic`).

Checked directly on every `TargetRole::Specification` declaration (rather than
transitively through `Init`/`Std` library internals) because `Init.Data.String`
helpers reached by `deriving Repr` legitimately reference `panicWithPosWithDecl`
internally, whereas authored specification code must never invoke panic
primitives or panicking `!` helpers. -/
def isPanicSpecConst (n : Name) : Bool :=
  let u := stripRootAndPrivatePrefixes n
  [`panic, `panicCore, `panicWithPos, `panicWithPosWithDecl,
    `outOfBounds, `String.Pos.sliceOrPanic,
    `String.Slice.Pos.sliceOrPanic].contains u ||
    hasBangComponent u

/-- Narrowed transitive effect/meta/`System`/debug/unbounded-loop ban enforced
across all declarations reachable from any `TargetRole::Specification` module.
Preserves `System.Platform.{numBits, getNumBits, numBits_eq}` (and their
compiler-private proof auxiliaries). -/
def isForbiddenSpecTransitiveConst (n : Name) : Bool :=
  let u := stripRootAndPrivatePrefixes n
  if hasMalformedRootOrPrivate u then
    true
  else
    let r := u.getRoot
    if [`IO, `BaseIO, `EIO, `EST, `ST, `Task].contains r then
      true
    else if [`Lean.Macro, `Lean.Elab, `Lean.Core, `Lean.Meta,
        `Lean.Environment, `Lean.Compiler, `Lean.Internal,
        `Lean.Loop, `repeatM,
        `Lean.LoadDynlib, `Lean.loadDynlib, `Lean.loadPlugin, `Lean.Dynlib,
        `Lean.getGithash, `Lean.version,
        `Init.System, `Init.Dynamic, `Dynamic, `TypeName, `TypeNameData,
        `Std.Internal.UV, `Std.Async, `Std.Http, `Std.Sync,
        `Std.Net, `Std.Time, `Dynlib].any
          (fun pre => u == pre || pre.isPrefixOf u) then
      true
    else if r == `System then
      !(allowedSystemPlatformDecls.any fun ok => u == ok || ok.isPrefixOf u)
    else
      forbiddenPureIdentifiers.contains u

/-- Collect `[moduleName, [encodedConstName, ...]]` mappings across the
authenticated `Init`/`Std` sysroot closure (`loadExts := false`, zero target
`.olean`s loaded). -/
def collectSysrootConsts (j : Json) (foundation : Array Name) : IO Json := do
  let libraries ← names j "libraries"
  for lib in libraries do
    if isForbiddenTransitiveLibrary lib then
      fail s!"disallowed transitive sysroot import {lib} in sysroot"
  let env ← importEnv j (foundation ++ libraries) false
  validateGraph j env
  let mut byModule : Std.HashMap String (Array String) := {}
  for (constName, _) in env.constants do
    if let some idx := env.getModuleIdxFor? constName then
      if let some modName := env.header.moduleNames[idx.toNat]? then
        let modStr := modName.toString
        let arr := byModule.getD modStr #[]
        byModule :=
          byModule.insert modStr (arr.push (encodeCanonName constName))
  let entries := byModule.toArray.qsort (fun (a, _) (b, _) => a < b)
  let jsonEntries := entries.map fun (modStr, consts) =>
    Json.arr #[toJson modStr, toJson consts]
  return Json.mkObj [("sysrootConsts", .arr jsonEntries)]

/-- Return `true` when `unsafeCi` and `parentCi` agree on `type` and
`levelParams` for `p._unsafe_rec` pairing. -/
def sameUnsafeRecHeader (unsafeCi parentCi : ConstantInfo) : Bool :=
  unsafeCi.type == parentCi.type &&
    unsafeCi.levelParams == parentCi.levelParams

/-- Return `true` when `ci` is the safe `partial` compiler auxiliary
`p._unsafe_rec` that Lean pairs with a well-founded definition `p`: a
`.defnInfo` with `isPartial` and not `isUnsafe`, whose parent `p` is a safe,
non-`partial` `.defnInfo` declared in the same module `m` with matching `type`
and `levelParams` (mirroring `TrustedBoundary.pairedSpecUnsafeRecParent?`). -/
def isPairedUnsafeRec (env : Environment) (m : Name) (ci : ConstantInfo) :
    Bool :=
  if !ci.isPartial || ci.isUnsafe || !(ci matches .defnInfo _) then false
  else match Compiler.isUnsafeRecName? ci.name with
    | some parent =>
      match env.find? parent, env.getModuleIdxFor? parent with
      | some parentCi@(.defnInfo _), some idx =>
        env.header.moduleNames[idx.toNat]? == some m &&
          !parentCi.isUnsafe && !parentCi.isPartial &&
          sameUnsafeRecHeader ci parentCi
      | _, _ => false
    | none => false

/-- Return the final result-sort universe level of an inductive type
`∀ ..., Sort lvl`, or `none` if the type does not end in a `Sort`. -/
def inductiveResultSortLevel? : Expr → Option Level
  | .forallE _ _ body _ => inductiveResultSortLevel? body
  | .sort lvl => some lvl
  | _ => none

/-- Return `true` iff `env` contains Lean 4.37+'s foundation `getObjTagNat`
primitive (`unsafe opaque getObjTagNat.{u}`) declared in `Init.Prelude`. Fails
closed (`false`) on toolchains lacking the primitive (such as Lean 4.35) and
whenever any other module defines a forged root `getObjTagNat`. -/
def hasFoundationGetObjTagNat (env : Environment) : Bool :=
  match env.find? `getObjTagNat, env.getModuleIdxFor? `getObjTagNat with
  | some (.opaqueInfo oi), some idx =>
    env.header.moduleNames[idx.toNat]? == some `Init.Prelude &&
      oi.isUnsafe && oi.levelParams.length == 1
  | _, _ => false

/-- Build `head (bvar b_0) ... (bvar b_n)` for a list of de Bruijn indices. -/
def mkBVarAppList (head : Expr) (bvars : List Nat) : Expr :=
  bvars.foldl (fun acc idx => .app acc (.bvar idx)) head

/-- Strip `n` nested `.lam` binders, returning the inner body. -/
def stripNLams : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .lam _ _ b _ => stripNLams k b
  | _, _ => none

/-- Check whether `motive` has the exact `T.ctorIdx` `casesOn` motive shape:
`numIndices` index lambdas followed by a scrutinee lambda whose domain is
`indName.{lvls}` applied to the shifted parameter bvars and the motive's index
bvars, returning `Nat`. -/
def isCtorIdxMotive (indName : Name) (lvls : List Level)
    (numParams numIndices : Nat) (motive : Expr) : Bool :=
  let arity := numParams + numIndices
  let paramBvars := (List.range numParams).map fun j => arity + numIndices - j
  let idxBvars := (List.range numIndices).map fun r => numIndices - 1 - r
  let expectedScrutDom :=
    mkBVarAppList (.const indName lvls) (paramBvars ++ idxBvars)
  go numIndices motive expectedScrutDom
where
  go : Nat → Expr → Expr → Bool
    | 0, .lam _ dom (.const `Nat []) _, expectedScrutDom =>
      dom == expectedScrutDom
    | k + 1, .lam _ _ body _, expectedScrutDom =>
      go k body expectedScrutDom
    | _, _, _ => false

/-- Check whether `parentVal` has Lean's canonical `mkCtorIdx` body shape:
`numParams + numIndices + 1` lambdas matching `parentTy`'s `forallE` binders
with codomain `Nat`, whose body is literally
`T.casesOn.{1, lvls} params... motive indices... (bvar 0) minor_0 ... minor_{k-1}`
where each `minor_cidx` wraps `.lit (.natVal cidx)` in `ctor.numFields` lambdas.
This prevents user-authored `T.ctorIdx` definitions from hiding an
`@[implemented_by T.ctorIdx._impl]` runtime-vs-kernel divergence. -/
def isCtorIdxParentBody (env : Environment) (indVal : InductiveVal)
    (parentTy parentVal : Expr) : Bool :=
  let lvls := indVal.levelParams.map .param
  let arity := indVal.numParams + indVal.numIndices
  match stripOuter arity parentTy parentVal with
  | none => false
  | some body =>
    match body.getAppFn with
    | .const fnName fnLvls =>
      let args := body.getAppArgs
      let minorBase := indVal.numParams + 1 + indVal.numIndices + 1
      if fnName != .str indVal.name "casesOn" ||
          fnLvls != (.succ .zero :: lvls) ||
          args.size != minorBase + indVal.ctors.length then false
      else
        let paramsOk := (List.range indVal.numParams).all fun i =>
          args[i]? == some (.bvar (arity - i))
        let motiveOk := match args[indVal.numParams]? with
          | some mot =>
            isCtorIdxMotive indVal.name lvls indVal.numParams indVal.numIndices mot
          | none => false
        let indicesOk := (List.range indVal.numIndices).all fun r =>
          args[indVal.numParams + 1 + r]? == some (.bvar (indVal.numIndices - r))
        let scrutOk :=
          args[indVal.numParams + 1 + indVal.numIndices]? == some (.bvar 0)
        let minorsOk := (List.range indVal.ctors.length).all fun cidx =>
          match indVal.ctors[cidx]?, args[minorBase + cidx]? with
          | some ctorName, some minor =>
            match env.find? ctorName with
            | some (.ctorInfo ctorVal) =>
              ctorVal.induct == indVal.name && ctorVal.cidx == cidx &&
                stripNLams ctorVal.numFields minor == some (.lit (.natVal cidx))
            | _ => false
          | _, _ => false
        paramsOk && motiveOk && indicesOk && scrutOk && minorsOk
    | _ => false
where
  stripOuter : Nat → Expr → Expr → Option Expr
    | 0, .forallE _ pDom (.const `Nat []) pBi, .lam _ vDom body vBi =>
      if pDom == vDom && pBi == vBi then some body else none
    | k + 1, .forallE _ pDom pBody pBi, .lam _ vDom vBody vBi =>
      if pDom == vDom && pBi == vBi then stripOuter k pBody vBody else none
    | _, _, _ => none

/-- Check whether `val` has the exact lambda-and-`getObjTagNat` body generated
by Lean 4.37+ `Lean.mkCtorIdxImpl` for an inductive `indName` with universe
parameters `lvls`, result sort level `indSortLvl`, `arity` parameters and
indices, and parent `T.ctorIdx` type `parentTy`: every lambda binder domain and
`BinderInfo` matches `parentTy`'s corresponding `forallE` binder, the codomain
is `Nat`, and the body is literally
`getObjTagNat.{indSortLvl} (indName.{lvls} bvar_arity ... bvar_1) (bvar 0)`. -/
def isCtorIdxImplBody (indName : Name) (lvls : List Level) (arity : Nat)
    (indSortLvl : Level) (parentTy val : Expr) : Bool :=
  let expectedIndApp :=
    mkBVarAppList (.const indName lvls) ((List.range arity).map fun i => arity - i)
  go arity parentTy val expectedIndApp
where
  go : Nat → Expr → Expr → Expr → Bool
    | 0, .forallE _ pDom (.const `Nat []) pBi, .lam _ vDom body vBi,
        expectedIndApp =>
      pDom == vDom && pBi == vBi &&
        match body with
        | .app (.app (.const `getObjTagNat [tagLvl]) tyArg) (.bvar 0) =>
          tagLvl == indSortLvl && tyArg == expectedIndApp
        | _ => false
    | k + 1, .forallE _ pDom pBody pBi, .lam _ vDom vBody vBi,
        expectedIndApp =>
      pDom == vDom && pBi == vBi && go k pBody vBody expectedIndApp
    | _, _, _, _ => false

/-- Check that `parentTy` has the exact `indVal.numParams + indVal.numIndices`
outer `forallE` binder domains of `indVal.type`, followed by a scrutinee
binder of type `indVal.name.{lvls} bvar_{arity-1} ... bvar_0` and codomain
`Nat`. -/
def isCtorIdxParentType (indVal : InductiveVal) (parentTy : Expr) : Bool :=
  let lvls := indVal.levelParams.map .param
  let arity := indVal.numParams + indVal.numIndices
  let expectedScrutDom :=
    mkBVarAppList (.const indVal.name lvls)
      ((List.range arity).map fun i => arity - 1 - i)
  go arity indVal.type parentTy expectedScrutDom
where
  go : Nat → Expr → Expr → Expr → Bool
    | 0, .sort _, .forallE _ scrutDom (.const `Nat []) _, expectedScrutDom =>
      scrutDom == expectedScrutDom
    | k + 1, .forallE _ iDom iBody _, .forallE _ pDom pBody _, expectedScrutDom =>
      iDom == pDom && go k iBody pBody expectedScrutDom
    | _, _, _, _ => false

/-- Peel `n` leading `forallE` binders and return the remaining body. -/
private def stripNForalls : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .forallE _ _ body _ => stripNForalls k body
  | _, _ => none

/-- Check whether `e` is a canonical `T.casesOn` minor wrapper passed to
`T.rec` for constructor `cidx` (out of `numCtors`) with `numFields` fields:
either the bare `casesOn` minor parameter `bvar (numCtors - 1 - cidx)` (when
`T.rec` introduces no induction hypotheses), or `numFields + nIH` lambdas
applying `bvar (numCtors - 1 - cidx + numFields + nIH)` to the `numFields`
field binders `[numFields + nIH - 1, ..., nIH]`. -/
private def isCanonicalCasesOnMinor (numCtors cidx numFields : Nat)
    (e : Expr) : Bool :=
  let baseBVar := numCtors - 1 - cidx
  if e == .bvar baseBVar then
    true
  else
    let rec peel (depth : Nat) : Expr → Nat × Expr
      | .lam _ _ body _ => peel (depth + 1) body
      | body => (depth, body)
    let (totalLams, body) := peel 0 e
    if totalLams < numFields then
      false
    else
      let expected :=
        mkBVarAppList (.bvar (baseBVar + totalLams))
          ((List.range numFields).map fun j => totalLams - 1 - j)
      body == expected

/-- Verify that `T.casesOn` is Lean's canonical safe `.defnInfo` in module `m`
delegating directly to the kernel-generated `.recInfo` `T.rec` in module `m`
with exact parameter, motive, constructor-aligned minor, index, and scrutinee
wiring. Prevents a crafted `.olean` from replacing `T.casesOn` with a divergent
safe definition while preserving `T.ctorIdx`'s surface syntax. -/
def isCanonicalCasesOn (env : Environment) (m : Name)
    (indVal : InductiveVal) : Bool :=
  let casesName := .str indVal.name "casesOn"
  let recName := .str indVal.name "rec"
  match env.find? casesName, env.getModuleIdxFor? casesName,
      env.find? recName, env.getModuleIdxFor? recName with
  | some casesCi@(.defnInfo casesVal), some casesIdx,
      some (.recInfo recVal), some recIdx =>
    let k := indVal.ctors.length
    let p := indVal.numParams
    let q := indVal.numIndices
    let nmot := recVal.numMotives
    let nmin := recVal.numMinors
    let levelsOk :=
      match casesVal.levelParams with
      | motiveLvl :: rest =>
        rest == indVal.levelParams && !indVal.levelParams.contains motiveLvl &&
          recVal.levelParams == casesVal.levelParams
      | [] => false
    if env.header.moduleNames[casesIdx.toNat]? != some m ||
        env.header.moduleNames[recIdx.toNat]? != some m ||
        casesCi.isUnsafe || casesCi.isPartial ||
        recVal.k || recVal.all != indVal.all ||
        recVal.numParams != p || recVal.numIndices != q ||
        recVal.rules.length != k || nmot == 0 || nmin < k ||
        !levelsOk then
      false
    else
      let expectedMotiveSlot? : Option Nat :=
        match stripNForalls (p + nmot + nmin + q + 1) recVal.type with
        | some retTy =>
          match retTy.getAppFn with
          | .bvar b =>
            let base := nmin + q + 1
            if base <= b && b < base + nmot then
              some (nmot - 1 - (b - base))
            else
              none
          | _ => none
        | none => none
      match expectedMotiveSlot?,
          stripNLams (p + 1 + q + 1 + k) casesVal.value with
      | some motiveSlot, some casesBody =>
        match casesBody.getAppFn with
        | .const fnName fnLvls =>
          let rArgs := casesBody.getAppArgs
          if fnName != recName ||
              fnLvls != casesVal.levelParams.map .param ||
              rArgs.size != p + nmot + nmin + q + 1 then
            false
          else
            let paramsOk := (List.range p).all fun i =>
              rArgs[i]? == some (.bvar (p + q + k + 1 - i))
            let motiveOk :=
              rArgs[p + motiveSlot]? == some (.bvar (q + 1 + k))
            let indicesOk := (List.range q).all fun r =>
              rArgs[p + nmot + nmin + r]? == some (.bvar (q + k - r))
            let scrutOk :=
              rArgs[p + nmot + nmin + q]? == some (.bvar k)
            let minorsOk := (List.range k).all fun cidx =>
              match indVal.ctors[cidx]?, recVal.rules[cidx]? with
              | some ctorName, some rule =>
                match env.find? ctorName with
                | some (.ctorInfo ctorVal) =>
                  if ctorVal.induct != indVal.name ||
                      ctorVal.cidx != cidx ||
                      rule.ctor != ctorName ||
                      rule.nfields != ctorVal.numFields then
                    false
                  else
                    match stripNLams (p + nmot + nmin + rule.nfields) rule.rhs with
                    | some rhsBody =>
                      match rhsBody.getAppFn with
                      | .bvar b =>
                        if rule.nfields <= b && b < rule.nfields + nmin then
                          let minorIdx := rule.nfields + nmin - 1 - b
                          match rArgs[p + nmot + minorIdx]? with
                          | some rMinor =>
                            isCanonicalCasesOnMinor k cidx ctorVal.numFields rMinor
                          | none => false
                        else
                          false
                      | _ => false
                    | none => false
                | _ => false
              | _, _ => false
            paramsOk && motiveOk && indicesOk && scrutOk && minorsOk
        | _ => false
      | _, _ => false
  | _, _, _, _ => false

/-- Return `true` when `ci` is the compiler-generated `T.ctorIdx._impl`
auxiliary paired by Lean 4.37+ (`Lean/Meta/Constructions/CtorIdx.lean`) with a
safe, non-`Prop` multi-constructor inductive `T` in module `m`: foundation
`Init` `getObjTagNat` exists in `env`, `ci` is an `unsafe`, `.opaque`-hint
`.defnInfo` whose parent `T.ctorIdx` is a safe, non-partial, `.regular`-hint
`.defnInfo` in `m` with matching `type` (aligned to `indVal.type` and
`T params... indices... → Nat`), `levelParams`, canonical `T.casesOn`
delegating to kernel `T.rec`, and canonical `T.casesOn` constructor-index body,
and `ci.value` is literally
`fun params... indices... discr => getObjTagNat.{indSortLvl} (T ...) discr`. -/
def isPairedCtorIdxImpl (env : Environment) (m : Name) (ci : ConstantInfo) :
    Bool :=
  if !hasFoundationGetObjTagNat env then false
  else match ci with
  | .defnInfo v =>
    if v.safety != .unsafe || !(v.hints matches .opaque) then false
    else match ci.name with
      | .str parent@(.str indName "ctorIdx") "_impl" =>
        match env.find? indName, env.getModuleIdxFor? indName,
            env.find? parent, env.getModuleIdxFor? parent with
        | some (.inductInfo indVal), some indIdx,
            some parentCi@(.defnInfo parentVal), some pIdx =>
          match inductiveResultSortLevel? indVal.type with
          | some indSortLvl =>
            env.header.moduleNames[indIdx.toNat]? == some m &&
              env.header.moduleNames[pIdx.toNat]? == some m &&
              !indVal.isUnsafe && indVal.numCtors > 1 &&
              indSortLvl.isNeverZero &&
              indVal.levelParams == ci.levelParams &&
              !parentCi.isUnsafe && !parentCi.isPartial &&
              (parentVal.hints matches .regular _) &&
              ci.type == parentCi.type &&
              ci.levelParams == parentCi.levelParams &&
              isCtorIdxParentType indVal parentCi.type &&
              isCanonicalCasesOn env m indVal &&
              isCtorIdxParentBody env indVal parentCi.type parentVal.value &&
              isCtorIdxImplBody indName (indVal.levelParams.map .param)
                (indVal.numParams + indVal.numIndices) indSortLvl
                parentCi.type v.value
          | none => false
        | _, _, _, _ => false
      | _ => false
  | _ => false

/-- Return `true` when `(declName, implName)` is Lean 4.37+'s compiler-generated
`@[implemented_by T.ctorIdx._impl]` entry on `T.ctorIdx` in module `m`, backed
by a verified `isPairedCtorIdxImpl` declaration. -/
def isPairedCtorIdxImplementedBy (env : Environment) (m : Name)
    (declName implName : Name) : Bool :=
  implName == .str declName "_impl" &&
    (match env.getModuleIdxFor? implName with
     | some idx => env.header.moduleNames[idx.toNat]? == some m
     | none => false) &&
    (env.find? implName).any (isPairedCtorIdxImpl env m)

/-- Fail closed when module `m`'s compiled `isModule` header flag `actual`
differs from the `"isModule"` expectation `expected` that `cargo-anneal`
derived from the staged source header. -/
private def validateTargetModuleIsModuleConsistency (m : Name)
    (actual expected : Bool) : IO Unit := do
  if !expected && actual then
    fail s!"module-system artifact unsupported in {m}"
  else if expected && !actual then
    fail s!"non-module artifact mismatch in {m}"

private def oleanHeaderSize : Nat := 88

private def readUInt64LE (bytes : ByteArray) (off : Nat) : Nat :=
  (bytes.get! off).toNat +
  ((bytes.get! (off + 1)).toNat <<< 8) +
  ((bytes.get! (off + 2)).toNat <<< 16) +
  ((bytes.get! (off + 3)).toNat <<< 24) +
  ((bytes.get! (off + 4)).toNat <<< 32) +
  ((bytes.get! (off + 5)).toNat <<< 40) +
  ((bytes.get! (off + 6)).toNat <<< 48) +
  ((bytes.get! (off + 7)).toNat <<< 56)

private def alignUp64K (n : Nat) : Nat :=
  ((n + 65535) / 65536) * 65536

namespace ModuleDataLayoutV435
def numObjs
    (_ : Bool → Array Import → Array Name → Array ConstantInfo → Array Name →
      Array (Name × Array EnvExtensionEntry) → ModuleData) : Nat :=
  5
end ModuleDataLayoutV435

namespace ModuleDataLayoutV437
def numObjs {α β : Type}
    (_ : Bool → Array Import → Array Name → Array ConstantInfo → Array Name →
      Array (Name × Array EnvExtensionEntry) → α → β → ModuleData) : Nat :=
  7
end ModuleDataLayoutV437

open ModuleDataLayoutV435 ModuleDataLayoutV437 in
/-- Object-field count of `Lean.ModuleData` in the active Lean toolchain,
statically checked against `@ModuleData.mk` (`5` in Lean 4.35; `7` in Lean
4.37+ after `constTrie?` and `extraConstTrie?` were added). -/
def expectedModuleDataNumObjs : Nat :=
  numObjs @ModuleData.mk

/-- Minimum byte size of a serialized `Lean.ModuleData` constructor object
(8-byte header + `expectedModuleDataNumObjs` 8-byte pointers + 8-byte padded
scalar section carrying `isModule : Bool`). -/
def expectedModuleDataBytes : Nat :=
  8 + expectedModuleDataNumObjs * 8 + 8

/-- Pure, bounds-checked read of `ModuleData.isModule` from the root object of
a primary `.olean` v2 file without invoking `CompactedRegion.read` or `mmap`. -/
private def parsePrimaryOleanIsModule (m : Name) (bytes : ByteArray)
    (baseAddr : Nat) : IO Bool := do
  if bytes.size < oleanHeaderSize + 8 then
    fail s!"truncated olean root pointer in {m}"
  let rootPtr := readUInt64LE bytes oleanHeaderSize
  if rootPtr < baseAddr then
    fail s!"invalid olean root pointer in {m}"
  let rootOff := rootPtr - baseAddr
  if rootOff % 8 != 0 then
    fail s!"unaligned olean root pointer in {m}"
  if rootOff < oleanHeaderSize + 8 ||
      rootOff + expectedModuleDataBytes > bytes.size then
    fail s!"out-of-bounds olean root object in {m}"
  let numObjs := (bytes.get! (rootOff + 6)).toNat
  let tag := (bytes.get! (rootOff + 7)).toNat
  let scalarOff := rootOff + 8 + numObjs * 8
  if tag != 0 || numObjs != expectedModuleDataNumObjs then
    fail s!"invalid olean ModuleData layout in {m}"
  let flag := bytes.get! scalarOff
  if flag == 0 then
    return false
  else if flag == 1 then
    return true
  else
    fail s!"invalid olean isModule flag in {m}"

/-- Validate `.olean*` / `.ir` artifact part counts for module `m`: non-module
artifacts accept a single monolithic `.olean`, while Lean 4 `module`
artifacts accept `.olean` plus optional `.olean.server` / `.olean.private`
sidecars (never `.ir` when `allowIr` is `false`). -/
def validateTargetArtifactParts (m : Name) (oleanPartCount : Nat)
    (irEmpty isModuleArtifact : Bool) (allowIr : Bool := false) : IO Unit := do
  let irOk := allowIr || irEmpty
  let partsOk :=
    if isModuleArtifact then
      oleanPartCount >= 1 && oleanPartCount <= 3 && irOk
    else
      oleanPartCount == 1 && irOk
  unless partsOk do
    fail s!"companion artifact parts unsupported in {m}"

/-- Validate a chained sequence of `.olean*` or `.ir.sig`/`.ir` binary region
parts for module `m`: v2 magic, 64 KiB base-address alignment, 64-bit
address-range bounds, 8-byte-aligned in-bounds `ModuleData` root object for
both primary and companion parts, matching 80-byte companion headers, and
64 KiB-aligned companion base-address chaining. Returns the primary part's
`isModule` flag. -/
def validateOleanRegionChain (m : Name) (parts : Array System.FilePath)
    (expectedIsModule? : Option Bool := none) : IO Bool := do
  let mut prefix0 : Option ByteArray := none
  let mut prevEndAligned : Option Nat := none
  let mut primaryIsMod : Option Bool := none
  let mut regions : Array (Nat × ByteArray) := #[]
  for partPath in parts do
    let bytes ← try
      IO.FS.readBinFile partPath
    catch e =>
      throw <| IO.userError
        s!"missing or unreadable artifact part {partPath} for {m}: {e}"
    if bytes.size < oleanHeaderSize then
      fail s!"truncated olean header in {m}"
    let magicOk :=
      bytes.get! 0 == 'o'.toNat.toUInt8 &&
      bytes.get! 1 == 'l'.toNat.toUInt8 &&
      bytes.get! 2 == 'e'.toNat.toUInt8 &&
      bytes.get! 3 == 'a'.toNat.toUInt8 &&
      bytes.get! 4 == 'n'.toNat.toUInt8 &&
      bytes.get! 5 == 2
    unless magicOk do
      fail s!"invalid olean v2 header in {m}"
    let hdrPrefix := bytes.extract 0 80
    let baseAddr := readUInt64LE bytes 80
    if baseAddr % 65536 != 0 then
      fail s!"unaligned olean base address in {m}"
    if baseAddr + bytes.size >= UInt64.size then
      fail s!"olean address range overflow in {m}"
    regions := regions.push (baseAddr, bytes)
    match prefix0, prevEndAligned with
    | none, _ =>
      let isMod ← parsePrimaryOleanIsModule m bytes baseAddr
      if let some expected := expectedIsModule? then
        validateTargetModuleIsModuleConsistency m isMod expected
      primaryIsMod := some isMod
      prefix0 := some hdrPrefix
      prevEndAligned := some (alignUp64K (baseAddr + bytes.size))
    | some expectedPrefix, some expectedBase =>
      unless hdrPrefix == expectedPrefix do
        fail s!"mismatched olean companion header in {m}"
      unless baseAddr == expectedBase do
        fail s!"mismatched olean companion base address in {m}"
      if bytes.size < oleanHeaderSize + 8 then
        fail s!"truncated olean companion root pointer in {m}"
      let rootPtr := readUInt64LE bytes oleanHeaderSize
      let mut resolved : Option (ByteArray × Nat) := none
      for (rBase, rBytes) in regions do
        if rBase <= rootPtr && rootPtr < rBase + rBytes.size then
          resolved := some (rBytes, rootPtr - rBase)
      let some (rBytes, rootOff) := resolved
        | fail s!"out-of-bounds olean companion root object in {m}"
      if rootOff % 8 != 0 then
        fail s!"unaligned olean companion root pointer in {m}"
      if rootOff < oleanHeaderSize + 8 ||
          rootOff + expectedModuleDataBytes > rBytes.size then
        fail s!"out-of-bounds olean companion root object in {m}"
      let numObjs := (rBytes.get! (rootOff + 6)).toNat
      let tag := rBytes.get! (rootOff + 7)
      unless numObjs == expectedModuleDataNumObjs && tag == 0 do
        fail s!"invalid olean companion ModuleData layout in {m}"
      let isModByte := rBytes.get! (rootOff + 8 + expectedModuleDataNumObjs * 8)
      unless isModByte == 0 || isModByte == 1 do
        fail s!"invalid olean companion isModule flag in {m}"
      prevEndAligned := some (alignUp64K (baseAddr + bytes.size))
    | _, _ =>
      fail s!"inconsistent olean companion sequence in {m}"
  let some isMod := primaryIsMod
    | fail s!"missing primary olean artifact for {m}"
  return isMod

/-- Validate `.olean*` binary headers, 64 KiB base-address alignment, 64-bit
address-range bounds, 8-byte root-pointer alignment, companion base-address
chaining, and primary-part `isModule` policy before `importEnv` or
`importCorrEnv` mmaps regions via `CompactedRegion.read`. -/
def validateOleanPartsPreImport (m : Name) (parts : Array System.FilePath)
    (irEmpty : Bool) (allowIr : Bool) (expectedIsModule? : Option Bool) :
    IO Bool := do
  match expectedIsModule? with
  | some expected =>
    validateTargetArtifactParts m parts.size irEmpty expected allowIr
  | none =>
    let irOk := allowIr || irEmpty
    unless parts.size >= 1 && parts.size <= 3 && irOk do
      fail s!"companion artifact parts unsupported in {m}"
  let isMod ← validateOleanRegionChain m parts expectedIsModule?
  validateTargetArtifactParts m parts.size irEmpty isMod allowIr
  return isMod

/-- Validate target `.olean*` binary headers, companion base-address chaining,
and primary-part `isModule` policy before `importEnv` mmaps `.olean.server` or
`.olean.private` companion regions via `CompactedRegion.read`. -/
def validateTargetArtifactPreImport (m : Name) (art : ImportArtifacts)
    (expectedIsModule : Bool) : IO Unit := do
  discard <| validateOleanPartsPreImport m (art.oleanParts true)
    art.irParts.isEmpty (allowIr := false) (some expectedIsModule)

/-- Return the human-readable kind tag for a kernel `ConstantInfo`. -/
def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Verify that two `ConstantInfo` entries match across kind, safety,
universes, type, stored value, reducibility hints, mutual `all` block, and
constructor/recursor/quotient payload fields. -/
def sameConstantShape (a b : ConstantInfo) : Bool :=
  let kindAndFlags :=
    a.name == b.name && kind a == kind b &&
    a.isUnsafe == b.isUnsafe && a.isPartial == b.isPartial &&
    a.levelParams == b.levelParams && a.type == b.type &&
    a.value? true == b.value? true && a.all == b.all
  if !kindAndFlags then
    false
  else
    match a, b with
    | .defnInfo da, .defnInfo db =>
      da.hints == db.hints
    | .inductInfo ia, .inductInfo ib =>
      ia.numParams == ib.numParams && ia.numIndices == ib.numIndices &&
      ia.ctors == ib.ctors && ia.numNested == ib.numNested &&
      ia.isRec == ib.isRec && ia.isReflexive == ib.isReflexive
    | .ctorInfo ca, .ctorInfo cb =>
      ca.induct == cb.induct && ca.cidx == cb.cidx &&
      ca.numParams == cb.numParams && ca.numFields == cb.numFields
    | .recInfo ra, .recInfo rb =>
      ra.all == rb.all &&
      ra.numParams == rb.numParams && ra.numIndices == rb.numIndices &&
      ra.numMotives == rb.numMotives && ra.numMinors == rb.numMinors &&
      ra.k == rb.k &&
      ra.rules.map (fun r => (r.ctor, r.nfields, r.rhs)) ==
        rb.rules.map (fun r => (r.ctor, r.nfields, r.rhs))
    | .quotInfo qa, .quotInfo qb =>
      match qa.kind, qb.kind with
      | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
      | _, _ => false
    | _, _ => true

/-- Strict structural equality for `ConstantInfo` comparing all `Expr` fields
with `Expr.equal` (preserving binder names and `BinderInfo`, unlike `Expr.eqv`
/ `BEq Expr`). Used by `validateModuleDataTries` to verify Lean 4.37+
`ModuleData.constTrie?` leaves against the validated `constants` array. -/
def sameStrictConstantShape (a b : ConstantInfo) : Bool :=
  let sameOptExpr : Option Expr → Option Expr → Bool
    | some e1, some e2 => e1.equal e2
    | none, none => true
    | _, _ => false
  let kindAndFlags :=
    a.name == b.name && kind a == kind b &&
    a.isUnsafe == b.isUnsafe && a.isPartial == b.isPartial &&
    a.levelParams == b.levelParams && a.type.equal b.type &&
    sameOptExpr (a.value? true) (b.value? true) && a.all == b.all
  if !kindAndFlags then
    false
  else
    match a, b with
    | .defnInfo da, .defnInfo db =>
      da.hints == db.hints
    | .inductInfo ia, .inductInfo ib =>
      ia.numParams == ib.numParams && ia.numIndices == ib.numIndices &&
      ia.ctors == ib.ctors && ia.numNested == ib.numNested &&
      ia.isRec == ib.isRec && ia.isReflexive == ib.isReflexive
    | .ctorInfo ca, .ctorInfo cb =>
      ca.induct == cb.induct && ca.cidx == cb.cidx &&
      ca.numParams == cb.numParams && ca.numFields == cb.numFields
    | .recInfo ra, .recInfo rb =>
      ra.all == rb.all &&
      ra.numParams == rb.numParams && ra.numIndices == rb.numIndices &&
      ra.numMotives == rb.numMotives && ra.numMinors == rb.numMinors &&
      ra.k == rb.k &&
      ra.rules.length == rb.rules.length &&
      (ra.rules.zip rb.rules).all fun (r1, r2) =>
        r1.ctor == r2.ctor && r1.nfields == r2.nfields &&
        r1.rhs.equal r2.rhs
    | .quotInfo qa, .quotInfo qb =>
      match qa.kind, qb.kind with
      | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
      | _, _ => false
    | _, _ => true

/-- Verify that a companion `.olean` / `.olean.server` constant `compCi` matches
its `.olean.private` counterpart `privCi`: either full structural equality of a
non-`unsafe` constant (`!compCi.isUnsafe && sameConstantShape privCi compCi`)
or, under `isMod = true`, Lean's module-system body erasure of a non-`unsafe`
`.thmInfo` / `.defnInfo` / `.opaqueInfo` to `.axiomInfo ax` with identical
`name`, `levelParams`, and `type` and `ax.isUnsafe == privCi.isPartial`
(`https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/AddDecl.lean#L113-L127`,
which maps `DefinitionSafety.partial`—such as a non-`@[expose]` recursive
definition's `<f>._unsafe_rec` auxiliary—to `AxiomVal.isUnsafe = true`). -/
def isValidCompanionConstant (isMod : Bool) (privCi compCi : ConstantInfo)
    (allowCtorIdxImpl : Bool := false) : Bool :=
  if allowCtorIdxImpl then
    sameConstantShape privCi compCi ||
      (isMod && match privCi, compCi with
        | .defnInfo _, .axiomInfo ax =>
          ax.isUnsafe &&
            compCi.name == privCi.name &&
            compCi.levelParams == privCi.levelParams &&
            compCi.type == privCi.type
        | _, _ => false)
  else
    !privCi.isUnsafe && (
      (!compCi.isUnsafe && sameConstantShape privCi compCi) ||
      (isMod && match privCi, compCi with
        | .thmInfo _, .axiomInfo ax
        | .defnInfo _, .axiomInfo ax
        | .opaqueInfo _, .axiomInfo ax =>
          ax.isUnsafe == privCi.isPartial &&
            compCi.name == privCi.name &&
            compCi.levelParams == privCi.levelParams &&
            compCi.type == privCi.type
        | _, _ => false))

/-! ## Explicit raw-`UInt64` cached-metadata validation -/

/-- Pointer-identity memoization sets used while validating cached `Name.hash`,
`Level.data`, and `Expr.data` words.

Standard `Std.HashSet` instances hash and compare via the very cached fields
under inspection and could skip a distinct heap node whose structural twin had
valid metadata. Keying strictly on physical pointer identity (`PtrSet`) checks
every distinct deserialized object while keeping shared DAG traversal linear. -/
private unsafe structure CachedMetaMemo where
  names : PtrSet Name := mkPtrSet
  levels : PtrSet Level := mkPtrSet
  exprs : PtrSet Expr := mkPtrSet

/-- Recompute `Name.hash` from validated children and fail closed on any
raw-`UInt64` bit mismatch against the stored computed field.

The formulas mirror pinned Lean `Init/Prelude.lean` (`Name.hash`). We compare
raw `UInt64` words rather than performing a structural pattern-match rebuild
because Lean's compiler can optimize non-recursive match-and-reconstruct
branches into constructor reuse (returning the original heap pointer and
preserving tampered cached words). -/
private unsafe def validateNameCachedHash (ref : IO.Ref CachedMetaMemo)
    (ctx : String) : Name → IO Unit
  | n => do
    -- Use `modifyGet` (never `ref.get` + `ref.set`) so `CachedMetaMemo` keeps
    -- reference count 1 and `PtrSet.insert` mutates in place in O(1).
    if (← ref.modifyGet fun st => (st.names.contains n, st)) then
      return ()
    let expected : UInt64 ← match n with
      | .anonymous => pure (.ofNatLT 1723 (of_decide_eq_true rfl))
      | .str p s =>
        validateNameCachedHash ref ctx p
        pure (mixHash p.hash s.hash)
      | .num p v =>
        validateNameCachedHash ref ctx p
        let vHash : UInt64 :=
          if h : v < UInt64.size then
            UInt64.ofNatLT v h
          else
            UInt64.ofNatLT 17 (of_decide_eq_true rfl)
        pure (mixHash p.hash vHash)
    unless expected == n.hash do
      throw <| IO.userError
        s!"cached metadata mismatch in {ctx}: Name.hash expected {expected}, found {n.hash}"
    ref.modify fun st => { st with names := st.names.insert n }

/-- Recompute `Level.data` from validated children and fail closed on any
raw-`UInt64` mismatch against the stored computed field (`Lean/Level.lean`). -/
private unsafe def validateLevelCachedData (ref : IO.Ref CachedMetaMemo)
    (ctx : String) : Level → IO Unit
  | l => do
    if (← ref.modifyGet fun st => (st.levels.contains l, st)) then
      return ()
    let expected : Level.Data ← match l with
      | .zero => pure (Level.mkData 2221 0 false false)
      | .mvar mvarId =>
        validateNameCachedHash ref ctx mvarId.name
        pure (Level.mkData (mixHash 2237 (hash mvarId)) 0 true false)
      | .param name =>
        validateNameCachedHash ref ctx name
        pure (Level.mkData (mixHash 2239 (hash name)) 0 false true)
      | .succ u =>
        validateLevelCachedData ref ctx u
        pure (Level.mkData (mixHash 2243 u.data.hash) (u.data.depth.toNat + 1)
          u.data.hasMVar u.data.hasParam)
      | .max u v =>
        validateLevelCachedData ref ctx u
        validateLevelCachedData ref ctx v
        pure (Level.mkData (mixHash 2251 (mixHash u.data.hash v.data.hash))
          (Nat.max u.data.depth.toNat v.data.depth.toNat + 1)
          (u.data.hasMVar || v.data.hasMVar)
          (u.data.hasParam || v.data.hasParam))
      | .imax u v =>
        validateLevelCachedData ref ctx u
        validateLevelCachedData ref ctx v
        pure (Level.mkData (mixHash 2267 (mixHash u.data.hash v.data.hash))
          (Nat.max u.data.depth.toNat v.data.depth.toNat + 1)
          (u.data.hasMVar || v.data.hasMVar)
          (u.data.hasParam || v.data.hasParam))
    let expectedBits : UInt64 := expected
    let actualBits : UInt64 := l.data
    unless expectedBits == actualBits do
      throw <| IO.userError
        s!"cached metadata mismatch in {ctx}: Level.data expected {expectedBits}, found {actualBits}"
    ref.modify fun st => { st with levels := st.levels.insert l }

/-- Validate `Name` hashes embedded in `Expr.mdata` key-value metadata. -/
private unsafe def validateMDataCachedNames (ref : IO.Ref CachedMetaMemo)
    (ctx : String) (m : MData) : IO Unit := do
  for (k, v) in m.entries do
    validateNameCachedHash ref ctx k
    if let .ofName n := v then
      validateNameCachedHash ref ctx n

/-- Freshly compute `Expr.data` for each `Expr` constructor from validated
child fields using the active Lean toolchain's own `Expr` computed-field
constructors.

Each helper is `@[noinline]` and receives only unpacked fields (never the
deserialized parent `Expr`), preventing Lean's compiler from reusing the parent
heap object and preserving a tampered cached `Expr.data` word while staying
portable across Lean releases whose `Expr.mkData` hash width/mixing changes. -/
@[noinline] private def freshExprConstData (n : Name) (lvls : List Level) : Expr.Data :=
  (Expr.const n lvls).data

@[noinline] private def freshExprBVarData (idx : Nat) : Expr.Data :=
  (Expr.bvar idx).data

@[noinline] private def freshExprSortData (lvl : Level) : Expr.Data :=
  (Expr.sort lvl).data

@[noinline] private def freshExprFVarData (fvarId : FVarId) : Expr.Data :=
  (Expr.fvar fvarId).data

@[noinline] private def freshExprMVarData (mvarId : MVarId) : Expr.Data :=
  (Expr.mvar mvarId).data

@[noinline] private def freshExprMDataData (m : MData) (body : Expr) : Expr.Data :=
  (Expr.mdata m body).data

@[noinline] private def freshExprProjData (s : Name) (i : Nat) (body : Expr) : Expr.Data :=
  (Expr.proj s i body).data

@[noinline] private def freshExprAppData (f a : Expr) : Expr.Data :=
  (Expr.app f a).data

@[noinline] private def freshExprLamData (n : Name) (t b : Expr) (bi : BinderInfo) : Expr.Data :=
  (Expr.lam n t b bi).data

@[noinline] private def freshExprForallEData (n : Name) (t b : Expr) (bi : BinderInfo) :
    Expr.Data :=
  (Expr.forallE n t b bi).data

@[noinline] private def freshExprLetEData (n : Name) (t v b : Expr) (nondep : Bool) : Expr.Data :=
  (Expr.letE n t v b nondep).data

@[noinline] private def freshExprLitData (l : Literal) : Expr.Data :=
  (Expr.lit l).data

/-- Recompute `Expr.data` from validated children via the toolchain-portable
`@[noinline] freshExpr*Data` helpers and fail closed on any raw-`UInt64`
mismatch against the stored computed field (`Lean/Expr.lean`).

Every cached bit packed by the active Lean toolchain's `Expr.Data` layout
(hash, `approxDepth`, `hasFVar`, `hasExprMVar`, `hasLevelMVar`,
`hasLevelParam`, and `looseBVarRange`) is checked by comparing the exact
64-bit `UInt64` word. -/
private unsafe def validateExprCachedData (ref : IO.Ref CachedMetaMemo)
    (ctx : String) : Expr → IO Unit
  | e => do
    if (← ref.modifyGet fun st => (st.exprs.contains e, st)) then
      return ()
    let expected : Expr.Data ← match e with
      | .const n lvls =>
        validateNameCachedHash ref ctx n
        for lvl in lvls do
          validateLevelCachedData ref ctx lvl
        pure (freshExprConstData n lvls)
      | .bvar idx =>
        pure (freshExprBVarData idx)
      | .sort lvl =>
        validateLevelCachedData ref ctx lvl
        pure (freshExprSortData lvl)
      | .fvar fvarId =>
        validateNameCachedHash ref ctx fvarId.name
        pure (freshExprFVarData fvarId)
      | .mvar mvarId =>
        validateNameCachedHash ref ctx mvarId.name
        pure (freshExprMVarData mvarId)
      | .mdata m body =>
        validateMDataCachedNames ref ctx m
        validateExprCachedData ref ctx body
        pure (freshExprMDataData m body)
      | .proj s i body =>
        validateNameCachedHash ref ctx s
        validateExprCachedData ref ctx body
        pure (freshExprProjData s i body)
      | .app f a =>
        validateExprCachedData ref ctx f
        validateExprCachedData ref ctx a
        pure (freshExprAppData f a)
      | .lam n t b bi =>
        validateNameCachedHash ref ctx n
        validateExprCachedData ref ctx t
        validateExprCachedData ref ctx b
        pure (freshExprLamData n t b bi)
      | .forallE n t b bi =>
        validateNameCachedHash ref ctx n
        validateExprCachedData ref ctx t
        validateExprCachedData ref ctx b
        pure (freshExprForallEData n t b bi)
      | .letE n t v b nondep =>
        validateNameCachedHash ref ctx n
        validateExprCachedData ref ctx t
        validateExprCachedData ref ctx v
        validateExprCachedData ref ctx b
        pure (freshExprLetEData n t v b nondep)
      | .lit l =>
        pure (freshExprLitData l)
    let expectedBits : UInt64 := expected
    let actualBits : UInt64 := e.data
    unless expectedBits == actualBits do
      throw <| IO.userError
        s!"cached metadata mismatch in {ctx}: Expr.data expected {expectedBits}, found {actualBits}"
    ref.modify fun st => { st with exprs := st.exprs.insert e }

/-- Validate every cached `Name.hash`, `Level.data`, and `Expr.data` word
reachable inside a `ConstantInfo` (name, level parameters, type, value,
inductive/constructor metadata, and recursor rules). -/
private unsafe def validateConstantInfoCachedMetadata
    (ref : IO.Ref CachedMetaMemo) (ci : ConstantInfo) : IO Unit := do
  let ctx := s!"declaration {ci.name}"
  validateNameCachedHash ref ctx ci.name
  for lp in ci.levelParams do
    validateNameCachedHash ref ctx lp
  validateExprCachedData ref ctx ci.type
  match ci with
  | .defnInfo v =>
    validateExprCachedData ref ctx v.value
    for a in v.all do validateNameCachedHash ref ctx a
  | .thmInfo v =>
    validateExprCachedData ref ctx v.value
    for a in v.all do validateNameCachedHash ref ctx a
  | .opaqueInfo v =>
    validateExprCachedData ref ctx v.value
    for a in v.all do validateNameCachedHash ref ctx a
  | .inductInfo v =>
    for a in v.all do validateNameCachedHash ref ctx a
    for c in v.ctors do validateNameCachedHash ref ctx c
  | .ctorInfo v =>
    validateNameCachedHash ref ctx v.induct
  | .recInfo v =>
    for a in v.all do validateNameCachedHash ref ctx a
    for r in v.rules do
      validateNameCachedHash ref ctx r.ctor
      validateExprCachedData ref ctx r.rhs
  | .axiomInfo _ | .quotInfo _ => pure ()

private unsafe def validateConstantsCachedMetadataImpl
    (constants : Array ConstantInfo) : IO Unit := do
  let ref ← IO.mkRef ({} : CachedMetaMemo)
  for ci in constants do
    validateConstantInfoCachedMetadata ref ci

/-- Validate every cached `Name.hash`, `Level.data`, and `Expr.data` word across
`constants` using pointer-identity memoization. Fails closed on any single-bit
discrepancy before declarations reach kernel replay. -/
@[implemented_by validateConstantsCachedMetadataImpl]
def validateConstantsCachedMetadata (_constants : Array ConstantInfo) : IO Unit :=
  throw <| IO.userError
    "cached metadata validator requires runtime implementation"

private unsafe def validateNamesCachedHashImpl
    (ctx : String) (names : Array Name) : IO Unit := do
  let ref ← IO.mkRef ({} : CachedMetaMemo)
  for n in names do
    validateNameCachedHash ref ctx n

/-- Validate every cached `Name.hash` word across `names` using
pointer-identity memoization. Used to check deserialized `ConstTrie` keys on
Lean 4.37+. -/
@[implemented_by validateNamesCachedHashImpl]
def validateNamesCachedHash (_ctx : String) (_names : Array Name) : IO Unit :=
  throw <| IO.userError
    "cached name-hash validator requires runtime implementation"

/-- Elaborator-selected check ensuring Lean 4.37+'s deserialized
`ModuleData.constTrie?` and `ModuleData.extraConstTrie?` match the validated
`constNames`/`constants` and `extraConstNames` arrays structurally on every
`.olean` part and carry intact raw `Name.hash`, `Level.data`, and `Expr.data`
cached metadata words on every deserialized trie key and `ConstantInfo` leaf
(and statically asserting the 5-field `ModuleData.mk` layout on Lean 4.35
where `Lean.ConstTrie` does not exist). -/
elab "checkModuleDataTries" m:term:max data:term:max eqCi:term:max
    valConsts:term:max valNames:term:max failFn:term:max : term => do
  let env ← Lean.getEnv
  if env.contains `Lean.ConstTrie then
    let stx ← `(show IO Unit from do
      let md : ModuleData := $data
      let eqCiFn : ConstantInfo → ConstantInfo → Bool := $eqCi
      let valConstsFn : Array ConstantInfo → IO Unit := $valConsts
      let valNamesFn : String → Array Name → IO Unit := $valNames
      let failIt : String → IO Unit := $failFn
      let eqTrie {α : Type} (eqVal : α → α → Bool)
          (a b : ConstTrie α) : Bool := Id.run do
        let mut stack : List (ConstTrie α × ConstTrie α) := [(a, b)]
        while !stack.isEmpty do
          let (t1, t2) :: rest := stack | break
          stack := rest
          match t1, t2 with
          | .leaf k1 v1, .leaf k2 v2 =>
            if k1 != k2 || !eqVal v1 v2 then return false
          | .inner k1 c1, .inner k2 c2 =>
            if k1 != k2 || c1.size != c2.size then return false
            for i in [:c1.size] do
              stack := (c1[i]!, c2[i]!) :: stack
          | .node k1 v1 c1, .node k2 v2 c2 =>
            if k1 != k2 || !eqVal v1 v2 || c1.size != c2.size then return false
            for i in [:c1.size] do
              stack := (c1[i]!, c2[i]!) :: stack
          | _, _ => return false
        return true
      let collectTrie {α : Type} (t : ConstTrie α) : Array Name × Array α := Id.run do
        let mut stack : List (ConstTrie α) := [t]
        let mut keys : Array Name := #[]
        let mut vals : Array α := #[]
        while !stack.isEmpty do
          let cur :: rest := stack | break
          stack := rest
          match cur with
          | .leaf k v =>
            keys := keys.push k
            vals := vals.push v
          | .inner k cs =>
            keys := keys.push k
            for c in cs do
              stack := c :: stack
          | .node k v cs =>
            keys := keys.push k
            vals := vals.push v
            for c in cs do
              stack := c :: stack
        return (keys, vals)
      match md.constTrie? with
      | none =>
        failIt s!"missing ModuleData constTrie in {$m}"
      | some ct =>
        let expected := ConstTrie.ofArrays md.constNames md.constants
        unless eqTrie eqCiFn ct expected do
          failIt s!"mismatched ModuleData constTrie in {$m}"
        let (ctKeys, ctVals) := collectTrie ct
        valNamesFn s!"constTrie {$m}" ctKeys
        valConstsFn ctVals
      match md.extraConstTrie? with
      | none =>
        failIt s!"missing ModuleData extraConstTrie in {$m}"
      | some ect =>
        let expected := ConstTrie.ofNames md.extraConstNames
        unless eqTrie (fun _ _ => true) ect expected do
          failIt s!"mismatched ModuleData extraConstTrie in {$m}"
        let (ectKeys, _) := collectTrie ect
        valNamesFn s!"extraConstTrie {$m}" ectKeys)
    Lean.Elab.Term.elabTerm stx (some (mkApp (mkConst ``IO) (mkConst ``Unit)))
  else
    let stx ← `(show IO Unit from do
      let _ : Bool → Array Import → Array Name → Array ConstantInfo →
          Array Name → Array (Name × Array EnvExtensionEntry) → ModuleData :=
        @ModuleData.mk
      let _ := ($m : Name)
      let _ := ($data : ModuleData)
      let _ := ($eqCi : ConstantInfo → ConstantInfo → Bool)
      let _ := ($valConsts : Array ConstantInfo → IO Unit)
      let _ := ($valNames : String → Array Name → IO Unit)
      let _ := ($failFn : String → IO Unit)
      pure ())
    Lean.Elab.Term.elabTerm stx (some (mkApp (mkConst ``IO) (mkConst ``Unit)))

/-- Verify that any serialized lookup tries (`constTrie?`, `extraConstTrie?`)
carried by `data` on Lean 4.37+ match `data.constNames`/`data.constants` and
`data.extraConstNames` structurally and pass raw cached-metadata validation on
every deserialized trie key and `ConstantInfo` copy, failing closed on any
forged or tampered trie entry. -/
def validateModuleDataTries (m : Name) (data : ModuleData) : IO Unit :=
  checkModuleDataTries m data sameStrictConstantShape
    validateConstantsCachedMetadata validateNamesCachedHash fail

/-- Return `true` when `a` and `b` agree on kind, name, universe parameters,
type, mutual block, safety, and value (including theorem proofs and `opaque`
bodies), which covers every pair of declarations Lean's import admits under
one name (theorems and axioms). Lean 4.34.1's `ConstantInfo` has no `BEq`. -/
def sameConstantInfo (a b : ConstantInfo) : Bool :=
  let kind : ConstantInfo → Nat
    | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2
    | .opaqueInfo _ => 3 | .quotInfo _ => 4 | .inductInfo _ => 5
    | .ctorInfo _ => 6 | .recInfo _ => 7
  kind a == kind b && a.name == b.name && a.levelParams == b.levelParams &&
    a.type == b.type && a.all == b.all && a.isUnsafe == b.isUnsafe &&
    a.isPartial == b.isPartial &&
    a.value? (allowOpaque := true) == b.value? (allowOpaque := true)

/-- Return `true` when `n`'s last component is a suffix Lean uses for lazily
realized equation-style theorems (`eq_<n>`, `eq_def`, `eq_unfold`,
`else_eq`, `induct`, `induct_unfolding`, `fun_cases`, `fun_cases_unfolding`,
`congr_simp`, `hinj`, `hcongr_<n>`, `congr_eq_<n>`), which independent modules
may each realize with an identical header. -/
def isRealizedTheoremName (n : Name) : Bool :=
  match n with
  | .str _ s =>
    let digitsAfter (pfx : String) : Bool :=
      match s.dropPrefix? pfx with
      | some rest => !rest.isEmpty && rest.all Char.isDigit
      | none => false
    ["eq_def", "eq_unfold", "else_eq", "induct", "induct_unfolding",
      "fun_cases", "fun_cases_unfolding", "congr_simp", "hinj"].contains s ||
      digitsAfter "eq_" || digitsAfter "hcongr_" || digitsAfter "congr_eq_"
  | _ => false

/-- Entries of `ext` serialized in one module part `data`.

The pinned `setImportedEntries` reads module entries the same way: it matches
each `(extName, entries)` pair of `ModuleData.entries` against registered
extension names and stores `entries` unchanged as that extension's `Array α`.
Where `setImportedEntries` keeps only the last pair for a repeated name, this
returns the entries of every pair named `ext.name`.
https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Environment.lean#L1931-L1949 -/
private def partExtEntries {α β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (data : ModuleData) : Array α :=
  data.entries.foldl (init := #[]) fun acc (extName, entries) =>
    if extName == ext.name then
      acc ++ unsafe (unsafeCast entries : Array α)
    else
      acc

private def collectPartNames {α β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (data : ModuleData)
    (extract : α → Name) (acc : NameSet) : NameSet :=
  (partExtEntries ext data).foldl (fun s entry => s.insert (extract entry)) acc

private def csimpEntryFromDecl :
    ScopedEnvExtension.Entry Compiler.CSimp.Entry → Name
  | .global e | .scoped _ e => e.fromDeclName

/-- Compiler override subjects (`@[implemented_by]`, `@[extern]`, `@[csimp]`)
read directly from every serialized `.olean*` and `.ir*` part of a module
without relying on `getModuleEntries` (which retains only the single part
selected by `finalizeImport` and only the last repeated `(extName, entries)`
pair). -/
structure TargetCompilerOverrides where
  implementedBy : NameSet := {}
  externDecls : NameSet := {}
  csimp : NameSet := {}

def collectPartTargetOverrides (env : Environment) (data : ModuleData)
    (modName : Name) (init : TargetCompilerOverrides := {}) :
    TargetCompilerOverrides :=
  { implementedBy :=
      (partExtEntries Compiler.implementedByAttr.ext data).foldl
        (fun s (declName, implName) =>
          if isPairedCtorIdxImplementedBy env modName declName implName then s
          else s.insert declName)
        init.implementedBy
    externDecls :=
      collectPartNames externAttr.ext data Prod.fst init.externDecls
    csimp :=
      collectPartNames Compiler.CSimp.ext.ext data csimpEntryFromDecl
        init.csimp }

/-- Read every `.olean*` and `.ir*` part of module `m` that the pinned
`importModulesCore` loads at `level := .private`, returning the `.olean*`
parts and the `.ir*` parts, each in load order and paired with its region. -/
def readImportedModuleParts (arts : NameMap ImportArtifacts) (m : Name) :
    IO (Array (ModuleData × CompactedRegion) ×
      Array (ModuleData × CompactedRegion)) := do
  match arts.find? m with
  | some art =>
    return (← readModuleDataParts (art.oleanParts true),
      ← readModuleDataParts art.irParts)
  | none =>
    let mFile ← findOLean m
    unless (← mFile.pathExists) do
      throw <| IO.userError
        s!"object file '{mFile}' of module {m} does not exist"
    let main ← unsafe CompactedRegion.read (α := ModuleData) mFile #[]
    let olean ← if !main.1.isModule then pure #[main] else do
      let sFile := OLeanLevel.server.adjustFileName mFile
      let server ← unsafe CompactedRegion.read (α := ModuleData) sFile #[main.2]
      let pFile := OLeanLevel.private.adjustFileName mFile
      let priv ← unsafe CompactedRegion.read (α := ModuleData) pFile
        #[main.2, server.2]
      pure #[main, server, priv]
    let irSigFile := mFile.withExtension "ir.sig"
    let ir ← if !(← irSigFile.pathExists) then pure #[] else do
      let irSig ← unsafe CompactedRegion.read (α := ModuleData) irSigFile #[]
      let irFile := mFile.withExtension "ir"
      let irData ← unsafe CompactedRegion.read (α := ModuleData) irFile
        #[irSig.2]
      pure #[irSig, irData]
    return (olean, ir)

/-- Collect `@[implemented_by]`, `@[extern]`, and `@[csimp]` overrides from
every serialized `.olean*` and `.ir*` part of `m` (see
`readImportedModuleParts`), rejecting any `.olean*` companion whose `isModule`
flag differs from the primary `.olean`'s. -/
def collectModuleTargetOverrides (env : Environment)
    (arts : NameMap ImportArtifacts) (m : Name)
    (init : TargetCompilerOverrides := {}) :
    IO (TargetCompilerOverrides × Array (ModuleData × CompactedRegion) ×
      Array (ModuleData × CompactedRegion)) := do
  let (olean, ir) ← readImportedModuleParts arts m
  let some (primary, _) := olean[0]?
    | throw <| IO.userError s!"missing primary olean artifact for {m}"
  for (part, _) in olean do
    unless part.isModule == primary.isModule do
      fail s!"mismatched olean companion isModule flag in {m}"
  let ov := (olean ++ ir).foldl
    (fun acc (data, _) => collectPartTargetOverrides env data m acc) init
  return (ov, olean, ir)

/-- Collect, for every retained non-`Proof` target module in `"targets"`
(`[moduleName, isModule]` pairs), `[moduleName, [encodedConstName, ...],
[encodedPairedName, ...], [encodedOverrideName, ...]]` (`"target-consts"`).

Before importing, each target's `.olean*` parts pass
`validateTargetArtifactPreImport` against the `isModule` expectation that
`cargo-anneal` derived from the staged header. The request's `"artifacts"`
name only the admitted foundation and library `.olean`s plus the compiled
`Model`, `Capture`, `Specification`, and `Expected` `.olean`s; `Proof`
`.olean`s are never listed or mounted. `loadExts := false` skips module
initializers and extension callbacks.

Each inventory comes from the module's full `ModuleData` (`constNames` must
equal `constants.map ConstantInfo.name` without duplicates across the private
and every companion `.olean*` part), so compiler-generated constants (anonymous
and `deriving` instances, structure constructors/projections, `where`/`let rec`
auxiliaries, matchers, and `private` declarations) are attributed to their
defining module. Lean's import admits two modules declaring theorems with equal
headers and then keeps the later module's proof under the earlier module's
index. Every target constant must therefore equal the stored constant, and a
target constant whose name another loaded module also declares is rejected
unless it is a lazily realized equation-style theorem (`isRealizedTheoremName`)
equal to the owning module's, which is then reported under the owning module
only. Any unpaired `unsafe` target constant is rejected. The second list names
paired `p._unsafe_rec` (`partial`, `isPairedUnsafeRec`) and verified Lean
4.37+ `T.ctorIdx._impl` (`unsafe`, `isPairedCtorIdxImpl`) compiler
auxiliaries; the third names the module's `@[implemented_by]`, `@[extern]`,
and `@[csimp]`
subjects, read directly from every serialized `.olean*` and `.ir*` part via
`readImportedModuleParts` and `partExtEntries` (matching `"target-audit"`), and
every serialized `Lean.aliasExtension` entry across all parts is validated
against role, namespace, safety, axiom, opaque, and compiler-override rules. -/
def collectTargetConsts (j : Json) (foundation : Array Name) : IO Json := do
  let libraries ← names j "libraries"
  for lib in libraries do
    if isForbiddenTransitiveLibrary lib then
      fail s!"disallowed transitive sysroot import {lib} in target"
  let targetPairs ← field (α := Array (String × Bool)) j "targets"
  let targets := targetPairs.map (·.1.toName)
  if targets.isEmpty then
    fail "target-consts requires at least one target module"
  let targetRolePairs ← field (α := Array (String × String)) j "targetRoles"
  let mut targetRolesMap : Std.HashMap Name String := {}
  for (mStr, roleStr) in targetRolePairs do
    unless ["model", "capture", "specification", "expected"].contains roleStr do
      fail s!"unknown target role {roleStr} for {mStr}"
    let m := mStr.toName
    if targetRolesMap.contains m then
      fail s!"duplicate targetRoles entry {m}"
    targetRolesMap := targetRolesMap.insert m roleStr
  let targetSet : NameSet :=
    targets.foldl (init := {}) fun acc t => acc.insert t
  unless targetSet.size == targets.size do
    fail "duplicate target-consts module"
  unless targetRolesMap.size == targets.size &&
      targets.all targetRolesMap.contains do
    fail "targetRoles must match targets exactly"
  let foundationSet : NameSet :=
    foundation.foldl (init := {}) fun acc m => acc.insert m
  let librarySet : NameSet :=
    libraries.foldl (init := {}) fun acc m => acc.insert m
  for t in targets do
    if foundation.contains t || libraries.contains t then
      fail s!"target-consts module {t} collides with sysroot module"
  let arts ← artifacts j
  for (tStr, expectedIsModule) in targetPairs do
    let t := tStr.toName
    let some art := arts.find? t
      | fail s!"missing target artifacts for {t}"
    validateTargetArtifactPreImport t art expectedIsModule
  let env ← importEnv j (foundation ++ libraries ++ targets) false
  validateGraph j env
  let mut entries : Array Json := #[]
  let mut targetOverridesCache : Std.HashMap Name TargetCompilerOverrides := {}
  for (tStr, expectedIsModule) in targetPairs do
    let t := tStr.toName
    let some idx := env.header.moduleNames.idxOf? t
      | fail s!"target module {t} missing from imported environment"
    let some data := env.header.moduleData[idx]?
      | throw <| IO.userError s!"module data index out of range for {t}"
    validateTargetModuleIsModuleConsistency t data.isModule expectedIsModule
    unless data.constNames == data.constants.map ConstantInfo.name do
      fail s!"invalid target inventory {t}"
    validateModuleDataTries t data
    let mut seen : NameSet := {}
    let mut privConsts : Std.HashMap Name ConstantInfo := {}
    let mut all : Array String := #[]
    let mut paired : Array String := #[]
    for ci in data.constants do
      if seen.contains ci.name then
        fail s!"duplicate target declaration {ci.name}"
      seen := seen.insert ci.name
      let ciUser := stripRootAndPrivatePrefixes ci.name
      if hasEmptyStrComponent ci.name || hasMalformedRootOrPrivate ciUser then
        fail s!"invalid target constant identifier {ci.name} in {t}"
      privConsts := privConsts.insert ci.name ci
      if ci.isUnsafe && !isPairedCtorIdxImpl env t ci then
        fail s!"target module {t} declares unsafe constant {ci.name}"
      -- A later equal-header theorem replaces the stored constant while
      -- `const2ModIdx` keeps the first module, so the stored constant must
      -- be exactly `ci`, and an admitted collision must equal the owner's.
      unless (env.find? ci.name).any (sameConstantInfo ci) do
        fail s!"target constant {ci.name} of {t} differs from the stored one"
      let owner := env.getModuleIdxFor? ci.name |>.map (·.toNat)
      if owner != some idx then
        let other := owner.bind (env.header.moduleNames[·]?)
        let ownerCi := owner.bind (env.header.moduleData[·]?) |>.bind
          fun d => d.constants.find? (·.name == ci.name)
        unless isRealizedTheoremName ci.name && (ci matches .thmInfo _) &&
            ownerCi.any (sameConstantInfo ci) do
          fail s!"constant {ci.name} declared by {t} and {other}"
        continue
      let enc := encodeCanonName ci.name
      all := all.push enc
      if isPairedUnsafeRec env t ci || isPairedCtorIdxImpl env t ci then
        paired := paired.push enc
    let privExtras : NameSet := .ofList data.extraConstNames.toList
    for n in data.extraConstNames do
      if !seen.contains n && (env.checked.get.find? n).isSome then
        fail s!"uninventoried kernel compiler helper {n}"
    let (targetOv, oleanParts, irParts) ←
      collectModuleTargetOverrides env arts t
    targetOverridesCache := targetOverridesCache.insert t targetOv
    for (partData, _) in oleanParts do
      unless partData.imports == data.imports do
        fail s!"mismatched target companion imports in {t}"
      unless partData.constNames == partData.constants.map ConstantInfo.name do
        fail s!"invalid target inventory {t}"
      validateModuleDataTries t partData
      let mut partSeen : NameSet := {}
      for ci in partData.constants do
        if partSeen.contains ci.name then
          fail s!"duplicate target declaration {ci.name}"
        partSeen := partSeen.insert ci.name
        if ci.isUnsafe &&
            !(privConsts.get? ci.name).any (fun privCi =>
              isValidCompanionConstant data.isModule privCi ci
                (allowCtorIdxImpl := isPairedCtorIdxImpl env t privCi)) then
          fail s!"target module {t} declares unsafe constant {ci.name}"
        let some privCi := privConsts.get? ci.name
          | fail (s!"target companion constant {ci.name} missing from " ++
              s!"private inventory of {t}")
        unless isValidCompanionConstant data.isModule privCi ci
            (allowCtorIdxImpl := isPairedCtorIdxImpl env t privCi) do
          fail s!"mismatched target companion constant {ci.name} in {t}"
      for n in partData.extraConstNames do
        unless privExtras.contains n || privConsts.contains n do
          fail (s!"target companion extraConstName {n} missing from " ++
            s!"private inventory of {t}")
        if !seen.contains n && (env.checked.get.find? n).isSome then
          fail s!"uninventoried kernel compiler helper {n}"
    for (partData, _) in irParts do
      validateModuleDataTries t partData
    let overrideNames :=
      targetOv.implementedBy ++ targetOv.externDecls ++ targetOv.csimp
    let overrides :=
      (overrideNames.toArray.map encodeCanonName).qsort (· < ·)
    let some targetRole := targetRolesMap.get? t
      | fail s!"missing target role for {t}"
    let allowsRoleEdge (srcRole dstRole : String) : Bool :=
      if dstRole == "foundation" || dstRole == "library" then true
      else match srcRole with
        | "model" => dstRole == "model"
        | "capture" => dstRole == "model" || dstRole == "capture"
        | "specification" => dstRole == "model" || dstRole == "specification"
        | "expected" =>
          ["model", "capture", "specification", "expected"].contains dstRole
        | _ => false
    for (partData, _) in oleanParts ++ irParts do
      for (aliasName, targetName) in
          partExtEntries Lean.aliasExtension partData do
        let aliasUser := stripRootAndPrivatePrefixes aliasName
        if aliasUser.hasMacroScopes || hasEmptyStrComponent aliasName ||
            hasMalformedRootOrPrivate aliasUser then
          fail s!"invalid export alias {aliasName} in {t}"
        let aliasRoot := aliasUser.getRoot
        if targetRole != "model" && aliasRoot == `Trusted then
          fail (s!"non-model target module {t} cannot export " ++
            s!"alias {aliasName} in Trusted namespace")
        let badAliasReserved :=
          if aliasRoot == `Captured then targetRole != "capture"
          else if aliasRoot == `Expected then targetRole != "expected"
          else if aliasRoot == `Proof then
            targetRole != "proof" || isAnnealModuleName t
          else if aliasRoot == `Anneal then
            targetRole != "proof" || !isAnnealModuleName t
          else if aliasRoot == `Specs then true
          else reservedKernelRoots.contains aliasRoot
        if badAliasReserved then
          fail (s!"target module {t} cannot export alias " ++
            s!"{aliasName} in reserved kernel namespace {aliasRoot}")
        if targetRole == "specification" &&
            isForbiddenSpecAliasUser aliasUser then
          fail s!"specification module {t} cannot export alias {aliasName}"
        let some targetCi := env.find? targetName
          | fail (s!"target export {aliasName} in {t} references " ++
              s!"unknown declaration {targetName}")
        let some targetModIdx := env.getModuleIdxFor? targetName
          | fail (s!"target export {aliasName} in {t} has unknown " ++
              s!"origin for {targetName}")
        let some targetMod := env.header.moduleNames[targetModIdx.toNat]?
          | fail (s!"target export {aliasName} in {t} has invalid " ++
              s!"module index for {targetName}")
        let targetOriginRole :=
          if foundationSet.contains targetMod then "foundation"
          else if librarySet.contains targetMod then "library"
          else targetRolesMap.getD targetMod "unknown"
        unless allowsRoleEdge targetRole targetOriginRole do
          fail (s!"target authority violation {aliasName} references " ++
            s!"{targetName}")
        if targetCi.isUnsafe then
          fail (s!"target export {aliasName} in {t} references " ++
            s!"unsafe declaration {targetName}")
        if targetRole == "specification" then
          if isForbiddenSpecTransitiveConst targetName ||
              isLeanSyntaxConst targetName ||
              isPanicSpecConst targetName ||
              isAutoParamConst targetName then
            fail (s!"specification export {aliasName} in {t} references " ++
              s!"disallowed declaration {targetName}")
          if targetCi.isPartial then
            fail (s!"specification export {aliasName} in {t} references " ++
              s!"partial declaration {targetName}")
          let approvedSpecAxiom :=
            (targetName == ``propext && targetMod == `Init.Core) ||
            (targetName == ``Classical.choice && targetMod == `Init.Prelude) ||
            (targetName == ``Quot.sound && targetMod == `Init.Prelude)
          if targetCi matches .axiomInfo _ && !approvedSpecAxiom then
            fail (s!"specification export {aliasName} in {t} references " ++
              s!"unapproved axiom {targetName}")
          if targetCi matches .opaqueInfo _ &&
              !(targetOriginRole == "foundation" &&
                allowedSystemPlatformDecls.contains targetName) then
            fail (s!"specification export {aliasName} in {t} references " ++
              s!"opaque declaration {targetName}")
          if targetOriginRole != "foundation" then
            let originOv ← match targetOverridesCache.get? targetMod with
              | some cached => pure cached
              | none =>
                let (loaded, _, _) ←
                  collectModuleTargetOverrides env arts targetMod
                targetOverridesCache :=
                  targetOverridesCache.insert targetMod loaded
                pure loaded
            if originOv.externDecls.contains targetName ||
                originOv.implementedBy.contains targetName then
              fail (s!"specification export {aliasName} in {t} references " ++
                s!"compiler override declaration {targetName}")
          unless targetOriginRole == "foundation" &&
              allowedSystemPlatformDecls.contains targetName do
            let collectAliasDeps (ci : ConstantInfo) : Array Name :=
              Id.run do
                let mut out : Array Name := ci.type.getUsedConstants
                if !(ci matches .thmInfo _ || ci matches .opaqueInfo _) then
                  if let some val := ci.value? (allowOpaque := false) then
                    out := out ++ val.getUsedConstants
                  out := out ++ ci.all.toArray
                  match ci with
                  | .inductInfo v => out := out ++ v.ctors.toArray
                  | .ctorInfo v => out := out.push v.induct
                  | .recInfo v =>
                    for rule in v.rules do
                      out := (out.push rule.ctor) ++ rule.rhs.getUsedConstants
                  | _ => pure ()
                return out
            let mut seenAliasDeps : NameSet := {}
            let mut aliasDepQueue : List Name := [targetName]
            while !aliasDepQueue.isEmpty do
              let cur :: rest := aliasDepQueue | break
              aliasDepQueue := rest
              if seenAliasDeps.contains cur then
                continue
              seenAliasDeps := seenAliasDeps.insert cur
              let some depCi := env.find? cur
                | fail (s!"target export {aliasName} in {t} references " ++
                    s!"unknown declaration {cur}")
              let some depModIdx := env.getModuleIdxFor? cur
                | fail (s!"target export {aliasName} in {t} has unknown " ++
                    s!"origin for {cur}")
              let some depMod := env.header.moduleNames[depModIdx.toNat]?
                | fail (s!"target export {aliasName} in {t} has invalid " ++
                    s!"module index for {cur}")
              let depOriginRole :=
                if foundationSet.contains depMod then "foundation"
                else if librarySet.contains depMod then "library"
                else targetRolesMap.getD depMod "unknown"
              if cur != targetName then
                if depCi.isUnsafe then
                  fail (s!"target export {aliasName} in {t} references " ++
                    s!"unsafe declaration {cur}")
                if isForbiddenSpecTransitiveConst cur ||
                    isAutoParamConst cur ||
                    (depOriginRole == "specification" &&
                      (isLeanSyntaxConst cur || isPanicSpecConst cur)) then
                  fail (s!"specification export {aliasName} in {t} " ++
                    s!"references disallowed declaration {cur}")
                if depCi.isPartial then
                  fail (s!"specification export {aliasName} in {t} " ++
                    s!"references partial declaration {cur}")
                let approvedDepAxiom :=
                  (cur == ``propext && depMod == `Init.Core) ||
                  (cur == ``Classical.choice && depMod == `Init.Prelude) ||
                  (cur == ``Quot.sound && depMod == `Init.Prelude)
                if depCi matches .axiomInfo _ && !approvedDepAxiom then
                  fail (s!"specification export {aliasName} in {t} " ++
                    s!"references unapproved axiom {cur}")
                if depCi matches .opaqueInfo _ &&
                    !(depOriginRole == "foundation" &&
                      allowedSystemPlatformDecls.contains cur) then
                  fail (s!"specification export {aliasName} in {t} " ++
                    s!"references opaque declaration {cur}")
                if depOriginRole != "foundation" then
                  let depOv ← match targetOverridesCache.get? depMod with
                    | some cached => pure cached
                    | none =>
                      let (loaded, _, _) ←
                        collectModuleTargetOverrides env arts depMod
                      targetOverridesCache :=
                        targetOverridesCache.insert depMod loaded
                      pure loaded
                  if depOv.externDecls.contains cur ||
                      depOv.implementedBy.contains cur then
                    fail (s!"specification export {aliasName} in {t} " ++
                      s!"references compiler override declaration {cur}")
              for nextDep in collectAliasDeps depCi do
                if !seenAliasDeps.contains nextDep then
                  aliasDepQueue := nextDep :: aliasDepQueue
    entries := entries.push <| Json.arr #[toJson t.toString,
      toJson (all.qsort (· < ·)), toJson (paired.qsort (· < ·)),
      toJson overrides]
  return Json.mkObj [("targetConsts", .arr entries)]

/-- Dispatch a runtime preflight request (`"headers"`, `"spec-preflight"`,
`"resolve-imports"`, `"sysroot-consts"`, or `"target-consts"`). -/
def run (j : Json) : IO Json := do
  let mode ← field (α := String) j "mode"
  let sysrootStr ← field (α := String) j "sysroot"
  match mode with
  | "headers" =>
    initHermeticSearchPath sysrootStr
    let sources ← field (α := Array (String × String)) j "sources"
    let headers ← sources.mapM fun (n, p) => inspectHeader n.toName p
    return Json.mkObj [("headers", .arr headers)]
  | "spec-preflight" =>
    let foundation ← names j "foundation"
    initHermeticSearchPath sysrootStr
    preflightSpecs j foundation
  | "resolve-imports" =>
    initHermeticSearchPath sysrootStr
    let mods ← names j "modules"
    let env ← importSysrootEnv mods
    let entries := (env.header.modules.zip env.header.moduleData).qsort
      fun (m₁, _) (m₂, _) => m₁.module.toString < m₂.module.toString
    let sortedGraph := Json.mkObj <| entries.toList.map fun (m, d) =>
      (m.module.toString, toJson d.imports)
    return Json.mkObj [("graph", sortedGraph)]
  | "sysroot-consts" =>
    let foundation ← names j "foundation"
    initHermeticSearchPath sysrootStr
    collectSysrootConsts j foundation
  | "target-consts" =>
    let foundation ← names j "foundation"
    initHermeticSearchPath sysrootStr
    collectTargetConsts j foundation
  | _ => throw <| IO.userError s!"unknown spec-preflight mode {mode}"

end SpecPreflight

/-- Run the runtime preflight inspector via `lean --run`, writing a JSON
envelope to `<res.json>` and returning exit code `0` (success), `1` (policy
rejection), or `2` (operational failure). -/
def main (args : List String) : IO UInt32 := do
  let [request, output] := args
    | IO.eprintln "expected request and result files"; return 2
  try
    let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile request)
    let result ← SpecPreflight.run j
    IO.FS.writeFile output <|
      (Json.mkObj [("ok", toJson true), ("result", result)]).pretty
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
