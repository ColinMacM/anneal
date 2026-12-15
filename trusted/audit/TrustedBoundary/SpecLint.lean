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

/-!
# `TrustedBoundary.SpecLint`

Phase 4 target closure, isolated structural proof-module export/decode
(`target-export`), and anti-vacuity specification linting/envelope extraction
for `TrustedBoundary`.
-/

open Lean

namespace TrustedBoundary

/-! ## Phase 4: External target verification (`"target-audit"`) -/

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
        `Init.System, `Std.Internal.UV, `Std.Async, `Std.Http, `Std.Sync,
        `Dynlib].any
          (fun pre => u == pre || pre.isPrefixOf u) then
      true
    else if r == `System then
      !(allowedSystemPlatformDecls.any fun ok => u == ok || ok.isPrefixOf u)
    else
      forbiddenPureIdentifiers.contains u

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

/-- Return `true` when `ci` is a compiler-generated `p._unsafe_rec` auxiliary
whose parent `p` is a non-`unsafe`, non-`partial` `.defnInfo` declared in the
same module `m` with matching `type` and `levelParams` (mirroring
`TrustedBoundary.pairedSpecUnsafeRecParent?`). -/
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

/-- Check the 4-part `p._unsafe_rec` pairing invariant for a
`.source .specification` constant `ci` in module `m`:
1. `ci.isPartial && !ci.isUnsafe` and `ci` is a `.defnInfo`,
2. `ci.name` has shape `p._unsafe_rec`,
3. `p` is defined in the same specification module `m` as a total, non-opaque
   `.defnInfo`, and
4. `sameUnsafeRecHeader` holds (`type` and `levelParams` match `p`).
Returns `some p` when paired, or `none` otherwise. -/
def pairedSpecUnsafeRecParent? (env : Environment) (m : Name)
    (ci : ConstantInfo) : IO (Option Name) := do
  if !ci.isPartial || ci.isUnsafe || !(ci matches .defnInfo _) then
    return none
  let some parent := Compiler.isUnsafeRecName? ci.name | return none
  let some parentCi := env.checked.get.find? parent | return none
  let parentOrig ← origin env parent
  if parentOrig == m && (parentCi matches .defnInfo _) && isCEnv parentCi &&
      sameUnsafeRecHeader ci parentCi then
    return some parent
  return none

/-- Mutable memoized traversal state shared across Phase 1 (claim +
specification closure) and Phase 2 (proof closure) of `"target-audit"`. -/
structure TargetClosureState where
  visited : NameSet := {}
  axioms : NameSet := {}
  sorryDecls : NameSet := {}
  alternateProofs : Array ConstantInfo := #[]
  edgesCache : Std.HashMap Name NameSet := {}

/-- Run one phase of the unified `"target-audit"` dependency closure from
`initialPending`, reusing memoized state across Phase 1 (`inPhase1 := true`)
and Phase 2 (`inPhase1 := false`).

Per-edge `sorryAx` admission runs in `parent`'s outgoing edge loop before
`visited` short-circuiting so every proof declaration referencing `sorryAx` is
recorded in `sorryDecls`, while any `sorryAx` reference from Phase 1 or from a
non-`.proof` origin fails closed even when `allowSorryInProof` is `true`. -/
def runTargetClosurePhase
    (lookup : Name → IO ConstantInfo)
    (provenance : Name → IO (Name × TargetOrigin))
    (axiomPolicy : Array (String × String))
    (libraryInventories : Std.HashMap Name NameSet)
    (libraryExports : Std.HashMap Name (Array ConstantInfo))
    (inPhase1 : Bool) (allowSorryInProof : Bool)
    (phase1Closure : NameSet) (initialPending : List Name)
    (initState : TargetClosureState) : IO TargetClosureState := do
  let mut st := initState
  let mut pending := initialPending
  while !pending.isEmpty do
    let n :: rest := pending | break
    pending := rest
    if st.visited.contains n then
      continue
    st := { st with visited := st.visited.insert n }
    let (orig, role) ← provenance n
    let ci ← lookup n
    if ci.isAxiom then
      unless axiomPolicy.contains (n.toString, orig.toString) do
        fail s!"unapproved axiom {n} from {orig}"
      st := { st with axioms := st.axioms.insert n }
    let deps ← match st.edgesCache.get? n with
      | some cached => pure cached
      | none =>
        let computed ← declarationEdges ci
        st := { st with edgesCache := st.edgesCache.insert n computed }
        pure computed
    if role == .source .specification then
      if ci matches .opaqueInfo _ then
        fail s!"opaque declaration {n} is not allowed in specification"
      for dep in deps do
        if isLeanSyntaxConst dep || isPanicSpecConst dep || isAutoParamConst dep then
          fail s!"specification declaration {n} cannot reference {dep}"
    for dep in deps do
      let (depMod, depRole) ← provenance dep
      if dep == `sorryAx && depMod == `Init.Prelude then
        let sorryCi ← lookup dep
        unless sorryCi.isAxiom do
          fail s!"unexpected non-axiom {dep} in {depMod}"
        if let some msg := role.edgeViolation? n dep depRole then
          fail msg
        if !inPhase1 && allowSorryInProof &&
            role == .source .proof && !phase1Closure.contains n then
          st := { st with
            sorryDecls := st.sorryDecls.insert n
            axioms := st.axioms.insert dep }
        else
          fail s!"unapproved axiom {dep} from {depMod}"
      else if !st.visited.contains dep then
        pending := dep :: pending
    if let .library := role then
      unless (libraryInventories.getD orig {}).contains n do
        fail s!"uninventoried target library dependency {n}"
    for exportedCi in libraryExports.getD n #[] do
      match role with
      | .foundation | .library => pure ()
      | .source _ => fail s!"target library inventory origin mismatch {n}"
      let alternatives ← inventoryAlternates ci exportedCi
      let expDeps ← declarationEdges exportedCi
      let merged := (st.edgesCache.getD n {}) ++ expDeps
      st := { st with edgesCache := st.edgesCache.insert n merged }
      -- Every library export of `n` must obey `.library` authority and the
      -- 3-axiom ceiling (checked on `exportedCi` rather than `ci` in case a
      -- later `.source` module realized `n` via `subsumesInfo`).
      for dep in expDeps do
        let (depMod, depRole) ← provenance dep
        if let some msg :=
            TargetOrigin.edgeViolation? n .library dep depRole then
          fail msg
        if dep == `sorryAx && depMod == `Init.Prelude then
          fail s!"unapproved axiom {dep} from {depMod}"
        if !st.visited.contains dep then
          pending := dep :: pending
      st := { st with alternateProofs := st.alternateProofs ++ alternatives }
  return st

/-! ## Isolated structural proof-module export/decode (`"target-export"`) -/

/-- An `Expr` compared by strict structural equality, `Expr.equal`, which
also compares binder names and binder info. `BEq Expr` (`Expr.eqv`) ignores
binder info, so keying on it could merge `∀ x, p x` with `∀ {x}, p x`.
`Expr.hash` ignores binder names and info, so equal keys hash equally. -/
private structure StrictExpr where
  expr : Expr

private instance : BEq StrictExpr := ⟨fun a b => a.expr.equal b.expr⟩
private instance : Hashable StrictExpr := ⟨fun a => a.expr.hash⟩

/-- Interning pools used by `"target-export"` to serialize proof-module
`Name`, `Level`, and `Expr` DAGs into pure structural JSON with zero heap
pointers and zero cached metadata words.

The pools are keyed by structure rather than pointer identity, so a subterm
that elaboration left as many distinct heap objects is encoded once. A key's
pool index decodes (`decodeProofExport`) to a term equal to the key, up to the
`Expr.mdata` stripping below: `BEq Name` and `BEq Level` are structural, and
`Expr` keys compare as `StrictExpr`. So sharing changes only how many entries
the pools hold, not the declarations they decode to. -/
private unsafe structure ProofExportPool where
  nameIds : Std.HashMap Name Nat := {}
  names : Array Json := #[]
  levelIds : Std.HashMap Level Nat := {}
  levels : Array Json := #[]
  exprIds : Std.HashMap StrictExpr Nat := {}
  exprs : Array Json := #[]

private unsafe def internExportName (ref : IO.Ref ProofExportPool)
    (n : Name) : IO Nat := do
  -- Use `modifyGet` so `ProofExportPool` keeps reference count 1 and
  -- `HashMap.insert` / `Array.push` stay O(1) instead of cloning the pools.
  if let some idx ← ref.modifyGet fun st => (st.nameIds.get? n, st) then
    return idx
  let encoded : Json ← match n with
    | .anonymous => pure (.arr #[toJson "a"])
    | .str pre s =>
      let preId ← internExportName ref pre
      pure (.arr #[toJson "s", toJson preId, toJson s])
    | .num pre v =>
      let preId ← internExportName ref pre
      pure (.arr #[toJson "n", toJson preId, toJson (toString v)])
  ref.modifyGet fun st =>
    let idx := st.names.size
    (idx, { st with
      nameIds := st.nameIds.insert n idx
      names := st.names.push encoded })

private unsafe def internExportLevel (ref : IO.Ref ProofExportPool)
    (l : Level) : IO Nat := do
  if let some idx ← ref.modifyGet fun st => (st.levelIds.get? l, st) then
    return idx
  let encoded : Json ← match l with
    | .zero => pure (.arr #[toJson "z"])
    | .succ u =>
      let uid ← internExportLevel ref u
      pure (.arr #[toJson "s", toJson uid])
    | .max u v =>
      let uid ← internExportLevel ref u
      let vid ← internExportLevel ref v
      pure (.arr #[toJson "m", toJson uid, toJson vid])
    | .imax u v =>
      let uid ← internExportLevel ref u
      let vid ← internExportLevel ref v
      pure (.arr #[toJson "i", toJson uid, toJson vid])
    | .param n =>
      let nid ← internExportName ref n
      pure (.arr #[toJson "p", toJson nid])
    | .mvar m =>
      let nid ← internExportName ref m.name
      pure (.arr #[toJson "v", toJson nid])
  ref.modifyGet fun st =>
    let idx := st.levels.size
    (idx, { st with
      levelIds := st.levelIds.insert l idx
      levels := st.levels.push encoded })

private def binderInfoCode : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

private def binderInfoOfCode? : Nat → Option BinderInfo
  | 0 => some .default
  | 1 => some .implicit
  | 2 => some .strictImplicit
  | 3 => some .instImplicit
  | _ => none

private def safetyCode : DefinitionSafety → Nat
  | .unsafe => 0
  | .safe => 1
  | .partial => 2

private def safetyOfCode? : Nat → Option DefinitionSafety
  | 0 => some .unsafe
  | 1 => some .safe
  | 2 => some .partial
  | _ => none

private def quotKindCode : QuotKind → Nat
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind => 3

private def quotKindOfCode? : Nat → Option QuotKind
  | 0 => some .type
  | 1 => some .ctor
  | 2 => some .lift
  | 3 => some .ind
  | _ => none

private def encodeReducibilityHints : ReducibilityHints → Json
  | .opaque => .arr #[toJson "o"]
  | .abbrev => .arr #[toJson "a"]
  | .regular h => .arr #[toJson "r", toJson h.toNat]

private def decodeReducibilityHints (j : Json) : IO ReducibilityHints := do
  let .arr elems := j
    | throw <| IO.userError "malformed proof export reducibility hints"
  let some tag := elems[0]?.bind (fun x => x.getStr?.toOption)
    | throw <| IO.userError "missing proof export reducibility hint tag"
  match tag with
  | "o" =>
    unless elems.size == 1 do
      throw <| IO.userError "malformed opaque reducibility hint"
    return .opaque
  | "a" =>
    unless elems.size == 1 do
      throw <| IO.userError "malformed abbrev reducibility hint"
    return .abbrev
  | "r" =>
    unless elems.size == 2 do
      throw <| IO.userError "malformed regular reducibility hint"
    let h ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
    unless h < UInt32.size do
      throw <| IO.userError "regular reducibility hint out of UInt32 range"
    return .regular (UInt32.ofNat h)
  | _ => throw <| IO.userError s!"unknown proof export reducibility hint {tag}"

/-- Intern an `Expr` into pure structural JSON.

`Expr.mdata` annotations are transparent to the Lean kernel and are stripped
here so the structural wire format never needs to carry elaborator `Syntax`
payloads. -/
private unsafe def internExportExpr (ref : IO.Ref ProofExportPool)
    (e : Expr) : IO Nat := do
  if let some idx ← ref.modifyGet fun st => (st.exprIds.get? ⟨e⟩, st) then
    return idx
  if let .mdata _ body := e then
    let bodyId ← internExportExpr ref body
    ref.modify fun st => { st with exprIds := st.exprIds.insert ⟨e⟩ bodyId }
    return bodyId
  let encoded : Json ← match e with
    | .bvar idx =>
      pure (.arr #[toJson "b", toJson (toString idx)])
    | .fvar fv =>
      let nid ← internExportName ref fv.name
      pure (.arr #[toJson "f", toJson nid])
    | .mvar mv =>
      let nid ← internExportName ref mv.name
      pure (.arr #[toJson "m", toJson nid])
    | .sort lvl =>
      let lid ← internExportLevel ref lvl
      pure (.arr #[toJson "s", toJson lid])
    | .const n lvls =>
      let nid ← internExportName ref n
      let lids ← lvls.toArray.mapM (internExportLevel ref)
      pure (.arr #[toJson "c", toJson nid, toJson lids])
    | .app f a =>
      let fid ← internExportExpr ref f
      let aid ← internExportExpr ref a
      pure (.arr #[toJson "a", toJson fid, toJson aid])
    | .lam n t b bi =>
      let nid ← internExportName ref n
      let tid ← internExportExpr ref t
      let bid ← internExportExpr ref b
      pure (.arr #[toJson "l", toJson nid, toJson tid, toJson bid,
        toJson (binderInfoCode bi)])
    | .forallE n t b bi =>
      let nid ← internExportName ref n
      let tid ← internExportExpr ref t
      let bid ← internExportExpr ref b
      pure (.arr #[toJson "p", toJson nid, toJson tid, toJson bid,
        toJson (binderInfoCode bi)])
    | .letE n t v b nondep =>
      let nid ← internExportName ref n
      let tid ← internExportExpr ref t
      let vid ← internExportExpr ref v
      let bid ← internExportExpr ref b
      pure (.arr #[toJson "e", toJson nid, toJson tid, toJson vid, toJson bid,
        toJson nondep])
    | .lit (.natVal n) =>
      pure (.arr #[toJson "ln", toJson (toString n)])
    | .lit (.strVal s) =>
      pure (.arr #[toJson "ls", toJson s])
    | .proj s i body =>
      let sid ← internExportName ref s
      let bid ← internExportExpr ref body
      pure (.arr #[toJson "j", toJson sid, toJson (toString i), toJson bid])
    | .mdata _ _ => unreachable!
  ref.modifyGet fun st =>
    let idx := st.exprs.size
    (idx, { st with
      exprIds := st.exprIds.insert ⟨e⟩ idx
      exprs := st.exprs.push encoded })

private unsafe def encodeExportConstantInfo (ref : IO.Ref ProofExportPool)
    (ci : ConstantInfo) : IO Json := do
  let nid ← internExportName ref ci.name
  let lpIds ← ci.levelParams.toArray.mapM (internExportName ref)
  let tid ← internExportExpr ref ci.type
  match ci with
  | .axiomInfo v =>
    return .arr #[toJson "axiom", toJson nid, toJson lpIds, toJson tid,
      toJson v.isUnsafe]
  | .defnInfo v =>
    let vid ← internExportExpr ref v.value
    let allIds ← v.all.toArray.mapM (internExportName ref)
    return .arr #[toJson "defn", toJson nid, toJson lpIds, toJson tid,
      toJson vid, encodeReducibilityHints v.hints,
      toJson (safetyCode v.safety), toJson allIds]
  | .thmInfo v =>
    let vid ← internExportExpr ref v.value
    let allIds ← v.all.toArray.mapM (internExportName ref)
    return .arr #[toJson "thm", toJson nid, toJson lpIds, toJson tid,
      toJson vid, toJson allIds]
  | .opaqueInfo v =>
    let vid ← internExportExpr ref v.value
    let allIds ← v.all.toArray.mapM (internExportName ref)
    return .arr #[toJson "opaque", toJson nid, toJson lpIds, toJson tid,
      toJson vid, toJson v.isUnsafe, toJson allIds]
  | .quotInfo v =>
    return .arr #[toJson "quot", toJson nid, toJson lpIds, toJson tid,
      toJson (quotKindCode v.kind)]
  | .inductInfo v =>
    let allIds ← v.all.toArray.mapM (internExportName ref)
    let ctorIds ← v.ctors.toArray.mapM (internExportName ref)
    return .arr #[toJson "induct", toJson nid, toJson lpIds, toJson tid,
      toJson v.numParams, toJson v.numIndices, toJson allIds, toJson ctorIds,
      toJson v.numNested, toJson v.isRec, toJson v.isUnsafe,
      toJson v.isReflexive]
  | .ctorInfo v =>
    let indId ← internExportName ref v.induct
    return .arr #[toJson "ctor", toJson nid, toJson lpIds, toJson tid,
      toJson indId, toJson v.cidx, toJson v.numParams, toJson v.numFields,
      toJson v.isUnsafe]
  | .recInfo v =>
    let allIds ← v.all.toArray.mapM (internExportName ref)
    let rulesJson ← v.rules.toArray.mapM fun r => do
      let cid ← internExportName ref r.ctor
      let rid ← internExportExpr ref r.rhs
      return Json.arr #[toJson cid, toJson r.nfields, toJson rid]
    return .arr #[toJson "rec", toJson nid, toJson lpIds, toJson tid,
      toJson allIds, toJson v.numParams, toJson v.numIndices,
      toJson v.numMotives, toJson v.numMinors, .arr rulesJson,
      toJson v.k, toJson v.isUnsafe]

private unsafe def exportProofModulesImpl (env : Environment)
    (proofMods : NameSet) (overrides : ProofCompilerOverrides) : IO Json := do
  let poolRef ← IO.mkRef ({} : ProofExportPool)
  let mut modObjs : Array Json := #[]
  for modIdx in Array.range env.header.modules.size do
    let m := env.header.modules[modIdx]!
    let data := env.header.moduleData[modIdx]!
    if proofMods.contains m.module then
      verifyModuleHeaderInventory m.module data "target inventory"
        "target declaration"
      validateConstantsCachedMetadata data.constants
      let constNameIds ← data.constNames.mapM (internExportName poolRef)
      let constantsJson ← data.constants.mapM (encodeExportConstantInfo poolRef)
      modObjs := modObjs.push <| Json.mkObj [
        ("module", toJson m.module),
        ("isModule", toJson data.isModule),
        ("imports", toJson data.imports),
        ("constNames", toJson constNameIds),
        ("constants", .arr constantsJson)]
  let encodeNameSet (s : NameSet) : IO Json := do
    let mut ids : Array Nat := #[]
    for n in s do
      ids := ids.push (← internExportName poolRef n)
    return toJson ids
  let compilerOverridesJson := Json.mkObj [
    ("implementedBy", ← encodeNameSet overrides.implementedBy),
    ("extern", ← encodeNameSet overrides.externDecls),
    ("csimp", ← encodeNameSet overrides.csimp),
    ("export", ← encodeNameSet overrides.exportDecls),
    ("init", ← encodeNameSet overrides.initDecls),
    ("builtinInit", ← encodeNameSet overrides.builtinInitDecls),
    ("cpass", ← encodeNameSet overrides.cpassDecls),
    ("constantFold", ← encodeNameSet overrides.constantFoldDecls),
    ("postponedCompile", ← encodeNameSet overrides.postponedDecls)]
  let pool ← poolRef.get
  return Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)),
    ("names", .arr pool.names),
    ("levels", .arr pool.levels),
    ("exprs", .arr pool.exprs),
    ("modules", .arr modObjs),
    ("compilerOverrides", compilerOverridesJson)]

@[implemented_by exportProofModulesImpl]
private def exportProofModules (_env : Environment)
    (_proofMods : NameSet) (_overrides : ProofCompilerOverrides) : IO Json :=
  throw <| IO.userError "proof exporter requires runtime implementation"

/-- Execute `"target-export"` in a dedicated sandboxed child process with zero
write access to `"target-audit"`'s verdict output.

Imports target `.olean` artifacts at `trustLevel := 0` (`loadExts := false`),
validates cached metadata words on every proof constant, and emits a pure
structural DAG JSON representation of all `TargetRole::Proof` modules. -/
def targetExport (j : Json) (foundation : Array Name) : IO Json := do
  let target ← field (α := Json) j "target"
  let libraries ← names j "libraries"
  let modules ← field (α := Array Json) target "modules"
  let arts ← artifacts j
  let mut roles : Std.HashMap Name TargetOrigin := {}
  for m in foundation do roles := roles.insert m .foundation
  for m in libraries do
    roles ← insertRole roles m .library "overlapping target module"
  let mut roots := foundation ++ libraries
  let mut proofMods : NameSet := {}
  let mut expectedIsMod : Std.HashMap Name Bool := {}
  for item in modules do
    let m := (← field (α := String) item "module").toName
    let rawRole ← field (α := String) item "role"
    let some role := TargetRole.parse? rawRole
      | fail s!"unknown target role {rawRole}"
    let expectedIsModule ← field (α := Bool) item "isModule"
    roles ← insertRole roles m (.source role) "overlapping target module"
    expectedIsMod := expectedIsMod.insert m expectedIsModule
    let some art := arts.find? m
      | fail s!"missing target artifacts for {m}"
    validateTargetArtifactPreImport m art expectedIsModule
    if role == .proof then
      proofMods := proofMods.insert m
    roots := roots.push m
  let env ← importEnv j roots
  -- When a caller bypasses header admission and relabels a dependency of a
  -- non-`Proof` module as `TargetRole::Proof`, report the exact declaration
  -- authority violation (or import authority violation if unused) as a policy
  -- error before `"target-audit"` excludes `Proof` `.olean`s from its import
  -- set. `"target-audit"` independently re-checks the admitted graph so it
  -- never relies on `"target-export"` for authority enforcement.
  let expProvenance n := constProvenance env roles n "target module"
  for m in env.header.modules, data in env.header.moduleData do
    if let some (.source srcRole) := roles.get? m.module then
      let some expected := expectedIsMod.get? m.module
        | fail s!"missing expected isModule for {m.module}"
      validateTargetModuleIsModuleConsistency m.module data.isModule expected
      let some art := arts.find? m.module
        | fail s!"missing target artifacts for {m.module}"
      validateTargetArtifactParts m.module (art.oleanParts true).size
        art.irParts.isEmpty data.isModule
      if srcRole != .proof then
        let importsProof := data.imports.any fun imp =>
          roles.get? imp.module == some (.source .proof)
        if importsProof then
          for ci in data.constants do
            let deps ← declarationEdges ci
            for dep in deps do
              let (_, depRole) ← expProvenance dep
              if let some msg :=
                  TargetOrigin.edgeViolation? ci.name (.source srcRole) dep depRole then
                fail msg
          for imp in data.imports do
            if roles.get? imp.module == some (.source .proof) then
              fail s!"target authority violation {m.module} imports {imp.module}"
  let mut proofOverrides : ProofCompilerOverrides := {}
  for m in env.header.modules do
    if proofMods.contains m.module then
      proofOverrides ←
        collectModuleCompilerOverrides env arts m.module proofOverrides
  exportProofModules env proofMods proofOverrides

structure ExportedProofModule where
  moduleName : Name
  isModule : Bool
  imports : Array Import
  constNames : Array Name
  constants : Array ConstantInfo

structure DecodedProofExport where
  modules : Array ExportedProofModule
  overrides : ProofCompilerOverrides

private def parseNatString (s : String) (label : String) : IO Nat := do
  let some n := s.toNat?
    | throw <| IO.userError s!"invalid decimal Nat in proof export ({label}): {s}"
  return n

private def lookupPool (pool : Array α) (idx : Nat) (label : String) : IO α := do
  let some v := pool[idx]?
    | throw <| IO.userError
        s!"out-of-bounds proof export {label} index {idx} (pool size {pool.size})"
  return v

/-- Parse and reconstruct all proof-module declarations from the pure
structural JSON stream emitted by `"target-export"`.

Every `Name`, `Level`, and `Expr` is built sequentially via normal safe Lean
constructors (so every cached `Name.hash`, `Level.data`, and `Expr.data` word
is computed fresh inside `"target-audit"`). Strict index bounds
(`idx < pool.size` during sequential construction) prevent cycles and
malformed references. -/
def decodeProofExport (raw : Json) : IO DecodedProofExport := do
  let schemaVersion ← field (α := Nat) raw "schemaVersion"
  unless schemaVersion == 1 do
    throw <| IO.userError s!"unsupported proof export schemaVersion {schemaVersion}"
  let namesJson ← field (α := Array Json) raw "names"
  let mut namePool : Array Name := Array.mkEmpty namesJson.size
  for entry in namesJson do
    let .arr elems := entry
      | throw <| IO.userError "malformed name entry in proof export"
    let some tag := elems[0]?.bind (fun x => x.getStr?.toOption)
      | throw <| IO.userError "missing name tag in proof export"
    let decoded : Name ← match tag with
      | "a" =>
        unless elems.size == 1 do
          throw <| IO.userError "malformed anonymous name in proof export"
        pure .anonymous
      | "s" =>
        unless elems.size == 3 do
          throw <| IO.userError "malformed string name in proof export"
        let preId ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let seg ← IO.ofExcept (fromJson? (α := String) elems[2]!)
        if seg.isEmpty then
          fail "empty Name.str component in proof export"
        let pre ← lookupPool namePool preId "name"
        pure (.str pre seg)
      | "n" =>
        unless elems.size == 3 do
          throw <| IO.userError "malformed numeric name in proof export"
        let preId ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let numStr ← IO.ofExcept (fromJson? (α := String) elems[2]!)
        let pre ← lookupPool namePool preId "name"
        let v ← parseNatString numStr "name"
        pure (.num pre v)
      | _ => throw <| IO.userError s!"unknown name tag {tag} in proof export"
    namePool := namePool.push decoded
  let levelsJson ← field (α := Array Json) raw "levels"
  let mut levelPool : Array Level := Array.mkEmpty levelsJson.size
  for entry in levelsJson do
    let .arr elems := entry
      | throw <| IO.userError "malformed level entry in proof export"
    let some tag := elems[0]?.bind (fun x => x.getStr?.toOption)
      | throw <| IO.userError "missing level tag in proof export"
    let decoded : Level ← match tag with
      | "z" =>
        unless elems.size == 1 do
          throw <| IO.userError "malformed zero level in proof export"
        pure .zero
      | "s" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed succ level in proof export"
        let uid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        pure (.succ (← lookupPool levelPool uid "level"))
      | "m" =>
        unless elems.size == 3 do
          throw <| IO.userError "malformed max level in proof export"
        let uid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let vid ← IO.ofExcept (fromJson? (α := Nat) elems[2]!)
        pure (.max (← lookupPool levelPool uid "level")
          (← lookupPool levelPool vid "level"))
      | "i" =>
        unless elems.size == 3 do
          throw <| IO.userError "malformed imax level in proof export"
        let uid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let vid ← IO.ofExcept (fromJson? (α := Nat) elems[2]!)
        pure (.imax (← lookupPool levelPool uid "level")
          (← lookupPool levelPool vid "level"))
      | "p" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed param level in proof export"
        let nid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        pure (.param (← lookupPool namePool nid "name"))
      | "v" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed mvar level in proof export"
        let nid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        pure (.mvar ⟨← lookupPool namePool nid "name"⟩)
      | _ => throw <| IO.userError s!"unknown level tag {tag} in proof export"
    levelPool := levelPool.push decoded
  let exprsJson ← field (α := Array Json) raw "exprs"
  let mut exprPool : Array Expr := Array.mkEmpty exprsJson.size
  for entry in exprsJson do
    let .arr elems := entry
      | throw <| IO.userError "malformed expr entry in proof export"
    let some tag := elems[0]?.bind (fun x => x.getStr?.toOption)
      | throw <| IO.userError "missing expr tag in proof export"
    let decoded : Expr ← match tag with
      | "b" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed bvar expr in proof export"
        let idxStr ← IO.ofExcept (fromJson? (α := String) elems[1]!)
        pure (.bvar (← parseNatString idxStr "bvar"))
      | "f" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed fvar expr in proof export"
        let nid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        pure (.fvar ⟨← lookupPool namePool nid "name"⟩)
      | "m" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed mvar expr in proof export"
        let nid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        pure (.mvar ⟨← lookupPool namePool nid "name"⟩)
      | "s" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed sort expr in proof export"
        let lid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        pure (.sort (← lookupPool levelPool lid "level"))
      | "c" =>
        unless elems.size == 3 do
          throw <| IO.userError "malformed const expr in proof export"
        let nid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let lids ← IO.ofExcept (fromJson? (α := Array Nat) elems[2]!)
        let lvls ← lids.toList.mapM (lookupPool levelPool · "level")
        pure (.const (← lookupPool namePool nid "name") lvls)
      | "a" =>
        unless elems.size == 3 do
          throw <| IO.userError "malformed app expr in proof export"
        let fid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let aid ← IO.ofExcept (fromJson? (α := Nat) elems[2]!)
        pure (.app (← lookupPool exprPool fid "expr")
          (← lookupPool exprPool aid "expr"))
      | "l" =>
        unless elems.size == 5 do
          throw <| IO.userError "malformed lam expr in proof export"
        let nid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let tid ← IO.ofExcept (fromJson? (α := Nat) elems[2]!)
        let bid ← IO.ofExcept (fromJson? (α := Nat) elems[3]!)
        let biCode ← IO.ofExcept (fromJson? (α := Nat) elems[4]!)
        let some bi := binderInfoOfCode? biCode
          | throw <| IO.userError s!"invalid binder info code {biCode}"
        pure (.lam (← lookupPool namePool nid "name")
          (← lookupPool exprPool tid "expr")
          (← lookupPool exprPool bid "expr") bi)
      | "p" =>
        unless elems.size == 5 do
          throw <| IO.userError "malformed forallE expr in proof export"
        let nid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let tid ← IO.ofExcept (fromJson? (α := Nat) elems[2]!)
        let bid ← IO.ofExcept (fromJson? (α := Nat) elems[3]!)
        let biCode ← IO.ofExcept (fromJson? (α := Nat) elems[4]!)
        let some bi := binderInfoOfCode? biCode
          | throw <| IO.userError s!"invalid binder info code {biCode}"
        pure (.forallE (← lookupPool namePool nid "name")
          (← lookupPool exprPool tid "expr")
          (← lookupPool exprPool bid "expr") bi)
      | "e" =>
        unless elems.size == 6 do
          throw <| IO.userError "malformed letE expr in proof export"
        let nid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let tid ← IO.ofExcept (fromJson? (α := Nat) elems[2]!)
        let vid ← IO.ofExcept (fromJson? (α := Nat) elems[3]!)
        let bid ← IO.ofExcept (fromJson? (α := Nat) elems[4]!)
        let nondep ← IO.ofExcept (fromJson? (α := Bool) elems[5]!)
        pure (.letE (← lookupPool namePool nid "name")
          (← lookupPool exprPool tid "expr")
          (← lookupPool exprPool vid "expr")
          (← lookupPool exprPool bid "expr") nondep)
      | "ln" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed nat lit expr in proof export"
        let s ← IO.ofExcept (fromJson? (α := String) elems[1]!)
        pure (.lit (.natVal (← parseNatString s "natLit")))
      | "ls" =>
        unless elems.size == 2 do
          throw <| IO.userError "malformed str lit expr in proof export"
        let s ← IO.ofExcept (fromJson? (α := String) elems[1]!)
        pure (.lit (.strVal s))
      | "j" =>
        unless elems.size == 4 do
          throw <| IO.userError "malformed proj expr in proof export"
        let sid ← IO.ofExcept (fromJson? (α := Nat) elems[1]!)
        let idxStr ← IO.ofExcept (fromJson? (α := String) elems[2]!)
        let bid ← IO.ofExcept (fromJson? (α := Nat) elems[3]!)
        pure (.proj (← lookupPool namePool sid "name")
          (← parseNatString idxStr "proj")
          (← lookupPool exprPool bid "expr"))
      | _ => throw <| IO.userError s!"unknown expr tag {tag} in proof export"
    exprPool := exprPool.push decoded
  let decodeNameList (j : Json) : IO (List Name) := do
    let ids ← IO.ofExcept (fromJson? (α := Array Nat) j)
    ids.toList.mapM (lookupPool namePool · "name")
  let decodeConstant (j : Json) : IO ConstantInfo := do
    let .arr elems := j
      | throw <| IO.userError "malformed constant entry in proof export"
    let some tag := elems[0]?.bind (fun x => x.getStr?.toOption)
      | throw <| IO.userError "missing constant tag in proof export"
    if elems.size < 4 then
      throw <| IO.userError s!"truncated constant entry {tag} in proof export"
    let name ← lookupPool namePool (← IO.ofExcept (fromJson? (α := Nat) elems[1]!)) "name"
    let levelParams ← decodeNameList elems[2]!
    let type ← lookupPool exprPool (← IO.ofExcept (fromJson? (α := Nat) elems[3]!)) "expr"
    match tag with
    | "axiom" =>
      unless elems.size == 5 do
        throw <| IO.userError "malformed axiom entry in proof export"
      let isUnsafe ← IO.ofExcept (fromJson? (α := Bool) elems[4]!)
      return .axiomInfo { name, levelParams, type, isUnsafe }
    | "defn" =>
      unless elems.size == 8 do
        throw <| IO.userError "malformed defn entry in proof export"
      let value ← lookupPool exprPool (← IO.ofExcept (fromJson? (α := Nat) elems[4]!)) "expr"
      let hints ← decodeReducibilityHints elems[5]!
      let sCode ← IO.ofExcept (fromJson? (α := Nat) elems[6]!)
      let some safety := safetyOfCode? sCode
        | throw <| IO.userError s!"invalid safety code {sCode} in proof export"
      let all ← decodeNameList elems[7]!
      return .defnInfo { name, levelParams, type, value, hints, safety, all }
    | "thm" =>
      unless elems.size == 6 do
        throw <| IO.userError "malformed thm entry in proof export"
      let value ← lookupPool exprPool (← IO.ofExcept (fromJson? (α := Nat) elems[4]!)) "expr"
      let all ← decodeNameList elems[5]!
      return .thmInfo { name, levelParams, type, value, all }
    | "opaque" =>
      unless elems.size == 7 do
        throw <| IO.userError "malformed opaque entry in proof export"
      let value ← lookupPool exprPool (← IO.ofExcept (fromJson? (α := Nat) elems[4]!)) "expr"
      let isUnsafe ← IO.ofExcept (fromJson? (α := Bool) elems[5]!)
      let all ← decodeNameList elems[6]!
      return .opaqueInfo { name, levelParams, type, value, isUnsafe, all }
    | "quot" =>
      unless elems.size == 5 do
        throw <| IO.userError "malformed quot entry in proof export"
      let qCode ← IO.ofExcept (fromJson? (α := Nat) elems[4]!)
      let some kind := quotKindOfCode? qCode
        | throw <| IO.userError s!"invalid quot kind code {qCode} in proof export"
      return .quotInfo { name, levelParams, type, kind }
    | "induct" =>
      unless elems.size == 12 do
        throw <| IO.userError "malformed induct entry in proof export"
      let numParams ← IO.ofExcept (fromJson? (α := Nat) elems[4]!)
      let numIndices ← IO.ofExcept (fromJson? (α := Nat) elems[5]!)
      let all ← decodeNameList elems[6]!
      let ctors ← decodeNameList elems[7]!
      let numNested ← IO.ofExcept (fromJson? (α := Nat) elems[8]!)
      let isRec ← IO.ofExcept (fromJson? (α := Bool) elems[9]!)
      let isUnsafe ← IO.ofExcept (fromJson? (α := Bool) elems[10]!)
      let isReflexive ← IO.ofExcept (fromJson? (α := Bool) elems[11]!)
      return .inductInfo {
        name, levelParams, type, numParams, numIndices, all, ctors,
        numNested, isRec, isUnsafe, isReflexive }
    | "ctor" =>
      unless elems.size == 9 do
        throw <| IO.userError "malformed ctor entry in proof export"
      let induct ← lookupPool namePool (← IO.ofExcept (fromJson? (α := Nat) elems[4]!)) "name"
      let cidx ← IO.ofExcept (fromJson? (α := Nat) elems[5]!)
      let numParams ← IO.ofExcept (fromJson? (α := Nat) elems[6]!)
      let numFields ← IO.ofExcept (fromJson? (α := Nat) elems[7]!)
      let isUnsafe ← IO.ofExcept (fromJson? (α := Bool) elems[8]!)
      return .ctorInfo {
        name, levelParams, type, induct, cidx, numParams, numFields, isUnsafe }
    | "rec" =>
      unless elems.size == 12 do
        throw <| IO.userError "malformed rec entry in proof export"
      let all ← decodeNameList elems[4]!
      let numParams ← IO.ofExcept (fromJson? (α := Nat) elems[5]!)
      let numIndices ← IO.ofExcept (fromJson? (α := Nat) elems[6]!)
      let numMotives ← IO.ofExcept (fromJson? (α := Nat) elems[7]!)
      let numMinors ← IO.ofExcept (fromJson? (α := Nat) elems[8]!)
      let rulesJson ← IO.ofExcept (fromJson? (α := Array Json) elems[9]!)
      let rules ← rulesJson.toList.mapM fun rj => do
        let .arr rElems := rj
          | throw <| IO.userError "malformed recursor rule in proof export"
        unless rElems.size == 3 do
          throw <| IO.userError "malformed recursor rule arity in proof export"
        let ctor ← lookupPool namePool (← IO.ofExcept (fromJson? (α := Nat) rElems[0]!)) "name"
        let nfields ← IO.ofExcept (fromJson? (α := Nat) rElems[1]!)
        let rhs ← lookupPool exprPool (← IO.ofExcept (fromJson? (α := Nat) rElems[2]!)) "expr"
        return ({ ctor, nfields, rhs } : RecursorRule)
      let k ← IO.ofExcept (fromJson? (α := Bool) elems[10]!)
      let isUnsafe ← IO.ofExcept (fromJson? (α := Bool) elems[11]!)
      return .recInfo {
        name, levelParams, type, all, numParams, numIndices, numMotives,
        numMinors, rules, k, isUnsafe }
    | _ => throw <| IO.userError s!"unknown constant tag {tag} in proof export"
  let modsJson ← field (α := Array Json) raw "modules"
  let mut decodedMods : Array ExportedProofModule := #[]
  for mj in modsJson do
    let modName := (← field (α := String) mj "module").toName
    let isModule ← field (α := Bool) mj "isModule"
    let imports ← field (α := Array Import) mj "imports"
    let constNameIds ← field (α := Array Nat) mj "constNames"
    let constNames ← constNameIds.mapM (lookupPool namePool · "name")
    let constantsJson ← field (α := Array Json) mj "constants"
    let constants ← constantsJson.mapM decodeConstant
    decodedMods := decodedMods.push {
      moduleName := modName, isModule, imports, constNames, constants }
  let ovObj ← field (α := Json) raw "compilerOverrides"
  let decodeNameSet (key : String) : IO NameSet := do
    let ids ← field (α := Array Nat) ovObj key
    let mut s : NameSet := {}
    for id in ids do
      s := s.insert (← lookupPool namePool id "name")
    return s
  let overrides : ProofCompilerOverrides := {
    implementedBy := ← decodeNameSet "implementedBy"
    externDecls := ← decodeNameSet "extern"
    csimp := ← decodeNameSet "csimp"
    exportDecls := ← decodeNameSet "export"
    initDecls := ← decodeNameSet "init"
    builtinInitDecls := ← decodeNameSet "builtinInit"
    cpassDecls := ← decodeNameSet "cpass"
    constantFoldDecls := ← decodeNameSet "constantFold"
    postponedDecls := ← decodeNameSet "postponedCompile" }
  return { modules := decodedMods, overrides }

/-! ## Anti-Vacuity Specification Linting (Advisory Quality Warnings)

These helpers detect common accidental specification mistakes (`Specs.safety`
reducing to `False`, `Specs.property` reducing to `True`, non-trivial
`Specs.property` ignoring its `Program` argument, and unused user-named
bindings in `TargetRole::Specification` definitions) and surface them via
`"specWarnings"` without blocking verification or weakening kernel checks.
Per `THREAT_MODEL.md` section 2.2, these warnings are quality aids for authors,
not security defenses against adversarial specifications. -/

/-- Single advisory anti-vacuity specification warning emitted by
`"target-audit"`. -/
structure SpecLintWarning where
  code : String
  declaration : String
  message : String
  body : Option String := none
  deriving BEq

/-- Canonical sort/dedup key for deterministic warning output. -/
def SpecLintWarning.sortKey (w : SpecLintWarning) : String :=
  w.code ++ "\x00" ++ w.declaration ++ "\x00" ++
    w.body.getD "" ++ "\x00" ++ w.message

/-- Serialize a [`SpecLintWarning`] in camelCase wire format for
`"specWarnings"`. -/
def SpecLintWarning.toJson (w : SpecLintWarning) : Json :=
  let base := [
    ("code", Json.str w.code),
    ("declaration", Json.str w.declaration),
    ("message", Json.str w.message)
  ]
  let fields := match w.body with
    | some b => base ++ [("body", Json.str b)]
    | none => base
  Json.mkObj fields

/-- Run `Kernel.whnf`, preserving `e` intact if kernel reduction raises an
exception on an out-of-fuel or unreduced subexpression. -/
def kernelWhnfSafe (env : Environment) (lctx : LocalContext)
    (e : Expr) : Expr :=
  match Kernel.whnf env lctx e with
  | .ok r => r
  | .error _ => e

/-- Recover concrete `Nat` literals (bounded recursion). -/
partial def extractNatLit? (env : Environment) (lctx : LocalContext)
    (e : Expr) (fuel : Nat := 32) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match e with
    | .lit (.natVal n) => some n
    | .mdata _ b => extractNatLit? env lctx b fuel
    | .const ``Nat.zero _ => some 0
    | .app (.const ``Nat.succ _) k =>
      (extractNatLit? env lctx k fuel).map (· + 1)
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      if fn.constName? == some ``OfNat.ofNat && args.size == 3 then
        if kernelWhnfSafe env lctx args[0]! == mkConst ``Nat &&
            args[2]!.getAppFn.constName? == some ``instOfNatNat then
          extractNatLit? env lctx args[1]! fuel
        else
          none
      else
        match e with
        | .const n lvls =>
          match env.checked.get.find? n with
          | some ci =>
            if ci.levelParams.length == lvls.length then
              match ci.value? true with
              | some v =>
                extractNatLit? env lctx
                  (v.instantiateLevelParams ci.levelParams lvls) fuel
              | none => none
            else
              none
          | none => none
        | _ =>
          let e' := kernelWhnfSafe env lctx e
          if e' == e then none else extractNatLit? env lctx e' fuel

/-- Recover a `String` from a Lean `List Char` expression (such as the list
passed to `String.ofList` by `anneal-rustc-capture`), supporting balanced
`++` list concatenation and `Char.ofNat` elements. -/
def extractCharListString? (env : Environment) (lctx : LocalContext)
    (listExpr : Expr) (maxChars : Nat := 512) : Option String := Id.run do
  let mut cur := listExpr
  let mut chars : Array Char := #[]
  for _ in [0:maxChars] do
    cur := kernelWhnfSafe env lctx cur
    let fn := cur.getAppFn
    let args := cur.getAppArgs
    if fn.constName? == some ``List.nil && args.size == 1 then
      return some (String.ofList chars.toList)
    if fn.constName? == some ``List.cons && args.size == 3 then
      let head := args[1]!
      let codeOpt :=
        if head.getAppFn.constName? == some ``Char.ofNat &&
            head.getAppArgs.size == 1 then
          extractNatLit? env lctx head.getAppArgs[0]!
        else
          extractNatLit? env lctx (mkApp (mkConst ``Char.toNat) head)
      let some code := codeOpt | return none
      chars := chars.push (Char.ofNat code)
      cur := args[2]!
    else
      return none
  return none

/-- Unfold `.const` definitions shallowly and reduce via `Kernel.whnf` to
recover concrete `String` literals, `String.ofList [...]` terms, or
`Trusted.MirAst.stringAppend a b` trees (which `anneal-rustc-capture` emits
for identities longer than 16 characters) before calling `Kernel.whnf` on
compound terms. -/
partial def extractStringLit? (env : Environment) (lctx : LocalContext)
    (e : Expr) (fuel : Nat := 16) : Option String :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match e with
    | .lit (.strVal s) => some s
    | .mdata _ b => extractStringLit? env lctx b fuel
    | .const n lvls =>
      match env.checked.get.find? n with
      | some ci =>
        if ci.levelParams.length == lvls.length then
          match ci.value? true with
          | some v =>
            extractStringLit? env lctx
              (v.instantiateLevelParams ci.levelParams lvls) fuel
          | none => none
        else
          none
      | none => none
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      if fn.constName? == some ``String.ofList && args.size == 1 then
        extractCharListString? env lctx args[0]!
      else if fn.constName? == some `Trusted.MirAst.stringAppend &&
          args.size == 2 then
        match extractStringLit? env lctx args[0]! fuel,
            extractStringLit? env lctx args[1]! fuel with
        | some a, some b => some (a ++ b)
        | _, _ => none
      else
        match kernelWhnfSafe env lctx e with
        | .lit (.strVal s) => some s
        | e' =>
          let fn' := e'.getAppFn
          let args' := e'.getAppArgs
          if fn'.constName? == some ``String.ofList && args'.size == 1 then
            extractCharListString? env lctx args'[0]!
          else if e' == e then
            none
          else
            extractStringLit? env lctx e' fuel

/-- Recover concrete `Bool` literals. -/
partial def extractBoolLit? (env : Environment) (lctx : LocalContext)
    (e : Expr) (fuel : Nat := 16) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match kernelWhnfSafe env lctx e with
    | .const ``Bool.true _ => some true
    | .const ``Bool.false _ => some false
    | e' =>
      if e' == e then none
      else extractBoolLit? env lctx e' fuel

/-- Recover concrete `(width, normalizedValue)` for `BitVec` literals. -/
partial def extractBitVecLit? (env : Environment) (lctx : LocalContext)
    (e : Expr) (fuel : Nat := 16) : Option (Nat × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let e := match e with
      | .mdata _ b => b
      | _ => e
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.constName? == some `BitVec.ofNat && args.size == 2 then
      match extractNatLit? env lctx args[0]!,
          extractNatLit? env lctx args[1]! with
      | some w, some v =>
        if w <= 1024 then some (w, v % (1 <<< w)) else none
      | _, _ => none
    else if fn.constName? == some `BitVec.ofFin && args.size == 2 then
      match extractNatLit? env lctx args[0]! with
      | some w =>
        if w <= 1024 then
          let fin := kernelWhnfSafe env lctx args[1]!
          let fFn := fin.getAppFn
          let fArgs := fin.getAppArgs
          if fFn.constName? == some `Fin.mk && fArgs.size == 3 then
            (extractNatLit? env lctx fArgs[1]!).map
              fun v => (w, v % (1 <<< w))
          else
            none
        else
          none
      | none => none
    else
      match e with
      | .const n lvls =>
        match env.checked.get.find? n with
        | some ci =>
          if ci.levelParams.length == lvls.length then
            match ci.value? true with
            | some v =>
              extractBitVecLit? env lctx
                (v.instantiateLevelParams ci.levelParams lvls) fuel
            | none => none
          else
            none
        | none => none
      | _ =>
        let e' := kernelWhnfSafe env lctx e
        if e' == e then none else extractBitVecLit? env lctx e' fuel

/-- Decide whether two expressions are provably equal (`some true`) or distinct
(`some false`) via literal or inductive constructor head inspection. -/
def structurallyDisjointEq? (env : Environment) (lctx : LocalContext)
    (lhs rhs : Expr) (fuel : Nat := 8) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if let (some s1, some s2) :=
        (extractStringLit? env lctx lhs, extractStringLit? env lctx rhs) then
      some (s1 == s2)
    else if let (some n1, some n2) :=
        (extractNatLit? env lctx lhs, extractNatLit? env lctx rhs) then
      some (n1 == n2)
    else if let (some (w1, v1), some (w2, v2)) :=
        (extractBitVecLit? env lctx lhs, extractBitVecLit? env lctx rhs) then
      if w1 == w2 then some (v1 == v2) else none
    else if let (some b1, some b2) :=
        (extractBoolLit? env lctx lhs, extractBoolLit? env lctx rhs) then
      some (b1 == b2)
    else
      let l := kernelWhnfSafe env lctx lhs
      let r := kernelWhnfSafe env lctx rhs
      let lFn := l.getAppFn
      let rFn := r.getAppFn
      match lFn.constName?, rFn.constName? with
      | some c1, some c2 =>
        match env.checked.get.find? c1, env.checked.get.find? c2 with
        | some (.ctorInfo i1), some (.ctorInfo i2) =>
          if i1.induct == i2.induct && c1 != c2 then
            some false
          else if c1 == c2 && c1 == ``List.cons &&
              l.getAppArgs.size == 3 && r.getAppArgs.size == 3 then
            let la := l.getAppArgs
            let ra := r.getAppArgs
            match structurallyDisjointEq? env lctx la[1]! ra[1]! fuel with
            | some false => some false
            | _ => structurallyDisjointEq? env lctx la[2]! ra[2]! fuel
          else
            none
        | _, _ => none
      | _, _ => none

/-- Return `true` when `ty` WHNF-reduces to a known inhabited ground type so
`∀ (_ : ty), False` (or `∃ (_ : ty), True`) is identified soundly without
false positives on `Empty` or `Fin 0`.

Each `Trusted.MirAst` / `Trusted.MirSemantics` type listed below has a ground
inhabitant in `MirAst/Body.lean` and `MirModel.lean`: `Program` (empty
`bodies` at `64` bits), `Val` (`.unit`), `Query` (`{ args := [] }`),
`CallerMemory` (`⟨[]⟩`), `ScalarVal` (`0` of width `.u8`), `PtrVal`
(`{ allocId := none, offsetBytes := 0 }`), `AllocByte` (`.uninit`), and
`OrderingVal` (`.equal`). -/
def isKnownInhabitedDomain (env : Environment) (lctx : LocalContext)
    (ty : Expr) (fuel : Nat := 8) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let ty := kernelWhnfSafe env lctx ty
    let fn := ty.getAppFn
    let args := ty.getAppArgs
    match fn.constName?, args.size with
    | some `Fin, 1 =>
      match extractNatLit? env lctx args[0]! with
      | some (_ + 1) => true
      | _ => false
    | some ``Prod, 2 | some ``PProd, 2 =>
      isKnownInhabitedDomain env lctx args[0]! fuel &&
        isKnownInhabitedDomain env lctx args[1]! fuel
    | some n, _ =>
      n == ``Nat || n == ``String || n == ``Bool || n == ``Unit ||
        n == ``PUnit || n == ``List || n == `Int || n == `Char ||
        n == `UInt8 || n == `UInt16 || n == `UInt32 || n == `UInt64 ||
        n == `USize || n == `Int8 || n == `Int16 || n == `Int32 ||
        n == `Int64 || n == `ISize || n == `Float || n == `Array ||
        n == `Option || n == `BitVec ||
        n == `Trusted.MirAst.Program ||
        n == `Trusted.MirSemantics.Val || n == `Trusted.MirSemantics.Query ||
        n == `Trusted.MirSemantics.CallerMemory ||
        n == `Trusted.MirSemantics.ScalarVal ||
        n == `Trusted.MirSemantics.PtrVal ||
        n == `Trusted.MirSemantics.AllocByte ||
        n == `Trusted.MirSemantics.OrderingVal
    | none, _ => false

/-- Decide concrete ground `Nat.le` truth values (`Kernel.whnf` reduces
`Nat.lt`, `LE.le`, `LT.lt` on `Nat`/`BitVec`, and `BitVec.toNat` into
`Nat.le`). -/
def decideNatLe? (env : Environment) (lctx : LocalContext)
    (lhs rhs : Expr) : Option Bool :=
  match extractNatLit? env lctx lhs, extractNatLit? env lctx rhs with
  | some a, some b => some (a <= b)
  | _, _ => none

mutual

/-- Inner fuel- and split-budgeted helper for [`isTrivialTrueProp`]. -/
partial def isTrivialTruePropAux (env : Environment) (lctx : LocalContext)
    (nextIdx : Nat) (fuel : Nat) (remSplits : Nat) (e : Expr) : Bool × Nat :=
  match fuel with
  | 0 => (false, remSplits)
  | fuel + 1 =>
    let e := kernelWhnfSafe env lctx e
    if e == mkConst ``True then
      (true, remSplits)
    else
      match e with
      | .forallE n d b _ =>
        let (domFalse, rem1) :=
          isTrivialFalsePropAux env lctx nextIdx fuel remSplits d
        if domFalse then
          (true, rem1)
        else
          let fv : FVarId := { name := Name.num `_anneal_lint_v nextIdx }
          let lctx' := lctx.mkLocalDecl fv n d .default .default
          isTrivialTruePropAux env lctx' (nextIdx + 1) fuel rem1
            (b.instantiate1 (.fvar fv))
      | _ =>
        let fn := e.getAppFn
        let args := e.getAppArgs
        match fn.constName?, args.size with
        | some ``Exists, 2 =>
          if isKnownInhabitedDomain env lctx args[0]! then
            let fv : FVarId := { name := Name.num `_anneal_lint_v nextIdx }
            let lctx' := lctx.mkLocalDecl fv `x args[0]! .default .default
            isTrivialTruePropAux env lctx' (nextIdx + 1) fuel remSplits
              (mkApp args[1]! (.fvar fv))
          else
            (false, remSplits)
        | some ``Not, 1 =>
          isTrivialFalsePropAux env lctx nextIdx fuel remSplits args[0]!
        | some ``And, 2 =>
          let (lOk, rem1) :=
            isTrivialTruePropAux env lctx nextIdx fuel remSplits args[0]!
          if !lOk then (false, rem1)
          else isTrivialTruePropAux env lctx nextIdx fuel rem1 args[1]!
        | some ``Or, 2 =>
          let (lOk, rem1) :=
            isTrivialTruePropAux env lctx nextIdx fuel remSplits args[0]!
          if lOk then (true, rem1)
          else isTrivialTruePropAux env lctx nextIdx fuel rem1 args[1]!
        | some ``Iff, 2 =>
          let (lt, rem1) :=
            isTrivialTruePropAux env lctx nextIdx fuel remSplits args[0]!
          let (rt, rem2) :=
            if lt then isTrivialTruePropAux env lctx nextIdx fuel rem1 args[1]!
            else (false, rem1)
          if lt && rt then
            (true, rem2)
          else
            let (lf, rem3) :=
              isTrivialFalsePropAux env lctx nextIdx fuel rem2 args[0]!
            let (rf, rem4) :=
              if lf then
                isTrivialFalsePropAux env lctx nextIdx fuel rem3 args[1]!
              else (false, rem3)
            if lf && rf then (true, rem4)
            else (args[0]! == args[1]!, rem4)
        | some ``Eq, 3 =>
          let eqOk :=
            args[1]! == args[2]! ||
              structurallyDisjointEq? env lctx args[1]! args[2]! ==
                some true ||
              (match Kernel.isDefEq env lctx args[1]! args[2]! with
              | .ok ok => ok
              | .error _ => false)
          (eqOk, remSplits)
        | some ``Nat.le, 2 =>
          (decideNatLe? env lctx args[0]! args[1]! == some true, remSplits)
        | some ``ite, 5 =>
          let (tOk, rem1) :=
            isTrivialTruePropAux env lctx nextIdx fuel remSplits args[3]!
          if !tOk then (false, rem1)
          else isTrivialTruePropAux env lctx nextIdx fuel rem1 args[4]!
        | some ``dite, 5 =>
          let fvT : FVarId := { name := Name.num `_anneal_lint_v nextIdx }
          let fvE : FVarId :=
            { name := Name.num `_anneal_lint_v (nextIdx + 1) }
          let lctxT := lctx.mkLocalDecl fvT `h args[1]! .default .default
          let lctxE := lctx.mkLocalDecl fvE `h
            (mkApp (mkConst ``Not) args[1]!) .default .default
          let (tOk, rem1) :=
            isTrivialTruePropAux env lctxT (nextIdx + 2) fuel remSplits
              (mkApp args[3]! (.fvar fvT))
          if !tOk then (false, rem1)
          else
            isTrivialTruePropAux env lctxE (nextIdx + 2) fuel rem1
              (mkApp args[4]! (.fvar fvE))
        | _, _ => (false, remSplits)

/-- Split an unindexed kernel recursor (`<Ind>.rec`, to which `casesOn` and
`_sparseCasesOn` unfold under `Kernel.whnf`) blocked on a free-variable major
premise across all constructor arms under a bounded global `remSplits` budget.
-/
partial def isTrivialFalseCasesOn (env : Environment) (lctx : LocalContext)
    (nextIdx : Nat) (fuel : Nat) (remSplits : Nat) (e fn : Expr)
    (args : Array Expr) : Bool × Nat :=
  match remSplits, fn with
  | 0, _ => (false, 0)
  | remSplits' + 1, .const recName fnLvls =>
    match env.checked.get.find? recName with
    | some (.recInfo rv) =>
      let majorIdx := rv.getMajorIdx
      let indName := rv.getMajorInduct
      if indName == ``Nat || args.size <= majorIdx then
        (false, remSplits)
      else
        match env.checked.get.find? indName with
        | some (.inductInfo iv) =>
          if iv.isUnsafe || iv.numIndices != 0 || iv.ctors.isEmpty ||
              iv.ctors.length > 32 || args.size < iv.numParams ||
              rv.levelParams.length <= iv.levelParams.length ||
              fnLvls.length != rv.levelParams.length then
            (false, remSplits)
          else
            let major := kernelWhnfSafe env lctx args[majorIdx]!
            match major with
            | .fvar fv =>
              let indLvls :=
                fnLvls.drop (fnLvls.length - iv.levelParams.length)
              let params := args.extract 0 iv.numParams
              let rec peelParams (ty : Expr) (idx : Nat) : Option Expr :=
                if idx >= params.size then some ty
                else
                  match ty with
                  | .forallE _ _ b _ =>
                    peelParams (b.instantiate1 params[idx]!) (idx + 1)
                  | _ => none
              let rec peelFields (ty : Expr) (remF : Nat) (lc : LocalContext)
                  (nIdx : Nat) (acc : Array Expr) :
                  Option (LocalContext × Nat × Array Expr) :=
                match remF with
                | 0 => some (lc, nIdx, acc)
                | remF' + 1 =>
                  match ty with
                  | .forallE n d b bi =>
                    let fId : FVarId :=
                      { name := Name.num `_anneal_lint_v nIdx }
                    let lc' := lc.mkLocalDecl fId n d bi
                    let fExpr : Expr := .fvar fId
                    peelFields (b.instantiate1 fExpr) remF' lc' (nIdx + 1)
                      (acc.push fExpr)
                  | _ => none
              let rec checkCtors (ctors : List Name) (curRem : Nat) :
                  Bool × Nat :=
                match ctors with
                | [] => (true, curRem)
                | ctorName :: rest =>
                  match env.checked.get.find? ctorName with
                  | some (.ctorInfo cv) =>
                    let cTy0 :=
                      cv.type.instantiateLevelParams cv.levelParams indLvls
                    match peelParams cTy0 0 with
                    | none => (false, curRem)
                    | some cTy1 =>
                      match peelFields cTy1 cv.numFields lctx nextIdx #[] with
                      | none => (false, curRem)
                      | some (lcArm, nIdxArm, fExprs) =>
                        let ctorTerm := mkAppN
                          (mkAppN (.const ctorName indLvls) params) fExprs
                        let eArm := e.replace fun sub =>
                          if sub == .fvar fv then some ctorTerm else none
                        let (armFalse, nextRem) :=
                          isTrivialFalsePropAux env lcArm nIdxArm fuel curRem
                            eArm
                        if !armFalse then (false, nextRem)
                        else checkCtors rest nextRem
                  | _ => (false, curRem)
              checkCtors iv.ctors remSplits'
            | _ => (false, remSplits)
        | _ => (false, remSplits)
    | _ => (false, remSplits)
  | _, _ => (false, remSplits)

/-- Inner fuel- and split-budgeted helper for [`isTrivialFalseProp`]. -/
partial def isTrivialFalsePropAux (env : Environment) (lctx : LocalContext)
    (nextIdx : Nat) (fuel : Nat) (remSplits : Nat) (e : Expr) : Bool × Nat :=
  match fuel with
  | 0 => (false, remSplits)
  | fuel + 1 =>
    let e := kernelWhnfSafe env lctx e
    if e == mkConst ``False then
      (true, remSplits)
    else
      match e with
      | .forallE n d b _ =>
        if isKnownInhabitedDomain env lctx d then
          let fv : FVarId := { name := Name.num `_anneal_lint_v nextIdx }
          let lctx' := lctx.mkLocalDecl fv n d .default .default
          isTrivialFalsePropAux env lctx' (nextIdx + 1) fuel remSplits
            (b.instantiate1 (.fvar fv))
        else
          (false, remSplits)
      | _ =>
        let fn := e.getAppFn
        let args := e.getAppArgs
        match fn.constName?, args.size with
        | some ``Exists, 2 =>
          let fv : FVarId := { name := Name.num `_anneal_lint_v nextIdx }
          let lctx' := lctx.mkLocalDecl fv `x args[0]! .default .default
          isTrivialFalsePropAux env lctx' (nextIdx + 1) fuel remSplits
            (mkApp args[1]! (.fvar fv))
        | some ``Not, 1 =>
          isTrivialTruePropAux env lctx nextIdx fuel remSplits args[0]!
        | some ``And, 2 =>
          let (lOk, rem1) :=
            isTrivialFalsePropAux env lctx nextIdx fuel remSplits args[0]!
          if lOk then (true, rem1)
          else isTrivialFalsePropAux env lctx nextIdx fuel rem1 args[1]!
        | some ``Or, 2 =>
          let (lOk, rem1) :=
            isTrivialFalsePropAux env lctx nextIdx fuel remSplits args[0]!
          if !lOk then (false, rem1)
          else isTrivialFalsePropAux env lctx nextIdx fuel rem1 args[1]!
        | some ``Iff, 2 =>
          let (lt, rem1) :=
            isTrivialTruePropAux env lctx nextIdx fuel remSplits args[0]!
          let (rf, rem2) :=
            if lt then isTrivialFalsePropAux env lctx nextIdx fuel rem1 args[1]!
            else (false, rem1)
          if lt && rf then
            (true, rem2)
          else
            let (lf, rem3) :=
              isTrivialFalsePropAux env lctx nextIdx fuel rem2 args[0]!
            let (rt, rem4) :=
              if lf then
                isTrivialTruePropAux env lctx nextIdx fuel rem3 args[1]!
              else (false, rem3)
            (lf && rt, rem4)
        | some ``Eq, 3 =>
          (structurallyDisjointEq? env lctx args[1]! args[2]! == some false,
            remSplits)
        | some ``Nat.le, 2 =>
          (decideNatLe? env lctx args[0]! args[1]! == some false, remSplits)
        | some ``ite, 5 =>
          let (tOk, rem1) :=
            isTrivialFalsePropAux env lctx nextIdx fuel remSplits args[3]!
          if !tOk then (false, rem1)
          else isTrivialFalsePropAux env lctx nextIdx fuel rem1 args[4]!
        | some ``dite, 5 =>
          let fvT : FVarId := { name := Name.num `_anneal_lint_v nextIdx }
          let fvE : FVarId :=
            { name := Name.num `_anneal_lint_v (nextIdx + 1) }
          let lctxT := lctx.mkLocalDecl fvT `h args[1]! .default .default
          let lctxE := lctx.mkLocalDecl fvE `h
            (mkApp (mkConst ``Not) args[1]!) .default .default
          let (tOk, rem1) :=
            isTrivialFalsePropAux env lctxT (nextIdx + 2) fuel remSplits
              (mkApp args[3]! (.fvar fvT))
          if !tOk then (false, rem1)
          else
            isTrivialFalsePropAux env lctxE (nextIdx + 2) fuel rem1
              (mkApp args[4]! (.fvar fvE))
        | _, _ =>
          isTrivialFalseCasesOn env lctx nextIdx fuel remSplits e fn args

end

/-- Return `true` when `e` reduces syntactically/structurally (under bounded
recursion) to a trivially true proposition such as `True`, `a = a`,
`False → P`, `∃ x : Nat, True`, `0 ≤ 1`, or `P ∧ Q`. -/
def isTrivialTrueProp (env : Environment) (lctx : LocalContext)
    (nextIdx : Nat) (fuel : Nat) (e : Expr) : Bool :=
  (isTrivialTruePropAux env lctx nextIdx fuel 64 e).1

/-- Return `true` when `e` reduces syntactically/structurally (under bounded
recursion and constructor case-splits) to a trivially unsatisfiable proposition
such as `False`, `¬ True`, `∃ x, False`, `0 = 1`, `1 ≤ 0`, or `False ∧ P`. -/
def isTrivialFalseProp (env : Environment) (lctx : LocalContext)
    (nextIdx : Nat) (fuel : Nat) (e : Expr) : Bool :=
  (isTrivialFalsePropAux env lctx nextIdx fuel 64 e).1

/-- Strip outer `.mdata` wrappers from `e`. -/
def peelMData : Expr → Expr
  | .mdata _ b => peelMData b
  | e => e

/-- Summary of a captured MIR body needed for per-function `Specs.safety`
linting without reducing `locals` or `basicBlocks`. -/
structure CapturedBodySummary where
  argumentCount : Nat
  isUnsafe : Bool
  identityExpr : Expr
  identityText : Option String
  deriving Inhabited

/-- Kernel-checked constructor layout for a single-constructor structure
(`ctorName`, `numParams`, ordered `fieldNames`) derived from `ConstantInfo`. -/
structure StructCtorLayout where
  ctorName : Name
  numParams : Nat
  fieldNames : Array Name
  deriving Inhabited

/-- Resolve a single-constructor structure's kernel layout (`ConstantInfo`) and
cross-check `Lean.getStructureInfo?` when extension tables are populated. -/
def resolveStructCtorLayout (env : Environment) (inScope : Name → Bool)
    (structName ctorName : Name) (contextLabel : String) :
    IO StructCtorLayout := do
  let some (.inductInfo iv) := findInScope? env inScope structName
    | fail s!"missing or invalid {structName} structure {contextLabel}"
  if iv.isUnsafe || iv.numIndices != 0 || iv.ctors != [ctorName] then
    fail s!"invalid {structName} structure constructors {contextLabel}"
  let some (.ctorInfo cv) := findInScope? env inScope ctorName
    | fail s!"missing or invalid {ctorName} constructor {contextLabel}"
  if cv.isUnsafe || cv.induct != structName || cv.cidx != 0 ||
      cv.numParams != iv.numParams then
    fail s!"invalid {ctorName} constructor metadata {contextLabel}"
  let mut ty := cv.type
  for _ in [0:cv.numParams] do
    match peelMData ty with
    | .forallE _ _ b _ => ty := b
    | _ =>
      fail s!"malformed parameter telescope for {ctorName} {contextLabel}"
  let mut fieldNames : Array Name := Array.mkEmpty cv.numFields
  let mut seenFields : NameSet := {}
  for _ in [0:cv.numFields] do
    match peelMData ty with
    | .forallE n _ b _ =>
      if n.isAnonymous || seenFields.contains n then
        fail s!"duplicate or anonymous field {n} in {ctorName} {contextLabel}"
      seenFields := seenFields.insert n
      fieldNames := fieldNames.push n
      ty := b
    | _ =>
      fail s!"malformed field telescope for {ctorName} {contextLabel}"
  let ret := peelMData ty
  if (ret matches .forallE ..) || ret.getAppFn.constName? != some structName ||
      ret.getAppArgs.size != cv.numParams then
    fail s!"malformed return type for {ctorName} {contextLabel}"
  if let some sInfo := Lean.getStructureInfo? env structName then
    if sInfo.fieldNames != fieldNames then
      fail s!"StructureInfo mismatch for {structName} {contextLabel}"
  return { ctorName, numParams := cv.numParams, fieldNames }

/-- Return the unique 0-based field index for `fieldName` in `layout`. -/
def requireUniqueStructFieldIdx (layout : StructCtorLayout)
    (fieldName : Name) (contextLabel : String) : IO Nat := do
  let mut found? : Option Nat := none
  let mut idx : Nat := 0
  for n in layout.fieldNames do
    if n == fieldName then
      if found?.isSome then
        fail s!"duplicate {fieldName} field in {layout.ctorName} {contextLabel}"
      found? := some idx
    idx := idx + 1
  let some res := found?
    | fail s!"missing {fieldName} field in {layout.ctorName} {contextLabel}"
  return res

/-- Unfold `List Body` from `Trusted.MirAst.Program` up to `maxBodies` using
kernel-checked structure field lookup, failing closed on invalid
`Program`/`Body` layouts, constructors, or arities, and returning
`(summaries, truncReason?)`. -/
def extractCapturedBodies (env : Environment) (subjectName : Name)
    (maxBodies : Nat := 256) (inScope : Name → Bool := fun _ => true) :
    IO (Array CapturedBodySummary × Option String) := do
  let some subjectInfo := findInScope? env inScope subjectName
    | return (#[], none)
  let progTy := mkConst `Trusted.MirAst.Program
  let isMirProg := inScope `Trusted.MirAst.Program &&
    match Kernel.isDefEq env {} subjectInfo.type progTy with
    | .ok b => b
    | .error _ => false
  if !isMirProg then
    return (#[], none)
  let ctxLabel := s!"in {subjectName}"
  let progLayout ← resolveStructCtorLayout env inScope
    `Trusted.MirAst.Program `Trusted.MirAst.Program.mk ctxLabel
  let bodiesIdx ← requireUniqueStructFieldIdx progLayout `bodies ctxLabel
  let bodyFields? : Option (StructCtorLayout × Nat × Nat × Nat) ←
    if (findInScope? env inScope `Trusted.MirAst.Body).isSome ||
        (findInScope? env inScope `Trusted.MirAst.Body.mk).isSome then
      let bl ← resolveStructCtorLayout env inScope
        `Trusted.MirAst.Body `Trusted.MirAst.Body.mk ctxLabel
      let argCountIdx ←
        requireUniqueStructFieldIdx bl `argumentCount ctxLabel
      let isUnsafeIdx ← requireUniqueStructFieldIdx bl `isUnsafe ctxLabel
      let identityIdx ← requireUniqueStructFieldIdx bl `identity ctxLabel
      pure (some (bl, argCountIdx, isUnsafeIdx, identityIdx))
    else
      pure none
  let progExpr := kernelWhnfSafe env {} (mkConst subjectName)
  let progFn := progExpr.getAppFn
  let progArgs := progExpr.getAppArgs
  if progFn.constName? != some progLayout.ctorName then
    fail s!"unexpected Program constructor in {subjectName}: {progFn}"
  let expectedProgArity := progLayout.numParams + progLayout.fieldNames.size
  if progArgs.size != expectedProgArity then
    fail (s!"unexpected Program arity in {subjectName}: " ++
      s!"expected {expectedProgArity}, got {progArgs.size}")
  let some initCur := progArgs[progLayout.numParams + bodiesIdx]?
    | fail s!"missing Program.bodies argument {ctxLabel}"
  let mut cur := initCur
  let mut out : Array CapturedBodySummary := #[]
  let mut incompleteReason : Option String := none
  for _ in [0:maxBodies] do
    cur := kernelWhnfSafe env {} cur
    let fn := cur.getAppFn
    let args := cur.getAppArgs
    if fn.constName? == some ``List.cons && args.size == 3 then
      let bodyExpr := kernelWhnfSafe env {} args[1]!
      let bFn := bodyExpr.getAppFn
      let bArgs := bodyExpr.getAppArgs
      if bFn.constName? == some `Trusted.MirAst.Body.mk then
        let some (bl, argCountIdx, isUnsafeIdx, identityIdx) := bodyFields?
          | fail s!"missing Trusted.MirAst.Body structure {ctxLabel}"
        let expectedBodyArity := bl.numParams + bl.fieldNames.size
        if bArgs.size != expectedBodyArity then
          fail (s!"unexpected Body arity in {subjectName}: " ++
            s!"expected {expectedBodyArity}, got {bArgs.size}")
        let some argCountExpr := bArgs[bl.numParams + argCountIdx]?
          | fail s!"missing Body.argumentCount argument {ctxLabel}"
        let some isUnsafeExpr := bArgs[bl.numParams + isUnsafeIdx]?
          | fail s!"missing Body.isUnsafe argument {ctxLabel}"
        let some identityExpr := bArgs[bl.numParams + identityIdx]?
          | fail s!"missing Body.identity argument {ctxLabel}"
        match extractNatLit? env {} argCountExpr,
            extractBoolLit? env {} isUnsafeExpr with
        | some argCount, some isUnsafe =>
          let identityText := extractStringLit? env {} identityExpr
          out := out.push {
            argumentCount := argCount
            isUnsafe, identityExpr, identityText }
        | _, _ =>
          incompleteReason := incompleteReason.orElse
            (fun () => some "non-literal body metadata")
      else
        incompleteReason := incompleteReason.orElse
          (fun () => some "unreducible body constructor")
      cur := args[2]!
    else
      if fn.constName? != some ``List.nil && incompleteReason.isNone then
        incompleteReason := some "unreducible Captured.program.bodies list"
      return (out, incompleteReason)
  let rem := kernelWhnfSafe env {} cur
  let truncReason := incompleteReason.orElse fun () =>
    if rem.getAppFn.constName? != some ``List.nil then
      some s!"after {maxBodies} captured bodies"
    else
      none
  return (out, truncReason)

/-- Build a Lean list expression `[e_0, ..., e_{n-1}]` of element type `elemTy`.
-/
def mkListExpr (elemTy : Expr) (elems : List Expr) : Expr :=
  elems.foldr
    (fun head tail =>
      mkApp3 (mkConst ``List.cons [Level.zero]) elemTy head tail)
    (mkApp (mkConst ``List.nil [Level.zero]) elemTy)

/-- Return `true` when `n` is an author-written variable name rather than a
wildcard, anonymous arrow domain, instance binder, or macro-hygiene name. -/
def isUserNamedBinder (n : Name) (bi : BinderInfo) : Bool :=
  !bi.isInstImplicit &&
  !n.isAnonymous &&
  !n.hasMacroScopes &&
  match n with
  | .str .anonymous s => !s.startsWith "_" && !s.endsWith "✝" && s != "this"
  | _ => false

/-- Count `.forallE` binders (up to `fuel`) and return `(arity, codomain)`. -/
def countForallArityAndCod : Nat → Expr → Nat × Expr
  | 0, ty => (0, peelMData ty)
  | fuel + 1, ty =>
    match peelMData ty with
    | .forallE _ _ b _ =>
      let (k, cod) := countForallArityAndCod fuel b
      (k + 1, cod)
    | other => (0, other)

/-- Collect `.forallE` domain expressions (up to `fuel`) and final codomain. -/
def collectForallDomsAndCod :
    Nat → Expr → Array Expr → Option (Array Expr × Expr)
  | 0, ty, acc =>
    let p := peelMData ty
    if p matches .forallE .. then none else some (acc, p)
  | fuel + 1, ty, acc =>
    match peelMData ty with
    | .forallE _ dom b _ => collectForallDomsAndCod fuel b (acc.push dom)
    | other => some (acc, other)

/-- For a registered equation-compiler matcher constant in `allMatchers`,
inspect `ci.type` in `env.checked` to identify `(argPos, altArity)` for each
branch alternative argument `< numArgs` when at least two branches exist. -/
def matcherAltArities? (env : Environment) (allMatchers : NameSet)
    (cName : Name) (numArgs : Nat) : Option (Array (Nat × Nat)) := do
  if !allMatchers.contains cName then none
  let ci ← env.checked.get.find? cName
  let (doms, retCod) ← collectForallDomsAndCod 256 ci.type #[]
  let totalParams := doms.size
  let .bvar retBVar := peelMData retCod.getAppFn | none
  if retBVar ≥ totalParams then none
  let motiveIdx := totalParams - 1 - retBVar
  let limit := Nat.min totalParams numArgs
  let mut alts : Array (Nat × Nat) := #[]
  for pos in [motiveIdx + 1 : limit] do
    let (altArity, altCod) := countForallArityAndCod 64 doms[pos]!
    let expectedMotiveBVar := (pos - (motiveIdx + 1)) + altArity
    if peelMData altCod.getAppFn == .bvar expectedMotiveBVar then
      alts := alts.push (pos, altArity)
  if alts.size ≥ 2 then some alts else none

/-- One peeled `.lam` binder of a matcher branch alternative. -/
structure PeeledLamBinder where
  name : Name
  dom : Expr
  lctxAtDom : LocalContext
  nextIdxAtDom : Nat
  bi : BinderInfo
  usedInBody : Bool
  deriving Inhabited

/-- Peeled branch alternative of a matcher application. -/
structure PeeledAltBranch where
  argPos : Nat
  binders : Array PeeledLamBinder
  finalBody : Expr
  finalLctx : LocalContext
  finalNextIdx : Nat
  deriving Inhabited

/-- Peel exactly `arity` outer `.lam` binders from `cur`, instantiating each
with a fresh local declaration in `lctx`. -/
def peelExactAltLams :
    Nat → LocalContext → Nat → Expr → Array PeeledLamBinder →
      Option (Array PeeledLamBinder × Expr × LocalContext × Nat)
  | 0, lctx, nextIdx, cur, acc => some (acc, cur, lctx, nextIdx)
  | k + 1, lctx, nextIdx, cur, acc =>
    match peelMData cur with
    | .lam n d b bi =>
      let item : PeeledLamBinder := {
        name := n
        dom := d
        lctxAtDom := lctx
        nextIdxAtDom := nextIdx
        bi := bi
        usedInBody := b.hasLooseBVar 0
      }
      let fv : FVarId := { name := Name.num `_anneal_unused_v nextIdx }
      let lctx' := lctx.mkLocalDecl fv n d bi
      peelExactAltLams k lctx' (nextIdx + 1) (b.instantiate1 (.fvar fv))
        (acc.push item)
    | _ => none

/-- Return per-argument skip flags for a constant application `cName.{cLevels}`
of `arity` arguments: skip synthesized instance arguments (`[inst]`) and
non-explicit bare type parameters (`{α : Sort u}` with `u ≠ 0` after
instantiating `ci.levelParams` with `cLevels`) where Lean's type inference
copies lambda binder names into inferred arrow types, while traversing `Prop`
parameters (`u = 0`) and function-typed motives (`{motive : ... → Sort u}`). -/
def constParamSkipMask (env : Environment) (cName : Name)
    (cLevels : List Level) (arity : Nat) : Array Bool :=
  let rec go (ty : Expr) (rem : Nat) (acc : Array Bool) : Array Bool :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      match peelMData ty with
      | .forallE _ dom body bi =>
        let skip :=
          bi.isInstImplicit ||
            (!bi.isExplicit &&
              match peelMData dom with
              | .sort lvl => !lvl.normalize.isZero
              | _ => false)
        go body rem' (acc.push skip)
      | _ => acc
  match env.checked.get.find? cName with
  | some ci =>
    let ty :=
      if ci.levelParams.length == cLevels.length then
        ci.instantiateTypeLevelParams cLevels
      else
        ci.type
    go ty arity #[]
  | none => #[]

/-- Return `true` when `ty` reduces under `kernelWhnfSafe` (after peeling any
`∀` telescope) to a higher sort `Sort u` with `u ≠ 0`. -/
partial def isHigherSortTypeTy (env : Environment) (lctx : LocalContext)
    (nextIdx : Nat) (ty : Expr) : Bool :=
  match kernelWhnfSafe env lctx ty with
  | .sort lvl => !lvl.isZero
  | .forallE n d b bi =>
    let fv : FVarId := { name := Name.num `_anneal_typeformer_v nextIdx }
    let lctx' := lctx.mkLocalDecl fv n d bi
    isHigherSortTypeTy env lctx' (nextIdx + 1) (b.instantiate1 (.fvar fv))
  | _ => false

/-- Return `true` when `e` has a type-former type `(x₁ : τ₁) → ... → Sort u`
with `u ≠ 0` (i.e. `e` denotes a sort or predicate/type family rather than a
proof or value term). -/
def isHigherSortType (env : Environment) (lctx : LocalContext)
    (nextIdx : Nat) (e : Expr) : Bool :=
  match Kernel.check env lctx e with
  | .ok ty => isHigherSortTypeTy env lctx nextIdx ty
  | .error _ => false

/-- Return `true` when `e` has kernel type `Prop` (`Sort 0`). -/
def isPropSortBody (env : Environment) (lctx : LocalContext)
    (e : Expr) : Bool :=
  match Kernel.check env lctx e with
  | .ok ty => kernelWhnfSafe env lctx ty == .sort .zero
  | .error _ => false

/-- Collect user-named bindings (in `.lam`, `Prop`-valued `.forallE`, `.letE`)
whose loose bound variable index `0` never occurs in the body expression.
Dependent conditionals (`if h : c then t else e`, elaborated as `dite`) and
dependent pattern matches (`match h : x with ...`, elaborated via `allMatchers`
with shared trailing `Eq`/`HEq` branch binders) treat `h` as used when
referenced in at least one branch; synthesized `[inst]` arguments, non-explicit
higher-sort type parameters (`{α : Type}`), and type-former lambda bodies are
skipped; and `.forallE` nodes are checked only when their codomain has sort
`Prop` (universal quantification rather than arrow types `(x : Nat) → Nat`). -/
partial def collectUnusedBindersExprAux (env : Environment)
    (allMatchers : NameSet) (lctx : LocalContext) (nextIdx : Nat)
    (e : Expr) : Array String :=
  match e with
  | .mdata _ b => collectUnusedBindersExprAux env allMatchers lctx nextIdx b
  | _ =>
    let fn := e.getAppFn
    match fn.constName? with
    | some cName =>
      let args := e.getAppArgs
      let skipMask := constParamSkipMask env cName fn.constLevels! args.size
      let argUnused (idx : Nat) : Array String :=
        if skipMask[idx]?.getD false then #[]
        else collectUnusedBindersExprAux env allMatchers lctx nextIdx args[idx]!
      if cName == ``dite && args.size ≥ 5 then
        let pre := argUnused 0 ++ argUnused 1 ++ argUnused 2
        let branches := match peelMData args[3]!, peelMData args[4]! with
          | .lam n1 d1 b1 bi1, .lam n2 d2 b2 bi2 =>
            if n1 == n2 && bi1 == bi2 then
              let here :=
                if isUserNamedBinder n1 bi1 &&
                    !b1.hasLooseBVar 0 && !b2.hasLooseBVar 0 then
                  #[n1.toString]
                else
                  #[]
              let fv1 : FVarId :=
                { name := Name.num `_anneal_unused_v nextIdx }
              let fv2 : FVarId :=
                { name := Name.num `_anneal_unused_v (nextIdx + 1) }
              let lctx1 := lctx.mkLocalDecl fv1 n1 d1 bi1
              let lctx2 := lctx.mkLocalDecl fv2 n2 d2 bi2
              here ++
                collectUnusedBindersExprAux env allMatchers lctx nextIdx d1 ++
                collectUnusedBindersExprAux env allMatchers lctx1 (nextIdx + 2)
                  (b1.instantiate1 (.fvar fv1)) ++
                collectUnusedBindersExprAux env allMatchers lctx nextIdx d2 ++
                collectUnusedBindersExprAux env allMatchers lctx2 (nextIdx + 2)
                  (b2.instantiate1 (.fvar fv2))
            else
              argUnused 3 ++ argUnused 4
          | _, _ => argUnused 3 ++ argUnused 4
        let tail :=
          (List.range (args.size - 5)).foldl (init := #[]) fun acc k =>
            acc ++ argUnused (k + 5)
        pre ++ branches ++ tail
      else
        let matchShared? : Option (Array PeeledAltBranch × Nat) := do
          let alts ← matcherAltArities? env allMatchers cName args.size
          let mut peeled : Array PeeledAltBranch := #[]
          for (pos, arity) in alts do
            if skipMask[pos]?.getD false then failure
            let (bs, body, fLctx, fIdx) ←
              peelExactAltLams arity lctx nextIdx args[pos]! #[]
            peeled := peeled.push {
              argPos := pos
              binders := bs
              finalBody := body
              finalLctx := fLctx
              finalNextIdx := fIdx
            }
          let minB := peeled.foldl (fun m br => Nat.min m br.binders.size)
            peeled[0]!.binders.size
          let isEqDom (d : Expr) : Bool :=
            let hd := (peelMData d).getAppFn.constName?
            hd == some ``Eq || hd == some ``HEq
          let mut shared : Nat := 0
          for k in [0:minB] do
            let r := k + 1
            if shared == k then
              let b0 := peeled[0]!.binders[peeled[0]!.binders.size - r]!
              let allMatch := isUserNamedBinder b0.name b0.bi &&
                peeled.all fun br =>
                  let bi := br.binders[br.binders.size - r]!
                  bi.name == b0.name && bi.bi == b0.bi && isEqDom bi.dom
              if allMatch then
                shared := r
          if shared > 0 then some (peeled, shared) else none
        match matchShared? with
        | some (peeled, shared) =>
          let firstAltPos := peeled[0]!.argPos
          (List.range args.size).foldl (init := #[]) fun acc idx =>
            match peeled.find? (·.argPos == idx) with
            | none => acc ++ argUnused idx
            | some br =>
              let prefixEnd := br.binders.size - shared
              let prefOut := (List.range prefixEnd).foldl (init := #[])
                fun pAcc j =>
                  let b := br.binders[j]!
                  let h := if isUserNamedBinder b.name b.bi && !b.usedInBody
                    then #[b.name.toString] else #[]
                  pAcc ++ h ++
                    collectUnusedBindersExprAux env allMatchers b.lctxAtDom
                      b.nextIdxAtDom b.dom
              let sufOut := (List.range shared).foldl (init := #[])
                fun sAcc j =>
                  let pos := prefixEnd + j
                  let r := br.binders.size - pos
                  let b := br.binders[pos]!
                  let h :=
                    if idx == firstAltPos &&
                        !peeled.any (fun br' =>
                          br'.binders[br'.binders.size - r]!.usedInBody) then
                      #[b.name.toString]
                    else
                      #[]
                  sAcc ++ h ++
                    collectUnusedBindersExprAux env allMatchers b.lctxAtDom
                      b.nextIdxAtDom b.dom
              acc ++ prefOut ++ sufOut ++
                collectUnusedBindersExprAux env allMatchers br.finalLctx
                  br.finalNextIdx br.finalBody
        | none =>
          (List.range args.size).foldl (init := #[]) fun acc idx =>
            acc ++ argUnused idx
    | none =>
      match e with
      | .lam n d b bi =>
        let fv : FVarId := { name := Name.num `_anneal_unused_v nextIdx }
        let lctx' := lctx.mkLocalDecl fv n d bi
        let bInst := b.instantiate1 (.fvar fv)
        -- Short-circuit before running `kernelWhnfSafe` or `Kernel.check` so
        -- used and anonymous/instance binders incur zero kernel typechecks.
        let here :=
          if isUserNamedBinder n bi && !b.hasLooseBVar 0 then
            let isImplicitSortParam :=
              !bi.isExplicit &&
                match kernelWhnfSafe env lctx d with
                | .sort lvl => !lvl.isZero
                | _ => false
            if !isImplicitSortParam && !isHigherSortType env lctx' (nextIdx + 1) bInst then
              #[n.toString]
            else
              #[]
          else
            #[]
        here ++ collectUnusedBindersExprAux env allMatchers lctx nextIdx d ++
          collectUnusedBindersExprAux env allMatchers lctx' (nextIdx + 1) bInst
      | .forallE n d b bi =>
        let fv : FVarId := { name := Name.num `_anneal_unused_v nextIdx }
        let lctx' := lctx.mkLocalDecl fv n d bi
        let bInst := b.instantiate1 (.fvar fv)
        -- Short-circuit before `isPropSortBody` (`Kernel.check`) unless `n` is
        -- an unused author-named binder.
        let here :=
          if isUserNamedBinder n bi && !b.hasLooseBVar 0 &&
              isPropSortBody env lctx' bInst then
            #[n.toString]
          else
            #[]
        here ++ collectUnusedBindersExprAux env allMatchers lctx nextIdx d ++
          collectUnusedBindersExprAux env allMatchers lctx' (nextIdx + 1) bInst
      | .letE n t v b nondep =>
        let here := if isUserNamedBinder n .default && !b.hasLooseBVar 0
          then #[n.toString] else #[]
        let fv : FVarId := { name := Name.num `_anneal_unused_v nextIdx }
        let lctx' := lctx.mkLetDecl fv n t v nondep
        here ++
          collectUnusedBindersExprAux env allMatchers lctx nextIdx t ++
          collectUnusedBindersExprAux env allMatchers lctx nextIdx v ++
          collectUnusedBindersExprAux env allMatchers lctx' (nextIdx + 1)
            (b.instantiate1 (.fvar fv))
      | .app f a =>
        collectUnusedBindersExprAux env allMatchers lctx nextIdx f ++
          collectUnusedBindersExprAux env allMatchers lctx nextIdx a
      | .proj _ _ b =>
        collectUnusedBindersExprAux env allMatchers lctx nextIdx b
      | _ => #[]

/-- Collect user-named bindings with unused bound variables in closed `e`. -/
def collectUnusedBindersExpr (env : Environment) (allMatchers : NameSet)
    (e : Expr) : Array String :=
  collectUnusedBindersExprAux env allMatchers {} 0 e

/-- Deduplicate strings preserving first-seen order. -/
def dedupStrings (xs : Array String) : Array String :=
  xs.foldl (init := #[]) fun acc s =>
    if acc.contains s then acc else acc.push s

/-- Extracted field constants and domain types for checking either a
`Trusted.MirSemantics.Specs` or `Trusted.MirSemantics.SpecsV2` specification.
-/
structure MirSpecShape where
  specLabel : String
  safetyField : Name
  propField : Name
  idTy : Expr
  safetyArgTy : Expr
  valTy : Expr
  callerMemTy? : Option Expr
  progTy : Expr

/-- Peel `List elemTy` element type from an expression `argsTy`. -/
def peelListElemTy? (env : Environment) (argsTy : Expr) : Option Expr :=
  let whnf := kernelWhnfSafe env {} argsTy
  match whnf.getAppFn.constName?, whnf.getAppArgs with
  | some ``List, #[elemTy] => some elemTy
  | _, _ => none

/-- Peel domain types from either `Trusted.MirSemantics.Specs` or
`Trusted.MirSemantics.SpecsV2` in `env` when `specTy` is definitionally equal
to one of them within `inScope`. -/
def mirSpecShape? (env : Environment) (specTy : Expr)
    (inScope : Name → Bool := fun _ => true) :
    Option MirSpecShape := do
  let isType (constName : Name) : Bool :=
    inScope constName &&
      match Kernel.isDefEq env {} specTy (mkConst constName) with
      | .ok b => b
      | .error _ => false
  if isType `Trusted.MirSemantics.Specs then
    let safetyInfo ← findInScope? env inScope `Trusted.MirSemantics.Specs.safety
    let .forallE _ _ (.forallE _ idTy (.forallE _ argsTy _ _) _) _ :=
      safetyInfo.type | none
    let valTy ← peelListElemTy? env argsTy
    let propInfo ← findInScope? env inScope `Trusted.MirSemantics.Specs.property
    let .forallE _ _ (.forallE _ progTy _ _) _ := propInfo.type | none
    some {
      specLabel := "Specs"
      safetyField := `Trusted.MirSemantics.Specs.safety
      propField := `Trusted.MirSemantics.Specs.property
      idTy
      safetyArgTy := argsTy
      valTy
      callerMemTy? := none
      progTy
    }
  else if isType `Trusted.MirSemantics.SpecsV2 then
    let safetyInfo ←
      findInScope? env inScope `Trusted.MirSemantics.SpecsV2.safety
    let .forallE _ _ (.forallE _ idTy (.forallE _ queryTy _ _) _) _ :=
      safetyInfo.type | none
    let queryMkInfo ← findInScope? env inScope `Trusted.MirSemantics.Query.mk
    let .forallE _ argsTy (.forallE _ callerMemTy _ _) _ :=
      queryMkInfo.type | none
    let valTy ← peelListElemTy? env argsTy
    let propInfo ←
      findInScope? env inScope `Trusted.MirSemantics.SpecsV2.property
    let .forallE _ _ (.forallE _ progTy _ _) _ := propInfo.type | none
    some {
      specLabel := "SpecsV2"
      safetyField := `Trusted.MirSemantics.SpecsV2.safety
      propField := `Trusted.MirSemantics.SpecsV2.property
      idTy
      safetyArgTy := queryTy
      valTy
      callerMemTy? := some callerMemTy
      progTy
    }
  else
    none

/-- Run advisory anti-vacuity specification linting over the replayed target
environment, returning sorted deduplicated [`SpecLintWarning`]s. -/
def inspectSpecVacuity (env : Environment) (allMatchers : NameSet)
    (authoredSpecDefs : Array Name) (subjectName specName : Name)
    (inScope : Name → Bool := fun _ => true) :
    IO (Array SpecLintWarning) := do
  let mut warnings : Array SpecLintWarning := #[]
  -- 1. Syntactic unused user-named bindings across AST-authored `def`/`abbrev`
  --    declarations from `"spec-preflight"` (`userDeclarations`).
  for n in authoredSpecDefs do
    if let some ci := findInScope? env inScope n then
      if ci matches .defnInfo _ then
        if let some val := ci.value? true then
          let unused :=
            dedupStrings (collectUnusedBindersExpr env allMatchers val)
          unless unused.isEmpty do
            let listStr := String.intercalate ", " unused.toList
            let declStr := (privateToUserName n).toString
            warnings := warnings.push {
              code := "unused_spec_binding"
              declaration := declStr
              message :=
                s!"unused argument binding(s) in `{declStr}`: {listStr}"
            }
  -- 2. Semantic `Specs` / `SpecsV2` checks (skipping mock test shapes).
  let specShape? := match findInScope? env inScope specName with
    | some specInfo => mirSpecShape? env specInfo.type inScope
    | none => none
  if let some shape := specShape? then
    let specDeclStr := (privateToUserName specName).toString
    let safetyFn := mkApp (mkConst shape.safetyField) (mkConst specName)
    let propFn := mkApp (mkConst shape.propField) (mkConst specName)
    -- 2a. Global `safety` satisfiability check with opaque `(id, query)`.
    let idFVar : FVarId := { name := `_anneal_lint_safety_id }
    let queryFVar : FVarId := { name := `_anneal_lint_safety_args }
    let lctxSafety := ({} : LocalContext)
      |>.mkLocalDecl idFVar `id shape.idTy .default .default
      |>.mkLocalDecl queryFVar `q shape.safetyArgTy .default .default
    let globalSafety := mkApp2 safetyFn (.fvar idFVar) (.fvar queryFVar)
    if isTrivialFalseProp env lctxSafety 100 16 globalSafety then
      warnings := warnings.push {
        code := "unsatisfiable_safety"
        declaration := specDeclStr
        message :=
          s!"{shape.specLabel}.safety reduces to a trivially unsatisfiable " ++
          "proposition regardless of function identity or arguments"
      }
    else
      -- 2b. Per-unsafe-body `safety` satisfiability check (catches typos
      --     or wrong argument arities on unsafe bodies).
      let (bodies, truncReason?) ←
        extractCapturedBodies env subjectName (inScope := inScope)
      let maxCheckedArgs : Nat := 32
      if let some reason := truncReason? then
        warnings := warnings.push {
          code := "vacuity_check_truncated"
          declaration := specDeclStr
          message :=
            s!"{shape.specLabel}.safety per-body lint truncated ({reason})"
        }
      for idx in [0:bodies.size] do
        if let some body := bodies[idx]? then
          if body.isUnsafe then
            let bodyLabel := match body.identityText with
              | some s => if s.isEmpty then s!"body#{idx}" else s
              | none => s!"body#{idx}"
            if body.argumentCount <= maxCheckedArgs then
              let mut lctxBody : LocalContext := {}
              let mut argExprs : List Expr := []
              for aIdx in [0:body.argumentCount] do
                let fv : FVarId := { name := Name.num `_anneal_lint_arg aIdx }
                lctxBody := lctxBody.mkLocalDecl fv `arg shape.valTy
                  .default .default
                argExprs := argExprs ++ [.fvar fv]
              let argsListExpr := mkListExpr shape.valTy argExprs
              let (lctxQuery, safetyArgExpr) := match shape.callerMemTy? with
                | none => (lctxBody, argsListExpr)
                | some memTy =>
                  let memFVar : FVarId := { name := `_anneal_lint_caller_mem }
                  (lctxBody.mkLocalDecl memFVar `callerMem memTy
                    .default .default,
                   mkApp2 (mkConst `Trusted.MirSemantics.Query.mk)
                     argsListExpr (.fvar memFVar))
              let idArg := match body.identityText with
                | some s => .lit (.strVal s)
                | none => body.identityExpr
              let bodySafety := mkApp2 safetyFn idArg safetyArgExpr
              if isTrivialFalseProp env lctxQuery 100 16 bodySafety then
                warnings := warnings.push {
                  code := "unsatisfiable_safety"
                  declaration := specDeclStr
                  body := some bodyLabel
                  message :=
                    s!"{shape.specLabel}.safety reduces to a trivially " ++
                    s!"unsatisfiable proposition for unsafe body " ++
                    s!"`{bodyLabel}` ({body.argumentCount} arg(s))"
                }
            else
              warnings := warnings.push {
                code := "vacuity_check_truncated"
                declaration := specDeclStr
                body := some bodyLabel
                message :=
                  s!"{shape.specLabel}.safety per-body lint skipped " ++
                  s!"unsafe body `{bodyLabel}` ({body.argumentCount} > " ++
                  s!"{maxCheckedArgs} args)"
              }
    -- 2c. `property` triviality & `Program`-ignorance check.
    let progFVar : FVarId := { name := `_anneal_lint_prog }
    let lctxProp := ({} : LocalContext)
      |>.mkLocalDecl progFVar `p shape.progTy .default .default
    let propApplied := mkApp propFn (.fvar progFVar)
    let propReduced := kernelWhnfSafe env lctxProp propApplied
    if isTrivialTrueProp env lctxProp 100 16 propReduced then
      warnings := warnings.push {
        code := "trivial_property"
        declaration := specDeclStr
        message :=
          s!"{shape.specLabel}.property reduces to a trivially true " ++
          "proposition"
      }
    else if !propReduced.containsFVar progFVar then
      warnings := warnings.push {
        code := "unused_spec_binding"
        declaration := specDeclStr
        message :=
          s!"{shape.specLabel}.property ignores its `Program` argument " ++
          "(normalized body does not reference the captured program)"
      }
  else
    let envSpecTy := mkConst `Trusted.Framework.MirEnvelopeSpec
    let isEnvelopeSpec := match findInScope? env inScope specName with
      | some specInfo =>
        inScope `Trusted.Framework.MirEnvelopeSpec &&
        match Kernel.isDefEq env {} specInfo.type envSpecTy with
        | .ok b => b
        | .error _ => false
      | none => false
    if isEnvelopeSpec then
      let extractLiteralListLen? (listExpr : Expr) (maxLen : Nat) :
          Option Nat := Id.run do
        let mut cur := listExpr
        let mut count : Nat := 0
        for _ in [0:maxLen + 1] do
          cur := kernelWhnfSafe env {} cur
          let fn := cur.getAppFn
          let args := cur.getAppArgs
          if fn.constName? == some ``List.nil && args.size == 1 then
            return some count
          else if fn.constName? == some ``List.cons && args.size == 3 then
            count := count + 1
            cur := args[2]!
          else
            return none
        return none
      let specDeclStr := (privateToUserName specName).toString
      let entriesProj :=
        mkApp (mkConst `Trusted.Framework.MirEnvelopeSpec.entries)
          (mkConst specName)
      let maxEntries : Nat := 256
      let maxCheckedArgs : Nat := 32
      let mut capturedBodiesCache? :
          Option (Array CapturedBodySummary × Option String) := none
      let mut cur := entriesProj
      let mut done := !inScope `Trusted.Framework.MirEnvelopeSpec.entries
      let mut truncReason? : Option String :=
        if inScope `Trusted.Framework.MirEnvelopeSpec.entries then none
        else some "unreducible MirEnvelopeSpec.entries list"
      for idx in [0:maxEntries] do
        if done then
          pure ()
        else
          cur := kernelWhnfSafe env {} cur
          let fn := cur.getAppFn
          let args := cur.getAppArgs
          if fn.constName? == some ``List.nil && args.size == 1 then
            done := true
          else if fn.constName? == some ``List.cons && args.size == 3 then
            let entryExpr := args[1]!
            let sigExpr := .proj `Trusted.Framework.VerifiedEntry 1 entryExpr
            let isUnsafeOpt := extractBoolLit? env {}
              (.proj `Trusted.Framework.MirSignature 0 sigExpr)
            let idOpt := extractStringLit? env {}
              (.proj `Trusted.Framework.VerifiedEntry 0 entryExpr)
            match isUnsafeOpt with
            | some true =>
              let contractExpr :=
                .proj `Trusted.Framework.VerifiedEntry 2 entryExpr
              let safetyPreFn :=
                .proj `Trusted.Framework.FnContract 0 contractExpr
              let bodyLabel := idOpt.filter (fun s => !s.isEmpty)
              let labelDesc := match bodyLabel with
                | some s => s!"`{s}`"
                | none => s!"entry#{idx}"
              let qFVar : FVarId := { name := `_anneal_lint_safety_query }
              let lctxSafety := ({} : LocalContext)
                |>.mkLocalDecl qFVar `q
                  (mkConst `Trusted.MirSemantics.Query) .default .default
              let appliedSafety := mkApp safetyPreFn (.fvar qFVar)
              if isTrivialFalseProp env lctxSafety 100 16 appliedSafety then
                warnings := warnings.push {
                  code := "unsatisfiable_safety"
                  declaration := specDeclStr
                  body := bodyLabel
                  message :=
                    "MirEnvelopeSpec.entries safetyPre reduces to a " ++
                    "trivially unsatisfiable proposition for unsafe " ++
                    s!"{labelDesc}"
                }
              else
                let paramsExpr :=
                  .proj `Trusted.Framework.MirSignature 2 sigExpr
                let mut paramCount? :=
                  extractLiteralListLen? paramsExpr maxEntries
                if paramCount?.isNone then
                  if let some idStr := bodyLabel then
                    let (bodies, bodyTrunc?) ← match capturedBodiesCache? with
                      | some cached => pure cached
                      | none =>
                        let res ←
                          extractCapturedBodies env subjectName
                            (inScope := inScope)
                        capturedBodiesCache? := some res
                        pure res
                    if let some bReason := bodyTrunc? then
                      truncReason? := truncReason?.orElse
                        (fun () => some bReason)
                    let matchesId := bodies.filter fun b =>
                      b.identityText == some idStr
                    if matchesId.size == 1 then
                      paramCount? := some matchesId[0]!.argumentCount
                match paramCount? with
                | some k =>
                  if k <= maxCheckedArgs then
                    let valTy := mkConst `Trusted.MirSemantics.Val
                    let memTy := mkConst `Trusted.MirSemantics.CallerMemory
                    let mut lctxBody : LocalContext := {}
                    let mut argExprs : List Expr := []
                    for aIdx in [0:k] do
                      let fv : FVarId :=
                        { name := Name.num `_anneal_lint_arg aIdx }
                      lctxBody := lctxBody.mkLocalDecl fv `arg valTy
                        .default .default
                      argExprs := argExprs ++ [.fvar fv]
                    let argsListExpr := mkListExpr valTy argExprs
                    let memFVar : FVarId :=
                      { name := `_anneal_lint_caller_mem }
                    let lctxQuery := lctxBody.mkLocalDecl memFVar `callerMem
                      memTy .default .default
                    let queryExpr := mkApp2
                      (mkConst `Trusted.MirSemantics.Query.mk)
                      argsListExpr (.fvar memFVar)
                    let bodySafety := mkApp safetyPreFn queryExpr
                    if inScope `Trusted.MirSemantics.Query.mk &&
                        isTrivialFalseProp env lctxQuery 100 16 bodySafety then
                      warnings := warnings.push {
                        code := "unsatisfiable_safety"
                        declaration := specDeclStr
                        body := bodyLabel
                        message :=
                          "MirEnvelopeSpec.entries safetyPre reduces to a " ++
                          "trivially unsatisfiable proposition for unsafe " ++
                          s!"{labelDesc} ({k} arg(s))"
                      }
                  else
                    truncReason? := truncReason?.orElse (fun () =>
                      some (s!"unsafe entry {labelDesc} exceeds " ++
                        s!"{maxCheckedArgs} args"))
                | none =>
                  truncReason? := truncReason?.orElse
                    (fun () => some "non-literal MirSignature.params")
            | some false => pure ()
            | none =>
              truncReason? := truncReason?.orElse
                (fun () => some "non-literal MirVerifiedEntry metadata")
            cur := args[2]!
          else
            truncReason? := truncReason?.orElse
              (fun () => some "unreducible MirEnvelopeSpec.entries list")
            done := true
      if !done && truncReason?.isNone then
        let rem := kernelWhnfSafe env {} cur
        if rem.getAppFn.constName? != some ``List.nil then
          truncReason? := some s!"after {maxEntries} verified entries"
      if let some reason := truncReason? then
        warnings := warnings.push {
          code := "vacuity_check_truncated"
          declaration := specDeclStr
          message := s!"MirEnvelopeSpec.entries lint truncated ({reason})"
        }
  -- Sort and deduplicate deterministically.
  let sorted := warnings.qsort (fun a b => a.sortKey < b.sortKey)
  return sorted.foldl (init := #[]) fun acc w =>
    if acc.contains w then acc else acc.push w

/-- Resolve `"specPreflightMods"` and `"specPreflightDecls"` (`def`/`abbrev`
commands parsed during `"spec-preflight"`) against `specMods`, `specAllConsts`,
and `Meta.instanceExtension` so `unused_spec_binding` checks exact user-authored
definitions without elaborator suffix heuristics or `Expr`-spine walking. -/
def resolveAuthoredSpecDefs (j : Json) (checkedEnv originEnv : Environment)
    (arts : NameMap ImportArtifacts) (specMods : NameSet)
    (expectedIsMod : Std.HashMap Name Bool) (specAllConsts : List Name)
    (expectedReached : NameSet) (specName : Name)
    (inScope : Name → Bool := fun _ => true) : IO (Array Name) := do
  -- `cargo-anneal` (`target.rs`) unconditionally passes both
  -- `specPreflightMods` and `specPreflightDecls` (sending `[]` when
  -- `spec-preflight` fails so the `specMods` check below fails closed).
  -- Standalone `.olean`-only `target-audit` harnesses omit both keys; reject
  -- asymmetric omission or malformed arrays fail-closed.
  match j.getObjVal? "specPreflightMods", j.getObjVal? "specPreflightDecls" with
  | .error _, .error _ => return #[]
  | _, _ => pure ()
  let preflightMods ← match j.getObjVal? "specPreflightMods" with
    | .ok val => IO.ofExcept (fromJson? (α := Array String) val)
    | .error _ => fail "missing specPreflightMods in target-audit request"
  let preflightModSet : NameSet := .ofList (preflightMods.toList.map (·.toName))
  for m in specMods do
    unless preflightModSet.contains m do
      fail s!"unpreflighted specification module {m}"
  let preflightDecls ← match j.getObjVal? "specPreflightDecls" with
    | .ok val => IO.ofExcept (fromJson? (α := Array Json) val)
    | .error _ => fail "missing specPreflightDecls in target-audit request"
  let specConstSet : NameSet := .ofList specAllConsts
  let mut privMap : Std.HashMap (Name × Name) (Array Name) := {}
  for n in specAllConsts do
    if isPrivateName n then
      let modN ← origin originEnv n
      let key := (modN, privateToUserName n)
      privMap := privMap.insert key ((privMap.getD key #[]).push n)
  let mut instNames : NameSet := {}
  for m in specMods do
    let (olean, _) ← readImportedModuleParts arts m
    for (data, _) in olean do
      for sc in (partExtEntries Meta.instanceExtension.ext data) do
        match sc with
        | .global e | .scoped _ e =>
          if let some gn := e.globalName? then
            instNames := instNames.insert gn
  let validSpecDeclKinds : Array String := #[
    "def", "abbrev", "theorem", "structure", "inductive",
    "classInductive", "instance"
  ]
  let specMod ← origin originEnv specName
  let mut outSet : NameSet := {}
  for item in preflightDecls do
    let modStr ← field (α := String) item "module"
    let nameStr ← field (α := String) item "name"
    let rawKind ← field (α := String) item "kind"
    let isPriv ← field (α := Bool) item "isPrivate"
    let isOptional ← match item.getObjVal? "isOptional" with
      | .ok val => IO.ofExcept (fromJson? (α := Bool) val)
      | .error _ => pure false
    let isAnonInstHelper ← match item.getObjVal? "isAnonInstHelper" with
      | .ok val => IO.ofExcept (fromJson? (α := Bool) val)
      | .error _ => pure false
    unless validSpecDeclKinds.contains rawKind do
      fail s!"unknown specification declaration kind {rawKind}"
    let modN := modStr.toName
    let some userN := decodeCanonName? nameStr
      | fail s!"invalid encoded specification declaration name {nameStr}"
    if userN.isAnonymous then
      fail s!"invalid encoded specification declaration name {nameStr}"
    if isOptional && rawKind != "def" then
      fail s!"optional specification declaration {userN} must have kind def"
    if isAnonInstHelper then
      if rawKind != "def" then
        fail s!"anonymous instance helper {userN} must have kind def"
      let nsStr ← field (α := String) item "anonInstNs"
      match decodeCanonName? nsStr with
      | some _ => pure ()
      | none =>
        fail s!"invalid encoded anonymous instance namespace {nsStr}"
      continue
    if specMods.contains modN then
      let cands ←
        if isPriv then
          let cs := privMap.getD (modN, userN) #[]
          if cs.isEmpty then
            if isOptional then pure #[]
            else
              fail (s!"missing private specification declaration {userN} " ++
                s!"in {modN}")
          else
            pure cs
        else do
          let isPublicHere ←
            if specConstSet.contains userN then
              pure ((← origin originEnv userN) == modN)
            else
              pure false
          if isPublicHere then
            pure #[userN]
          else if expectedIsMod.getD modN false then
            let cs := privMap.getD (modN, userN) #[]
            if cs.isEmpty then
              if isOptional then pure #[]
              else fail s!"missing specification declaration {userN} in {modN}"
            else
              pure cs
          else if isOptional then
            pure #[]
          else
            fail s!"missing specification declaration {userN} in {modN}"
      for c in cands do
        unless (findInScope? checkedEnv inScope c).isSome do
          fail s!"unreplayed specification declaration {c}"
        if (rawKind == "def" || rawKind == "abbrev") &&
            !instNames.contains c &&
            (modN == specMod || expectedReached.contains c) then
          outSet := outSet.insert c
  return outSet.toArray.qsort Name.lt

/-- Map each allowed canonical target theorem root to
`(crateCtor, isEnvelopeRoot)`. -/
def canonicalRootInfo? : Name → Option (Name × Bool)
  | `Trusted.MirSemantics.CrateTheorem =>
    some (`Trusted.MirSemantics.Crate.mk, false)
  | `Trusted.MirSemantics.UnitTheorem =>
    some (`Trusted.MirSemantics.Crate.mk, false)
  | `Trusted.MirSemantics.CrateTheoremV2 =>
    some (`Trusted.MirSemantics.CrateV2.mk, false)
  | `Trusted.MirSemantics.UnitTheoremV2 =>
    some (`Trusted.MirSemantics.CrateV2.mk, false)
  | `Trusted.Framework.CrateMirEnvelopeTheorem =>
    some (`Trusted.Framework.MirEnvelope.mk, true)
  | `Trusted.Framework.UnitMirEnvelopeTheorem =>
    some (`Trusted.Framework.MirEnvelope.mk, true)
  | `Trusted.Concurrency.ConcurrentClientClaim =>
    some (`Trusted.Concurrency.ConcurrentClient.mk, false)
  | _ => none

/-- MIR `ExecutionModel` constants allowed to answer `hasUnsafeCall` with the
constant `false`. A model belongs here only if its step relation refuses every
call to an `unsafe fn` callee, as Profile v1 does through `callsAdmitted`. -/
def noUnsafeCallModels : List Name := [`Trusted.Framework.MirProfileV1]

/-- Search the `Trusted.*` definitions reachable from `root` for one whose body
references `forbidden`, without looking inside `barrier`. Returns the
referencing declaration, or `none` if there is none. Fails if more than
`maxDecls` declarations are reachable. -/
def findRefOutsideBarrier? (env : Environment) (inScope : Name → Bool)
    (root barrier forbidden : Name) (maxDecls : Nat := 4096) :
    IO (Option Name) := do
  let mut seen : NameSet := {}
  seen := seen.insert root
  let mut queue : Array Name := #[root]
  for idx in [0:maxDecls] do
    let some n := queue[idx]? | return none
    let some val := (findInScope? env inScope n).bind (·.value? true)
      | continue
    for c in val.getUsedConstants do
      if c == forbidden then
        return some n
      if c != barrier && c.getRoot == `Trusted && !seen.contains c then
        seen := seen.insert c
        queue := queue.push c
  if queue.size > maxDecls then
    fail (s!"call-site safety guard: more than {maxDecls} declarations " ++
      s!"reachable from {root}")
  return none

/-- Reject a canonical target theorem root that skips callee safety discharge
at intra-crate calls to `unsafe fn` callees. Profile v2 and envelope models
admit such calls and run the callee's body without checking its safety
precondition, so the root must discharge that precondition at each call site.

1. A Profile v2 root (`CrateTheoremV2`, `UnitTheoremV2`) must reach
   `BodyVerifiedV2` only through `BodyVerifiedWithCallSafetyV2`, which adds
   `CallSiteSafetyV2`. Any other `Trusted.*` definition between the root and
   `BodyVerifiedV2` would state the per-body obligation without call-site
   safety.
2. For an envelope root, every `ExecutionModel` constant that
   `mirEnvelopeModel` can select must demand call-site safety on some program:
   if `hasUnsafeCall` reduces to `false` on an opaque program, the model must
   be listed in `noUnsafeCallModels`. A model added to `mirEnvelopeModel`
   therefore cannot disable call-site safety without an edit to that list.

Both checks reject only what they find. They pass when the declarations they
inspect are absent from `env`, as in reduced models that define a canonical
root without these declarations. Profile v1 roots need neither check because
`callsAdmitted` rejects calls to `unsafe fn` callees. -/
def verifyCallSafetyWiring (env : Environment) (canonicalRoot : Name)
    (inScope : Name → Bool := fun _ => true) : IO Unit := do
  if canonicalRoot == `Trusted.MirSemantics.CrateTheoremV2 ||
      canonicalRoot == `Trusted.MirSemantics.UnitTheoremV2 then
    if let some decl ← findRefOutsideBarrier? env inScope canonicalRoot
        `Trusted.MirSemantics.BodyVerifiedWithCallSafetyV2
        `Trusted.MirSemantics.BodyVerifiedV2 then
      fail (s!"call-site safety guard: {decl} references " ++
        "Trusted.MirSemantics.BodyVerifiedV2 outside " ++
        "Trusted.MirSemantics.BodyVerifiedWithCallSafetyV2")
  if canonicalRootInfo? canonicalRoot matches some (_, true) then
    let selector := `Trusted.Framework.mirEnvelopeModel
    let some selVal := (findInScope? env inScope selector).bind (·.value? true)
      | return
    let progFVar : FVarId := { name := `_anneal_call_safety_prog }
    for m in selVal.getUsedConstants do
      let some mCi := findInScope? env inScope m | continue
      let ty := peelMData mCi.type
      unless ty.getAppFn.constName? == some `Trusted.Framework.ExecutionModel &&
          ty.getAppNumArgs == 6 && mCi.levelParams.isEmpty do
        continue
      let tyArgs := ty.getAppArgs
      let lctx := ({} : LocalContext)
        |>.mkLocalDecl progFVar `p tyArgs[0]! .default .default
      let hasUnsafeCall := mkApp
        (mkAppN (mkConst `Trusted.Framework.ExecutionModel.hasUnsafeCall)
          (tyArgs.push (mkConst m)))
        (.fvar progFVar)
      if extractBoolLit? env lctx hasUnsafeCall == some false &&
          !noUnsafeCallModels.contains m then
        fail (s!"call-site safety guard: ExecutionModel {m} answers " ++
          "hasUnsafeCall with constant false but is not listed in " ++
          "noUnsafeCallModels")

/-- Return `true` when peeling leading `.forallE` binders (instantiating each
binder into a fresh `LocalContext` free variable before `kernelWhnfSafe`) from
`ty` produces an application of a typeclass in `classNames`. -/
private def isClassTargetType (env : Environment) (classNames : NameSet)
    (lctx : LocalContext) (nextIdx : Nat) (ty : Expr)
    (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let r := kernelWhnfSafe env lctx (peelMData ty)
    match r with
    | .forallE n d b bi =>
      let fv : FVarId := { name := Name.num `_anneal_class_target_v nextIdx }
      let lctx' := lctx.mkLocalDecl fv n d bi
      isClassTargetType env classNames lctx' (nextIdx + 1)
        (b.instantiate1 (.fvar fv)) fuel
    | _ =>
      match r.getAppFn.constName? with
      | some c => classNames.contains c
      | none => false

/-- Return `true` when `n` has a strict ancestor prefix in `prefixes`. -/
private def hasStrictPrefixIn (prefixes : NameSet) : Name → Bool
  | .str p _ | .num p _ =>
    if prefixes.contains p then true else hasStrictPrefixIn prefixes p
  | .anonymous => false

/-- Extract canonical sorted `SpecUserDecl` entries (`module`, `name`, `kind`)
across `specMods` by resolving `"spec-preflight"` AST declarations,
`Meta.instanceExtension` entries, anonymous `local instance`s (both Type- and
Prop-valued), and AST-recorded `where`/`let rec` helpers inside anonymous
instances against `checkedEnv`. -/
def extractSpecUserDecls (env originEnv : Environment)
    (arts : NameMap ImportArtifacts) (allMatchers : NameSet)
    (specMods : NameSet) (expectedIsMod : Std.HashMap Name Bool)
    (specAllConsts : List Name) (preflightDecls : Array Json)
    (inScope : Name → Bool := fun _ => true) :
    IO (Array Json) := do
  let specConstSet : NameSet := .ofList specAllConsts
  let mut privMap : Std.HashMap (Name × Name) (Array Name) := {}
  for n in specAllConsts do
    if isPrivateName n then
      let modN ← origin originEnv n
      let key := (modN, privateToUserName n)
      privMap := privMap.insert key ((privMap.getD key #[]).push n)
  let mut instNames : NameSet := {}
  let mut classNames : NameSet := {}
  let mut projFns : NameSet := {}
  let mut auxRecs : NameSet := {}
  let mut noConfusions : NameSet := {}
  for data in originEnv.header.moduleData do
    for ce in (partExtEntries Lean.classExtension data) do
      classNames := classNames.insert ce.name
  for m in specMods do
    let (olean, _) ← readImportedModuleParts arts m
    for (data, _) in olean do
      for ce in (partExtEntries Lean.classExtension data) do
        classNames := classNames.insert ce.name
      for (pn, _) in
          (partExtEntries Lean.projectionFnInfoExt.toPersistentEnvExtension
            data) do
        projFns := projFns.insert pn
      for (pn, _) in
          (partExtEntries Lean.auxParentProjInfoExt.toPersistentEnvExtension
            data) do
        projFns := projFns.insert pn
      for rn in (partExtEntries Lean.auxRecExt data) do
        auxRecs := auxRecs.insert rn
      for (nn, _) in
          (partExtEntries Lean.noConfusionExt.toPersistentEnvExtension
            data) do
        noConfusions := noConfusions.insert nn
      for sc in (partExtEntries Meta.instanceExtension.ext data) do
        match sc with
        | .global e | .scoped _ e =>
          if let some gn := e.globalName? then
            instNames := instNames.insert gn
  let validSpecDeclKinds : Array String := #[
    "def", "abbrev", "theorem", "structure", "inductive",
    "classInductive", "instance"
  ]
  let mut rowsMap : Std.HashMap (String × String) String := {}
  let mut namedDecls : NameSet := {}
  let mut anonHelperSpecs : Array (Name × Name × Name × Bool) := #[]
  for item in preflightDecls do
    let modStr ← field (α := String) item "module"
    let nameStr ← field (α := String) item "name"
    let rawKind ← field (α := String) item "kind"
    let isPriv ← field (α := Bool) item "isPrivate"
    let isOptional ← match item.getObjVal? "isOptional" with
      | .ok val => IO.ofExcept (fromJson? (α := Bool) val)
      | .error _ => pure false
    let isAnonInstHelper ← match item.getObjVal? "isAnonInstHelper" with
      | .ok val => IO.ofExcept (fromJson? (α := Bool) val)
      | .error _ => pure false
    unless validSpecDeclKinds.contains rawKind do
      fail s!"unknown specification declaration kind {rawKind}"
    let modN := modStr.toName
    let some userN := decodeCanonName? nameStr
      | fail s!"invalid encoded specification declaration name {nameStr}"
    if userN.isAnonymous then
      fail s!"invalid encoded specification declaration name {nameStr}"
    if isOptional && rawKind != "def" then
      fail s!"optional specification declaration {userN} must have kind def"
    if isAnonInstHelper then
      if rawKind != "def" then
        fail s!"anonymous instance helper {userN} must have kind def"
      let nsStr ← field (α := String) item "anonInstNs"
      let nsN ←
        match decodeCanonName? nsStr with
        | some ns => pure ns
        | none =>
          fail s!"invalid encoded anonymous instance namespace {nsStr}"
      if specMods.contains modN then
        anonHelperSpecs :=
          anonHelperSpecs.push (modN, nsN, userN, isOptional)
      continue
    if specMods.contains modN then
      let cands ←
        if isPriv then
          let cs := privMap.getD (modN, userN) #[]
          if cs.isEmpty then
            if isOptional then pure #[]
            else
              fail (s!"missing private specification declaration {userN} " ++
                s!"in {modN}")
          else
            pure cs
        else do
          let isPubHere ←
            if specConstSet.contains userN then
              pure ((← origin originEnv userN) == modN)
            else
              pure false
          if isPubHere then
            pure #[userN]
          else if expectedIsMod.getD modN false then
            let cs := privMap.getD (modN, userN) #[]
            if cs.isEmpty then
              if isOptional then pure #[]
              else fail s!"missing specification declaration {userN} in {modN}"
            else
              pure cs
          else if isOptional then
            pure #[]
          else
            fail s!"missing specification declaration {userN} in {modN}"
      for resolved in cands do
        unless (findInScope? env inScope resolved).isSome do
          fail s!"unreplayed specification declaration {resolved}"
        namedDecls := namedDecls.insert resolved
        let kindStr :=
          if instNames.contains resolved &&
              (rawKind == "def" || rawKind == "abbrev") then
            "instance"
          else
            rawKind
        rowsMap := rowsMap.insert (modStr, resolved.toString) kindStr
  let mut anonInstNames : NameSet := {}
  let mut anonInstList : Array (Name × Name) := #[]
  for gn in instNames do
    if !gn.hasMacroScopes && specConstSet.contains gn then
      let isSizeOfInst := match stripRootAndPrivatePrefixes gn with
        | .str _ "_sizeOf_inst" => true
        | _ => false
      if !isSizeOfInst && !projFns.contains gn &&
          (findInScope? env inScope gn).isSome then
        let modN ← origin originEnv gn
        if specMods.contains modN then
          let key := (modN.toString, gn.toString)
          if !rowsMap.contains key then
            rowsMap := rowsMap.insert key "instance"
            anonInstNames := anonInstNames.insert gn
            anonInstList := anonInstList.push (modN, gn)
  -- Capture anonymous `local instance` declarations (which Lean omits from
  -- `.olean` `Meta.instanceExtension.ext`, and elaborates as `.defnInfo` for
  -- `Type` classes or `.thmInfo` for `Prop` classes). `mkInstanceName` always
  -- prefixes the leaf component with `"inst"`, which excludes `_proof_N`,
  -- `_aux_N`, and other compiler-generated auxiliary lemmas whose types happen
  -- to target a class.
  let sortedSpecConsts := specAllConsts.toArray.qsort fun a b =>
    a.getNumParts < b.getNumParts ||
      (a.getNumParts == b.getNumParts && a.toString < b.toString)
  for n in sortedSpecConsts do
    if !n.hasMacroScopes && !namedDecls.contains n &&
        !anonInstNames.contains n && !hasStrictPrefixIn anonInstNames n &&
        !projFns.contains n && !auxRecs.contains n &&
        !noConfusions.contains n && !allMatchers.contains n then
      let isInstLeaf := match stripRootAndPrivatePrefixes n with
        | .str _ seg => seg.startsWith "inst"
        | _ => false
      if isInstLeaf then
        let targetTy? : Option Expr := match findInScope? env inScope n with
          | some (.defnInfo dv) => some dv.type
          | some (.thmInfo tv) => some tv.type
          | _ => none
        if let some ty := targetTy? then
          if isClassTargetType env classNames {} 0 ty then
            let modN ← origin originEnv n
            if specMods.contains modN then
              let key := (modN.toString, n.toString)
              if !rowsMap.contains key then
                rowsMap := rowsMap.insert key "instance"
                anonInstNames := anonInstNames.insert n
                anonInstList := anonInstList.push (modN, n)
  -- Resolve AST-recorded `where`/`let rec` helpers inside anonymous instances
  -- (avoiding compiler-generated `_proof_N`/`_aux_N` lemmas and `deriving`
  -- auxiliary functions such as `.beq`/`.decEq`/`.repr`/`.ord`/`.hash`).
  for (modN, nsN, relSuffix, isOptional) in anonHelperSpecs do
    let mut foundAny := false
    for (instMod, instN) in anonInstList do
      if instMod == modN then
        let userInst := stripRootAndPrivatePrefixes instN
        if userInst.getPrefix == nsN then
          let directCand := instN ++ relSuffix
          let privCands := privMap.getD (modN, userInst ++ relSuffix) #[]
          let cands :=
            if privCands.contains directCand then privCands
            else #[directCand] ++ privCands
          for cand in cands do
            if specConstSet.contains cand then
              if (← origin originEnv cand) == modN then
                if let some ci := findInScope? env inScope cand then
                  let kindOpt? : Option String := match ci with
                    | .defnInfo _ => some "def"
                    | .thmInfo _ => some "theorem"
                    | _ => none
                  if let some kindStr := kindOpt? then
                    let key := (modN.toString, cand.toString)
                    if !rowsMap.contains key then
                      rowsMap := rowsMap.insert key kindStr
                    foundAny := true
    if !foundAny && !isOptional then
      fail s!"missing anonymous instance helper {relSuffix} in {modN}"
  let mut rows : Array (String × String × String) := #[]
  for ((modStr, nameStr), kindStr) in rowsMap do
    rows := rows.push (modStr, nameStr, kindStr)
  let sorted := rows.qsort fun (m1, n1, _) (m2, n2, _) =>
    m1 < m2 || (m1 == m2 && n1 < n2)
  return sorted.map fun (modStr, nameStr, kindStr) =>
    Json.mkObj [
      ("module", Json.str modStr),
      ("name", Json.str nameStr),
      ("kind", Json.str kindStr)
    ]

/-- Unfold non-`Trusted.*` constant heads when extracting canonical `law_heads`
without reducing `Trusted.*` obligations or logical connectives. -/
partial def unfoldNonTrustedHead (env : Environment) (e : Expr)
    (fuel : Nat := 32) : Expr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    match e with
    | .mdata _ b => unfoldNonTrustedHead env b fuel
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .const n lvls =>
        let stop := n.getRoot == `Trusted ||
          [``False, ``True, ``And, ``Or, ``Not, ``Eq, ``Iff].contains n
        if stop then e
        else
          match env.checked.get.find? n with
          | some ci =>
            if ci.levelParams.length == lvls.length then
              match ci.value? true with
              | some v =>
                let hd := (v.instantiateLevelParams ci.levelParams lvls)
                let applied := mkAppN hd args
                unfoldNonTrustedHead env applied fuel
              | none => e
            else
              e
          | none => e
      | .lam .. =>
        let reduced := e.headBeta
        if reduced == e then e else unfoldNonTrustedHead env reduced fuel
      | _ => e

private def extractListElems (env : Environment) (listExpr : Expr)
    (label : String) (maxElems : Nat := 4096) : IO (Array Expr) := do
  let mut cur := listExpr
  let mut out : Array Expr := #[]
  for _ in [0:maxElems] do
    cur := kernelWhnfSafe env {} cur
    let fn := cur.getAppFn
    let args := cur.getAppArgs
    if fn.constName? == some ``List.nil && args.size == 1 then
      return out
    else if fn.constName? == some ``List.cons && args.size == 3 then
      out := out.push args[1]!
      cur := args[2]!
    else
      fail s!"non-literal list in {label}: {fn}"
  let rem := kernelWhnfSafe env {} cur
  if rem.getAppFn.constName? != some ``List.nil then
    fail s!"list exceeds {maxElems} elements in {label}"
  return out

private def reqSpecString (env : Environment) (label : String)
    (e : Expr) : IO String := do
  match extractStringLit? env {} e with
  | some s => return s
  | none => fail s!"non-literal String in {label}"

private def reqSpecBool (env : Environment) (label : String)
    (e : Expr) : IO Bool := do
  match extractBoolLit? env {} e with
  | some b => return b
  | none => fail s!"non-literal Bool in {label}"

private def decodeClaimShapeTag (env : Environment) (e : Expr) : IO String := do
  let r := kernelWhnfSafe env {} e
  let fn := r.getAppFn
  let args := r.getAppArgs
  unless args.isEmpty do
    fail s!"unexpected ClaimShape arguments in {fn}"
  match fn.constName? with
  | some `Trusted.Framework.ClaimShape.existsWitness => pure "existsWitness"
  | some `Trusted.Framework.ClaimShape.forallSafety => pure "forallSafety"
  | some `Trusted.Framework.ClaimShape.generalHyper => pure "generalHyper"
  | some `Trusted.Framework.ClaimShape.subsetHyper => pure "subsetHyper"
  | some `Trusted.Framework.ClaimShape.termination => pure "termination"
  | _ => fail s!"unexpected ClaimShape constructor: {fn}"

private def decodeDisclosedGapTag (env : Environment) (e : Expr) :
    IO String := do
  let r := kernelWhnfSafe env {} e
  let fn := r.getAppFn
  let args := r.getAppArgs
  match fn.constName?, args.size with
  | some `Trusted.Framework.DisclosedGap.selectedUnitScope, 0 =>
    pure "selectedUnitScope"
  | some `Trusted.Framework.DisclosedGap.rawLegacySpec, 0 =>
    pure "rawLegacySpec"
  | some `Trusted.Framework.DisclosedGap.unbridgedSemantics, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"unbridgedSemantics({msg})"
  | some `Trusted.Framework.DisclosedGap.callerRawPtrAliasing, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"callerRawPtrAliasing({msg})"
  | some `Trusted.Framework.DisclosedGap.callerMemoryThreadIsolation, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"callerMemoryThreadIsolation({msg})"
  | some `Trusted.Framework.DisclosedGap.configuredReferenceScope, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"configuredReferenceScope({msg})"
  | some `Trusted.Framework.DisclosedGap.assumedExternalCallee, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"assumedExternalCallee({msg})"
  | some `Trusted.Framework.DisclosedGap.waivedInhabitation, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"waivedInhabitation({msg})"
  | some `Trusted.Framework.DisclosedGap.unverifiedDownstream, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"unverifiedDownstream({msg})"
  | some `Trusted.Framework.DisclosedGap.targetProfileScope, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"targetProfileScope({msg})"
  | some `Trusted.Framework.DisclosedGap.panicRuntimeAbstraction, 1 =>
    let msg ← reqSpecString env "DisclosedGap" args[0]!
    return s!"panicRuntimeAbstraction({msg})"
  | _, _ => fail s!"unexpected DisclosedGap constructor: {fn}"

/-- Extract structured [`SpecEnvelopeSummary`] JSON for a `MirEnvelopeSpec`
declaration in `env`. -/
def extractSpecEnvelopeSummary (env : Environment) (specName : Name)
    (inScope : Name → Bool := fun _ => true) :
    IO Json := do
  let some specInfo := findInScope? env inScope specName
    | fail s!"missing specification {specName}"
  let isEnvSpec := inScope `Trusted.Framework.MirEnvelopeSpec &&
    match Kernel.isDefEq env {} specInfo.type
      (mkConst `Trusted.Framework.MirEnvelopeSpec) with
    | .ok b => b
    | .error _ => false
  unless isEnvSpec do
    fail ("envelope root expects Trusted.Framework.MirEnvelopeSpec " ++
      s!"for {specName}")
  let specConst := mkConst specName
  let extractFieldList (projName : Name) (label : String) : IO (Array Expr) := do
    unless inScope projName do
      fail s!"non-literal list in {label}: {projName}"
    extractListElems env (mkApp (mkConst projName) specConst) label
  let entryExprs ←
    extractFieldList `Trusted.Framework.MirEnvelopeSpec.entries
      "MirEnvelopeSpec.entries"
  let mut entriesJson : Array Json := #[]
  for entryExpr in entryExprs do
    let identity ← reqSpecString env "MirVerifiedEntry.identity"
      (.proj `Trusted.Framework.VerifiedEntry 0 entryExpr)
    let sigExpr := .proj `Trusted.Framework.VerifiedEntry 1 entryExpr
    let isUnsafe ← reqSpecBool env "MirSignature.isUnsafe"
      (.proj `Trusted.Framework.MirSignature 0 sigExpr)
    let contractExpr :=
      .proj `Trusted.Framework.VerifiedEntry 2 entryExpr
    let effExpr :=
      .proj `Trusted.Framework.FnContract 5 contractExpr
    let terminates ← reqSpecBool env "EffectMask.terminates"
      (.proj `Trusted.Framework.EffectMask 0 effExpr)
    let noUnwind ← reqSpecBool env "EffectMask.noUnwind"
      (.proj `Trusted.Framework.EffectMask 1 effExpr)
    let noAbort ← reqSpecBool env "EffectMask.noAbort"
      (.proj `Trusted.Framework.EffectMask 2 effExpr)
    let reqInhab ← reqSpecBool env "MirVerifiedEntry.requireInhabited"
      (.proj `Trusted.Framework.VerifiedEntry 3 entryExpr)
    entriesJson := entriesJson.push <| Json.mkObj [
      ("identity", Json.str identity),
      ("is_unsafe", Json.bool isUnsafe),
      ("terminates", Json.bool terminates),
      ("no_unwind", Json.bool noUnwind),
      ("no_abort", Json.bool noAbort),
      ("require_inhabited", Json.bool reqInhab)
    ]
  let stubExprs ←
    extractFieldList `Trusted.Framework.MirEnvelopeSpec.stubs
      "MirEnvelopeSpec.stubs"
  let mut stubsJson : Array Json := #[]
  for stubExpr in stubExprs do
    let identity ← reqSpecString env "MirAssumedStub.identity"
      (.proj `Trusted.Framework.AssumedStub 0 stubExpr)
    stubsJson := stubsJson.push (Json.str identity)
  let refExprs ←
    extractFieldList `Trusted.Framework.MirEnvelopeSpec.refutations
      "MirEnvelopeSpec.refutations"
  let mut refsJson : Array Json := #[]
  for refExpr in refExprs do
    let identity ← reqSpecString env "MirRefutationEntry.identity"
      (.proj `Trusted.Framework.RefutationEntry 0 refExpr)
    refsJson := refsJson.push (Json.str identity)
  let shapeExprs ←
    extractFieldList `Trusted.Framework.MirEnvelopeSpec.claimShapes
      "MirEnvelopeSpec.claimShapes"
  let shapesJson ← shapeExprs.mapM fun e =>
    return Json.str (← decodeClaimShapeTag env e)
  let gapExprs ←
    extractFieldList `Trusted.Framework.MirEnvelopeSpec.gaps
      "MirEnvelopeSpec.gaps"
  let gapsJson ← gapExprs.mapM fun e =>
    return Json.str (← decodeDisclosedGapTag env e)
  let lawExprs ←
    extractFieldList `Trusted.Framework.MirEnvelopeSpec.laws
      "MirEnvelopeSpec.laws"
  let mut lawHeadsJson : Array Json := #[]
  for lawExpr in lawExprs do
    let norm := unfoldNonTrustedHead env lawExpr
    let headStr := match norm.getAppFn.constName? with
      | some hn => hn.toString
      | none => "<non_const>"
    let constArgs := norm.getAppArgs.filterMap (·.constName?)
    let targetStr := match constArgs.back? with
      | some tn => tn.toString
      | none => ""
    lawHeadsJson := lawHeadsJson.push <| Json.mkObj [
      ("head", Json.str headStr),
      ("target_const", Json.str targetStr)
    ]
  let hasStepBounds :=
    if !inScope `Trusted.Framework.MirEnvelopeSpec.stepBounds then
      true
    else
      let pFVar : FVarId := { name := `_anneal_envelope_prog }
      let lctxProg := ({} : LocalContext)
        |>.mkLocalDecl pFVar `p (mkConst `Trusted.MirAst.Program) .default .default
      let sbApplied := kernelWhnfSafe env lctxProg <|
        mkApp (mkApp (mkConst `Trusted.Framework.MirEnvelopeSpec.stepBounds)
          specConst) (.fvar pFVar)
      !(sbApplied.getAppFn.constName? == some ``List.nil &&
        sbApplied.getAppArgs.size == 1)
  return Json.mkObj [
    ("entries", .arr entriesJson),
    ("stubs", .arr stubsJson),
    ("refutations", .arr refsJson),
    ("claim_shapes", .arr shapesJson),
    ("gaps", .arr gapsJson),
    ("law_heads", .arr lawHeadsJson),
    ("has_step_bounds", Json.bool hasStepBounds)
  ]

/-- Locate the 0-based structure field index of `fieldName` on a constructor
type `ty` with `numParams` leading inductive parameters. -/
def findCtorFieldIdx? (fieldName : Name) (numParams : Nat) :
    Nat → Expr → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, ty, idx =>
    match peelMData ty with
    | .forallE n _ b _ =>
      if idx >= numParams && n == fieldName then
        some (idx - numParams)
      else
        findCtorFieldIdx? fieldName numParams fuel b (idx + 1)
    | _ => none

/-- Extract authenticated `"mirProfileVersion"`, `"specificationUserDecls"`, and
`"specificationEnvelope"` JSON fields for structured envelope roots. -/
def extractTargetAuditEnvelopeFields (j : Json)
    (checkedEnv env : Environment) (arts : NameMap ImportArtifacts)
    (allMatchers specMods : NameSet) (expectedIsMod : Std.HashMap Name Bool)
    (specAllConsts : List Name)
    (subjectName specName : Name)
    (inScope : Name → Bool := fun _ => true) : IO (List (String × Json)) := do
  let preflightDecls ← match j.getObjVal? "specPreflightDecls" with
    | .ok val => IO.ofExcept (fromJson? (α := Array Json) val)
    | .error _ =>
      fail "missing specPreflightDecls in target-audit request"
  let userDecls ← extractSpecUserDecls checkedEnv env arts allMatchers specMods
    expectedIsMod specAllConsts preflightDecls inScope
  let envSummary ← extractSpecEnvelopeSummary checkedEnv specName inScope
  let profileExpr? : Option Expr :=
    match findInScope? checkedEnv inScope `Trusted.MirAst.Program.mk with
    | some (.ctorInfo cv) =>
      (findCtorFieldIdx? `mirProfileVersion cv.numParams 64 cv.type 0).bind
        fun idx =>
          let pExpr :=
            Expr.proj `Trusted.MirAst.Program idx (mkConst subjectName)
          if (Kernel.check checkedEnv {} pExpr).isOk then some pExpr else none
    | _ => none
  let subjectMirProfile ←
    match profileExpr?.bind (extractNatLit? checkedEnv {}) with
    | some v =>
      if v == 1 || v == 2 || v == 3 then pure v
      else fail s!"unsupported captured Program.mirProfileVersion {v}"
    | none =>
      fail "unable to extract concrete Program.mirProfileVersion"
  return [
    ("mirProfileVersion", toJson subjectMirProfile),
    ("specificationUserDecls", .arr userDecls),
    ("specificationEnvelope", envSummary)
  ]

end TrustedBoundary
