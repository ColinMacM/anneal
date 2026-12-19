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
import TrustedBoundary.SpecLint

/-!
# `TrustedBoundary.TargetAudit`

Phase 4 target obligation replay, `target-audit`, and `target-session`
orchestration for `TrustedBoundary`.
-/

open Lean

namespace TrustedBoundary

/-- Replay `replayMap` and `alternateProofs` for one obligation.

When `useSessionCache` is `false`, replays all of `replayMap` onto a fresh
foundation base (incumbent `"target-audit"` path). When `useSessionCache` is
`true`, partitions `replayMap` into a downward-closed prefix batch
(`isPrefixModule`) and a per-obligation suffix batch, checks cached prefix
shapes with `sameStrictConstantShape` (isolating on mismatch), extends
`PrefixEnv` monotonically with uncached prefix constants, isolates
suffix-vs-prefix homonyms, and replays suffix constants onto a fresh
per-obligation branch of `prefixKenv` (never accumulating suffix constants into
`PrefixEnv`). -/
private def replayTargetObligation (sess : SessionState) (j : Json)
    (useSessionCache : Bool)
    (replayMap : Std.HashMap Name ConstantInfo)
    (replayOrigin : Std.HashMap Name (Name × TargetOrigin))
    (replayEdges : Std.HashMap Name NameSet)
    (alternateProofs : Array ConstantInfo) :
    IO (Sum String (Kernel.Environment × Kernel.Environment × SessionState)) := do
  if !useSessionCache then
    let baseKenv ← match sess.prefixEnv? with
      | some p => pure p.baseKenv
      | none => pure (← importEnv j sess.foundation).toKernelEnv
    let replayed ← replayOntoBase (Environment.ofKernelEnv baseKenv) replayMap
      alternateProofs "kernel replay rejected target dependency"
    return .inr (baseKenv, replayed, sess)
  let penv ← match sess.prefixEnv? with
    | some p => pure p
    | none =>
      let base ← importEnv j sess.foundation
      pure (PrefixEnv.ofBase base)
  let mut suffixSet : NameSet := {}
  let mut revDeps : Std.HashMap Name (Array Name) := {}
  let mut worklist : List Name := []
  for (n, _) in replayMap do
    let (origMod, role) := replayOrigin.getD n (.anonymous, .source .proof)
    if !isPrefixModule role origMod then
      suffixSet := suffixSet.insert n
      worklist := n :: worklist
    for dep in replayEdges.getD n {} do
      if replayMap.contains dep then
        revDeps := revDeps.insert dep ((revDeps.getD dep #[]).push n)
  while !worklist.isEmpty do
    let cur :: rest := worklist | break
    worklist := rest
    for parent in revDeps.getD cur #[] do
      if !suffixSet.contains parent then
        suffixSet := suffixSet.insert parent
        worklist := parent :: worklist
  let mut uncachedPrefixMap : Std.HashMap Name ConstantInfo := {}
  let mut suffixMap : Std.HashMap Name ConstantInfo := {}
  let mut newImplicitRecs : Array (Name × ConstantInfo) := #[]
  let mut cachedPrefixChecks : Array ConstantInfo := #[]
  for (n, ci) in replayMap do
    if suffixSet.contains n then
      if (penv.baseKenv.find? n).isNone && (penv.kenv.find? n).isSome then
        return .inl
          s!"suffix declaration {n} collides with cached session prefix"
      suffixMap := suffixMap.insert n ci
    else
      match penv.shapes.get? n with
      | some cachedCi =>
        unless sameStrictConstantShape cachedCi ci do
          return .inl s!"prefix constant shape mismatch for {n}"
        cachedPrefixChecks := cachedPrefixChecks.push ci
      | none =>
        match penv.kenv.find? n with
        | some kenvCi =>
          if ci matches .recInfo _ && (penv.baseKenv.find? n).isNone &&
              sameStrictConstantShape kenvCi ci then
            newImplicitRecs := newImplicitRecs.push (n, kenvCi)
            cachedPrefixChecks := cachedPrefixChecks.push ci
          else
            return .inl
              s!"prefix constant conflict in session environment for {n}"
        | none =>
          uncachedPrefixMap := uncachedPrefixMap.insert n ci
  unless cachedPrefixChecks.isEmpty do
    validateConstantsCachedMetadata cachedPrefixChecks
  let nextPrefixKenv ←
    if uncachedPrefixMap.isEmpty then
      pure penv.kenv
    else
      replayKernelEnv penv.kenv uncachedPrefixMap
        "kernel replay rejected target dependency"
  let mut nextShapes := penv.shapes
  for (n, ci) in uncachedPrefixMap do
    nextShapes := nextShapes.insert n ci
  for (n, ci) in newImplicitRecs do
    nextShapes := nextShapes.insert n ci
  let nextPenv : PrefixEnv :=
    { penv with kenv := nextPrefixKenv, shapes := nextShapes }
  let obligationKenv ←
    if suffixMap.isEmpty then
      pure nextPrefixKenv
    else
      replayKernelEnv nextPrefixKenv suffixMap
        "kernel replay rejected target dependency"
  checkAlternateProofs obligationKenv alternateProofs
  return .inr (penv.baseKenv, obligationKenv,
    { sess with prefixEnv? := some nextPenv })

/-- Execute Phase 4 target verification for one obligation against `sess`.

Target auditing never opens or maps any untrusted authored `Proof` `.olean` in
the verdict-producing process: only trusted/preflighted non-proof modules
(`foundation`, `libraries`, `model`, `capture`, `specification`, `expected`)
are imported via `importEnv` (`loadExts := false`) in canonical sorted target
order (`foundation ++ libraries ++ sorted non-proof targets`, matching the
sorted `BTreeMap` order `cargo-anneal` sends to standalone `SpecPreflight`
`"target-consts"` so shared realized theorems receive the same owning module
regardless of request order), while every `Proof` module is reconstructed fresh
from the pure structural JSON stream emitted by the isolated `"target-export"`
process. Every reached declaration then undergoes raw-`UInt64` cached-metadata
validation and fresh kernel replay onto `foundation-lock.json` (or onto the
session's verified monotone `PrefixEnv` when `useSessionCache := true`).

When the request sets `"includeTargetConsts": true`, the obligation report also
emits `"targetConsts"` (with the exact entry shape and validation checks of
`SpecPreflight.collectTargetConsts` from the already-loaded non-proof
environment and compiler-override maps) alongside `"canonicalClosures"`
(canonical `encodeCanonName`-encoded closures and sorry declarations), allowing
pinned comparator runs to reuse that inventory without spawning a second
`SpecPreflight` process. -/
private def validFamilySlug (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    let alpha := fun x : Char =>
      ('a' ≤ x && x ≤ 'z') || ('A' ≤ x && x ≤ 'Z') || x == '_'
    alpha c && cs.all (fun x => alpha x || ('0' ≤ x && x ≤ '9'))

private def familyBodyName (slug : String) : Name :=
  .str `CapturedFamilies ("bodyOf_" ++ slug)

private def familyHypName (slug : String) : Name :=
  .str `CapturedFamilies ("hyp_" ++ slug)

private def familyLeaf (slug : String) : Expr :=
  mkApp3 (mkConst `Anneal.Generics.WitnessedUniversalClaim)
    (mkConst (familyBodyName slug))
    (mkConst `Anneal.Generics.defaultSafetySpec)
    (mkConst (familyHypName slug))

private partial def balancedFamilyClaim
    (claims : Array String) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then
    familyLeaf claims[lo]!
  else
    let mid := lo + (hi - lo) / 2
    mkApp2 (mkConst `And)
      (balancedFamilyClaim claims lo mid)
      (balancedFamilyClaim claims mid hi)

private def isGenericsModelModule (m : Name) : Bool :=
  m == `Trusted.MirSemantics.Generics.ClaimShape ||
  m == `Trusted.MirSemantics.Generics.SymTy ||
  m == `Trusted.MirSemantics.Generics.ConstSkel

private def isFamilyCaptureModule (m : Name) : Bool :=
  if m == `Families then true
  else
    match m with
    | .str pre component =>
      pre == `Families && component.startsWith "Shard_" &&
        let digits := (component.drop 6).toString
        digits.length ≥ 3 && digits.toList.all Char.isDigit &&
          (digits.length == 3 || !digits.startsWith "0")
    | _ => false

def targetAuditObligation (sess : SessionState) (j : Json)
    (useSessionCache : Bool := false)
    (defaultAxioms? : Option (Array (String × String)) := none) :
    IO (ObligationOutcome × SessionState) := do
  let foundation := sess.foundation
  let target ← field (α := Json) j "target"
  let libraries ← names j "libraries"
  for lib in libraries do
    if isForbiddenTransitiveLibrary lib then
      fail s!"disallowed transitive sysroot import {lib} in target"
  let modules ← field (α := Array Json) target "modules"
  let allowSorryInProof ← match target.getObjVal? "allowSorryInProof" with
    | .error _ => pure false
    | .ok val => IO.ofExcept (fromJson? (α := Bool) val)
  let familyClaims ← match target.getObjVal? "familyClaims" with
    | .error _ => pure (#[] : Array String)
    | .ok val => IO.ofExcept (fromJson? (α := Array String) val)
  let mut previousFamily : Option String := none
  for slug in familyClaims do
    unless validFamilySlug slug do
      fail s!"invalid family slug {slug}"
    if let some prev := previousFamily then
      unless prev < slug do
        fail "familyClaims must be strictly sorted and unique"
    previousFamily := some slug
  let includeTargetConsts ← match j.getObjVal? "includeTargetConsts" with
    | .error _ => pure false
    | .ok val => IO.ofExcept (fromJson? (α := Bool) val)
  let proofExportPath ← field (α := String) j "proofExportPath"
  let proofExportRaw ← IO.ofExcept <| Json.parse (← IO.FS.readFile proofExportPath)
  let proofExport ← decodeProofExport proofExportRaw
  let arts ← artifacts j
  let mut roles : Std.HashMap Name TargetOrigin := {}
  for m in foundation do roles := roles.insert m .foundation
  for m in libraries do
    roles ← insertRole roles m .library "overlapping target module"
  let mut nonProofTargets : Array Name := #[]
  let mut expectedProofMods : NameSet := {}
  let mut expectedIsMod : Std.HashMap Name Bool := {}
  for item in modules do
    let m := (← field (α := String) item "module").toName
    let rawRole ← field (α := String) item "role"
    let some role := TargetRole.parse? rawRole
      | fail s!"unknown target role {rawRole}"
    if m.getRoot == `Families then
      unless !familyClaims.isEmpty && role == .capture &&
          isFamilyCaptureModule m do
        fail s!"invalid family capture module {m}"
    if m.getRoot == `CapturedFamilies then
      fail s!"reserved target module {m}"
    let expectedIsModule ← field (α := Bool) item "isModule"
    let admission ← match item.getObjVal? "admission" with
      | .error _ => pure ModuleAdmission.replayed
      | .ok val =>
        let rawAdm ← IO.ofExcept (fromJson? (α := String) val)
        match ModuleAdmission.parse? rawAdm with
        | some a => pure a
        | none => fail s!"unknown target admission {rawAdm}"
    if admission == .sealed then
      fail s!"sealed module admission is not supported for {m}"
    roles ← insertRole roles m (.source role) "overlapping target module"
    expectedIsMod := expectedIsMod.insert m expectedIsModule
    if role == .proof then
      -- Authored `Proof` `.olean`s must never be supplied to or mapped by the
      -- verdict-producing `"target-audit"` process.
      if (arts.find? m).isSome then
        throw <| IO.userError
          s!"proof module artifact {m} must not be passed to target-audit"
      expectedProofMods := expectedProofMods.insert m
    else
      -- Reject mismatched companion `.olean*` headers, invalid base-address
      -- chains, `.ir` parts, and `isModule` policy violations before
      -- `importEnv` mmaps `.olean.server` / `.olean.private`.
      let some art := arts.find? m
        | fail s!"missing target artifacts for {m}"
      validateTargetArtifactPreImport m art expectedIsModule
      nonProofTargets := nonProofTargets.push m
  unless familyClaims.isEmpty do
    unless roles.get? `Families == some (.source .capture) do
      fail "missing Families capture module"
  -- Match the sorted `BTreeMap` target order `cargo-anneal` passes to
  -- standalone `SpecPreflight` `"target-consts"`
  -- (`foundation ++ libraries ++ sorted targets`) so realized-theorem ownership
  -- (`getModuleIdxFor?`) is identical across embedded and standalone
  -- `"target-consts"`.
  let nonProofRoots :=
    foundation ++ libraries ++ nonProofTargets.qsort (·.toString < ·.toString)
  -- Enforce role-graph separation against the admitted DAG before calling
  -- `importEnv` on `nonProofRoots` so a non-`Proof` module importing a
  -- `Proof` module fails closed with a policy violation rather than a missing
  -- module lookup error (and without relying on `"target-export"`).
  let expectedGraph ← field (α := Json) j "graph"
  let .obj graphObj := expectedGraph
    | throw <| IO.userError "malformed admitted graph in target-audit request"
  for (modStr, edgesJson) in graphObj.toList do
    let modName := modStr.toName
    if let some (.source srcRole) := roles.get? modName then
      if srcRole != .proof then
        let edges ← IO.ofExcept (fromJson? (α := Array Import) edgesJson)
        for imp in edges do
          if roles.get? imp.module == some (.source .proof) then
            fail s!"target authority violation {modName} imports {imp.module}"
  let env ← importEnv j nonProofRoots
  let allMatchers := collectAllMatchers env
  -- Reconstruct the combined module import graph (`nonProofEnv` + exported
  -- `Proof` modules) and verify exact equality against the admitted DAG.
  let mut seenExportedProofMods : NameSet := {}
  let mut combinedGraphEntries : List (String × Json) :=
    (env.header.modules.zip env.header.moduleData).toList.map fun (m, d) =>
      (m.module.toString, toJson d.imports)
  for pm in proofExport.modules do
    unless expectedProofMods.contains pm.moduleName do
      fail s!"foreign exported proof module {pm.moduleName}"
    if seenExportedProofMods.contains pm.moduleName then
      fail s!"duplicate exported proof module {pm.moduleName}"
    seenExportedProofMods := seenExportedProofMods.insert pm.moduleName
    combinedGraphEntries :=
      (pm.moduleName.toString, toJson pm.imports) :: combinedGraphEntries
  for m in expectedProofMods do
    unless seenExportedProofMods.contains m do
      fail s!"missing exported proof module {m}"
  let combinedGraph := Json.mkObj combinedGraphEntries
  unless combinedGraph == expectedGraph do
    fail "compiled module/import DAG differs from admitted DAG"
  let isSysrootConst := constHasRole env roles
    (fun r => r matches .foundation | .library)
  let isModelConst := constHasRole env roles
    (fun r => r matches .source .model)
  let isCaptureConst := constHasRole env roles
    (fun r => r matches .source .capture)
  let isExpectedConst := constHasRole env roles
    (fun r => r matches .source .expected)
  let proofModByName : Std.HashMap Name ExportedProofModule :=
    proofExport.modules.foldl (init := {}) fun acc pm =>
      acc.insert pm.moduleName pm
  let bundledModPublicDefs : Std.HashMap Name NameSet :=
    proofExport.modules.foldl (init := {}) fun acc pm =>
      if isAnnealModuleName pm.moduleName then
        let defs := pm.constants.foldl (init := ({} : NameSet)) fun s ci =>
          if isPrivateName ci.name then
            s
          else
            match ci with
            | .defnInfo _ => s.insert (stripRootAndPrivatePrefixes ci.name)
            | _ => s
        acc.insert pm.moduleName defs
      else
        acc
  let bundledModPublicCongrParents : Std.HashMap Name NameSet :=
    proofExport.modules.foldl (init := {}) fun acc pm =>
      if isAnnealModuleName pm.moduleName then
        let parents := pm.constants.foldl (init := ({} : NameSet)) fun s ci =>
          if isPrivateName ci.name then
            s
          else
            match ci with
            | .defnInfo _ | .ctorInfo _ | .inductInfo _ | .recInfo _ =>
              s.insert (stripRootAndPrivatePrefixes ci.name)
            | _ => s
        acc.insert pm.moduleName parents
      else
        acc
  let bundledParentsByMod : Std.HashMap Name (NameSet × NameSet) :=
    proofExport.modules.foldl (init := {}) fun acc pm =>
      if isAnnealModuleName pm.moduleName then
        acc
      else
        let parents := Id.run do
          let mut seen : NameSet := {}
          let mut queue : List Name := (pm.imports.map (·.module)).toList
          let mut defs : NameSet := {}
          let mut congr : NameSet := {}
          while !queue.isEmpty do
            let cur :: rest := queue | break
            queue := rest
            if seen.contains cur then
              continue
            seen := seen.insert cur
            if let some ds := bundledModPublicDefs.get? cur then
              for n in ds do
                defs := defs.insert n
            if let some cs := bundledModPublicCongrParents.get? cur then
              for n in cs do
                congr := congr.insert n
            if let some importedMod := proofModByName.get? cur then
              for imp in importedMod.imports do
                if !seen.contains imp.module then
                  queue := imp.module :: queue
          return (defs, congr)
        acc.insert pm.moduleName parents
  let isReservedTargetRootForbidden (modName : Name) (targetRole : TargetRole)
      (ci : ConstantInfo) (allowUnimportedProofSparse : Bool := false) : Bool :=
    let userName := stripRootAndPrivatePrefixes ci.name
    let userRoot := userName.getRoot
    let (modBundledDefs, modBundledCongr) :=
      bundledParentsByMod.getD modName ({}, {})
    if userRoot == `CapturedFamilies then
      !(targetRole == .capture && isFamilyCaptureModule modName) &&
        !isRealizedOrCompilerHelper env allMatchers isCaptureConst ci
          allowUnimportedProofSparse
    else if userRoot == `Captured then
      targetRole != .capture &&
        !isRealizedOrCompilerHelper env allMatchers isCaptureConst ci
          allowUnimportedProofSparse
    else if userRoot == `Expected then
      targetRole != .expected &&
        !isRealizedOrCompilerHelper env allMatchers isExpectedConst ci
          allowUnimportedProofSparse
    else if userRoot == `Proof then
      targetRole != .proof || isAnnealModuleName modName
    else if userRoot == `Anneal &&
        (`Anneal.Generics).isPrefixOf userName &&
        targetRole == .model && isGenericsModelModule modName then
      false
    else if userRoot == `Anneal then
      -- `Anneal.*` belongs to bundled theory (`TargetRole::Proof` modules
      -- under `Anneal.*`). An authored module or non-proof module that
      -- declares a constant there, even an unreferenced one, could stand in
      -- for a bundled declaration of the same name in any consumer that keys
      -- bundled theory by name, for example once bundled theory is admitted
      -- from a hash-pinned prefix instead of replayed from this target's
      -- export. The only exception is the realized theorems and private
      -- splitters Lean generates when an authored proof unfolds or inducts on
      -- a public bundled declaration transitively imported by that module;
      -- every admitted helper is also axiom-checked (without `sorryAx`) and
      -- kernel-replayed. `Spec` is already barred from `Anneal` during
      -- preflight.
      !(targetRole == .proof && isAnnealModuleName modName) &&
        !(targetRole == .proof &&
          isBundledTheoryHelper modBundledDefs.contains
            modBundledCongr.contains ci)
    else
      reservedKernelRoots.contains userRoot &&
        !isRealizedOrCompilerHelper env allMatchers isSysrootConst ci
          allowUnimportedProofSparse
  -- Cross-check non-proof source inventory and the environment's actual stored
  -- values, then incorporate reconstructed proof declarations while rejecting
  -- any shadowing or duplicate names.
  let mut sourceInventory : NameSet := {}
  let mut sourceModData :
      Std.HashMap Name (ModuleData × Std.HashMap Name ConstantInfo) := {}
  let mut libraryInventories : Std.HashMap Name NameSet := {}
  let mut libraryExports : Std.HashMap Name (Array ConstantInfo) := {}
  let mut specAllConsts : List Name := []
  let mut specMods : NameSet := {}
  let mut pairedSpecUnsafeRecs : Array (Name × Name) := #[]
  let mut pendingSourceAlternates :
      Array (Option TargetRole × ConstantInfo × ConstantInfo) := #[]
  let mut pendingFirstOriginThms :
      Array (Option TargetRole × ConstantInfo × ConstantInfo) := #[]
  let mut pendingLibraryThms : Array ConstantInfo := #[]
  let mut storedRoleMap : Std.HashMap Name TargetOrigin := {}
  let mut storedOriginMap : Std.HashMap Name (Name × TargetOrigin) := {}
  let mut foundationModCount : Nat := 0
  for m in env.header.modules, data in env.header.moduleData do
    let some role := roles.get? m.module
      | fail s!"foreign target module {m.module}"
    if let .foundation := role then
      foundationModCount := foundationModCount + 1
      verifyModuleHeaderInventory m.module data "target foundation inventory"
        "target declaration"
      if useSessionCache then
        if let some penv := sess.prefixEnv? then
          match penv.baseModData.get? m.module with
          | some baseData =>
            let sameImports :=
              data.imports.size == baseData.imports.size &&
              (data.imports.zip baseData.imports).all fun (a, b) =>
                a.module == b.module && a.importAll == b.importAll &&
                a.isExported == b.isExported && a.isMeta == b.isMeta
            if data.isModule != baseData.isModule || !sameImports ||
                data.constNames != baseData.constNames ||
                data.constants.size != baseData.constants.size ||
                data.extraConstNames != baseData.extraConstNames then
              return (.isolated
                s!"foundation module inventory mismatch for {m.module}", sess)
            for ci in data.constants, baseModCi in baseData.constants do
              unless sameStrictConstantShape baseModCi ci do
                return (.isolated
                  s!"foundation constant shape mismatch for {ci.name}", sess)
          | none =>
            return (.isolated
              s!"foundation module {m.module} absent from session base", sess)
      let modConsts : NameSet := .ofList data.constNames.toList
      for ci in data.constants do
        let (_, origRole) ← constProvenance env roles ci.name
        unless origRole == .foundation do
          fail s!"target inventory origin mismatch {ci.name}"
        let stored ← lookupConst env ci.name "target dependency"
        if sameConstantShape stored ci then
          storedRoleMap := storedRoleMap.insert ci.name .foundation
          if sameStrictConstantShape stored ci then
            storedOriginMap := storedOriginMap.insert ci.name (m.module, .foundation)
          if ci matches .thmInfo _ then
            -- Track `.foundation` theorems matching `stored`; if a later
            -- `.library` or `.source` module exports a byte-identical copy,
            -- force checking under `.foundation` as well.
            pendingFirstOriginThms :=
              pendingFirstOriginThms.push (none, stored, ci)
        if !sameConstantShape stored ci then
          unless sameRealizedThmHeader stored ci do
            fail s!"stored target declaration differs {ci.name}"
          pendingSourceAlternates :=
            pendingSourceAlternates.push (none, stored, ci)
        if useSessionCache then
          if let some penv := sess.prefixEnv? then
            match penv.baseKenv.find? ci.name with
            | some baseCi =>
              unless sameStrictConstantShape baseCi stored ||
                  sameStrictRealizedThmHeader baseCi stored do
                return (.isolated
                  s!"foundation constant shape mismatch for {ci.name}", sess)
            | none =>
              return (.isolated
                s!"foundation constant {ci.name} absent from session base", sess)
      for n in data.extraConstNames do
        let (_, origRole) ← constProvenance env roles n
        unless origRole == .foundation do
          fail s!"IR helper provenance mismatch {n}"
        checkExtraConstNoCheckedCollision env modConsts n
    if let .library := role then
      -- Record all exports, including repeats whose selected origin belongs
      -- to another pinned module. Only logically reached names are compared
      -- below; unused tactic implementation constants remain unrestricted.
      verifyModuleHeaderInventory m.module data "target library inventory"
        "target library declaration"
      libraryInventories := libraryInventories.insert m.module
        (.ofList data.constNames.toList)
      for ci in data.constants do
        libraryExports := libraryExports.insert ci.name
          ((libraryExports.getD ci.name #[]).push ci)
        if let some stored := env.checked.get.find? ci.name then
          if sameConstantShape stored ci then
            storedRoleMap := storedRoleMap.insert ci.name .library
            if sameStrictConstantShape stored ci then
              storedOriginMap := storedOriginMap.insert ci.name (m.module, .library)
            if ci matches .thmInfo _ then
              pendingLibraryThms := pendingLibraryThms.push ci
    if let .source targetRole := role then
      if targetRole == .proof then
        fail s!"proof module {m.module} must not be imported in target-audit"
      if targetRole == .specification then
        specMods := specMods.insert m.module
      let some expected := expectedIsMod.get? m.module
        | fail s!"missing expected isModule for {m.module}"
      validateTargetModuleIsModuleConsistency m.module data.isModule expected
      let some art := arts.find? m.module
        | fail s!"missing target artifacts for {m.module}"
      validateTargetArtifactParts m.module (art.oleanParts true).size
        art.irParts.isEmpty data.isModule
      validateTargetImports m.module.toString data.imports
        (allowModule := data.isModule)
        (allowTheoryImportAll := false)
      verifyModuleHeaderInventory m.module data "target inventory"
        "target declaration"
      let modConsts : NameSet := .ofList data.constNames.toList
      let modConstsMap := data.constants.foldl
        (init := ({} : Std.HashMap Name ConstantInfo))
        fun acc ci => acc.insert ci.name ci
      sourceModData := sourceModData.insert m.module (data, modConstsMap)
      for ci in data.constants do
        if hasEmptyStrComponent ci.name then
          fail s!"invalid target constant identifier {ci.name} in {m.module}"
        let sourceUser := stripRootAndPrivatePrefixes ci.name
        if hasMalformedRootOrPrivate sourceUser then
          fail s!"invalid target constant identifier {ci.name} in {m.module}"
        let userRoot := sourceUser.getRoot
        if targetRole != .model && userRoot == `Trusted &&
            !isRealizedOrCompilerHelper env allMatchers isModelConst ci then
          fail (s!"non-model target module {m.module} cannot declare " ++
            s!"constant {ci.name} in Trusted namespace")
        if isReservedTargetRootForbidden m.module targetRole ci then
          fail (s!"target module {m.module} cannot declare constant " ++
            s!"{ci.name} in reserved kernel namespace {userRoot}")
        let actualOrig ← origin env ci.name
        let stored ← lookupConst env ci.name "target dependency"
        if sameConstantShape stored ci then
          storedRoleMap := storedRoleMap.insert ci.name (.source targetRole)
          if sameStrictConstantShape stored ci then
            storedOriginMap :=
              storedOriginMap.insert ci.name (m.module, .source targetRole)
        if actualOrig == m.module then
          if sourceInventory.contains ci.name then
            fail s!"duplicate target declaration {ci.name}"
          if !sameConstantShape stored ci then
            unless sameRealizedThmHeader stored ci do
              fail s!"stored target declaration differs {ci.name}"
            pendingSourceAlternates :=
              pendingSourceAlternates.push (some targetRole, stored, ci)
          else if ci matches .thmInfo _ then
            -- Track first-exporter theorems matching `stored`; if a later
            -- module exports an identical copy, force checking under this
            -- initial source role as well.
            pendingFirstOriginThms :=
              pendingFirstOriginThms.push (some targetRole, stored, ci)
          sourceInventory := sourceInventory.insert ci.name
          if includeTargetConsts && ci.isUnsafe &&
              !isPairedCtorIdxImpl env m.module ci then
            fail s!"target module {m.module} declares unsafe constant {ci.name}"
          if targetRole == .specification then
            if let some parent ← pairedSpecUnsafeRecParent? env m.module ci then
              pairedSpecUnsafeRecs := pairedSpecUnsafeRecs.push (ci.name, parent)
            else if isPairedCtorIdxImpl env m.module ci then
              match ci.name with
              | .str parent "_impl" =>
                pairedSpecUnsafeRecs :=
                  pairedSpecUnsafeRecs.push (ci.name, parent)
              | _ => specAllConsts := ci.name :: specAllConsts
            else
              specAllConsts := ci.name :: specAllConsts
        else
          if roles.get? actualOrig == some .library &&
              !(libraryInventories.getD actualOrig {}).contains ci.name then
            fail s!"uninventoried target library dependency {ci.name}"
          unless sameRealizedThmHeader stored ci do
            fail s!"target inventory origin mismatch {ci.name}"
          pendingSourceAlternates :=
            pendingSourceAlternates.push (some targetRole, stored, ci)
      for n in data.extraConstNames do
        let _ ← origin env n
        checkExtraConstNoCheckedCollision env modConsts n
  if useSessionCache then
    if let some penv := sess.prefixEnv? then
      if foundationModCount != penv.baseModData.size then
        return (.isolated
          s!"foundation module count mismatch ({foundationModCount} vs {penv.baseModData.size})",
          sess)
  for (firstRole?, stored, ci) in pendingFirstOriginThms do
    let expectedOrigin : TargetOrigin := match firstRole? with
      | some firstRole => .source firstRole
      | none => .foundation
    if storedRoleMap.get? stored.name != some expectedOrigin then
      pendingSourceAlternates :=
        pendingSourceAlternates.push (firstRole?, stored, ci)
  let mut proofOrigins : Std.HashMap Name Name := {}
  let mut proofConsts : Std.HashMap Name ConstantInfo := {}
  let mut exemptedAnnealHelpers : List Name := []
  let mut exemptedAnnealSet : NameSet := {}
  for pm in proofExport.modules do
    let some expected := expectedIsMod.get? pm.moduleName
      | fail s!"missing expected isModule for {pm.moduleName}"
    validateTargetModuleIsModuleConsistency pm.moduleName pm.isModule expected
    validateTargetImports pm.moduleName.toString pm.imports
      (allowModule := pm.isModule)
      (allowTheoryImportAll := pm.isModule && pm.moduleName == `Anneal.NatBitwise)
    unless pm.constNames == pm.constants.map ConstantInfo.name do
      fail s!"invalid target inventory {pm.moduleName}"
    let mut modSeen : NameSet := {}
    for ci in pm.constants do
      if ci.name.isAnonymous then
        fail s!"anonymous declaration in target inventory {pm.moduleName}"
      if modSeen.contains ci.name then
        fail s!"duplicate target declaration {ci.name}"
      modSeen := modSeen.insert ci.name
      if hasEmptyStrComponent ci.name then
        fail s!"invalid target constant identifier {ci.name} in {pm.moduleName}"
      let proofUser := stripRootAndPrivatePrefixes ci.name
      if hasMalformedRootOrPrivate proofUser then
        fail s!"invalid target constant identifier {ci.name} in {pm.moduleName}"
      let userRoot := proofUser.getRoot
      if userRoot == `Trusted &&
          !isRealizedOrCompilerHelper env allMatchers isModelConst ci
            (allowUnimportedProofSparse := true) then
        fail (s!"non-model target module {pm.moduleName} cannot declare " ++
          s!"constant {ci.name} in Trusted namespace")
      if isReservedTargetRootForbidden pm.moduleName .proof ci
          (allowUnimportedProofSparse := true) then
        fail (s!"target module {pm.moduleName} cannot declare constant " ++
          s!"{ci.name} in reserved kernel namespace {userRoot}")
      if userRoot == `Anneal && !isAnnealModuleName pm.moduleName then
        exemptedAnnealHelpers := ci.name :: exemptedAnnealHelpers
        exemptedAnnealSet := exemptedAnnealSet.insert ci.name
      if let some stored := env.checked.get.find? ci.name then
        let actualOrig ← origin env ci.name
        if roles.get? actualOrig == some .library &&
            !(libraryInventories.getD actualOrig {}).contains ci.name then
          fail s!"uninventoried target library dependency {ci.name}"
        unless sameRealizedThmHeader stored ci do
          fail s!"duplicate target declaration {ci.name}"
        pendingSourceAlternates :=
          pendingSourceAlternates.push (some .proof, stored, ci)
      else if (env.getModuleIdxFor? ci.name).isSome then
        fail s!"target declaration {ci.name} collides with imported IR helper"
      else if let some stored := proofConsts.get? ci.name then
        unless sameRealizedThmHeader stored ci do
          fail s!"duplicate target declaration {ci.name}"
        pendingSourceAlternates :=
          pendingSourceAlternates.push (some .proof, stored, ci)
      else
        if sourceInventory.contains ci.name then
          fail s!"duplicate target declaration {ci.name}"
        sourceInventory := sourceInventory.insert ci.name
        proofOrigins := proofOrigins.insert ci.name pm.moduleName
        proofConsts := proofConsts.insert ci.name ci
  let originOf (n : Name) : IO Name := do
    if let some idx := env.getModuleIdxFor? n then
      let some modName := env.header.moduleNames[idx.toNat]?
        | throw <| IO.userError s!"module index out of range for {n}"
      return modName
    if let some modName := proofOrigins.get? n then
      return modName
    fail s!"missing origin for {n}"
  let lookup (n : Name) : IO ConstantInfo := do
    if let some ci := env.checked.get.find? n then
      return ci
    if let some ci := proofConsts.get? n then
      return ci
    fail s!"missing target dependency {n}"
  let provenance (n : Name) : IO (Name × TargetOrigin) := do
    let orig ← originOf n
    let some role := roles.get? orig
      | fail s!"foreign target module {orig}"
    return (orig, role)
  let theoremName := (← field (α := String) target "theoremName").toName
  let theoremModule := (← field (α := String) target "theoremModule").toName
  let expectedName :=
    (← field (α := String) target "expectedDeclaration").toName
  let expectedModule := (← field (α := String) target "expectedModule").toName
  match roles.get? theoremModule, roles.get? expectedModule with
  | some (.source .proof), some (.source .expected) => pure ()
  | _, _ => fail "incorrect target/expected authority roles"
  -- Mirror `Lean.importModulesCore` / `Lean.finalizeImport` DFS post-order
  -- across ALL reachable modules (`.foundation`, `.library`, `.source`, and
  -- `.proof`) starting from `[expectedModule, theoremModule]` (matching
  -- `leanexport`): the last visited module wins for equal-header realized
  -- theorems (`sameRealizedThmHeader`), while `proofConsts` keeps first-writer
  -- order for `replayMap`/`alternateProofs`.
  let mut modGraphByName :
      Std.HashMap Name (Array Import × Array ConstantInfo) := {}
  for (m, d) in env.header.modules.zip env.header.moduleData do
    modGraphByName := modGraphByName.insert m.module (d.imports, d.constants)
  for pm in proofExport.modules do
    modGraphByName :=
      modGraphByName.insert pm.moduleName (pm.imports, pm.constants)
  let mut finalConsts : Std.HashMap Name ConstantInfo := {}
  let mut visitedMods : NameSet := {}
  let mut stack : List (Name × Bool) :=
    [(expectedModule, false), (theoremModule, false)]
  while !stack.isEmpty do
    let (m, expanding) :: rest := stack | break
    stack := rest
    if expanding then
      if let some (_, consts) := modGraphByName.get? m then
        for ci in consts do
          if let some prev := finalConsts.get? ci.name then
            if sameRealizedThmHeader prev ci then
              finalConsts := finalConsts.insert ci.name ci
          else
            finalConsts := finalConsts.insert ci.name ci
    else if !visitedMods.contains m then
      if let some (imps, _) := modGraphByName.get? m then
        visitedMods := visitedMods.insert m
        stack := (m, true) :: stack
        for imp in imps.reverse do
          if !visitedMods.contains imp.module &&
              modGraphByName.contains imp.module then
            stack := (imp.module, false) :: stack
  let finalLookup (n : Name) : IO ConstantInfo := do
    if let some ci := finalConsts.get? n then
      return ci
    lookup n
  let theoremInfo ← lookup theoremName
  let expectedInfo ← lookup expectedName
  unless (← originOf theoremName) == theoremModule &&
      (← originOf expectedName) == expectedModule do
    fail "incorrect target/expected declaration origin"
  -- Names and namespaces do not establish authority or the kind of claim.
  -- The later canonical comparison covers the entire submitted type, including
  -- any binders, after these declarations have passed origin checks and replay.
  unless theoremInfo matches .thmInfo _ do fail "target root must be a theorem"
  unless expectedInfo matches .defnInfo _ do
    fail "Expected must be a definition"
  unless theoremInfo.levelParams.isEmpty && expectedInfo.levelParams.isEmpty do
    fail "target and Expected must have no universe parameters"
  unless expectedInfo.type == .sort .zero do fail "Expected must have type Prop"
  let canonicalRoot := (← field (α := String) target "canonicalRoot").toName
  let rootInfo? := canonicalRootInfo? canonicalRoot
  let crateCtor : Name := match rootInfo? with
    | some (ctor, _) => ctor
    | none => `Trusted.MirSemantics.Crate.mk
  let subjectName := (← field (α := String) target "subjectDeclaration").toName
  let specName :=
    (← field (α := String) target "specificationDeclaration").toName
  for (n, requiredRole) in [(canonicalRoot, TargetRole.model),
      (crateCtor, TargetRole.model),
      (subjectName, TargetRole.capture),
      (specName, TargetRole.specification)] do
    let (_, role) ← provenance n
    match role with
    | .source actual =>
      unless actual == requiredRole do
        fail s!"incorrect canonical input origin {n}"
    | _ => fail s!"incorrect canonical input origin {n}"
    unless (← lookup n).levelParams.isEmpty do
      fail s!"canonical input has universe parameters {n}"
  let some (_, isEnvelopeRoot) := rootInfo?
    | fail s!"unexpected canonical root {canonicalRoot}"
  let mut familyRoots : Array Name := #[]
  unless familyClaims.isEmpty do
    unless canonicalRoot == `Trusted.MirSemantics.CrateTheoremV2 &&
        crateCtor == `Trusted.MirSemantics.CrateV2.mk &&
        subjectName == `Captured.program do
      fail "quantified families require the Profile v2 crate root"
    for n in [`Anneal.Generics.WitnessedUniversalClaim,
        `Anneal.Generics.defaultSafetySpec] do
      let (m, role) ← provenance n
      unless role == .source .model &&
          m == `Trusted.MirSemantics.Generics.ClaimShape do
        fail s!"incorrect generic model input origin {n}"
      unless (← lookup n).levelParams.isEmpty do
        fail s!"generic model input has universe parameters {n}"
    let (_, andRole) ← provenance `And
    unless andRole == .foundation do
      fail "And must originate in the foundation"
    unless (← lookup `And).levelParams.isEmpty do
      fail "And has unexpected universe parameters"
    for slug in familyClaims do
      for n in [familyBodyName slug, familyHypName slug] do
        let (m, role) ← provenance n
        unless role == .source .capture && isFamilyCaptureModule m do
          fail s!"incorrect family input origin {n}"
        let ci ← lookup n
        unless ci.levelParams.isEmpty do
          fail s!"family input has universe parameters {n}"
        unless ci matches .defnInfo _ do
          fail s!"family input is not a definition {n}"
        familyRoots := familyRoots.push n
  -- Build the proposition directly from authenticated kernel names. Imported
  -- syntax, namespaces and elaborators may change the compiled Expected body;
  -- that convenience definition is therefore checked against this expression.
  let crateClaim := mkApp (mkConst canonicalRoot)
    (mkApp2 (mkConst crateCtor) (mkConst subjectName) (mkConst specName))
  let canonical :=
    if familyClaims.isEmpty then crateClaim
    else mkApp2 (mkConst `And) crateClaim
      (balancedFamilyClaim familyClaims 0 familyClaims.size)
  -- The request cannot widen the logical foundation by listing more axioms.
  -- Checked libraries contribute replayed declarations, not new assumptions.
  let axiomPolicy ← match j.getObjVal? "axioms", defaultAxioms? with
    | .ok val, _ => IO.ofExcept (fromJson? (α := Array (String × String)) val)
    | .error _, some defAx => pure defAx
    | .error _, none => field (α := Array (String × String)) j "axioms"
  unless axiomPolicy == #[("Classical.choice", "Init.Prelude"),
      ("Quot.sound", "Init.Prelude"), ("propext", "Init.Core")] do
    fail "target axiom policy differs from the original foundation"
  -- Re-check any `.library` theorem overwritten by a later module with a
  -- byte-identical copy so a `.foundation`/`.source` copy never masks a
  -- `.library` edge violation.
  for ci in pendingLibraryThms do
    if storedRoleMap.get? ci.name != some .library then
      for dep in ← declarationEdges ci do
        let (depMod, depRole) ← provenance dep
        if dep == `sorryAx && depMod == `Init.Prelude then
          fail s!"unapproved axiom {dep} from {depMod}"
        if let some msg :=
            TargetOrigin.edgeViolation? ci.name .library dep depRole then
          fail msg
  -- Pre-validate alternate realizations in `.foundation` and `.source`
  -- inventories (checking both `stored` and `ci`) so `.specification`
  -- alternate edges enter Phase 1 + `specQueue` (transitive ban), every
  -- non-`sorryAx` dependency of any alternate enters `phase2Roots` for closure
  -- and kernel replay, and every alternate theorem body (including
  -- `--allow-sorry-in-proof` `.source .proof` alternates, since `base` already
  -- declares `Init.Prelude.sorryAx`) enters `sourceAlternateProofs` (and
  -- `phase2Roots` when `idx == 0`) for fresh kernel typechecking.
  let mut specAltDeps : List Name := []
  let mut exemptedAnnealAltDeps : List Name := []
  let mut altDepsByName : Std.HashMap Name (List Name) := {}
  let mut phase2Roots : List Name := [theoremName]
  let mut altSorryDecls : NameSet := {}
  let mut sourceAlternateProofs : Array ConstantInfo := #[]
  for (altRole?, stored, ci) in pendingSourceAlternates do
    let (_, storedProvRole) ← provenance stored.name
    let storedOrigin : TargetOrigin :=
      storedRoleMap.getD stored.name storedProvRole
    let isLibraryStored :=
      storedOrigin != .library &&
        (libraryExports.getD stored.name #[]).any (sameConstantShape stored ·)
    let ciOrigin : TargetOrigin := match altRole? with
      | some r => .source r
      | none => .foundation
    for (isStored, cand, candOrigin) in
        [(true, stored, storedOrigin), (false, ci, ciOrigin)] do
      let candDeps ← declarationEdges cand
      for dep in candDeps do
        let (depMod, depRole) ← provenance dep
        if isStored && isLibraryStored then
          if dep == `sorryAx && depMod == `Init.Prelude then
            fail s!"unapproved axiom {dep} from {depMod}"
          if let some msg :=
              TargetOrigin.edgeViolation? cand.name .library dep depRole then
            fail msg
        if dep == `sorryAx && depMod == `Init.Prelude then
          if !allowSorryInProof || candOrigin != .source .proof ||
              exemptedAnnealSet.contains cand.name then
            fail s!"unapproved axiom {dep} from {depMod}"
          if let some msg :=
              TargetOrigin.edgeViolation? cand.name candOrigin dep depRole then
            fail msg
          altSorryDecls := altSorryDecls.insert cand.name
        else
          if let some msg :=
              TargetOrigin.edgeViolation? cand.name candOrigin dep depRole then
            fail msg
          if candOrigin == .source .specification then
            if isLeanSyntaxConst dep || isPanicSpecConst dep ||
                isAutoParamConst dep then
              fail (s!"specification declaration {cand.name} cannot " ++
                s!"reference {dep}")
            specAltDeps := dep :: specAltDeps
          else
            altDepsByName :=
              altDepsByName.insert cand.name
                (dep :: altDepsByName.getD cand.name [])
            if exemptedAnnealSet.contains cand.name then
              exemptedAnnealAltDeps := dep :: exemptedAnnealAltDeps
            else
              phase2Roots := dep :: phase2Roots
    let alts ← inventoryAlternates stored ci
    for idx in [:alts.size] do
      let p := alts[idx]!
      let pOrigin := if idx == 0 then storedOrigin else ciOrigin
      let pDeps ← declarationEdges p
      for dep in pDeps do
        let (depMod, _) ← provenance dep
        if dep == `sorryAx && depMod == `Init.Prelude then
          if !allowSorryInProof || pOrigin != .source .proof ||
              exemptedAnnealSet.contains p.name then
            fail s!"unapproved axiom {dep} from {depMod}"
        else
          altDepsByName :=
            altDepsByName.insert p.name (dep :: altDepsByName.getD p.name [])
          if exemptedAnnealSet.contains p.name then
            exemptedAnnealAltDeps := dep :: exemptedAnnealAltDeps
          else
            phase2Roots := dep :: phase2Roots
      sourceAlternateProofs := sourceAlternateProofs.push p
      if idx == 0 then
        -- First entry is `stored` (matching `lookup p.name`).
        if exemptedAnnealSet.contains p.name then
          exemptedAnnealAltDeps := p.name :: exemptedAnnealAltDeps
        else
          phase2Roots := p.name :: phase2Roots
  -- Phase 1: Claim and whole-specification closure (strict 3-axiom ceiling,
  -- zero `sorryAx`, non-opaque specs, no direct `Lean.Syntax` edges).
  let claimRoots := [
    expectedName, canonicalRoot, crateCtor, subjectName, specName] ++
    familyRoots.toList
  let phase1State ← runTargetClosurePhase lookup provenance axiomPolicy
    libraryInventories libraryExports true allowSorryInProof {}
    (claimRoots ++ specAllConsts ++ specAltDeps) {}
  let phase1Closure := phase1State.visited
  for n in altSorryDecls do
    if phase1Closure.contains n then
      fail "unapproved axiom sorryAx from Init.Prelude"
  -- Narrowed transitive effect/meta/`System`/debug ban across every constant
  -- transitively reachable from any `TargetRole::Specification` declaration.
  let mut specSeen : NameSet := {}
  let mut specQueue : List Name := specAllConsts ++ specAltDeps
  while !specQueue.isEmpty do
    let n :: rest := specQueue | break
    specQueue := rest
    if specSeen.contains n then
      continue
    specSeen := specSeen.insert n
    if isForbiddenSpecTransitiveConst n then
      fail s!"specification transitively references disallowed constant {n}"
    let deps := phase1State.edgesCache.getD n {}
    for dep in deps do
      if !specSeen.contains dep then
        specQueue := dep :: specQueue
  -- Exempted `Anneal.*` helpers realized inside authored proof modules (and
  -- all transitive dependencies of their alternate realizations) must pass the
  -- strict 3-axiom ceiling (no `sorryAx` even when `--allow-sorry-in-proof` is
  -- set) and kernel replay whether or not `Proof.verify` references them.
  let mut phase1bState := phase1State
  let mut phase1bPending := exemptedAnnealHelpers ++ exemptedAnnealAltDeps
  while !phase1bPending.isEmpty do
    phase1bState ← runTargetClosurePhase lookup provenance axiomPolicy
      libraryInventories libraryExports false false phase1Closure
      phase1bPending phase1bState
    let mut nextPending : List Name := []
    for (altName, deps) in altDepsByName do
      if phase1bState.visited.contains altName then
        for dep in deps do
          if !phase1bState.visited.contains dep then
            nextPending := dep :: nextPending
    phase1bPending := nextPending
  for n in altSorryDecls do
    if phase1bState.visited.contains n then
      fail "unapproved axiom sorryAx from Init.Prelude"
  -- Phase 2: Proof closure (`[theoremName]`), reusing memoized Phase 1 state
  -- and admitting `sorryAx` strictly on proof-only edges when requested.
  let phase2State ← runTargetClosurePhase lookup provenance axiomPolicy
    libraryInventories libraryExports false allowSorryInProof phase1Closure
    phase2Roots phase1bState
  let reached := phase2State.visited
  let sorryDecls :=
    (phase2State.sorryDecls ++ altSorryDecls).toArray.qsort Name.lt
  let primaryAxiomPolicy :=
    if sorryDecls.isEmpty then axiomPolicy
    else axiomPolicy.push ("sorryAx", "Init.Prelude")
  let (primaryAxioms, _) ← closure finalLookup provenance primaryAxiomPolicy
    [expectedName, theoremName] (edgesOf := logicalEdges)
  let initialAxioms : NameSet :=
    if sorryDecls.isEmpty then {} else ({} : NameSet).insert `sorryAx
  let axiomsSet := primaryAxioms.foldl (init := initialAxioms) fun acc ax =>
    acc.insert ax
  let axioms := axiomsSet.toArray.qsort Name.lt
  let alternateProofs := phase2State.alternateProofs ++ sourceAlternateProofs
  -- Meaning surfaces follow the canonical claim's dependencies, independently
  -- of which proof helpers establish it. Those helpers still belong to reached
  -- and undergo replay, but editing them must not redefine the reviewed claim.
  let (_, expectedReached) ← closure lookup provenance axiomPolicy claimRoots
    (edgesOf := logicalEdges)
  let mut replayMap : Std.HashMap Name ConstantInfo := {}
  let mut replayOrigin : Std.HashMap Name (Name × TargetOrigin) := {}
  let mut replayEdges : Std.HashMap Name NameSet := {}
  let mut modelRoots : List Name := []
  let mut specRoots : List Name := []
  for n in reached do
    if hasEmptyStrComponent n then
      fail s!"invalid target dependency identifier {n}"
    let ci ← lookup n
    let (origMod, role) ← provenance n
    match role with
    | .foundation => pure ()
    | .library | .source _ =>
      ensureReplayableConstant "logical dependency" "" ci
      if let .source targetRole := role then
        let reachedUser := stripRootAndPrivatePrefixes n
        if hasMalformedRootOrPrivate reachedUser then
          fail s!"invalid target dependency identifier {n}"
        let userRoot := reachedUser.getRoot
        if targetRole != .model && userRoot == `Trusted &&
            !isRealizedOrCompilerHelper env allMatchers isModelConst ci
              (allowUnimportedProofSparse := (proofConsts.get? n).isSome) then
          fail (s!"non-model target dependency {n} cannot live in " ++
            "Trusted namespace")
        if isReservedTargetRootForbidden origMod targetRole ci
            (allowUnimportedProofSparse := (proofConsts.get? n).isSome) then
          fail (s!"target dependency {n} cannot live in reserved kernel " ++
            s!"namespace {userRoot}")
        unless sourceInventory.contains n do
          fail s!"uninventoried target dependency {n}"
      -- Parsed imports are only the early authority gate. Recheck the actual
      -- type/body edges, including private and generated helpers, so the stored
      -- declarations' meanings obey the same authority boundary.
      let storedRole := storedRoleMap.getD n role
      let deps ← match phase2State.edgesCache.get? n with
        | some cached => pure cached
        | none => declarationEdges ci
      for dep in deps do
        let (_, depRole) ← provenance dep
        if let some msg := storedRole.edgeViolation? n dep depRole then
          fail msg
      replayMap := replayMap.insert n ci
      let effectiveOrigin :=
        if (proofConsts.get? n).isSome then
          (origMod, role)
        else
          match storedOriginMap.get? n with
          | some (storedMod, storedOrig) =>
            if storedMod == origMod && storedOrig == role then
              (origMod, role)
            else
              -- Stored constant was overwritten by a different module or role;
              -- classify as suffix so it replays fresh and never mutates
              -- `PrefixEnv`.
              (.anonymous, .source .proof)
          | none => (.anonymous, .source .proof)
      replayOrigin := replayOrigin.insert n effectiveOrigin
      replayEdges := replayEdges.insert n deps
    if expectedReached.contains n then
      match role with
      | .source .model => modelRoots := n :: modelRoots
      | .source .specification => specRoots := n :: specRoots
      | _ => pure ()
  -- Final part of the 4-part paired-helper (`p._unsafe_rec` / Lean 4.37+
  -- `T.ctorIdx._impl`) invariant: zero references anywhere in
  -- `phase1Closure ∪ phase2Closure`, never in `replayMap`, and every paired
  -- parent `p` must be replayed.
  for (unsafeRec, parent) in pairedSpecUnsafeRecs do
    if reached.contains unsafeRec || replayMap.contains unsafeRec then
      fail (s!"{pairedHelperLabel unsafeRec} {unsafeRec} cannot be " ++
        "referenced logically")
    unless replayMap.contains parent do
      fail s!"{pairedHelperLabel unsafeRec "parent"} {parent} missing from replay"
  -- Rebuild from the original foundation (or the session's verified monotone
  -- `PrefixEnv` with a fresh suffix branch) before comparing the root, so
  -- neither the proof nor its specification is validated using unchecked
  -- target data.
  let (reachBaseKenv, replayed, nextSess) ←
    match ← replayTargetObligation sess j useSessionCache replayMap
        replayOrigin replayEdges alternateProofs with
    | .inl isoReason => return (.isolated isoReason, sess)
    | .inr res => pure res
  let inReplayedScope := inReachScope reachBaseKenv reached
  -- Declarations belonging to `ob`'s own replayed environment: `foundation ∪
  -- reached` plus any kernel-generated recursor implicitly added when
  -- replaying `ob`'s own suffix inductives (present in `replayed` but absent
  -- from `nextSess.prefixEnv?.kenv`).
  let inOwnReplayed (n : Name) : Bool :=
    inReplayedScope n ||
      match nextSess.prefixEnv? with
      | some p => (p.kenv.find? n).isNone && (replayed.find? n).isSome
      | none => (replayed.find? n).isSome
  -- Authored `Proof` modules may be elaborated with `debug.skipKernelTC=true`,
  -- so unreached authored declarations are not guaranteed to have been checked
  -- by Lean's kernel during compilation. First reject any non-`unsafe`
  -- authored `Proof` declaration that directly references an `unsafe`
  -- declaration, and any safe (`!isUnsafe && !isPartial`) authored `Proof`
  -- declaration that directly references a `partial` declaration (checks
  -- Lean's elaborator defers to the kernel). Then replay every remaining
  -- replayable constant authored in non-bundled `Proof` modules (including
  -- `.opaqueInfo` such as `partial def` and `.axiomInfo`, along with their
  -- transitive replayable dependencies) onto `replayed` in a throwaway kernel
  -- environment, leaving `checkedEnv` and `replayedDeclarations` untouched.
  -- Skip only unreached authored declarations whose transitive closures touch
  -- a non-replayable constant (`unsafe`, `partial`, or `quot`); foundation
  -- axioms such as `sorryAx` remain in `replayed` and are replayed normally.
  -- In `"target-session"`, any unreached authored declaration or transitive
  -- dependency outside `inOwnReplayed` that collides with a cached `PrefixEnv`
  -- constant isolates on shape mismatch, validates raw-`UInt64` metadata on
  -- hit, and still traverses `declarationEdges ci` transitively.
  let mut unreachedAuthoredQueue : List Name := []
  for pm in proofExport.modules do
    if !isAnnealModuleName pm.moduleName then
      for ci in pm.constants do
        if !ci.isUnsafe then
          for dep in ← declarationEdges ci do
            let depCi ← lookup dep
            if depCi.isUnsafe then
              throw <| IO.userError
                (s!"kernel replay rejected unreached authored proof " ++
                  s!"declaration {ci.name}: non-unsafe declaration references " ++
                  s!"unsafe declaration {dep}")
            if !ci.isPartial && depCi.isPartial then
              throw <| IO.userError
                (s!"kernel replay rejected unreached authored proof " ++
                  s!"declaration {ci.name}: safe declaration references " ++
                  s!"partial declaration {dep}")
        if !replayMap.contains ci.name &&
            !ci.isUnsafe && !ci.isPartial && !(ci matches .quotInfo _) then
          if (replayed.find? ci.name).isSome then
            if useSessionCache && !inOwnReplayed ci.name then
              return (.isolated
                (s!"unreached authored declaration {ci.name} collides with " ++
                  "cached session prefix"),
                sess)
          else
            unreachedAuthoredQueue := ci.name :: unreachedAuthoredQueue
  if !unreachedAuthoredQueue.isEmpty then
    let mut extraReplayMap : Std.HashMap Name ConstantInfo := {}
    let mut extraCachedChecks : Array ConstantInfo := #[]
    let mut verifiedCached : NameSet := {}
    for root in unreachedAuthoredQueue do
      if extraReplayMap.contains root || (replayed.find? root).isSome then
        continue
      let mut candMap : Std.HashMap Name ConstantInfo := {}
      let mut candSeen : NameSet := {}
      let mut candCached : Array ConstantInfo := #[]
      let mut queue : List Name := [root]
      let mut replayable := true
      while !queue.isEmpty && replayable do
        let n :: rest := queue | break
        queue := rest
        if candSeen.contains n || extraReplayMap.contains n ||
            verifiedCached.contains n then
          continue
        if let some cachedCi := replayed.find? n then
          if useSessionCache && !inOwnReplayed n then
            candSeen := candSeen.insert n
            let ci ← lookup n
            let (_, role) ← provenance n
            match role with
            | .foundation => pure ()
            | .library | .source _ =>
              if ci.isUnsafe || ci.isPartial || (ci matches .quotInfo _) then
                replayable := false
              else
                unless sameStrictConstantShape cachedCi ci do
                  return (.isolated
                    (s!"unreached authored dependency {n} collides with " ++
                      "cached session prefix"),
                    sess)
                candCached := candCached.push ci
                let deps ← declarationEdges ci
                for dep in deps do
                  if !candSeen.contains dep && !extraReplayMap.contains dep &&
                      !verifiedCached.contains dep then
                    if (replayed.find? dep).isNone ||
                        (useSessionCache && !inOwnReplayed dep) then
                      queue := dep :: queue
          continue
        candSeen := candSeen.insert n
        let ci ← lookup n
        let (_, role) ← provenance n
        match role with
        | .foundation => pure ()
        | .library | .source _ =>
          if ci.isUnsafe || ci.isPartial || (ci matches .quotInfo _) then
            replayable := false
          else
            candMap := candMap.insert n ci
            let deps ← declarationEdges ci
            for dep in deps do
              if !candSeen.contains dep && !extraReplayMap.contains dep &&
                  !verifiedCached.contains dep then
                if (replayed.find? dep).isNone ||
                    (useSessionCache && !inOwnReplayed dep) then
                  queue := dep :: queue
      if replayable then
        for (k, v) in candMap do
          extraReplayMap := extraReplayMap.insert k v
        for ci in candCached do
          extraCachedChecks := extraCachedChecks.push ci
          verifiedCached := verifiedCached.insert ci.name
    unless extraCachedChecks.isEmpty do
      validateConstantsCachedMetadata extraCachedChecks
    if !extraReplayMap.isEmpty then
      discard <| replayKernelEnv replayed extraReplayMap
        "kernel replay rejected unreached authored proof declaration"
  let checkedEnv := Environment.ofKernelEnv replayed
  let canonicalType ← kernelResult "canonical root type check"
    (Kernel.check checkedEnv {} canonical)
  unless canonicalType == .sort .zero do
    fail "canonical root application must have type Prop"
  let some expectedBody := expectedInfo.value? true
    | fail "Expected has no stored body"
  unless familyClaims.isEmpty do
    unless expectedBody == canonical do
      fail "compiled Expected body differs structurally from quantified family claim"
  requireKernelEquality "compiled Expected comparison"
    "compiled Expected body differs from the canonical root"
    (Kernel.isDefEq checkedEnv {} expectedBody canonical)
  requireKernelEquality "target theorem type comparison"
    "target theorem type differs from Expected"
    (Kernel.isDefEq checkedEnv {} theoremInfo.type canonical)
  -- Compiler replacement attributes do not affect logical reduction. Reject
  -- authored changes nevertheless: any override on a logically reached
  -- declaration authored by a non-foundation/non-library module (read by
  -- `collectModuleCompilerOverrides` from every part the importer loads) or
  -- by a `Proof` module (via `proofExport.overrides`), plus any authored
  -- `@[export]`, `@[init]`/`@[builtin_init]`, `@[cpass]`, `ConstantFold`, or
  -- `postponedCompileDeclsExt` entry in those modules.
  --
  -- Keep `env` at `loadExts := false`. With `loadExts`, the pinned importer
  -- runs every imported `[init]` declaration after checking initializers are
  -- enabled, and `KeyedDeclsAttribute.ofOLeanEntry` calls `evalConstCheck`.
  -- `collectModuleCompilerOverrides` reads serialized entries directly
  -- without invoking `ofOLeanEntry`.
  -- https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Compiler/InitAttr.lean#L198-L203
  -- https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/KeyedDeclsAttribute.lean#L118-L127
  -- https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Attributes.lean#L263-L281
  -- https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Attributes.lean#L306-L321
  let mut sourceOverrides := proofExport.overrides
  let mut targetOverridesCache : Std.HashMap Name ProofCompilerOverrides := {}
  let mut targetConstEntries : Array Json := #[]
  for m in env.header.modules do
    unless roles.get? m.module matches some .foundation | some .library do
      let (ov, oleanParts, irParts) ←
        collectModuleCompilerOverridesAndParts env arts m.module
      rejectForbiddenCompilerOverrides ov s!" in {m.module}" false
      targetOverridesCache := targetOverridesCache.insert m.module ov
      sourceOverrides := { sourceOverrides with
        implementedBy := sourceOverrides.implementedBy ++ ov.implementedBy
        externDecls := sourceOverrides.externDecls ++ ov.externDecls
        csimp := sourceOverrides.csimp ++ ov.csimp }
      if let some (.source targetRole) := roles.get? m.module then
        let some (privData, privConsts) := sourceModData.get? m.module
          | throw <| IO.userError s!"missing source module data for {m.module}"
        if includeTargetConsts then
          let some idx := env.header.moduleNames.idxOf? m.module
            | fail s!"target module {m.module} missing from imported environment"
          let mut all : Array String := #[]
          let mut paired : Array String := #[]
          for ci in privData.constants do
            if ci.isUnsafe && !isPairedCtorIdxImpl env m.module ci then
              fail s!"target module {m.module} declares unsafe constant {ci.name}"
            -- Mirror `SpecPreflight.collectTargetConsts`: every target constant
            -- must equal the stored constant, and an admitted duplicate must be
            -- a realized theorem identical to the owning module's.
            unless (env.find? ci.name).any (sameConstantInfo ci) do
              fail (s!"target constant {ci.name} of {m.module} differs from " ++
                "the stored one")
            let owner := env.getModuleIdxFor? ci.name |>.map (·.toNat)
            if owner != some idx then
              let other := owner.bind (env.header.moduleNames[·]?)
              let ownerCi := owner.bind (env.header.moduleData[·]?) |>.bind
                fun d => d.constants.find? (·.name == ci.name)
              unless isRealizedTheoremName ci.name && (ci matches .thmInfo _) &&
                  ownerCi.any (sameConstantInfo ci) do
                fail s!"constant {ci.name} declared by {m.module} and {other}"
              continue
            let enc := encodeCanonName ci.name
            all := all.push enc
            if isPairedUnsafeRec env m.module ci ||
                isPairedCtorIdxImpl env m.module ci then
              paired := paired.push enc
          let overrideNames :=
            ov.implementedBy ++ ov.externDecls ++ ov.csimp
          let overrides :=
            (overrideNames.toArray.map encodeCanonName).qsort (· < ·)
          targetConstEntries := targetConstEntries.push <| Json.arr #[
            toJson m.module.toString,
            toJson (all.qsort (· < ·)),
            toJson (paired.qsort (· < ·)),
            toJson overrides]
        validateCompanionOleanParts env m.module privData privConsts oleanParts
          "target inventory" "target declaration" "target "
        for (partData, _) in oleanParts ++ irParts do
          for (aliasName, targetName) in
              partExtEntries Lean.aliasExtension partData do
            if hasEmptyStrComponent aliasName then
              fail s!"invalid export alias {aliasName} in {m.module}"
            let aliasUser := stripRootAndPrivatePrefixes aliasName
            if aliasUser.hasMacroScopes ||
                hasMalformedRootOrPrivate aliasUser then
              fail s!"invalid export alias {aliasName} in {m.module}"
            let aliasRoot := aliasUser.getRoot
            if targetRole != TargetRole.model && aliasRoot == `Trusted then
              fail (s!"non-model target module {m.module} cannot export " ++
                s!"alias {aliasName} in Trusted namespace")
            let badAliasReserved :=
              if aliasRoot == `CapturedFamilies then
                targetRole != TargetRole.capture || !isFamilyCaptureModule m.module
              else if aliasRoot == `Captured then targetRole != TargetRole.capture
              else if aliasRoot == `Expected then targetRole != TargetRole.expected
              else if aliasRoot == `Proof then
                targetRole != TargetRole.proof || isAnnealModuleName m.module
              else if aliasRoot == `Anneal &&
                  (`Anneal.Generics).isPrefixOf aliasUser &&
                  targetRole == TargetRole.model &&
                  isGenericsModelModule m.module then
                false
              else if aliasRoot == `Anneal then
                targetRole != TargetRole.proof || !isAnnealModuleName m.module
              else reservedKernelRoots.contains aliasRoot
            if badAliasReserved then
              fail (s!"target module {m.module} cannot export alias " ++
                s!"{aliasName} in reserved kernel namespace {aliasRoot}")
            if targetRole == TargetRole.specification &&
                isForbiddenSpecAliasUser aliasUser then
              fail (s!"specification module {m.module} cannot export alias " ++
                s!"{aliasName}")
            let (targetOrig, targetOriginRole) ← provenance targetName
            let targetCi ← lookup targetName
            if let some msg := TargetOrigin.edgeViolation? aliasName
                (.source targetRole) targetName targetOriginRole then
              fail msg
            if targetCi.isUnsafe then
              fail (s!"target export {aliasName} in {m.module} " ++
                s!"references unsafe declaration {targetName}")
            if targetRole == TargetRole.specification then
              if isForbiddenSpecTransitiveConst targetName ||
                  isLeanSyntaxConst targetName ||
                  isPanicSpecConst targetName ||
                  isAutoParamConst targetName then
                fail (s!"specification export {aliasName} in {m.module} " ++
                  s!"references disallowed declaration {targetName}")
              if targetCi.isPartial then
                fail (s!"specification export {aliasName} in {m.module} " ++
                  s!"references partial declaration {targetName}")
              if targetCi matches .axiomInfo _ &&
                  !axiomPolicy.contains
                    (targetName.toString, targetOrig.toString) then
                fail (s!"specification export {aliasName} in {m.module} " ++
                  s!"references unapproved axiom {targetName}")
              if targetCi matches .opaqueInfo _ &&
                  !(targetOriginRole == .foundation &&
                    allowedSystemPlatformDecls.contains targetName) then
                fail (s!"specification export {aliasName} in {m.module} " ++
                  s!"references opaque declaration {targetName}")
              if targetOriginRole != .foundation then
                let targetOv ← match targetOverridesCache.get? targetOrig with
                  | some cached => pure cached
                  | none =>
                    let loaded ←
                      collectModuleCompilerOverrides env arts targetOrig
                    targetOverridesCache :=
                      targetOverridesCache.insert targetOrig loaded
                    pure loaded
                if targetOv.externDecls.contains targetName ||
                    targetOv.implementedBy.contains targetName then
                  fail (s!"specification export {aliasName} in {m.module} " ++
                    s!"references compiler override declaration {targetName}")
  rejectForbiddenCompilerOverrides proofExport.overrides "" false
  for n in reached do
    if sourceOverrides.implementedBy.contains n ||
        sourceOverrides.externDecls.contains n then
      fail s!"unchecked compiler override on logical dependency {n}"
    if sourceOverrides.csimp.contains n then
      fail s!"authored compiler replacement on logical dependency {n}"
  -- Subject helpers can determine captured program data without appearing in
  -- the model or specification. Report their own logical closure as well, so
  -- those installed artifacts receive identities without including proof-only
  -- helpers or every imported module. `logicalEdges` follows stored values:
  -- Lean's value? "Returns the value of a definition."
  -- https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Declaration.lean#L479-L488
  let (_, subjectClosure) ← closure lookup provenance axiomPolicy
    (subjectName :: familyRoots.toList) (edgesOf := logicalEdges)
  let (_, modelClosure) ← closure lookup provenance axiomPolicy modelRoots
    (edgesOf := logicalEdges)
  let (_, specClosure) ← closure lookup provenance axiomPolicy specRoots
    (edgesOf := logicalEdges)
  let renderEntries (nodes : NameSet) (render : Name → String) :
      IO (Array Json) := do
    let mut pairs : Array (String × String) := #[]
    for n in nodes do
      pairs := pairs.push (render n, (← originOf n).toString)
    let sorted := pairs.qsort fun a b =>
      if a.1 != b.1 then a.1 < b.1 else a.2 < b.2
    let mut out : Array Json := #[]
    let mut prev? : Option (String × String) := none
    for pair in sorted do
      if prev? != some pair then
        out := out.push <|
          Json.mkObj [("name", Json.str pair.1), ("module", Json.str pair.2)]
        prev? := some pair
    return out
  let renderSorry (render : Name → String) : Array Json := Id.run do
    let sorted := sorryDecls.map render |>.qsort (· < ·)
    let mut out : Array Json := #[]
    let mut prev? : Option String := none
    for s in sorted do
      if prev? != some s then
        out := out.push (Json.str s)
        prev? := some s
    return out
  let displayName (n : Name) : String := n.toStringWithSep "." false
  let inScope := inReachScope reachBaseKenv reached
  let authoredSpecDefs ← resolveAuthoredSpecDefs j checkedEnv env arts specMods
    expectedIsMod specAllConsts expectedReached specName inScope
  let specWarnings :=
    (← inspectSpecVacuity checkedEnv allMatchers authoredSpecDefs subjectName
      specName inScope).map SpecLintWarning.toJson
  let baseFields := [("theorem", toJson theoremName),
    ("canonicalRoot", toJson canonicalRoot), ("subject", toJson subjectName),
    ("specification", toJson specName), ("graph", combinedGraph),
    ("expected", toJson expectedName), ("axioms", toJson axioms),
    ("sorryDeclarations", .arr (renderSorry displayName)),
    ("replay", toJson true), ("exactType", toJson true),
    ("replayedDeclarations", toJson replayMap.size),
    ("checkedAlternateProofs", toJson alternateProofs.size),
    ("subjectClosure", .arr (← renderEntries subjectClosure displayName)),
    ("modelClosure", .arr (← renderEntries modelClosure displayName)),
    ("specificationClosure", .arr (← renderEntries specClosure displayName)),
    ("specWarnings", .arr specWarnings)]
  let envFields ← if isEnvelopeRoot then
      extractTargetAuditEnvelopeFields j checkedEnv env arts allMatchers
        specMods expectedIsMod specAllConsts subjectName specName inScope
    else
      pure []
  let targetConstsField ← if includeTargetConsts then
      let canonObj := Json.mkObj [
        ("subjectClosure",
          .arr (← renderEntries subjectClosure encodeCanonName)),
        ("modelClosure",
          .arr (← renderEntries modelClosure encodeCanonName)),
        ("specificationClosure",
          .arr (← renderEntries specClosure encodeCanonName)),
        ("sorryDeclarations", .arr (renderSorry encodeCanonName))
      ]
      pure [
        ("targetConsts", .arr targetConstEntries),
        ("canonicalClosures", canonObj)
      ]
    else
      pure []
  let familyFields :=
    if familyClaims.isEmpty then []
    else [("familyClaims", toJson familyClaims)]
  return (.ok (Json.mkObj
    (baseFields ++ familyFields ++ envFields ++ targetConstsField)),
    nextSess)

/-- Execute Phase 4 (`"target-audit"`) as a single-obligation session with
empty initial `SessionState` and zero cross-obligation caching. -/
def targetAudit (j : Json) (foundation : Array Name) : IO Json := do
  let (outcome, _) ← targetAuditObligation { foundation } j false none
  match outcome with
  | .ok report => return report
  | .isolated reason =>
    throw <| IO.userError s!"unexpected isolation in target-audit: {reason}"
  | .rejected _ _ msg => throw <| IO.userError msg

/-- Serialize one [`ObligationOutcome`] in the `"target-session"` wire format.
-/
private def renderSessionObligationResult (obligationId : String)
    (outcome : ObligationOutcome) : Json :=
  match outcome with
  | .ok report =>
    Json.mkObj [
      ("obligationId", toJson obligationId),
      ("status", toJson "ok"),
      ("ok", toJson true),
      ("isolated", toJson false),
      ("report", report)
    ]
  | .isolated reason =>
    Json.mkObj [
      ("obligationId", toJson obligationId),
      ("status", toJson "isolated"),
      ("ok", toJson false),
      ("isolated", toJson true),
      ("reason", toJson reason)
    ]
  | .rejected phase category message =>
    Json.mkObj [
      ("obligationId", toJson obligationId),
      ("status", toJson "rejected"),
      ("ok", toJson false),
      ("isolated", toJson false),
      ("phase", toJson phase),
      ("category", toJson category),
      ("message", toJson message)
    ]

/-- Execute multi-obligation `"target-session"` verification sharing a single
`foundation` import and a monotone `PrefixEnv` cache across obligations.

Every obligation still runs all incumbent role-graph, DAG, inventory,
compiler-override, alternate-proof, canonical-root, and reach-scoped lint
checks. Suffix declarations are always replayed onto a fresh per-obligation
branch of `PrefixEnv.kenv` and never accumulated across obligations. Failures
and prefix/homonym isolations are caught per obligation so a single bad
obligation never aborts or poisons neighboring obligations. -/
def targetSession (j : Json) (foundation : Array Name) : IO Json := do
  let obligations ← field (α := Array Json) j "obligations"
  let defaultAxioms? ← match j.getObjVal? "axioms" with
    | .ok val =>
      pure (some (← IO.ofExcept (fromJson? (α := Array (String × String)) val)))
    | .error _ => pure none
  let sessionSelfCheck ← match j.getObjVal? "selfCheck" with
    | .ok val => IO.ofExcept (fromJson? (α := Bool) val)
    | .error _ => pure false
  let initialPrefixEnv? ← match j.getObjVal? "artifacts" with
    | .ok _ =>
      let base ← importEnv j foundation
      pure (some (PrefixEnv.ofBase base))
    | .error _ =>
      pure none
  let mut sess : SessionState := { foundation, prefixEnv? := initialPrefixEnv? }
  let mut results : Array Json := #[]
  for idx in [:obligations.size] do
    let ob := obligations[idx]!
    let obId ← match ob.getObjVal? "obligationId" with
      | .ok val => IO.ofExcept (fromJson? (α := String) val)
      | .error _ => pure s!"ob{idx}"
    let obSelfCheck ← match ob.getObjVal? "selfCheck" with
      | .ok val => pure (sessionSelfCheck || (← IO.ofExcept (fromJson? (α := Bool) val)))
      | .error _ => pure sessionSelfCheck
    let (outcome, nextSess) ←
      try
        targetAuditObligation sess ob true defaultAxioms?
      catch err =>
        let msg := err.toString
        let cat := if msg.startsWith "policy:" then "policy" else "operational"
        pure (.rejected "target-audit" cat msg, sess)
    if outcome matches .ok _ then
      sess := nextSess
    if obSelfCheck then
      let freshOutcome ←
        try
          let (o, _) ←
            targetAuditObligation { foundation } ob false defaultAxioms?
          pure o
        catch err =>
          let msg := err.toString
          let cat := if msg.startsWith "policy:" then "policy" else "operational"
          pure (.rejected "target-audit" cat msg)
      match outcome, freshOutcome with
      | .ok sessReport, .ok freshReport =>
        unless sessReport.compress == freshReport.compress do
          throw <| IO.userError
            s!"selfCheck mismatch for {obId}: session report differs from isolated target-audit"
      | .ok _, .rejected _ _ fMsg =>
        throw <| IO.userError
          s!"selfCheck mismatch for {obId}: session accepted but isolated rejected ({fMsg})"
      | .rejected _ sCat sMsg, .rejected _ fCat fMsg =>
        unless sCat == fCat && sMsg == fMsg do
          throw <| IO.userError
            s!"selfCheck mismatch for {obId}: session rejected ({sCat}: {sMsg}) vs isolated ({fCat}: {fMsg})"
      | .rejected _ _ sMsg, .ok _ =>
        throw <| IO.userError
          s!"selfCheck mismatch for {obId}: session rejected ({sMsg}) but isolated accepted"
      | .isolated _, _ => pure ()
      | _, .isolated reason =>
        throw <| IO.userError
          s!"selfCheck internal error for {obId}: unexpected isolated outcome ({reason})"
    results := results.push (renderSessionObligationResult obId outcome)
  let cacheSize := match sess.prefixEnv? with
    | some penv => penv.shapes.size
    | none => 0
  return Json.mkObj [
    ("obligations", .arr results),
    ("prefixCacheSize", toJson cacheSize)
  ]

end TrustedBoundary
