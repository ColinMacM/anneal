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
# `TrustedBoundary.RepoAudit`

Phase 2 Pass 1 repository audit (`audit`) and Phase 3 Pass 2 MIR
correspondence/`lean-miri` cone audit for `TrustedBoundary`.
-/

open Lean

namespace TrustedBoundary

/-! ## Phase 2: Pass 1 repository audit (`"audit"`) -/

/-- Build the complete map from module name to `RepoOrigin`, verifying that the
foundation, trusted, and theory module sets are pairwise disjoint and every
`Trusted` module has a valid `TrustTier`. -/
def buildRepoOrigins (j : Json) (foundation trusted theory : Array Name) :
    IO (Std.HashMap Name RepoOrigin) := do
  let tierMap ← parseModuleTiers j trusted
  let roles0 := foundation.foldl (init := ({} : Std.HashMap Name RepoOrigin))
    fun acc m => acc.insert m .foundation
  let roles1 ← trusted.foldlM (init := roles0) fun acc m => do
    let some tier := tierMap.get? m
      | fail s!"missing trust tier for Trusted module {m}"
    insertRole acc m (.repo (.trusted tier))
  theory.foldlM (init := roles1) fun acc m =>
    insertRole acc m (.repo .theory)

/-- Verify admitted Pass 1 module inventories, `.olean` header imports
(`RepoOrigin.importViolation?`), and declaration origins, and apply namespace
and logical-admission rules to repository declarations. Return all repository
constants, the compiler-only (IR) names of `Trusted` modules, and any alternate
serialized foundation theorem proofs for replay checking. -/
def verifyAndCollectLocals (env : Environment)
    (roles : Std.HashMap Name RepoOrigin) :
    IO (Std.HashMap Name ConstantInfo × Std.HashMap Name Name × NameSet ×
      Array ConstantInfo × List Name) := do
  let loadedMods : NameSet :=
    .ofList (env.header.modules.toList.map (·.module))
  for (reqMod, _) in roles do
    unless loadedMods.contains reqMod do
      fail s!"missing required module {reqMod}"
  let allMatchers := collectAllMatchers env
  let storedRoles := buildStoredRoleMap env roles
  let mut locals : Std.HashMap Name ConstantInfo := {}
  let mut foundationOrigConsts : NameSet := {}
  let mut pairedUnsafeRecs : Std.HashMap Name Name := {}
  let mut extraNames : NameSet := {}
  let mut alternateProofs : Array ConstantInfo := #[]
  let mut altRoots : List Name := []
  for m in env.header.modules, data in env.header.moduleData do
    let some role := roles.get? m.module
      | fail s!"foreign module {m.module}"
    checkHeaderImports roles m.module role data RepoOrigin.importViolation?
    match role with
    | .foundation =>
      verifyModuleHeaderInventory m.module data "inventory" "declaration"
      let modConsts : NameSet := .ofList data.constNames.toList
      for ci in data.constants do
        let (orig, origRole) ← constProvenance env roles ci.name
        let stored ← lookupConst env ci.name "stored declaration"
        unless origRole == .foundation do
          fail s!"inventory origin mismatch {ci.name}"
        if orig == m.module then
          foundationOrigConsts := foundationOrigConsts.insert ci.name
        if let some (altStored, _, altCi) ← checkExternalAlternates env roles
            storedRoles RepoOrigin.edgeViolation? .foundation .foundation
            stored ci then
          alternateProofs := alternateProofs.push altStored |>.push altCi
      for n in data.extraConstNames do
        let (_, origRole) ← constProvenance env roles n
        unless origRole == .foundation do
          fail s!"IR helper provenance mismatch {n}"
        checkExtraConstNoCheckedCollision env modConsts n
    | .repo srcRole =>
      let isTrustedConst := constHasRole env roles
        (fun r => r matches .repo (.trusted _))
      let isFoundationConst := constHasRole env roles (· == .foundation)
      let (nextLocals, nextPaired, nextExtras, nextAlts, nextAltRoots) ←
        collectRepoModuleConstants env allMatchers roles isTrustedConst
          isFoundationConst (fun _ => true) RepoOrigin.edgeViolation?
          m.module srcRole role data locals pairedUnsafeRecs extraNames
          alternateProofs altRoots
      locals := nextLocals
      pairedUnsafeRecs := nextPaired
      extraNames := nextExtras
      alternateProofs := nextAlts
      altRoots := nextAltRoots
  for (n, _) in env.checked.get.constants do
    let (_, origRole) ← constProvenance env roles n
    match origRole with
    | .foundation =>
      -- Defense in depth: `importModules` populates `const2ModIdx` (`origin`)
      -- strictly from `constNames` and `extraConstNames`, so
      -- `verifyModuleHeaderInventory` plus the `extraConstNames` kernel check
      -- above already reject any uninventoried `.olean` foundation constant.
      unless foundationOrigConsts.contains n do
        fail s!"uninventoried foundation constant {n}"
    | .repo _ =>
      unless locals.contains n || pairedUnsafeRecs.contains n do
        fail s!"uninventoried constant {n}"
  return (locals, pairedUnsafeRecs, extraNames, alternateProofs, altRoots)

/-- Verify that `aliasName` is a universe-monomorphic `.defnInfo` abbreviation
(`ReducibilityHints.abbrev`) in `expectedMod` whose body is directly
`Expr.const targetName []` for a repository constant `targetName`. -/
def requireMirPublicAlias (env : Environment)
    (locals : Std.HashMap Name ConstantInfo)
    (expectedMod aliasName targetName : Name) : IO Unit := do
  let some aliasCi := locals.get? aliasName
    | fail s!"missing required MIR public alias {aliasName}"
  let .defnInfo aliasDef := aliasCi
    | fail s!"expected {aliasName} to be a definition"
  unless aliasDef.hints matches .abbrev do
    fail s!"alias {aliasName} must be an abbrev (ReducibilityHints.abbrev)"
  unless aliasCi.levelParams.isEmpty do
    fail s!"alias {aliasName} must have no universe parameters"
  let aliasOrig ← origin env aliasName
  unless aliasOrig == expectedMod do
    fail (s!"expected {aliasName} to be defined in " ++
      s!"{expectedMod}, found {aliasOrig}")
  unless locals.contains targetName do
    fail s!"missing target {targetName} for alias {aliasName}"
  unless aliasCi.value? true == some (.const targetName []) do
    fail s!"alias {aliasName} must directly alias {targetName}"

/-- Verify that `Trusted.MirAst` and `Trusted.MirSemantics` are loaded as
`.repo (.trusted _)` modules and `Anneal.MirWp` and `Anneal.MirWp.Canaries`
are loaded as `.repo .theory` modules (whenever `requireMirWp` is `true` or any
MIR/`PureLift` module is loaded), that the core weakest-precondition adequacy
and fault-characterization theorems and the Profile v2 execution adequacy
theorem in `Anneal.MirWp` and all 26 non-vacuity and parameter-boundary
canaries in `Anneal.MirWp.Canaries` prove the exact `*Claim` propositions
defined in `Trusted.MirSemantics`, and that the public
`Trusted.{Crate, CrateTheorem, UnitTheorem, CrateV2, CrateTheoremV2,
UnitTheoremV2}` aliases in `Trusted.MirSemantics` directly reference their
canonical `Trusted.MirSemantics.*` declarations. -/
def verifyMirWpCoreTheorems (env : Environment)
    (roles : Std.HashMap Name RepoOrigin)
    (locals : Std.HashMap Name ConstantInfo)
    (requireMirWp : Bool) : IO Unit := do
  if requireMirWp || roles.contains `Anneal.PureLift ||
      roles.contains `Trusted.MirAst ||
      roles.contains `Trusted.MirSemantics ||
      roles.contains `Anneal.MirWp ||
      roles.contains `Anneal.MirWp.Canaries then
    unless roles.get? `Trusted.MirAst matches some (.repo (.trusted _)) do
      fail "missing required trusted module Trusted.MirAst"
    unless roles.get? `Trusted.MirSemantics matches some (.repo (.trusted _)) do
      fail "missing required trusted module Trusted.MirSemantics"
    unless roles.get? `Anneal.MirWp matches some (.repo .theory) do
      fail "missing required theory module Anneal.MirWp"
    unless roles.get? `Anneal.MirWp.Canaries matches some (.repo .theory) do
      fail "missing required theory module Anneal.MirWp.Canaries"
    let semMod := `Trusted.MirSemantics
    let wpMod := `Anneal.MirWp
    let canaryMod := `Anneal.MirWp.Canaries
    requireClaimProof env locals semMod wpMod
      `Trusted.MirSemantics.WpSoundnessClaim
      (some `Anneal.MirWp.wpProg)
      `Anneal.MirWp.wellFormed_and_spec_of_wp
      [`Trusted.MirSemantics.SatisfiesPost, `Trusted.MirSemantics.Diverges,
        `Trusted.MirSemantics.Behavior]
    requireClaimProof env locals semMod wpMod
      `Trusted.MirSemantics.WpFaultSoundnessClaim
      (some `Anneal.MirWp.wpFaultProg)
      `Anneal.MirWp.reaches_fault_and_exclusive_of_wpFault
      [`Trusted.MirSemantics.ReachesResult, `Trusted.MirSemantics.Diverges,
        `Trusted.MirSemantics.WellFormed]
    -- Profile v2 counterpart of `WpSoundnessClaim`: ties `BehaviorV2`,
    -- `DivergesV2`, and `SatisfiesPostV2`, which `SpecsV2.property`
    -- statements use, to the `initStateV2` / `StepV2` transition system.
    requireClaimProof env locals semMod wpMod
      `Trusted.MirSemantics.ExecSoundnessClaimV2
      (some `Anneal.MirWp.execProgV2)
      `Anneal.MirWp.wellFormed_and_spec_of_execV2
      [`Trusted.MirSemantics.SatisfiesPostV2,
        `Trusted.MirSemantics.DivergesV2,
        `Trusted.MirSemantics.BehaviorV2]
    -- Profile v2 `SafeContractV2` / `EffectMaskV2` soundness claim: roots all
    -- six `SafeContractV2` spec-vocabulary declarations in the TCB audit and
    -- ties them to `execProgV2` and `EffectMaskV2.noAbort`.
    requireClaimProof env locals semMod wpMod
      `Trusted.MirSemantics.SafeContractSoundnessClaimV2
      (some `Anneal.MirWp.execProgV2)
      `Anneal.MirWp.safeContract_soundness_of_execV2
      [`Trusted.MirSemantics.EffectMaskV2,
        `Trusted.MirSemantics.EffectMaskV2.noAbort,
        `Trusted.MirSemantics.SafeContractV2,
        `Trusted.MirSemantics.SafeContractV2.post,
        `Trusted.MirSemantics.SatisfiesSafeContractV2,
        `Trusted.MirSemantics.BodySatisfiesSafeContractV2]
    let posClaim := `Trusted.MirSemantics.PositiveCanaryClaim
    let negClaim := `Trusted.MirSemantics.NegativeCanaryClaim
    let widthClaim := `Trusted.MirSemantics.IntWidthBoundaryCanary
    for (claimName, proofName, reqConsts) in [
        (`Trusted.MirSemantics.CanaryPositiveAddAnnealClaim,
          `Anneal.MirWp.canary_positive_add_anneal, [posClaim]),
        (`Trusted.MirSemantics.CanaryPositiveEmptyUnitFnClaim,
          `Anneal.MirWp.canary_positive_empty_unit_fn, [posClaim]),
        (`Trusted.MirSemantics.CanaryPositiveStmtsAndCfAnnealClaim,
          `Anneal.MirWp.canary_positive_stmts_and_cf_anneal, [posClaim]),
        (`Trusted.MirSemantics.CanaryPositiveUnopAnnealClaim,
          `Anneal.MirWp.canary_positive_unop_anneal, [posClaim]),
        (`Trusted.MirSemantics.CanaryPositiveAllBinopsAnnealClaim,
          `Anneal.MirWp.canary_positive_all_binops_anneal, [posClaim]),
        (`Trusted.MirSemantics.CanaryPositiveAllIntWidthsAnnealClaim,
          `Anneal.MirWp.canary_positive_all_int_widths_anneal, [widthClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUbDivZeroAnnealClaim,
          `Anneal.MirWp.canary_negative_ub_div_zero_anneal, [negClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUbSignedRemOverflowI8Claim,
          `Anneal.MirWp.canary_negative_ub_signed_rem_overflow_i8, [negClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUnsupportedAnnealClaim,
          `Anneal.MirWp.canary_negative_unsupported_anneal, [negClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUbAddUncheckedOverflowU32Claim,
          `Anneal.MirWp.canary_negative_ub_add_unchecked_overflow_u32,
          [negClaim, posClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUbShiftUncheckedAtBitwidthAnnealClaim,
          `Anneal.MirWp.canary_negative_ub_shift_unchecked_at_bitwidth_anneal,
          [negClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUbStorageDeadReadAnnealClaim,
          `Anneal.MirWp.canary_negative_ub_storage_dead_read_anneal,
          [negClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUbStorageDeadReturnPlaceAnnealClaim,
          `Anneal.MirWp.canary_negative_ub_storage_dead_return_place_anneal,
          [negClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUbUnreachableAnnealClaim,
          `Anneal.MirWp.canary_negative_ub_unreachable_anneal, [negClaim]),
        (`Trusted.MirSemantics.CanaryNegativeUnsupportedUnsignedNegAnnealClaim,
          `Anneal.MirWp.canary_negative_unsupported_unsigned_neg_anneal,
          [negClaim]),
        (`Trusted.MirSemantics.CanaryPositiveEnumExplicitReprAnnealClaim,
          `Anneal.MirWp.canary_positive_enum_explicit_repr_anneal,
          [posClaim]),
        (`Trusted.MirSemantics.CanaryPositiveZstSingleEnumAnnealClaim,
          `Anneal.MirWp.canary_positive_zst_single_enum_anneal, [posClaim]),
        (
       `Trusted.MirSemantics.CanaryNegativeUbEnumInvalidTagAndUninitAnnealClaim,
          `Anneal.MirWp.canary_negative_ub_enum_invalid_tag_and_uninit_anneal,
          [negClaim]),
        (`Trusted.MirSemantics.CanaryCrateAndBodyVerifiedAnnealClaim,
          `Anneal.MirWp.canary_crate_and_body_verified_anneal,
          [`Trusted.MirSemantics.CrateTheorem,
            `Trusted.MirSemantics.UnitTheorem,
            `Trusted.MirSemantics.BodyVerified]),
        (`Trusted.MirSemantics.CanaryMemoryLifecycleAnnealClaim,
          `Anneal.MirWp.canary_memory_lifecycle_anneal,
          [posClaim, `Trusted.MirSemantics.initState,
            `Trusted.MirSemantics.evalStep,
            `Trusted.MirSemantics.forceAllocation,
            `Trusted.MirSemantics.readBytes]),
        (`Trusted.MirSemantics.CanaryPositiveCharAndCmpAnnealClaim,
          `Anneal.MirWp.canary_positive_char_and_cmp_anneal,
          [posClaim, `Trusted.MirSemantics.mkBinOpProg,
            `Trusted.MirAst.BinOp.cmp,
            `Trusted.MirAst.MirTy.char,
            `Trusted.MirSemantics.charVal,
            `Trusted.MirSemantics.mkCmpDiscriminantProg,
            `Trusted.MirSemantics.progCharSwitch]),
        (`Trusted.MirSemantics.CanaryNegativeCharAndCmpAnnealClaim,
          `Anneal.MirWp.canary_negative_char_and_cmp_anneal,
          [negClaim, `Trusted.MirSemantics.progInvalidCharConstUb,
            `Trusted.MirSemantics.progInvalidCharSwitchCaseUb,
            `Trusted.MirSemantics.mkBinOpProg,
            `Trusted.MirAst.BinOp.cmp,
            `Trusted.MirSemantics.mkUnOpProg]),
        (`Trusted.MirSemantics.CanaryPositiveOverflowOpsAnnealClaim,
          `Anneal.MirWp.canary_positive_overflow_ops_anneal,
          [posClaim, `Trusted.MirSemantics.mkBinOpProg,
            `Trusted.MirSemantics.overflowPairTy,
            `Trusted.MirAst.BinOp.addWithOverflow,
            `Trusted.MirAst.BinOp.subWithOverflow,
            `Trusted.MirAst.BinOp.mulWithOverflow]),
        (`Trusted.MirSemantics.CanaryPositiveIntToIntCastAnnealClaim,
          `Anneal.MirWp.canary_positive_int_to_int_cast_anneal,
          [posClaim, `Trusted.MirSemantics.mkIntToIntCastProg,
            `Trusted.MirAst.MirTy.char,
            `Trusted.MirSemantics.charVal]),
        (`Trusted.MirSemantics.CanaryNegativeIntToIntCastAnnealClaim,
          `Anneal.MirWp.canary_negative_int_to_int_cast_anneal,
          [negClaim, `Trusted.MirSemantics.mkIntToIntCastProg,
            `Trusted.MirAst.MirTy.char,
            `Trusted.MirSemantics.progCastUninitSourceUb]),
        (`Trusted.MirSemantics.CanaryContractAnnealClaim,
          `Anneal.MirWp.canary_contract_anneal,
          [`Trusted.MirSemantics.EffectMask.totalNormal,
            `Trusted.MirSemantics.EffectMask.partialAnyExit,
            `Trusted.MirSemantics.FnContract,
            `Trusted.MirSemantics.decodeScalar,
            `Trusted.MirSemantics.scalarAsInt,
            `Trusted.MirSemantics.BodyContractSatisfied,
            `Trusted.MirSemantics.ContractPreInhabited,
            `Trusted.MirSemantics.ContractSignature,
            `Trusted.MirSemantics.bodyMatchesContractSignature,
            `Trusted.MirSemantics.ContractEntry,
            `Trusted.MirSemantics.ContractSpecs,
            `Trusted.MirSemantics.contractEntryRbLookup,
            `Trusted.MirSemantics.UnitTheorem])] do
      requireClaimProof env locals semMod canaryMod claimName none proofName
        reqConsts
    for (aliasName, targetName) in [
        (`Trusted.Crate, `Trusted.MirSemantics.Crate),
        (`Trusted.CrateTheorem, `Trusted.MirSemantics.CrateTheorem),
        (`Trusted.UnitTheorem, `Trusted.MirSemantics.UnitTheorem),
        (`Trusted.CrateV2, `Trusted.MirSemantics.CrateV2),
        (`Trusted.CrateTheoremV2, `Trusted.MirSemantics.CrateTheoremV2),
        (`Trusted.UnitTheoremV2, `Trusted.MirSemantics.UnitTheoremV2)] do
      requireMirPublicAlias env locals semMod aliasName targetName

/-- Execute Phase 2 (`"audit"`) on the compiled `.olean` environment `env`. -/
def audit (j : Json) (env : Environment) (foundation : Array Name)
    (trusted : Array Name) (theory : Array Name)
    (expectedIsMod : Std.HashMap Name Bool := {}) : IO Json := do
  validateGraph j env
  let axiomPolicy ← field (α := Array (String × String)) j "axioms"
  let roles ← buildRepoOrigins j foundation trusted theory
  let (locals, pairedUnsafeRecs, extraNames, alternateProofs, altRoots) ←
    verifyAndCollectLocals env roles
  checkDeclarationEdges env roles locals RepoOrigin.edgeViolation?
  let arts ← artifacts j
  for m in env.header.modules, data in env.header.moduleData do
    if let some (modRole@(.repo srcRole)) := roles.get? m.module then
      if let some expected := expectedIsMod.get? m.module then
        validateTargetModuleIsModuleConsistency m.module data.isModule expected
      let privConsts := data.constants.foldl
        (init := ({} : Std.HashMap Name ConstantInfo))
        fun acc ci => acc.insert ci.name ci
      let (ov, oleanParts, irParts) ←
        collectModuleCompilerOverridesAndParts env arts m.module
      validateCompanionOleanParts env m.module data privConsts oleanParts
        "inventory" "declaration" ""
      rejectForbiddenCompilerOverrides ov s!" in {m.module}" true
      validateRepoAliases env (oleanParts ++ irParts) roles
        RepoOrigin.edgeViolation? m.module srcRole modRole
  validateRepoAutoParamAndMeta env roles
    (fun r => r matches .repo _) (fun r => r == .repo .theory)
    (fun r => r == .foundation)
  let requireMirWp := (j.getObjValAs? Bool "requireMirWp").toOption.getD true
  verifyMirWpCoreTheorems env roles locals requireMirWp
  let inventory ← locals.foldM (init := #[]) fun acc cName ci => do
    let (orig, cRole) ← constProvenance env roles cName
    match cRole with
    | .repo (.trusted tier) =>
      let deps := (← declarationEdges ci).toArray.qsort Name.lt
      return acc.push <| Json.mkObj [
        ("name", toJson cName), ("module", toJson orig),
        ("kind", toJson (kind ci)), ("trustStatus", toJson tier.render),
        ("dependencies", toJson deps)]
    | .foundation | .repo .theory => return acc
  let mut allLocalRoots := locals.fold (init := altRoots) fun acc n _ => n :: acc
  for ci in alternateProofs do
    allLocalRoots := ci.name :: (← declarationEdges ci).toList ++ allLocalRoots
  let provenance := constProvenance env roles
  let onVisit (n _m : Name) (_role : RepoOrigin) (ci : ConstantInfo) : IO Unit := do
    if pairedUnsafeRecs.contains n || !isCEnv ci then
      fail s!"{pairedHelperLabel n} {n} cannot be referenced logically"
  let (allAxioms, allVisited) ←
    closure (lookupConst env) provenance axiomPolicy allLocalRoots onVisit
  -- Replay repository constants through the kernel against only the locked
  -- foundation (`loadExts := false`).
  let base ← importEnv j foundation
  discard <| replayOntoBase base locals alternateProofs
  return Json.mkObj [
    ("graph", graph env), ("declarations", .arr inventory),
    ("kernelDeclarations", toJson inventory.size),
    ("replayedDeclarations", toJson locals.size),
    ("checkedAlternateProofs", toJson alternateProofs.size),
    ("compilerOnlyNames", toJson extraNames.size),
    ("reachableDeclarations", toJson allVisited.size),
    ("axioms", toJson allAxioms), ("replay", toJson true)]

/-! ## Phase 3: Pass 2 MIR correspondence and `lean-miri` cone audit -/

/-- Classify every loaded module in `env.header.modules` into `CorrOrigin`,
verifying that `foundation`, `sysrootFoundation`, `trusted`, `theory`, and
`vendorMiri` are pairwise disjoint, that all required modules (`foundation`,
`trusted`, `theory`, and `vendorMiri`) are loaded, and that any additional
sysroot `Init.*`, `Std.*`, or `Lean.*` module imported by `vendorMiri` belongs
to the `sysrootFoundation` allowlist whose `.olean*` artifacts `anneal-audit`
verified against `LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256`.

The `Lean.*` root must be admitted as a whole: several modules in the
`Miri.Interpreter.ExecutionMachine` closure (for example `Miri.Memory.InitMask`
and `Miri.TreeBorrows.TreeState`) `import Lean`, which loads the entire `Lean`
package from the pinned toolchain. Admission only classifies these modules;
`closureCorr` rejects any `unsafe` or `partial` constant that the
correspondence cone reaches, and `verifyAndCollectCorrLocals` rejects any of
their constants in the reserved `Trusted` or `Anneal` namespaces. -/
def classifyCorrModulesWithTiers (j : Json) (env : Environment)
    (foundation trusted theory vendorMiri : Array Name)
    (tierMap : Std.HashMap Name TrustTier) :
    IO (Std.HashMap Name CorrOrigin) := do
  let sysrootFoundation ← names j "sysrootFoundation"
  let roles0 := foundation.foldl (init := ({} : Std.HashMap Name CorrOrigin))
    fun acc m => acc.insert m .foundation
  let roles1 ← trusted.foldlM (init := roles0) fun acc m => do
    let some tier := tierMap.get? m
      | fail s!"missing trust tier for Trusted module {m}"
    insertRole acc m (.repo (.trusted tier))
  let roles2 ← theory.foldlM (init := roles1) fun acc m =>
    insertRole acc m (.repo .theory)
  let roles3 ← vendorMiri.foldlM (init := roles2) fun acc m =>
    insertRole acc m .vendorMiri
  let loadedMods : NameSet :=
    .ofList (env.header.modules.toList.map (·.module))
  for (reqMod, _) in roles3 do
    unless loadedMods.contains reqMod do
      fail s!"missing required module {reqMod} in correspondence environment"
  let roles4 ← sysrootFoundation.foldlM (init := roles3) fun acc m =>
    insertRole acc m .sysrootFoundation
  for m in env.header.modules do
    unless roles4.contains m.module do
      fail s!"foreign module {m.module} in correspondence environment"
  return roles4

/-- Classify Pass 2 modules using `moduleTiers` from the compiled `.olean`
audit request (`classifyCorrModulesWithTiers`). -/
def classifyCorrModules (j : Json) (env : Environment)
    (foundation trusted theory vendorMiri : Array Name) :
    IO (Std.HashMap Name CorrOrigin) := do
  let tierMap ← parseModuleTiers j trusted
  classifyCorrModulesWithTiers j env foundation trusted theory vendorMiri tierMap

/-- Return `true` if `n` is `sorryAx` or one of the `Init.Core`
compiler-reflection primitives whose use trusts the Lean compiler and runtime
interpreter instead of the standalone kernel. -/
def isForbiddenVendorRef (n : Name) : Bool :=
  n == `sorryAx ||
  n == `Lean.ofReduceBool ||
  n == `Lean.ofReduceNat ||
  n == `Lean.trustCompiler ||
  n == `Lean.reduceBool ||
  n == `Lean.reduceNat

/-- Return the first forbidden vendor constant (`sorryAx` or a compiler
reflection primitive) directly referenced in `ci`'s type, value (including
`opaque` definitions), or recursor rules, if any. -/
def constantFindForbiddenVendorRef? (ci : ConstantInfo) : Option Name :=
  let findInExpr (e : Expr) : Option Name :=
    match e.find? fun
      | .const n _ => isForbiddenVendorRef n
      | _ => false with
    | some (.const n _) => some n
    | _ => none
  match findInExpr ci.type with
  | some n => some n
  | none =>
    match (ci.value? (allowOpaque := true)).bind findInExpr with
    | some n => some n
    | none =>
      match ci with
      | .recInfo v => v.rules.findSome? fun r => findInExpr r.rhs
      | _ => none

/-- Reject any external (`.sysrootFoundation` or `.vendorMiri`) constant `n`
declared in the reserved `Trusted` or `Anneal` root namespaces (after stripping
`_root_` and private prefixes). -/
def validateExternalNamespace (modName : Name) (n : Name) : IO Unit := do
  let userName := stripRootAndPrivatePrefixes n
  if hasMalformedRootOrPrivate userName then
    fail s!"invalid external constant identifier {n} in {modName}"
  let root := userName.getRoot
  if root == `Trusted || root == `Anneal then
    fail (s!"external module {modName} cannot declare constant " ++
      s!"{n} in reserved {root} namespace")

/-- Validate `.olean` header imports (`CorrOrigin.importViolation?`), `.repo`
declarations, `.foundation` / `.sysrootFoundation` inventory and alternate-edge
reconciliation (`checkExternalAlternates`), and `.vendorMiri` declarations in
the correspondence environment, returning
`(repoLocals, corrLocals, vendorLocals)`.

- `repoLocals` contains all constants from Pass 1 and Pass 2 `.repo` modules.
- `corrLocals` contains the subset defined in `corrModules`
  (`trusted/correspondence/` and `correspondence/`).
- `vendorLocals` contains all unique `.vendorMiri` declarations for standalone
  kernel replay.

`.vendorMiri` and `.sysrootFoundation` modules are outside repository
`"preflight"`, so this rejects any constant they declare in the reserved
`Trusted` or `Anneal` root namespaces. For every `.vendorMiri` constant, it
also checks inventory and origin integrity, rejects `axiom`, `unsafe`, quotient
primitives, missing bodies, direct `sorryAx` references, and direct
compiler-reflection references (`Lean.ofReduceBool`, `Lean.ofReduceNat`,
`Lean.trustCompiler`, `Lean.reduceBool`, `Lean.reduceNat`), permits identical
sibling-module `.thmInfo` duplicates (lazily synthesized equation or
`congr_simp` lemmas), and verifies completeness across
`env.checked.get.constants`. -/
def verifyAndCollectCorrLocals (env : Environment)
    (roles : Std.HashMap Name CorrOrigin) (corrModules : NameSet) :
    IO (Std.HashMap Name ConstantInfo × Std.HashMap Name ConstantInfo ×
      Std.HashMap Name ConstantInfo × Array ConstantInfo ×
      Array ConstantInfo × Std.HashMap Name Name × List Name) := do
  let allMatchers := collectAllMatchers env
  let storedRoles := buildStoredRoleMap env roles
  let mut repoLocals : Std.HashMap Name ConstantInfo := {}
  let mut corrLocals : Std.HashMap Name ConstantInfo := {}
  let mut vendorLocals : Std.HashMap Name ConstantInfo := {}
  let mut foundationOrigSeen : NameSet := {}
  let mut sysrootOrigSeen : NameSet := {}
  let mut vendorOrigSeen : NameSet := {}
  let mut pairedUnsafeRecs : Std.HashMap Name Name := {}
  let mut alternateProofs : Array ConstantInfo := #[]
  let mut vendorAlternateProofs : Array ConstantInfo := #[]
  let mut altRoots : List Name := []
  for m in env.header.modules, data in env.header.moduleData do
    let some role := roles.get? m.module
      | fail s!"foreign module {m.module}"
    checkHeaderImports roles m.module role data CorrOrigin.importViolation?
    match role with
    | .foundation =>
      verifyModuleHeaderInventory m.module data "inventory" "declaration"
      let modConsts : NameSet := .ofList data.constNames.toList
      for ci in data.constants do
        let (orig, origRole) ← constProvenance env roles ci.name
        let stored ← lookupConst env ci.name "stored declaration"
        unless origRole == .foundation do
          fail s!"inventory origin mismatch {ci.name}"
        if orig == m.module then
          foundationOrigSeen := foundationOrigSeen.insert ci.name
        let (nextVendorAlts, nextRepoAlts, nextAltRoots) ←
          recordCorrExternalAlternates env roles storedRoles .foundation
            .foundation stored ci vendorAlternateProofs alternateProofs altRoots
        vendorAlternateProofs := nextVendorAlts
        alternateProofs := nextRepoAlts
        altRoots := nextAltRoots
      for n in data.extraConstNames do
        let (_, origRole) ← constProvenance env roles n
        unless origRole == .foundation do
          fail s!"IR helper provenance mismatch {n}"
        checkExtraConstNoCheckedCollision env modConsts n
    | .sysrootFoundation =>
      verifyModuleHeaderInventory m.module data "inventory" "declaration"
      let modConsts : NameSet := .ofList data.constNames.toList
      for ci in data.constants do
        validateExternalNamespace m.module ci.name
        let (orig, origRole) ← constProvenance env roles ci.name
        let stored ← lookupConst env ci.name "stored declaration"
        unless origRole == .foundation || origRole == .sysrootFoundation ||
            origRole matches .repo _ do
          fail s!"inventory origin mismatch {ci.name}"
        if orig == m.module then
          sysrootOrigSeen := sysrootOrigSeen.insert ci.name
        -- Keep `.repo` origRole here so `replayCorrAndVendor` fails with its
        -- unconditional `"shadows vendor/sysroot declaration"` error even when
        -- `replayRepo = false`.
        if origRole matches .repo _ then
          alternateProofs := alternateProofs ++ (← inventoryAlternates stored ci)
        else
          let (nextVendorAlts, nextRepoAlts, nextAltRoots) ←
            recordCorrExternalAlternates env roles storedRoles .sysrootFoundation
              origRole stored ci vendorAlternateProofs alternateProofs altRoots
          vendorAlternateProofs := nextVendorAlts
          alternateProofs := nextRepoAlts
          altRoots := nextAltRoots
      for n in data.extraConstNames do
        let (_, origRole) ← constProvenance env roles n
        unless origRole == .foundation || origRole == .sysrootFoundation do
          fail s!"IR helper provenance mismatch {n}"
        checkExtraConstNoCheckedCollision env modConsts n
    | .vendorMiri =>
      verifyModuleHeaderInventory m.module data "inventory" "declaration"
      let modConsts : NameSet := .ofList data.constNames.toList
      for ci in data.constants do
        validateExternalNamespace m.module ci.name
        let (orig, origRole) ← constProvenance env roles ci.name
        unless origRole == .vendorMiri do
          fail s!"inventory origin mismatch {ci.name}"
        let stored ← lookupConst env ci.name "stored declaration"
        if orig == m.module then
          unless sameConstantShape stored ci do
            fail s!"stored declaration differs from inventory {ci.name}"
        else
          unless sameRealizedThmHeader stored ci do
            fail s!"duplicate declaration {ci.name}"
        if ci.isAxiom then
          fail (s!"vendor Miri module {m.module} cannot declare axiom " ++
            s!"{ci.name}")
        if ci.isUnsafe then
          if isPairedCtorIdxImpl env m.module ci then
            pairedUnsafeRecs := pairedUnsafeRecs.insert ci.name
              (match ci.name with | .str p "_impl" => p | n => n)
            continue
          fail (s!"vendor Miri module {m.module} cannot declare unsafe " ++
            s!"constant {ci.name}")
        if ci matches .quotInfo _ then
          fail s!"unexpected quotient primitive {ci.name} in {m.module}"
        -- Defensive invariant check: on Lean 4.34.1 `hasValue true` holds iff
        -- `(value? true).isSome`, and stripped bodies become axioms rejected
        -- by `ci.isAxiom` above.
        if ci.hasValue true && (ci.value? true).isNone then
          fail s!"missing stored body {ci.name}"
        if let some badRef := constantFindForbiddenVendorRef? ci then
          if badRef == `sorryAx then
            fail (s!"vendor Miri module {m.module} constant {ci.name} " ++
              "references sorryAx")
          else
            fail (s!"vendor Miri module {m.module} constant {ci.name} " ++
              s!"references forbidden compiler primitive {badRef}")
        if orig == m.module then
          vendorOrigSeen := vendorOrigSeen.insert ci.name
        match vendorLocals.get? ci.name with
        | some prev =>
          unless sameRealizedThmHeader prev ci do
            fail s!"duplicate declaration {ci.name}"
          vendorAlternateProofs := vendorAlternateProofs ++
            (← inventoryAlternates prev ci)
          for dep in ← declarationEdges ci do
            let (depOrig, depRole) ← constProvenance env roles dep
            if let some msg :=
                CorrOrigin.edgeViolation? ci.name .vendorMiri dep depOrig depRole then
              fail msg
        | none =>
          vendorLocals := vendorLocals.insert ci.name ci
      for n in data.extraConstNames do
        checkExtraConstNoCheckedCollision env modConsts n
    | .repo srcRole =>
      let isTrustedConst := constHasRole env roles
        (fun r => r matches .repo (.trusted _))
      let isFoundationConst := constHasRole env roles
        (fun r => r == .foundation || r == .sysrootFoundation)
      let (nextLocals, nextPaired, _, nextAlts, nextAltRoots) ←
        collectRepoModuleConstants env allMatchers roles isTrustedConst
          isFoundationConst
          (fun r => !(r matches .vendorMiri))
          CorrOrigin.edgeViolation? m.module srcRole role data repoLocals
          pairedUnsafeRecs {} alternateProofs altRoots
      repoLocals := nextLocals
      pairedUnsafeRecs := nextPaired
      alternateProofs := nextAlts
      altRoots := nextAltRoots
      if corrModules.contains m.module then
        for ci in data.constants do
          unless pairedUnsafeRecs.contains ci.name do
            if repoLocals.contains ci.name then
              corrLocals := corrLocals.insert ci.name ci
  for (n, _) in vendorLocals do
    unless vendorOrigSeen.contains n do
      fail s!"inventory origin mismatch {n}"
  for (n, _) in env.checked.get.constants do
    let (orig, origRole) ← constProvenance env roles n
    match origRole with
    -- Defense in depth: `verifyModuleHeaderInventory` plus the `.foundation`
    -- and `.sysrootFoundation` `extraConstNames` kernel checks above already
    -- reject any `.olean` constant in `env.checked.get` omitted from its
    -- origin module's `constants`.
    | .foundation =>
      unless foundationOrigSeen.contains n do
        fail s!"uninventoried foundation constant {n}"
    | .sysrootFoundation =>
      validateExternalNamespace orig n
      unless sysrootOrigSeen.contains n do
        fail s!"uninventoried sysroot constant {n}"
    | .vendorMiri =>
      unless vendorLocals.contains n || pairedUnsafeRecs.contains n do
        fail s!"uninventoried vendor Miri constant {n}"
    | .repo _ =>
      unless repoLocals.contains n || pairedUnsafeRecs.contains n do
        fail s!"uninventoried constant {n}"
  return (repoLocals, corrLocals, vendorLocals, alternateProofs,
    vendorAlternateProofs, pairedUnsafeRecs, altRoots)

/-- Traverse the transitive constant-level dependency cone starting from
`pending` in the Pass 2 environment, verifying via `closure` that:

- No reachable constant is `unsafe` or `isPartial`.
- No reachable `.vendorMiri` constant is `.opaqueInfo` (guaranteeing that none
  of the 24 `partial def` JSON parser helpers in `Miri.Input.*` is reachable).
- Every reachable axiom belongs to `axioms`. -/
def closureCorr (env : Environment)
    (roles : Std.HashMap Name CorrOrigin)
    (axioms : Array (String × String))
    (pending : List Name) : IO (Array Name × NameSet) := do
  let provenance := constProvenance env roles
  let onVisit (n m : Name) (role : CorrOrigin) (ci : ConstantInfo) :
      IO Unit := do
    if ci.isUnsafe || ci.isPartial then
      fail (s!"unsafe/partial constant {n} from {m} in correspondence " ++
        "dependency cone")
    if role == .vendorMiri && (ci matches .opaqueInfo _) then
      fail (s!"opaque/partial vendor Miri constant {n} from {m} in " ++
        "correspondence dependency cone")
  closure (lookupConst env) provenance axioms pending onVisit

/-- Verify the 36-root `Miri.Interpreter.ExecutionMachine` transitive
dependency cone under `closureCorr`, starting with
`Miri.Interpreter.ExecutionMachine.step` and
`Miri.Interpreter.ExecutionMachine.AllowedStep`. -/
def verifyMiriExecutionMachineCone (env : Environment)
    (roles : Std.HashMap Name CorrOrigin)
    (axiomPolicy : Array (String × String)) : IO (Array Name × NameSet) :=
  closureCorr env roles axiomPolicy [
    `Miri.Interpreter.ExecutionMachine.step,
    `Miri.Interpreter.ExecutionMachine.AllowedStep,
    `Miri.Interpreter.ExecutionMachine.withValidation,
    `Miri.Interpreter.ExecutionMachine.stepHooks,
    `Miri.Interpreter.ExecutionMachine.rvalueHooks,
    `Miri.Interpreter.ExecutionMachine.operandHooks,
    `Miri.Interpreter.ExecutionMachine.projectionHooks,
    `Miri.Interpreter.ExecutionMachine.discriminantHooks,
    `Miri.Interpreter.ExecutionMachine.scalarHooks,
    `Miri.Interpreter.Step.step,
    `Miri.Interpreter.Step.evalStatement,
    `Miri.Interpreter.ControlFlow.goToBlock,
    `Miri.Interpreter.ControlFlow.evalTerminator,
    `Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
    `Miri.Interpreter.ExecutionControl.hooks,
    `Miri.Interpreter.MachineHooks.storageLiveDyn,
    `Miri.Interpreter.MachineHooks.storageDead,
    `Miri.Interpreter.OperandMachine.evalOperand,
    `Miri.Interpreter.OperandMachine.evalPlaceToOp,
    `Miri.Interpreter.PlaceMachine.readImmediate,
    `Miri.Interpreter.PlaceMachine.writeMemory,
    `Miri.Interpreter.ValidityVisitor.validatePlace,
    `Miri.Interpreter.ValidityMemory.bind,
    `Miri.Interpreter.evalRvalueIntoPlace,
    `Miri.Interpreter.TerminatorMachine.beforeTerminatorWithChoice,
    `Miri.Interpreter.ScalarOps.binary,
    `Miri.Interpreter.ScalarOps.unary,
    `Miri.Interpreter.IntegerOps.binary,
    `Miri.Interpreter.IntegerOps.binaryBool,
    `Miri.Interpreter.IntegerOps.unary,
    `Miri.Interpreter.Discriminant.readDiscriminant,
    `Miri.Interpreter.Discriminant.discriminantForVariant,
    `Miri.Memory.ScalarInt.truncateFromUInt,
    `Miri.Memory.ScalarInt.tryFromUInt,
    `Miri.Memory.ScalarInt.tryToBool,
    `Miri.Interpreter.evalOperand]

/-- Verify that `claimName` is a `Prop` definition in `Trusted.Correspondence`
referencing every constant in the non-empty `reqConsts` list, and that
`proofName` is a `.thmInfo` theorem in `Anneal.MirCorrespondenceProof` whose
type is `Expr.const claimName []`. -/
def requireCorrClaimProof (env : Environment)
    (corrLocals : Std.HashMap Name ConstantInfo)
    (claimName proofName : Name) (reqConsts : List Name) : IO Unit :=
  requireClaimProof env corrLocals `Trusted.Correspondence
    `Anneal.MirCorrespondenceProof claimName none proofName reqConsts

/-- Verify that all 25 Pass 2 correspondence, choice-coupled, wiring,
`AllowedStep` soundness, byte-codec, and `PurePanicHooks` claims—covering
aggregate and choice-coupled correspondence and fault equivalence,
`ExecutionMachine.step` / `OperandMachine.evalOperand` /
`LocalAccess.evalOperand` `deinitMovedPlace` wiring, `RefStep` soundness for
`RefAllowedStep`, codec round-trip, constructor preservation, uniqueness,
simulation, `Trusted.MirSemantics` byte encoding against `lean-miri`
`Allocation` scalar accesses, and `PurePanicHooksNoInjectionClaim`—are present
in `Trusted.Correspondence`, reference their required semantic definitions (so
replacing any claim with `True` fails CI), and are proved with exact claim-type
equality in `Anneal.MirCorrespondenceProof`. -/
def verifyCorrespondenceClaims (env : Environment)
    (corrLocals : Std.HashMap Name ConstantInfo) : IO Unit := do
  requireCorrClaimProof env corrLocals
    `Trusted.Correspondence.CorrespondenceClaim
    `Anneal.MirCorrespondenceProof.correspondence_claim_holds
    [ `Trusted.MirSemantics.WellFormed,
      `Trusted.Correspondence.RefWellFormed,
      `Trusted.MirSemantics.Behavior,
      `Trusted.Correspondence.RefBehavior,
      `Trusted.MirSemantics.Diverges,
      `Trusted.Correspondence.RefDiverges,
      `Trusted.Correspondence.encodeProg ]
  requireCorrClaimProof env corrLocals
    `Trusted.Correspondence.FaultEquivalenceClaim
    `Anneal.MirCorrespondenceProof.fault_equivalence_claim_holds
    [ `Trusted.MirSemantics.ReachesResult,
      `Trusted.Correspondence.RefReachesOutcome,
      `Trusted.Correspondence.faultToRefOutcome,
      `Trusted.Correspondence.encodeProg ]
  requireCorrClaimProof env corrLocals
    `Trusted.Correspondence.CorrespondenceAtChoicesClaim
    `Anneal.MirCorrespondenceProof.correspondence_at_choices_claim_holds
    [ `Trusted.MirSemantics.WellFormed,
      `Trusted.Correspondence.RefWellFormed,
      `Trusted.Correspondence.RefValidPrefixAtChoices,
      `Trusted.MirSemantics.ValidPrefixAtChoices,
      `Trusted.Correspondence.RefBehaviorAtChoices,
      `Trusted.MirSemantics.BehaviorAtChoices,
      `Trusted.Correspondence.RefDivergesAtChoices,
      `Trusted.MirSemantics.DivergesAtChoices,
      `Trusted.Correspondence.encodeProg ]
  requireCorrClaimProof env corrLocals
    `Trusted.Correspondence.FaultEquivalenceAtChoicesClaim
    `Anneal.MirCorrespondenceProof.fault_equivalence_at_choices_claim_holds
    [ `Trusted.MirSemantics.ReachesResultAtChoices,
      `Trusted.Correspondence.RefReachesOutcomeAtChoices,
      `Trusted.Correspondence.faultToRefOutcome,
      `Trusted.Correspondence.encodeProg ]
  requireCorrClaimProof env corrLocals
    `Trusted.Correspondence.MiriMoveDeinitWiringClaim
    `Anneal.MirCorrespondenceProof.miri_move_deinit_wiring_claim_holds
    [ `Miri.Interpreter.ExecutionMachine.step,
      `Miri.Interpreter.ExecutionMachine.stepHooks,
      `Miri.Interpreter.Step.step,
      `Miri.Interpreter.ExecutionMachine.withValidation,
      `Miri.Interpreter.ExecutionMachine.operandHooks,
      `Miri.Interpreter.OperandMachine.evalOperand,
      `Miri.Interpreter.OperandMachine.evalPlaceToOp,
      `Miri.Interpreter.evalOperand,
      `Miri.Interpreter.MachineHooks.takeLastPendingMoveDeinit,
      `Miri.Interpreter.MachineHooks.recordPendingMoveDeinit,
      `Miri.Interpreter.FnArg.copyFnArg,
      `Miri.Interpreter.Call.deinitInPlaceArg ]
  for (claimName, proofName, reqConsts) in [
      (`Trusted.Correspondence.DecodeProgEncodeProgClaim,
        `Anneal.MirCorrespondenceProof.decodeProg_encodeProg,
        [`Trusted.Correspondence.decodeProg,
          `Trusted.Correspondence.encodeProg]),
      (`Trusted.Correspondence.EncodeProgTypesCanonicalClaim,
        `Anneal.MirCorrespondenceProof.encodeProg_types_canonical,
        [`Trusted.Correspondence.typesAreCanonical,
          `Trusted.Correspondence.encodeProg]),
      (`Trusted.Correspondence.EncodeStmtNoDormantNoopsClaim,
        `Anneal.MirCorrespondenceProof.encodeStmt_no_dormant_noops,
        [`Trusted.Correspondence.encodeStmt]),
      (`Trusted.Correspondence.EncodeRvalueBinaryOpIffClaim,
        `Anneal.MirCorrespondenceProof.encodeRvalue_binaryOp_iff,
        [`Trusted.Correspondence.encodeRvalue,
          `Trusted.Correspondence.encodeOperand]),
      (`Trusted.Correspondence.EncodeRvalueUnaryOpIffClaim,
        `Anneal.MirCorrespondenceProof.encodeRvalue_unaryOp_iff,
        [`Trusted.Correspondence.encodeRvalue,
          `Trusted.Correspondence.encodeOperand]),
      (`Trusted.Correspondence.EncodeStmtAssignIffClaim,
        `Anneal.MirCorrespondenceProof.encodeStmt_assign_iff,
        [`Trusted.Correspondence.encodeStmt,
          `Trusted.Correspondence.encodePlace,
          `Trusted.Correspondence.encodeRvalue]),
      (`Trusted.Correspondence.StateUniqueOfSimulationInvClaim,
        `Anneal.MirCorrespondenceProof.state_unique_of_simulationInv,
        [`Trusted.Correspondence.SimulationInv]),
      (`Trusted.Correspondence.RefStateUniqueOfSimulationInvClaim,
        `Anneal.MirCorrespondenceProof.refState_unique_of_simulationInv,
        [`Trusted.Correspondence.SimulationInv]),
      (`Trusted.Correspondence.InitRefStateSimClaim,
        `Anneal.MirCorrespondenceProof.initRefState_sim,
        [`Trusted.Correspondence.decodeProg,
          `Trusted.MirSemantics.initState,
          `Trusted.Correspondence.initRefState,
          `Trusted.Correspondence.SimulationInv]),
      (`Trusted.Correspondence.EvalRefStepEqClaim,
        `Anneal.MirCorrespondenceProof.evalRefStep_eq,
        [`Trusted.Correspondence.decodeProg,
          `Trusted.Correspondence.evalRefStep,
          `Trusted.Correspondence.stepResultToRefOutcome,
          `Trusted.Correspondence.mapStepRes,
          `Trusted.MirSemantics.evalStep]),
      (`Trusted.Correspondence.SimOfRefStepClaim,
        `Anneal.MirCorrespondenceProof.sim_of_refStep,
        [`Trusted.Correspondence.decodeProg,
          `Trusted.Correspondence.SimulationInv,
          `Trusted.Correspondence.RefStep,
          `Trusted.MirSemantics.Step]),
      (`Trusted.Correspondence.SimOfRefReachesClaim,
        `Anneal.MirCorrespondenceProof.sim_of_refReaches,
        [`Trusted.Correspondence.decodeProg,
          `Trusted.Correspondence.SimulationInv,
          `Trusted.Correspondence.RefReaches,
          `Trusted.MirSemantics.Reaches]),
      (`Trusted.Correspondence.RefWellFormedOfWellFormedClaim,
        `Anneal.MirCorrespondenceProof.refWellFormed_of_wellFormed,
        [`Trusted.MirSemantics.WellFormed,
          `Trusted.Correspondence.RefWellFormed,
          `Trusted.Correspondence.encodeProg]),
      (`Trusted.Correspondence.RefBehaviorOfBehaviorClaim,
        `Anneal.MirCorrespondenceProof.refBehavior_of_behavior,
        [`Trusted.MirSemantics.Behavior,
          `Trusted.Correspondence.RefBehavior,
          `Trusted.Correspondence.encodeProg]),
      (`Trusted.Correspondence.BehaviorOfRefBehaviorClaim,
        `Anneal.MirCorrespondenceProof.behavior_of_refBehavior,
        [`Trusted.Correspondence.RefBehavior,
          `Trusted.MirSemantics.Behavior,
          `Trusted.Correspondence.encodeProg]),
      (`Trusted.Correspondence.BehaviorIffRefBehaviorClaim,
        `Anneal.MirCorrespondenceProof.behavior_iff_refBehavior,
        [`Trusted.MirSemantics.Behavior,
          `Trusted.Correspondence.RefBehavior,
          `Trusted.Correspondence.encodeProg]),
      (`Trusted.Correspondence.DivergesIffRefDivergesClaim,
        `Anneal.MirCorrespondenceProof.diverges_iff_refDiverges,
        [`Trusted.MirSemantics.Diverges,
          `Trusted.Correspondence.RefDiverges,
          `Trusted.Correspondence.encodeProg]),
      (`Trusted.Correspondence.RefStepSoundForAllowedStepClaim,
       `Anneal.MirCorrespondenceProof.refStep_sound_for_allowedStep_holds,
       [`Trusted.Correspondence.RefStep,
         `Trusted.Correspondence.RefAllowedStep,
         `Trusted.Correspondence.refReadReturnVal]),
      (`Trusted.Correspondence.BytesCodecMatchesMiriClaim,
       `Anneal.MirCorrespondenceProof.bytes_codec_matches_miri,
       [`Trusted.MirSemantics.encodeVal,
         `Trusted.MirSemantics.decodeVal,
         `Trusted.MirSemantics.profileTargetEndian,
         `Miri.Memory.Allocation.writeScalar,
         `Miri.Memory.Allocation.getBytesUnchecked,
         `Miri.Memory.Allocation.readScalar,
         `Miri.Memory.Allocation.writeUninit]),
      (`Trusted.Correspondence.PurePanicHooksNoInjectionClaim,
       `Anneal.MirCorrespondenceProof.purePanicHooks_no_injection,
       [`Trusted.Correspondence.PurePanicHooks,
         `Trusted.Correspondence.PurePanicHooks.ofLangItem,
         `Trusted.Correspondence.PurePanicHooks.toMiriHooks,
         `Trusted.Correspondence.PanicLookupError.unsupported,
         `Miri.Interpreter.Panic.Hooks.langItem,
         `Miri.Interpreter.StepError.unsupported,
         `Miri.Interpreter.StepError.undefinedBehavior,
         `Miri.Interpreter.StepError.termination])] do
    requireCorrClaimProof env corrLocals claimName proofName reqConsts

/-- Return `true` when `modName` is an allowlisted `Trusted` module permitted in
the `M_ref` reference evaluator dependency cone (`Trusted.MirAst`,
`Trusted.MirAst.*`, `Trusted.MirModel`, `Trusted.Correspondence`, and
`Trusted.Correspondence.*`). Every other `Trusted` module—including
`Trusted.MirSemantics`, `Trusted.MirSemantics.*`, and any other sibling
`Trusted.*` module—is excluded fail-closed. -/
def isAllowedRefTrustedModule (modName : Name) : Bool :=
  (`Trusted.MirAst).isPrefixOf modName ||
  modName == `Trusted.MirModel ||
  (`Trusted.Correspondence).isPrefixOf modName

/-- Return `true` when `modName` is a `Trusted.Correspondence.*` submodule
belonging to the isolated reference-evaluator layer (every
`Trusted.Correspondence.*` module other than the umbrella
`Trusted.Correspondence` and the bridge module
`Trusted.Correspondence.Simulation`). -/
def isRefEvalSubmodule (modName : Name) : Bool :=
  (`Trusted.Correspondence).isPrefixOf modName &&
  modName != `Trusted.Correspondence &&
  modName != `Trusted.Correspondence.Simulation

/-- Return `true` when `modName` is an allowlisted `Trusted` module permitted in
the transitive import closure of the isolated `M_ref` evaluator submodules:
`Trusted.MirAst*`, `Trusted.MirModel`, or an isolated `Trusted.Correspondence.*`
evaluator submodule itself. Every other `Trusted` module—including `Trusted`,
`Trusted.MirSemantics*`, `Trusted.Correspondence`,
`Trusted.Correspondence.Simulation`, and any sibling `Trusted.*` module—is
excluded fail-closed. -/
def isAllowedRefEvalImportTrustedModule (modName : Name) : Bool :=
  (`Trusted.MirAst).isPrefixOf modName ||
  modName == `Trusted.MirModel ||
  isRefEvalSubmodule modName

/-- Verify that the reference machine `M_ref`
(`Trusted.Correspondence.evalRefStep` and `Trusted.Correspondence.initRefState`)
reaches all 39 required live `vendor/lean-miri` `ExecutionMachine` primitives
plus `PurePanicHooks.toMiriHooks` and `refPurePanicHooks` without relying on
`RefAllowedStep`, that `Trusted.Correspondence.RefAllowedStep` separately
reaches `Miri.Interpreter.ExecutionMachine.AllowedStep`, that every isolated
`Trusted.Correspondence.*` evaluator submodule never directly or transitively
imports any disallowed `Trusted` module (including `Trusted`,
`Trusted.MirSemantics*`, `Trusted.Correspondence`,
`Trusted.Correspondence.Simulation`, or sibling `Trusted.*` modules), that in
a modular correspondence layout `evalRefStep`, `initRefState`,
`RefAllowedStep`, `PurePanicHooks.toMiriHooks`, and `refPurePanicHooks` are all
defined inside those isolated evaluator submodules, that `PurePanicHooks` is an
inductive type with non-empty constructors, that `Panic.Hooks.mk` and
`Unwind.Hooks.mk` are constructed only by `PurePanicHooks.toMiriHooks` (and
allowlisted vendored pass-through wrappers), that `PurePanicHooks.ofLangItem`
and `PurePanicHooks` constructors are isolated, that `StepError.termination`
and `StackError.localExpectedLive` appear only in `evalRefStep` (and its
compiler-generated matcher auxiliaries), that the transitive `.repo` cone of
`[PurePanicHooks.toMiriHooks, refPurePanicHooks]` never references
`StepError.undefinedBehavior`, `StepError.termination`, `StepError.stack`, or
`StackError.localExpectedLive`, and that both the evaluator cone and the
`RefAllowedStep` cone reference only allowlisted `Trusted` modules
(`Trusted.MirAst*`, `Trusted.MirModel`, and `Trusted.Correspondence*`)—never
`Trusted.MirSemantics`, `Trusted.MirSemantics.*`, or any other `Trusted`
module. This enforces closed module-origin isolation across the full `M_anneal`
operational-rule cone rather than a manually curated symbol denylist; human
review of `trusted/correspondence/` and `Trusted.MirModel` remains the semantic
boundary. -/
def verifyRefEvaluatorIndependence (env : Environment)
    (roles : Std.HashMap Name CorrOrigin) (corrModSet : NameSet)
    (axiomPolicy : Array (String × String)) : IO Unit := do
  let mut modIdxMap : Std.HashMap Name Nat := {}
  for i in [:env.header.moduleNames.size] do
    modIdxMap := modIdxMap.insert env.header.moduleNames[i]! i
  let evalMods := (corrModSet.toArray.filter fun modName =>
    match roles[modName]? with
    | some (CorrOrigin.repo (SourceRole.trusted _)) => isRefEvalSubmodule modName
    | _ => false).qsort Name.lt
  for rootMod in evalMods do
    unless modIdxMap.contains rootMod do
      fail s!"reference evaluator module {rootMod} missing from compiled environment"
    let mut visited : NameSet := {}
    let mut queue : List Name := [rootMod]
    while !queue.isEmpty do
      match queue with
      | [] => pure ()
      | cur :: rest =>
        queue := rest
        if !visited.contains cur then
          visited := visited.insert cur
          if let some curIdx := modIdxMap[cur]? then
            for imp in env.header.moduleData[curIdx]!.imports do
              let impMod := imp.module
              if (impMod == `Trusted || (`Trusted).isPrefixOf impMod) &&
                  !isAllowedRefEvalImportTrustedModule impMod then
                let via := if cur == rootMod then "" else s!" (via {cur})"
                fail (s!"reference evaluator module {rootMod} illegally " ++
                  s!"imports disallowed module {impMod}{via}")
              if !visited.contains impMod then
                queue := impMod :: queue
  if !evalMods.isEmpty then
    for sym in [
        `Trusted.Correspondence.evalRefStep,
        `Trusted.Correspondence.initRefState,
        `Trusted.Correspondence.RefAllowedStep,
        `Trusted.Correspondence.PurePanicHooks.toMiriHooks,
        `Trusted.Correspondence.refPurePanicHooks] do
      let (orig, _) ← constProvenance env roles sym
      unless isRefEvalSubmodule orig do
        fail (s!"modular correspondence layout requires reference evaluator " ++
          s!"symbol {sym} to be defined in an isolated evaluator module, " ++
          s!"found {orig}")
  let (_, refCone) ← closureCorr env roles axiomPolicy
    [ `Trusted.Correspondence.evalRefStep,
      `Trusted.Correspondence.initRefState ]
  for reqMiri in [
      `Miri.Interpreter.ExecutionMachine.step,
      `Miri.Interpreter.ExecutionMachine.withValidation,
      `Miri.Interpreter.ExecutionMachine.stepHooks,
      `Miri.Interpreter.ExecutionMachine.rvalueHooks,
      `Miri.Interpreter.ExecutionMachine.operandHooks,
      `Miri.Interpreter.ExecutionMachine.projectionHooks,
      `Miri.Interpreter.ExecutionMachine.discriminantHooks,
      `Miri.Interpreter.ExecutionMachine.scalarHooks,
      `Miri.Interpreter.Step.step,
      `Miri.Interpreter.Step.evalStatement,
      `Miri.Interpreter.ControlFlow.goToBlock,
      `Miri.Interpreter.ControlFlow.evalTerminator,
      `Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
      `Miri.Interpreter.ExecutionControl.hooks,
      `Miri.Interpreter.MachineHooks.storageLiveDyn,
      `Miri.Interpreter.MachineHooks.storageDead,
      `Miri.Interpreter.OperandMachine.evalOperand,
      `Miri.Interpreter.OperandMachine.evalPlaceToOp,
      `Miri.Interpreter.PlaceMachine.readImmediate,
      `Miri.Interpreter.PlaceMachine.writeMemory,
      `Miri.Interpreter.ValidityVisitor.validatePlace,
      `Miri.Interpreter.ValidityMemory.bind,
      `Miri.Interpreter.evalRvalueIntoPlace,
      `Miri.Interpreter.TerminatorMachine.beforeTerminatorWithChoice,
      `Miri.Interpreter.ScalarOps.binary,
      `Miri.Interpreter.ScalarOps.unary,
      `Miri.Interpreter.IntegerOps.binary,
      `Miri.Interpreter.IntegerOps.binaryBool,
      `Miri.Interpreter.IntegerOps.unary,
      `Miri.Interpreter.IntegerOps.binaryChar,
      `Miri.Interpreter.Cast.cast,
      `Miri.Interpreter.IntegerCast.cast,
      `Miri.Interpreter.Discriminant.readDiscriminant,
      `Miri.Interpreter.Discriminant.discriminantForVariant,
      `Miri.Memory.ScalarInt.truncateFromUInt,
      `Miri.Memory.ScalarInt.tryFromUInt,
      `Miri.Memory.ScalarInt.tryToBool,
      `Miri.Memory.ScalarInt.toChar,
      `Miri.Memory.ScalarInt.ofChar] do
    unless refCone.contains reqMiri do
      fail (s!"reference evaluator cone is missing required Miri " ++
        s!"primitive {reqMiri}")
  unless refCone.contains `Trusted.Correspondence.PurePanicHooks.toMiriHooks do
    fail ("reference evaluator cone is missing required panic-hook adapter " ++
      "Trusted.Correspondence.PurePanicHooks.toMiriHooks")
  unless refCone.contains `Trusted.Correspondence.refPurePanicHooks do
    fail ("reference evaluator cone is missing required panic-hook instance " ++
      "Trusted.Correspondence.refPurePanicHooks")
  let (_, allowedStepCone) ← closureCorr env roles axiomPolicy
    [`Trusted.Correspondence.RefAllowedStep]
  unless allowedStepCone.contains `Miri.Interpreter.ExecutionMachine.AllowedStep do
    fail ("RefAllowedStep cone is missing required Miri primitive " ++
      "Miri.Interpreter.ExecutionMachine.AllowedStep")
  let mut combinedCone := refCone
  for n in allowedStepCone.toArray do
    combinedCone := combinedCone.insert n
  let purePanicCtors : List Name ←
    match env.find? `Trusted.Correspondence.PurePanicHooks with
    | some (.inductInfo ii) =>
      if ii.ctors.isEmpty then
        fail ("Trusted.Correspondence.PurePanicHooks must be an inductive " ++
          "type with at least one constructor")
      else
        pure ii.ctors
    | _ =>
      fail ("Trusted.Correspondence.PurePanicHooks must be an inductive " ++
        "type (structure), not a definition or alias")
  -- `terminatorHooks` is the vendored step driver's sole assembly site for
  -- the panic hooks; `stepHooks` reaches them only through it.
  let allowedVendorPanicHooks : List Name :=
    [ `Miri.Interpreter.ExecutionMachine.terminatorHooks,
      `Miri.Interpreter.FunctionCalls.bindUnwind ]
  let (evalRefStepOrig, _) ← constProvenance env roles
    `Trusted.Correspondence.evalRefStep
  let isEvalRefStepAuxName (n : Name) : Bool :=
    match n with
    | .str `Trusted.Correspondence.evalRefStep suffix =>
      isDigitsAfterPrefix "match_" suffix ||
      isDigitsAfterPrefix "_sparseCasesOn_" suffix
    | _ => false
  let sortedRefCone := combinedCone.toArray.qsort Name.lt
  for cName in sortedRefCone do
    let (orig, role) ← constProvenance env roles cName
    match role with
    | .repo (.trusted _) =>
      unless isAllowedRefTrustedModule orig do
        fail (s!"reference evaluator cone illegally references disallowed " ++
          s!"Trusted declaration {cName} (defined in {orig})")
    | _ => pure ()
    match role with
    | .repo _ =>
      let ci ← lookupConst env cName "reference evaluator declaration"
      let deps ← declarationEdges ci
      if cName != `Trusted.Correspondence.PurePanicHooks.toMiriHooks &&
          deps.contains `Miri.Interpreter.Panic.Hooks.mk then
        fail (s!"reference evaluator declaration {cName} illegally constructs " ++
          "Miri.Interpreter.Panic.Hooks.mk outside " ++
          "Trusted.Correspondence.PurePanicHooks.toMiriHooks")
      if cName != `Trusted.Correspondence.PurePanicHooks.toMiriHooks &&
          deps.contains `Miri.Interpreter.Unwind.Hooks.mk then
        fail (s!"reference evaluator declaration {cName} illegally constructs " ++
          "Miri.Interpreter.Unwind.Hooks.mk outside " ++
          "Trusted.Correspondence.PurePanicHooks.toMiriHooks")
      if cName != `Trusted.Correspondence.refPurePanicHooks &&
          cName != `Trusted.Correspondence.PurePanicHooks.ofLangItem &&
          deps.contains `Trusted.Correspondence.PurePanicHooks.ofLangItem then
        fail (s!"reference evaluator declaration {cName} illegally calls " ++
          "Trusted.Correspondence.PurePanicHooks.ofLangItem outside " ++
          "Trusted.Correspondence.refPurePanicHooks")
      if cName != `Trusted.Correspondence.PurePanicHooks.ofLangItem then
        match ci with
        | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
          for ctor in purePanicCtors do
            if deps.contains ctor then
              fail (s!"reference evaluator declaration {cName} illegally " ++
                s!"constructs {ctor} outside " ++
                "Trusted.Correspondence.PurePanicHooks.ofLangItem")
        | _ => pure ()
      if isEvalRefStepAuxName cName && orig != evalRefStepOrig then
        fail (s!"evalRefStep matcher auxiliary {cName} must be defined in the " ++
          s!"same module as Trusted.Correspondence.evalRefStep " ++
          s!"({evalRefStepOrig}), found {orig}")
      let isEvalRefStepDecl : Bool :=
        cName == `Trusted.Correspondence.evalRefStep ||
          (isEvalRefStepAuxName cName && orig == evalRefStepOrig)
      if !isEvalRefStepDecl then
        for dep in deps do
          if isEvalRefStepAuxName dep then
            fail (s!"reference evaluator declaration {cName} illegally calls " ++
              s!"evalRefStep matcher auxiliary {dep} outside " ++
              "Trusted.Correspondence.evalRefStep")
      if !isEvalRefStepDecl &&
          deps.contains `Miri.Interpreter.StepError.termination then
        fail (s!"reference evaluator declaration {cName} illegally references " ++
          "Miri.Interpreter.StepError.termination outside " ++
          "Trusted.Correspondence.evalRefStep")
      if !isEvalRefStepDecl &&
          deps.contains `Miri.Interpreter.StackError.localExpectedLive then
        fail (s!"reference evaluator declaration {cName} illegally references " ++
          "Miri.Interpreter.StackError.localExpectedLive outside " ++
          "Trusted.Correspondence.evalRefStep")
    | .vendorMiri =>
      if cName != `Miri.Interpreter.Panic.Hooks.mk &&
          cName != `Miri.Interpreter.Unwind.Hooks.mk then
        let ci ← lookupConst env cName "vendored Miri reference evaluator declaration"
        match ci with
        | .defnInfo _ =>
          let deps ← declarationEdges ci
          if !allowedVendorPanicHooks.contains cName &&
              (deps.contains `Miri.Interpreter.Panic.Hooks.mk ||
               deps.contains `Miri.Interpreter.Unwind.Hooks.mk) then
            fail (s!"reference evaluator cone illegally reaches vendored Miri " ++
              s!"panic/unwind hook constructor in {cName}")
        | _ => pure ()
    | _ => pure ()
  let whnfStrict (lctx : LocalContext) (e : Expr) (what : String) : IO Expr :=
    match Kernel.whnf env lctx e with
    | .ok r => pure r
    | .error _ => fail s!"kernel WHNF failed while checking {what}"
  let refPanicCi ← lookupConst env `Trusted.Correspondence.refPurePanicHooks
    "reference evaluator panic-hook instance"
  let refPanicTy ← whnfStrict {} refPanicCi.type
    "Trusted.Correspondence.refPurePanicHooks type"
  if refPanicTy.isForall then
    fail ("Trusted.Correspondence.refPurePanicHooks must be a closed nullary " ++
      "PurePanicHooks value (cannot take callback or function parameters)")
  if refPanicTy.getAppFn.constName? != some `Trusted.Correspondence.PurePanicHooks then
    fail ("Trusted.Correspondence.refPurePanicHooks must have WHNF type " ++
      "headed by Trusted.Correspondence.PurePanicHooks")
  let toMiriCi ← lookupConst env `Trusted.Correspondence.PurePanicHooks.toMiriHooks
    "panic-hook adapter"
  let mut curTy := toMiriCi.type
  let mut lctx : LocalContext := {}
  let mut binderIdx : Nat := 0
  let mut purePanicArgs : Nat := 0
  let mut fuel : Nat := 64
  while fuel > 0 do
    fuel := fuel - 1
    let tyWhnf ← whnfStrict lctx curTy
      "Trusted.Correspondence.PurePanicHooks.toMiriHooks type"
    match tyWhnf with
    | .forallE bName bDom bBody bInfo =>
      let domWhnf ← whnfStrict lctx bDom
        s!"Trusted.Correspondence.PurePanicHooks.toMiriHooks binder {bName}"
      match domWhnf with
      | .sort _ => pure ()
      | _ =>
        if domWhnf.getAppFn.constName? == some `Trusted.Correspondence.PurePanicHooks then
          purePanicArgs := purePanicArgs + 1
          if purePanicArgs > 1 then
            fail ("Trusted.Correspondence.PurePanicHooks.toMiriHooks may take " ++
              "at most one Trusted.Correspondence.PurePanicHooks parameter")
        else
          fail ("Trusted.Correspondence.PurePanicHooks.toMiriHooks binder " ++
            s!"{bName} has disallowed domain (only Sort _ or " ++
            "Trusted.Correspondence.PurePanicHooks parameters are permitted)")
      let fv : FVarId := { name := Name.num `_anneal_panic_binder binderIdx }
      binderIdx := binderIdx + 1
      lctx := lctx.mkLocalDecl fv bName bDom bInfo
      curTy := bBody.instantiate1 (.fvar fv)
    | _ =>
      break
  let tailWhnf ← whnfStrict lctx curTy
    "Trusted.Correspondence.PurePanicHooks.toMiriHooks return type"
  if tailWhnf.isForall then
    fail ("Trusted.Correspondence.PurePanicHooks.toMiriHooks exceeded " ++
      "maximum binder inspection depth")
  if tailWhnf.getAppFn.constName? != some `Miri.Interpreter.Panic.Hooks then
    fail ("Trusted.Correspondence.PurePanicHooks.toMiriHooks must have WHNF " ++
      "return type headed by Miri.Interpreter.Panic.Hooks")
  let (_, panicAdapterCone) ← closureCorr env roles axiomPolicy
    [ `Trusted.Correspondence.PurePanicHooks.toMiriHooks,
      `Trusted.Correspondence.refPurePanicHooks ]
  for pName in panicAdapterCone.toArray.qsort Name.lt do
    let (_, pRole) ← constProvenance env roles pName
    match pRole with
    | .repo _ =>
      let ci ← lookupConst env pName "panic-hook adapter declaration"
      let deps ← declarationEdges ci
      if deps.contains `Miri.Interpreter.StepError.undefinedBehavior ||
          deps.contains `Miri.Interpreter.StepError.termination ||
          deps.contains `Miri.Interpreter.StepError.stack ||
          deps.contains `Miri.Interpreter.StackError.localExpectedLive then
        let via :=
          if pName == `Trusted.Correspondence.PurePanicHooks.toMiriHooks then ""
          else s!" (via {pName})"
        fail (s!"Trusted.Correspondence.PurePanicHooks.toMiriHooks illegally " ++
          s!"references StepError.undefinedBehavior, StepError.termination, " ++
          s!"StepError.stack, or StackError.localExpectedLive{via}")
    | _ => pure ()

/-- Execute Pass 2 compile-environment syntactic preflight
(`"correspondence-preflight"`).

Loads the authenticated Pass 2 union compile parser environment (`foundation`,
Pass 1 `trusted`/`theory`, and pinned `vendorMiri` with `loadExts := true`),
checks that every loaded module belongs to the closed `CorrOrigin` partition,
collects every namespace with scoped `ScopedEnvExtension` entries (and all of
their strict prefixes), and parses every `trusted/correspondence/` and
`correspondence/` source file without elaborating it. Unscoped syntax and macro
extensions registered by `Miri.*`, `Lean.*`, and `Std.*` (such as `throwError`
-> `Lean.termThrowError__` and `m!` -> `Lean.termM!_`) parse into their true
`SyntaxNodeKind` and are rejected by the closed allowlist, while any
`namespace` or multi-component declaration entering—or any `open`,
`open ... in`, or `mutual` preamble `open` whose candidate resolutions (across
every prefix of `currNamespace` including root and every conservatively tracked
open namespace, resisting decoy-namespace shadowing in the union environment)
include—a namespace with scoped extensions is rejected before compilation. -/
def preflightCorrespondence (j : Json) (sysrootStr : String)
    (foundation : Array Name) : IO Json := do
  let trusted ← names j "trusted"
  let theory ← names j "theory"
  let vendorMiri ← names j "vendorMiri"
  let sources ← field (α := Array (String × String)) j "sources"
  let foundationSet : NameSet := .ofList foundation.toList
  let expectedIsMod ← parseModuleIsModule j (trusted ++ theory ++ vendorMiri)
  validateCorrSearchPathPreImport sysrootStr foundation {}
  let (baseTiers, reservedBaseModules) ← do
    let baseParserEnv ← importCorrEnv foundation true
    let baseScopedNs ← collectScopedExtensionNamespaces baseParserEnv
    let baseScopedPrefixes := collectScopedNamespacePrefixes baseScopedNs
    inspectPreflightBaseSources j baseScopedNs baseScopedPrefixes
      baseParserEnv foundationSet
  for (m, _) in baseTiers do
    unless trusted.contains m do
      fail s!"extra base preflight source {m} missing from trusted inventory"
  for m in trusted do
    unless baseTiers.contains m do
      fail s!"missing base preflight source for Trusted module {m}"
  validateCorrSearchPathPreImport sysrootStr
    (foundation ++ trusted ++ theory ++ vendorMiri) expectedIsMod
  let env ← importCorrEnv (foundation ++ trusted ++ theory ++ vendorMiri) true
  let baseRoles ← classifyCorrModulesWithTiers j env foundation trusted theory
    vendorMiri baseTiers
  let reservedModules := baseRoles.fold (init := reservedBaseModules)
    fun acc m _ => acc.insert m
  let scopedNamespaces ← collectScopedExtensionNamespaces env
  let scopedPrefixes := collectScopedNamespacePrefixes scopedNamespaces
  let inspected ←
    sources.mapM fun (n, p) =>
      inspectSource scopedNamespaces scopedPrefixes env n.toName p
  checkPreflightTierImports inspected foundationSet baseTiers reservedModules
  return Json.mkObj [("headers", .arr (inspected.map InspectedSource.renderJson))]

/-- Validate `Lean.aliasExtension` entries across all serialized `.olean*` and
`.ir*` parts of a pinned `.vendorMiri` module `m` in Pass 2. -/
def validateVendorAliases (env : Environment)
    (parts : Array (ModuleData × CompactedRegion))
    (roles : Std.HashMap Name CorrOrigin) (m : Name) : IO Unit := do
  for (partData, _) in parts do
    for (aliasName, targetName) in
        partExtEntries Lean.aliasExtension partData do
      let aliasUser := stripRootAndPrivatePrefixes aliasName
      if aliasUser.hasMacroScopes || hasMalformedRootOrPrivate aliasUser then
        fail s!"invalid export alias {aliasName} in {m}"
      validateExternalNamespace m aliasName
      let aliasRoot := aliasUser.getRoot
      if kernelAcceleratedNames.contains aliasUser ||
          reservedKernelRoots.contains aliasRoot ||
          reservedRepoTargetDeclRoots.contains aliasRoot then
        fail (s!"vendor Miri module {m} cannot export alias {aliasName} " ++
          s!"in reserved kernel namespace {aliasRoot}")
      let (targetOrig, targetRole) ← constProvenance env roles targetName
      if let some msg := CorrOrigin.edgeViolation? aliasName .vendorMiri
          targetName targetOrig targetRole then
        fail msg
      let targetCi ← lookupConst env targetName "exported target"
      let approvedAxiom :=
        (targetName == ``propext && targetOrig == `Init.Core) ||
        ((targetName == ``Classical.choice || targetName == ``Quot.sound) &&
          targetOrig == `Init.Prelude)
      if targetName == `sorryAx ||
          [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler,
           `Lean.reduceBool, `Lean.reduceNat].contains targetName ||
          targetCi.isUnsafe || (targetCi.isAxiom && !approvedAxiom) then
        fail (s!"disallowed vendor Miri export target {targetName} " ++
          s!"in {m}")

/-- Collect validated `.repo`, correspondence, and `.vendorMiri` inventories
from the full Pass 2 environment in a dedicated scope so `env` can be released
before constructing the clean sysroot replay base under `-M8192`. -/
def collectCorrEnv (j : Json) (sysrootStr : String)
    (foundation allTrusted allTheory vendorMiri : Array Name)
    (corrModSet : NameSet)
    (expectedIsMod : Std.HashMap Name Bool := {}) :
    IO (Std.HashMap Name CorrOrigin × Std.HashMap Name ConstantInfo ×
      Std.HashMap Name ConstantInfo × Std.HashMap Name ConstantInfo ×
      Array ConstantInfo × Array ConstantInfo × Std.HashMap Name Name ×
      List Name × Array Name) := do
  validateCorrSearchPathPreImport sysrootStr
    (foundation ++ allTrusted ++ allTheory ++ vendorMiri) expectedIsMod
  let env ← importCorrEnv (foundation ++ allTrusted ++ allTheory ++ vendorMiri)
  let roles ← classifyCorrModules j env foundation allTrusted
    allTheory vendorMiri
  let (repoLocals, corrLocals, vendorLocals, repoAlternateProofs,
      vendorAlternateProofs, pairedUnsafeRecs, repoAltRoots) ←
    verifyAndCollectCorrLocals env roles corrModSet
  checkDeclarationEdges env roles repoLocals CorrOrigin.edgeViolation?
  for (_, ci) in repoLocals do
    for dep in ← declarationEdges ci do
      if pairedUnsafeRecs.contains dep then
        fail s!"{pairedHelperLabel dep} {dep} cannot be referenced logically"
  for dep in repoAltRoots do
    if pairedUnsafeRecs.contains dep then
      fail s!"{pairedHelperLabel dep} {dep} cannot be referenced logically"
  for m in env.header.modules, data in env.header.moduleData do
    match roles.get? m.module with
    | some (modRole@(.repo srcRole)) =>
      if let some expected := expectedIsMod.get? m.module then
        validateTargetModuleIsModuleConsistency m.module data.isModule expected
      let privConsts := data.constants.foldl
        (init := ({} : Std.HashMap Name ConstantInfo))
        fun acc ci => acc.insert ci.name ci
      let (ov, oleanParts, irParts) ←
        collectModuleCompilerOverridesAndParts env {} m.module
      validateCompanionOleanParts env m.module data privConsts oleanParts
        "inventory" "declaration" ""
      rejectForbiddenCompilerOverrides ov s!" in {m.module}" true
      validateRepoAliases env (oleanParts ++ irParts) roles
        CorrOrigin.edgeViolation? m.module srcRole modRole
    | some .vendorMiri =>
      if let some expected := expectedIsMod.get? m.module then
        validateTargetModuleIsModuleConsistency m.module data.isModule expected
      let privConsts := data.constants.foldl
        (init := ({} : Std.HashMap Name ConstantInfo))
        fun acc ci => acc.insert ci.name ci
      let (ov, oleanParts, irParts) ←
        collectModuleCompilerOverridesAndParts env {} m.module
      validateCompanionOleanParts env m.module data privConsts oleanParts
        "inventory" "declaration" ""
      rejectForbiddenCompilerOverrides ov s!" in {m.module}" true
        (allowInit := true)
      validateVendorAliases env (oleanParts ++ irParts) roles m.module
    | _ => pure ()
  validateRepoAutoParamAndMeta env roles
    (fun r => r matches .repo _) (fun r => r == .repo .theory)
    (fun r => r == .foundation)
  let sysrootBaseMods := env.header.modules.filterMap fun m =>
    match roles.get? m.module with
    | some .foundation | some .sysrootFoundation => some m.module
    | _ => none
  let vendorReplayLocals :=
    vendorLocals.fold (init := ({} : Std.HashMap Name ConstantInfo))
      fun acc n ci =>
        if ci.isPartial then acc else acc.insert n ci
  return (roles, repoLocals, corrLocals, vendorReplayLocals,
    repoAlternateProofs, vendorAlternateProofs, pairedUnsafeRecs, repoAltRoots,
    sysrootBaseMods)

/-- Initialize `Lean.searchPathRef` from `leanSysroot` and explicit staged
directories `sp`, ignoring ambient `LEAN_PATH` (which is used only to bootstrap
the precompiled `TrustedBoundary.olean` module). -/
def initHermeticSearchPath (leanSysroot : System.FilePath)
    (sp : SearchPath := ∅) : IO Unit := do
  searchPathRef.set (sp ++ (← getBuiltinSearchPath leanSysroot))

/-- Replay every non-`isPartial` `.vendorMiri` declaration from scratch onto a
clean `baseEnv` containing strictly the authenticated `.foundation` and
`.sysrootFoundation` modules (dropping repository and vendor directories from
the search path), then—whenever `replayRepo` is `true`—replay all `.repo`
declarations (Pass 1 + Pass 2 correspondence) directly onto that replayed
vendor kernel environment.

Returns `(miriReplayed, corrReplayed)`, counted from the kernel environments
that `Kernel.Environment.replay` returns rather than from the request:

- `miriReplayed` counts the `vendorReplayLocals` declarations present in the
  replayed vendor environment.
- `corrReplayed` counts the `corrLocals` declarations that were passed to the
  repository replay (through `repoLocals`) and are present in its result. It is
  `0` when `replayRepo` is `false`; otherwise it must equal `corrLocals.size`,
  so the `"correspondenceReplay"` report flag derived from it cannot claim a
  correspondence replay that never ran.

Compiler-generated `isPartial` (`*._unsafe_rec`) codegen helpers are omitted
from `vendorReplayLocals` (matching `Kernel.Environment.replay`), so any
reference to them from a replayed declaration fails kernel replay with
`unknown constant`. -/
def replayCorrAndVendor (sysrootStr : String)
    (roles : Std.HashMap Name CorrOrigin) (sysrootBaseMods : Array Name)
    (vendorReplayLocals repoLocals corrLocals : Std.HashMap Name ConstantInfo)
    (vendorAlternateProofs repoAlternateProofs : Array ConstantInfo)
    (replayRepo : Bool) : IO (Nat × Nat) := do
  initHermeticSearchPath sysrootStr
  let baseEnv ← importCorrEnv sysrootBaseMods
  for m in baseEnv.header.modules do
    match roles.get? m.module with
    | some .foundation | some .sysrootFoundation => pure ()
    | _ =>
      fail s!"unexpected non-sysroot module {m.module} in vendor replay base"
  for (n, _) in vendorReplayLocals do
    if (baseEnv.checked.get.find? n).isSome then
      fail s!"vendor Miri constant {n} shadows sysroot declaration"
  let replayedVendor ← replayKernelEnv baseEnv.toKernelEnv vendorReplayLocals
    "vendor Miri kernel replay failed"
  checkAlternateProofs replayedVendor vendorAlternateProofs
  let miriReplayed :=
    vendorReplayLocals.fold (init := (0 : Nat)) fun acc n _ =>
      if (replayedVendor.find? n).isSome then acc + 1 else acc
  for (n, _) in repoLocals do
    if (replayedVendor.find? n).isSome then
      fail s!"repository constant {n} shadows vendor/sysroot declaration"
  if !replayRepo then
    return (miriReplayed, 0)
  let replayedRepo ← replayKernelEnv replayedVendor repoLocals
    "correspondence kernel replay failed"
  checkAlternateProofs replayedRepo repoAlternateProofs
  let corrReplayed :=
    corrLocals.fold (init := (0 : Nat)) fun acc n _ =>
      if repoLocals.contains n && (replayedRepo.find? n).isSome then acc + 1
      else acc
  unless corrReplayed == corrLocals.size do
    fail (s!"correspondence kernel replay covered {corrReplayed} of " ++
      s!"{corrLocals.size} correspondence declarations")
  return (miriReplayed, corrReplayed)

/-- Verify the 36-root `Miri.Interpreter.ExecutionMachine` cone and—when
Pass 2 correspondence modules are present—all 25 correspondence, choice-coupled,
wiring, `AllowedStep` soundness, byte-codec, and `PurePanicHooks` claims,
reference-evaluator independence, and the correspondence dependency cone in a
dedicated scope. -/
def verifyCorrConesAndClaims
    (foundation allTrusted allTheory vendorMiri : Array Name)
    (roles : Std.HashMap Name CorrOrigin)
    (corrLocals : Std.HashMap Name ConstantInfo) (corrModSet : NameSet)
    (repoAltRoots : List Name) (repoAlternateProofs : Array ConstantInfo)
    (vendorAlternateProofs : Array ConstantInfo)
    (axiomPolicy : Array (String × String)) :
    IO (Array Name × Nat × Array Name × Nat) := do
  let env ← importCorrEnv (foundation ++ allTrusted ++ allTheory ++ vendorMiri)
  let (miriAxioms, miriVisited) ←
    verifyMiriExecutionMachineCone env roles axiomPolicy
  let mut vendorAltRoots : List Name := []
  for ci in vendorAlternateProofs do
    vendorAltRoots := ci.name :: (← declarationEdges ci).toList ++ vendorAltRoots
  let (miriAxioms, miriVisited) ←
    if vendorAltRoots.isEmpty then
      pure (miriAxioms, miriVisited)
    else do
      let (altAxioms, altVisited) ←
        closureCorr env roles axiomPolicy vendorAltRoots
      let mergedAxioms :=
        (NameSet.ofList (miriAxioms.toList ++ altAxioms.toList)).toArray.qsort
          Name.lt
      let mergedVisited := miriVisited ++ altVisited
      pure (mergedAxioms, mergedVisited)
  if corrModSet.isEmpty then
    return (miriAxioms, miriVisited.size, #[], 0)
  verifyCorrespondenceClaims env corrLocals
  verifyRefEvaluatorIndependence env roles corrModSet axiomPolicy
  let mut corrRoots := corrLocals.fold (init := repoAltRoots) fun acc n _ => n :: acc
  for ci in repoAlternateProofs do
    corrRoots := ci.name :: (← declarationEdges ci).toList ++ corrRoots
  let (corrAxioms, corrVisited) ←
    closureCorr env roles axiomPolicy corrRoots
  return (miriAxioms, miriVisited.size, corrAxioms, corrVisited.size)

/-- Execute Phase 3 (`"correspondence-audit"`) on the Pass 2 correspondence
and `lean-miri` closure environment.

Pass 2 replays EVERY non-`isPartial` `.vendorMiri` declaration across all 183
compiled closure modules from scratch through the
standalone Lean kernel onto the authenticated `.foundation` +
`.sysrootFoundation` base on every run (cold build and warm cache hit alike),
and then replays all repository declarations (including
`trusted/correspondence/` and `correspondence/`) directly on top of that
replayed vendor kernel environment. Only the authenticated toolchain sysroot
modules (verified against `foundation-lock.json` and
`LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256`) are trusted without replay.

The report derives `"miriReplayedDeclarations"`,
`"correspondenceReplayedDeclarations"`, and `"correspondenceReplay"` (`true`
iff the replayed correspondence count is positive) from the counts that
`replayCorrAndVendor` takes from the replayed kernel environments, so
`anneal-audit` can fail closed when correspondence replay is skipped. -/
def auditCorrespondence (j : Json) (sysrootStr : String)
    (spRaw : Array String) (foundation : Array Name) : IO Json := do
  let baseTrusted ← names j "trusted"
  let corrTrusted ← names j "corrTrusted"
  let baseTheory ← names j "theory"
  let corrTheory ← names j "corrTheory"
  let vendorMiri ← names j "vendorMiri"
  let axiomPolicy ← field (α := Array (String × String)) j "axioms"
  let allTrusted := baseTrusted ++ corrTrusted
  let allTheory := baseTheory ++ corrTheory
  let corrModSet : NameSet := .ofList (corrTrusted.toList ++ corrTheory.toList)
  let expectedIsMod ←
    parseModuleIsModule j (allTrusted ++ allTheory ++ vendorMiri)
  let (roles, repoLocals, corrLocals, vendorReplayLocals, repoAlternateProofs,
      vendorAlternateProofs, _pairedUnsafeRecs, repoAltRoots, sysrootBaseMods) ←
    collectCorrEnv j sysrootStr foundation allTrusted allTheory vendorMiri
      corrModSet expectedIsMod
  let (miriReplayed, corrReplayed) ←
    replayCorrAndVendor sysrootStr roles sysrootBaseMods vendorReplayLocals
      repoLocals corrLocals vendorAlternateProofs repoAlternateProofs
      (!corrModSet.isEmpty)
  -- Restore the Pass 2 search path dropped during sysroot-only vendor replay.
  initHermeticSearchPath sysrootStr (spRaw.toList.map System.FilePath.mk)
  let (miriAxioms, miriVisitedSize, corrAxioms, corrVisitedSize) ←
    verifyCorrConesAndClaims foundation allTrusted allTheory vendorMiri roles
      corrLocals corrModSet repoAltRoots repoAlternateProofs
      vendorAlternateProofs axiomPolicy
  return Json.mkObj [
    ("miriReplay", toJson true),
    ("miriReplayedDeclarations", toJson miriReplayed),
    ("miriClosureReachableDeclarations", toJson miriVisitedSize),
    ("miriClosureAxioms", toJson miriAxioms),
    ("correspondenceReplay", toJson (decide (corrReplayed > 0))),
    ("correspondenceDeclarations", toJson corrLocals.size),
    ("correspondenceReplayedDeclarations", toJson corrReplayed),
    ("correspondenceReachableDeclarations", toJson corrVisitedSize),
    ("correspondenceAxioms", toJson corrAxioms)]

end TrustedBoundary
