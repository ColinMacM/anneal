-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Trusted.Framework
public import Trusted.Framework.Link
public import Anneal.Framework.AssuranceConservation
public import Anneal.Framework.ExtensibleLink
public import Anneal.Framework.LinkDag
public import Anneal.Ffi.UnwindCatch

public section

/-!
# Unwind-Catching Stub-Discharge Bridge (`Anneal.Framework.UnwindCatchLink`)

Zero-TCB Pass-1 linking bridge over `Trusted.Framework`,
`Trusted.Framework.Link`, and `Anneal.Ffi.UnwindCatch` discharging a
non-unwinding caller `AssumedStub` (`noUnwind = true`) against a potentially
unwinding `VerifiedEntry` (`noUnwind = false`) through
`Anneal.Ffi.UnwindCatch.simConvWithUnwindCatch` and
`Anneal.Ffi.UnwindCatch.caughtCalleeContract`.

Every definition and proof uses exhaustive constructor matching (`0`
`._unsafe_rec`, `0` `_sparseCasesOn`, `axioms ⊆ [propext]`).
-/

namespace Anneal.Framework.UnwindCatchLink

open Trusted.Framework Anneal.Framework.ExtensibleLink
open Anneal.Framework.LinkDag Anneal.Ffi.UnwindCatch

/-- Return-validity predicate lifted over `TerminalOutcome RB MB` for
`stubDischarged_withUnwindCatch`: normal returns require `calleeReturnValid`,
unwinds require `calleeMemValid`, and aborts are excluded (`False`). -/
@[expose] def caughtReturnValid {RB MB : Type}
    (calleeReturnValid : RB → MB → Prop) (calleeMemValid : MB → Prop)
    (outB : TerminalOutcome RB MB) (mb : MB) : Prop :=
  match outB with
  | .returned rb mb' => mb' = mb ∧ calleeReturnValid rb mb
  | .unwound mb'     => mb' = mb ∧ calleeMemValid mb
  | .aborted _       => False

/-- Bridge theorem discharging a `noUnwind = true` caller stub `s` against a
potentially unwinding callee entry `e` (`e.contract.effects.noUnwind = false`)
through `simConvWithUnwindCatch` and `caughtCalleeContract`: every normal
callee return transfers via `base.relReturn`, every callee unwind transfers as
a caught error return via `catchRetRel`, and every callee abort transfers via
`base.relAbort`. -/
theorem stubDischarged_withUnwindCatch
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String)
    (catchRetRel : Frame → MB → RA → MA → Prop)
    (callerStubIsUnsafe calleeIsUnsafe : Bool)
    (callerEntryDom : QA → Prop)
    (callerReturnValid : RA → MA → Prop)
    (callerMemValid : MA → Prop)
    (calleeEntryDom : QB → Prop)
    (calleeReturnValid : RB → MB → Prop)
    (calleeMemValid : MB → Prop)
    (s : AssumedStub SigA QA RA MA)
    (e : VerifiedEntry SigB QB RB MB)
    (hId : s.identity = e.identity)
    (hAbi : base.abiCompat s.sig e.sig = true)
    (hTerm : s.contract.effects.terminates = true →
      e.contract.effects.terminates = true)
    (hNoAbt : s.contract.effects.noAbort = true →
      e.contract.effects.noAbort = true)
    (hTransfer :
      ∀ qa : QA,
        callerEntryDom qa →
        s.contract.effectiveSafetyPre callerStubIsUnsafe qa →
        (∃ frame qb, base.relQuery frame qa qb) ∧
        (∀ frame qb,
          base.relQuery frame qa qb →
          calleeEntryDom qb ∧
          e.contract.effectiveBehaviorPre calleeIsUnsafe qb ∧
          (∀ rb mb,
            calleeReturnValid rb mb →
            e.contract.postReturn qb rb mb →
            (∃ ra ma, base.relReturn frame rb mb ra ma) ∧
            (∀ ra ma,
              base.relReturn frame rb mb ra ma →
              callerReturnValid ra ma ∧
              (s.contract.behaviorPre qa → s.contract.postReturn qa ra ma))) ∧
          (e.contract.effects.noUnwind = false →
            ∀ mb,
              calleeMemValid mb →
              e.contract.postUnwind qb mb →
              (∃ ra ma, catchRetRel frame mb ra ma) ∧
              (∀ ra ma,
                catchRetRel frame mb ra ma →
                callerReturnValid ra ma ∧
                (s.contract.behaviorPre qa → s.contract.postReturn qa ra ma))) ∧
          (e.contract.effects.noAbort = false →
            ∀ mb,
              calleeMemValid mb →
              e.contract.postAbort qb mb →
              (∃ ma, base.relAbort frame mb ma) ∧
              (∀ ma,
                base.relAbort frame mb ma →
                callerMemValid ma ∧
                (s.contract.behaviorPre qa → s.contract.postAbort qa ma))))) :
    StubDischargedByVerifiedCallee
      (simConvWithUnwindCatch base adapterConvId catchRetRel)
      callerStubIsUnsafe calleeIsUnsafe
      callerEntryDom callerReturnValid callerMemValid
      calleeEntryDom
      (caughtReturnValid calleeReturnValid calleeMemValid)
      calleeMemValid
      s
      { identity         := e.identity
        sig              := e.sig
        contract         := caughtCalleeContract e.contract
        requireInhabited := e.requireInhabited } := by
  refine ⟨hId, hAbi, ⟨hTerm, (fun _ => rfl), hNoAbt⟩, ?_⟩
  intro qa hDomA hSafeA
  have hT := hTransfer qa hDomA hSafeA
  refine ⟨hT.1, ?_⟩
  intro frame qb hRelQ
  have hQ := hT.2 frame qb hRelQ
  refine ⟨hQ.1, hQ.2.1, ?_, ?_, hQ.2.2.2.2⟩
  · intro outB mb hValidB hPostB
    cases outB with
    | returned rb mb' =>
      have hRet := hQ.2.2.1 rb mb hValidB.2 hPostB.2
      refine ⟨?_, ?_⟩
      · cases hRet.1 with
        | intro ra hRa =>
          cases hRa with
          | intro ma hMa =>
            exact ⟨ra, ma, hValidB.1, hMa⟩
      · intro ra ma hRelR
        exact hRet.2 ra ma hRelR.2
    | unwound mb' =>
      have hUnw := hQ.2.2.2.1 hPostB.1 mb hValidB.2 hPostB.2.2
      refine ⟨?_, ?_⟩
      · cases hUnw.1 with
        | intro ra hRa =>
          cases hRa with
          | intro ma hMa =>
            exact ⟨ra, ma, hValidB.1, hMa⟩
      · intro ra ma hRelR
        exact hUnw.2 ra ma hRelR.2
    | aborted _ =>
      cases hValidB
  · intro hNoUnwFalse
    cases hNoUnwFalse

/-- Lift raw callee outcomes `TerminalOutcome RB MB` into return-tagged
outcomes `TerminalOutcome (TerminalOutcome RB MB) MB` prior to applying
`producesWithUnwindCatch`. -/
@[expose] def liftOutcomeRet {RB MB : Type} :
    TerminalOutcome RB MB → TerminalOutcome (TerminalOutcome RB MB) MB
  | .returned rb mb => .returned (.returned rb mb) mb
  | .unwound mb     => .unwound mb
  | .aborted mb     => .aborted mb

/-- Collision-free attributed profile ID for `modelWithUnwindCatch`: uses
`AssuranceConservation.boundaryProfileId MB0.profileId adapterId`, which is
unconditionally non-empty (`boundaryProfileId_nonEmpty`) and distinct from
`MB0.profileId` (`boundaryProfileId_ne_base`), so `dedupGaps` can never merge
the adapter disclosure into `MB0`'s own `.unbridgedSemantics MB0.profileId`
gap even when `adapterId = MB0.profileId` or `adapterId = ""`. -/
@[expose] def unwindCatchModelProfileId {ProgB BodyB SigB QB RB MB_Mem : Type}
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String) : String :=
  AssuranceConservation.boundaryProfileId MB0.profileId adapterId

/-- Lift a callee `ExecutionModel` `MB0` through `producesWithUnwindCatch`
(translating `.unwound m` to `.returned (.unwound m) m` while tagging normal
returns as `.returned (.returned rb mb) mb` and preserving `.aborted m`
unchanged), paired with `caughtReturnValid`.

Because the unwind-catching outcome wrapper is a Pass-1 adapter not certified
by a Pass-2 correspondence proof, `modelWithUnwindCatch` unconditionally
downgrades `oracleGrade` to
`.unbridged (unwindCatchModelProfileId MB0 adapterId)`, sets
`profileId := unwindCatchModelProfileId MB0 adapterId`, and appends
`.unbridgedSemantics (unwindCatchModelProfileId MB0 adapterId)` to `modelGaps`.
Because `unwindCatchModelProfileId MB0 adapterId ≠ MB0.profileId`
(`modelWithUnwindCatch_profileId_ne_base`), the adapter gap can never collide
with `MB0`'s own unbridged gap under `dedupGaps`. -/
@[expose] def modelWithUnwindCatch {ProgB BodyB SigB QB RB MB_Mem : Type}
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String) :
    ExecutionModel ProgB BodyB SigB QB (TerminalOutcome RB MB_Mem) MB_Mem :=
  let profId := unwindCatchModelProfileId MB0 adapterId
  { profileId        := profId
    oracleGrade      := .unbridged profId
    programAdmitted  := MB0.programAdmitted
    bodyAdmitted     := MB0.bodyAdmitted
    isPartialScope   := MB0.isPartialScope
    bodyAt           := MB0.bodyAt
    uniqueIdentities := MB0.uniqueIdentities
    bodyIdentity     := MB0.bodyIdentity
    bodyIsUnsafe     := MB0.bodyIsUnsafe
    bodyIsExternal   := MB0.bodyIsExternal
    bodyMatchesSig   := MB0.bodyMatchesSig
    modelGaps        :=
      MB0.modelGaps ++ [.unbridgedSemantics profId]
    requiredGaps     := MB0.requiredGaps
    claimShapeGaps   := MB0.claimShapeGaps
    entryDom         := MB0.entryDom
    returnValid      := fun b =>
      caughtReturnValid (MB0.returnValid b) MB0.memValid
    memValid         := MB0.memValid
    execForBody      := MB0.execForBody
    wellFormed       := MB0.wellFormed
    produces         :=
      producesWithUnwindCatch
        (fun p q o => ∃ raw, MB0.produces p q raw ∧ o = liftOutcomeRet raw)
        (fun m => TerminalOutcome.unwound m)
        (fun m => m)
    diverges         := MB0.diverges
    faultsUB         := MB0.faultsUB
    hasUnsafeCall    := MB0.hasUnsafeCall
    callSafetyAt     := MB0.callSafetyAt }

private theorem mem_append_left_uc {α : Type} {x : α} {ys : List α} :
    ∀ {xs : List α}, x ∈ xs → x ∈ xs ++ ys
  | [], h => by cases h
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_append_left_uc h)

private theorem mem_append_right_uc {α : Type} {x : α} {ys : List α}
    (hy : x ∈ ys) : ∀ (xs : List α), x ∈ xs ++ ys
  | [] => hy
  | _ :: tl => List.Mem.tail _ (mem_append_right_uc hy tl)

private theorem mem_of_mem_append_uc {α : Type} {x : α} {ys : List α} :
    ∀ {xs : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], h => Or.inr h
  | _ :: _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: _, List.Mem.tail _ h =>
    match mem_of_mem_append_uc h with
    | Or.inl hL => Or.inl (List.Mem.tail _ hL)
    | Or.inr hR => Or.inr hR

/-- `modelWithUnwindCatch` never retains a bridged grade (`.forwardSim` or
`.biFaultEquiv`), even when `MB0.oracleGrade` was bridged. -/
theorem modelWithUnwindCatch_never_bridged
    {ProgB BodyB SigB QB RB MB_Mem : Type}
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterProfileId oid : String) :
    (modelWithUnwindCatch MB0 adapterProfileId).oracleGrade ≠
      .forwardSim oid ∧
    (modelWithUnwindCatch MB0 adapterProfileId).oracleGrade ≠
      .biFaultEquiv oid :=
  ⟨fun h => OracleGrade.noConfusion h, fun h => OracleGrade.noConfusion h⟩

/-- `modelWithUnwindCatch` unconditionally includes
`.unbridgedSemantics (unwindCatchModelProfileId MB0 adapterId)` in
`modelGaps`. -/
theorem modelWithUnwindCatch_discloses_adapter
    {ProgB BodyB SigB QB RB MB_Mem : Type}
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String) :
    .unbridgedSemantics (unwindCatchModelProfileId MB0 adapterId) ∈
      (modelWithUnwindCatch MB0 adapterId).modelGaps :=
  mem_append_right_uc (List.Mem.head _) MB0.modelGaps

/-- The wrapped model's `profileId` never collides with `MB0.profileId`, even
when `adapterId = MB0.profileId` or `adapterId = ""`, preventing `dedupGaps`
from merging the adapter's gap into `MB0`'s own unbridged disclosure. -/
theorem modelWithUnwindCatch_profileId_ne_base
    {ProgB BodyB SigB QB RB MB_Mem : Type}
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String) :
    (modelWithUnwindCatch MB0 adapterId).profileId ≠ MB0.profileId :=
  AssuranceConservation.boundaryProfileId_ne_base MB0.profileId adapterId

/-- The wrapped model's `profileId` is unconditionally non-empty (`≠ ""`). -/
theorem modelWithUnwindCatch_profileId_nonEmpty
    {ProgB BodyB SigB QB RB MB_Mem : Type}
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String) :
    (modelWithUnwindCatch MB0 adapterId).profileId ≠ "" :=
  AssuranceConservation.boundaryProfileId_nonEmpty MB0.profileId adapterId

/-- `modelWithUnwindCatch` preserves `ModelTotal` anti-vacuity from `MB0`. -/
theorem modelWithUnwindCatch_preserves_modelTotal
    {ProgB BodyB SigB QB RB MB_Mem : Type}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    (adapterProfileId : String)
    (hTot : ModelTotal MB0) :
    ModelTotal (modelWithUnwindCatch MB0 adapterProfileId) := by
  intro prog defId body q hProg hAt hAdm hNotExt hDom hWf
  cases hTot prog defId body q hProg hAt hAdm hNotExt hDom hWf with
  | inr hDiv => exact Or.inr hDiv
  | inl hProdEx =>
    cases hProdEx with
    | intro raw hProd =>
      exact Or.inl
        ⟨withUnwindCatch (fun m => TerminalOutcome.unwound m) (fun m => m)
           (liftOutcomeRet raw),
         liftOutcomeRet raw, ⟨raw, hProd, rfl⟩, rfl⟩

/-- Lift a `VerifiedEntry` `e` via `caughtCalleeContract`. -/
@[expose] def caughtVerifiedEntry {SigB QB RB MB_Mem : Type}
    (e : VerifiedEntry SigB QB RB MB_Mem) :
    VerifiedEntry SigB QB (TerminalOutcome RB MB_Mem) MB_Mem :=
  { identity         := e.identity
    sig              := e.sig
    contract         := caughtCalleeContract e.contract
    requireInhabited := e.requireInhabited }

/-- Transport theorem connecting `producesWithUnwindCatch` to
`caughtCalleeContract`: any verified callee entry (`BodySatisfiesEntry MB0`)
lifts directly to
`BodySatisfiesEntry (modelWithUnwindCatch MB0 adapterProfileId)` for
`caughtVerifiedEntry e` (and any gap superset `gaps'`). -/
theorem bodySatisfiesEntry_modelWithUnwindCatch
    {ProgB BodyB SigB QB RB MB_Mem : Type}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    (adapterProfileId : String)
    {prog : ProgB} {defId : Nat} {gaps gaps' : List DisclosedGap}
    {body : BodyB} {e : VerifiedEntry SigB QB RB MB_Mem}
    (hSub : ∀ g, g ∈ gaps → g ∈ gaps')
    (hEntry : BodySatisfiesEntry MB0 prog defId gaps body e) :
    BodySatisfiesEntry (modelWithUnwindCatch MB0 adapterProfileId)
      prog defId gaps' body (caughtVerifiedEntry e) := by
  refine ⟨hEntry.1, hEntry.2.1, hEntry.2.2.1,
          (fun g hG => hSub g (hEntry.2.2.2.1 g hG)),
          hEntry.2.2.2.2.1, ?_, ?_⟩
  · intro q hDom hBeh
    have hQ := hEntry.2.2.2.2.2.1 q hDom hBeh
    refine ⟨hQ.1, ?_, ?_, ?_⟩
    · intro outB m hProd
      cases hProd with
      | intro lifted hBoth =>
        cases hBoth.1 with
        | intro raw hRaw =>
          have hEq := hBoth.2
          rw [hRaw.2] at hEq
          cases raw with
          | returned r0 m0 =>
            dsimp only [liftOutcomeRet, withUnwindCatch] at hEq
            injection hEq with hOut hM
            rw [hOut, hM]
            have hRet := hQ.2.1 r0 m0 hRaw.1
            exact ⟨⟨rfl, hRet.1⟩, ⟨rfl, hRet.2⟩⟩
          | unwound m0 =>
            dsimp only [liftOutcomeRet, withUnwindCatch] at hEq
            injection hEq with hOut hM
            rw [hOut, hM]
            have hUnw := hQ.2.2.1 m0 hRaw.1
            exact ⟨⟨rfl, hUnw.1⟩, ⟨hUnw.2.1, rfl, hUnw.2.2⟩⟩
          | aborted m0 =>
            dsimp only [liftOutcomeRet, withUnwindCatch] at hEq
            cases hEq
    · intro m hProd
      cases hProd with
      | intro lifted hBoth =>
        exact False.elim
          (withUnwindCatch_never_unwound (fun m' => TerminalOutcome.unwound m')
            (fun m' => m') lifted m hBoth.2.symm)
    · intro m hProd
      cases hProd with
      | intro lifted hBoth =>
        cases hBoth.1 with
        | intro raw hRaw =>
          have hEq := hBoth.2
          rw [hRaw.2] at hEq
          cases raw with
          | returned _ _ =>
            dsimp only [liftOutcomeRet, withUnwindCatch] at hEq
            cases hEq
          | unwound _ =>
            dsimp only [liftOutcomeRet, withUnwindCatch] at hEq
            cases hEq
          | aborted m0 =>
            dsimp only [liftOutcomeRet, withUnwindCatch] at hEq
            injection hEq with hM
            rw [hM]
            exact hQ.2.2.2 m0 hRaw.1
  · cases hEntry.2.2.2.2.2.2 with
    | inl hInh => exact Or.inl hInh
    | inr hWaiv => exact Or.inr ⟨hWaiv.1, hSub _ hWaiv.2⟩

private theorem hasPanicGap_append_unbridged (adapterProfileId : String) :
    ∀ (gs : List DisclosedGap),
      hasPanicRuntimeAbstractionGap
        (gs ++ [.unbridgedSemantics adapterProfileId]) =
      hasPanicRuntimeAbstractionGap gs
  | [] => rfl
  | g :: tl => by
    cases g with
    | unbridgedSemantics _          => exact hasPanicGap_append_unbridged adapterProfileId tl
    | callerRawPtrAliasing _        => exact hasPanicGap_append_unbridged adapterProfileId tl
    | callerNestedRefAliasing _     => exact hasPanicGap_append_unbridged adapterProfileId tl
    | callerMemoryThreadIsolation _ => exact hasPanicGap_append_unbridged adapterProfileId tl
    | configuredReferenceScope _    => exact hasPanicGap_append_unbridged adapterProfileId tl
    | assumedExternalCallee _       => exact hasPanicGap_append_unbridged adapterProfileId tl
    | waivedInhabitation _          => exact hasPanicGap_append_unbridged adapterProfileId tl
    | selectedUnitScope             => exact hasPanicGap_append_unbridged adapterProfileId tl
    | rawLegacySpec                 => exact hasPanicGap_append_unbridged adapterProfileId tl
    | unverifiedDownstream _        => exact hasPanicGap_append_unbridged adapterProfileId tl
    | targetProfileScope _          => exact hasPanicGap_append_unbridged adapterProfileId tl
    | panicRuntimeAbstraction _     => rfl

private theorem map_caught_identities {SigB QB RB MB_Mem : Type} :
    ∀ (es : List (VerifiedEntry SigB QB RB MB_Mem)),
      (List.foldr (fun e acc => caughtVerifiedEntry e :: acc) [] es).map
        VerifiedEntry.identity =
      es.map VerifiedEntry.identity
  | [] => rfl
  | hd :: tl => by
    change hd.identity ::
      (List.foldr (fun e acc => caughtVerifiedEntry e :: acc) [] tl).map
        VerifiedEntry.identity =
      hd.identity :: tl.map VerifiedEntry.identity
    rw [map_caught_identities tl]

private theorem mem_caught_entries_inv {SigB QB RB MB_Mem : Type} :
    ∀ {es : List (VerifiedEntry SigB QB RB MB_Mem)}
      {e' : VerifiedEntry SigB QB (TerminalOutcome RB MB_Mem) MB_Mem},
      e' ∈ List.foldr (fun e acc => caughtVerifiedEntry e :: acc) [] es →
      ∃ e, e ∈ es ∧ e' = caughtVerifiedEntry e
  | [], _, hMem => by cases hMem
  | hd :: tl, e', hMem => by
    cases hMem with
    | head _ => exact ⟨hd, List.Mem.head _, rfl⟩
    | tail _ hTl =>
      have ⟨e, hE, hEq⟩ := mem_caught_entries_inv hTl
      exact ⟨e, List.Mem.tail _ hE, hEq⟩

/-- Lift a stub-free, refutation-free `EnvelopeTheorem` over `MB0` into an
`EnvelopeTheorem` over `modelWithUnwindCatch MB0 adapterId`, appending the
collision-free `.unbridgedSemantics (unwindCatchModelProfileId MB0 adapterId)`
entry to the gap ledger so the Pass-1 adapter is unconditionally disclosed
without colliding with `MB0.profileId`. -/
theorem envelopeTheorem_modelWithUnwindCatch
    {ProgB BodyB SigB QB RB MB_Mem : Type}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    (adapterId : String)
    {prog : ProgB}
    {entries : List (VerifiedEntry SigB QB RB MB_Mem)}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    (hLicensed : ∀ cs, cs ∈ shapes →
      (OracleGrade.unbridged
        (unwindCatchModelProfileId MB0 adapterId)).licenses cs = true)
    (hEnv : EnvelopeTheorem
      (mkEnvelope MB0 prog entries [] [] shapes gaps)) :
    EnvelopeTheorem
      (mkEnvelope (modelWithUnwindCatch MB0 adapterId) prog
        (List.foldr (fun e acc => caughtVerifiedEntry e :: acc) [] entries)
        [] [] shapes
        (gaps ++ [.unbridgedSemantics
          (unwindCatchModelProfileId MB0 adapterId)])) := by
  have hCommon := hEnv.1
  have hSub : ∀ g, g ∈ gaps →
      g ∈ gaps ++ [.unbridgedSemantics
        (unwindCatchModelProfileId MB0 adapterId)] :=
    fun _ hG => mem_append_left_uc hG
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
  · refine ⟨AssuranceConservation.boundaryProfileId_nonEmpty MB0.profileId
              adapterId,
            hCommon.2.1, hCommon.2.2.1, hCommon.2.2.2.1,
            (fun hP => hSub _ (hCommon.2.2.2.2.1 hP)),
            ⟨rfl, mem_append_right_uc (List.Mem.head _) gaps⟩, ?_, ?_⟩
    · intro cs hCs
      exact ⟨hLicensed cs hCs,
        fun g hG => hSub g ((hCommon.2.2.2.2.2.2.1 cs hCs).2 g hG)⟩
    · intro g hG
      cases mem_of_mem_append_uc hG with
      | inl hM0 => exact hSub g (hCommon.2.2.2.2.2.2.2 g hM0)
      | inr hAd =>
        cases hAd with
        | head _ => exact mem_append_right_uc (List.Mem.head _) gaps
        | tail _ hNil => cases hNil
  · intro e' hMem'
    have ⟨e, hE, hEq⟩ := mem_caught_entries_inv hMem'
    subst hEq
    have hSh := hEnv.2.1 e hE
    refine ⟨hSh.1, ?_⟩
    rw [hasPanicGap_append_unbridged
      (unwindCatchModelProfileId MB0 adapterId) gaps]
    exact hSh.2
  · rw [map_caught_identities entries]
    exact hEnv.2.2.1
  · intro e' hMem'
    have ⟨e, hE, hEq⟩ := mem_caught_entries_inv hMem'
    subst hEq
    have ⟨defId, body, hAt, hSat⟩ := hEnv.2.2.2.1 e hE
    exact ⟨defId, body, hAt,
      bodySatisfiesEntry_modelWithUnwindCatch adapterId hSub hSat⟩
  · have hLast := hEnv.2.2.2.2.2.2
    have hSafetyEq :
        entriesSafetyPre
          (List.foldr (fun e acc => caughtVerifiedEntry e :: acc) [] entries) =
        entriesSafetyPre entries := by
      funext id q
      apply propext
      refine ⟨?_, ?_⟩
      · intro ⟨e', hMem', hId', hPre'⟩
        have ⟨e, hE, hEq⟩ := mem_caught_entries_inv hMem'
        subst hEq
        exact ⟨e, hE, hId', hPre'⟩
      · intro ⟨e, hE, hId, hPre⟩
        have hMemCaught : ∀ (xs : List (VerifiedEntry SigB QB RB MB_Mem)),
            e ∈ xs →
            caughtVerifiedEntry e ∈
              List.foldr (fun x acc => caughtVerifiedEntry x :: acc) [] xs := by
          intro xs hIn
          induction xs with
          | nil => cases hIn
          | cons hd tl ih =>
            cases hIn with
            | head => exact List.Mem.head _
            | tail _ hTl => exact List.Mem.tail _ (ih hTl)
        exact ⟨caughtVerifiedEntry e, hMemCaught entries hE, hId, hPre⟩
    dsimp only [modelWithUnwindCatch]
    cases hU : MB0.hasUnsafeCall prog with
    | false =>
      rw [hU] at hLast
      intro defId body hAt
      rw [map_caught_identities entries]
      exact hLast defId body hAt
    | true =>
      rw [hU] at hLast
      refine ⟨?_, ?_⟩
      · intro defId body hAt
        rw [map_caught_identities entries]
        exact hLast.1 defId body hAt
      · intro e' hMem' defId body hAt hId q hDom hSafe
        have ⟨e, hE, hEq⟩ := mem_caught_entries_inv hMem'
        subst hEq
        rw [hSafetyEq]
        exact hLast.2 e hE defId body hAt hId q hDom hSafe

/-- Direct identity, disjointness, grade-disclosure, and claim-shape licensing
guards on the unwrapped base convention `base` and original callee model `MB0`
(mirroring `CrossLangLinkedTheorem`, `DagEdgeDischarged`, and
`EnvelopeCommonValid`, which the wrapped `simConvWithUnwindCatch` and
`modelWithUnwindCatch` would otherwise shadow with synthetic non-empty
`.unbridged` identifiers):
1. `base.convId` is non-empty and distinct from `MA.profileId`,
   `MB0.profileId`, and `unwindCatchModelProfileId MB0 adapterId`, and
   `unwindCatchConvId base adapterConvId` is distinct from `MB0.profileId`;
2. `EnvelopeGradeDisclosed base.convId base.grade base.disclosedGaps` holds
   directly on `base` (requiring non-empty oracle IDs for bridged grades and
   `pid = base.convId` with `.unbridgedSemantics pid ∈ base.disclosedGaps` for
   unbridged grades);
3. `base.grade` licenses `.termination` whenever `stub` claims
   `terminates = true` and licenses every `cs ∈ shapesA`;
4. `MB0.profileId` is non-empty, `MB0.oracleGrade` licenses `.termination`
   whenever `stub` claims `terminates = true` and licenses every `cs ∈ shapesA`
   and `cs ∈ shapesB`, and
   `EnvelopeGradeDisclosed MB0.profileId MB0.oracleGrade gapsB` holds
   directly. -/
@[expose] def UnwindCatchBaseAndCalleeValid
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem)
    (shapesA : List ClaimShape)
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String)
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (adapterConvId : String)
    (stub : AssumedStub SigA QA RA MA_Mem) : Prop :=
  base.convId ≠ "" ∧
  base.convId ≠ MA.profileId ∧
  base.convId ≠ MB0.profileId ∧
  base.convId ≠ unwindCatchModelProfileId MB0 adapterId ∧
  unwindCatchConvId base adapterConvId ≠ MB0.profileId ∧
  EnvelopeGradeDisclosed base.convId base.grade base.disclosedGaps ∧
  (stub.contract.effects.terminates = true →
    base.grade.licenses .termination = true) ∧
  (∀ cs, cs ∈ shapesA → base.grade.licenses cs = true) ∧
  MB0.profileId ≠ "" ∧
  (stub.contract.effects.terminates = true →
    MB0.oracleGrade.licenses .termination = true) ∧
  (∀ cs, cs ∈ shapesA → MB0.oracleGrade.licenses cs = true) ∧
  (∀ cs, cs ∈ shapesB → MB0.oracleGrade.licenses cs = true) ∧
  EnvelopeGradeDisclosed MB0.profileId MB0.oracleGrade gapsB

/-- Enforced DAG edge-discharge predicate for an unwind-catching boundary
wrapping `base` and original callee model `MB0`: instantiates
`DagEdgeDischarged` directly over `modelWithUnwindCatch MB0 adapterId`,
`caughtVerifiedEntry calleeEntry`, and
`simConvWithUnwindCatch base adapterConvId catchRetRel`, AND enforces:
1. `edge.simGaps` includes every gap in `unwindCatchEdgeGaps base adapterConvId`
   (both `base.disclosedGaps` and
   `.unbridgedSemantics (unwindCatchConvId base adapterConvId)`),
2. `UnwindCatchBaseAndCalleeValid` directly on `base` and `MB0` (non-empty,
   collision-free `base.convId` and `MB0.profileId`, `EnvelopeGradeDisclosed` on
   both `base` and `MB0`, and claim-shape/`.termination` licensing on both
   `base.grade` and `MB0.oracleGrade`). -/
@[expose] def DagEdgeDischargedWithUnwindCatch
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String)
    (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (adapterConvId : String)
    (catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (edge : DagEdge) : Prop :=
  (∀ g, g ∈ unwindCatchEdgeGaps base adapterConvId → g ∈ edge.simGaps) ∧
  UnwindCatchBaseAndCalleeValid MA shapesA MB0 adapterId shapesB gapsB
    base adapterConvId stub ∧
  DagEdgeDischarged MA progA stubsA refsA shapesA gapsA
    (modelWithUnwindCatch MB0 adapterId) progB
    (List.foldr (fun e acc => caughtVerifiedEntry e :: acc) [] entriesB)
    stubsB shapesB gapsB
    (simConvWithUnwindCatch base adapterConvId catchRetRel)
    stub (caughtVerifiedEntry calleeEntry) edge

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects
discharging a terminating caller stub (`terminates = true`) over a
`.forwardSim` base convention, even though `simConvWithUnwindCatch` downgrades
the wrapper grade to `.unbridged`. -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_forwardSim_termination
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    {oid : String}
    (hFwd : base.grade = .forwardSim oid)
    (hTerm : stub.contract.effects.terminates = true) :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  have ⟨_, _, _, _, _, _, hBaseTerm, _⟩ := hEdge.2.1
  have hLic := hBaseTerm hTerm
  rw [hFwd] at hLic
  cases hLic

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects
discharging a terminating caller stub (`terminates = true`) against a
`.forwardSim` original callee model `MB0`, even though `modelWithUnwindCatch`
downgrades the wrapped model to `.unbridged`. -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_forwardSim_callee_termination
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    {oid : String}
    (hFwd : MB0.oracleGrade = .forwardSim oid)
    (hTerm : stub.contract.effects.terminates = true) :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  have ⟨_, _, _, _, _, _, _, _, _, hB0Term, _⟩ := hEdge.2.1
  have hLic := hB0Term hTerm
  rw [hFwd] at hLic
  cases hLic

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects
claiming `.termination` in callee `shapesB` over a `.forwardSim` original
callee model `MB0`, even when caller `shapesA` and `stub` do not claim
termination. -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_forwardSim_callee_shapesB
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    {oid : String}
    (hFwd : MB0.oracleGrade = .forwardSim oid)
    (hTermB : ClaimShape.termination ∈ shapesB) :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hB0ShapesB, _⟩ := hEdge.2.1
  have hLic := hB0ShapesB .termination hTermB
  rw [hFwd] at hLic
  cases hLic

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects an
empty bridged oracle identifier (`base.grade = .biFaultEquiv ""`). -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_empty_base_biFaultEquiv
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    (hGrade : base.grade = .biFaultEquiv "") :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  have ⟨_, _, _, _, _, hBaseDisc, _⟩ := hEdge.2.1
  rw [hGrade] at hBaseDisc
  exact hBaseDisc rfl

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects an
empty bridged oracle identifier (`base.grade = .forwardSim ""`). -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_empty_base_forwardSim
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    (hGrade : base.grade = .forwardSim "") :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  have ⟨_, _, _, _, _, hBaseDisc, _⟩ := hEdge.2.1
  rw [hGrade] at hBaseDisc
  exact hBaseDisc rfl

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects an
empty base convention identifier (`base.convId = ""`). -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_empty_base_convId
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    (hEmpty : base.convId = "") :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  exact hEdge.2.1.1 hEmpty

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects a
base convention whose `convId` collides with `MB0.profileId`. -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_base_convId_eq_callee
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    (hEq : base.convId = MB0.profileId) :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  have ⟨_, _, hNeB0, _⟩ := hEdge.2.1
  exact hNeB0 hEq

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects an
unbridged base convention whose grade profile ID does not match `base.convId`
(for example `.unbridged ""` or `.unbridged MB0.profileId`). -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_base_unbridged_mismatch
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    {pid : String}
    (hGrade : base.grade = .unbridged pid)
    (hNe : pid ≠ base.convId) :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  have ⟨_, _, _, _, _, hBaseDisc, _⟩ := hEdge.2.1
  rw [hGrade] at hBaseDisc
  exact hNe hBaseDisc.1

/-- Negative soundness theorem: `DagEdgeDischargedWithUnwindCatch` rejects an
original callee model `MB0` with an empty `profileId` (`MB0.profileId = ""`). -/
theorem dagEdgeDischargedWithUnwindCatch_rejects_empty_callee_profileId
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    (hEmpty : MB0.profileId = "") :
    ¬ DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge := by
  intro hEdge
  have ⟨_, _, _, _, _, _, _, _, hB0NeEmpty, _⟩ := hEdge.2.1
  exact hB0NeEmpty hEmpty

/-- Every gap in `base.disclosedGaps` and the adapter's composite
`.unbridgedSemantics (unwindCatchConvId base adapterConvId)` both survive into
`edge.simGaps` under `DagEdgeDischargedWithUnwindCatch`. -/
theorem dagEdgeDischargedWithUnwindCatch_preserves_gaps
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {edge : DagEdge}
    (hEdge : DagEdgeDischargedWithUnwindCatch
      MA progA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry edge) :
    (∀ g, g ∈ base.disclosedGaps → g ∈ edge.simGaps) ∧
    .unbridgedSemantics (unwindCatchConvId base adapterConvId) ∈ edge.simGaps :=
  ⟨fun _ hBase => hEdge.1 _ (mem_unwindCatchEdgeGaps_base base adapterConvId hBase),
   hEdge.1 _ (mem_unwindCatchEdgeGaps_adapter base adapterConvId)⟩

/-- End-to-end 2-node composition bridge placing an unwind-catching edge
(`DagEdgeDischargedWithUnwindCatch`) directly into a concrete `DagLinkedTheorem`
backed by `envelopeTheorem_modelWithUnwindCatch`, proving that EVERY gap in
`base.disclosedGaps`,
`.unbridgedSemantics (unwindCatchConvId base adapterConvId)`, AND the
collision-free `.unbridgedSemantics (unwindCatchModelProfileId MB0 adapterId)`
survives into `effectiveGaps`. -/
theorem dagLinkedTheorem_of_unwindCatch
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (entriesA : List (VerifiedEntry SigA QA RA MA_Mem))
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String)
    (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB0 : List DisclosedGap)
    (base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (adapterConvId : String)
    (catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (edge : DagEdge) (effectiveGaps : List DisclosedGap)
    (hCaller : edge.caller = 1) (hCallee : edge.callee = 0)
    (hLicensedB : ∀ cs, cs ∈ shapesB →
      (OracleGrade.unbridged
        (unwindCatchModelProfileId MB0 adapterId)).licenses cs = true)
    (hEnvA : EnvelopeTheorem
      (mkEnvelope MA progA entriesA stubsA [] shapesA gapsA))
    (hTotA : ModelTotal MA)
    (hEnvB0 : EnvelopeTheorem
      (mkEnvelope MB0 progB entriesB [] [] shapesB gapsB0))
    (hTotB0 : ModelTotal MB0)
    (hEdge : DagEdgeDischargedWithUnwindCatch
      MA progA stubsA [] shapesA gapsA
      MB0 adapterId progB entriesB [] shapesB
      (gapsB0 ++ [.unbridgedSemantics
        (unwindCatchModelProfileId MB0 adapterId)])
      base adapterConvId catchRetRel stub calleeEntry edge)
    (hComp : composeDagGaps 2
      (fun u => match u with
        | 0 => gapsB0 ++ [.unbridgedSemantics
            (unwindCatchModelProfileId MB0 adapterId)]
        | _ => gapsA)
      [edge] = some effectiveGaps) :
    DagLinkedTheorem 2
      (fun u => match u with
        | 0 =>
          { Prog    := ProgB
            Body    := BodyB
            Sig     := SigB
            Q       := QB
            R       := TerminalOutcome RB MB_Mem
            M       := MB_Mem
            model   := modelWithUnwindCatch MB0 adapterId
            prog    := progB
            entries :=
              List.foldr (fun e acc => caughtVerifiedEntry e :: acc) [] entriesB
            stubs   := []
            refs    := []
            shapes  := shapesB
            gaps    := gapsB0 ++ [.unbridgedSemantics
              (unwindCatchModelProfileId MB0 adapterId)] }
        | _ =>
          { Prog    := ProgA
            Body    := BodyA
            Sig     := SigA
            Q       := QA
            R       := RA
            M       := MA_Mem
            model   := MA
            prog    := progA
            entries := entriesA
            stubs   := stubsA
            refs    := []
            shapes  := shapesA
            gaps    := gapsA })
      [edge] effectiveGaps ∧
    (∀ g, g ∈ base.disclosedGaps → g ∈ effectiveGaps) ∧
    .unbridgedSemantics (unwindCatchConvId base adapterConvId) ∈ effectiveGaps ∧
    .unbridgedSemantics (unwindCatchModelProfileId MB0 adapterId) ∈
      effectiveGaps := by
  have hEnvB :=
    envelopeTheorem_modelWithUnwindCatch adapterId hLicensedB hEnvB0
  have hDag :
      DagLinkedTheorem 2
        (fun u => match u with
          | 0 =>
            { Prog    := ProgB
              Body    := BodyB
              Sig     := SigB
              Q       := QB
              R       := TerminalOutcome RB MB_Mem
              M       := MB_Mem
              model   := modelWithUnwindCatch MB0 adapterId
              prog    := progB
              entries :=
                List.foldr (fun e acc => caughtVerifiedEntry e :: acc) []
                  entriesB
              stubs   := []
              refs    := []
              shapes  := shapesB
              gaps    := gapsB0 ++ [.unbridgedSemantics
                (unwindCatchModelProfileId MB0 adapterId)] }
          | _ =>
            { Prog    := ProgA
              Body    := BodyA
              Sig     := SigA
              Q       := QA
              R       := RA
              M       := MA_Mem
              model   := MA
              prog    := progA
              entries := entriesA
              stubs   := stubsA
              refs    := []
              shapes  := shapesA
              gaps    := gapsA })
        [edge] effectiveGaps := by
    refine ⟨Nat.zero_lt_succ 1, ?_, ?_, ?_⟩
    · intro u hLt
      cases u with
      | zero =>
        exact ⟨hEnvB,
          modelWithUnwindCatch_preserves_modelTotal adapterId hTotB0⟩
      | succ k =>
        cases k with
        | zero => exact ⟨hEnvA, hTotA⟩
        | succ _ =>
          have hGe := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hLt)
          cases hGe
    · intro e hMem
      cases hMem with
      | tail _ hNil => cases hNil
      | head _ =>
        cases edge with
        | mk caller sym callee simGaps =>
          dsimp only at hCaller hCallee
          subst hCaller
          subst hCallee
          exact ⟨Nat.zero_lt_succ 0, Nat.lt_succ_self 1, Frame,
            simConvWithUnwindCatch base adapterConvId catchRetRel,
            stub, caughtVerifiedEntry calleeEntry, hEdge.2.2⟩
    · exact hComp
  refine ⟨hDag, ?_, ?_, ?_⟩
  · intro g hBase
    exact composeDagGaps_preserves_all_simGaps hComp (List.Mem.head _)
      (hEdge.1 g (mem_unwindCatchEdgeGaps_base base adapterConvId hBase))
  · exact composeDagGaps_preserves_all_simGaps hComp (List.Mem.head _)
      (hEdge.1 _ (mem_unwindCatchEdgeGaps_adapter base adapterConvId))
  · refine composeDagGaps_preserves_all_undischarged hComp (Nat.zero_le 1)
      (mem_append_right_uc (List.Mem.head _) gapsB0) ?_
    intro e hMem hCall0
    cases hMem with
    | tail _ hNil => cases hNil
    | head _ =>
      rw [hCaller] at hCall0
      cases hCall0

/-- Any root outgoing edge carrying `unwindCatchEdgeGaps base adapterConvId`
preserves BOTH every gap in `base.disclosedGaps` AND
`.unbridgedSemantics (unwindCatchConvId base adapterConvId)` in the root
`effectiveGaps` produced by `composeDagGaps` (and therefore in any
`DagLinkedTheorem`). -/
theorem composeDagGaps_unwindCatch_preserves_base_and_adapter_gaps
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    {k' : Nat} {nodeGaps : Nat → List DisclosedGap} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap} {e : DagEdge}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String)
    (hComp : composeDagGaps (k' + 1) nodeGaps es = some effectiveGaps)
    (hMemE : e ∈ es) (hCaller : e.caller = k')
    (hEdgeGaps : ∀ g, g ∈ unwindCatchEdgeGaps base adapterConvId →
      g ∈ e.simGaps) :
    (∀ g, g ∈ base.disclosedGaps → g ∈ effectiveGaps) ∧
    .unbridgedSemantics (unwindCatchConvId base adapterConvId) ∈
      effectiveGaps :=
  ⟨fun _ hBase =>
     composeDagGaps_preserves_root_simGaps hComp hMemE hCaller
       (hEdgeGaps _ (mem_unwindCatchEdgeGaps_base base adapterConvId hBase)),
   composeDagGaps_preserves_root_simGaps hComp hMemE hCaller
     (hEdgeGaps _ (mem_unwindCatchEdgeGaps_adapter base adapterConvId))⟩

/-- Non-DAG cross-language linking predicate for an unwind-catching boundary
wrapping `base` and original callee model `MB0`: pairs
`CrossLangLinkedTheorem` (over `modelWithUnwindCatch MB0 adapterId`,
`caughtVerifiedEntry calleeEntry`, and
`simConvWithUnwindCatch base adapterConvId catchRetRel`, producing `rawGaps`)
with:
1. `UnwindCatchBaseAndCalleeValid` directly on `base` and `MB0` (non-empty,
   collision-free `base.convId` and `MB0.profileId`, `EnvelopeGradeDisclosed` on
   both `base` and `MB0`, and claim-shape/`.termination` licensing on both
   `base.grade` and `MB0.oracleGrade`),
2. Explicit `effectiveGaps = rawGaps ++ base.disclosedGaps`, so every gap in
   `base.disclosedGaps` is preserved as a separate structured `DisclosedGap`
   entry alongside the composite adapter gap (matching
   `DagEdgeDischargedWithUnwindCatch`) without requiring callers to inject
   `base.disclosedGaps` into `gapsA` or `gapsB`. -/
@[expose] def CrossLangLinkedWithUnwindCatch
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (entriesA : List (VerifiedEntry SigA QA RA MA_Mem))
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (adapterId : String)
    (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem))
    (refsB : List (RefutationEntry SigB QB))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (adapterConvId : String)
    (catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (effectiveGaps : List DisclosedGap) : Prop :=
  UnwindCatchBaseAndCalleeValid MA shapesA MB0 adapterId shapesB gapsB
    base adapterConvId stub ∧
  (∃ rawGaps,
    CrossLangLinkedTheorem MA progA entriesA stubsA refsA shapesA gapsA
      (modelWithUnwindCatch MB0 adapterId) progB
      (List.foldr (fun e acc => caughtVerifiedEntry e :: acc) [] entriesB)
      stubsB refsB shapesB gapsB
      (simConvWithUnwindCatch base adapterConvId catchRetRel)
      stub (caughtVerifiedEntry calleeEntry) rawGaps ∧
    effectiveGaps = rawGaps ++ base.disclosedGaps)

/-- Every gap in `base.disclosedGaps` AND the composite adapter gap
`.unbridgedSemantics (unwindCatchConvId base adapterConvId)` both survive as
separate structured entries in `effectiveGaps` under
`CrossLangLinkedWithUnwindCatch`. -/
theorem crossLangLinkedWithUnwindCatch_preserves_gaps
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    (hLink : CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps) :
    (∀ g, g ∈ base.disclosedGaps → g ∈ effectiveGaps) ∧
    .unbridgedSemantics (unwindCatchConvId base adapterConvId) ∈
      effectiveGaps := by
  have ⟨rawGaps, hRaw, hEff⟩ := hLink.2
  rw [hEff]
  refine ⟨fun _ hBase => mem_append_right_uc hBase rawGaps, ?_⟩
  have hRawEq := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hRawEq]
  exact mem_append_left_uc
    (mem_append_right_uc (List.Mem.head _)
      (eraseDischargedStubGap stub.identity gapsA ++ gapsB))

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects
discharging a terminating caller stub (`terminates = true`) over a
`.forwardSim` base convention on non-DAG linking paths. -/
theorem crossLangLinkedWithUnwindCatch_rejects_forwardSim_termination
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    {oid : String}
    (hFwd : base.grade = .forwardSim oid)
    (hTerm : stub.contract.effects.terminates = true) :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  have ⟨_, _, _, _, _, _, hBaseTerm, _⟩ := hLink.1
  have hLic := hBaseTerm hTerm
  rw [hFwd] at hLic
  cases hLic

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects
discharging a terminating caller stub (`terminates = true`) against a
`.forwardSim` original callee model `MB0` on non-DAG linking paths. -/
theorem crossLangLinkedWithUnwindCatch_rejects_forwardSim_callee_termination
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    {oid : String}
    (hFwd : MB0.oracleGrade = .forwardSim oid)
    (hTerm : stub.contract.effects.terminates = true) :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  have ⟨_, _, _, _, _, _, _, _, _, hB0Term, _⟩ := hLink.1
  have hLic := hB0Term hTerm
  rw [hFwd] at hLic
  cases hLic

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects
claiming `.termination` in callee `shapesB` over a `.forwardSim` original
callee model `MB0` on non-DAG paths, even when caller `shapesA` and `stub` do
not claim termination. -/
theorem crossLangLinkedWithUnwindCatch_rejects_forwardSim_callee_shapesB
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    {oid : String}
    (hFwd : MB0.oracleGrade = .forwardSim oid)
    (hTermB : ClaimShape.termination ∈ shapesB) :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hB0ShapesB, _⟩ := hLink.1
  have hLic := hB0ShapesB .termination hTermB
  rw [hFwd] at hLic
  cases hLic

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects an
empty bridged oracle identifier (`base.grade = .biFaultEquiv ""`). -/
theorem crossLangLinkedWithUnwindCatch_rejects_empty_base_biFaultEquiv
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    (hGrade : base.grade = .biFaultEquiv "") :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  have ⟨_, _, _, _, _, hBaseDisc, _⟩ := hLink.1
  rw [hGrade] at hBaseDisc
  exact hBaseDisc rfl

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects an
empty bridged oracle identifier (`base.grade = .forwardSim ""`). -/
theorem crossLangLinkedWithUnwindCatch_rejects_empty_base_forwardSim
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    (hGrade : base.grade = .forwardSim "") :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  have ⟨_, _, _, _, _, hBaseDisc, _⟩ := hLink.1
  rw [hGrade] at hBaseDisc
  exact hBaseDisc rfl

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects an
empty base convention identifier (`base.convId = ""`). -/
theorem crossLangLinkedWithUnwindCatch_rejects_empty_base_convId
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    (hEmpty : base.convId = "") :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  exact hLink.1.1 hEmpty

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects a base
convention whose `convId` collides with `MB0.profileId`. -/
theorem crossLangLinkedWithUnwindCatch_rejects_base_convId_eq_callee
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    (hEq : base.convId = MB0.profileId) :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  have ⟨_, _, hNeB0, _⟩ := hLink.1
  exact hNeB0 hEq

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects an
unbridged base convention whose grade profile ID does not match `base.convId`
(for example `.unbridged ""` or `.unbridged MB0.profileId`). -/
theorem crossLangLinkedWithUnwindCatch_rejects_base_unbridged_mismatch
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    {pid : String}
    (hGrade : base.grade = .unbridged pid)
    (hNe : pid ≠ base.convId) :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  have ⟨_, _, _, _, _, hBaseDisc, _⟩ := hLink.1
  rw [hGrade] at hBaseDisc
  exact hNe hBaseDisc.1

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects an
original callee model `MB0` with an empty `profileId` (`MB0.profileId = ""`). -/
theorem crossLangLinkedWithUnwindCatch_rejects_empty_callee_profileId
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    (hEmpty : MB0.profileId = "") :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps := by
  intro hLink
  have ⟨_, _, _, _, _, _, _, _, hB0NeEmpty, _⟩ := hLink.1
  exact hB0NeEmpty hEmpty

/-- Negative soundness theorem: `CrossLangLinkedWithUnwindCatch` rejects an
`effectiveGaps` ledger that omits a gap in `base.disclosedGaps`. -/
theorem crossLangLinkedWithUnwindCatch_rejects_missing_base_gap
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB0 : ExecutionModel ProgB BodyB SigB QB RB MB_Mem}
    {adapterId : String}
    {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB (TerminalOutcome RB MB_Mem) MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {base : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {adapterConvId : String}
    {catchRetRel : Frame → MB_Mem → RA → MA_Mem → Prop}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {effectiveGaps : List DisclosedGap}
    {g : DisclosedGap}
    (hInBase : g ∈ base.disclosedGaps)
    (hNotInEff : ¬ (g ∈ effectiveGaps)) :
    ¬ CrossLangLinkedWithUnwindCatch
      MA progA entriesA stubsA refsA shapesA gapsA
      MB0 adapterId progB entriesB stubsB refsB shapesB gapsB
      base adapterConvId catchRetRel stub calleeEntry effectiveGaps :=
  fun hLink =>
    hNotInEff ((crossLangLinkedWithUnwindCatch_preserves_gaps hLink).1 g hInBase)

end Anneal.Framework.UnwindCatchLink

end
