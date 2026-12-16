-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

private inductive ChainStepV2 (p : Program) :
    State → StepResult State TerminalOut → Prop where
  | base {s : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = r) : ChainStepV2 p s r
  | step {s s' : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = .step s')
      (rest : ChainStepV2 p s' r) : ChainStepV2 p s r

private theorem local_validChoiceV2_zero (p : Program) (s : State) :
    ValidChoiceV2 p s 0 := by
  unfold ValidChoiceV2
  cases isFmtWriteStrStepV2 p s with
  | true => exact Or.inl rfl
  | false =>
    cases isFnPtrChoiceStepV2 p s with
    | true => exact Or.inl rfl
    | false => rfl

private theorem local_evalStepV2Choice_eq_of_ne_unsup {p : Program} {s : State}
    (c : Choice) (hNe : evalStepV2 p s ≠ .fault .unsupported) :
    evalStepV2Choice p c s = evalStepV2 p s := by
  unfold evalStepV2Choice
  cases hEv : evalStepV2 p s with
  | step _ => rfl
  | done _ => rfl
  | fault k =>
    cases k with
    | undefined => rfl
    | unsupported => exact False.elim (hNe hEv)

private theorem reachesV2_chainStepV2 {p : Program} {s₀ s : State}
    {out : TerminalOut}
    (hChain : ChainStepV2 p s₀ (.done out)) (hReach : ReachesV2 p s₀ s) :
    ChainStepV2 p s (.done out) := by
  induction hReach with
  | refl => exact hChain
  | @tail sMid _ _ hStep ih =>
    let ⟨c, _, hEval⟩ := hStep
    cases ih with
    | base hEnd =>
      have hNe : evalStepV2 p sMid ≠ .fault .unsupported := by rw [hEnd]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hEnd] at hEval
      cases hEval
    | step hNext rest =>
      have hNe : evalStepV2 p sMid ≠ .fault .unsupported := by rw [hNext]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hNext] at hEval
      injection hEval with hEq
      subst hEq
      exact rest

private theorem chainStepV2_reaches_aux {p : Program} {s : State}
    {r : StepResult State TerminalOut} (hChain : ChainStepV2 p s r) :
    ∀ {out : TerminalOut}, r = .done out →
    ∃ s', ReachesV2 p s s' ∧ StepV2 p s' (.done out) := by
  induction hChain with
  | @base sEnd _ h =>
    intro out hEq; subst hEq
    have hNe : evalStepV2 p sEnd ≠ .fault .unsupported := by rw [h]; intro hx; cases hx
    exact ⟨sEnd, ReachesV2.refl sEnd, ⟨0, local_validChoiceV2_zero p sEnd, by
      rw [local_evalStepV2Choice_eq_of_ne_unsup 0 hNe, h]⟩⟩
  | @step s₁ _ _ h _ ih =>
    intro out hEq
    have hNe : evalStepV2 p s₁ ≠ .fault .unsupported := by rw [h]; intro hx; cases hx
    let ⟨s', hR, hEnd⟩ := ih hEq
    have hTrans : ∀ {a b c : State},
        ReachesV2 p a b → ReachesV2 p b c → ReachesV2 p a c := by
      intro a b c hab hbc
      induction hbc with
      | refl => exact hab
      | tail _ hSt ih2 => exact ReachesV2.tail ih2 hSt
    exact ⟨s', hTrans (ReachesV2.tail (ReachesV2.refl s₁) ⟨0, local_validChoiceV2_zero p s₁, by
      rw [local_evalStepV2Choice_eq_of_ne_unsup 0 hNe, h]⟩) hR, hEnd⟩

private theorem chainStepV2_reaches {p : Program} {s : State}
    {out : TerminalOut} (hChain : ChainStepV2 p s (.done out)) :
    ∃ s', ReachesV2 p s s' ∧ StepV2 p s' (.done out) :=
  chainStepV2_reaches_aux hChain rfl

private theorem wellFormed_and_behavior_of_chain {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 p q = .ok s₀)
    (hChain : ChainStepV2 p s₀ (.done out)) :
    WellFormedV2 p q ∧ BehaviorV2 p q out := by
  have hBeh : BehaviorV2 p q out := by
    unfold BehaviorV2 ReachesResultV2
    rw [hInit]
    exact chainStepV2_reaches hChain
  have hWf : WellFormedV2 p q := by
    refine ⟨⟨s₀, hInit, fun s _ => ⟨0, local_validChoiceV2_zero p s⟩⟩, fun k hFault => ?_⟩
    unfold ReachesResultV2 at hFault
    rw [hInit] at hFault
    let ⟨s, hReach, c, _, hEval⟩ := hFault
    cases reachesV2_chainStepV2 hChain hReach with
    | base hDone =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by rw [hDone]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hDone] at hEval
      cases hEval
    | step hNext _ =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by rw [hNext]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hNext] at hEval
      cases hEval
  exact ⟨hWf, hBeh⟩

private theorem natNotElem_forall_ne {x : AllocId} :
    ∀ {l : List AllocId}, natNotElem x l = true → ∀ s ∈ l, x ≠ s
  | [], _, _, hs => by cases hs
  | l0 :: ls, hn, s, hs => by
    dsimp only [natNotElem] at hn
    cases hEq : Nat.beq x l0 with
    | true => rw [hEq] at hn; cases hn
    | false =>
      rw [hEq] at hn
      cases hs with
      | head _ => exact fun h => by rw [h, Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_forall_ne hn s hIn

private theorem findAllocation_in_valid_prefix {ext : List Allocation} :
    ∀ (seen : List AllocId) (pref : List Allocation),
      (∀ s ∈ seen, ∀ a ∈ pref, s ≠ a.allocId) →
      allocIdsValid seen pref = true →
      ∀ a ∈ pref, findAllocation a.allocId (pref ++ ext) = some a := by
  intro seen pref hSeen hVal a ha
  induction pref generalizing seen with
  | nil => cases ha
  | cons x xs ih =>
    dsimp only [allocIdsValid] at hVal
    cases h0 : Nat.beq x.allocId 0 with
    | true => rw [h0] at hVal; cases hVal
    | false =>
      rw [h0] at hVal
      cases hN : natNotElem x.allocId seen with
      | false => rw [hN] at hVal; cases hVal
      | true =>
        rw [hN] at hVal
        cases hB : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hB] at hVal; cases hVal
        | true =>
          rw [hB] at hVal
          cases hA : Nat.ble x.alignLog2 29 with
          | false => rw [hA] at hVal; cases hVal
          | true =>
            rw [hA] at hVal
            have hValidNotTail : ∀ y ∈ xs, x.allocId ≠ y.allocId := by
              have hAux : ∀ (sL : List AllocId) (ys : List Allocation),
                  x.allocId ∈ sL → allocIdsValid sL ys = true →
                  ∀ y ∈ ys, x.allocId ≠ y.allocId := by
                intro sL ys hInSL hV y hy hXY
                induction ys generalizing sL with
                | nil => cases hy
                | cons z zs ihZ =>
                  dsimp only [allocIdsValid] at hV
                  cases hz0 : Nat.beq z.allocId 0 with
                  | true => rw [hz0] at hV; cases hV
                  | false =>
                    rw [hz0] at hV
                    cases hzn : natNotElem z.allocId sL with
                    | false => rw [hzn] at hV; cases hV
                    | true =>
                      rw [hzn] at hV
                      cases hy with
                      | head _ =>
                        exact natNotElem_forall_ne hzn x.allocId hInSL hXY.symm
                      | tail _ hInZs =>
                        cases hzb : Nat.blt z.bytes.length isizeMaxBytes with
                        | false => rw [hzb] at hV; cases hV
                        | true =>
                          rw [hzb] at hV
                          cases hza : Nat.ble z.alignLog2 29 with
                          | false => rw [hza] at hV; cases hV
                          | true =>
                            rw [hza] at hV
                            exact ihZ (z.allocId :: sL)
                              (.tail z.allocId hInSL) hV hInZs
              exact hAux (x.allocId :: seen) xs (.head _) hVal
            cases ha with
            | head _ =>
              change (if Nat.beq a.allocId a.allocId then some a
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [Nat.beq_refl]; rfl
            | tail _ hInXs =>
              have hXNeA : Nat.beq x.allocId a.allocId = false := by
                cases hEq : Nat.beq x.allocId a.allocId with
                | false => rfl
                | true =>
                  exact absurd (Nat.eq_of_beq_eq_true hEq) (hValidNotTail a hInXs)
              change (if Nat.beq x.allocId a.allocId then some x
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [hXNeA]
              exact ih (x.allocId :: seen)
                (fun s hs y hy => by
                  cases hs with
                  | head _ => exact hValidNotTail y hy
                  | tail _ hInS => exact hSeen s hInS y (.tail x hy))
                hVal hInXs

private theorem natNotElem_false_of_mem {x : AllocId} :
    ∀ {l : List AllocId}, x ∈ l → natNotElem x l = false
  | [], h => by cases h
  | l0 :: ls, h => by
    dsimp only [natNotElem]
    cases hEq : Nat.beq x l0 with
    | true => rfl
    | false =>
      cases h with
      | head _ => rw [Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_false_of_mem hIn

private theorem allocId_mem_allocIdsOf {a : Allocation} :
    ∀ {l : List Allocation}, a ∈ l → a.allocId ∈ allocIdsOf l
  | [], h => by cases h
  | b :: rest, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hIn => exact .tail _ (allocId_mem_allocIdsOf hIn)

private theorem calleeLive_caller (fIds : List AllocId)
    (cm : List Allocation) :
    ∀ l : List Allocation, (∀ a ∈ l, a ∈ cm) →
      calleeLiveAllocations (allocIdsOf cm) fIds l = []
  | [], _ => rfl
  | a :: rest, h => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId (allocIdsOf cm) &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations (allocIdsOf cm) fIds rest
      else calleeLiveAllocations (allocIdsOf cm) fIds rest) = []
    rw [natNotElem_false_of_mem (allocId_mem_allocIdsOf (h a (.head rest)))]
    rw [Bool.and_false, Bool.false_and]
    exact calleeLive_caller fIds cm rest (fun b hb => h b (.tail a hb))

private theorem extractReturnMemoryV2_entry {cm : CallerMemory}
    {locals : List LocalSlot} (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals = cm := by
  cases cm with
  | mk allocs =>
    have hFind := findAllocation_in_valid_prefix (ext := []) [] allocs
      (fun _ hs => by cases hs) hCM
    have hLoop : ∀ xs : List Allocation,
        (∀ a ∈ xs, findAllocation a.allocId allocs = some a) →
        extractCallerAllocations (entryMemoryWithCaller ⟨allocs⟩) xs = xs := by
      intro xs hF
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        dsimp only [extractCallerAllocations, entryMemoryWithCaller]
        rw [hF y (.head ys)]
        exact congrArg (y :: ·) (ih (fun a ha => hF a (.tail y ha)))
    have hFind' : ∀ a ∈ allocs, findAllocation a.allocId allocs = some a := by
      intro a ha
      have h := hFind a ha
      rw [List.append_nil] at h
      exact h
    unfold extractReturnMemoryV2 extractCallerMemory
    rw [hLoop allocs hFind']
    change CallerMemory.mk (allocs ++ calleeLiveAllocations (allocIdsOf allocs)
      (frameLocalAllocIds locals) allocs) = CallerMemory.mk allocs
    rw [calleeLive_caller _ allocs allocs (fun _ h => h), List.append_nil]

/-- `Status` (`#[repr(u8)]`, `Good = 3`, `Bad = 7`) as captured. -/
private def statusTy : EnumTy := {
  id := 550749675
  discrWidth := .i8
  discrSigned := false
  tagRepr := .scalar .i8 false
  discriminants := [3, 7]
}

/-- The 1-variant zero-sized `Single` as captured. -/
private def singleTy : EnumTy := {
  id := 873866302
  discrWidth := .isize
  discrSigned := true
  tagRepr := .zeroSized
  discriminants := [0]
}

/-! ## Body 0: `make_bad` -/

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    BehaviorV2 (entryProgForBody Captured.program 0) q
      (TerminalOut.returned ⟨.enumVal statusTy 1, q.callerMem⟩) := by
  have ⟨hCM, hArgs, _, _, _⟩ := hValid
  cases hQ : q.args with
  | cons _ _ => rw [hQ] at hArgs; cases hArgs
  | nil =>
    let p := entryProgForBody Captured.program 0
    let m0 := entryMemoryWithCaller q.callerMem
    let s0 : State :=
      ⟨[⟨0, 0, 0, [.immediate none], none, none, none⟩], q.callerMem, m0⟩
    have hInit : initStateV2 p q = .ok s0 := by
      unfold initStateV2; rw [hCM, hQ]; rfl
    have hChain : ChainStepV2 p s0
        (.done (.returned ⟨.enumVal statusTy 1, q.callerMem⟩)) := by
      -- `_0 = Status::Bad` stores variant `1`.
      refine ChainStepV2.step
        (s' := ⟨[⟨0, 0, 1, [.immediate (some (.enumVal statusTy 1))],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      apply ChainStepV2.base
      unfold evalStepV2 evalTerminatorV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_0,
        Trusted.MirSemantics.getElem?, List.length, Nat.beq,
        hasEscapingRodataPtr, ptrOrRefAllocIds, anyRodataAllocId,
        refsStayInCallerMem, refAllocIds, refsValidInMem,
        valueAccessSpans, tyHasNestedHeapHandleV2, refAccessSpans,
        spansPairwiseDisjoint]
      rw [extractReturnMemoryV2_entry hCM]; rfl
    exact wellFormed_and_behavior_of_chain hInit hChain

/-! ## Body 1: `make_only` -/

private theorem body1_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    BehaviorV2 (entryProgForBody Captured.program 1) q
      (TerminalOut.returned ⟨.enumVal singleTy 0, q.callerMem⟩) := by
  have ⟨hCM, hArgs, _, _, _⟩ := hValid
  cases hQ : q.args with
  | cons _ _ => rw [hQ] at hArgs; cases hArgs
  | nil =>
    let p := entryProgForBody Captured.program 1
    let m0 := entryMemoryWithCaller q.callerMem
    -- A zero-sized fieldless enum local starts inhabited by its only variant.
    let s0 : State :=
      ⟨[⟨1, 0, 0, [.immediate (some (.enumVal singleTy 0))], none, none, none⟩],
        q.callerMem, m0⟩
    have hInit : initStateV2 p q = .ok s0 := by
      unfold initStateV2; rw [hCM, hQ]; rfl
    have hChain : ChainStepV2 p s0
        (.done (.returned ⟨.enumVal singleTy 0, q.callerMem⟩)) := by
      refine ChainStepV2.step
        (s' := ⟨[⟨1, 0, 1, [.immediate (some (.enumVal singleTy 0))],
          none, none, none⟩], q.callerMem, m0⟩) rfl ?_
      apply ChainStepV2.base
      unfold evalStepV2 evalTerminatorV2
      dsimp only [p, entryProgForBody, Captured.program, Captured.body_1,
        Trusted.MirSemantics.getElem?, List.length, Nat.beq,
        hasEscapingRodataPtr, ptrOrRefAllocIds, anyRodataAllocId,
        refsStayInCallerMem, refAllocIds, refsValidInMem,
        valueAccessSpans, tyHasNestedHeapHandleV2, refAccessSpans,
        spansPairwiseDisjoint]
      rw [extractReturnMemoryV2_entry hCM]; rfl
    exact wellFormed_and_behavior_of_chain hInit hChain

/-! ## Top-Level CrateTheoremV2 -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro defId body hGet
    cases defId with
    | zero =>
      injection hGet with hEq; subst hEq
      exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
        fun q hV _ => (body0_ok q hV).1⟩
    | succ d1 =>
      cases d1 with
      | zero =>
        injection hGet with hEq; subst hEq
        exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
          fun q hV _ => (body1_ok q hV).1⟩
      | succ _ => cases hGet
  · refine ⟨⟨Captured.body_0, rfl, rfl, statusTy, rfl, rfl,
        fun q hV => (body0_ok q hV).2⟩,
      ⟨Captured.body_1, rfl, rfl, singleTy, rfl,
        fun q hV => (body1_ok q hV).2⟩⟩

end Proof
