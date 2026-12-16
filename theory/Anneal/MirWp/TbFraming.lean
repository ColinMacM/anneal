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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.TreeBorrows
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Step
public import Trusted.MirSemantics.Boundary
public import Anneal.MirWp.Core

public section

/-!
# Zero-TCB Tree Borrows `MirWp` Runners, Adequacy, and Framing (`Anneal.MirWp.TbFraming`)

Provides `0`-TCB weakest-precondition runners, adequacy/soundness bridges, and
symbolic allocation/tag framing laws over Ring-0 Profile v3 Tree Borrows
(`Trusted.MirSemantics.StateTb`, `evalStepTbWith`, `MiriTbState`, `MemPtrTag`):

1. **Deterministic fuel-bounded runners & adequacy (`[]` / `[propext]`):**
   `runStepsLoopTb`, `runProgramTbWith`, `runNStepsTb`, `execOutcomeStateTb`,
   and adequacy bridges into `WellFormedTbWith`, `BehaviorTbWith`, and
   `ReachesResultTbWith` (keeping runner code outside Ring-0).
2. **Disjoint-allocation Tree Borrows framing (`[]` / `[propext]`):**
   - `miriFindAllocTree?_miriReplaceAllocTree_ne`: replacing `allocId₁`'s borrow
     tree preserves `miriFindAllocTree? allocId₂` for `allocId₂ ≠ allocId₁`.
   - `miriPerformRangedAccess_preserves_other_alloc`: any ranged Tree Borrows
     access on `allocId₁` leaves every `allocId₂ ≠ allocId₁` borrow tree and
     `frames` unchanged.
   - `tbAccessMem_preserves_other_alloc` & `tbAccessMem_preserves_non_tb`:
     `tbAccessMem` on `allocId₁` preserves `mem`, `frames`, `memTags`,
     `allocRootTags`, `nextTag`, `nextFrameId`, and every `allocId₂ ≠ allocId₁`
     borrow tree.
   - `miriReborrowTagRanged_preserves_other_alloc` &
     `tbReborrowOnePtr_preserves_other_alloc`: reborrowing a pointer into
     `allocId₁` frames every other allocation `allocId₂ ≠ allocId₁`.
3. **In-memory pointer-tag (`MemPtrTag`) framing (`[]` / `[propext]`):**
   `tbLookupMemTag_cons_ne`, `tbLookupMemTag_tbClearAllocTags_ne`, and
   `tbLookupMemTag_tbClearMemTagsRange_ne`.
4. **Single-step `evalStepTbWith` shielding lemmas:**
   `evalStepTbWith_nop` and `evalStepTbWith_goto` advance the PC while
   preserving `tbState`, `mem`, `memTags`, `allocRootTags`, `nextTag`, and
   `nextFrameId`.

All theorems are proved without `sorryAx`, `Classical.choice`, `Quot.sound`,
`omega`, or `bv_decide`, and generate zero `_sparseCasesOn` splitters.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## Part I: Zero-TCB Fuel-Bounded Runners & Adequacy -/

/-- Fuel-bounded deterministic Tree Borrows runner for concrete `rfl` tests. -/
@[expose] noncomputable def runStepsLoopTb (p : Program)
    (progMeta : TbProgramMeta) :
    Nat → StateTb → StepResult StateTb TerminalOut
  | 0, _ => .fault .unsupported
  | n + 1, s =>
    match evalStepTbWith p progMeta 0 s with
    | .step s' => runStepsLoopTb p progMeta n s'
    | .done out => .done out
    | .fault k => .fault k

/-- Fuel-bounded entry execution under Tree Borrows. -/
@[expose] noncomputable def runProgramTbWith (p : Program)
    (progMeta : TbProgramMeta) (q : Query) (fuel : Nat) :
    StepResult StateTb TerminalOut :=
  match initStateTbWith p progMeta q with
  | .error k => .fault k
  | .ok s₀ => runStepsLoopTb p progMeta fuel s₀

/-- Bounded exact-step runner for normalized checkpoint chaining. -/
@[expose] noncomputable def runNStepsTb (p : Program)
    (progMeta : TbProgramMeta) : Nat → StateTb → Option StateTb
  | 0, s => some s
  | n + 1, s =>
    match evalStepTbWith p progMeta 0 s with
    | .step sNext => runNStepsTb p progMeta n sNext
    | .done _ => none
    | .fault _ => none

/-- Structural fuel-bounded outcome predicate over the deterministic
evaluator `evalStepTbDet p progMeta`. Following `evalStepTbDet` (rather than
`evalStepTbWith p progMeta 0`) keeps the predicate universal over demonic
choice: whenever `evalStepTbDet` does not fail closed with `.unsupported`,
every admissible choice agrees with it
(`evalStepTbWith_eq_of_det_ne_unsupported`). -/
@[expose] def execOutcomeStateTb (p : Program) (progMeta : TbProgramMeta)
    (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop) :
    Nat → StateTb → Prop
  | 0, _ => False
  | n + 1, s =>
    match evalStepTbDet p progMeta s with
    | .step s' => execOutcomeStateTb p progMeta onDone onFault n s'
    | .done out => onDone out
    | .fault k => onFault k

theorem reachesTbWith_prepend {p : Program} {progMeta : TbProgramMeta}
    {s0 s1 s2 : StateTb} (h01 : StepTbWith p progMeta s0 (.step s1))
    (h12 : ReachesTbWith p progMeta s1 s2) :
    ReachesTbWith p progMeta s0 s2 := by
  induction h12 with
  | refl => exact .tail (.refl s0) h01
  | tail _ hStep ih => exact .tail ih hStep

theorem reachesTbWith_trans {p : Program} {progMeta : TbProgramMeta}
    {s0 s1 s2 : StateTb} (h01 : ReachesTbWith p progMeta s0 s1)
    (h12 : ReachesTbWith p progMeta s1 s2) :
    ReachesTbWith p progMeta s0 s2 := by
  induction h12 with
  | refl => exact h01
  | tail _ hStep ih => exact .tail ih hStep

/-- Lift `runStepsLoopTb = .done out` into `ReachesTbWith` + terminal step. -/
theorem runStepsLoopTb_done_reaches (p : Program) (progMeta : TbProgramMeta)
    (n : Nat) (s : StateTb) (out : TerminalOut)
    (hRun : runStepsLoopTb p progMeta n s = .done out) :
    ∃ s', ReachesTbWith p progMeta s s' ∧ StepTbWith p progMeta s' (.done out) := by
  induction n generalizing s with
  | zero =>
    dsimp only [runStepsLoopTb] at hRun
    cases hRun
  | succ k ih =>
    unfold runStepsLoopTb at hRun
    cases hStep : evalStepTbWith p progMeta 0 s with
    | fault kf =>
      rw [hStep] at hRun
      dsimp only at hRun
      cases hRun
    | done o =>
      rw [hStep] at hRun
      cases hRun
      exact ⟨s, .refl s, 0, validChoiceTb_zero p s, hStep⟩
    | step sNext =>
      rw [hStep] at hRun
      cases ih sNext hRun with
      | intro sEnd hPair =>
        cases hPair with
        | intro hReach hLast =>
          exact ⟨sEnd, reachesTbWith_prepend ⟨0, validChoiceTb_zero p s, hStep⟩ hReach, hLast⟩

/-- Lift `runStepsLoopTb = .fault kf` (`kf ≠ .unsupported`) into
`ReachesTbWith` + faulting step. -/
theorem runStepsLoopTb_fault_reaches (p : Program) (progMeta : TbProgramMeta)
    (n : Nat) (s : StateTb) (kf : FaultKind)
    (hNotUnsupported : kf ≠ .unsupported)
    (hRun : runStepsLoopTb p progMeta n s = .fault kf) :
    ∃ s', ReachesTbWith p progMeta s s' ∧ StepTbWith p progMeta s' (.fault kf) := by
  induction n generalizing s with
  | zero =>
    dsimp only [runStepsLoopTb] at hRun
    cases hRun
    exact absurd rfl hNotUnsupported
  | succ k ih =>
    unfold runStepsLoopTb at hRun
    cases hStep : evalStepTbWith p progMeta 0 s with
    | done o =>
      rw [hStep] at hRun
      dsimp only at hRun
      cases hRun
    | fault kf' =>
      rw [hStep] at hRun
      cases hRun
      exact ⟨s, .refl s, 0, validChoiceTb_zero p s, hStep⟩
    | step sNext =>
      rw [hStep] at hRun
      cases ih sNext hRun with
      | intro sEnd hPair =>
        cases hPair with
        | intro hReach hLast =>
          exact ⟨sEnd, reachesTbWith_prepend ⟨0, validChoiceTb_zero p s, hStep⟩ hReach, hLast⟩

/-- Soundness bridge: `runProgramTbWith ... = .done out → BehaviorTbWith`. -/
theorem runProgramTbWith_done_implies_behavior (p : Program)
    (progMeta : TbProgramMeta) (q : Query) (fuel : Nat) (out : TerminalOut)
    (s0 : StateTb)
    (hInit : initStateTbWith p progMeta q = .ok s0)
    (hRun : runStepsLoopTb p progMeta fuel s0 = .done out) :
    BehaviorTbWith p progMeta q out := by
  unfold BehaviorTbWith ReachesResultTbWith
  rw [hInit]
  exact runStepsLoopTb_done_reaches p progMeta fuel s0 out hRun

/-- Soundness bridge: `runProgramTbWith ... = .fault kf` implies
`ReachesResultTbWith` and `¬ WellFormedTbWith`. -/
theorem runProgramTbWith_fault_implies_ub (p : Program)
    (progMeta : TbProgramMeta) (q : Query) (fuel : Nat) (kf : FaultKind)
    (s0 : StateTb) (hNotUnsupported : kf ≠ .unsupported)
    (hInit : initStateTbWith p progMeta q = .ok s0)
    (hRun : runStepsLoopTb p progMeta fuel s0 = .fault kf) :
    ReachesResultTbWith p progMeta q (.fault kf) ∧
      ¬ WellFormedTbWith p progMeta q := by
  have hReach : ReachesResultTbWith p progMeta q (.fault kf) := by
    unfold ReachesResultTbWith
    rw [hInit]
    exact runStepsLoopTb_fault_reaches p progMeta fuel s0 kf hNotUnsupported hRun
  exact ⟨hReach, fun hWf => hWf.2 kf hReach⟩

theorem runNStepsTb_reaches (p : Program) (progMeta : TbProgramMeta)
    (n : Nat) (s s' : StateTb)
    (hRun : runNStepsTb p progMeta n s = some s') :
    ReachesTbWith p progMeta s s' := by
  induction n generalizing s with
  | zero =>
    dsimp only [runNStepsTb] at hRun
    cases hRun
    exact .refl _
  | succ k ih =>
    unfold runNStepsTb at hRun
    cases hStep : evalStepTbWith p progMeta 0 s with
    | fault kf => rw [hStep] at hRun; dsimp only at hRun; cases hRun
    | done o => rw [hStep] at hRun; dsimp only at hRun; cases hRun
    | step sNext =>
      rw [hStep] at hRun
      exact reachesTbWith_prepend ⟨0, validChoiceTb_zero p s, hStep⟩ (ih sNext hRun)

theorem runProgramTbWith_chunked3_behavior (p : Program)
    (progMeta : TbProgramMeta) (q : Query) (k1 k2 k3 : Nat) (out : TerminalOut)
    (s0 s1 s2 : StateTb)
    (hInit : initStateTbWith p progMeta q = .ok s0)
    (h1 : runNStepsTb p progMeta k1 s0 = some s1)
    (h2 : runNStepsTb p progMeta k2 s1 = some s2)
    (h3 : runStepsLoopTb p progMeta k3 s2 = .done out) :
    BehaviorTbWith p progMeta q out := by
  unfold BehaviorTbWith ReachesResultTbWith
  rw [hInit]
  cases runStepsLoopTb_done_reaches p progMeta k3 s2 out h3 with
  | intro sEnd hPair =>
    cases hPair with
    | intro hReachEnd hLast =>
      have h01 := runNStepsTb_reaches p progMeta k1 s0 s1 h1
      have h12 := runNStepsTb_reaches p progMeta k2 s1 s2 h2
      exact ⟨sEnd, reachesTbWith_trans (reachesTbWith_trans h01 h12) hReachEnd, hLast⟩

theorem runProgramTbWith_chunked4_behavior (p : Program)
    (progMeta : TbProgramMeta) (q : Query) (k1 k2 k3 k4 : Nat)
    (out : TerminalOut) (s0 s1 s2 s3 : StateTb)
    (hInit : initStateTbWith p progMeta q = .ok s0)
    (h1 : runNStepsTb p progMeta k1 s0 = some s1)
    (h2 : runNStepsTb p progMeta k2 s1 = some s2)
    (h3 : runNStepsTb p progMeta k3 s2 = some s3)
    (h4 : runStepsLoopTb p progMeta k4 s3 = .done out) :
    BehaviorTbWith p progMeta q out := by
  unfold BehaviorTbWith ReachesResultTbWith
  rw [hInit]
  cases runStepsLoopTb_done_reaches p progMeta k4 s3 out h4 with
  | intro sEnd hPair =>
    cases hPair with
    | intro hReachEnd hLast =>
      have h01 := runNStepsTb_reaches p progMeta k1 s0 s1 h1
      have h12 := runNStepsTb_reaches p progMeta k2 s1 s2 h2
      have h23 := runNStepsTb_reaches p progMeta k3 s2 s3 h3
      exact ⟨sEnd,
        reachesTbWith_trans (reachesTbWith_trans (reachesTbWith_trans h01 h12) h23)
          hReachEnd,
        hLast⟩

/-- `evalStepTbWith` agrees with `evalStepTbDet` at every choice whenever
`evalStepTbDet` does not fail closed with `.fault .unsupported`. -/
theorem evalStepTbWith_eq_of_det_ne_unsupported {p : Program}
    {progMeta : TbProgramMeta} {s : StateTb} (c : Choice)
    (hNe : evalStepTbDet p progMeta s ≠ .fault .unsupported) :
    evalStepTbWith p progMeta c s = evalStepTbDet p progMeta s := by
  unfold evalStepTbWith
  cases hEv : evalStepTbDet p progMeta s with
  | step _ => rfl
  | done _ => rfl
  | fault k =>
    cases k with
    | undefined => rfl
    | unsupported => exact False.elim (hNe hEv)

/-- If `evalStepTbDet p progMeta s ≠ .fault .unsupported`, every
`StepTbWith p progMeta s r` has `r = evalStepTbDet p progMeta s`. -/
theorem stepTbWith_eq_of_det_ne_unsupported {p : Program}
    {progMeta : TbProgramMeta} {s : StateTb} {r : StepResult StateTb TerminalOut}
    (hNe : evalStepTbDet p progMeta s ≠ .fault .unsupported)
    (hStep : StepTbWith p progMeta s r) :
    r = evalStepTbDet p progMeta s := by
  cases hStep with
  | intro c hc =>
    rw [← hc.2]
    exact evalStepTbWith_eq_of_det_ne_unsupported c hNe

/-- If `evalStepTbDet p progMeta s ≠ .fault .unsupported`, then
`evalStepTbDet p progMeta s` is a `StepTbWith` transition (witnessed by
`c = 0`). -/
theorem stepTbWith_of_det_ne_unsupported {p : Program}
    {progMeta : TbProgramMeta} {s : StateTb}
    (hNe : evalStepTbDet p progMeta s ≠ .fault .unsupported) :
    StepTbWith p progMeta s (evalStepTbDet p progMeta s) :=
  ⟨0, validChoiceTb_zero p s, evalStepTbWith_eq_of_det_ne_unsupported 0 hNe⟩

/-- Determinism + adequacy of `execOutcomeStateTb`: any state satisfying
`execOutcomeStateTb p progMeta post (fun _ => False) fuel s` never faults along
any reachable prefix and every terminal outcome it reaches satisfies `post`. -/
theorem execOutcomeStateTb_sound (p : Program) (progMeta : TbProgramMeta)
    (post : TerminalOut → Prop) :
    ∀ (fuel : Nat) (s : StateTb),
      execOutcomeStateTb p progMeta post (fun _ => False) fuel s →
      (∀ s' k, ReachesTbWith p progMeta s s' →
        ¬ StepTbWith p progMeta s' (.fault k)) ∧
      (∀ s' out, ReachesTbWith p progMeta s s' →
        StepTbWith p progMeta s' (.done out) → post out)
  | 0, _, h => False.elim h
  | fuel + 1, s, h => by
    unfold execOutcomeStateTb at h
    cases hStep : evalStepTbDet p progMeta s with
    | fault kf =>
      rw [hStep] at h
      exact False.elim h
    | done out =>
      rw [hStep] at h
      have hNe : evalStepTbDet p progMeta s ≠ .fault .unsupported := by
        rw [hStep]
        intro hc
        cases hc
      have stepDet : ∀ {r : StepResult StateTb TerminalOut},
          StepTbWith p progMeta s r → StepResult.done out = r :=
        fun hX => ((stepTbWith_eq_of_det_ne_unsupported hNe hX).trans hStep).symm
      have hReachEq : ∀ s', ReachesTbWith p progMeta s s' → s' = s := by
        intro s' hR
        induction hR with
        | refl => rfl
        | tail hR' hSt ih =>
          rw [ih] at hSt
          have hEq := stepDet hSt
          cases hEq
      refine ⟨?_, ?_⟩
      · intro s' k hR hF
        rw [hReachEq s' hR] at hF
        have hEq := stepDet hF
        cases hEq
      · intro s' out' hR hD
        rw [hReachEq s' hR] at hD
        have hEq := stepDet hD
        cases hEq
        exact h
    | step sNext =>
      rw [hStep] at h
      have hNe : evalStepTbDet p progMeta s ≠ .fault .unsupported := by
        rw [hStep]
        intro hc
        cases hc
      have stepDet : ∀ {r : StepResult StateTb TerminalOut},
          StepTbWith p progMeta s r → StepResult.step sNext = r :=
        fun hX => ((stepTbWith_eq_of_det_ne_unsupported hNe hX).trans hStep).symm
      have ih := execOutcomeStateTb_sound p progMeta post fuel sNext h
      have hReachStep : ∀ s', ReachesTbWith p progMeta s s' →
          s' = s ∨ ReachesTbWith p progMeta sNext s' := by
        intro s' hR
        induction hR with
        | refl => exact Or.inl rfl
        | tail hR' hSt ihR =>
          cases ihR with
          | inl hEq =>
            rw [hEq] at hSt
            have hStepEq := stepDet hSt
            cases hStepEq
            exact Or.inr (.refl _)
          | inr hFromNext => exact Or.inr (.tail hFromNext hSt)
      refine ⟨?_, ?_⟩
      · intro s' k hR hF
        cases hReachStep s' hR with
        | inl hEq =>
          rw [hEq] at hF
          have hEq' := stepDet hF
          cases hEq'
        | inr hFromNext => exact ih.1 s' k hFromNext hF
      · intro s' out' hR hD
        cases hReachStep s' hR with
        | inl hEq =>
          rw [hEq] at hD
          have hEq' := stepDet hD
          cases hEq'
        | inr hFromNext => exact ih.2 s' out' hFromNext hD

/-- Whole-program adequacy: `initStateTbWith = .ok s0` plus
`execOutcomeStateTb` proves `WellFormedTbWith` and `BehaviorTbWith → post`. -/
theorem wellFormed_and_post_of_execOutcomeStateTb (p : Program)
    (progMeta : TbProgramMeta) (q : Query) (fuel : Nat)
    (post : TerminalOut → Prop) (s0 : StateTb)
    (hInit : initStateTbWith p progMeta q = .ok s0)
    (hExec : execOutcomeStateTb p progMeta post (fun _ => False) fuel s0) :
    WellFormedTbWith p progMeta q ∧
      (∀ out, BehaviorTbWith p progMeta q out → post out) := by
  have hSound := execOutcomeStateTb_sound p progMeta post fuel s0 hExec
  refine ⟨⟨⟨s0, hInit, fun s _ => ⟨0, validChoiceTb_zero p s⟩⟩, ?_⟩, ?_⟩
  · intro k hFault
    unfold ReachesResultTbWith at hFault
    rw [hInit] at hFault
    cases hFault with
    | intro s' hPair => exact hSound.1 s' k hPair.1 hPair.2
  · intro out hBeh
    unfold BehaviorTbWith ReachesResultTbWith at hBeh
    rw [hInit] at hBeh
    cases hBeh with
    | intro s' hPair => exact hSound.2 s' out hPair.1 hPair.2

/-! ## Part II: Symbolic Disjoint-Allocation Tree Borrows Framing -/

private theorem foldl_findAllocTree_map_ne (aid : AllocId) (t' : MiriAllocTree)
    (hNe : Nat.beq t'.allocId aid = false) :
    ∀ (trees : List MiriAllocTree) (acc : Option MiriAllocTree),
      List.foldl (fun a t => if Nat.beq t.allocId aid then some t else a) acc
        (List.map (fun t => if Nat.beq t.allocId t'.allocId then t' else t) trees) =
      List.foldl (fun a t => if Nat.beq t.allocId aid then some t else a) acc trees
  | [], _ => rfl
  | hd :: tl, acc => by
    dsimp only [List.map, List.foldl]
    cases hEq : Nat.beq hd.allocId t'.allocId with
    | true =>
      have hHd : hd.allocId = t'.allocId := Nat.eq_of_beq_eq_true hEq
      have hIf : (if true = true then t' else hd) = t' := rfl
      rw [hIf, hHd, hNe]
      exact foldl_findAllocTree_map_ne aid t' hNe tl acc
    | false =>
      exact foldl_findAllocTree_map_ne aid t' hNe tl _

/-- Replacing the borrow tree of `t'.allocId` preserves `miriFindAllocTree?`
for every distinct allocation `aid ≠ t'.allocId`. -/
theorem miriFindAllocTree?_miriReplaceAllocTree_ne (aid : AllocId)
    (t' : MiriAllocTree) (trees : List MiriAllocTree)
    (hNe : Nat.beq t'.allocId aid = false) :
    miriFindAllocTree? aid (miriReplaceAllocTree t' trees) =
      miriFindAllocTree? aid trees :=
  foldl_findAllocTree_map_ne aid t' hNe trees none

private theorem ranged_match_ok (st st' : MiriTbState) (allocId : AllocId)
    (tree : List MiriTopoNode)
    {foldRes : List MiriSegment × Nat × Option MiriTbError} (size : Nat)
    (h : (match foldRes.2.2 with
      | some err =>
        MiriTbResult.err
          ({ frames := st.frames
             allocTrees := miriReplaceAllocTree
               { allocId := allocId, tree := tree, segments := foldRes.1 }
               st.allocTrees } : MiriTbState)
          err
      | none =>
        if Nat.beq foldRes.2.1 size then
          MiriTbResult.ok
            ({ frames := st.frames
               allocTrees := miriReplaceAllocTree
                 { allocId := allocId, tree := tree, segments := foldRes.1 }
                 st.allocTrees } : MiriTbState)
        else
          MiriTbResult.err
            ({ frames := st.frames
               allocTrees := miriReplaceAllocTree
                 { allocId := allocId, tree := tree, segments := foldRes.1 }
                 st.allocTrees } : MiriTbState)
            (.uncoveredRange allocId)) = .ok st') :
    st' = { frames := st.frames
            allocTrees := miriReplaceAllocTree
              { allocId := allocId, tree := tree, segments := foldRes.1 }
              st.allocTrees } := by
  cases hErr : foldRes.2.2 with
  | some _ => rw [hErr] at h; cases h
  | none =>
    rw [hErr] at h
    dsimp only at h
    cases hSz : Nat.beq foldRes.2.1 size with
    | true => rw [hSz] at h; cases h; rfl
    | false => rw [hSz] at h; cases h

/-- Any ranged Tree Borrows access on `allocId1` leaves every distinct
allocation `allocId2 ≠ allocId1` borrow tree and protector frame stack
untouched. -/
theorem miriPerformRangedAccess_preserves_other_alloc (st st' : MiriTbState)
    (allocId1 allocId2 : AllocId) (tag off size : Nat)
    (kind : MiriAccessKind) (mode : MiriVisitMode)
    (hNe : Nat.beq allocId1 allocId2 = false)
    (hOk : miriPerformRangedAccess st allocId1 tag off size kind mode = .ok st') :
    st'.frames = st.frames ∧
      miriFindAllocTree? allocId2 st'.allocTrees =
        miriFindAllocTree? allocId2 st.allocTrees := by
  unfold miriPerformRangedAccess at hOk
  cases hFind : miriFindAllocTree? allocId1 st.allocTrees with
  | none => rw [hFind] at hOk; cases hOk
  | some atree =>
    rw [hFind] at hOk
    dsimp only at hOk
    cases hTopo : miriFindTopoNode? tag atree.tree with
    | none => rw [hTopo] at hOk; cases hOk
    | some _ =>
      rw [hTopo] at hOk
      dsimp only at hOk
      have hEq := ranged_match_ok st st' allocId1 atree.tree size hOk
      rw [hEq]
      exact ⟨rfl, miriFindAllocTree?_miriReplaceAllocTree_ne allocId2 _ st.allocTrees hNe⟩

/-- `tbAccessMem` preserves every non-`tbState` field of `StateTb`. -/
theorem tbAccessMem_preserves_non_tb (st st' : StateTb)
    (aid? : Option AllocId) (tagOpt : Option Nat) (off size : Nat)
    (kind : MiriAccessKind)
    (hOk : tbAccessMem st aid? tagOpt off size kind = .ok st') :
    st'.frames = st.frames ∧
    st'.nextFrameId = st.nextFrameId ∧
    st'.nextTag = st.nextTag ∧
    st'.memTags = st.memTags ∧
    st'.allocRootTags = st.allocRootTags ∧
    st'.callerMem = st.callerMem ∧
    st'.mem = st.mem := by
  unfold tbAccessMem at hOk
  cases aid? with
  | none =>
    cases hOk
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some aid =>
    cases tagOpt with
    | none => cases hOk
    | some tag =>
      dsimp only at hOk
      cases hAcc : miriPerformRangedAccess st.tbState aid tag off size kind
          .visitChildrenOfAccessed with
      | err _ _ => rw [hAcc] at hOk; cases hOk
      | ok tb' =>
        rw [hAcc] at hOk
        cases hOk
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `tbAccessMem` on `allocId1` preserves `miriFindAllocTree? allocId2` for
every disjoint allocation `allocId2 ≠ allocId1`. -/
theorem tbAccessMem_preserves_other_alloc (st st' : StateTb)
    (allocId1 allocId2 : AllocId) (tagOpt : Option Nat) (off size : Nat)
    (kind : MiriAccessKind)
    (hNe : Nat.beq allocId1 allocId2 = false)
    (hOk : tbAccessMem st (some allocId1) tagOpt off size kind = .ok st') :
    st'.tbState.frames = st.tbState.frames ∧
      miriFindAllocTree? allocId2 st'.tbState.allocTrees =
        miriFindAllocTree? allocId2 st.tbState.allocTrees := by
  unfold tbAccessMem at hOk
  cases tagOpt with
  | none => cases hOk
  | some tag =>
    dsimp only at hOk
    cases hAcc : miriPerformRangedAccess st.tbState allocId1 tag off size kind
        .visitChildrenOfAccessed with
    | err _ _ => rw [hAcc] at hOk; cases hOk
    | ok tb' =>
      rw [hAcc] at hOk
      cases hOk
      exact miriPerformRangedAccess_preserves_other_alloc st.tbState tb'
        allocId1 allocId2 tag off size kind .visitChildrenOfAccessed hNe hAcc

/-- `miriRegisterProtectorOpt` leaves `allocTrees` completely unchanged. -/
theorem miriRegisterProtectorOpt_preserves_allocTrees (st : MiriTbState)
    (frameIdOpt : Option Nat) (allocId : AllocId) (tag : Nat) :
    (miriRegisterProtectorOpt st frameIdOpt allocId tag).allocTrees =
      st.allocTrees := by
  cases frameIdOpt <;> rfl

/-- `miriRunInsideParentAccesses` on `allocId1` preserves
`miriFindAllocTree? allocId2` for every `allocId2 ≠ allocId1`. -/
theorem miriRunInsideParentAccesses_preserves_other_alloc (st st' : MiriTbState)
    (allocId1 allocId2 : AllocId) (parentTag : Nat) (isShared : Bool)
    (spans : List MiriPreparedSpan)
    (hNe : Nat.beq allocId1 allocId2 = false)
    (hOk : miriRunInsideParentAccesses st allocId1 parentTag isShared spans = .ok st') :
    miriFindAllocTree? allocId2 st'.allocTrees =
      miriFindAllocTree? allocId2 st.allocTrees := by
  induction spans generalizing st with
  | nil =>
    unfold miriRunInsideParentAccesses at hOk
    cases hOk
    rfl
  | cons sp rest ih =>
    unfold miriRunInsideParentAccesses at hOk
    cases hSz : Nat.beq sp.size 0 with
    | true =>
      rw [hSz] at hOk
      exact ih st hOk
    | false =>
      rw [hSz] at hOk
      dsimp only at hOk
      cases hAssoc : miriAssociatedAccess sp.perm with
      | none =>
        rw [hAssoc] at hOk
        dsimp only at hOk
        cases hFind : miriFindAllocTree? allocId1 st.allocTrees with
        | none => rw [hFind] at hOk; cases hOk
        | some atreeCur =>
          rw [hFind] at hOk
          dsimp only at hOk
          cases hCov : miriRangeIsCovered sp.absOff sp.size atreeCur.segments with
          | false => rw [hCov] at hOk; cases hOk
          | true =>
            rw [hCov] at hOk
            exact ih st hOk
      | some kind =>
        rw [hAssoc] at hOk
        dsimp only at hOk
        cases hRo : (!miriKindIsRead kind && isShared) with
        | true => rw [hRo] at hOk; cases hOk
        | false =>
          rw [hRo] at hOk
          dsimp only at hOk
          cases hAcc : miriPerformRangedAccess st allocId1 parentTag sp.absOff
              sp.size kind .visitChildrenOfAccessed with
          | err _ _ => rw [hAcc] at hOk; cases hOk
          | ok st1 =>
            rw [hAcc] at hOk
            have h1 := (miriPerformRangedAccess_preserves_other_alloc st st1
              allocId1 allocId2 parentTag sp.absOff sp.size kind
              .visitChildrenOfAccessed hNe hAcc).2
            rw [ih st1 hOk, h1]

/-- `miriReborrowPrepared` on `allocId1` preserves `miriFindAllocTree? allocId2`
for every `allocId2 ≠ allocId1`. -/
theorem miriReborrowPrepared_preserves_other_alloc (mem : MemoryState)
    (st st' : MiriTbState) (frameIdOpt : Option Nat)
    (allocId1 allocId2 : AllocId) (newTag parentTag : Nat)
    (spans : List MiriPreparedSpan) (outsideLoc : MiriLocState) (size : Nat)
    (hNe : Nat.beq allocId1 allocId2 = false)
    (hOk : miriReborrowPrepared mem st frameIdOpt allocId1 newTag parentTag
      spans outsideLoc size = .ok st') :
    miriFindAllocTree? allocId2 st'.allocTrees =
      miriFindAllocTree? allocId2 st.allocTrees := by
  unfold miriReborrowPrepared at hOk
  cases hFrame : miriCheckFrameOpt frameIdOpt st.frames with
  | error _ => rw [hFrame] at hOk; cases hOk
  | ok _ =>
    rw [hFrame] at hOk
    dsimp only at hOk
    cases hLive : miriIsAllocLiveIn allocId1 mem.allocations with
    | false => rw [hLive] at hOk; cases hOk
    | true =>
      rw [hLive] at hOk
      dsimp only at hOk
      cases hAlloc : miriFindAllocation allocId1 mem.allocations with
      | none => rw [hAlloc] at hOk; cases hOk
      | some a =>
        rw [hAlloc] at hOk
        dsimp only at hOk
        cases hFind : miriFindAllocTree? allocId1 st.allocTrees with
        | none => rw [hFind] at hOk; cases hOk
        | some atree =>
          rw [hFind] at hOk
          dsimp only at hOk
          cases hFresh : miriFindTopoNode? newTag atree.tree with
          | some _ => rw [hFresh] at hOk; cases hOk
          | none =>
            rw [hFresh] at hOk
            dsimp only at hOk
            cases hParent : miriFindTopoNode? parentTag atree.tree with
            | none => rw [hParent] at hOk; cases hOk
            | some _ =>
              rw [hParent] at hOk
              dsimp only at hOk
              cases hRun : miriRunInsideParentAccesses
                  (miriRegisterProtectorOpt st frameIdOpt allocId1 newTag)
                  allocId1 parentTag _ spans with
              | err _ _ => rw [hRun] at hOk; cases hOk
              | ok stAfter =>
                rw [hRun] at hOk
                dsimp only at hOk
                cases hFind2 : miriFindAllocTree? allocId1 stAfter.allocTrees with
                | none => rw [hFind2] at hOk; cases hOk
                | some _ =>
                  rw [hFind2] at hOk
                  dsimp only at hOk
                  cases hOk
                  have hAfter := miriRunInsideParentAccesses_preserves_other_alloc
                    (miriRegisterProtectorOpt st frameIdOpt allocId1 newTag)
                    stAfter allocId1 allocId2 parentTag _ spans hNe hRun
                  rw [miriFindAllocTree?_miriReplaceAllocTree_ne allocId2 _ stAfter.allocTrees hNe,
                    hAfter, miriRegisterProtectorOpt_preserves_allocTrees]

/-- `miriReborrowTagRanged` on `allocId1` preserves
`miriFindAllocTree? allocId2` for every disjoint `allocId2 ≠ allocId1`. -/
theorem miriReborrowTagRanged_preserves_other_alloc (mem : MemoryState)
    (st st' : MiriTbState) (frameIdOpt : Option Nat)
    (allocId1 allocId2 : AllocId) (newTag parentTag actualTag : Nat)
    (rk : MiriRefKind) (isBox : Bool) (mode : MiriRetagMode)
    (implicitWrites : Bool) (facts : MiriTypeFacts) (off size : Nat)
    (hNe : Nat.beq allocId1 allocId2 = false)
    (hOk : miriReborrowTagRanged mem st frameIdOpt allocId1 newTag parentTag
      rk isBox mode implicitWrites facts off size = .ok (st', actualTag)) :
    miriFindAllocTree? allocId2 st'.allocTrees =
      miriFindAllocTree? allocId2 st.allocTrees := by
  unfold miriReborrowTagRanged at hOk
  cases hShould : miriShouldRetag rk isBox mode facts with
  | false =>
    rw [hShould] at hOk
    dsimp only at hOk
    cases hOk
    rfl
  | true =>
    rw [hShould] at hOk
    dsimp only at hOk
    cases hMode : miriModeMatchesProt mode (miriIsProtectedOpt frameIdOpt) with
    | false => rw [hMode] at hOk; cases hOk
    | true =>
      rw [hMode] at hOk
      cases hNorm : miriNormalizeFreezeSpans size facts with
      | none => rw [hNorm] at hOk; cases hOk
      | some normSpans =>
        rw [hNorm] at hOk
        dsimp only at hOk
        cases hPrep : miriPrepareInsideSpans off newTag rk
            (miriIsProtectedOpt frameIdOpt)
            (miriIsProtectedOpt frameIdOpt && implicitWrites) normSpans with
        | error _ => rw [hPrep] at hOk; cases hOk
        | ok prepSpans =>
          rw [hPrep] at hOk
          dsimp only at hOk
          cases hOut : miriInitialOutsideLoc newTag
              (miriSelectRetagPerm rk false facts.isFreeze
                (miriIsProtectedOpt frameIdOpt)
                (miriIsProtectedOpt frameIdOpt && implicitWrites))
              (miriIsProtectedOpt frameIdOpt) with
          | error _ => rw [hOut] at hOk; cases hOk
          | ok outsideLoc =>
            rw [hOut] at hOk
            dsimp only at hOk
            cases hReb : miriReborrowPrepared mem st frameIdOpt allocId1 newTag
                parentTag (if Nat.beq size 0 then [] else prepSpans) outsideLoc size with
            | err _ _ => rw [hReb] at hOk; cases hOk
            | ok st1 =>
              rw [hReb] at hOk
              cases hOk
              exact miriReborrowPrepared_preserves_other_alloc mem st st'
                frameIdOpt allocId1 allocId2 newTag parentTag _ outsideLoc size hNe hReb

/-- `tbReborrowOnePtr` on a pointer into `allocId1` preserves
`miriFindAllocTree? allocId2` for every disjoint `allocId2 ≠ allocId1`. -/
theorem tbReborrowOnePtr_preserves_other_alloc (st st' : StateTb)
    (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool)
    (rk : MiriRefKind) (isBox : Bool) (p : PtrVal) (tval tv' : TbTagVal)
    (facts : MiriTypeFacts) (sz : Nat) (allocId1 allocId2 : AllocId)
    (hAid : p.allocId = some allocId1)
    (hNe : Nat.beq allocId1 allocId2 = false)
    (hOk : tbReborrowOnePtr st frameIdOpt mode implicitWrites rk isBox p tval
      facts sz = .ok (st', tv')) :
    st'.mem = st.mem ∧
      miriFindAllocTree? allocId2 st'.tbState.allocTrees =
        miriFindAllocTree? allocId2 st.tbState.allocTrees := by
  unfold tbReborrowOnePtr at hOk
  rw [hAid] at hOk
  dsimp only at hOk
  cases hTag : tbExtractPtrTag? tval with
  | none => rw [hTag] at hOk; cases hOk
  | some pTag =>
    rw [hTag] at hOk
    dsimp only at hOk
    cases hReb : miriReborrowTagRanged st.mem st.tbState frameIdOpt allocId1
        st.nextTag pTag rk isBox mode implicitWrites facts p.offsetBytes.toNat sz with
    | err _ _ => rw [hReb] at hOk; cases hOk
    | ok pair =>
      rw [hReb] at hOk
      cases pair with
      | mk tb' actualTag =>
        cases hOk
        exact ⟨rfl, miriReborrowTagRanged_preserves_other_alloc st.mem
          st.tbState tb' frameIdOpt allocId1 allocId2 st.nextTag pTag actualTag
          rk isBox mode implicitWrites facts p.offsetBytes.toNat sz hNe hReb⟩

/-! ## Part III: In-Memory Pointer-Tag (`MemPtrTag`) Framing -/

/-- Recording a tag at `(aid1, off1)` leaves `tbLookupMemTag aid2 off2`
unchanged when `aid1 ≠ aid2` or `off1 ≠ off2`. -/
theorem tbLookupMemTag_cons_ne (m : MemPtrTag) (tags : List MemPtrTag)
    (aid off : Nat)
    (hNe : (Nat.beq m.allocId aid && Nat.beq m.byteOffset off) = false) :
    tbLookupMemTag aid off (m :: tags) = tbLookupMemTag aid off tags := by
  change (if Nat.beq m.allocId aid && Nat.beq m.byteOffset off then some m.tag
    else tbLookupMemTag aid off tags) = tbLookupMemTag aid off tags
  rw [hNe]
  rfl

/-- Clearing all tags of `aid1` preserves `tbLookupMemTag aid2 off` for every
`aid2 ≠ aid1`. -/
theorem tbLookupMemTag_tbClearAllocTags_ne (aid1 aid2 off : Nat)
    (tags : List MemPtrTag) (hNe : Nat.beq aid1 aid2 = false) :
    tbLookupMemTag aid2 off (tbClearAllocTags aid1 tags) =
      tbLookupMemTag aid2 off tags := by
  induction tags with
  | nil => rfl
  | cons m rest ih =>
    unfold tbClearAllocTags
    dsimp only [List.filter]
    cases hEq1 : Nat.beq m.allocId aid1 with
    | true =>
      have hM : m.allocId = aid1 := Nat.eq_of_beq_eq_true hEq1
      change tbLookupMemTag aid2 off (tbClearAllocTags aid1 rest) =
        (if Nat.beq m.allocId aid2 && Nat.beq m.byteOffset off then some m.tag
          else tbLookupMemTag aid2 off rest)
      rw [hM, hNe, Bool.false_and]
      exact ih
    | false =>
      change (if Nat.beq m.allocId aid2 && Nat.beq m.byteOffset off then some m.tag
          else tbLookupMemTag aid2 off (tbClearAllocTags aid1 rest)) =
        (if Nat.beq m.allocId aid2 && Nat.beq m.byteOffset off then some m.tag
          else tbLookupMemTag aid2 off rest)
      rw [ih]

/-- Clearing a byte range of `aid1` preserves `tbLookupMemTag aid2 off` for
every distinct allocation `aid2 ≠ aid1`. -/
theorem tbLookupMemTag_tbClearMemTagsRange_ne (aid1 off1 sz1 aid2 off2 : Nat)
    (tags : List MemPtrTag) (hNe : Nat.beq aid1 aid2 = false) :
    tbLookupMemTag aid2 off2 (tbClearMemTagsRange aid1 off1 sz1 tags) =
      tbLookupMemTag aid2 off2 tags := by
  induction tags with
  | nil => rfl
  | cons m rest ih =>
    unfold tbClearMemTagsRange
    dsimp only [List.filter]
    cases hEq1 : Nat.beq m.allocId aid1 with
    | true =>
      have hM : m.allocId = aid1 := Nat.eq_of_beq_eq_true hEq1
      cases hKeep : !(true && Nat.blt 0 sz1 && Nat.blt off1 (m.byteOffset + 8) &&
          Nat.blt m.byteOffset (off1 + sz1)) with
      | true =>
        change (if Nat.beq m.allocId aid2 && Nat.beq m.byteOffset off2 then some m.tag
            else tbLookupMemTag aid2 off2 (tbClearMemTagsRange aid1 off1 sz1 rest)) =
          (if Nat.beq m.allocId aid2 && Nat.beq m.byteOffset off2 then some m.tag
            else tbLookupMemTag aid2 off2 rest)
        rw [ih]
      | false =>
        change tbLookupMemTag aid2 off2 (tbClearMemTagsRange aid1 off1 sz1 rest) =
          (if Nat.beq m.allocId aid2 && Nat.beq m.byteOffset off2 then some m.tag
            else tbLookupMemTag aid2 off2 rest)
        rw [hM, hNe, Bool.false_and]
        exact ih
    | false =>
      change (if Nat.beq m.allocId aid2 && Nat.beq m.byteOffset off2 then some m.tag
          else tbLookupMemTag aid2 off2 (tbClearMemTagsRange aid1 off1 sz1 rest)) =
        (if Nat.beq m.allocId aid2 && Nat.beq m.byteOffset off2 then some m.tag
          else tbLookupMemTag aid2 off2 rest)
      rw [ih]

/-! ## Part IV: Single-Step `evalStepTbWith` Framing Rules -/

/-- A `.nop` statement advances `stmtIdx` by `1` while framing `tbState`,
`mem`, `memTags`, `allocRootTags`, `nextTag`, and `nextFrameId`. -/
theorem evalStepTbWith_nop (p : Program) (progMeta : TbProgramMeta)
    (f : FrameTb) (rest : List FrameTb) (s : StateTb) (body : Body)
    (bb : BasicBlock)
    (hFrames : s.frames = f :: rest)
    (hBody : activeFrameBody p f.frame = some body)
    (hBb : Trusted.MirSemantics.getElem? body.basicBlocks f.frame.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = some .nop) :
    evalStepTbWith p progMeta 0 s =
      .step { s with
        frames :=
          { f with frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1 } } :: rest } := by
  have hDet : evalStepTbDet p progMeta s =
      .step { s with
        frames :=
          { f with frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1 } } :: rest } := by
    unfold evalStepTbDet
    rw [hFrames]
    dsimp only
    rw [hBody]
    dsimp only
    rw [hBb]
    dsimp only
    rw [hStmt]
    rfl
  have hNe : evalStepTbDet p progMeta s ≠ .fault .unsupported := by
    rw [hDet]
    intro hc
    cases hc
  rw [evalStepTbWith_eq_of_det_ne_unsupported 0 hNe]
  exact hDet

/-- A `.goto target` terminator transfers control to `(target, 0)` while framing
`tbState`, `mem`, `memTags`, `allocRootTags`, `nextTag`, and `nextFrameId`. -/
theorem evalStepTbWith_goto (p : Program) (progMeta : TbProgramMeta)
    (f : FrameTb) (rest : List FrameTb) (s : StateTb) (body : Body)
    (bb : BasicBlock) (target : BasicBlockId)
    (hFrames : s.frames = f :: rest)
    (hBody : activeFrameBody p f.frame = some body)
    (hBb : Trusted.MirSemantics.getElem? body.basicBlocks f.frame.blockIdx = some bb)
    (hNone : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (hLen : Nat.beq f.frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .goto target) :
    evalStepTbWith p progMeta 0 s =
      .step { s with
        frames :=
          { f with frame := { f.frame with blockIdx := target, stmtIdx := 0 } } :: rest } := by
  have hDet : evalStepTbDet p progMeta s =
      .step { s with
        frames :=
          { f with frame := { f.frame with blockIdx := target, stmtIdx := 0 } } :: rest } := by
    unfold evalStepTbDet
    rw [hFrames]
    dsimp only
    rw [hBody]
    dsimp only
    rw [hBb]
    dsimp only
    rw [hNone]
    dsimp only
    rw [hLen]
    rw [hTerm]
    dsimp only [evalTerminatorTb, evalTerminatorV2]
    rw [hTerm]
    rfl
  have hNe : evalStepTbDet p progMeta s ≠ .fault .unsupported := by
    rw [hDet]
    intro hc
    cases hc
  rw [evalStepTbWith_eq_of_det_ne_unsupported 0 hNe]
  exact hDet

end Anneal.MirWp

end
