-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.Framework.StepWp

public section

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp

/-! ## Part I: Unified Fuel-Bounded Weakest Precondition & Adequacy -/

/-- Unified structural fuel-bounded weakest precondition over `evalStep`.
Delegates to `Anneal.Framework.StepWp.wpStepOutcome` (`@Nat.rec` into `Prop`)
while preserving the `ValidChoice`-quantified shape expected by downstream
correspondence proofs. -/
@[expose] def wpOutcomeState (p : Program) (onDone : TerminalOut → Prop)
    (onFault : FaultKind → Prop) (fuel : Nat) (s : State) : Prop :=
  wpStepOutcome (ValidChoice p) (evalStep p) onDone onFault fuel s

/-- State-level weakest precondition requiring normal termination satisfying
`post` and forbidding all faults (`onFault := fun _ => False`). -/
abbrev wpState (p : Program) (fuel : Nat) (s : State)
    (post : TerminalOut → Prop) : Prop :=
  wpOutcomeState p post (fun _ => False) fuel s

/-- State-level fault verifier requiring execution from `s` to terminate in
`.fault expected`. -/
abbrev wpFaultState (p : Program) (fuel : Nat) (s : State)
    (expected : FaultKind) : Prop :=
  wpOutcomeState p (fun _ => False) (fun k => k = expected) fuel s

/-- Whole-program fuel-bounded weakest precondition starting from
`initState p q`. -/
@[expose] def wpProg (p : Program) (fuel : Nat) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  match initState p q with
  | .error _ => False
  | .ok s₀ => wpState p fuel s₀ post

/-- Whole-program fuel-bounded fault verifier starting from `initState p q`. -/
@[expose] def wpFaultProg (p : Program) (fuel : Nat) (q : Query)
    (expected : FaultKind) : Prop :=
  match initState p q with
  | .error k => k = expected
  | .ok s₀ => wpFaultState p fuel s₀ expected

/-- Deterministic `c = 0` fast-path structural fuel-bounded execution
predicate over `evalStep p 0`. Concrete runs reduce directly by `rfl` and lift
into `wpOutcomeState` via `wpOutcomeState_of_execOutcomeState`. -/
@[expose] def execOutcomeState (p : Program) (onDone : TerminalOut → Prop)
    (onFault : FaultKind → Prop) (fuel : Nat) (s : State) : Prop :=
  execStepOutcome (evalStep p 0) onDone onFault fuel s

/-- State-level deterministic `c = 0` normal-termination predicate. -/
abbrev execState (p : Program) (fuel : Nat) (s : State)
    (post : TerminalOut → Prop) : Prop :=
  execOutcomeState p post (fun _ => False) fuel s

/-- State-level deterministic `c = 0` fault-termination predicate. -/
abbrev execFaultState (p : Program) (fuel : Nat) (s : State)
    (expected : FaultKind) : Prop :=
  execOutcomeState p (fun _ => False) (fun k => k = expected) fuel s

/-- Whole-program deterministic `c = 0` normal-termination predicate starting
from `initState p q`. -/
@[expose] def execProg (p : Program) (fuel : Nat) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  match initState p q with
  | .error _ => False
  | .ok s₀ => execState p fuel s₀ post

/-- Whole-program deterministic `c = 0` fault-termination predicate starting
from `initState p q`. -/
@[expose] def execFaultProg (p : Program) (fuel : Nat) (q : Query)
    (expected : FaultKind) : Prop :=
  match initState p q with
  | .error k => k = expected
  | .ok s₀ => execFaultState p fuel s₀ expected

/-- Exact equivalence between `ValidChoice`-quantified `wpOutcomeState` and the
deterministic `c = 0` fast path `execOutcomeState`. -/
theorem wpOutcomeState_iff_execOutcomeState {p : Program}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} :
    ∀ {fuel : Nat} {s : State},
      wpOutcomeState p onDone onFault fuel s ↔
      execOutcomeState p onDone onFault fuel s :=
  wpStepPred_iff_execStepPred (c₀ := 0) (fun _ _ => Iff.rfl)

/-- Lift a deterministic `execOutcomeState` derivation into `wpOutcomeState`. -/
theorem wpOutcomeState_of_execOutcomeState {p : Program}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State}
    (h : execOutcomeState p onDone onFault fuel s) :
    wpOutcomeState p onDone onFault fuel s :=
  wpOutcomeState_iff_execOutcomeState.mpr h

/-- Project `wpOutcomeState` onto the deterministic `c = 0` fast path. -/
theorem execOutcomeState_of_wpOutcomeState {p : Program}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State}
    (h : wpOutcomeState p onDone onFault fuel s) :
    execOutcomeState p onDone onFault fuel s :=
  wpOutcomeState_iff_execOutcomeState.mp h

/-- Exact equivalence between `wpProg` and deterministic `execProg`. -/
theorem wpProg_iff_execProg {p : Program} {fuel : Nat} {q : Query}
    {post : TerminalOut → Prop} :
    wpProg p fuel q post ↔ execProg p fuel q post := by
  unfold wpProg execProg
  cases initState p q with
  | error _ => exact Iff.rfl
  | ok _ => exact wpOutcomeState_iff_execOutcomeState

/-- Lift a deterministic `execProg` proof into `wpProg`. -/
theorem wpProg_of_execProg {p : Program} {fuel : Nat} {q : Query}
    {post : TerminalOut → Prop} (h : execProg p fuel q post) :
    wpProg p fuel q post :=
  wpProg_iff_execProg.mpr h

/-- Exact equivalence between `wpFaultProg` and deterministic `execFaultProg`.
-/
theorem wpFaultProg_iff_execFaultProg {p : Program} {fuel : Nat} {q : Query}
    {expected : FaultKind} :
    wpFaultProg p fuel q expected ↔ execFaultProg p fuel q expected := by
  unfold wpFaultProg execFaultProg
  cases initState p q with
  | error _ => exact Iff.rfl
  | ok _ => exact wpOutcomeState_iff_execOutcomeState

/-- Lift a deterministic `execFaultProg` proof into `wpFaultProg`. -/
theorem wpFaultProg_of_execFaultProg {p : Program} {fuel : Nat} {q : Query}
    {expected : FaultKind} (h : execFaultProg p fuel q expected) :
    wpFaultProg p fuel q expected :=
  wpFaultProg_iff_execFaultProg.mpr h

/-- Rule of consequence (covariant outcome weakening) for `wpOutcomeState`. -/
theorem wpOutcomeState_mono {p : Program}
    {onDone₁ onDone₂ : TerminalOut → Prop}
    {onFault₁ onFault₂ : FaultKind → Prop}
    (hDone : ∀ out, onDone₁ out → onDone₂ out)
    (hFault : ∀ k, onFault₁ k → onFault₂ k)
    {fuel : Nat} {s : State}
    (h : wpOutcomeState p onDone₁ onFault₁ fuel s) :
    wpOutcomeState p onDone₂ onFault₂ fuel s :=
  wpStepPred_mono (fun _ => hDone) (fun _ => hFault) h

/-- Fuel weakening: terminating within `fuel₁` steps implies terminating within
any larger budget `fuel₂ ≥ fuel₁`. -/
theorem wpOutcomeState_fuel_mono {p : Program}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel₁ fuel₂ : Nat} {s : State} (hLe : fuel₁ ≤ fuel₂)
    (h : wpOutcomeState p onDone onFault fuel₁ s) :
    wpOutcomeState p onDone onFault fuel₂ s :=
  wpStepPred_fuel_mono hLe h

/-- Whole-program rule of consequence for `wpProg`. -/
theorem wpProg_mono {p : Program} {fuel : Nat} {q : Query}
    {post₁ post₂ : TerminalOut → Prop}
    (hImp : ∀ out, post₁ out → post₂ out)
    (hWp : wpProg p fuel q post₁) :
    wpProg p fuel q post₂ := by
  unfold wpProg at hWp
  unfold wpProg
  cases hInit : initState p q with
  | error _ =>
    rw [hInit] at hWp
    exact False.elim hWp
  | ok s₀ =>
    rw [hInit] at hWp
    exact wpOutcomeState_mono hImp (fun _ h => h) hWp

private theorem reaches_to_stepReaches {p : Program} {s₁ s₂ : State}
    (h : Reaches p s₁ s₂) :
    StepReaches (ValidChoice p) (evalStep p) s₁ s₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hStep ih => exact .tail ih hStep

private theorem stepReaches_to_reaches {p : Program} {s₁ s₂ : State}
    (h : StepReaches (ValidChoice p) (evalStep p) s₁ s₂) :
    Reaches p s₁ s₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hStep ih => exact .tail ih hStep

/-- Prepend a single step `Step p s₁ (.step s₂)` to a reachability chain
`Reaches p s₂ s₃`. -/
theorem Reaches.head {p : Program} {s₁ s₂ s₃ : State}
    (h_first : Step p s₁ (.step s₂))
    (h_rest : Reaches p s₂ s₃) :
    Reaches p s₁ s₃ :=
  stepReaches_to_reaches
    (StepReaches.head h_first (reaches_to_stepReaches h_rest))

/-- Any state `s₂` reachable from `s₁` preserves `wpOutcomeState` at some
remaining fuel `fuel'`. -/
theorem wpOutcomeState_of_reaches
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {s₁ s₂ : State} {fuel : Nat}
    (h_wp : wpOutcomeState p onDone onFault fuel s₁)
    (h_reach : Reaches p s₁ s₂) :
    ∃ fuel', wpOutcomeState p onDone onFault fuel' s₂ :=
  wpStepPred_of_reaches h_wp (reaches_to_stepReaches h_reach)

/-- Every state satisfying `wpOutcomeState` reaches a terminal `.done` or
`.fault` step within `fuel` steps along its witnessed choice path. -/
theorem exists_terminal_of_wpOutcomeState
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State}
    (h_wp : wpOutcomeState p onDone onFault fuel s) :
    ∃ s_end res, Reaches p s s_end ∧ Step p s_end res ∧
      match res with
      | .step _ => False
      | .done out => onDone out
      | .fault k => onFault k := by
  let ⟨s_end, res, hReach, hTerm, hRes⟩ := exists_terminal_of_wpStepPred h_wp
  refine ⟨s_end, res, stepReaches_to_reaches hReach, hTerm, ?_⟩
  cases res with
  | step _ => exact hRes
  | done _ => exact hRes
  | fault _ => exact hRes

/-- No state satisfying `wpOutcomeState` admits an infinite non-terminating
`Step` trace. -/
theorem not_infinite_trace_of_wpOutcomeState
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} (trace : Nat → State)
    (h_wp : wpOutcomeState p onDone onFault fuel (trace 0))
    (h_steps : ∀ n : Nat, Step p (trace n) (.step (trace (n + 1)))) :
    False :=
  not_infinite_trace_of_wpStepPred trace h_wp h_steps

/-- Any `(p, q)` satisfying `wpProg` terminates and therefore cannot diverge. -/
theorem not_diverges_of_wpProg {p : Program} {fuel : Nat} {q : Query}
    {post : TerminalOut → Prop} (h_wp : wpProg p fuel q post) :
    ¬ Diverges p q := by
  intro h_div
  let ⟨s₀, h_init, trace, h_tr0, h_steps⟩ := h_div
  unfold wpProg at h_wp
  rw [h_init, ← h_tr0] at h_wp
  exact not_infinite_trace_of_wpOutcomeState trace h_wp h_steps

/-- Any `(p, q)` satisfying `wpFaultProg` faults in finitely many steps and
therefore cannot diverge. -/
theorem not_diverges_of_wpFaultProg {p : Program} {fuel : Nat} {q : Query}
    {expected : FaultKind} (h_wp : wpFaultProg p fuel q expected) :
    ¬ Diverges p q := by
  intro h_div
  let ⟨s₀, h_init, trace, h_tr0, h_steps⟩ := h_div
  unfold wpFaultProg at h_wp
  rw [h_init, ← h_tr0] at h_wp
  exact not_infinite_trace_of_wpOutcomeState trace h_wp h_steps

/-- Soundness, all-path termination, and productivity of `wpProg`: proving
`wpProg p fuel q post` establishes `SatisfiesPost p q post`, `¬ Diverges p q`,
and the existence of a terminating execution `Behavior p q out ∧ post out`. -/
theorem wellFormed_and_spec_of_wp_base : WpSoundnessClaim wpProg := by
  intro p q fuel post h_wp_orig
  have h_ndiv : ¬ Diverges p q := not_diverges_of_wpProg h_wp_orig
  have h_wp := h_wp_orig
  unfold wpProg at h_wp
  cases h_init : initState p q with
  | error _ =>
    rw [h_init] at h_wp
    exact False.elim h_wp
  | ok s₀ =>
    rw [h_init] at h_wp
    refine ⟨⟨⟨⟨s₀, h_init, ?_⟩, ?_⟩, ?_⟩, h_ndiv, ?_⟩
    · intro s h_reach
      let ⟨fuel', h_wp'⟩ := wpOutcomeState_of_reaches h_wp h_reach
      cases fuel' with
      | zero => exact False.elim h_wp'
      | succ _ => exact h_wp'.1
    · intro k h_fault
      unfold ReachesResult at h_fault
      rw [h_init] at h_fault
      let ⟨s, h_reach, c, hc, h_eval⟩ := h_fault
      let ⟨fuel', h_wp'⟩ := wpOutcomeState_of_reaches h_wp h_reach
      cases fuel' with
      | zero => exact False.elim h_wp'
      | succ _ =>
        have h_branch := h_wp'.2 c hc
        rw [h_eval] at h_branch
        exact h_branch
    · intro out h_beh
      unfold Behavior ReachesResult at h_beh
      rw [h_init] at h_beh
      let ⟨s, h_reach, c, hc, h_eval⟩ := h_beh
      let ⟨fuel', h_wp'⟩ := wpOutcomeState_of_reaches h_wp h_reach
      cases fuel' with
      | zero => exact False.elim h_wp'
      | succ _ =>
        have h_branch := h_wp'.2 c hc
        rw [h_eval] at h_branch
        exact h_branch
    · let ⟨s_end, res, h_reach, h_term, h_res⟩ :=
        exists_terminal_of_wpOutcomeState h_wp
      cases res with
      | step _ => exact False.elim h_res
      | fault _ => exact False.elim h_res
      | done out =>
        refine ⟨out, ?_, h_res⟩
        unfold Behavior ReachesResult
        rw [h_init]
        exact ⟨s_end, h_reach, h_term⟩

/-- Soundness, all-path termination, and exclusivity of `wpFaultProg`: proving
`wpFaultProg p fuel q expected` establishes
`ReachesResult p q (.fault expected)`, rules out any other fault kind
`k ≠ expected`, any normal terminal outcome `.done out`, and divergence
`Diverges p q`, and refutes `WellFormed p q`. -/
theorem reaches_fault_and_exclusive_of_wpFault_base :
    WpFaultSoundnessClaim wpFaultProg := by
  intro p q fuel expected h_wp_orig
  have h_wp := h_wp_orig
  unfold wpFaultProg at h_wp
  cases h_init : initState p q with
  | error k =>
    rw [h_init] at h_wp
    subst h_wp
    have h_reaches_exp : ReachesResult p q (.fault k) := by
      unfold ReachesResult; rw [h_init]
    have h_ndiv : ¬ Diverges p q := by
      intro h_div
      let ⟨_, h_init', _⟩ := h_div
      rw [h_init] at h_init'
      cases h_init'
    refine ⟨h_reaches_exp, ?_, ?_, h_ndiv, fun hwf => hwf.2 k h_reaches_exp⟩
    · intro k' h_ne h_res
      unfold ReachesResult at h_res
      rw [h_init] at h_res
      injection h_res with h_eq
      exact h_ne h_eq
    · intro out h_res
      unfold ReachesResult at h_res
      rw [h_init] at h_res
      cases h_res
  | ok s₀ =>
    have h_ndiv : ¬ Diverges p q := not_diverges_of_wpFaultProg h_wp_orig
    rw [h_init] at h_wp
    let ⟨s_end, res, h_reach, h_term, h_res⟩ :=
      exists_terminal_of_wpOutcomeState h_wp
    cases res with
    | step _ => exact False.elim h_res
    | done _ => exact False.elim h_res
    | fault k_end =>
      dsimp only at h_res
      subst h_res
      have h_reaches_exp : ReachesResult p q (.fault k_end) := by
        unfold ReachesResult; rw [h_init]; exact ⟨s_end, h_reach, h_term⟩
      refine ⟨h_reaches_exp, ?_, ?_, h_ndiv,
        fun hwf => hwf.2 k_end h_reaches_exp⟩
      · intro k h_ne h_res_k
        unfold ReachesResult at h_res_k
        rw [h_init] at h_res_k
        let ⟨s, h_r, c, hc, h_eval⟩ := h_res_k
        let ⟨fuel', h_wp'⟩ := wpOutcomeState_of_reaches h_wp h_r
        cases fuel' with
        | zero => exact False.elim h_wp'
        | succ _ =>
          have h_branch := h_wp'.2 c hc
          rw [h_eval] at h_branch
          exact h_ne h_branch
      · intro out h_res_done
        unfold ReachesResult at h_res_done
        rw [h_init] at h_res_done
        let ⟨s, h_r, c, hc, h_eval⟩ := h_res_done
        let ⟨fuel', h_wp'⟩ := wpOutcomeState_of_reaches h_wp h_r
        cases fuel' with
        | zero => exact False.elim h_wp'
        | succ _ =>
          have h_branch := h_wp'.2 c hc
          rw [h_eval] at h_branch
          exact h_branch

/-- Exact-outcome adequacy corollary deriving `WellFormed`, `Behavior`,
`¬ Diverges`, and `SatisfiesPost` from `wpProg p fuel q (fun o => o = out)`. -/
theorem spec_and_behavior_of_wp_eq {p : Program} {q : Query} {fuel : Nat}
    {out : TerminalOut}
    (h_wp : wpProg p fuel q (fun o => o = out)) :
    WellFormed p q ∧ Behavior p q out ∧ ¬ Diverges p q ∧
      ∀ post : TerminalOut → Prop, post out → SatisfiesPost p q post := by
  let ⟨h_sat, h_ndiv, out', h_beh, h_eq⟩ :=
    wellFormed_and_spec_of_wp_base p q fuel (fun o => o = out) h_wp
  subst h_eq
  refine ⟨h_sat.1, h_beh, h_ndiv, ?_⟩
  intro post h_post
  refine ⟨h_sat.1, fun o h_o => ?_⟩
  rw [h_sat.2 o h_o]
  exact h_post

/-- Establish `PositiveCanaryClaim p q expectedRet` from a `wpProg` proof. -/
theorem positiveCanary_of_wp {p : Program} {q : Query} {fuel : Nat}
    {expectedRet : Val}
    (h_wp : wpProg p fuel q (fun out => out = .returned ⟨expectedRet, ⟨[]⟩⟩)) :
    PositiveCanaryClaim p q expectedRet :=
  let h := spec_and_behavior_of_wp_eq h_wp
  ⟨h.1, h.2.1⟩

/-- Establish `PositiveCanaryClaim p q expectedRet` from a deterministic
`execProg` proof (which reduces directly by `rfl` on concrete programs). -/
theorem positiveCanary_of_exec {p : Program} {q : Query} {fuel : Nat}
    {expectedRet : Val}
    (h_exec :
      execProg p fuel q (fun out => out = .returned ⟨expectedRet, ⟨[]⟩⟩)) :
    PositiveCanaryClaim p q expectedRet :=
  positiveCanary_of_wp (wpProg_of_execProg h_exec)

/-- Establish `NegativeCanaryClaim p q expectedFault otherFault` from a
`wpFaultProg` proof. -/
theorem negativeCanary_of_wpFault {p : Program} {q : Query} {fuel : Nat}
    {expectedFault otherFault : FaultKind}
    (h_ne : otherFault ≠ expectedFault)
    (h_wp : wpFaultProg p fuel q expectedFault) :
    NegativeCanaryClaim p q expectedFault otherFault := by
  let ⟨h_f, h_excl, _, _, h_nwf⟩ :=
    reaches_fault_and_exclusive_of_wpFault_base p q fuel expectedFault h_wp
  exact ⟨h_f, h_excl otherFault h_ne, h_nwf⟩

/-- Establish `NegativeCanaryClaim p q expectedFault otherFault` from a
deterministic `execFaultProg` proof (which reduces directly by `rfl`). -/
theorem negativeCanary_of_execFault {p : Program} {q : Query} {fuel : Nat}
    {expectedFault otherFault : FaultKind}
    (h_ne : otherFault ≠ expectedFault)
    (h_exec : execFaultProg p fuel q expectedFault) :
    NegativeCanaryClaim p q expectedFault otherFault :=
  negativeCanary_of_wpFault h_ne (wpFaultProg_of_execFaultProg h_exec)

/-! ## Part II: Profile v2 Fuel-Bounded Execution & Adequacy -/

/-- Fuel-bounded execution predicate over deterministic Profile v2
small-step transitions `evalStepV2 p`. -/
@[expose] def execOutcomeStateV2 (p : Program) (onDone : TerminalOut → Prop)
    (onFault : FaultKind → Prop) (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun _ => False)
    (fun _ ih st =>
      match evalStepV2 p st with
      | .step st' => ih st'
      | .done out => onDone out
      | .fault k => onFault k)
    fuel s

/-- Profile v2 state-level normal-termination predicate. -/
abbrev execStateV2 (p : Program) (fuel : Nat) (s : State)
    (post : TerminalOut → Prop) : Prop :=
  execOutcomeStateV2 p post (fun _ => False) fuel s

/-- Whole-program Profile v2 normal-termination predicate starting from
`initStateV2 p q`. -/
@[expose] def execProgV2 (p : Program) (fuel : Nat) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  match initStateV2 p q with
  | .error _ => False
  | .ok s₀ => execStateV2 p fuel s₀ post

/-- Prepend a single `StepV2 p s₁ (.step s₂)` to a `ReachesV2 p s₂ s₃` chain. -/
theorem ReachesV2.head {p : Program} {s₁ s₂ s₃ : State}
    (h_first : StepV2 p s₁ (.step s₂))
    (h_rest : ReachesV2 p s₂ s₃) :
    ReachesV2 p s₁ s₃ := by
  induction h_rest with
  | refl => exact ReachesV2.tail (ReachesV2.refl s₁) h_first
  | tail _ h_last ih => exact ReachesV2.tail ih h_last

/-- Whether body `b` contains no statement with the static shape of a
function-pointer `==`/`!=` (`isFnPtrEqNeStmtV2`) and no returning
`CoreCallOp.fnAddrEq` terminator. -/
@[expose] noncomputable def bodyHasNoFnPtrChoice (b : Body) : Bool :=
  b.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt => !isFnPtrEqNeStmtV2 b.locals stmt) &&
      (fnAddrEqTerm? bb.terminator).isNone)

/-- Whether every body of `p` satisfies `bodyHasNoFnPtrChoice`, so that the
demonic function-pointer choice hooks of `evalStepV2Choice` and
`evalStepTbWith` never fire. -/
@[expose] noncomputable def programHasNoFnPtrChoice (p : Program) : Bool :=
  p.bodies.all bodyHasNoFnPtrChoice

/-- Whether every basic block of every body in `p` contains no returning
`CoreCallOp.fmtWriteStr` terminator and `p` has no demonic function-pointer
comparison (`programHasNoFnPtrChoice`), making `StepV2` everywhere
deterministic. The name predates the function-pointer choice; it is kept so
the many concrete `programHasNoFmtWriteStr p = true := by rfl` discharges stay
unchanged. -/
@[expose] noncomputable def programHasNoFmtWriteStr (p : Program) : Bool :=
  p.bodies.all (fun b =>
    b.basicBlocks.all (fun bb => (fmtWriteStrTerm? bb.terminator).isNone)) &&
    programHasNoFnPtrChoice p

/-- Choice `0` is always admissible under `ValidChoiceV2`. -/
theorem validChoiceV2_zero (p : Program) (s : State) : ValidChoiceV2 p s 0 := by
  unfold ValidChoiceV2
  cases isFmtWriteStrStepV2 p s with
  | true => exact Or.inl rfl
  | false =>
    cases isFnPtrChoiceStepV2 p s with
    | true => exact Or.inl rfl
    | false => rfl

/-- Choice `0` is always admissible under `ValidChoiceTb`. -/
theorem validChoiceTb_zero (p : Program) (s : StateTb) : ValidChoiceTb p s 0 := by
  unfold ValidChoiceTb
  cases isFnPtrChoiceStepTb p s with
  | true => exact Or.inl rfl
  | false => rfl

private theorem list_all_getElem {α : Type} {f : α → Bool} :
    ∀ {xs : List α} {i : Nat} {x : α},
      xs.all f = true → Trusted.MirSemantics.getElem? xs i = some x → f x = true
  | [], _, _, _, hGet => by cases hGet
  | a :: xs, 0, x, hAll, hGet => by
    cases hGet
    cases hFa : f a with
    | true => rfl
    | false =>
      change (f a && xs.all f) = true at hAll
      rw [hFa] at hAll
      cases hAll
  | a :: xs, i + 1, x, hAll, hGet => by
    change (f a && xs.all f) = true at hAll
    cases hFa : f a with
    | false => rw [hFa] at hAll; cases hAll
    | true =>
      rw [hFa] at hAll
      exact list_all_getElem hAll hGet

private theorem bool_and_true_left {a b : Bool} (h : (a && b) = true) :
    a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_true_right {a b : Bool} (h : (a && b) = true) :
    b = true := by
  cases a with
  | true => exact h
  | false => cases h

/-- Sysroot numeric bodies (`sysrootNumBody`) contain only one arithmetic
assignment and a `.return_`, so they satisfy `bodyHasNoFnPtrChoice`. -/
theorem sysrootNumBody_noFnPtrChoice (op : SysrootNumOp) :
    bodyHasNoFnPtrChoice (sysrootNumBody op) = true := by
  cases op with
  | mk kind width signed => cases kind <;> rfl

/-- Every body that a frame can execute in a program satisfying
`programHasNoFnPtrChoice` satisfies `bodyHasNoFnPtrChoice`. -/
theorem activeFrameBody_noFnPtrChoice {p : Program}
    (h : programHasNoFnPtrChoice p = true) {frame : FrameState} {body : Body}
    (hBody : activeFrameBody p frame = some body) :
    bodyHasNoFnPtrChoice body = true := by
  unfold activeFrameBody at hBody
  unfold programHasNoFnPtrChoice at h
  cases hSys : frame.sysrootOp? with
  | some op =>
    rw [hSys] at hBody
    cases hBody
    exact sysrootNumBody_noFnPtrChoice op
  | none =>
    rw [hSys] at hBody
    exact list_all_getElem h hBody

/-- No statement of a body satisfying `bodyHasNoFnPtrChoice` has the static
shape of a function-pointer `==`/`!=`. -/
theorem isFnPtrEqNeStmtV2_false_of_noFnPtr {body : Body}
    (h : bodyHasNoFnPtrChoice body = true) {i j : Nat} {bb : BasicBlock}
    {stmt : StatementKind}
    (hBb : Trusted.MirSemantics.getElem? body.basicBlocks i = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements j = some stmt) :
    isFnPtrEqNeStmtV2 body.locals stmt = false := by
  unfold bodyHasNoFnPtrChoice at h
  have hBbOk := list_all_getElem h hBb
  have hS := list_all_getElem (bool_and_true_left hBbOk) hSt
  cases hE : isFnPtrEqNeStmtV2 body.locals stmt with
  | false => rfl
  | true =>
    rw [hE] at hS
    cases hS

/-- No basic block of a body satisfying `bodyHasNoFnPtrChoice` ends in a
returning `CoreCallOp.fnAddrEq` terminator. -/
theorem fnAddrEqTerm?_none_of_noFnPtr {body : Body}
    (h : bodyHasNoFnPtrChoice body = true) {i : Nat} {bb : BasicBlock}
    (hBb : Trusted.MirSemantics.getElem? body.basicBlocks i = some bb) :
    fnAddrEqTerm? bb.terminator = none := by
  unfold bodyHasNoFnPtrChoice at h
  have hBbOk := list_all_getElem h hBb
  have hT := bool_and_true_right hBbOk
  cases hE : fnAddrEqTerm? bb.terminator with
  | none => rfl
  | some _ =>
    rw [hE] at hT
    cases hT

/-- Under `programHasNoFnPtrChoice`, no Profile v2 state is at a demonic
function-pointer comparison. -/
theorem isFnPtrChoiceStepV2_false_of_noFnPtr {p : Program}
    (h : programHasNoFnPtrChoice p = true) (s : State) :
    isFnPtrChoiceStepV2 p s = false := by
  have hProv : isFnPtrProvCmpStepV2 p s = false := by
    unfold isFnPtrProvCmpStepV2
    cases hFrames : s.frames with
    | nil => rfl
    | cons frame callers =>
      dsimp only
      cases hBody : activeFrameBody p frame with
      | none => rfl
      | some body =>
        dsimp only
        cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
        | none => rfl
        | some bb =>
          dsimp only
          cases hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx with
          | none => rfl
          | some stmt =>
            dsimp only
            rw [isFnPtrEqNeStmtV2_false_of_noFnPtr
              (activeFrameBody_noFnPtrChoice h hBody) hBb hSt]
            rfl
  have hAddr : isFnAddrEqStepV2 p s = false := by
    unfold isFnAddrEqStepV2
    cases hFrames : s.frames with
    | nil => rfl
    | cons frame callers =>
      dsimp only
      cases hBody : activeFrameBody p frame with
      | none => rfl
      | some body =>
        dsimp only
        cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
        | none => rfl
        | some bb =>
          dsimp only
          rw [fnAddrEqTerm?_none_of_noFnPtr
            (activeFrameBody_noFnPtrChoice h hBody) hBb]
          cases Nat.beq frame.stmtIdx bb.statements.length <;> rfl
  unfold isFnPtrChoiceStepV2
  rw [hProv, hAddr]
  rfl

/-- Under `programHasNoFnPtrChoice`, no Tree Borrows state is at a demonic
function-pointer comparison. -/
theorem isFnPtrChoiceStepTb_false_of_noFnPtr {p : Program}
    (h : programHasNoFnPtrChoice p = true) (s : StateTb) :
    isFnPtrChoiceStepTb p s = false := by
  have hProv : isFnPtrProvCmpStepTb p s = false := by
    unfold isFnPtrProvCmpStepTb
    cases hFrames : s.frames with
    | nil => rfl
    | cons f rest =>
      dsimp only
      cases hBody : activeFrameBody p f.frame with
      | none => rfl
      | some body =>
        dsimp only
        cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks f.frame.blockIdx with
        | none => rfl
        | some bb =>
          dsimp only
          cases hSt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx with
          | none => rfl
          | some stmt =>
            dsimp only
            rw [isFnPtrEqNeStmtV2_false_of_noFnPtr
              (activeFrameBody_noFnPtrChoice h hBody) hBb hSt]
            rfl
  have hAddr : isFnAddrEqStepTb p s = false := by
    unfold isFnAddrEqStepTb
    cases hFrames : s.frames with
    | nil => rfl
    | cons f rest =>
      dsimp only
      cases hBody : activeFrameBody p f.frame with
      | none => rfl
      | some body =>
        dsimp only
        cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks f.frame.blockIdx with
        | none => rfl
        | some bb =>
          dsimp only
          rw [fnAddrEqTerm?_none_of_noFnPtr
            (activeFrameBody_noFnPtrChoice h hBody) hBb]
          cases Nat.beq f.frame.stmtIdx bb.statements.length <;> rfl
  unfold isFnPtrChoiceStepTb
  rw [hProv, hAddr]
  rfl

/-- Under `programHasNoFnPtrChoice`, `ValidChoiceTb` admits only `c = 0`. -/
theorem validChoiceTb_eq_zero_of_noFnPtr {p : Program}
    (h : programHasNoFnPtrChoice p = true) {s : StateTb} {c : Choice}
    (hc : ValidChoiceTb p s c) : c = 0 := by
  unfold ValidChoiceTb at hc
  rw [isFnPtrChoiceStepTb_false_of_noFnPtr h s] at hc
  exact hc

/-- When `programHasNoFmtWriteStr p = true`, `isFmtWriteStrStepV2 p s = false`
for every state `s`. -/
theorem isFmtWriteStrStepV2_false_of_noFmt {p : Program}
    (hNoFmt : programHasNoFmtWriteStr p = true) (s : State) :
    isFmtWriteStrStepV2 p s = false := by
  unfold isFmtWriteStrStepV2
  cases hFrames : s.frames with
  | nil => rfl
  | cons frame callers =>
    dsimp only
    cases hBody : activeFrameBody p frame with
    | none => rfl
    | some body =>
      dsimp only
      cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
      | none => rfl
      | some bb =>
        dsimp only
        cases hIdx : Nat.beq frame.stmtIdx bb.statements.length with
        | false => rfl
        | true =>
          cases hSys : frame.sysrootOp? with
          | some op =>
            unfold activeFrameBody at hBody
            rw [hSys] at hBody
            cases hBody
            cases hBbIdx : frame.blockIdx with
            | zero =>
              rw [hBbIdx] at hBb
              unfold sysrootNumBody at hBb
              cases op <;> cases hBb <;> rfl
            | succ _ =>
              rw [hBbIdx] at hBb
              unfold sysrootNumBody at hBb
              cases op <;> cases hBb
          | none =>
            unfold activeFrameBody at hBody
            rw [hSys] at hBody
            have hBAll := list_all_getElem (bool_and_true_left hNoFmt) hBody
            have hBbOk := list_all_getElem hBAll hBb
            cases hTerm : fmtWriteStrTerm? bb.terminator with
            | none => rfl
            | some _ =>
              rw [hTerm] at hBbOk
              cases hBbOk

/-- When `programHasNoFmtWriteStr p = true`, `evalStepV2Choice` agrees with
`evalStepV2` on every state and choice. -/
theorem evalStepV2Choice_eq_of_noFmt {p : Program}
    (hNoFmt : programHasNoFmtWriteStr p = true) (c : Choice) (s : State) :
    evalStepV2Choice p c s = evalStepV2 p s := by
  have hFalse := isFmtWriteStrStepV2_false_of_noFmt hNoFmt s
  have hNoFn := bool_and_true_right hNoFmt
  unfold evalStepV2Choice
  cases hEv : evalStepV2 p s with
  | step _ => rfl
  | done _ => rfl
  | fault k =>
    cases k with
    | undefined => rfl
    | unsupported =>
      dsimp only
      unfold isFmtWriteStrStepV2 at hFalse
      cases hFrames : s.frames with
      | nil => rfl
      | cons frame callers =>
        rw [hFrames] at hFalse
        dsimp only at hFalse
        dsimp only
        cases hBody : activeFrameBody p frame with
        | none => rfl
        | some body =>
          rw [hBody] at hFalse
          dsimp only at hFalse
          dsimp only
          have hBodyOk := activeFrameBody_noFnPtrChoice hNoFn hBody
          cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
          | none => rfl
          | some bb =>
            rw [hBb] at hFalse
            dsimp only at hFalse
            dsimp only
            cases hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx with
            | some stmt =>
              dsimp only
              rw [isFnPtrEqNeStmtV2_false_of_noFnPtr hBodyOk hBb hSt]
              rfl
            | none =>
              dsimp only
              rw [fnAddrEqTerm?_none_of_noFnPtr hBodyOk hBb]
              cases hIdx : Nat.beq frame.stmtIdx bb.statements.length with
              | false => rfl
              | true =>
                rw [hIdx] at hFalse
                cases hTerm : fmtWriteStrTerm? bb.terminator with
                | none => rfl
                | some _ =>
                  rw [hTerm] at hFalse
                  cases hFalse

/-- When `evalStepV2 p s ≠ .fault .unsupported`, `evalStepV2Choice p c s` equals
`evalStepV2 p s` for every choice `c`. -/
theorem evalStepV2Choice_eq_of_ne_unsupported {p : Program} {s : State}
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

/-- If `evalStepV2 p s ≠ .fault .unsupported`, then any `StepV2 p s r` equals
`evalStepV2 p s`. -/
theorem stepV2_eq_of_evalStepV2_ne_unsupported {p : Program} {s : State}
    {r : StepResult State TerminalOut}
    (hNe : evalStepV2 p s ≠ .fault .unsupported) (hStep : StepV2 p s r) :
    r = evalStepV2 p s := by
  let ⟨c, _, hEval⟩ := hStep
  rw [← hEval]
  exact evalStepV2Choice_eq_of_ne_unsupported c hNe

/-- If `evalStepV2 p s ≠ .fault .unsupported`, `evalStepV2 p s` is a valid
`StepV2` transition (witnessed by `c = 0`). -/
theorem stepV2_of_evalStepV2_ne_unsupported {p : Program} {s : State}
    (hNe : evalStepV2 p s ≠ .fault .unsupported) :
    StepV2 p s (evalStepV2 p s) :=
  ⟨0, validChoiceV2_zero p s, evalStepV2Choice_eq_of_ne_unsupported 0 hNe⟩

/-- Any state reachable via `ReachesV2` preserves `execOutcomeStateV2` at some
positive remaining fuel whenever `onFault` excludes `.unsupported`. -/
theorem execOutcomeStateV2_of_reaches
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {s₁ s₂ : State} {fuel : Nat}
    (h_exec : execOutcomeStateV2 p onDone onFault fuel s₁)
    (h_reach : ReachesV2 p s₁ s₂)
    (h_no_unsup : ¬ onFault .unsupported) :
    ∃ fuel', execOutcomeStateV2 p onDone onFault fuel' s₂ := by
  induction h_reach with
  | refl => exact ⟨fuel, h_exec⟩
  | @tail sMid sNext _ h_step ih =>
    let ⟨fuel₁, h_e₁⟩ := ih
    cases fuel₁ with
    | zero => exact False.elim h_e₁
    | succ fuel₂ =>
      change (match evalStepV2 p sMid with
        | .step st' => execOutcomeStateV2 p onDone onFault fuel₂ st'
        | .done out => onDone out
        | .fault k => onFault k) at h_e₁
      have h_ne : evalStepV2 p sMid ≠ .fault .unsupported := by
        intro hU
        rw [hU] at h_e₁
        exact h_no_unsup h_e₁
      have h_eval' : evalStepV2 p sMid = .step sNext :=
        (stepV2_eq_of_evalStepV2_ne_unsupported h_ne h_step).symm
      rw [h_eval'] at h_e₁
      exact ⟨fuel₂, h_e₁⟩

/-- `execOutcomeStateV2_of_reaches` for arbitrary `onFault` when
`programHasNoFmtWriteStr p = true`. -/
theorem execOutcomeStateV2_of_reaches_of_noFmt
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {s₁ s₂ : State} {fuel : Nat}
    (h_noFmt : programHasNoFmtWriteStr p = true)
    (h_exec : execOutcomeStateV2 p onDone onFault fuel s₁)
    (h_reach : ReachesV2 p s₁ s₂) :
    ∃ fuel', execOutcomeStateV2 p onDone onFault fuel' s₂ := by
  induction h_reach with
  | refl => exact ⟨fuel, h_exec⟩
  | @tail sMid sNext _ h_step ih =>
    let ⟨fuel₁, h_e₁⟩ := ih
    cases fuel₁ with
    | zero => exact False.elim h_e₁
    | succ fuel₂ =>
      let ⟨c, _, h_eval⟩ := h_step
      rw [evalStepV2Choice_eq_of_noFmt h_noFmt c sMid] at h_eval
      change (match evalStepV2 p sMid with
        | .step st' => execOutcomeStateV2 p onDone onFault fuel₂ st'
        | .done out => onDone out
        | .fault k => onFault k) at h_e₁
      rw [h_eval] at h_e₁
      exact ⟨fuel₂, h_e₁⟩

/-- Every state satisfying `execOutcomeStateV2` (with `¬ onFault .unsupported`)
reaches a terminal `.done` or `.fault` step within `fuel` steps. -/
theorem exists_terminal_of_execOutcomeStateV2
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State}
    (h_exec : execOutcomeStateV2 p onDone onFault fuel s)
    (h_no_unsup : ¬ onFault .unsupported) :
    ∃ s_end res, ReachesV2 p s s_end ∧ StepV2 p s_end res ∧
      match res with
      | .step _ => False
      | .done out => onDone out
      | .fault k => onFault k := by
  induction fuel generalizing s with
  | zero => exact False.elim h_exec
  | succ f ih =>
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p onDone onFault f st'
      | .done out => onDone out
      | .fault k => onFault k) at h_exec
    cases h_eval : evalStepV2 p s with
    | step s' =>
      rw [h_eval] at h_exec
      have h_ne : evalStepV2 p s ≠ .fault .unsupported := by rw [h_eval]; intro h; cases h
      have h_st : StepV2 p s (.step s') := by
        rw [← h_eval]; exact stepV2_of_evalStepV2_ne_unsupported h_ne
      let ⟨s_end, res, h_reach, h_term, h_res⟩ := ih h_exec
      exact ⟨s_end, res, ReachesV2.head h_st h_reach, h_term, h_res⟩
    | done out =>
      rw [h_eval] at h_exec
      have h_ne : evalStepV2 p s ≠ .fault .unsupported := by rw [h_eval]; intro h; cases h
      have h_st : StepV2 p s (.done out) := by
        rw [← h_eval]; exact stepV2_of_evalStepV2_ne_unsupported h_ne
      exact ⟨s, .done out, ReachesV2.refl s, h_st, h_exec⟩
    | fault k =>
      rw [h_eval] at h_exec
      cases k with
      | unsupported => exact False.elim (h_no_unsup h_exec)
      | undefined =>
        have h_ne : evalStepV2 p s ≠ .fault .unsupported := by rw [h_eval]; intro h; cases h
        have h_st : StepV2 p s (.fault .undefined) := by
          rw [← h_eval]; exact stepV2_of_evalStepV2_ne_unsupported h_ne
        exact ⟨s, .fault .undefined, ReachesV2.refl s, h_st, h_exec⟩

/-- `exists_terminal_of_execOutcomeStateV2` for arbitrary `onFault` when
`programHasNoFmtWriteStr p = true`. -/
theorem exists_terminal_of_execOutcomeStateV2_of_noFmt
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {fuel : Nat} {s : State}
    (h_noFmt : programHasNoFmtWriteStr p = true)
    (h_exec : execOutcomeStateV2 p onDone onFault fuel s) :
    ∃ s_end res, ReachesV2 p s s_end ∧ StepV2 p s_end res ∧
      match res with
      | .step _ => False
      | .done out => onDone out
      | .fault k => onFault k := by
  induction fuel generalizing s with
  | zero => exact False.elim h_exec
  | succ f ih =>
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p onDone onFault f st'
      | .done out => onDone out
      | .fault k => onFault k) at h_exec
    have h_step0 : StepV2 p s (evalStepV2 p s) :=
      ⟨0, validChoiceV2_zero p s, evalStepV2Choice_eq_of_noFmt h_noFmt 0 s⟩
    cases h_eval : evalStepV2 p s with
    | step s' =>
      rw [h_eval] at h_exec h_step0
      let ⟨s_end, res, h_reach, h_term, h_res⟩ := ih h_exec
      exact ⟨s_end, res, ReachesV2.head h_step0 h_reach, h_term, h_res⟩
    | done out =>
      rw [h_eval] at h_exec h_step0
      exact ⟨s, .done out, ReachesV2.refl s, h_step0, h_exec⟩
    | fault k =>
      rw [h_eval] at h_exec h_step0
      exact ⟨s, .fault k, ReachesV2.refl s, h_step0, h_exec⟩

/-- No state satisfying `execOutcomeStateV2` (with `¬ onFault .unsupported`)
admits an infinite `StepV2` trace. -/
theorem not_infinite_trace_of_execOutcomeStateV2
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (h_no_unsup : ¬ onFault .unsupported) :
    ∀ {fuel : Nat} (trace : Nat → State),
      execOutcomeStateV2 p onDone onFault fuel (trace 0) →
      (∀ n : Nat, StepV2 p (trace n) (.step (trace (n + 1)))) →
      False
  | 0, _, h_exec, _ => h_exec
  | fuel + 1, trace, h_exec, h_steps => by
    change (match evalStepV2 p (trace 0) with
      | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
      | .done out => onDone out
      | .fault k => onFault k) at h_exec
    have h_ne : evalStepV2 p (trace 0) ≠ .fault .unsupported := by
      intro hU
      rw [hU] at h_exec
      exact h_no_unsup h_exec
    have h_eval' : evalStepV2 p (trace 0) = .step (trace 1) :=
      (stepV2_eq_of_evalStepV2_ne_unsupported h_ne (h_steps 0)).symm
    rw [h_eval'] at h_exec
    exact not_infinite_trace_of_execOutcomeStateV2 h_no_unsup
      (fun n => trace (n + 1)) h_exec (fun n => h_steps (n + 1))

/-- `not_infinite_trace_of_execOutcomeStateV2` for arbitrary `onFault` when
`programHasNoFmtWriteStr p = true`. -/
theorem not_infinite_trace_of_execOutcomeStateV2_of_noFmt
    {p : Program} {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (h_noFmt : programHasNoFmtWriteStr p = true) :
    ∀ {fuel : Nat} (trace : Nat → State),
      execOutcomeStateV2 p onDone onFault fuel (trace 0) →
      (∀ n : Nat, StepV2 p (trace n) (.step (trace (n + 1)))) →
      False
  | 0, _, h_exec, _ => h_exec
  | fuel + 1, trace, h_exec, h_steps => by
    let ⟨c, _, h_eval⟩ := h_steps 0
    rw [evalStepV2Choice_eq_of_noFmt h_noFmt c (trace 0)] at h_eval
    change (match evalStepV2 p (trace 0) with
      | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
      | .done out => onDone out
      | .fault k => onFault k) at h_exec
    rw [h_eval] at h_exec
    exact not_infinite_trace_of_execOutcomeStateV2_of_noFmt h_noFmt
      (fun n => trace (n + 1)) h_exec (fun n => h_steps (n + 1))

/-- Exact-outcome adequacy theorem for Profile v2 `execProgV2`: derives
`WellFormedV2`, `BehaviorV2`, `¬ DivergesV2`, and `SatisfiesPostV2` directly. -/
theorem spec_and_behaviorV2_of_exec_eq {p : Program} {q : Query} {fuel : Nat}
    {out : TerminalOut}
    (h_exec : execProgV2 p fuel q (fun o => o = out)) :
    WellFormedV2 p q ∧ BehaviorV2 p q out ∧ ¬ DivergesV2 p q ∧
      ∀ post : TerminalOut → Prop, post out → SatisfiesPostV2 p q post := by
  have h_ndiv : ¬ DivergesV2 p q := by
    intro h_div
    let ⟨s₀, h_init, trace, h_tr0, h_steps⟩ := h_div
    unfold execProgV2 at h_exec
    rw [h_init, ← h_tr0] at h_exec
    exact not_infinite_trace_of_execOutcomeStateV2 (fun h => h) trace h_exec h_steps
  unfold execProgV2 at h_exec
  cases h_init : initStateV2 p q with
  | error _ => rw [h_init] at h_exec; exact False.elim h_exec
  | ok s₀ =>
    rw [h_init] at h_exec
    have h_wf : WellFormedV2 p q := by
      refine ⟨⟨s₀, h_init, fun s _ => ⟨0, validChoiceV2_zero p s⟩⟩, ?_⟩
      intro k h_fault
      unfold ReachesResultV2 at h_fault
      rw [h_init] at h_fault
      let ⟨s, h_reach, h_st⟩ := h_fault
      let ⟨fuel', h_e'⟩ := execOutcomeStateV2_of_reaches h_exec h_reach (fun h => h)
      cases fuel' with
      | zero => exact False.elim h_e'
      | succ f' =>
        change (match evalStepV2 p s with
          | .step st' => execOutcomeStateV2 p (fun o => o = out) (fun _ => False) f' st'
          | .done o => o = out
          | .fault _ => False) at h_e'
        have h_ne : evalStepV2 p s ≠ .fault .unsupported := by
          intro hU; rw [hU] at h_e'; exact h_e'
        have h_eval' : evalStepV2 p s = .fault k :=
          (stepV2_eq_of_evalStepV2_ne_unsupported h_ne h_st).symm
        rw [h_eval'] at h_e'
        exact h_e'
    have h_beh : BehaviorV2 p q out := by
      let ⟨s_end, res, h_reach, h_term, h_res⟩ :=
        exists_terminal_of_execOutcomeStateV2 h_exec (fun h => h)
      cases res with
      | step _ => exact False.elim h_res
      | fault _ => exact False.elim h_res
      | done out' =>
        dsimp only at h_res
        subst h_res
        unfold BehaviorV2 ReachesResultV2
        rw [h_init]
        exact ⟨s_end, h_reach, h_term⟩
    refine ⟨h_wf, h_beh, h_ndiv, fun post h_post => ⟨h_wf, fun out' h_b => ?_⟩⟩
    unfold BehaviorV2 ReachesResultV2 at h_b
    rw [h_init] at h_b
    let ⟨s, h_reach, h_st⟩ := h_b
    let ⟨fuel', h_e'⟩ := execOutcomeStateV2_of_reaches h_exec h_reach (fun h => h)
    cases fuel' with
    | zero => exact False.elim h_e'
    | succ f' =>
      change (match evalStepV2 p s with
        | .step st' => execOutcomeStateV2 p (fun o => o = out) (fun _ => False) f' st'
        | .done o => o = out
        | .fault _ => False) at h_e'
      have h_ne : evalStepV2 p s ≠ .fault .unsupported := by
        intro hU; rw [hU] at h_e'; exact h_e'
      have h_eval' : evalStepV2 p s = .done out' :=
        (stepV2_eq_of_evalStepV2_ne_unsupported h_ne h_st).symm
      rw [h_eval'] at h_e'
      rw [h_e']
      exact h_post

/-- Profile v2 adequacy theorem for `execProgV2` with an arbitrary
postcondition, discharging the trusted `ExecSoundnessClaimV2`. -/
theorem wellFormed_and_spec_of_execV2_base : ExecSoundnessClaimV2 execProgV2 := by
  intro p q fuel post h_exec
  have h_ndiv : ¬ DivergesV2 p q := by
    intro h_div
    let ⟨s₀, h_init, trace, h_tr0, h_steps⟩ := h_div
    unfold execProgV2 at h_exec
    rw [h_init, ← h_tr0] at h_exec
    exact not_infinite_trace_of_execOutcomeStateV2 (fun h => h) trace h_exec h_steps
  unfold execProgV2 at h_exec
  cases h_init : initStateV2 p q with
  | error _ => rw [h_init] at h_exec; exact False.elim h_exec
  | ok s₀ =>
    rw [h_init] at h_exec
    have h_wf : WellFormedV2 p q := by
      refine ⟨⟨s₀, h_init, fun s _ => ⟨0, validChoiceV2_zero p s⟩⟩, ?_⟩
      intro k h_fault
      unfold ReachesResultV2 at h_fault
      rw [h_init] at h_fault
      let ⟨s, h_reach, h_st⟩ := h_fault
      let ⟨fuel', h_e'⟩ := execOutcomeStateV2_of_reaches h_exec h_reach (fun h => h)
      cases fuel' with
      | zero => exact False.elim h_e'
      | succ f' =>
        change (match evalStepV2 p s with
          | .step st' => execOutcomeStateV2 p post (fun _ => False) f' st'
          | .done o => post o
          | .fault _ => False) at h_e'
        have h_ne : evalStepV2 p s ≠ .fault .unsupported := by
          intro hU; rw [hU] at h_e'; exact h_e'
        have h_eval' : evalStepV2 p s = .fault k :=
          (stepV2_eq_of_evalStepV2_ne_unsupported h_ne h_st).symm
        rw [h_eval'] at h_e'
        exact h_e'
    refine ⟨⟨h_wf, fun out' h_b => ?_⟩, h_ndiv, ?_⟩
    · unfold BehaviorV2 ReachesResultV2 at h_b
      rw [h_init] at h_b
      let ⟨s, h_reach, h_st⟩ := h_b
      let ⟨fuel', h_e'⟩ := execOutcomeStateV2_of_reaches h_exec h_reach (fun h => h)
      cases fuel' with
      | zero => exact False.elim h_e'
      | succ f' =>
        change (match evalStepV2 p s with
          | .step st' => execOutcomeStateV2 p post (fun _ => False) f' st'
          | .done o => post o
          | .fault _ => False) at h_e'
        have h_ne : evalStepV2 p s ≠ .fault .unsupported := by
          intro hU; rw [hU] at h_e'; exact h_e'
        have h_eval' : evalStepV2 p s = .done out' :=
          (stepV2_eq_of_evalStepV2_ne_unsupported h_ne h_st).symm
        rw [h_eval'] at h_e'
        exact h_e'
    · let ⟨s_end, res, h_reach, h_term, h_res⟩ :=
        exists_terminal_of_execOutcomeStateV2 h_exec (fun h => h)
      cases res with
      | step _ => exact False.elim h_res
      | fault _ => exact False.elim h_res
      | done out' =>
        refine ⟨out', ?_, h_res⟩
        unfold BehaviorV2 ReachesResultV2
        rw [h_init]
        exact ⟨s_end, h_reach, h_term⟩

/-- Profile v2 contract-soundness theorem tying `SafeContractV2` and
`EffectMaskV2` to `execProgV2`, discharging the trusted
`SafeContractSoundnessClaimV2`. -/
theorem safeContract_soundness_of_execV2_base :
    SafeContractSoundnessClaimV2 execProgV2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q fuel contract hExec hPre
    exact (wellFormed_and_spec_of_execV2_base p q fuel (contract.post q)
      (hExec hPre)).1
  · intro p defId body contract hBody hAdm hAll
    refine ⟨hBody, hAdm, fun q hValid hPre => ?_⟩
    let ⟨fuel, hExec⟩ := hAll q hValid hPre
    exact (wellFormed_and_spec_of_execV2_base (entryProgForBody p defId) q fuel
      (contract.post q) hExec).1
  · intro mask pre postRet postUnw postAb q cm hMask hPost
    have h1 := hPost.1
    rw [hMask] at h1
    cases h1
  · intro mask pre postRet postUnw postAb q cm hMask hPost
    have h1 := hPost.1
    rw [hMask] at h1
    cases h1
  · intro pre postRet postUnw postAb q cm
    refine ⟨?_, ?_⟩
    · intro hPost; cases hPost.1
    · intro hPost; cases hPost.1

end Anneal.MirWp

end
