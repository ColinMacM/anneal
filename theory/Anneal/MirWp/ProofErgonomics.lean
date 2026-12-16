-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2StepShield

public section

/-!
# Profile v2 `MirWp` Proof-Ergonomics Normalization Lemmas

Opt-in, zero-TCB Pass-1 lemmas targeting three recurring defeq-sensitive proof
patterns in Profile v2 verification proofs:

1. **Dependent-match generalization elimination:** equality-carrying eliminators
   and congruence/transport lemmas for `Bool`, `Option`, `Except`, `RunsV2`,
   `RunsToV2`, and `checkValV2` so proof scripts do not need brittle
   `(generalizing := false)` binder annotations or manual `change RunsV2 ...`
   recasts when branching on values or outcomes.
2. **`SwitchInt` and branch hypothesis propagation:** zero-`whnf` normalization
   lemmas for `evalBoolSwitchBranches` and `evalSwitchBranches`, arity-stable
   `evalTerminatorV2` and `evalStepV2` stepping shields (both single-frame and
   multi-frame `callers`), and hypothesis-propagating `RunsV2` / `RunsToV2`
   branching rules that split directly into branch subgoals with the branch
   equality (`b = true`/`false`, `truncateBits w sv.bits = caseBits`/`≠`,
   `n = 0`/`n ≠ 0`, `d = 0`/`d = 1`) already in context.
3. **Post-move `liveUninitSlot` vs `.immediate none` normalization:** complete
   constructor-level `@[simp]` equations for `liveUninitSlot` (separating
   zero-sized `.unit` and ZST `.enum` slots from `.immediate none`) paired with
   normalized `readPlaceV2`, `evalOperandToSlotV2`, `evalPrimitiveOperandV2`,
   `evalRvalueV2`, `StorageLive`, `StorageDead`, `Nop`, and `Goto` step lemmas.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## 1. Dependent-Match Generalization Elimination -/

/-- Case-split on `b : Bool` while retaining `b = true` / `b = false` in
context without generalizing other hypotheses. -/
theorem bool_cases_eq {P : Prop} (b : Bool)
    (hTrue : b = true → P) (hFalse : b = false → P) : P := by
  cases b with
  | true => exact hTrue rfl
  | false => exact hFalse rfl

/-- Dependent eliminator on `b : Bool` supplying `b = true` / `b = false` to
each branch without `(generalizing := false)` binder gymnastics. -/
theorem bool_elim_eq {P : Bool → Prop} (b : Bool)
    (hTrue : b = true → P true) (hFalse : b = false → P false) : P b := by
  cases b with
  | true => exact hTrue rfl
  | false => exact hFalse rfl

/-- Case-split on `o : Option α` while supplying `o = none` / `o = some a`
directly to each branch without generalizing surrounding hypotheses. -/
theorem option_cases_eq {α : Type u} {P : Prop} (o : Option α)
    (hNone : o = none → P) (hSome : ∀ a, o = some a → P) : P := by
  cases o with
  | none => exact hNone rfl
  | some a => exact hSome a rfl

/-- Dependent eliminator on `o : Option α` supplying `o = none` / `o = some a`
to each branch without generalizing surrounding hypotheses. -/
theorem option_elim_eq {α : Type u} {P : Option α → Prop} (o : Option α)
    (hNone : o = none → P none) (hSome : ∀ a, o = some a → P (some a)) :
    P o := by
  cases o with
  | none => exact hNone rfl
  | some a => exact hSome a rfl

/-- Case-split on `r : Except ε α` while supplying `r = .error e` /
`r = .ok a` directly to each branch without generalizing other hypotheses. -/
theorem except_cases_eq {ε α : Type u} {P : Prop} (r : Except ε α)
    (hErr : ∀ e, r = .error e → P) (hOk : ∀ a, r = .ok a → P) : P := by
  cases r with
  | error e => exact hErr e rfl
  | ok a => exact hOk a rfl

/-- Dependent eliminator on `r : Except ε α` supplying `r = .error e` /
`r = .ok a` to each branch without generalizing other hypotheses. -/
theorem except_elim_eq {ε α : Type u} {P : Except ε α → Prop} (r : Except ε α)
    (hErr : ∀ e, r = .error e → P (.error e))
    (hOk : ∀ a, r = .ok a → P (.ok a)) : P r := by
  cases r with
  | error e => exact hErr e rfl
  | ok a => exact hOk a rfl

/-- Reduce a value-level `Option` match using `o = none`. -/
theorem option_match_none {α : Type u} {β : Type v} {o : Option α}
    {n : β} {s : α → β} (h : o = none) :
    (match o with | none => n | some a => s a) = n := by
  subst h; rfl

/-- Reduce a value-level `Option` match using `o = some a`. -/
theorem option_match_some {α : Type u} {β : Type v} {o : Option α} {a : α}
    {n : β} {s : α → β} (h : o = some a) :
    (match o with | none => n | some x => s x) = s a := by
  subst h; rfl

/-- Reduce a value-level `Except` match using `r = .error e`. -/
theorem except_match_error {ε α : Type u} {β : Type v} {r : Except ε α}
    {e : ε} {fe : ε → β} {fo : α → β} (h : r = .error e) :
    (match r with | .error x => fe x | .ok x => fo x) = fe e := by
  subst h; rfl

/-- Reduce a value-level `Except` match using `r = .ok a`. -/
theorem except_match_ok {ε α : Type u} {β : Type v} {r : Except ε α}
    {a : α} {fe : ε → β} {fo : α → β} (h : r = .ok a) :
    (match r with | .error x => fe x | .ok x => fo x) = fo a := by
  subst h; rfl

/-- Introduce a `Prop`-valued `Option` match from `o = none`. -/
theorem option_match_prop_none {α : Type u} {o : Option α}
    {N : Prop} {S : α → Prop} (h : o = none) (hN : N) :
    (match o with | none => N | some a => S a) := by
  subst h; exact hN

/-- Introduce a `Prop`-valued `Option` match from `o = some a`. -/
theorem option_match_prop_some {α : Type u} {o : Option α} {a : α}
    {N : Prop} {S : α → Prop} (h : o = some a) (hS : S a) :
    (match o with | none => N | some x => S x) := by
  subst h; exact hS

/-- Introduce a `Prop`-valued `Except` match from `r = .error e`. -/
theorem except_match_prop_error {ε α : Type u} {r : Except ε α} {e : ε}
    {E : ε → Prop} {O : α → Prop} (h : r = .error e) (hE : E e) :
    (match r with | .error x => E x | .ok x => O x) := by
  subst h; exact hE

/-- Introduce a `Prop`-valued `Except` match from `r = .ok a`. -/
theorem except_match_prop_ok {ε α : Type u} {r : Except ε α} {a : α}
    {E : ε → Prop} {O : α → Prop} (h : r = .ok a) (hO : O a) :
    (match r with | .error x => E x | .ok x => O x) := by
  subst h; exact hO

/-- Transport `RunsV2` across a state equality without rewriting under
quantifiers. -/
theorem runsV2_of_state_eq {p : Program} {post : TerminalOut → Prop}
    {s₁ s₂ : State} (hEq : s₁ = s₂) (hRun : RunsV2 p post s₂) :
    RunsV2 p post s₁ := by
  subst hEq; exact hRun

private theorem execOutcomeStateV2_mono {p : Program}
    {post₁ post₂ : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hImp : ∀ o, post₁ o → post₂ o) :
    ∀ {fuel : Nat} {s : State},
      execOutcomeStateV2 p post₁ onFault fuel s →
      execOutcomeStateV2 p post₂ onFault fuel s
  | 0, _, h => h
  | fuel + 1, s, h => by
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p post₁ onFault fuel st'
      | .done out => post₁ out
      | .fault k => onFault k) at h
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p post₂ onFault fuel st'
      | .done out => post₂ out
      | .fault k => onFault k)
    cases hStep : evalStepV2 p s with
    | step st' =>
      rw [hStep] at h
      exact execOutcomeStateV2_mono hImp h
    | done out =>
      rw [hStep] at h
      exact hImp out h
    | fault k =>
      rw [hStep] at h
      exact h

/-- Rule of consequence for `RunsV2`: weaken the postcondition without
exposing execution fuel. -/
theorem runsV2_of_post_imp {p : Program} {post₁ post₂ : TerminalOut → Prop}
    {s : State} (hImp : ∀ o, post₁ o → post₂ o) (hRun : RunsV2 p post₁ s) :
    RunsV2 p post₂ s :=
  let ⟨fuel, h⟩ := hRun
  ⟨fuel, execOutcomeStateV2_mono hImp h⟩

/-- Transport `RunsToV2` across endpoint state equalities. -/
theorem runsToV2_of_eq {p : Program} {s₁ s₂ s₁' s₂' : State}
    (h₁ : s₁ = s₁') (h₂ : s₂' = s₂) (hRun : RunsToV2 p s₁' s₂') :
    RunsToV2 p s₁ s₂ := by
  subst h₁; subst h₂; exact hRun

/-- Split a `RunsV2` goal parameterized by `b : Bool` without generalizing
surrounding hypotheses. -/
theorem runsV2_cases_bool {p : Program} {post : Bool → TerminalOut → Prop}
    {mk : Bool → State} (b : Bool)
    (hTrue : b = true → RunsV2 p (post true) (mk true))
    (hFalse : b = false → RunsV2 p (post false) (mk false)) :
    RunsV2 p (post b) (mk b) :=
  bool_elim_eq (P := fun x => RunsV2 p (post x) (mk x)) b hTrue hFalse

/-- Split a `RunsV2` goal parameterized by `o : Option α` without generalizing
surrounding hypotheses. -/
theorem runsV2_cases_option {α : Type u} {p : Program}
    {post : Option α → TerminalOut → Prop} {mk : Option α → State}
    (o : Option α)
    (hNone : o = none → RunsV2 p (post none) (mk none))
    (hSome : ∀ a, o = some a → RunsV2 p (post (some a)) (mk (some a))) :
    RunsV2 p (post o) (mk o) :=
  option_elim_eq (P := fun x => RunsV2 p (post x) (mk x)) o hNone hSome

/-- Split a `RunsV2` goal parameterized by `r : Except ε α` without
generalizing surrounding hypotheses. -/
theorem runsV2_cases_except {ε α : Type u} {p : Program}
    {post : Except ε α → TerminalOut → Prop} {mk : Except ε α → State}
    (r : Except ε α)
    (hErr : ∀ e, r = .error e → RunsV2 p (post (.error e)) (mk (.error e)))
    (hOk : ∀ a, r = .ok a → RunsV2 p (post (.ok a)) (mk (.ok a))) :
    RunsV2 p (post r) (mk r) :=
  except_elim_eq (P := fun x => RunsV2 p (post x) (mk x)) r hErr hOk

/-- Split a `RunsToV2` goal parameterized by `b : Bool` without generalizing
surrounding hypotheses. -/
theorem runsToV2_cases_bool {p : Program} {mk₁ mk₂ : Bool → State} (b : Bool)
    (hTrue : b = true → RunsToV2 p (mk₁ true) (mk₂ true))
    (hFalse : b = false → RunsToV2 p (mk₁ false) (mk₂ false)) :
    RunsToV2 p (mk₁ b) (mk₂ b) :=
  bool_elim_eq (P := fun x => RunsToV2 p (mk₁ x) (mk₂ x)) b hTrue hFalse

/-- Split a `RunsToV2` goal parameterized by `o : Option α` without
generalizing surrounding hypotheses. -/
theorem runsToV2_cases_option {α : Type u} {p : Program}
    {mk₁ mk₂ : Option α → State} (o : Option α)
    (hNone : o = none → RunsToV2 p (mk₁ none) (mk₂ none))
    (hSome : ∀ a, o = some a → RunsToV2 p (mk₁ (some a)) (mk₂ (some a))) :
    RunsToV2 p (mk₁ o) (mk₂ o) :=
  option_elim_eq (P := fun x => RunsToV2 p (mk₁ x) (mk₂ x)) o hNone hSome

/-- Split a `RunsToV2` goal parameterized by `r : Except ε α` without
generalizing surrounding hypotheses. -/
theorem runsToV2_cases_except {ε α : Type u} {p : Program}
    {mk₁ mk₂ : Except ε α → State} (r : Except ε α)
    (hErr : ∀ e, r = .error e → RunsToV2 p (mk₁ (.error e)) (mk₂ (.error e)))
    (hOk : ∀ a, r = .ok a → RunsToV2 p (mk₁ (.ok a)) (mk₂ (.ok a))) :
    RunsToV2 p (mk₁ r) (mk₂ r) :=
  except_elim_eq (P := fun x => RunsToV2 p (mk₁ x) (mk₂ x)) r hErr hOk

/-- Transport `checkValV2` across a value equality. -/
theorem checkValV2_of_eq {v₁ v₂ : Val} {ty : MirTy} (hEq : v₁ = v₂)
    (hChk : checkValV2 v₂ ty = true) : checkValV2 v₁ ty = true := by
  subst hEq; exact hChk

/-- Validate `.optionVal o` against `.option ty` by checking only the `some`
case, avoiding manual `cases o` splitting. -/
theorem checkValV2_optionVal_of_option {ty : MirTy} {o : Option Val}
    (hSome : ∀ v, o = some v → checkValV2 v ty = true) :
    checkValV2 (.optionVal o) (.option ty) = true := by
  cases o with
  | none => rfl
  | some v => exact hSome v rfl

/-! ## 2. `SwitchInt` and Branch Hypothesis Propagation -/

private theorem bv128_beq_refl (a : BitVec 128) : (a == a) = true := by
  change Nat.beq a.toNat a.toNat = true
  exact Nat.beq_refl a.toNat

private theorem bv128_eq_of_beq_true {a b : BitVec 128}
    (h : (a == b) = true) : a = b :=
  bitVec_eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)

private theorem bv128_ne_of_beq_false {a b : BitVec 128}
    (h : (a == b) = false) : a ≠ b := fun hEq => by
  subst hEq
  rw [bv128_beq_refl] at h
  cases h

private theorem bv128_bne_false_of_eq {a b : BitVec 128} (h : a = b) :
    (a != b) = false := by
  subst h
  change (!(a == a)) = false
  rw [bv128_beq_refl]
  rfl

private theorem truncateBits_zero (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 := by
  cases w <;> rfl

private theorem truncateBits_one (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 := by
  cases w <;> rfl

private theorem toNat_bv128_ofNat_lt_width {w : IntWidth} {n : Nat}
    (hLt : n < intWidthModulus w) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt (intWidthModulus_le_pow_128 w))

/-- Truncating `BitVec.ofNat 128 n` to width `w` is a no-op when
`n < intWidthModulus w`. -/
theorem truncateBits_ofNat_lt_width {w : IntWidth} {n : Nat}
    (hLt : n < intWidthModulus w) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt
  rw [toNat_bv128_ofNat_lt_width hLt]
  exact hLt

/-- Normalize `evalBoolSwitchBranches` on the canonical rustc boolean switch
`[(0#128, tFalse)] / otherwise := tTrue`. -/
@[simp] theorem evalBoolSwitchBranches_false_first (b : Bool)
    (tFalse tTrue : BasicBlockId) :
    evalBoolSwitchBranches b tTrue [(BitVec.ofNat 128 0, tFalse)] =
      .ok (if b then tTrue else tFalse) := by
  cases b <;> rfl

/-- Normalize `evalBoolSwitchBranches` on the flipped boolean switch
`[(1#128, tTrue)] / otherwise := tFalse`. -/
@[simp] theorem evalBoolSwitchBranches_true_first (b : Bool)
    (tTrue tFalse : BasicBlockId) :
    evalBoolSwitchBranches b tFalse [(BitVec.ofNat 128 1, tTrue)] =
      .ok (if b then tTrue else tFalse) := by
  cases b <;> rfl

/-- Empty branch list always selects `otherwise`. -/
@[simp] theorem evalSwitchBranches_nil (w : IntWidth) (bits : BitVec 128)
    (otherwise : BasicBlockId) :
    evalSwitchBranches w bits otherwise [] = .ok otherwise := rfl

/-- Head match step for `evalSwitchBranches`. -/
theorem evalSwitchBranches_cons_match {w : IntWidth}
    {discrBits caseBits : BitVec 128} {target otherwise : BasicBlockId}
    {rest : List (BitVec 128 × BasicBlockId)}
    (hCase : truncateBits w caseBits = caseBits)
    (hEq : truncateBits w discrBits = caseBits) :
    evalSwitchBranches w discrBits otherwise ((caseBits, target) :: rest) =
      .ok target := by
  unfold evalSwitchBranches
  rw [ite_bool_false (bv128_bne_false_of_eq hCase)]
  rw [hCase, hEq, ite_bool_true (bv128_beq_refl caseBits)]

/-- Head miss step for `evalSwitchBranches`. -/
theorem evalSwitchBranches_cons_miss {w : IntWidth}
    {discrBits caseBits : BitVec 128} {target otherwise : BasicBlockId}
    {rest : List (BitVec 128 × BasicBlockId)}
    (hCase : truncateBits w caseBits = caseBits)
    (hNe : (truncateBits w discrBits == caseBits) = false) :
    evalSwitchBranches w discrBits otherwise ((caseBits, target) :: rest) =
      evalSwitchBranches w discrBits otherwise rest := by
  change (if truncateBits w caseBits != caseBits then .error .unsupported
    else if truncateBits w discrBits == truncateBits w caseBits then .ok target
    else evalSwitchBranches w discrBits otherwise rest) = _
  rw [ite_bool_false (bv128_bne_false_of_eq hCase)]
  rw [hCase, ite_bool_false hNe]

/-- Normalize a single-branch `evalSwitchBranches` table. -/
theorem evalSwitchBranches_singleton {w : IntWidth}
    {discrBits caseBits : BitVec 128} {tMatch tOther : BasicBlockId}
    (hCase : truncateBits w caseBits = caseBits) :
    evalSwitchBranches w discrBits tOther [(caseBits, tMatch)] =
      .ok (if truncateBits w discrBits == caseBits then tMatch else tOther) := by
  cases hCmp : (truncateBits w discrBits == caseBits) with
  | true =>
    rw [evalSwitchBranches_cons_match hCase (bv128_eq_of_beq_true hCmp)]
    rfl
  | false =>
    rw [evalSwitchBranches_cons_miss hCase hCmp]
    rfl

/-- Normalize a zero-check `evalSwitchBranches` table for any integer width. -/
@[simp] theorem evalSwitchBranches_zero_singleton (w : IntWidth)
    (discrBits : BitVec 128) (tZero tNonZero : BasicBlockId) :
    evalSwitchBranches w discrBits tNonZero [(BitVec.ofNat 128 0, tZero)] =
      .ok (if truncateBits w discrBits == BitVec.ofNat 128 0 then tZero
           else tNonZero) :=
  evalSwitchBranches_singleton (truncateBits_zero w)

/-- Normalize a 2-variant `0`/`1` `evalSwitchBranches` table for any width. -/
@[simp] theorem evalSwitchBranches_pair_01 (w : IntWidth)
    (discrBits : BitVec 128) (t0 t1 tOther : BasicBlockId) :
    evalSwitchBranches w discrBits tOther
        [(BitVec.ofNat 128 0, t0), (BitVec.ofNat 128 1, t1)] =
      .ok (if truncateBits w discrBits == BitVec.ofNat 128 0 then t0
           else if truncateBits w discrBits == BitVec.ofNat 128 1 then t1
           else tOther) := by
  cases h0 : (truncateBits w discrBits == BitVec.ofNat 128 0) with
  | true =>
    rw [evalSwitchBranches_cons_match (truncateBits_zero w)
      (bv128_eq_of_beq_true h0)]
    rfl
  | false =>
    rw [evalSwitchBranches_cons_miss (truncateBits_zero w) h0]
    exact evalSwitchBranches_singleton (truncateBits_one w)

/-- Normalize a zero-check `evalSwitchBranches` on an in-range `Nat` value. -/
theorem evalSwitchBranches_ofNat_zero {w : IntWidth} {n : Nat}
    {tZero tNonZero : BasicBlockId} (hLt : n < intWidthModulus w) :
    evalSwitchBranches w (BitVec.ofNat 128 n) tNonZero
        [(BitVec.ofNat 128 0, tZero)] =
      .ok (if Nat.beq n 0 then tZero else tNonZero) := by
  rw [evalSwitchBranches_zero_singleton, truncateBits_ofNat_lt_width hLt]
  have hCmp :
      (BitVec.ofNat 128 n == BitVec.ofNat 128 0) = Nat.beq n 0 := by
    change Nat.beq (BitVec.ofNat 128 n).toNat (BitVec.ofNat 128 0).toNat =
      Nat.beq n 0
    rw [toNat_bv128_ofNat_lt_width hLt]
    rfl
  rw [hCmp]

/-- Evaluate a boolean `.switchInt` terminator without unfolding
`evalTerminatorV2`. -/
theorem evalTerminatorV2_switchInt_bool_ok {body : Body} {bb : BasicBlock}
    {f : FrameState} {locals1 : List LocalSlot} {cm : CallerMemory}
    {m m1 : MemoryState} {ps : PanicStrategy} {hLocal oc : Bool}
    {discr : Operand} {targets : SwitchTargets} {b : Bool}
    {target : BasicBlockId}
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.bool b, locals1, m1))
    (hBranch : evalBoolSwitchBranches b targets.otherwise targets.branches =
      .ok target) :
    evalTerminatorV2 body bb f m cm ps hLocal oc =
      .step (stateV2
        { f with blockIdx := target, stmtIdx := 0, locals := locals1 }
        cm m1) := by
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only; rw [hDiscr]; dsimp only; rw [hBranch]; rfl

/-- Evaluate a scalar `.switchInt` terminator without unfolding
`evalTerminatorV2`. -/
theorem evalTerminatorV2_switchInt_scalar_ok {body : Body} {bb : BasicBlock}
    {f : FrameState} {locals1 : List LocalSlot} {cm : CallerMemory}
    {m m1 : MemoryState} {ps : PanicStrategy} {hLocal oc : Bool}
    {discr : Operand} {targets : SwitchTargets} {sv : ScalarVal}
    {target : BasicBlockId}
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.scalar sv, locals1, m1))
    (hBranch : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok target) :
    evalTerminatorV2 body bb f m cm ps hLocal oc =
      .step (stateV2
        { f with blockIdx := target, stmtIdx := 0, locals := locals1 }
        cm m1) := by
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only; rw [hDiscr]; dsimp only; rw [hBranch]; rfl

/-- Evaluate a `char` `.switchInt` terminator without unfolding
`evalTerminatorV2`. -/
theorem evalTerminatorV2_switchInt_char_ok {body : Body} {bb : BasicBlock}
    {f : FrameState} {locals1 : List LocalSlot} {cm : CallerMemory}
    {m m1 : MemoryState} {ps : PanicStrategy} {hLocal oc : Bool}
    {discr : Operand} {targets : SwitchTargets} {c : Char}
    {target : BasicBlockId}
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.char c, locals1, m1))
    (hBranch : evalCharSwitchBranches c targets.otherwise targets.branches =
      .ok target) :
    evalTerminatorV2 body bb f m cm ps hLocal oc =
      .step (stateV2
        { f with blockIdx := target, stmtIdx := 0, locals := locals1 }
        cm m1) := by
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only; rw [hDiscr]; dsimp only; rw [hBranch]; rfl

/-- One boolean `.switchInt` step in the active frame above arbitrary
callers. -/
theorem evalStepV2_switchInt_bool_callers {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {locals1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {discr : Operand} {targets : SwitchTargets} {b : Bool}
    {target : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.bool b, locals1, m1))
    (hBranch : evalBoolSwitchBranches b targets.otherwise targets.branches =
      .ok target) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2
        ({ f with blockIdx := target, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1) :=
  evalStepV2_term_callers hBody hBB hStmt hLen
    (.inr ⟨discr, targets, hTerm⟩)
    (evalTerminatorV2_switchInt_bool_ok hTerm hDiscr hBranch)

/-- One scalar `.switchInt` step in the active frame above arbitrary
callers. -/
theorem evalStepV2_switchInt_scalar_callers {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {locals1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {discr : Operand} {targets : SwitchTargets} {sv : ScalarVal}
    {target : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.scalar sv, locals1, m1))
    (hBranch : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok target) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2
        ({ f with blockIdx := target, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1) :=
  evalStepV2_term_callers hBody hBB hStmt hLen
    (.inr ⟨discr, targets, hTerm⟩)
    (evalTerminatorV2_switchInt_scalar_ok hTerm hDiscr hBranch)

/-- One `char` `.switchInt` step in the active frame above arbitrary
callers. -/
theorem evalStepV2_switchInt_char_callers {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {locals1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {discr : Operand} {targets : SwitchTargets} {c : Char}
    {target : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.char c, locals1, m1))
    (hBranch : evalCharSwitchBranches c targets.otherwise targets.branches =
      .ok target) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2
        ({ f with blockIdx := target, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1) :=
  evalStepV2_term_callers hBody hBB hStmt hLen
    (.inr ⟨discr, targets, hTerm⟩)
    (evalTerminatorV2_switchInt_char_ok hTerm hDiscr hBranch)

/-- One single-frame boolean `.switchInt` step. -/
theorem evalStepV2_switchInt_bool {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {bIdx i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {discr : Operand}
    {targets : SwitchTargets} {b : Bool} {target : BasicBlockId}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks bIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals l m discr =
      .ok (.bool b, l1, m1))
    (hBranch : evalBoolSwitchBranches b targets.otherwise targets.branches =
      .ok target) :
    evalStepV2 p (stateV2 (frameV2 defId bIdx i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l1) cm m1) :=
  evalStepV2_switchInt_bool_callers (f := frameV2 defId bIdx i l)
    (callers := []) hBody hBB hStmt hLen hTerm hDiscr hBranch

/-- One single-frame scalar `.switchInt` step. -/
theorem evalStepV2_switchInt_scalar {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {bIdx i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {discr : Operand}
    {targets : SwitchTargets} {sv : ScalarVal} {target : BasicBlockId}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks bIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals l m discr =
      .ok (.scalar sv, l1, m1))
    (hBranch : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok target) :
    evalStepV2 p (stateV2 (frameV2 defId bIdx i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l1) cm m1) :=
  evalStepV2_switchInt_scalar_callers (f := frameV2 defId bIdx i l)
    (callers := []) hBody hBB hStmt hLen hTerm hDiscr hBranch

/-- Branch a `RunsV2` proof across a canonical boolean `.switchInt`
(`[(0#128, tFalse)] / otherwise := tTrue`), delivering `b = true` and
`b = false` directly into the respective branch subgoals without losing
surrounding context. -/
theorem runsV2_switchInt_bool {p : Program} {post : TerminalOut → Prop}
    {body : Body} {bb : BasicBlock} {f : FrameState}
    {callers : List FrameState} {locals1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {discr : Operand} {b : Bool}
    {tFalse tTrue : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator =
      .switchInt discr ⟨[(BitVec.ofNat 128 0, tFalse)], tTrue⟩)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.bool b, locals1, m1))
    (hTrue : b = true →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := tTrue, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1))
    (hFalse : b = false →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := tFalse, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1)) :
    RunsV2 p post (stackStateV2 (f :: callers) cm m) := by
  cases hb : b with
  | true =>
    rw [hb] at hDiscr
    exact runsV2_step
      (evalStepV2_switchInt_bool_callers hBody hBB hStmt hLen hTerm hDiscr rfl)
      (hTrue hb)
  | false =>
    rw [hb] at hDiscr
    exact runsV2_step
      (evalStepV2_switchInt_bool_callers hBody hBB hStmt hLen hTerm hDiscr rfl)
      (hFalse hb)

/-- Branch a `RunsV2` proof across a flipped boolean `.switchInt`
(`[(1#128, tTrue)] / otherwise := tFalse`), delivering `b = true` and
`b = false` into the branch subgoals. -/
theorem runsV2_switchInt_bool_true_first {p : Program}
    {post : TerminalOut → Prop} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {locals1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {discr : Operand} {b : Bool}
    {tTrue tFalse : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator =
      .switchInt discr ⟨[(BitVec.ofNat 128 1, tTrue)], tFalse⟩)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.bool b, locals1, m1))
    (hTrue : b = true →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := tTrue, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1))
    (hFalse : b = false →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := tFalse, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1)) :
    RunsV2 p post (stackStateV2 (f :: callers) cm m) := by
  cases hb : b with
  | true =>
    rw [hb] at hDiscr
    exact runsV2_step
      (evalStepV2_switchInt_bool_callers hBody hBB hStmt hLen hTerm hDiscr rfl)
      (hTrue hb)
  | false =>
    rw [hb] at hDiscr
    exact runsV2_step
      (evalStepV2_switchInt_bool_callers hBody hBB hStmt hLen hTerm hDiscr rfl)
      (hFalse hb)

/-- Branch a `RunsV2` proof across a single-case scalar `.switchInt`
(`[(caseBits, tMatch)] / otherwise := tOther`), delivering
`truncateBits sv.width sv.bits = caseBits` or `≠ caseBits` into each branch. -/
theorem runsV2_switchInt_scalar_case {p : Program}
    {post : TerminalOut → Prop} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {locals1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {discr : Operand}
    {sv : ScalarVal} {caseBits : BitVec 128} {tMatch tOther : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr ⟨[(caseBits, tMatch)], tOther⟩)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.scalar sv, locals1, m1))
    (hCase : truncateBits sv.width caseBits = caseBits)
    (hMatch : truncateBits sv.width sv.bits = caseBits →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := tMatch, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1))
    (hMiss : truncateBits sv.width sv.bits ≠ caseBits →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := tOther, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1)) :
    RunsV2 p post (stackStateV2 (f :: callers) cm m) := by
  cases hCmp : (truncateBits sv.width sv.bits == caseBits) with
  | true =>
    have hEq := bv128_eq_of_beq_true hCmp
    have hBr : evalSwitchBranches sv.width sv.bits tOther [(caseBits, tMatch)] =
        .ok tMatch := evalSwitchBranches_cons_match hCase hEq
    exact runsV2_step
      (evalStepV2_switchInt_scalar_callers hBody hBB hStmt hLen hTerm hDiscr hBr)
      (hMatch hEq)
  | false =>
    have hNe := bv128_ne_of_beq_false hCmp
    have hBr : evalSwitchBranches sv.width sv.bits tOther [(caseBits, tMatch)] =
        .ok tOther := by
      rw [evalSwitchBranches_cons_miss hCase hCmp]; rfl
    exact runsV2_step
      (evalStepV2_switchInt_scalar_callers hBody hBB hStmt hLen hTerm hDiscr hBr)
      (hMiss hNe)

/-- Branch a `RunsV2` proof across a zero-check `.switchInt` on an in-range
`Nat` scalar `BitVec.ofNat 128 n`, propagating `n = 0` vs `n ≠ 0`. -/
theorem runsV2_switchInt_nat_zero {p : Program}
    {post : TerminalOut → Prop} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {locals1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {discr : Operand}
    {w : IntWidth} {s : Bool} {n : Nat} {tZero tNonZero : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator =
      .switchInt discr ⟨[(BitVec.ofNat 128 0, tZero)], tNonZero⟩)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.scalar ⟨w, s, BitVec.ofNat 128 n⟩, locals1, m1))
    (hLt : n < intWidthModulus w)
    (hZero : n = 0 →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := tZero, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1))
    (hNonZero : n ≠ 0 →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := tNonZero, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1)) :
    RunsV2 p post (stackStateV2 (f :: callers) cm m) := by
  have hEv := evalSwitchBranches_ofNat_zero (tZero := tZero)
    (tNonZero := tNonZero) hLt
  cases hZ : Nat.beq n 0 with
  | true =>
    have hn0 : n = 0 := Nat.eq_of_beq_eq_true hZ
    rw [hZ] at hEv
    exact runsV2_step
      (evalStepV2_switchInt_scalar_callers hBody hBB hStmt hLen hTerm hDiscr hEv)
      (hZero hn0)
  | false =>
    have hnNe : n ≠ 0 := fun hEq => by subst hEq; cases hZ
    rw [hZ] at hEv
    exact runsV2_step
      (evalStepV2_switchInt_scalar_callers hBody hBB hStmt hLen hTerm hDiscr hEv)
      (hNonZero hnNe)

/-- Branch a `RunsV2` proof across a 2-variant (`0`/`1`) discriminant
`.switchInt` (`[(0#128, t0), (1#128, t1)] / otherwise := tOther`) on a
discriminant `d < 2`, delivering `d = 0` and `d = 1` directly into the two
reachable branches. -/
theorem runsV2_switchInt_discr2 {p : Program}
    {post : TerminalOut → Prop} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {locals1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {discr : Operand}
    {w : IntWidth} {s : Bool} {d : Nat} {t0 t1 tOther : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator =
      .switchInt discr
        ⟨[(BitVec.ofNat 128 0, t0), (BitVec.ofNat 128 1, t1)], tOther⟩)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.scalar ⟨w, s, BitVec.ofNat 128 d⟩, locals1, m1))
    (hBound : d < 2)
    (h0 : d = 0 →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := t0, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1))
    (h1 : d = 1 →
      RunsV2 p post (stackStateV2
        ({ f with blockIdx := t1, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1)) :
    RunsV2 p post (stackStateV2 (f :: callers) cm m) := by
  cases hd : d with
  | zero =>
    rw [hd] at hDiscr
    have hBr : evalSwitchBranches w (BitVec.ofNat 128 0) tOther
        [(BitVec.ofNat 128 0, t0), (BitVec.ofNat 128 1, t1)] = .ok t0 :=
      evalSwitchBranches_cons_match (truncateBits_zero w) (truncateBits_zero w)
    exact runsV2_step
      (evalStepV2_switchInt_scalar_callers hBody hBB hStmt hLen hTerm hDiscr hBr)
      (h0 hd)
  | succ d' =>
    cases hd' : d' with
    | zero =>
      have hd1 : d = 1 := by rw [hd, hd']
      rw [hd1] at hDiscr
      have hMiss0 :
          (truncateBits w (BitVec.ofNat 128 1) == BitVec.ofNat 128 0) =
            false := by
        rw [truncateBits_one w]; rfl
      have hBr : evalSwitchBranches w (BitVec.ofNat 128 1) tOther
          [(BitVec.ofNat 128 0, t0), (BitVec.ofNat 128 1, t1)] = .ok t1 := by
        rw [evalSwitchBranches_cons_miss (truncateBits_zero w) hMiss0]
        exact evalSwitchBranches_cons_match (truncateBits_one w)
          (truncateBits_one w)
      exact runsV2_step
        (evalStepV2_switchInt_scalar_callers hBody hBB hStmt hLen hTerm
          hDiscr hBr)
        (h1 hd1)
    | succ k =>
      rw [hd, hd'] at hBound
      exact False.elim (Nat.not_lt_zero k
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hBound)))

/-- Branch a `RunsToV2` proof across a canonical boolean `.switchInt`
(`[(0#128, tFalse)] / otherwise := tTrue`), delivering `b = true` and
`b = false` into the branch subgoals. -/
theorem runsToV2_switchInt_bool {p : Program} {sEnd : State}
    {body : Body} {bb : BasicBlock} {f : FrameState}
    {callers : List FrameState} {locals1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {discr : Operand} {b : Bool}
    {tFalse tTrue : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator =
      .switchInt discr ⟨[(BitVec.ofNat 128 0, tFalse)], tTrue⟩)
    (hDiscr : evalPrimitiveOperandV2 body.locals f.locals m discr =
      .ok (.bool b, locals1, m1))
    (hTrue : b = true →
      RunsToV2 p (stackStateV2
        ({ f with blockIdx := tTrue, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1) sEnd)
    (hFalse : b = false →
      RunsToV2 p (stackStateV2
        ({ f with blockIdx := tFalse, stmtIdx := 0, locals := locals1 } ::
          callers) cm m1) sEnd) :
    RunsToV2 p (stackStateV2 (f :: callers) cm m) sEnd := by
  cases hb : b with
  | true =>
    rw [hb] at hDiscr
    exact .step
      (evalStepV2_switchInt_bool_callers hBody hBB hStmt hLen hTerm hDiscr rfl)
      (hTrue hb)
  | false =>
    rw [hb] at hDiscr
    exact .step
      (evalStepV2_switchInt_bool_callers hBody hBB hStmt hLen hTerm hDiscr rfl)
      (hFalse hb)

/-! ## 3. Post-Move `liveUninitSlot` vs `.immediate none` Normalization -/

@[simp] theorem liveUninitSlot_bool :
    liveUninitSlot .bool = .immediate none := rfl

@[simp] theorem liveUninitSlot_int (w : IntWidth) (s : Bool) :
    liveUninitSlot (.int w s) = .immediate none := rfl

@[simp] theorem liveUninitSlot_char :
    liveUninitSlot .char = .immediate none := rfl

@[simp] theorem liveUninitSlot_ordering :
    liveUninitSlot .ordering = .immediate none := rfl

@[simp] theorem liveUninitSlot_never :
    liveUninitSlot .never = .immediate none := rfl

@[simp] theorem liveUninitSlot_str :
    liveUninitSlot .str = .immediate none := rfl

@[simp] theorem liveUninitSlot_ref (m : Mutability) (pt : MirTy) :
    liveUninitSlot (.ref m pt) = .immediate none := rfl

@[simp] theorem liveUninitSlot_rawPtr (m : Mutability) (pt : MirTy) :
    liveUninitSlot (.rawPtr m pt) = .immediate none := rfl

@[simp] theorem liveUninitSlot_slice (elem : MirTy) :
    liveUninitSlot (.slice elem) = .immediate none := rfl

@[simp] theorem liveUninitSlot_array (elem : MirTy) (n : Nat) :
    liveUninitSlot (.array elem n) = .immediate none := rfl

@[simp] theorem liveUninitSlot_vec (elem : MirTy) :
    liveUninitSlot (.vec elem) = .immediate none := rfl

@[simp] theorem liveUninitSlot_box (pt : MirTy) :
    liveUninitSlot (.box pt) = .immediate none := rfl

@[simp] theorem liveUninitSlot_rangeTo (elem : MirTy) :
    liveUninitSlot (.rangeTo elem) = .immediate none := rfl

@[simp] theorem liveUninitSlot_rangeFrom (elem : MirTy) :
    liveUninitSlot (.rangeFrom elem) = .immediate none := rfl

@[simp] theorem liveUninitSlot_range (elem : MirTy) :
    liveUninitSlot (.range elem) = .immediate none := rfl

@[simp] theorem liveUninitSlot_option (inner : MirTy) :
    liveUninitSlot (.option inner) = .immediate none := rfl

@[simp] theorem liveUninitSlot_tuple (fs : List MirTy) :
    liveUninitSlot (.tuple fs) = .immediate none := rfl

@[simp] theorem liveUninitSlot_struct (l : StructLayout) (fs : List MirTy) :
    liveUninitSlot (.struct_ l fs) = .immediate none := rfl

@[simp] theorem liveUninitSlot_recAdt (id : Nat) (defn : MirTy) :
    liveUninitSlot (.recAdt id defn) = .immediate none := rfl

@[simp] theorem liveUninitSlot_recSelf (id : Nat) :
    liveUninitSlot (.recSelf id) = .immediate none := rfl

@[simp] theorem liveUninitSlot_adtEnum (l : AdtEnumLayout) (vs : List MirTy) :
    liveUninitSlot (.adtEnum l vs) = .immediate none := rfl

@[simp] theorem liveUninitSlot_unsupported :
    liveUninitSlot .unsupported = .immediate none := rfl

/-- Zero-sized `()` locals stay inhabited by `Val.unit` on `StorageLive` and
after `Operand.move`. -/
@[simp] theorem liveUninitSlot_unit :
    liveUninitSlot .unit = .immediate (some .unit) := rfl

/-- Admitted 0-byte 1-variant fieldless enums stay inhabited by variant `0`. -/
@[simp] theorem liveUninitSlot_enum_of_zst {ety : EnumTy}
    (h : isZstEnumTy ety = true) :
    liveUninitSlot (.enum ety) = .immediate (some (.enumVal ety 0)) := by
  unfold liveUninitSlot
  dsimp only
  rw [ite_bool_true h]

/-- Non-ZST fieldless enums normalize to `.immediate none`. -/
@[simp] theorem liveUninitSlot_enum_of_not_zst {ety : EnumTy}
    (h : isZstEnumTy ety = false) :
    liveUninitSlot (.enum ety) = .immediate none := by
  unfold liveUninitSlot
  dsimp only
  rw [ite_bool_false h]

/-- `liveUninitSlot ty` is always a live `.immediate` slot (never `.dead`). -/
theorem liveUninitSlot_ne_dead (ty : MirTy) : liveUninitSlot ty ≠ .dead := by
  cases ty with
  | unit => intro h; cases h
  | enum ety =>
    cases hZ : isZstEnumTy ety with
    | true => rw [liveUninitSlot_enum_of_zst hZ]; intro h; cases h
    | false => rw [liveUninitSlot_enum_of_not_zst hZ]; intro h; cases h
  | bool | int _ _ | never | char | str | ordering | rawPtr _ _ | ref _ _
  | slice _ | rangeTo _ | rangeFrom _ | range _ | option _ | tuple _
  | array _ _ | vec _ | box _ | struct_ _ _ | recAdt _ _ | recSelf _
  | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
    intro h; cases h

@[simp] theorem deallocateLocal_immediate (m : MemoryState)
    (optVal : Option Val) :
    deallocateLocal m (.immediate optVal) = .ok m := rfl

@[simp] theorem deallocateLocal_dead (m : MemoryState) :
    deallocateLocal m .dead = .ok m := rfl

@[simp] theorem deallocateLocal_partialTuple (m : MemoryState)
    (fs : List (Option Val)) :
    deallocateLocal m (.partialTuple fs) = .ok m := rfl

/-- Move-read an immediate local with its post-move slot normalized via
`hUninit : liveUninitSlot ty = uninit` (discharged by `rfl` on concrete types).
-/
theorem readPlaceV2_move_local_uninit {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val} {uninit : LocalSlot}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid uninit = some locals')
    (hUninit : liveUninitSlot ty = uninit := by rfl) :
    readPlaceV2 bodyLocals locals mem true ⟨lid, []⟩ =
      .ok (ty, optVal, locals', mem) :=
  readPlaceV2_move_local hTy hSlot hSup (by rw [hUninit]; exact hSet)

/-- Move-read a non-ZST immediate local directly into `.immediate none`. -/
theorem readPlaceV2_move_local_immediate_none {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate none) =
      some locals')
    (hUninit : liveUninitSlot ty = .immediate none := by rfl) :
    readPlaceV2 bodyLocals locals mem true ⟨lid, []⟩ =
      .ok (ty, optVal, locals', mem) :=
  readPlaceV2_move_local_uninit hTy hSlot hSup hSet hUninit

/-- Evaluate `.copy ⟨lid, []⟩` in `evalOperandToSlotV2`. -/
theorem evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (ty, optVal, locals, mem) :=
  readPlaceV2_copy_local hTy hSlot hSup

/-- Evaluate `.move ⟨lid, []⟩` in `evalOperandToSlotV2` with its post-move
slot normalized to `uninit`. -/
theorem evalOperandToSlotV2_move_local_uninit {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val} {uninit : LocalSlot}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid uninit = some locals')
    (hUninit : liveUninitSlot ty = uninit := by rfl) :
    evalOperandToSlotV2 bodyLocals locals mem (.move ⟨lid, []⟩) =
      .ok (ty, optVal, locals', mem) :=
  readPlaceV2_move_local_uninit hTy hSlot hSup hSet hUninit

/-- Evaluate `.move ⟨lid, []⟩` of a non-ZST local in `evalOperandToSlotV2`
directly into `.immediate none`. -/
theorem evalOperandToSlotV2_move_local_immediate_none {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate none) =
      some locals')
    (hUninit : liveUninitSlot ty = .immediate none := by rfl) :
    evalOperandToSlotV2 bodyLocals locals mem (.move ⟨lid, []⟩) =
      .ok (ty, optVal, locals', mem) :=
  readPlaceV2_move_local_immediate_none hTy hSlot hSup hSet hUninit

/-- Evaluate a primitive `.copy ⟨lid, []⟩` operand (e.g., for `.switchInt` or
`.assert`) without unfolding `evalPrimitiveOperandV2`. -/
theorem evalPrimitiveOperandV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true := by rfl)
    (hPrim : isPrimitiveReadableTy ty = true := by rfl) :
    evalPrimitiveOperandV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (v, locals, mem) := by
  unfold evalPrimitiveOperandV2
  rw [evalOperandToSlotV2_copy_local hTy hSlot hSup]
  dsimp only
  rw [ite_bool_false (by rw [hPrim]; rfl)]

/-- Evaluate a primitive `.move ⟨lid, []⟩` operand (e.g., for `.switchInt` or
`.assert`) directly normalizing the moved slot to `.immediate none`. -/
theorem evalPrimitiveOperandV2_move_local_immediate_none
    {bodyLocals : List MirTy} {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate none) =
      some locals')
    (hSup : isSupportedV2LocalTy ty = true := by rfl)
    (hPrim : isPrimitiveReadableTy ty = true := by rfl)
    (hUninit : liveUninitSlot ty = .immediate none := by rfl) :
    evalPrimitiveOperandV2 bodyLocals locals mem (.move ⟨lid, []⟩) =
      .ok (v, locals', mem) := by
  unfold evalPrimitiveOperandV2
  rw [evalOperandToSlotV2_move_local_immediate_none hTy hSlot hSup hSet hUninit]
  dsimp only
  rw [ite_bool_false (by rw [hPrim]; rfl)]

/-- Evaluate `Rvalue.use (.move ⟨lid, []⟩)` on an immediate local, normalizing
the moved slot to `uninit`. -/
theorem evalRvalueV2_use_move_uninit {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {dstTy : MirTy}
    {lid : LocalId} {v : Val} {uninit : LocalSlot}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some dstTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy dstTy = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid uninit = some locals')
    (hUninit : liveUninitSlot dstTy = uninit := by rfl) :
    evalRvalueV2 bodyLocals locals mem dstTy (.use (.move ⟨lid, []⟩)) =
      .ok (v, locals', mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_move_local_uninit hTy hSlot hSup hSet hUninit]
  dsimp only
  rw [mirTy_beq_refl dstTy]
  rfl

/-- Evaluate `Rvalue.use (.move ⟨lid, []⟩)` on a non-ZST immediate local
directly into `.immediate none`. -/
theorem evalRvalueV2_use_move_immediate_none {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {dstTy : MirTy}
    {lid : LocalId} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some dstTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy dstTy = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate none) =
      some locals')
    (hUninit : liveUninitSlot dstTy = .immediate none := by rfl) :
    evalRvalueV2 bodyLocals locals mem dstTy (.use (.move ⟨lid, []⟩)) =
      .ok (v, locals', mem) :=
  evalRvalueV2_use_move_uninit hTy hSlot hSup hSet hUninit

/-- Evaluate `Rvalue.useRetag (.move ⟨lid, []⟩)` on a non-ZST reference-valid
immediate local directly into `.immediate none`. -/
theorem evalRvalueV2_useRetag_move_immediate_none {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {ty : MirTy}
    {lid : LocalId} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true)
    (hRV : refsValidInMem mem ty v = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate none) =
      some locals')
    (hUninit : liveUninitSlot ty = .immediate none := by rfl)
    (hNoDyn : tyHasDynV2 ty = false := by rfl) :
    evalRvalueV2 bodyLocals locals mem ty (.useRetag (.move ⟨lid, []⟩)) =
      .ok (v, locals', mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_move_local_immediate_none hTy hSlot hSup hSet hUninit]
  dsimp only
  rw [mirTy_beq_refl ty, hNoDyn, hRV]
  rfl

/-- `StorageLive` in an arbitrary frame `f` with its newly live slot normalized
to `uninit`. -/
theorem evalStatementV2_storageLive_frame_uninit {body : Body}
    {f : FrameState} {l1 : List LocalSlot} {cm : CallerMemory}
    {m m1 : MemoryState} {lid : LocalId} {ty : MirTy} {old uninit : LocalSlot}
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? f.locals lid = some old)
    (hSet : setElem? f.locals lid uninit = some l1)
    (hFree : deallocateLocal m old = .ok m1)
    (hUninit : liveUninitSlot ty = uninit := by rfl) :
    evalStatementV2 body f m cm (.storageLive lid) =
      .step (stateV2 { f with stmtIdx := f.stmtIdx + 1, locals := l1 } cm m1) := by
  unfold evalStatementV2
  dsimp only
  rw [hTy, hOld]
  dsimp only
  rw [hUninit, hSet]
  dsimp only
  rw [hFree]

/-- `StorageDead` in an arbitrary frame `f`. -/
theorem evalStatementV2_storageDead_frame {body : Body}
    {f : FrameState} {l1 : List LocalSlot} {cm : CallerMemory}
    {m m1 : MemoryState} {lid : LocalId} {old : LocalSlot}
    (hNotRet : Nat.beq lid 0 = false)
    (hOld : Trusted.MirSemantics.getElem? f.locals lid = some old)
    (hSet : setElem? f.locals lid .dead = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStatementV2 body f m cm (.storageDead lid) =
      .step (stateV2 { f with stmtIdx := f.stmtIdx + 1, locals := l1 } cm m1) := by
  unfold evalStatementV2
  dsimp only
  rw [ite_bool_false hNotRet, hOld]
  dsimp only
  rw [hSet]
  dsimp only
  rw [hFree]

/-- One single-frame `StorageLive` step normalizing `liveUninitSlot ty` to
`uninit`. -/
theorem evalStepV2_storageLive_uninit {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId} {ty : MirTy}
    {old uninit : LocalSlot}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.storageLive lid))
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid uninit = some l1)
    (hFree : deallocateLocal m old = .ok m1)
    (hUninit : liveUninitSlot ty = uninit := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) :=
  evalStepV2_storageLive hBody hBB hStmt hTy hOld
    (by rw [hUninit]; exact hSet) hFree

/-- One single-frame `StorageLive` step on a non-ZST local directly writing
`.immediate none`. -/
theorem evalStepV2_storageLive_immediate_none {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId} {ty : MirTy}
    {old : LocalSlot}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.storageLive lid))
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid (.immediate none) = some l1)
    (hFree : deallocateLocal m old = .ok m1)
    (hUninit : liveUninitSlot ty = .immediate none := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) :=
  evalStepV2_storageLive_uninit hBody hBB hStmt hTy hOld hSet hFree hUninit

/-- One `StorageLive` step in the active frame above arbitrary callers,
normalizing `liveUninitSlot ty` to `uninit`. -/
theorem evalStepV2_storageLive_callers_uninit {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {l1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {lid : LocalId} {ty : MirTy} {old uninit : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
      some (.storageLive lid))
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? f.locals lid = some old)
    (hSet : setElem? f.locals lid uninit = some l1)
    (hFree : deallocateLocal m old = .ok m1)
    (hUninit : liveUninitSlot ty = uninit := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2
        ({ f with stmtIdx := f.stmtIdx + 1, locals := l1 } :: callers)
        cm m1) :=
  evalStepV2_stmt_callers hBody hBB hStmt
    (evalStatementV2_storageLive_frame_uninit hTy hOld hSet hFree hUninit)

/-- One `StorageLive` step on a non-ZST local above arbitrary callers directly
writing `.immediate none`. -/
theorem evalStepV2_storageLive_callers_immediate_none {p : Program}
    {body : Body} {bb : BasicBlock} {f : FrameState}
    {callers : List FrameState} {l1 : List LocalSlot} {cm : CallerMemory}
    {m m1 : MemoryState} {lid : LocalId} {ty : MirTy} {old : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
      some (.storageLive lid))
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? f.locals lid = some old)
    (hSet : setElem? f.locals lid (.immediate none) = some l1)
    (hFree : deallocateLocal m old = .ok m1)
    (hUninit : liveUninitSlot ty = .immediate none := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2
        ({ f with stmtIdx := f.stmtIdx + 1, locals := l1 } :: callers)
        cm m1) :=
  evalStepV2_storageLive_callers_uninit hBody hBB hStmt hTy hOld hSet hFree
    hUninit

/-- One `StorageDead` step in the active frame above arbitrary callers. -/
theorem evalStepV2_storageDead_callers {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {l1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {lid : LocalId} {old : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
      some (.storageDead lid))
    (hNotRet : Nat.beq lid 0 = false)
    (hOld : Trusted.MirSemantics.getElem? f.locals lid = some old)
    (hSet : setElem? f.locals lid .dead = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2
        ({ f with stmtIdx := f.stmtIdx + 1, locals := l1 } :: callers)
        cm m1) :=
  evalStepV2_stmt_callers hBody hBB hStmt
    (evalStatementV2_storageDead_frame hNotRet hOld hSet hFree)

/-- One `Nop` step in the active frame above arbitrary callers. -/
theorem evalStepV2_nop_callers {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = some .nop) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 ({ f with stmtIdx := f.stmtIdx + 1 } :: callers)
        cm m) :=
  evalStepV2_stmt_callers hBody hBB hStmt rfl

/-- One `Goto` step in the active frame above arbitrary callers. -/
theorem evalStepV2_goto_callers {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {target : BasicBlockId}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .goto target) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2
        ({ f with blockIdx := target, stmtIdx := 0 } :: callers) cm m) :=
  evalStepV2_term_callers hBody hBB hStmt hLen (.inl ⟨target, hTerm⟩)
    (by unfold evalTerminatorV2; rw [hTerm]; rfl)

end Anneal.MirWp

end
