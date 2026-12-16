-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteWf
import PositiveSanity

/-!
# Guard Refutations for Demonic Function-Pointer Comparison

Non-vacuity fixtures for the statement-level demonic choice that resolves a
provenance-bearing function-pointer `==`/`!=` (and `CoreCallOp.fnAddrEq`) in
`evalStepV2Choice` / `ValidChoiceV2` and `evalStepTbWith` / `ValidChoiceTb`.

The program is `let a: fn() = f; let b: fn() = f; a == b`: two
`Rvalue.reifyFnPtr` statements followed by `BinOp.eq`. Each theorem shows that
both outcomes (`false` at `c = 0`, `true` at `c = 1`) are admissible
transitions, so a mutation that makes the choice hook vacuous (for example
pinning the admissible choice to `c = 0` or always writing `false`) breaks the
fixture. The theorems also pin the surrounding fail-closed behavior: the
deterministic evaluator refuses the provenance-bearing comparison, ordering
comparisons stay refused under every choice, and provenance-free comparisons
stay deterministic (`c = 0` only).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- The value `Rvalue.reifyFnPtr 0` produces: `Val.ptr` with the reserved
function-pointer provenance `some 0` at offset `callee + 1`. -/
noncomputable def fpcReified : Val := .ptr ⟨some 0, UInt64.ofNat 1, .isize⟩

/-- A provenance-free integer-derived function pointer. -/
noncomputable def fpcScalar : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 4096⟩

/-- `fn() -> bool { let a: fn() = f; let b: fn() = f; a <op> b }` with `f` the
body at index `0`. -/
noncomputable def fpcCmpBody (op : BinOp) : Body := {
  argumentCount := 0
  locals := [.bool, .fnPtr 1, .fnPtr 1]
  basicBlocks := [
    { statements := [
        .assign ⟨1, []⟩ (.reifyFnPtr 0 (.constant ⟨.fnDef 0, .zeroSized⟩) (.fnPtr 1)),
        .assign ⟨2, []⟩ (.reifyFnPtr 0 (.constant ⟨.fnDef 0, .zeroSized⟩) (.fnPtr 1)),
        .assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
      ]
      terminator := .return_
      cleanup := false }
  ]
  identity := "guard_mutation::fnptr_cmp"
}

/-- `fn() -> bool { let a: fn() = f; let b: fn() = f; core::ptr::fn_addr_eq(a, b) }`. -/
noncomputable def fpcAddrEqBody : Body := {
  argumentCount := 0
  locals := [.bool, .fnPtr 1, .fnPtr 1]
  basicBlocks := [
    { statements := [
        .assign ⟨1, []⟩ (.reifyFnPtr 0 (.constant ⟨.fnDef 0, .zeroSized⟩) (.fnPtr 1)),
        .assign ⟨2, []⟩ (.reifyFnPtr 0 (.constant ⟨.fnDef 0, .zeroSized⟩) (.fnPtr 1))
      ]
      terminator :=
        .coreCall .fnAddrEq [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_
      cleanup := false },
    { statements := [], terminator := .return_, cleanup := false }
  ]
  identity := "guard_mutation::fnptr_addr_eq"
}

/-- Single-body program at profile `version`. -/
noncomputable def fpcProg (version : Nat) (body : Body) : Program := {
  scope := .crate
  pointerWidthBits := 64
  mirProfileVersion := version
  panicStrategy := .abort
  hasLocalPanicHandler := false
  entryDefId := 0
  bodies := [body]
}

/-- Profile v2 state at block `0`, statement `stmtIdx`, with `_1 = a`,
`_2 = b`. -/
noncomputable def fpcStateV2 (stmtIdx : Nat) (a b : Option Val) : State := {
  frames := [{ defId := 0, blockIdx := 0, stmtIdx := stmtIdx,
               locals := [.immediate none, .immediate a, .immediate b] }]
  mem := MemoryState.empty
}

/-- Tree Borrows state at block `0`, statement `stmtIdx`, with `_1 = a`,
`_2 = b`. -/
noncomputable def fpcStateTb (stmtIdx : Nat) (a b : Option Val) : StateTb := {
  frames := [{
    frameId := 1
    frame := { defId := 0, blockIdx := 0, stmtIdx := stmtIdx,
               locals := [.immediate none, .immediate a, .immediate b] }
    localTags := [.none, .none, .none] }]
  nextFrameId := 2
  nextTag := 1
  tbState := { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
  memTags := []
  allocRootTags := []
  mem := MemoryState.empty
}

/-- Run `n` Profile v2 steps at a fixed choice `c`. -/
noncomputable def fpcRunV2 (p : Program) (c : Choice) :
    Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepV2Choice p c s with
    | .step s' => fpcRunV2 p c n s'
    | other => other

/-- Run `n` Tree Borrows steps at a fixed choice `c`. -/
noncomputable def fpcRunTb (p : Program) (c : Choice) :
    Nat → StateTb → StepResult StateTb TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepTbWith p { bodyMeta := [] } c s with
    | .step s' => fpcRunTb p c n s'
    | other => other

/-- Local `_0` of the active Profile v2 frame after a step. -/
noncomputable def fpcLocal0V2 : StepResult State TerminalOut → Option Val
  | .step s =>
    match s.frames with
    | f :: _ =>
      match f.locals with
      | .immediate v :: _ => v
      | _ => none
    | [] => none
  | _ => none

/-- Local `_0` of the active Tree Borrows frame after a step. -/
noncomputable def fpcLocal0Tb : StepResult StateTb TerminalOut → Option Val
  | .step s =>
    match s.frames with
    | f :: _ =>
      match f.frame.locals with
      | .immediate v :: _ => v
      | _ => none
    | [] => none
  | _ => none

/-- Guards `step_v2_fnptr_eq_valid_choice`, `step_v2_fnptr_eq_choice_dispatch`,
and `step_v2_fnptr_prov_cmp_step_dynamic`: in Profile v2, the deterministic
evaluator refuses `a == b` on two reifications of one `fn`, both `false`
(`c = 0`) and `true` (`c = 1`) are admissible `StepV2` outcomes, ordering (`<`)
stays refused at every choice, and a provenance-free comparison admits only
`c = 0`. -/
theorem refute_step_v2_fnptr_eq_demonic_choice :
    let p := fpcProg 2 (fpcCmpBody .eq)
    let s := fpcStateV2 2 (some fpcReified) (some fpcReified)
    fpcLocal0V2 (fpcRunV2 p 0 3 (fpcStateV2 0 none none)) = some (.bool false) ∧
    fpcLocal0V2 (fpcRunV2 p 1 3 (fpcStateV2 0 none none)) = some (.bool true) ∧
    evalStepV2 p s = .fault .unsupported ∧
    (∃ r0 r1, StepV2 p s r0 ∧ StepV2 p s r1 ∧
      fpcLocal0V2 r0 = some (.bool false) ∧ fpcLocal0V2 r1 = some (.bool true)) ∧
    evalStepV2Choice (fpcProg 2 (fpcCmpBody .lt)) 0 s = .fault .unsupported ∧
    evalStepV2Choice (fpcProg 2 (fpcCmpBody .lt)) 1 s = .fault .unsupported ∧
    ¬ ValidChoiceV2 p (fpcStateV2 2 (some fpcScalar) (some fpcScalar)) 1 := by
  intro p s
  have hFmt : isFmtWriteStrStepV2 p s = false := rfl
  have hFn : isFnPtrChoiceStepV2 p s = true := rfl
  have hV0 : ValidChoiceV2 p s 0 := by
    unfold ValidChoiceV2
    rw [hFmt, hFn]
    exact Or.inl rfl
  have hV1 : ValidChoiceV2 p s 1 := by
    unfold ValidChoiceV2
    rw [hFmt, hFn]
    exact Or.inr rfl
  have hScFmt :
      isFmtWriteStrStepV2 p (fpcStateV2 2 (some fpcScalar) (some fpcScalar)) = false :=
    rfl
  have hScFn :
      isFnPtrChoiceStepV2 p (fpcStateV2 2 (some fpcScalar) (some fpcScalar)) = false :=
    rfl
  refine ⟨rfl, rfl, rfl, ⟨_, _, ⟨0, hV0, rfl⟩, ⟨1, hV1, rfl⟩, rfl, rfl⟩, rfl, rfl, ?_⟩
  intro hBad
  unfold ValidChoiceV2 at hBad
  rw [hScFmt, hScFn] at hBad
  cases hBad

/-- Guards `step_tb_fnptr_eq_valid_choice`, `step_tb_fnptr_eq_choice_dispatch`,
and `step_tb_fnptr_prov_cmp_step_dynamic`:
the Tree Borrows counterpart of `refute_step_v2_fnptr_eq_demonic_choice`. -/
theorem refute_step_tb_fnptr_eq_demonic_choice :
    let p := fpcProg 3 (fpcCmpBody .eq)
    let s := fpcStateTb 2 (some fpcReified) (some fpcReified)
    fpcLocal0Tb (fpcRunTb p 0 3 (fpcStateTb 0 none none)) = some (.bool false) ∧
    fpcLocal0Tb (fpcRunTb p 1 3 (fpcStateTb 0 none none)) = some (.bool true) ∧
    evalStepTbDet p { bodyMeta := [] } s = .fault .unsupported ∧
    (∃ r0 r1, StepTbWith p { bodyMeta := [] } s r0 ∧
      StepTbWith p { bodyMeta := [] } s r1 ∧
      fpcLocal0Tb r0 = some (.bool false) ∧ fpcLocal0Tb r1 = some (.bool true)) ∧
    evalStepTbWith (fpcProg 3 (fpcCmpBody .lt)) { bodyMeta := [] } 0 s =
      .fault .unsupported ∧
    evalStepTbWith (fpcProg 3 (fpcCmpBody .lt)) { bodyMeta := [] } 1 s =
      .fault .unsupported ∧
    ¬ ValidChoiceTb p (fpcStateTb 2 (some fpcScalar) (some fpcScalar)) 1 := by
  intro p s
  have hFn : isFnPtrChoiceStepTb p s = true := rfl
  have hV0 : ValidChoiceTb p s 0 := by
    unfold ValidChoiceTb
    rw [hFn]
    exact Or.inl rfl
  have hV1 : ValidChoiceTb p s 1 := by
    unfold ValidChoiceTb
    rw [hFn]
    exact Or.inr rfl
  have hScFn :
      isFnPtrChoiceStepTb p (fpcStateTb 2 (some fpcScalar) (some fpcScalar)) = false :=
    rfl
  refine ⟨rfl, rfl, rfl, ⟨_, _, ⟨0, hV0, rfl⟩, ⟨1, hV1, rfl⟩, rfl, rfl⟩, rfl, rfl, ?_⟩
  intro hBad
  unfold ValidChoiceTb at hBad
  rw [hScFn] at hBad
  cases hBad

/-- Guards `step_v2_fn_addr_eq_choice_dispatch`, `step_v2_fn_addr_eq_result`,
`step_tb_fn_addr_eq_choice_dispatch`, and `step_tb_fn_addr_eq_result`:
`core::ptr::fn_addr_eq(a, b)` on two reifications of one `fn` is refused by
the deterministic evaluators and admits both `false` (`c = 0`) and `true`
(`c = 1`) in Profile v2 and under Tree Borrows. -/
theorem refute_step_fn_addr_eq_demonic_choice :
    let p2 := fpcProg 2 fpcAddrEqBody
    let p3 := fpcProg 3 fpcAddrEqBody
    let s2 := fpcStateV2 2 (some fpcReified) (some fpcReified)
    let s3 := fpcStateTb 2 (some fpcReified) (some fpcReified)
    evalStepV2 p2 s2 = .fault .unsupported ∧
    evalStepTbDet p3 { bodyMeta := [] } s3 = .fault .unsupported ∧
    (∃ r0 r1, StepV2 p2 s2 r0 ∧ StepV2 p2 s2 r1 ∧
      fpcLocal0V2 r0 = some (.bool false) ∧ fpcLocal0V2 r1 = some (.bool true)) ∧
    (∃ r0 r1, StepTbWith p3 { bodyMeta := [] } s3 r0 ∧
      StepTbWith p3 { bodyMeta := [] } s3 r1 ∧
      fpcLocal0Tb r0 = some (.bool false) ∧ fpcLocal0Tb r1 = some (.bool true)) := by
  intro p2 p3 s2 s3
  have hFmt : isFmtWriteStrStepV2 p2 s2 = false := rfl
  have hFn2 : isFnPtrChoiceStepV2 p2 s2 = true := rfl
  have hFn3 : isFnPtrChoiceStepTb p3 s3 = true := rfl
  have hV0 : ValidChoiceV2 p2 s2 0 := by
    unfold ValidChoiceV2
    rw [hFmt, hFn2]
    exact Or.inl rfl
  have hV1 : ValidChoiceV2 p2 s2 1 := by
    unfold ValidChoiceV2
    rw [hFmt, hFn2]
    exact Or.inr rfl
  have hT0 : ValidChoiceTb p3 s3 0 := by
    unfold ValidChoiceTb
    rw [hFn3]
    exact Or.inl rfl
  have hT1 : ValidChoiceTb p3 s3 1 := by
    unfold ValidChoiceTb
    rw [hFn3]
    exact Or.inr rfl
  exact ⟨rfl, rfl, ⟨_, _, ⟨0, hV0, rfl⟩, ⟨1, hV1, rfl⟩, rfl, rfl⟩,
    ⟨_, _, ⟨0, hT0, rfl⟩, ⟨1, hT1, rfl⟩, rfl, rfl⟩⟩

end GuardMutation
