-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.CallSafety

public section

/-!
# Unbundled Canaries for `Anneal.MirWp.CallSafety`

Unbundled theory-only canaries (compiled and audited by `anneal-audit`, not
listed in `theory/bundle-manifest.json`) exercising `Anneal.MirWp.CallSafety`:

1. **Multi-hop `unsafe fn` proof test (`progMultiHop`):**
   `safe_entry (isUnsafe = false)` -> `unsafe_mid (isUnsafe = true)` ->
   `unsafe_leaf (isUnsafe = true)` with non-trivial `specs.safety`
   preconditions at both unsafe hops. Each callee is verified once via
   `SafeCallSummaryV2`, frame-lifted into its caller via
   `safeRunsToV2_call_of_summary`, and promoted to full
   `ProgramVerifiedV2 progMultiHop specsMultiHop` via
   `bodyVerifiedWithCallSafetyV2_of_summary`, alongside exact
   `WellFormedV2 ∧ SatisfiesPostV2 ∧ ¬ DivergesV2 ∧ BehaviorV2 ∧ CallSiteSafetyV2`
   and a negative non-vacuity refutation (`canary_multihop_bad_caller_refuted`).
2. **Step-indexed mutual-recursion soundness canary (`progMutualSpin`):**
   diverging mutually recursive `unsafe fn spin_a <-> unsafe fn spin_b` with
   alternating non-trivial `specs.safety` preconditions, proved via
   `stepIndexed_mutual_soundness` + `safeWithinV2_call_of_summary` -> full
   `ProgramVerifiedV2 progMutualSpin specsMutualSpin` (without any termination
   measure), paired with a negative back-edge refutation
   (`canary_mutual_spin_bad_backedge_refuted`).
3. **Ranked terminating mutual-recursion soundness canary
   (`progMutualParity`):**
   mutually recursive `unsafe fn is_even_unsafe <-> unsafe fn is_odd_unsafe`
   over bounded `u8` inputs (`bv.toNat ≤ 100`), proved via
   `ranked_mutual_soundness` + `safeRunsToV2_call_of_summary` -> full
   `ProgramVerifiedV2 progMutualParity specsMutualParity` plus exact parity
   `BehaviorV2` and `¬ DivergesV2`.
-/

namespace Anneal.MirWp.CallSafetyCanaries

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Canary 1: Multi-Hop `unsafe fn` Chain (`safe_entry -> unsafe_mid -> unsafe_leaf`) -/

/-- `unsafe fn unsafe_leaf(a: bool, b: bool) -> bool` returning `a`. -/
@[expose] noncomputable def bodyMultiLeaf : Body := {
  argumentCount := 2
  isUnsafe := true
  locals := [.bool, .bool, .bool]
  basicBlocks := [
    { statements := [.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩))]
      terminator := .return_ }
  ]
  identity := "canary::multihop::unsafe_leaf"
}

/-- `unsafe fn unsafe_mid(flag: bool) -> bool` calling
`unsafe_leaf(flag, true)`. -/
@[expose] noncomputable def bodyMultiMid : Body := {
  argumentCount := 1
  isUnsafe := true
  locals := [.bool, .bool, .bool]
  basicBlocks := [
    { statements :=
        [.assign ⟨2, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩))]
      terminator := .call 2 [.copy ⟨1, []⟩, .move ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .return_ }
  ]
  identity := "canary::multihop::unsafe_mid"
}

/-- `fn safe_entry(flag: bool) -> bool`: if `flag`, calls `unsafe_mid(flag)`;
otherwise returns `false`. -/
@[expose] noncomputable def bodyMultiEntry : Body := {
  argumentCount := 1
  isUnsafe := false
  locals := [.bool, .bool]
  basicBlocks := [
    { statements := []
      terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(BitVec.ofNat 128 0, 2)], 1⟩ },
    { statements := []
      terminator := .call 1 [.move ⟨1, []⟩] ⟨0, []⟩ (some 3) .continue_ },
    { statements :=
        [.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 0)⟩))]
      terminator := .goto 3 },
    { statements := []
      terminator := .return_ }
  ]
  identity := "canary::multihop::safe_entry"
}

@[expose] noncomputable def progMultiHop : Program := {
  bodies := [bodyMultiEntry, bodyMultiMid, bodyMultiLeaf]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .crate
}

/-- Non-trivial call-site safety contracts for both unsafe hops. -/
@[expose] noncomputable def specsMultiHop : SpecsV2 := {
  safety := fun id q =>
    if id == "canary::multihop::unsafe_leaf" then
      q.args = [.bool true, .bool true]
    else if id == "canary::multihop::unsafe_mid" then
      q.args = [.bool true]
    else
      True
  property := fun _ => True
}

theorem progMultiHop_hasUnsafeCall :
    programHasUnsafeCallV2 progMultiHop = true :=
  rfl

private theorem summary_multiLeaf :
    SafeCallSummaryV2 progMultiHop specsMultiHop.safety 2
      (fun args _ => args = [.bool true, .bool true])
      (fun _ m r memD => r = .bool true ∧ memD = m) := by
  intro calleeBody args m retDst? retTarget? cm hBody hPre
  injection hBody with hB
  subst hB
  subst hPre
  refine ⟨stateV2
    (callFrameV2 2 0 1 [.immediate (some (.bool true)), .immediate none,
      .immediate (some (.bool true))] retDst? retTarget?) cm m, ?_, ?_⟩
  · exact safeRunsToV2_step_le_len
      (by rfl)
      (.refl _)
  · refine ⟨_, bodyMultiLeaf, _, .bool, .bool true, m, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem summary_multiMid :
    SafeCallSummaryV2 progMultiHop specsMultiHop.safety 1
      (fun args _ => args = [.bool true])
      (fun _ m r memD => r = .bool true ∧ memD = m) := by
  intro calleeBody args m retDst? retTarget? cm hBody hPre
  injection hBody with hB
  subst hB
  subst hPre
  refine ⟨stateV2
    (callFrameV2 1 1 0 [.immediate (some (.bool true)),
      .immediate (some (.bool true)), .immediate none] retDst? retTarget?)
    cm m, ?_, ?_⟩
  · apply safeRunsToV2_step_le_len (s' := stateV2
      (callFrameV2 1 0 1 [.immediate none, .immediate (some (.bool true)),
        .immediate (some (.bool true))] retDst? retTarget?) cm m)
    · rfl
    · refine safeRunsToV2_call_of_summary (rest := [])
        (args := [.bool true, .bool true]) (dst := ⟨0, []⟩) (t := 1)
        summary_multiLeaf rfl rfl (by decide) rfl
        (fun _ => rfl)
        (by rfl)
        rfl rfl rfl rfl rfl rfl
        (fun r memD hQ => ?_)
      let ⟨hr, hMem⟩ := hQ
      subst hr
      subst memD
      exact ⟨[.immediate (some (.bool true)), .immediate (some (.bool true)),
        .immediate none], m, rfl, .refl _⟩
  · refine ⟨_, bodyMultiMid, _, .bool, .bool true, m, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem summary_multiEntry :
    SafeCallSummaryV2 progMultiHop specsMultiHop.safety 0
      (fun args _ => ∃ flag : Bool, args = [.bool flag])
      (fun args m r memD => args = [r] ∧ memD = m) := by
  intro calleeBody args m retDst? retTarget? cm hBody hPre
  injection hBody with hB
  subst hB
  let ⟨flag, hArgs⟩ := hPre
  subst hArgs
  cases flag with
  | false =>
    refine ⟨stateV2
      (callFrameV2 0 3 0 [.immediate (some (.bool false)),
        .immediate (some (.bool false))] retDst? retTarget?) cm m, ?_, ?_⟩
    · exact safeRunsToV2_step_le_len (by rfl)
        (safeRunsToV2_step_le_len (by rfl)
          (safeRunsToV2_step_le_len (by rfl) (.refl _)))
    · refine ⟨_, bodyMultiEntry, _, .bool, .bool false, m, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    refine ⟨stateV2
      (callFrameV2 0 3 0 [.immediate (some (.bool true)), .immediate none]
        retDst? retTarget?) cm m, ?_, ?_⟩
    · apply safeRunsToV2_step_le_len (s' := stateV2
        (callFrameV2 0 1 0 [.immediate none, .immediate (some (.bool true))]
          retDst? retTarget?) cm m)
      · rfl
      · refine safeRunsToV2_call_of_summary (rest := [])
          (args := [.bool true]) (dst := ⟨0, []⟩) (t := 3)
          summary_multiMid rfl rfl (by decide) rfl
          (fun _ => rfl)
          (by rfl)
          rfl rfl rfl rfl rfl rfl
          (fun r memD hQ => ?_)
        let ⟨hr, hMem⟩ := hQ
        subst hr
        subst memD
        exact ⟨[.immediate (some (.bool true)), .immediate none], m, rfl, .refl _⟩
    · refine ⟨_, bodyMultiEntry, _, .bool, .bool true, m, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem validEntry_oneBool {body : Body}
    (hArgs : (body.locals.drop 1).take body.argumentCount = [.bool])
    {q : Query} (hValid : ValidEntryArgsV2 body q) :
    ∃ b : Bool, q.args = [.bool b] := by
  let ⟨_, hChk, _⟩ := hValid
  rw [hArgs] at hChk
  cases hA : q.args with
  | nil => rw [hA] at hChk; cases hChk
  | cons v rest =>
    rw [hA] at hChk
    cases rest with
    | cons _ _ =>
      change (checkValV2 v MirTy.bool && checkArgsMatchV2 (_ :: _) []) = true
        at hChk
      revert hChk
      cases checkValV2 v MirTy.bool <;> (intro hChk; cases hChk)
    | nil =>
      cases v with
      | bool b => exact ⟨b, rfl⟩
      | boxPtr _ len => cases len <;> cases hChk
      | optionVal o => cases o <;> cases hChk
      | _ => cases hChk

/-- Full `ProgramVerifiedV2` over all 3 bodies of `progMultiHop` (including
`CallSiteSafetyV2` at both unsafe call hops), assembled purely from modular
single-frame `SafeCallSummaryV2` proofs. -/
theorem canary_multihop_program_verified :
    ProgramVerifiedV2 progMultiHop specsMultiHop := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩
  intro defId body hAt
  cases defId with
  | zero =>
    injection hAt with hB
    subst hB
    refine bodyVerifiedWithCallSafetyV2_of_summary rfl rfl summary_multiEntry
      (fun q hValid _ => validEntry_oneBool rfl hValid)
      (fun q _ _ retTy r _ hValid _ hRetTy _ _ hQ => ?_)
    injection hRetTy with hT
    subst hT
    let ⟨hA, _⟩ := hQ
    let ⟨b, hB⟩ := validEntry_oneBool rfl hValid
    rw [hB] at hA
    injection hA with hV _
    subst hV
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ d1 =>
    cases d1 with
    | zero =>
      injection hAt with hB
      subst hB
      refine bodyVerifiedWithCallSafetyV2_of_summary rfl rfl summary_multiMid
        (fun q _ hPre => hPre rfl)
        (fun _ _ _ retTy r _ _ _ hRetTy _ _ hQ => ?_)
      injection hRetTy with hT
      subst hT
      let ⟨hr, _⟩ := hQ
      subst hr
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ d2 =>
      cases d2 with
      | zero =>
        injection hAt with hB
        subst hB
        refine bodyVerifiedWithCallSafetyV2_of_summary rfl rfl summary_multiLeaf
          (fun q _ hPre => hPre rfl)
          (fun _ _ _ retTy r _ _ _ hRetTy _ _ hQ => ?_)
        injection hRetTy with hT
        subst hT
        let ⟨hr, _⟩ := hQ
        subst hr
        exact ⟨rfl, rfl, rfl, rfl⟩
      | succ _ => cases hAt

/-- End-to-end exact functional & call-site-safety theorem on `safe_entry`:
for every `flag : Bool`, `progMultiHop` terminates without faulting, returns
`.bool flag`, and satisfies `CallSiteSafetyV2` across both unsafe hops. -/
theorem canary_multihop_entry_behavior (flag : Bool) :
    let q : Query := { args := [.bool flag] }
    let post : TerminalOut → Prop :=
      fun o => ∃ cmOut, o = .returned ⟨.bool flag, cmOut⟩
    WellFormedV2 progMultiHop q ∧
      SatisfiesPostV2 progMultiHop q post ∧
      ¬ DivergesV2 progMultiHop q ∧
      (∃ o, BehaviorV2 progMultiHop q o ∧ post o) ∧
      CallSiteSafetyV2 progMultiHop specsMultiHop.safety q := by
  intro q post
  have hInit : initStateV2 progMultiHop q =
      .ok (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (.bool flag))])
        ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩)) := by
    cases flag <;> rfl
  let ⟨sRet, hRun, hAt⟩ :=
    summary_multiEntry bodyMultiEntry [.bool flag] (entryMemoryWithCaller ⟨[]⟩)
      none none ⟨[]⟩ rfl ⟨flag, rfl⟩
  let ⟨_, r, _, hQ, hDone⟩ :=
    evalStepV2_root_return_of_atReturn hAt
      (fun _ b' retTy r' _ hB hRetTy _ _ hQr => by
        injection hB with hBeq
        subst hBeq
        injection hRetTy with hT
        subst hT
        let ⟨hEq, _⟩ := hQr
        injection hEq with hR
        subst hR
        exact ⟨rfl, rfl, rfl, rfl⟩)
  have hSafeRun : SafeRunsV2 progMultiHop specsMultiHop.safety post
      (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (.bool flag))])
        ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩)) := by
    refine safeRunsToV2_safeRunsV2 hRun (safeRunsV2_done hDone ?_)
    let ⟨hEq, _⟩ := hQ
    injection hEq with hR
    subst hR
    exact ⟨_, rfl⟩
  exact wellFormed_and_callSiteSafetyV2_of_safeRunsV2 hInit hSafeRun

/-- Negative non-vacuity check: removing the `flag` guard so `safe_entry` calls
`unsafe_mid(false)` violates `CallSiteSafetyV2`. -/
@[expose] noncomputable def bodyMultiEntryBad : Body := {
  argumentCount := 1
  isUnsafe := false
  locals := [.bool, .bool]
  basicBlocks := [
    { statements := []
      terminator := .call 1 [.move ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .return_ }
  ]
  identity := "canary::multihop::safe_entry_bad"
}

@[expose] noncomputable def progMultiHopBad : Program := {
  bodies := [bodyMultiEntryBad, bodyMultiMid, bodyMultiLeaf]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .crate
}

theorem canary_multihop_bad_caller_refuted :
    ¬ CallSiteSafetyV2 progMultiHopBad specsMultiHop.safety
        { args := [.bool false] } := by
  intro hCss
  have hInit : initStateV2 progMultiHopBad { args := [.bool false] } =
      .ok (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (.bool false))])
        ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩)) := rfl
  have hStep : StepV2 progMultiHopBad
      (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (.bool false))])
        ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩))
      (.step (stackStateV2
        [ callFrameV2 1 0 0 [.immediate none, .immediate (some (.bool false)), .immediate none]
            (some ⟨0, []⟩) (some 1)
        , frameV2 0 0 0 [.immediate none, .immediate none] ]
        ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩))) :=
    ⟨0, validChoiceV2_zero _ _, rfl⟩
  have hBad := hCss _ _ _ hInit (.refl _) hStep rfl _ _ rfl bodyMultiMid rfl rfl
  change ([Val.bool false] = [Val.bool true]) at hBad
  cases hBad

/-! ## Canary 2: Step-Indexed Mutual-Recursion Soundness (`spin_a <-> spin_b`) -/

/-- `unsafe fn spin_a(b: bool) -> bool`: flips `b` and calls `spin_b(!b)`. -/
@[expose] noncomputable def bodySpinA : Body := {
  argumentCount := 1
  isUnsafe := true
  locals := [.bool, .bool, .bool]
  basicBlocks := [
    { statements := [.assign ⟨2, []⟩ (.unaryOp .not (.move ⟨1, []⟩))]
      terminator := .call 1 [.move ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .return_ }
  ]
  identity := "canary::mutual::spin_a"
}

/-- `unsafe fn spin_b(b: bool) -> bool`: flips `b` and calls `spin_a(!b)`. -/
@[expose] noncomputable def bodySpinB : Body := {
  argumentCount := 1
  isUnsafe := true
  locals := [.bool, .bool, .bool]
  basicBlocks := [
    { statements := [.assign ⟨2, []⟩ (.unaryOp .not (.move ⟨1, []⟩))]
      terminator := .call 0 [.move ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .return_ }
  ]
  identity := "canary::mutual::spin_b"
}

@[expose] noncomputable def progMutualSpin : Program := {
  bodies := [bodySpinA, bodySpinB]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .crate
}

/-- Alternating safety contracts across the mutually recursive SCC:
`spin_a` requires `true`, `spin_b` requires `false`. -/
@[expose] noncomputable def specsMutualSpin : SpecsV2 := {
  safety := fun id q =>
    if id == "canary::mutual::spin_a" then
      q.args = [.bool true]
    else if id == "canary::mutual::spin_b" then
      q.args = [.bool false]
    else
      True
  property := fun _ => True
}

theorem progMutualSpin_hasUnsafeCall :
    programHasUnsafeCallV2 progMutualSpin = true :=
  rfl

@[expose] noncomputable def mutualSpinContracts : DefId → CalleeContractV2
  | 0 => { pre := fun args _ => args = [.bool true], post := fun _ _ _ _ => False }
  | 1 => { pre := fun args _ => args = [.bool false], post := fun _ _ _ _ => False }
  | _ => { pre := fun _ _ => False, post := fun _ _ _ _ => False }

private theorem mutualSpin_stepIndexed_summaries :
    ∀ (n : Nat) (d : DefId),
      StepIndexedCallSummaryV2 progMutualSpin specsMutualSpin.safety d
        (mutualSpinContracts d).pre (mutualSpinContracts d).post n := by
  refine stepIndexed_mutual_soundness mutualSpinContracts (fun n ih d => ?_)
  cases d with
  | zero =>
    intro calleeBody args m retDst? retTarget? cm hBody hPre
    injection hBody with hB
    subst hB
    subst hPre
    refine safeWithinV2_step_le_len
      (s' := stateV2
        (callFrameV2 0 0 1 [.immediate none, .immediate none,
          .immediate (some (.bool false))] retDst? retTarget?) cm m)
      (by rfl) ?_
    cases n with
    | zero => exact True.intro
    | succ k =>
      refine safeWithinV2_call_of_summary (rest := [])
        (args := [.bool false]) (dst := ⟨0, []⟩) (t := 1)
        (ih k 1 (Nat.le_succ k)) rfl rfl (by decide) rfl
        (fun _ => rfl)
        (by rfl)
        rfl rfl rfl rfl rfl rfl
        (fun _ _ _ _ hFalse => False.elim hFalse)
  | succ d1 =>
    cases d1 with
    | zero =>
      intro calleeBody args m retDst? retTarget? cm hBody hPre
      injection hBody with hB
      subst hB
      subst hPre
      refine safeWithinV2_step_le_len
        (s' := stateV2
          (callFrameV2 1 0 1 [.immediate none, .immediate none,
            .immediate (some (.bool true))] retDst? retTarget?) cm m)
        (by rfl) ?_
      cases n with
      | zero => exact True.intro
      | succ k =>
        refine safeWithinV2_call_of_summary (rest := [])
          (args := [.bool true]) (dst := ⟨0, []⟩) (t := 1)
          (ih k 0 (Nat.le_succ k)) rfl rfl (by decide) rfl
          (fun _ => rfl)
          (by rfl)
          rfl rfl rfl rfl rfl rfl
          (fun _ _ _ _ hFalse => False.elim hFalse)
    | succ _ =>
      intro _ _ _ _ _ _ _ hFalse
      exact False.elim hFalse

/-- Full `ProgramVerifiedV2` for the diverging mutually recursive `unsafe fn`
SCC `spin_a <-> spin_b`, proving both `WellFormedV2` and `CallSiteSafetyV2`
at every reachable call depth without a termination measure. -/
theorem canary_mutual_spin_program_verified :
    ProgramVerifiedV2 progMutualSpin specsMutualSpin := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩
  intro defId body hAt
  cases defId with
  | zero =>
    injection hAt with hB
    subst hB
    exact bodyVerifiedWithCallSafetyV2_of_stepIndexed_summary rfl rfl
      (fun n => mutualSpin_stepIndexed_summaries n 0)
      (fun _ _ hPre => hPre rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ hFalse => False.elim hFalse)
  | succ d1 =>
    cases d1 with
    | zero =>
      injection hAt with hB
      subst hB
      exact bodyVerifiedWithCallSafetyV2_of_stepIndexed_summary rfl rfl
        (fun n => mutualSpin_stepIndexed_summaries n 1)
        (fun _ _ hPre => hPre rfl)
        (fun _ _ _ _ _ _ _ _ _ _ _ hFalse => False.elim hFalse)
    | succ _ => cases hAt

/-- Negative back-edge soundness contrast: if `spin_b` passes `b = false`
directly to `spin_a` without flipping, `CallSiteSafetyV2` fails on the
recursive back-edge (step 3). -/
@[expose] noncomputable def bodySpinBBad : Body := {
  argumentCount := 1
  isUnsafe := true
  locals := [.bool, .bool]
  basicBlocks := [
    { statements := []
      terminator := .call 0 [.move ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .return_ }
  ]
  identity := "canary::mutual::spin_b"
}

@[expose] noncomputable def progMutualSpinBad : Program := {
  bodies := [bodySpinA, bodySpinBBad]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .crate
}

theorem canary_mutual_spin_bad_backedge_refuted :
    ¬ CallSiteSafetyV2 progMutualSpinBad specsMutualSpin.safety
        { args := [.bool true] } := by
  intro hCss
  let m0 := entryMemoryWithCaller ⟨[]⟩
  let s0 := stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some (.bool true)),
    .immediate none]) ⟨[]⟩ m0
  let s1 := stateV2 (frameV2 0 0 1 [.immediate none, .immediate none,
    .immediate (some (.bool false))]) ⟨[]⟩ m0
  let s2 := stackStateV2
    [ callFrameV2 1 0 0 [.immediate none, .immediate (some (.bool false))]
        (some ⟨0, []⟩) (some 1)
    , frameV2 0 0 1 [.immediate none, .immediate none, .immediate none] ]
    ⟨[]⟩ m0
  let s3 := stackStateV2
    [ callFrameV2 0 0 0 [.immediate none, .immediate (some (.bool false)), .immediate none]
        (some ⟨0, []⟩) (some 1)
    , callFrameV2 1 0 0 [.immediate none, .immediate none] (some ⟨0, []⟩) (some 1)
    , frameV2 0 0 1 [.immediate none, .immediate none, .immediate none] ]
    ⟨[]⟩ m0
  have hInit : initStateV2 progMutualSpinBad { args := [.bool true] } = .ok s0 := rfl
  have h01 : StepV2 progMutualSpinBad s0 (.step s1) := ⟨0, validChoiceV2_zero _ _, rfl⟩
  have h12 : StepV2 progMutualSpinBad s1 (.step s2) := ⟨0, validChoiceV2_zero _ _, rfl⟩
  have h23 : StepV2 progMutualSpinBad s2 (.step s3) := ⟨0, validChoiceV2_zero _ _, rfl⟩
  have hReach02 : ReachesV2 progMutualSpinBad s0 s2 :=
    .tail (.tail (.refl s0) h01) h12
  have hBad := hCss s0 s2 s3 hInit hReach02 h23 rfl _ _ rfl bodySpinA rfl rfl
  change ([Val.bool false] = [Val.bool true]) at hBad
  cases hBad

/-! ## Canary 3: Ranked Terminating Mutual-Recursion Soundness (`is_even_unsafe <-> is_odd_unsafe`) -/

abbrev u8TyCs : MirTy := .int .i8 false

/-- `unsafe fn is_even_unsafe(x: u8) -> bool`: if `x == 0` returns `true`, else
calls `is_odd_unsafe(x - 1)`. -/
@[expose] noncomputable def bodyEvenUnsafe : Body := {
  argumentCount := 1
  isUnsafe := true
  locals := [.bool, u8TyCs, u8TyCs]
  basicBlocks := [
    { statements := []
      terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(BitVec.ofNat 128 0, 1)], 2⟩ },
    { statements :=
        [.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩))]
      terminator := .goto 3 },
    { statements :=
        [.assign ⟨2, []⟩ (.binaryOp .sub (.move ⟨1, []⟩)
          (.constant ⟨u8TyCs, .scalar (BitVec.ofNat 128 1)⟩))]
      terminator := .call 1 [.move ⟨2, []⟩] ⟨0, []⟩ (some 3) .continue_ },
    { statements := []
      terminator := .return_ }
  ]
  identity := "canary::parity::is_even_unsafe"
}

/-- `unsafe fn is_odd_unsafe(x: u8) -> bool`: if `x == 0` returns `false`, else
calls `is_even_unsafe(x - 1)`. -/
@[expose] noncomputable def bodyOddUnsafe : Body := {
  argumentCount := 1
  isUnsafe := true
  locals := [.bool, u8TyCs, u8TyCs]
  basicBlocks := [
    { statements := []
      terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(BitVec.ofNat 128 0, 1)], 2⟩ },
    { statements :=
        [.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 0)⟩))]
      terminator := .goto 3 },
    { statements :=
        [.assign ⟨2, []⟩ (.binaryOp .sub (.move ⟨1, []⟩)
          (.constant ⟨u8TyCs, .scalar (BitVec.ofNat 128 1)⟩))]
      terminator := .call 0 [.move ⟨2, []⟩] ⟨0, []⟩ (some 3) .continue_ },
    { statements := []
      terminator := .return_ }
  ]
  identity := "canary::parity::is_odd_unsafe"
}

@[expose] noncomputable def progMutualParity : Program := {
  bodies := [bodyEvenUnsafe, bodyOddUnsafe]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .crate
}

@[expose] noncomputable def specsMutualParity : SpecsV2 := {
  safety := fun id q =>
    if id == "canary::parity::is_even_unsafe" ||
        id == "canary::parity::is_odd_unsafe" then
      ∃ bv : BitVec 128, q.args = [.scalar ⟨.i8, false, bv⟩] ∧ bv.toNat ≤ 100
    else
      True
  property := fun _ => True
}

theorem progMutualParity_hasUnsafeCall :
    programHasUnsafeCallV2 progMutualParity = true :=
  rfl

/-- Boolean parity specification on `Nat`: `true` iff `n` is even. -/
@[expose] def isEvenNat : Nat → Bool
  | 0 => true
  | n + 1 => !isEvenNat n

private theorem u8_lt_256_of_le_100 {k : Nat} (hk : k ≤ 100) :
    k < intWidthModulus .i8 :=
  Nat.lt_of_le_of_lt hk (by decide)

private theorem u8_lt_2p128_of_le_100 {k : Nat} (hk : k ≤ 100) :
    k < Nat.pow 2 128 :=
  Nat.lt_of_le_of_lt hk (by decide)

private theorem toNat_ofNat128_le_100 {k : Nat} (hk : k ≤ 100) :
    (BitVec.ofNat 128 k).toNat = k :=
  Nat.mod_eq_of_lt (u8_lt_2p128_of_le_100 hk)

private theorem truncateBits_i8_ofNat_le_100 {k : Nat} (hk : k ≤ 100) :
    truncateBits .i8 (BitVec.ofNat 128 k) = BitVec.ofNat 128 k := by
  apply truncateBits_of_toNat_lt
  rw [toNat_ofNat128_le_100 hk]
  exact u8_lt_256_of_le_100 hk

private theorem checkValV2_u8_ofNat_le_100 {k : Nat} (hk : k ≤ 100) :
    checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 k⟩) u8TyCs = true :=
  checkVal_scalar_of_toNat_lt
    (by rw [toNat_ofNat128_le_100 hk]; exact u8_lt_256_of_le_100 hk)

private theorem bv_eq_ofNat128_of_toNat {bv : BitVec 128} {k : Nat}
    (hk : k ≤ 100) (hEq : bv.toNat = k) :
    bv = BitVec.ofNat 128 k := by
  apply bitVec_eq_of_toNat_eq
  rw [hEq, toNat_ofNat128_le_100 hk]

private theorem evalSwitchBranches_u8_succ {k : Nat} (hk : k + 1 ≤ 100) :
    evalSwitchBranches .i8 (BitVec.ofNat 128 (k + 1)) 2
      [(BitVec.ofNat 128 0, 1)] = .ok 2 := by
  unfold evalSwitchBranches
  rw [truncateBits_i8_ofNat_le_100 hk,
    truncateBits_i8_ofNat_le_100 (Nat.zero_le 100)]
  have hNe : (BitVec.ofNat 128 (k + 1) == BitVec.ofNat 128 0) = false := by
    cases hEq : (BitVec.ofNat 128 (k + 1) == BitVec.ofNat 128 0) with
    | false => rfl
    | true =>
      have hVal : (BitVec.ofNat 128 (k + 1)).toNat = (BitVec.ofNat 128 0).toNat :=
        congrArg BitVec.toNat (eq_of_beq hEq)
      rw [toNat_ofNat128_le_100 hk] at hVal
      cases hVal
  rw [hNe]
  rfl

private theorem evalBinOp_sub_u8_succ {k : Nat} (hk : k + 1 ≤ 100) :
    evalBinOp .sub (.scalar ⟨.i8, false, BitVec.ofNat 128 (k + 1)⟩)
        (.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩) =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 k⟩) := by
  rw [evalBinOp_sub_unsigned_eq .i8
      (by rw [toNat_ofNat128_le_100 hk]; exact u8_lt_256_of_le_100 hk)
      (by rw [toNat_ofNat128_le_100 (by decide : 1 ≤ 100)]; decide),
    toNat_ofNat128_le_100 hk, toNat_ofNat128_le_100 (by decide : 1 ≤ 100)]
  have hMod : Nat.mod (k + 1 + (intWidthModulus .i8 - 1)) (intWidthModulus .i8) =
      k := by
    change Nat.mod (k + 256) 256 = k
    exact (Nat.add_mod_right k 256).trans
      (Nat.mod_eq_of_lt (u8_lt_256_of_le_100 (Nat.le_of_succ_le hk)))
  rw [hMod]

private theorem evalStepV2_u8_sub_one_step {defId : DefId} {body : Body}
    {k : Nat} {m : MemoryState} {cm : CallerMemory}
    {retDst? : Option Place} {retTarget? : Option BasicBlockId}
    {term2 : TerminatorKind}
    (hk : k + 1 ≤ 100)
    (hBody : Trusted.MirSemantics.getElem? progMutualParity.bodies defId = some body)
    (hLocs : body.locals = [.bool, u8TyCs, u8TyCs])
    (hBB2 : Trusted.MirSemantics.getElem? body.basicBlocks 2 = some
      { statements :=
          [.assign ⟨2, []⟩ (.binaryOp .sub (.move ⟨1, []⟩)
            (.constant ⟨u8TyCs, .scalar (BitVec.ofNat 128 1)⟩))]
        terminator := term2 }) :
    evalStepV2 progMutualParity
      (stateV2
        (callFrameV2 defId 2 0
          [.immediate none,
           .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k + 1)⟩)),
           .immediate none]
          retDst? retTarget?)
        cm m) =
    .step
      (stateV2
        (callFrameV2 defId 2 1
          [.immediate none,
           .immediate none,
           .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 k⟩))]
          retDst? retTarget?)
        cm m) := by
  have hStmt : evalStepV2 progMutualParity
      (stateV2
        (callFrameV2 defId 2 0
          [.immediate none,
           .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k + 1)⟩)),
           .immediate none]
          retDst? retTarget?)
        cm m) =
      evalStatementV2 body
        (callFrameV2 defId 2 0
          [.immediate none,
           .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k + 1)⟩)),
           .immediate none]
          retDst? retTarget?) m cm
        (.assign ⟨2, []⟩ (.binaryOp .sub (.move ⟨1, []⟩)
          (.constant ⟨u8TyCs, .scalar (BitVec.ofNat 128 1)⟩))) := by
    unfold evalStepV2
    dsimp only [activeFrameBody]
    rw [hBody]
    dsimp only
    rw [hBB2]
    rfl
  rw [hStmt]
  refine evalStatementV2_assign_local_frame
    (l1 := [.immediate none, .immediate none, .immediate none])
    (by rw [hLocs]; rfl) ?_
    (writePlaceDestV2_immediate_ok
      (checkValV2_u8_ofNat_le_100 (Nat.le_of_succ_le hk)) rfl rfl)
    (by rw [hLocs]; rfl)
  rw [hLocs]
  unfold evalRvalueV2
  dsimp only
  rw [show evalPrimitiveOperandV2 [.bool, u8TyCs, u8TyCs]
      [.immediate none,
       .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k + 1)⟩)),
       .immediate none] m (.move ⟨1, []⟩) =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 (k + 1)⟩,
        [.immediate none, .immediate none, .immediate none], m) from rfl]
  dsimp only
  rw [show evalPrimitiveOperandV2 [.bool, u8TyCs, u8TyCs]
      [.immediate none, .immediate none, .immediate none] m
      (.constant ⟨u8TyCs, .scalar (BitVec.ofNat 128 1)⟩) =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
        [.immediate none, .immediate none, .immediate none], m) from rfl]
  dsimp only
  rw [evalBinOp_sub_u8_succ hk]

@[expose] noncomputable def parityContracts : DefId → RankedContractV2
  | 0 => {
      pre := fun k args _ =>
        k ≤ 100 ∧ args = [.scalar ⟨.i8, false, BitVec.ofNat 128 k⟩]
      post := fun k _ m r memD => r = .bool (isEvenNat k) ∧ memD = m
    }
  | 1 => {
      pre := fun k args _ =>
        k ≤ 100 ∧ args = [.scalar ⟨.i8, false, BitVec.ofNat 128 k⟩]
      post := fun k _ m r memD => r = .bool (!isEvenNat k) ∧ memD = m
    }
  | _ => {
      pre := fun _ _ _ => False
      post := fun _ _ _ _ _ => False
    }

private theorem mutualParity_ranked_summaries :
    ∀ (k : Nat) (d : DefId),
      SafeCallSummaryV2 progMutualParity specsMutualParity.safety d
        ((parityContracts d).pre k) ((parityContracts d).post k) := by
  refine ranked_mutual_soundness parityContracts (fun k ih d => ?_)
  cases d with
  | zero =>
    intro calleeBody args m retDst? retTarget? cm hBody hPre
    injection hBody with hB
    subst hB
    let ⟨hk, hArgs⟩ := hPre
    subst hArgs
    cases k with
    | zero =>
      refine ⟨stateV2
        (callFrameV2 0 3 0
          [.immediate (some (.bool true)),
           .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)),
           .immediate none]
          retDst? retTarget?) cm m, ?_, ?_⟩
      · exact safeRunsToV2_step_le_len (by rfl)
          (safeRunsToV2_step_le_len (by rfl)
            (safeRunsToV2_step_le_len (by rfl) (.refl _)))
      · refine ⟨_, bodyEvenUnsafe, _, .bool, .bool true, m, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ k' =>
      have hk' : k' ≤ 100 := Nat.le_of_succ_le hk
      refine ⟨stateV2
        (callFrameV2 0 3 0
          [.immediate (some (.bool (!isEvenNat k'))), .immediate none, .immediate none]
          retDst? retTarget?) cm m, ?_, ?_⟩
      · have hSw : evalStepV2 progMutualParity
            (stateV2
              (callFrameV2 0 0 0
                [.immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                 .immediate none]
                retDst? retTarget?) cm m) =
            .step (stateV2
              (callFrameV2 0 2 0
                [.immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                 .immediate none]
                retDst? retTarget?) cm m) := by
          have hT : evalTerminatorV2 bodyEvenUnsafe
              { statements := [],
                terminator :=
                  .switchInt (.copy ⟨1, []⟩) ⟨[(BitVec.ofNat 128 0, 1)], 2⟩ }
              (callFrameV2 0 0 0 [.immediate none,
               .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
               .immediate none]
                retDst? retTarget?) m cm
              progMutualParity.panicStrategy progMutualParity.hasLocalPanicHandler
              progMutualParity.overflowChecks =
              .step (stateV2
                (callFrameV2 0 2 0 [.immediate none,
               .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
               .immediate none]
                  retDst? retTarget?) cm m) := by
            unfold evalTerminatorV2
            dsimp only
            rw [show evalPrimitiveOperandV2 bodyEvenUnsafe.locals [.immediate none,
               .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
               .immediate none] m (.copy ⟨1, []⟩) =
                .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩, [.immediate none,
               .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
               .immediate none], m) from rfl]
            dsimp only
            rw [evalSwitchBranches_u8_succ hk]
            rfl
          exact hT
        have hSub : evalStepV2 progMutualParity
            (stateV2
              (callFrameV2 0 2 0
                [.immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                 .immediate none]
                retDst? retTarget?) cm m) =
            .step (stateV2
              (callFrameV2 0 2 1
                [.immediate none,
                 .immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩))]
                retDst? retTarget?) cm m) :=
          evalStepV2_u8_sub_one_step hk rfl rfl rfl
        have hCall : evalStepV2 progMutualParity
            (stackStateV2
              [callFrameV2 0 2 1
                [.immediate none,
                 .immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩))]
                retDst? retTarget?] cm m) =
            .step (stackStateV2
              [ callFrameV2 1 0 0
                  (initLocalsLoop bodyOddUnsafe
                    [.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩] 0 bodyOddUnsafe.locals)
                  (some ⟨0, []⟩) (some 3)
              , callFrameV2 0 2 1 [.immediate none, .immediate none, .immediate none]
                  retDst? retTarget? ] cm m) := by
          exact evalStepV2_call_push (caller := callFrameV2 0 2 1
              [.immediate none, .immediate none,
               .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩))]
              retDst? retTarget?) (rest := [])
            (body := bodyEvenUnsafe) (calleeBody := bodyOddUnsafe)
            (typedArgs := [(u8TyCs, .scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩)])
            (locals1 := [.immediate none, .immediate none, .immediate none])
            (mem1 := m) (dstTy := .bool) (retTy := .bool) (dslot := .immediate none)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by intro hD; cases hD)
            rfl
            (by
              change (checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩) u8TyCs &&
                checkArgsMatchV2 [] []) = true
              rw [checkValV2_u8_ofNat_le_100 hk']
              rfl)
            rfl rfl
        refine safeRunsToV2_step_le_len hSw (safeRunsToV2_step_le_len hSub ?_)
        refine safeRunsToV2_call_of_summary (rest := [])
          (args := [.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩])
          (dst := ⟨0, []⟩) (t := 3)
          (ih k' 1 (Nat.lt_succ_self k')) rfl rfl (by decide) ⟨hk', rfl⟩
          (fun _ => ⟨BitVec.ofNat 128 k', rfl,
            by rw [toNat_ofNat128_le_100 hk']; exact hk'⟩)
          hCall
          rfl rfl rfl rfl rfl rfl
          (fun r memD hQ => ?_)
        let ⟨hr, hMem⟩ := hQ
        subst hr
        subst memD
        exact ⟨[.immediate (some (.bool (!isEvenNat k'))), .immediate none,
          .immediate none], m, rfl, .refl _⟩
      · refine ⟨_, bodyEvenUnsafe, _, .bool, .bool (!isEvenNat k'), m, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ d1 =>
    cases d1 with
    | zero =>
      intro calleeBody args m retDst? retTarget? cm hBody hPre
      injection hBody with hB
      subst hB
      let ⟨hk, hArgs⟩ := hPre
      subst hArgs
      cases k with
      | zero =>
        refine ⟨stateV2
          (callFrameV2 1 3 0
            [.immediate (some (.bool false)),
             .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)),
             .immediate none]
            retDst? retTarget?) cm m, ?_, ?_⟩
        · exact safeRunsToV2_step_le_len (by rfl)
            (safeRunsToV2_step_le_len (by rfl)
              (safeRunsToV2_step_le_len (by rfl) (.refl _)))
        · refine ⟨_, bodyOddUnsafe, _, .bool, .bool false, m, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ k' =>
        have hk' : k' ≤ 100 := Nat.le_of_succ_le hk
        have hNotNot : (!!isEvenNat k') = isEvenNat k' := by
          cases isEvenNat k' <;> rfl
        refine ⟨stateV2
          (callFrameV2 1 3 0
            [.immediate (some (.bool (isEvenNat k'))), .immediate none, .immediate none]
            retDst? retTarget?) cm m, ?_, ?_⟩
        · have hSw : evalStepV2 progMutualParity
              (stateV2
                (callFrameV2 1 0 0
                  [.immediate none,
                   .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                   .immediate none]
                  retDst? retTarget?) cm m) =
              .step (stateV2
                (callFrameV2 1 2 0
                  [.immediate none,
                   .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                   .immediate none]
                  retDst? retTarget?) cm m) := by
            have hT : evalTerminatorV2 bodyOddUnsafe
                { statements := [],
                  terminator :=
                    .switchInt (.copy ⟨1, []⟩) ⟨[(BitVec.ofNat 128 0, 1)], 2⟩ }
                (callFrameV2 1 0 0 [.immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                 .immediate none]
                  retDst? retTarget?) m cm
                progMutualParity.panicStrategy progMutualParity.hasLocalPanicHandler
                progMutualParity.overflowChecks =
                .step (stateV2
                  (callFrameV2 1 2 0 [.immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                 .immediate none]
                    retDst? retTarget?) cm m) := by
              unfold evalTerminatorV2
              dsimp only
              rw [show evalPrimitiveOperandV2 bodyOddUnsafe.locals [.immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                 .immediate none] m (.copy ⟨1, []⟩) =
                  .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩, [.immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                 .immediate none], m) from rfl]
              dsimp only
              rw [evalSwitchBranches_u8_succ hk]
              rfl
            exact hT
          have hSub : evalStepV2 progMutualParity
              (stateV2
                (callFrameV2 1 2 0
                  [.immediate none,
                   .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (k' + 1)⟩)),
                   .immediate none]
                  retDst? retTarget?) cm m) =
              .step (stateV2
                (callFrameV2 1 2 1
                  [.immediate none,
                   .immediate none,
                   .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩))]
                  retDst? retTarget?) cm m) :=
            evalStepV2_u8_sub_one_step hk rfl rfl rfl
          have hCall : evalStepV2 progMutualParity
              (stackStateV2
                [callFrameV2 1 2 1
                  [.immediate none,
                   .immediate none,
                   .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩))]
                  retDst? retTarget?] cm m) =
              .step (stackStateV2
                [ callFrameV2 0 0 0
                    (initLocalsLoop bodyEvenUnsafe
                      [.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩] 0 bodyEvenUnsafe.locals)
                    (some ⟨0, []⟩) (some 3)
                , callFrameV2 1 2 1 [.immediate none, .immediate none, .immediate none]
                    retDst? retTarget? ] cm m) := by
            exact evalStepV2_call_push (caller := callFrameV2 1 2 1
                [.immediate none, .immediate none,
                 .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩))]
                retDst? retTarget?) (rest := [])
              (body := bodyOddUnsafe) (calleeBody := bodyEvenUnsafe)
              (typedArgs := [(u8TyCs, .scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩)])
              (locals1 := [.immediate none, .immediate none, .immediate none])
              (mem1 := m) (dstTy := .bool) (retTy := .bool) (dslot := .immediate none)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by intro hD; cases hD)
              rfl
              (by
                change (checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩) u8TyCs &&
                  checkArgsMatchV2 [] []) = true
                rw [checkValV2_u8_ofNat_le_100 hk']
                rfl)
              rfl rfl
          refine safeRunsToV2_step_le_len hSw (safeRunsToV2_step_le_len hSub ?_)
          refine safeRunsToV2_call_of_summary (rest := [])
            (args := [.scalar ⟨.i8, false, BitVec.ofNat 128 k'⟩])
            (dst := ⟨0, []⟩) (t := 3)
            (ih k' 0 (Nat.lt_succ_self k')) rfl rfl (by decide) ⟨hk', rfl⟩
            (fun _ => ⟨BitVec.ofNat 128 k', rfl,
              by rw [toNat_ofNat128_le_100 hk']; exact hk'⟩)
            hCall
            rfl rfl rfl rfl rfl rfl
            (fun r memD hQ => ?_)
          let ⟨hr, hMem⟩ := hQ
          subst hr
          subst memD
          exact ⟨[.immediate (some (.bool (isEvenNat k'))), .immediate none,
            .immediate none], m, rfl, .refl _⟩
        · refine ⟨_, bodyOddUnsafe, _, .bool, .bool (isEvenNat k'), m, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
          change Val.bool (isEvenNat k') = Val.bool (! !isEvenNat k')
          rw [hNotNot]
    | succ _ =>
      intro _ _ _ _ _ _ _ hFalse
      exact False.elim hFalse

/-- Full `ProgramVerifiedV2` over the terminating mutually recursive `unsafe fn`
parity SCC (`is_even_unsafe <-> is_odd_unsafe`). -/
theorem canary_mutual_parity_program_verified :
    ProgramVerifiedV2 progMutualParity specsMutualParity := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩
  intro defId body hAt
  cases defId with
  | zero =>
    injection hAt with hB
    subst hB
    refine bodyVerifiedWithCallSafetyV2_of_safeRunsV2 rfl rfl (fun q hValid hPre => ?_)
    let ⟨bv, hArgs, hLe⟩ := hPre rfl
    have hBv : bv = BitVec.ofNat 128 bv.toNat := bv_eq_ofNat128_of_toNat hLe rfl
    have hInit :
        initStateV2 (entryProgForBody progMutualParity 0) q =
          .ok (stateV2
            (frameV2 0 0 0 (initLocalsLoop bodyEvenUnsafe q.args 0 bodyEvenUnsafe.locals))
            q.callerMem
            (entryMemoryForArgsV2 q.callerMem
              ((bodyEvenUnsafe.locals.drop 1).take bodyEvenUnsafe.argumentCount) q.args)) :=
      BodyCtx.initStateV2_ok_frameV2_forArgs ⟨progMutualParity, 0, bodyEvenUnsafe⟩ rfl rfl hValid
    refine ⟨_, hInit, ?_⟩
    rw [hArgs, hBv]
    let m0 := entryMemoryForArgsV2 q.callerMem
      ((bodyEvenUnsafe.locals.drop 1).take bodyEvenUnsafe.argumentCount)
      [.scalar ⟨.i8, false, BitVec.ofNat 128 bv.toNat⟩]
    let ⟨sRet, hRun, hAtRet⟩ :=
      mutualParity_ranked_summaries bv.toNat 0 bodyEvenUnsafe
        [.scalar ⟨.i8, false, BitVec.ofNat 128 bv.toNat⟩] m0 none none q.callerMem rfl
        ⟨hLe, rfl⟩
    let ⟨_, _, _, _, hDone⟩ :=
      evalStepV2_root_return_of_atReturn hAtRet
        (fun _ b' retTy r _ hB hRetTy _ _ hQ => by
          injection hB with hBeq
          subst hBeq
          injection hRetTy with hT
          subst hT
          let ⟨hr, _⟩ := hQ
          subst hr
          exact ⟨rfl, rfl, rfl, rfl⟩)
    exact safeRunsToV2_safeRunsV2 hRun (safeRunsV2_done hDone True.intro)
  | succ d1 =>
    cases d1 with
    | zero =>
      injection hAt with hB
      subst hB
      refine bodyVerifiedWithCallSafetyV2_of_safeRunsV2 rfl rfl (fun q hValid hPre => ?_)
      let ⟨bv, hArgs, hLe⟩ := hPre rfl
      have hBv : bv = BitVec.ofNat 128 bv.toNat := bv_eq_ofNat128_of_toNat hLe rfl
      have hInit :
          initStateV2 (entryProgForBody progMutualParity 1) q =
            .ok (stateV2
              (frameV2 1 0 0 (initLocalsLoop bodyOddUnsafe q.args 0 bodyOddUnsafe.locals))
              q.callerMem
              (entryMemoryForArgsV2 q.callerMem
                ((bodyOddUnsafe.locals.drop 1).take bodyOddUnsafe.argumentCount) q.args)) :=
        BodyCtx.initStateV2_ok_frameV2_forArgs ⟨progMutualParity, 1, bodyOddUnsafe⟩ rfl rfl hValid
      refine ⟨_, hInit, ?_⟩
      rw [hArgs, hBv]
      let m0 := entryMemoryForArgsV2 q.callerMem
        ((bodyOddUnsafe.locals.drop 1).take bodyOddUnsafe.argumentCount)
        [.scalar ⟨.i8, false, BitVec.ofNat 128 bv.toNat⟩]
      let ⟨sRet, hRun, hAtRet⟩ :=
        mutualParity_ranked_summaries bv.toNat 1 bodyOddUnsafe
          [.scalar ⟨.i8, false, BitVec.ofNat 128 bv.toNat⟩] m0 none none q.callerMem rfl
          ⟨hLe, rfl⟩
      let ⟨_, _, _, _, hDone⟩ :=
        evalStepV2_root_return_of_atReturn hAtRet
          (fun _ b' retTy r _ hB hRetTy _ _ hQ => by
            injection hB with hBeq
            subst hBeq
            injection hRetTy with hT
            subst hT
            let ⟨hr, _⟩ := hQ
            subst hr
            exact ⟨rfl, rfl, rfl, rfl⟩)
      exact safeRunsToV2_safeRunsV2 hRun (safeRunsV2_done hDone True.intro)
    | succ _ => cases hAt

/-- End-to-end exact parity behavior & non-divergence theorem for
`is_even_unsafe(k)` on any `k ≤ 100`. -/
theorem canary_mutual_parity_behavior (k : Nat) (hk : k ≤ 100) :
    let q : Query := { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 k⟩] }
    let post : TerminalOut → Prop :=
      fun o => ∃ cmOut, o = .returned ⟨.bool (isEvenNat k), cmOut⟩
    WellFormedV2 progMutualParity q ∧
      SatisfiesPostV2 progMutualParity q post ∧
      ¬ DivergesV2 progMutualParity q ∧
      (∃ o, BehaviorV2 progMutualParity q o ∧ post o) ∧
      CallSiteSafetyV2 progMutualParity specsMutualParity.safety q := by
  intro q post
  have hValid : ValidEntryArgsV2 bodyEvenUnsafe q := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change (checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 k⟩) u8TyCs &&
      checkArgsMatchV2 [] []) = true
    rw [checkValV2_u8_ofNat_le_100 hk]
    rfl
  have hInit :
      initStateV2 progMutualParity q =
        .ok (stateV2
          (frameV2 0 0 0 (initLocalsLoop bodyEvenUnsafe q.args 0 bodyEvenUnsafe.locals))
          ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩)) :=
    BodyCtx.initStateV2_ok_frameV2 ⟨progMutualParity, 0, bodyEvenUnsafe⟩ rfl rfl hValid
  let ⟨sRet, hRun, hAtRet⟩ :=
    mutualParity_ranked_summaries k 0 bodyEvenUnsafe
      [.scalar ⟨.i8, false, BitVec.ofNat 128 k⟩] (entryMemoryWithCaller ⟨[]⟩)
      none none ⟨[]⟩ rfl ⟨hk, rfl⟩
  let ⟨_, r, _, hQ, hDone⟩ :=
    evalStepV2_root_return_of_atReturn hAtRet
      (fun _ b' retTy r' _ hB hRetTy _ _ hQr => by
        injection hB with hBeq
        subst hBeq
        injection hRetTy with hT
        subst hT
        let ⟨hr, _⟩ := hQr
        subst hr
        exact ⟨rfl, rfl, rfl, rfl⟩)
  have hSafeRun : SafeRunsV2 progMutualParity specsMutualParity.safety post
      (stateV2
        (frameV2 0 0 0 (initLocalsLoop bodyEvenUnsafe q.args 0 bodyEvenUnsafe.locals))
        ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩)) := by
    refine safeRunsToV2_safeRunsV2 hRun (safeRunsV2_done hDone ?_)
    let ⟨hr, _⟩ := hQ
    subst hr
    exact ⟨_, rfl⟩
  exact wellFormed_and_callSiteSafetyV2_of_safeRunsV2 hInit hSafeRun

end Anneal.MirWp.CallSafetyCanaries

end
