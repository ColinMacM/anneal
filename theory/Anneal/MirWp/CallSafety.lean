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
# Profile v2 Frame-Lift and `CallSiteSafetyV2` Modular Callee Summaries (`Anneal.MirWp.CallSafety`)

Zero-TCB (`theory/`) combinators for modular verification of Profile v2
intra-crate calls — including `unsafe fn` callees, multi-hop call chains, and
mutually recursive SCCs — against `Trusted.MirSemantics.WellFormedV2`,
`Trusted.MirSemantics.SatisfiesPostV2`, `Trusted.MirSemantics.CallSiteSafetyV2`,
and `Trusted.MirSemantics.BodyVerifiedWithCallSafetyV2`.

1. **Entry-program invariance:** `evalStepV2`, `ValidChoiceV2`,
   `evalStepV2Choice`, `StepV2`, `ReachesV2`, and `CallPushSafeV2` are
   invariant under `entryProgForBody p defId`, so a single callee summary
   proved over `p` applies directly to every `BodyVerifiedWithCallSafetyV2`
   entry proof.
2. **Step-level call-site safety (`CallPushSafeV2`) & `initLocalsLoop` bridge:**
   `CallPushSafeV2 p safetyFn s s'` matches
   `Trusted.MirSemantics.CallSiteSafetyV2` step-for-step, collapses trivially
   on non-pushing steps and safe callees, and
   reduces `extractImmediateArgs` over `initLocalsLoop` to the exact evaluated
   argument list `args` (`extractImmediateArgs_initLocalsLoop_drop1_take`).
3. **General multi-frame lifting (`appendFramesV2`,
   `evalStepV2_frame_lift_step`, `runsToV2_frame_lift`,
   `safeRunsToV2_frame_lift`):** any continuing
   `evalStepV2` step — including statements, non-call terminators, nested
   intra-crate calls (`.call`, `.callNe`, `.callVia`, `.vtableCall`,
   `.callIndirect`), nested `.return_`, and nested unwinds — lifts verbatim
   above an arbitrary ambient caller stack `extra : List FrameState` while
   preserving `CallPushSafeV2`.
4. **Total-correctness call-safe runs & modular callee summaries
   (`execSafeOutcomeStateV2`, `SafeRunsV2`, `SafeRunsToV2`,
   `CalleeAtReturnV2`, `SafeCallSummaryV2`):** prove a callee once in a single
   frame, frame-lift it into any caller at any call depth via
   `safeRunsToV2_call_of_summary` / `safeRunsV2_call_of_summary`, or promote
   it directly to `BodyVerifiedWithCallSafetyV2` via
   `bodyVerifiedWithCallSafetyV2_of_summary`.
5. **Step-indexed execution & mutual recursion (`SafeWithinV2`,
   `StepIndexedCallSummaryV2`, `stepIndexed_mutual_soundness`,
   `ranked_mutual_soundness`):** step-indexed induction over the small-step
   execution budget `n : Nat` (where each `.call` step strictly decrements
   `n + 1` to `n`) establishes `WellFormedV2`, `SatisfiesPostV2`, and
   `CallSiteSafetyV2` for arbitrary mutually recursive `unsafe fn` SCCs without
   requiring a termination measure, while `ranked_mutual_soundness` handles
   well-founded terminating mutual recursion with `¬ DivergesV2` and exact
   `BehaviorV2`.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## Part I: Entry-Program Invariance

`entryProgForBody p defId` changes only `p.entryDefId`, which none of the
Profile v2 step functions read. Lemmas about functions that never reach the
structurally recursive `propagateUnwindV2` hold by `rfl`. The elaborator's
smart unfolding refuses to unfold `propagateUnwindV2` at a caller stack that
is a variable, so the remaining proofs case-split down to every
`propagateUnwindV2` call and close it with the inductive
`propagateUnwindV2_entryProgForBody`.

These proofs unfold definitions only with `dsimp`, which adds no proof term,
and avoid `unfold` and `simp` there: realizing `propagateUnwindV2.eq_def` and
rewriting under match arms both go through `funext`, i.e. `Quot.sound` (see
`ALLOWED_QUOT_SOUND_ENTRIES` in `tests/audit/tests/kernel_physics.rs`).
Projections of `entryProgForBody p defId` are rewritten with `rw` before a
case split so that the split also abstracts them inside `Decidable`
instances.
-/

section EntryProgInvariance

/-- Reduces `if false = true then t else e` to `e` by `dsimp`. -/
private theorem ite_false_eq_true' {α : Sort u} (t e : α) :
    (if false = true then t else e) = e := rfl

/-- Reduces `if true = true then t else e` to `t` by `dsimp`. -/
private theorem ite_true_eq_true' {α : Sort u} (t e : α) :
    (if true = true then t else e) = t := rfl

/-- `activeFrameBody` ignores `p.entryDefId`. -/
private theorem activeFrameBody_entryProgForBody (p : Program) (defId : DefId)
    (frame : FrameState) :
    activeFrameBody (entryProgForBody p defId) frame = activeFrameBody p frame :=
  rfl

/-- `Program.panicStrategy` ignores `p.entryDefId`. -/
private theorem entryProgForBody_panicStrategy (p : Program) (defId : DefId) :
    (entryProgForBody p defId).panicStrategy = p.panicStrategy :=
  rfl

/-- `Program.hasLocalPanicHandler` ignores `p.entryDefId`. -/
private theorem entryProgForBody_hasLocalPanicHandler (p : Program)
    (defId : DefId) :
    (entryProgForBody p defId).hasLocalPanicHandler = p.hasLocalPanicHandler :=
  rfl

/-- `Program.overflowChecks` ignores `p.entryDefId`. -/
private theorem entryProgForBody_overflowChecks (p : Program) (defId : DefId) :
    (entryProgForBody p defId).overflowChecks = p.overflowChecks :=
  rfl

/-- `propagateUnwindV2` ignores `p.entryDefId`. -/
theorem propagateUnwindV2_entryProgForBody (p : Program) (defId : DefId)
    (cm : CallerMemory) :
    ∀ (callers : List FrameState) (mem : MemoryState),
      propagateUnwindV2 (entryProgForBody p defId) mem cm callers =
        propagateUnwindV2 p mem cm callers := by
  intro callers
  induction callers with
  | nil => intro _; rfl
  | cons caller rest ih =>
    intro mem
    dsimp only [propagateUnwindV2]
    rw [activeFrameBody_entryProgForBody]
    cases activeFrameBody p caller with
    | none => rfl
    | some callerBody =>
      dsimp only
      cases Trusted.MirSemantics.getElem? callerBody.basicBlocks caller.blockIdx with
      | none => rfl
      | some callerBb =>
        dsimp only
        cases (!Nat.beq caller.stmtIdx callerBb.statements.length) with
        | true => rfl
        | false =>
          dsimp only [ite_false_eq_true']
          cases callerUnwindInfoV2 callerBb.terminator with
          | none => rfl
          | some info =>
            cases info with
            | mk uw bc =>
              cases bc with
              | none =>
                dsimp only
                cases uw with
                | continue_ =>
                  dsimp only
                  cases deallocateFrameLocalsV2 mem caller.locals with
                  | error _ => rfl
                  | ok mem2 => exact ih mem2
                | _ => rfl
              | some dp =>
                cases dp with
                | mk dst pt =>
                  dsimp only
                  cases cleanupBoxCloneOnUnwindV2 caller mem dst pt with
                  | error _ => rfl
                  | ok r =>
                    cases r with
                    | mk locals1 mem1 =>
                      dsimp only
                      cases uw with
                      | continue_ =>
                        dsimp only
                        cases deallocateFrameLocalsV2 mem1 locals1 with
                        | error _ => rfl
                        | ok mem2 => exact ih mem2
                      | _ => rfl

/-- `evalUnwindPanicV2` ignores `p.entryDefId`. -/
theorem evalUnwindPanicV2_entryProgForBody (p : Program) (defId : DefId)
    (body : Body) (frame : FrameState) (callers : List FrameState)
    (mem : MemoryState) (cm : CallerMemory) (unwind : UnwindAction) :
    evalUnwindPanicV2 (entryProgForBody p defId) body frame callers mem cm
        unwind =
      evalUnwindPanicV2 p body frame callers mem cm unwind := by
  dsimp only [evalUnwindPanicV2]
  rw [entryProgForBody_panicStrategy, entryProgForBody_hasLocalPanicHandler]
  cases p.hasLocalPanicHandler with
  | true => rfl
  | false =>
    dsimp only [ite_false_eq_true']
    cases p.panicStrategy with
    | abort => cases unwind <;> rfl
    | unwind =>
      cases unwind with
      | continue_ =>
        dsimp only
        cases deallocateFrameLocalsV2 mem frame.locals with
        | error _ => rfl
        | ok mem1 => exact propagateUnwindV2_entryProgForBody p defId cm callers mem1
      | _ => rfl

/-- `evalUnwindResumeV2` ignores `p.entryDefId`. -/
theorem evalUnwindResumeV2_entryProgForBody (p : Program) (defId : DefId)
    (bb : BasicBlock) (frame : FrameState) (callers : List FrameState)
    (mem : MemoryState) (cm : CallerMemory) :
    evalUnwindResumeV2 (entryProgForBody p defId) bb frame callers mem cm =
      evalUnwindResumeV2 p bb frame callers mem cm := by
  dsimp only [evalUnwindResumeV2]
  rw [entryProgForBody_panicStrategy, entryProgForBody_hasLocalPanicHandler]
  cases (!bb.cleanup || p.hasLocalPanicHandler) with
  | true => rfl
  | false =>
    dsimp only [ite_false_eq_true']
    cases p.panicStrategy with
    | abort => rfl
    | unwind =>
      dsimp only
      cases deallocateFrameLocalsV2 mem frame.locals with
      | error _ => rfl
      | ok mem1 => exact propagateUnwindV2_entryProgForBody p defId cm callers mem1

/-- A `CoreCallOutcome` dispatch whose panic arm unwinds through
`evalUnwindPanicV2` ignores `p.entryDefId`. -/
private theorem coreOutcomeUnwind_entryProgForBody (p : Program) (defId : DefId)
    (body : Body) (frame : FrameState) (callers : List FrameState)
    (mem : MemoryState) (cm : CallerMemory) (unwind : UnwindAction)
    (o : CoreCallOutcome)
    (kOk : Val → MemoryState → StepResult State TerminalOut) :
    (match o with
      | .fault k => StepResult.fault k
      | .panicked =>
        evalUnwindPanicV2 (entryProgForBody p defId) body frame callers mem cm
          unwind
      | .ok resVal mem2 => kOk resVal mem2) =
      (match o with
        | .fault k => StepResult.fault k
        | .panicked => evalUnwindPanicV2 p body frame callers mem cm unwind
        | .ok resVal mem2 => kOk resVal mem2) := by
  cases o with
  | ok _ _ => rfl
  | panicked =>
    exact evalUnwindPanicV2_entryProgForBody p defId body frame callers mem cm
      unwind
  | fault _ => rfl

/-- `evalUnwindableTermWithCallersV2` ignores `p.entryDefId`. -/
theorem evalUnwindableTermWithCallersV2_entryProgForBody (p : Program)
    (defId : DefId) (body : Body) (bb : BasicBlock) (frame : FrameState)
    (callers : List FrameState) (mem : MemoryState) (cm : CallerMemory) :
    evalUnwindableTermWithCallersV2 (entryProgForBody p defId) body bb frame
        callers mem cm =
      evalUnwindableTermWithCallersV2 p body bb frame callers mem cm := by
  dsimp only [evalUnwindableTermWithCallersV2]
  rw [entryProgForBody_panicStrategy, entryProgForBody_hasLocalPanicHandler,
    entryProgForBody_overflowChecks]
  cases p.panicStrategy with
  | abort => rfl
  | unwind =>
    dsimp only
    cases bb.terminator with
    | assert cond expected msg target unwind =>
      dsimp only
      cases evalPrimitiveOperandV2 body.locals frame.locals mem cond with
      | error _ => rfl
      | ok r =>
        cases r with
        | mk condVal r2 =>
          cases r2 with
          | mk locals1 mem1 =>
            dsimp only
            cases condVal with
            | bool b =>
              dsimp only
              cases (b == expected) with
              | true => rfl
              | false =>
                dsimp only [ite_false_eq_true']
                cases assertMsgMayPanicV2 msg p.overflowChecks with
                | false => rfl
                | true =>
                  exact evalUnwindPanicV2_entryProgForBody p defId body _ callers
                    mem1 cm unwind
            | _ => rfl
    | coreCall op args dst target? unwind =>
      cases target? with
      | none =>
        cases op with
        | panicAbort =>
          dsimp only
          cases (!dst.projection.isEmpty) with
          | true => rfl
          | false =>
            dsimp only [ite_false_eq_true']
            cases Trusted.MirSemantics.getElem? body.locals dst.localId with
            | none => rfl
            | some ty =>
              cases ty with
              | never =>
                cases Trusted.MirSemantics.getElem? frame.locals dst.localId with
                | none => rfl
                | some slot =>
                  cases slot with
                  | immediate _ | indirect _ =>
                    dsimp only
                    cases evalArgOperandsV2 body.locals frame.locals mem args with
                    | error _ => rfl
                    | ok r =>
                      cases r with
                      | mk typedArgs r2 =>
                        cases r2 with
                        | mk locals1 mem1 =>
                          dsimp only
                          cases validatePanicAbortArgs mem1 typedArgs with
                          | error _ => rfl
                          | ok u =>
                            cases u
                            exact evalUnwindPanicV2_entryProgForBody p defId body _
                              callers mem1 cm unwind
                  | _ => rfl
              | _ => rfl
        | _ => rfl
      | some target =>
        dsimp only
        cases (!dst.projection.isEmpty ||
            !coreCallOperandsAdmittedV2 frame.locals op args dst) with
        | true => rfl
        | false =>
          dsimp only [ite_false_eq_true']
          cases Trusted.MirSemantics.getElem? body.locals dst.localId with
          | none => rfl
          | some dstTy =>
            dsimp only
            cases evalArgOperandsV2 body.locals frame.locals mem args with
            | error _ => rfl
            | ok r =>
              cases r with
              | mk typedArgs r2 =>
                cases r2 with
                | mk locals1 mem1 =>
                  dsimp only
                  cases Trusted.MirSemantics.getElem? locals1 dst.localId with
                  | none => rfl
                  | some slot =>
                    cases slot with
                    | dead => rfl
                    | _ =>
                      exact coreOutcomeUnwind_entryProgForBody p defId body _
                        callers mem1 cm unwind _ _
    | _ => rfl

/-- `evalStepV2` ignores `p.entryDefId`. -/
theorem evalStepV2_entryProgForBody (p : Program) (defId : DefId) (s : State) :
    evalStepV2 (entryProgForBody p defId) s = evalStepV2 p s := by
  cases s with
  | mk frames callerMem mem =>
    cases frames with
    | nil => rfl
    | cons frame callers =>
      dsimp only [evalStepV2]
      rw [activeFrameBody_entryProgForBody, entryProgForBody_panicStrategy,
        entryProgForBody_hasLocalPanicHandler, entryProgForBody_overflowChecks]
      cases activeFrameBody p frame with
      | none => rfl
      | some body =>
        dsimp only
        cases Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
        | none => rfl
        | some bb =>
          dsimp only
          cases Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx with
          | some _ => rfl
          | none =>
            dsimp only
            cases Nat.beq frame.stmtIdx bb.statements.length with
            | false => rfl
            | true =>
              dsimp only [ite_true_eq_true']
              cases bb.terminator with
              | unwindResume =>
                cases callers with
                | nil => rfl
                | cons c rest =>
                  exact evalUnwindResumeV2_entryProgForBody p defId bb frame
                    (c :: rest) mem callerMem
              | assert cond expected msg target unwind =>
                cases callers with
                | nil => rfl
                | cons c rest =>
                  dsimp only
                  cases p.panicStrategy with
                  | abort => cases unwind <;> rfl
                  | unwind =>
                    cases unwind with
                    | continue_ =>
                      exact evalUnwindableTermWithCallersV2_entryProgForBody p
                        defId body bb frame (c :: rest) mem callerMem
                    | _ => rfl
              | coreCall op args dst target unwind =>
                cases callers with
                | nil => rfl
                | cons c rest =>
                  dsimp only
                  cases p.panicStrategy with
                  | abort => cases unwind <;> rfl
                  | unwind =>
                    cases unwind with
                    | continue_ =>
                      exact evalUnwindableTermWithCallersV2_entryProgForBody p
                        defId body bb frame (c :: rest) mem callerMem
                    | _ => rfl
              | _ => rfl

/-- `isFmtWriteStrStepV2` ignores `p.entryDefId`. -/
theorem isFmtWriteStrStepV2_entryProgForBody (p : Program) (defId : DefId)
    (s : State) :
    isFmtWriteStrStepV2 (entryProgForBody p defId) s =
      isFmtWriteStrStepV2 p s :=
  rfl

/-- `ValidChoiceV2` ignores `p.entryDefId`. -/
theorem validChoiceV2_entryProgForBody_iff (p : Program) (defId : DefId)
    (s : State) (c : Choice) :
    ValidChoiceV2 (entryProgForBody p defId) s c ↔ ValidChoiceV2 p s c :=
  Iff.rfl

/-- `evalFmtWriteStrStepV2` ignores `p.entryDefId`. -/
theorem evalFmtWriteStrStepV2_entryProgForBody (p : Program) (defId : DefId)
    (body : Body) (frame : FrameState) (callers : List FrameState)
    (mem : MemoryState) (cm : CallerMemory) (args : List Operand) (dst : Place)
    (target : BasicBlockId) (unwind : UnwindAction) (c : Choice) :
    evalFmtWriteStrStepV2 (entryProgForBody p defId) body frame callers mem cm
        args dst target unwind c =
      evalFmtWriteStrStepV2 p body frame callers mem cm args dst target unwind
        c := by
  dsimp only [evalFmtWriteStrStepV2]
  cases (!dst.projection.isEmpty ||
      !coreCallOperandsAdmittedV2 frame.locals .fmtWriteStr args dst) with
  | true => rfl
  | false =>
    dsimp only [ite_false_eq_true']
    cases Trusted.MirSemantics.getElem? body.locals dst.localId with
    | none => rfl
    | some dstTy =>
      dsimp only
      cases evalArgOperandsV2 body.locals frame.locals mem args with
      | error _ => rfl
      | ok r =>
        cases r with
        | mk typedArgs r2 =>
          cases r2 with
          | mk locals1 mem1 =>
            dsimp only
            cases Trusted.MirSemantics.getElem? locals1 dst.localId with
            | none => rfl
            | some slot =>
              cases slot with
              | dead => rfl
              | _ =>
                exact coreOutcomeUnwind_entryProgForBody p defId body _ callers
                  mem1 cm unwind _ _

/-- `evalStepV2Choice` ignores `p.entryDefId`. -/
theorem evalStepV2Choice_entryProgForBody (p : Program) (defId : DefId)
    (c : Choice) (s : State) :
    evalStepV2Choice (entryProgForBody p defId) c s =
      evalStepV2Choice p c s := by
  dsimp only [evalStepV2Choice]
  rw [evalStepV2_entryProgForBody]
  cases evalStepV2 p s with
  | step _ => rfl
  | done _ => rfl
  | fault k =>
    cases k with
    | unsupported =>
      cases s with
      | mk frames callerMem mem =>
        cases frames with
        | nil => rfl
        | cons frame callers =>
          dsimp only
          rw [activeFrameBody_entryProgForBody]
          cases activeFrameBody p frame with
          | none => rfl
          | some body =>
            dsimp only
            cases Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
            | none => rfl
            | some bb =>
              dsimp only
              cases Nat.beq frame.stmtIdx bb.statements.length with
              | false => rfl
              | true =>
                dsimp only [ite_true_eq_true']
                cases fmtWriteStrTerm? bb.terminator with
                | none => rfl
                | some t =>
                  cases t with
                  | mk args t2 =>
                    cases t2 with
                    | mk dst t3 =>
                      cases t3 with
                      | mk target unwind =>
                        exact evalFmtWriteStrStepV2_entryProgForBody p defId body
                          frame callers mem callerMem args dst target unwind c
    | _ => rfl

/-- `StepV2` ignores `p.entryDefId`. -/
theorem stepV2_entryProgForBody_iff (p : Program) (defId : DefId)
    (s : State) (res : StepResult State TerminalOut) :
    StepV2 (entryProgForBody p defId) s res ↔ StepV2 p s res := by
  constructor
  · intro h
    let ⟨c, hValid, hEval⟩ := h
    exact ⟨c, hValid,
      Eq.trans (evalStepV2Choice_entryProgForBody p defId c s).symm hEval⟩
  · intro h
    let ⟨c, hValid, hEval⟩ := h
    exact ⟨c, hValid, Eq.trans (evalStepV2Choice_entryProgForBody p defId c s) hEval⟩

end EntryProgInvariance

/-- `ReachesV2` ignores `p.entryDefId`. -/
theorem reachesV2_entryProgForBody_iff (p : Program) (defId : DefId)
    {s₁ s₂ : State} :
    ReachesV2 (entryProgForBody p defId) s₁ s₂ ↔ ReachesV2 p s₁ s₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hStep ih =>
      exact .tail ih ((stepV2_entryProgForBody_iff p defId _ _).mp hStep)
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hStep ih =>
      exact .tail ih ((stepV2_entryProgForBody_iff p defId _ _).mpr hStep)

/-! ## Part II: Step-Level Call-Site Safety (`CallPushSafeV2`) -/

/-- Single-step call-site safety condition matching
`Trusted.MirSemantics.CallSiteSafetyV2`: if stepping `s → s'` increases the
frame stack depth and pushes a frame for an `isUnsafe = true` body
`calleeBody`, then extracting the immediate parameter slots yields
`some argVals` satisfying
`safetyFn calleeBody.identity { args := argVals, callerMem := ⟨s'.mem.allocations⟩ }`.
-/
@[expose] def CallPushSafeV2 (p : Program)
    (safetyFn : String → Query → Prop) (s s' : State) : Prop :=
  Nat.blt s.frames.length s'.frames.length = true →
  ∀ calleeFrame rest,
    s'.frames = calleeFrame :: rest →
    ∀ calleeBody,
      Trusted.MirSemantics.getElem? p.bodies calleeFrame.defId = some calleeBody →
      calleeBody.isUnsafe = true →
      match extractImmediateArgs
          ((calleeFrame.locals.drop 1).take calleeBody.argumentCount) with
      | some argVals =>
        safetyFn calleeBody.identity
          { args := argVals, callerMem := ⟨s'.mem.allocations⟩ }
      | none => False

/-- `CallPushSafeV2` ignores `p.entryDefId`. -/
theorem callPushSafeV2_entryProgForBody_iff (p : Program) (defId : DefId)
    (safetyFn : String → Query → Prop) (s s' : State) :
    CallPushSafeV2 (entryProgForBody p defId) safetyFn s s' ↔
      CallPushSafeV2 p safetyFn s s' :=
  Iff.rfl

/-- Covariant weakening of `CallPushSafeV2` in `safetyFn`. -/
theorem callPushSafeV2_mono {p : Program}
    {safetyFn₁ safetyFn₂ : String → Query → Prop}
    (hImp : ∀ id q, safetyFn₁ id q → safetyFn₂ id q)
    {s s' : State} (h : CallPushSafeV2 p safetyFn₁ s s') :
    CallPushSafeV2 p safetyFn₂ s s' := by
  intro hLt cf rest hFr cb hBody hUnsafe
  have h1 := h hLt cf rest hFr cb hBody hUnsafe
  revert h1
  cases extractImmediateArgs ((cf.locals.drop 1).take cb.argumentCount) with
  | none => intro hF; exact hF
  | some argVals => intro hS; exact hImp cb.identity _ hS

private theorem nat_lt_of_blt_true : ∀ {a b : Nat}, Nat.blt a b = true → a < b
  | 0, 0, h => by cases h
  | 0, _ + 1, _ => Nat.succ_pos _
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => Nat.succ_lt_succ (nat_lt_of_blt_true h)

private theorem nat_ble_true_of_le : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h =>
    nat_ble_true_of_le (a := a) (b := b) (Nat.le_of_succ_le_succ h)

private theorem nat_blt_add_right (a b c : Nat) :
    Nat.blt (a + c) (b + c) = Nat.blt a b := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change Nat.blt ((a + k) + 1) ((b + k) + 1) = Nat.blt a b
    exact ih

private theorem nat_not_lt_of_ge : ∀ {a b : Nat}, b ≤ a → ¬ a < b
  | _, 0, _, hLt => Nat.not_lt_zero _ hLt
  | 0, _ + 1, hGe, _ => Nat.not_succ_le_zero _ hGe
  | _ + 1, _ + 1, hGe, hLt =>
    nat_not_lt_of_ge (Nat.le_of_succ_le_succ hGe) (Nat.lt_of_succ_lt_succ hLt)

private theorem nat_eq_zero_of_le_zero : ∀ {n : Nat}, n ≤ 0 → n = 0
  | 0, _ => rfl
  | _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)

private theorem nat_lt_or_ge : ∀ (a b : Nat), a < b ∨ b ≤ a
  | 0, 0 => Or.inr (Nat.le_refl 0)
  | 0, b + 1 => Or.inl (Nat.succ_pos b)
  | a + 1, 0 => Or.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
    match nat_lt_or_ge a b with
    | Or.inl hLt => Or.inl (Nat.succ_lt_succ hLt)
    | Or.inr hGe => Or.inr (Nat.succ_le_succ hGe)

private theorem nat_le_antisymm : ∀ {a b : Nat}, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, 0, h, _ => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, h1, h2 =>
    congrArg Nat.succ
      (nat_le_antisymm (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

private theorem list_length_take_of_le {α : Type} :
    ∀ {xs : List α} {n : Nat}, n ≤ xs.length → (xs.take n).length = n
  | _, 0, _ => rfl
  | [], _ + 1, hLe => False.elim (Nat.not_succ_le_zero _ hLe)
  | _ :: _, _ + 1, hLe =>
    congrArg Nat.succ (list_length_take_of_le (Nat.le_of_succ_le_succ hLe))

private theorem list_length_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => by change ys.length = 0 + ys.length; rw [Nat.zero_add]
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [list_length_append xs ys, Nat.add_right_comm]

private theorem list_append_nil {α : Type} : ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (list_append_nil xs)

private theorem list_append_assoc {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (List.cons x) (list_append_assoc xs ys zs)

/-- Any step that does not grow the call stack satisfies `CallPushSafeV2`
vacuously (covering all statements, non-call terminators, returns, and
unwinds). -/
theorem callPushSafeV2_of_le_len {p : Program}
    {safetyFn : String → Query → Prop} {s s' : State}
    (hLe : s'.frames.length ≤ s.frames.length) :
    CallPushSafeV2 p safetyFn s s' := by
  intro hLt
  exact False.elim (nat_not_lt_of_ge hLe (nat_lt_of_blt_true hLt))

/-- Any step that preserves the call stack depth satisfies `CallPushSafeV2`. -/
theorem callPushSafeV2_of_eq_len {p : Program}
    {safetyFn : String → Query → Prop} {s s' : State}
    (hEq : s'.frames.length = s.frames.length) :
    CallPushSafeV2 p safetyFn s s' :=
  callPushSafeV2_of_le_len (by rw [hEq]; exact Nat.le_refl _)

/-- Pushing a frame for a safe callee (`calleeBody.isUnsafe = false`) satisfies
`CallPushSafeV2` vacuously. -/
theorem callPushSafeV2_of_safe_callee {p : Program}
    {safetyFn : String → Query → Prop} {s s' : State}
    {calleeFrame : FrameState} {rest : List FrameState} {calleeBody : Body}
    (hFrames : s'.frames = calleeFrame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies calleeFrame.defId =
      some calleeBody)
    (hSafe : calleeBody.isUnsafe = false) :
    CallPushSafeV2 p safetyFn s s' := by
  intro _ cf' rest' hFr cb hB hUnsafe
  rw [hFrames] at hFr
  injection hFr with hCf _
  subst hCf
  rw [hBody] at hB
  injection hB with hCb
  subst hCb
  rw [hSafe] at hUnsafe
  cases hUnsafe

private theorem extractImmediateArgs_initLocalsLoop_aux
    (body : Body) (args : List Val) :
    ∀ (rem : List Val) (n : Nat) (tys : List MirTy),
      n + rem.length = body.argumentCount →
      rem.length ≤ tys.length →
      (∀ j, j < rem.length →
        Trusted.MirSemantics.getElem? args (n + j) =
          Trusted.MirSemantics.getElem? rem j) →
      extractImmediateArgs
        ((initLocalsLoop body args (n + 1) tys).take rem.length) = some rem
  | [], _, _, _, _, _ => by
    change extractImmediateArgs [] = some []
    rfl
  | v :: vs, n, [], _, hTys, _ =>
    False.elim (Nat.not_succ_le_zero vs.length hTys)
  | v :: vs, n, ty :: restTys, hCount, hTys, hGet => by
    have hBle : Nat.ble (n + 1) body.argumentCount = true := by
      apply nat_ble_true_of_le
      rw [← hCount]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le vs.length)) n
    have hAt0 : Trusted.MirSemantics.getElem? args n = some v := by
      have h0 := hGet 0 (Nat.succ_pos vs.length)
      exact h0
    have hHead :
        initLocalsLoop body args (n + 1) (ty :: restTys) =
          .immediate (some v) :: initLocalsLoop body args (n + 2) restTys := by
      rw [initLocalsLoop.eq_2]
      rw [ite_bool_false (b := Nat.beq (n + 1) 0) rfl, ite_bool_true hBle,
        show (n + 1) - 1 = n from rfl, hAt0]
    rw [hHead]
    change extractImmediateArgs
      (.immediate (some v) ::
        (initLocalsLoop body args (n + 2) restTys).take vs.length) =
      some (v :: vs)
    have hCount' : (n + 1) + vs.length = body.argumentCount := by
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact hCount
    have hTys' : vs.length ≤ restTys.length := Nat.le_of_succ_le_succ hTys
    have hGet' : ∀ j, j < vs.length →
        Trusted.MirSemantics.getElem? args ((n + 1) + j) =
          Trusted.MirSemantics.getElem? vs j := by
      intro j hj
      have hStep := hGet (j + 1) (Nat.succ_lt_succ hj)
      have hIdxEq : n + (j + 1) = (n + 1) + j := by
        rw [← Nat.add_assoc, Nat.add_right_comm]
      rw [hIdxEq] at hStep
      exact hStep
    have hIh := extractImmediateArgs_initLocalsLoop_aux body args vs (n + 1)
      restTys hCount' hTys' hGet'
    change (match extractImmediateArgs
        ((initLocalsLoop body args (n + 2) restTys).take vs.length) with
      | some ws => some (v :: ws)
      | none => none) = some (v :: vs)
    rw [hIh]

/-- Extracting immediate parameter slots (`locals[1..=argumentCount]`) from a
freshly initialized callee frame built with `initLocalsLoop` recovers the exact
argument list `args`. -/
theorem extractImmediateArgs_initLocalsLoop_drop1_take
    {body : Body} {args : List Val}
    (hLen : args.length = body.argumentCount)
    (hBound : body.argumentCount < body.locals.length) :
    extractImmediateArgs
      (((initLocalsLoop body args 0 body.locals).drop 1).take
        body.argumentCount) = some args := by
  cases hLocs : body.locals with
  | nil =>
    rw [hLocs] at hBound
    exact False.elim (Nat.not_lt_zero _ hBound)
  | cons retTy restTys =>
    rw [hLocs] at hBound
    have hLe : args.length ≤ restTys.length := by
      rw [hLen]
      exact Nat.le_of_lt_succ hBound
    have hDrop :
        (initLocalsLoop body args 0 (retTy :: restTys)).drop 1 =
          initLocalsLoop body args 1 restTys := rfl
    rw [hDrop, ← hLen]
    exact extractImmediateArgs_initLocalsLoop_aux body args args 0 restTys
      (by rw [Nat.zero_add]; exact hLen) hLe
      (fun j _ => by rw [Nat.zero_add])

/-- Discharge `CallPushSafeV2` for a call pushing a freshly initialized frame
whose locals are built by `initLocalsLoop`. Works uniformly for both safe and
`unsafe fn` callees. -/
theorem callPushSafeV2_of_initLocals {p : Program}
    {safetyFn : String → Query → Prop} {s s' : State}
    {calleeFrame : FrameState} {rest : List FrameState} {calleeBody : Body}
    {args : List Val}
    (hFrames : s'.frames = calleeFrame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies calleeFrame.defId =
      some calleeBody)
    (hLocals : calleeFrame.locals =
      initLocalsLoop calleeBody args 0 calleeBody.locals)
    (hArgLen : args.length = calleeBody.argumentCount)
    (hBound : calleeBody.argumentCount < calleeBody.locals.length)
    (hSafety : calleeBody.isUnsafe = true →
      safetyFn calleeBody.identity
        { args := args, callerMem := ⟨s'.mem.allocations⟩ }) :
    CallPushSafeV2 p safetyFn s s' := by
  intro _ cf' rest' hFr cb hB hUnsafe
  rw [hFrames] at hFr
  injection hFr with hCf _
  subst hCf
  rw [hBody] at hB
  injection hB with hCb
  subst hCb
  rw [hLocals, extractImmediateArgs_initLocalsLoop_drop1_take hArgLen hBound]
  exact hSafety hUnsafe

/-- Extract `args.length = paramTys.length` from `checkArgsMatchV2`. -/
theorem length_eq_of_checkArgsMatchV2 :
    ∀ {args : List Val} {paramTys : List MirTy},
      checkArgsMatchV2 args paramTys = true → args.length = paramTys.length
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | v :: vs, t :: ts, h => by
    unfold checkArgsMatchV2 at h
    cases hV : checkValV2 v t with
    | false => rw [hV] at h; cases h
    | true =>
      rw [hV] at h
      exact congrArg Nat.succ (length_eq_of_checkArgsMatchV2 h)

/-- `((locals.drop 1).take argumentCount).length = argumentCount` whenever
`argumentCount < locals.length`. -/
theorem length_paramTys_of_lt {locals : List MirTy} {n : Nat}
    (hLt : n < locals.length) :
    ((locals.drop 1).take n).length = n := by
  cases locals with
  | nil => exact False.elim (Nat.not_lt_zero _ hLt)
  | cons _ rest =>
    change (rest.take n).length = n
    exact list_length_take_of_le (Nat.le_of_lt_succ hLt)

/-- Extract `calleeBody.argumentCount < calleeBody.locals.length` from
`bodyCallAdmittedV2 calleeBody = true`. -/
theorem argCount_lt_locals_of_bodyCallAdmittedV2 {calleeBody : Body}
    (hAdm : bodyCallAdmittedV2 calleeBody = true) :
    calleeBody.argumentCount < calleeBody.locals.length := by
  unfold bodyCallAdmittedV2 at hAdm
  cases h1 : !calleeBody.isExternal with
  | false => rw [h1] at hAdm; cases hAdm
  | true =>
    rw [h1] at hAdm
    cases h2 : abiAdmittedV2 calleeBody.abi with
    | false => rw [h2] at hAdm; cases hAdm
    | true =>
      rw [h2] at hAdm
      cases h3 : !calleeBody.basicBlocks.isEmpty with
      | false => rw [h3] at hAdm; cases hAdm
      | true =>
        rw [h3] at hAdm
        cases h4 : Nat.blt calleeBody.argumentCount calleeBody.locals.length with
        | false => rw [h4] at hAdm; cases hAdm
        | true => exact nat_lt_of_blt_true h4

/-- Append an ambient caller stack `extra` below the frames of `s`. -/
@[expose] def appendFramesV2 (extra : List FrameState) (s : State) : State :=
  { s with frames := s.frames ++ extra }

/-- `appendFramesV2` preserves `CallPushSafeV2` whenever the pre-step stack is
non-empty (which holds for every valid `evalStepV2` transition). -/
theorem callPushSafeV2_append_frames {p : Program}
    {safetyFn : String → Query → Prop} {s s' : State}
    {extra : List FrameState}
    (hNonEmpty : s.frames ≠ [])
    (hSafe : CallPushSafeV2 p safetyFn s s') :
    CallPushSafeV2 p safetyFn (appendFramesV2 extra s)
      (appendFramesV2 extra s') := by
  intro hLt cf rest hFr cb hBody hUnsafe
  have hLtOrig : Nat.blt s.frames.length s'.frames.length = true := by
    change Nat.blt (s.frames ++ extra).length (s'.frames ++ extra).length = true at hLt
    rw [list_length_append, list_length_append, nat_blt_add_right] at hLt
    exact hLt
  cases hS' : s'.frames with
  | nil =>
    rw [hS'] at hLtOrig
    cases hS : s.frames with
    | nil => exact False.elim (hNonEmpty hS)
    | cons _ _ =>
      rw [hS] at hLtOrig
      cases hLtOrig
  | cons f' fs' =>
    change s'.frames ++ extra = cf :: rest at hFr
    rw [hS'] at hFr
    change f' :: (fs' ++ extra) = cf :: rest at hFr
    injection hFr with hHead _
    subst hHead
    exact hSafe hLtOrig f' fs' hS' cb hBody hUnsafe

/-- Single-step `.call` transition in Profile v2, pushing a freshly initialized
callee frame above `{ caller with locals := locals1 } :: rest`. -/
theorem evalStepV2_call_push {p : Program} {caller : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {mem mem1 : MemoryState}
    {body calleeBody : Body} {bb : BasicBlock} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId}
    {unwind : UnwindAction} {dstTy retTy : MirTy}
    {typedArgs : List (MirTy × Val)} {locals1 : List LocalSlot}
    {dslot : LocalSlot}
    (hBody : activeFrameBody p caller = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks caller.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements caller.stmtIdx = none)
    (hEnd : Nat.beq caller.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .call callee args dst (some t) unwind)
    (hUnwind : callUnwindAllowedV2 p.panicStrategy unwind = true)
    (hDisj : moveDefinitelyDisjoint args dst = true)
    (hNoInPlace : callInPlaceArgsV2 caller.locals args = false)
    (hDstImm : localIsIndirectV2 caller.locals dst.localId = false)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRetTy : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hRetEq : MirTy.beq retTy dstTy = true)
    (hArgs : evalArgOperandsV2 body.locals caller.locals mem args =
      .ok (typedArgs, locals1, mem1))
    (hDstSlot : Trusted.MirSemantics.getElem? locals1 dst.localId = some dslot)
    (hDstLive : dslot ≠ .dead)
    (hTyped : typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 (argValues typedArgs)
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs : refsValidInMemList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      (argValues typedArgs) = true)
    (hSpans : spansPairwiseDisjoint (valueAccessSpansList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      (argValues typedArgs)) = true)
    (hNoDyn : tyListHasDynV2
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalStepV2 p (stackStateV2 (caller :: rest) cm mem) =
      .step (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody (argValues typedArgs) 0 calleeBody.locals)
          (some dst) (some t) :: { caller with locals := locals1 } :: rest)
        cm mem1) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd, hTerm]
  unfold evalCallV2
  dsimp only
  rw [hUnwind]
  dsimp only
  rw [ite_bool_false (b := !moveDefinitelyDisjoint args dst)
    (by rw [hDisj]; rfl),
    ite_bool_false (b := callInPlaceArgsV2 caller.locals args) hNoInPlace,
    ite_bool_false (b := localIsIndirectV2 caller.locals dst.localId) hDstImm,
    hDstTy, hCallee]
  dsimp only
  rw [ite_bool_false (b := !bodyCallAdmittedWithProgramV2 p calleeBody)
    (by unfold bodyCallAdmittedWithProgramV2; rw [hAdm, hVt]; rfl), hRetTy]
  dsimp only
  rw [ite_bool_false (b := !MirTy.beq retTy dstTy) (by rw [hRetEq]; rfl), hArgs]
  dsimp only
  rw [hDstSlot]
  revert hDstLive
  cases dslot with
  | dead => intro hD; exact False.elim (hD rfl)
  | _ =>
    intro _
    dsimp only
    rw [ite_bool_false (b := (!typedArgsMatchV2 typedArgs
        ((calleeBody.locals.drop 1).take calleeBody.argumentCount) ||
        !checkArgsMatchV2 (argValues typedArgs)
        ((calleeBody.locals.drop 1).take calleeBody.argumentCount)))
        (by rw [hTyped, hChk]; rfl),
      ite_bool_false
        (b := (!(if !tyListHasDynV2
              ((calleeBody.locals.drop 1).take calleeBody.argumentCount) then
            refsValidInMemList mem1
              ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
              (argValues typedArgs)
          else
            refsValidInMemListWithVTables p.vtables mem1
              ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
              (argValues typedArgs)) ||
          !spansPairwiseDisjoint
            (if !tyListHasDynV2
                ((calleeBody.locals.drop 1).take calleeBody.argumentCount) then
              valueAccessSpansList mem1
                ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
                (argValues typedArgs)
            else
              valueAccessSpansListWithVTables p.vtables mem1
                ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
                (argValues typedArgs))))
        (by
          rw [hNoDyn, ite_bool_true (rfl : (!false) = true),
            ite_bool_true (rfl : (!false) = true), hRefs, hSpans]; rfl)]
    rfl

/-! ## Part III: General Multi-Frame Lifting (`evalStepV2_frame_lift_step`) -/

private theorem attachCallers_append_step (cs₁ cs₂ : List FrameState)
    (res : StepResult State TerminalOut) {s' : State}
    (h : attachCallers cs₁ res = .step s') :
    attachCallers (cs₁ ++ cs₂) res = .step (appendFramesV2 cs₂ s') := by
  cases cs₁ with
  | nil =>
    dsimp only [attachCallers] at h
    rw [h]
    cases cs₂ with
    | nil =>
      change StepResult.step s' = StepResult.step { s' with frames := s'.frames ++ [] }
      rw [list_append_nil]
    | cons c cs => rfl
  | cons c₁ rest₁ =>
    cases res with
    | done _ => cases h
    | fault _ => cases h
    | step s0 =>
      dsimp only [attachCallers] at h
      injection h with hEq
      subst hEq
      change StepResult.step { s0 with frames := s0.frames ++ (c₁ :: (rest₁ ++ cs₂)) } =
        StepResult.step { s0 with frames := (s0.frames ++ (c₁ :: rest₁)) ++ cs₂ }
      rw [list_append_assoc]
      rfl

private theorem evalCallV2_append_callers {p : Program} {body : Body}
    {frame : FrameState} {cs extra : List FrameState} {mem : MemoryState}
    {cm : CallerMemory} {callee : DefId} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {unwind : UnwindAction} {s' : State}
    (h : evalCallV2 p body frame cs mem cm callee args dst target unwind =
      .step s') :
    evalCallV2 p body frame (cs ++ extra) mem cm callee args dst target unwind =
      .step (appendFramesV2 extra s') := by
  revert h
  unfold evalCallV2
  cases target with
  | none => intro h; cases h
  | some t =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases callUnwindAllowedV2 p.panicStrategy unwind with
    | false => intro h; cases h
    | true =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases (!moveDefinitelyDisjoint args dst) with
      | true => intro h; cases h
      | false =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases callInPlaceArgsV2 frame.locals args with
        | true => intro h; cases h
        | false =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases localIsIndirectV2 frame.locals dst.localId with
          | true => intro h; cases h
          | false =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases Trusted.MirSemantics.getElem? body.locals dst.localId with
            | none => intro h; cases h
            | some dstTy =>
              cases Trusted.MirSemantics.getElem? p.bodies callee with
              | none => intro h; cases h
              | some calleeBody =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                cases (!bodyCallAdmittedWithProgramV2 p calleeBody) with
                | true => intro h; cases h
                | false =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases Trusted.MirSemantics.getElem? calleeBody.locals 0 with
                  | none => intro h; cases h
                  | some retTy =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases (!MirTy.beq retTy dstTy) with
                    | true => intro h; cases h
                    | false =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases evalArgOperandsV2 body.locals frame.locals mem args with
                      | error _ => intro h; cases h
                      | ok res =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases Trusted.MirSemantics.getElem? res.2.1 dst.localId with
                        | none => intro h; cases h
                        | some slot =>
                          cases slot with
                          | dead => intro h; cases h
                          | _ =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases (!typedArgsMatchV2 res.1
                                ((calleeBody.locals.drop 1).take calleeBody.argumentCount) ||
                              !checkArgsMatchV2 (argValues res.1)
                                ((calleeBody.locals.drop 1).take calleeBody.argumentCount)) with
                            | true => intro h; cases h
                            | false =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases (!(if !tyListHasDynV2
                                    ((calleeBody.locals.drop 1).take calleeBody.argumentCount) then
                                    refsValidInMemList res.2.2
                                      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
                                      (argValues res.1)
                                  else
                                    refsValidInMemListWithVTables p.vtables res.2.2
                                      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
                                      (argValues res.1)) ||
                                !spansPairwiseDisjoint
                                  (if !tyListHasDynV2
                                      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) then
                                    valueAccessSpansList res.2.2
                                      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
                                      (argValues res.1)
                                  else
                                    valueAccessSpansListWithVTables p.vtables res.2.2
                                      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
                                      (argValues res.1))) with
                              | true => intro h; cases h
                              | false =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                intro h
                                injection h with hEq
                                subst hEq
                                rfl

private theorem enterCalleeV2_append_callers {frame : FrameState}
    {cs extra : List FrameState} {cm : CallerMemory} {callee : DefId}
    {calleeBody : Body} {typedArgs : List (MirTy × Val)}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {dst : Place}
    {target : Option BasicBlockId} {s' : State}
    (h : enterCalleeV2 frame cs cm callee calleeBody typedArgs locals1 mem1
      dst target = .step s') :
    enterCalleeV2 frame (cs ++ extra) cm callee calleeBody typedArgs locals1
      mem1 dst target = .step (appendFramesV2 extra s') := by
  revert h
  unfold enterCalleeV2
  dsimp only [ite_false_eq_true', ite_true_eq_true']
  cases (!typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) ||
    !checkArgsMatchV2 (argValues typedArgs)
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)) with
  | true => intro h; cases h
  | false =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases (!refsValidInMemList mem1
        ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
        (argValues typedArgs) ||
      !spansPairwiseDisjoint (refAccessSpansList
        ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
        (argValues typedArgs))) with
    | true => intro h; cases h
    | false =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      intro h
      injection h with hEq
      subst hEq
      rfl

private theorem evalCallViaV2_append_callers {p : Program} {body : Body}
    {frame : FrameState} {cs extra : List FrameState} {mem : MemoryState}
    {cm : CallerMemory} {via : CallVia} {callee : DefId}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {unwind : UnwindAction} {s' : State}
    (h : evalCallViaV2 p body frame cs mem cm via callee args dst target
      unwind = .step s') :
    evalCallViaV2 p body frame (cs ++ extra) mem cm via callee args dst target
      unwind = .step (appendFramesV2 extra s') := by
  revert h
  unfold evalCallViaV2
  cases target with
  | none => intro h; cases h
  | some t =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases callUnwindAllowedV2 p.panicStrategy unwind with
    | false => intro h; cases h
    | true =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases (!(moveDefinitelyDisjoint args dst)) with
      | true => intro h; cases h
      | false =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases callInPlaceArgsV2 frame.locals args with
        | true => intro h; cases h
        | false =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases localIsIndirectV2 frame.locals dst.localId with
          | true => intro h; cases h
          | false =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases Trusted.MirSemantics.getElem? body.locals dst.localId with
            | none => intro h; cases h
            | some dstTy =>
              cases Trusted.MirSemantics.getElem? p.bodies callee with
              | none => intro h; cases h
              | some calleeBody =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                cases (!bodyCallAdmittedWithProgramV2 p calleeBody) with
                | true => intro h; cases h
                | false =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases Trusted.MirSemantics.getElem? calleeBody.locals 0 with
                  | none => intro h; cases h
                  | some retTy =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases via with
                    | refPartialEq neg =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases (!MirTy.beq retTy .bool || !MirTy.beq dstTy .bool ||
                          !Nat.beq args.length 2) with
                      | true => intro h; cases h
                      | false =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases evalArgOperandsV2 body.locals frame.locals mem args with
                        | error _ => intro h; cases h
                        | ok res =>
                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                          cases Trusted.MirSemantics.getElem? res.2.1 dst.localId with
                          | none => intro h; cases h
                          | some slot =>
                            cases slot with
                            | dead => intro h; cases h
                            | _ =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases (!refsValidInMemList res.2.2 (argTypes res.1)
                                  (argValues res.1) ||
                                !spansPairwiseDisjoint
                                  (refAccessSpansList (argTypes res.1) (argValues res.1))) with
                              | true => intro h; cases h
                              | false =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases derefSharedRefArgsV2 res.2.2 res.1 with
                                | error _ => intro h; cases h
                                | ok typedArgs =>
                                  intro h
                                  exact enterCalleeV2_append_callers h
                    | boxClone pointee =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases (!MirTy.beq retTy pointee ||
                          !MirTy.beq dstTy (.box pointee) ||
                          isUnsizedTy pointee || !isOwnedDataTyV2 pointee) with
                      | true => intro h; cases h
                      | false =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases layoutOfTyV2 pointee with
                        | none => intro h; cases h
                        | some lay =>
                          cases evalArgOperandsV2 body.locals frame.locals mem args with
                          | error _ => intro h; cases h
                          | ok res =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases Trusted.MirSemantics.getElem? res.2.1 dst.localId with
                            | none => intro h; cases h
                            | some slot =>
                              cases slot with
                              | dead => intro h; cases h
                              | _ =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases (!refsValidInMemList res.2.2 (argTypes res.1)
                                    (argValues res.1) ||
                                  !spansPairwiseDisjoint
                                    (refAccessSpansList (argTypes res.1) (argValues res.1))) with
                                | true => intro h; cases h
                                | false =>
                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                  cases res.1 with
                                  | nil => intro h; cases h
                                  | cons p0 rest0 =>
                                    cases p0 with
                                    | mk ty0 v0 =>
                                      cases ty0 with
                                      | ref mut0 pt0 =>
                                        cases mut0 with
                                        | «mut» => intro h; cases h
                                        | shared =>
                                          cases pt0 with
                                          | box pt =>
                                            cases v0 with
                                            | ptr selfPtr =>
                                              cases rest0 with
                                              | cons _ _ => intro h; cases h
                                              | nil =>
                                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                cases (!MirTy.beq pt pointee) with
                                                | true => intro h; cases h
                                                | false =>
                                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                  cases readBoxFromRef res.2.2 false pointee selfPtr with
                                                  | error _ => intro h; cases h
                                                  | ok b =>
                                                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                    cases b.len with
                                                    | some _ => intro h; cases h
                                                    | none =>
                                                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                      cases writePlaceV2 body.locals res.2.1
                                                          (if Nat.beq lay.size 0 then (res.2.2, danglingAligned lay.alignLog2)
                                                           else allocHeapBuffer res.2.2 lay.size lay.alignLog2).1
                                                          dst (.box pointee)
                                                          (.boxPtr (if Nat.beq lay.size 0 then (res.2.2, danglingAligned lay.alignLog2)
                                                           else allocHeapBuffer res.2.2 lay.size lay.alignLog2).2 none) with
                                                      | error _ => intro h; cases h
                                                      | ok wr =>
                                                        intro h
                                                        exact enterCalleeV2_append_callers h
                                            | _ => intro h; cases h
                                          | _ => intro h; cases h
                                      | _ => intro h; cases h
                    | partialOrd gt ge =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases (!isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool ||
                          !Nat.beq args.length 2) with
                      | true => intro h; cases h
                      | false =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases evalArgOperandsV2 body.locals frame.locals mem args with
                        | error _ => intro h; cases h
                        | ok res =>
                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                          cases Trusted.MirSemantics.getElem? res.2.1 dst.localId with
                          | none => intro h; cases h
                          | some slot =>
                            cases slot with
                            | dead => intro h; cases h
                            | _ =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases tyListHasDynV2 (argTypes res.1) with
                              | true => intro h; cases h
                              | false =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases res.1 with
                                | nil => intro h; cases h
                                | cons a1 rest1 =>
                                  cases a1 with
                                  | mk t1 _ =>
                                    cases t1 with
                                    | ref m1 ty1 =>
                                      cases m1 with
                                      | «mut» => intro h; cases h
                                      | shared =>
                                        cases rest1 with
                                        | nil => intro h; cases h
                                        | cons a2 rest2 =>
                                          cases a2 with
                                          | mk t2 _ =>
                                            cases t2 with
                                            | ref m2 ty2 =>
                                              cases m2 with
                                              | «mut» => intro h; cases h
                                              | shared =>
                                                cases rest2 with
                                                | cons _ _ => intro h; cases h
                                                | nil =>
                                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                  cases (!MirTy.beq ty1 ty2) with
                                                  | true => intro h; cases h
                                                  | false =>
                                                    intro h
                                                    exact enterCalleeV2_append_callers h
                                            | _ => intro h; cases h
                                    | _ => intro h; cases h

private theorem evalVtableCallV2_append_callers {p : Program} {body : Body}
    {frame : FrameState} {cs extra : List FrameState} {mem : MemoryState}
    {cm : CallerMemory} {traitId slotIdx : Nat} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {unwind : UnwindAction}
    {s' : State}
    (h : evalVtableCallV2 p body frame cs mem cm traitId slotIdx args dst
      target unwind = .step s') :
    evalVtableCallV2 p body frame (cs ++ extra) mem cm traitId slotIdx args dst
      target unwind = .step (appendFramesV2 extra s') := by
  revert h
  unfold evalVtableCallV2
  cases target with
  | none => intro h; cases h
  | some t =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases callUnwindAllowedV2 p.panicStrategy unwind with
    | false => intro h; cases h
    | true =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases (!moveDefinitelyDisjoint args dst) with
      | true => intro h; cases h
      | false =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases callInPlaceArgsV2 frame.locals args with
        | true => intro h; cases h
        | false =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases localIsIndirectV2 frame.locals dst.localId with
          | true => intro h; cases h
          | false =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases Trusted.MirSemantics.getElem? body.locals dst.localId with
            | none => intro h; cases h
            | some dstTy =>
              dsimp only [ite_false_eq_true', ite_true_eq_true']
              cases evalArgOperandsV2 body.locals frame.locals mem args with
              | error _ => intro h; cases h
              | ok res =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                cases Trusted.MirSemantics.getElem? res.2.1 dst.localId with
                | none => intro h; cases h
                | some slot =>
                  cases slot with
                  | dead => intro h; cases h
                  | _ =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases res.1 with
                    | nil => intro h; cases h
                    | cons head restTypedArgs =>
                      cases head with
                      | mk hty hval =>
                        cases hty with
                        | ref recvMut pt =>
                          cases pt with
                          | dynTrait argTid =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases (!Nat.beq argTid traitId) with
                            | true => intro h; cases h
                            | false =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases hval with
                              | dynPtr recvPtr vtId =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases (!refsValidInMemListWithVTables p.vtables res.2.2
                                    (argTypes ((MirTy.ref recvMut (.dynTrait argTid), Val.dynPtr recvPtr vtId) :: restTypedArgs))
                                    (argValues ((MirTy.ref recvMut (.dynTrait argTid), Val.dynPtr recvPtr vtId) :: restTypedArgs)) ||
                                  !spansPairwiseDisjoint
                                    (valueAccessSpansListWithVTables p.vtables res.2.2
                                      (argTypes ((MirTy.ref recvMut (.dynTrait argTid), Val.dynPtr recvPtr vtId) :: restTypedArgs))
                                      (argValues ((MirTy.ref recvMut (.dynTrait argTid), Val.dynPtr recvPtr vtId) :: restTypedArgs)))) with
                                | true => intro h; cases h
                                | false =>
                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                  cases Trusted.MirSemantics.getElem? p.vtables vtId with
                                  | none => intro h; cases h
                                  | some vt =>
                                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                                    cases (!Nat.beq vt.traitId traitId) with
                                    | true => intro h; cases h
                                    | false =>
                                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                                      cases findVTableMethodSlotV2 slotIdx vt.methods with
                                      | none => intro h; cases h
                                      | some entry =>
                                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                                        cases (entry.requiresMut && !Mutability.beq recvMut .mut) with
                                        | true => intro h; cases h
                                        | false =>
                                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                                          cases Trusted.MirSemantics.getElem? p.bodies entry.callee with
                                          | none => intro h; cases h
                                          | some calleeBody =>
                                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                                            cases (!bodyCallAdmittedWithProgramV2 p calleeBody) with
                                            | true => intro h; cases h
                                            | false =>
                                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                                              cases Trusted.MirSemantics.getElem? calleeBody.locals 0 with
                                              | none => intro h; cases h
                                              | some retTy =>
                                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                cases (!MirTy.beq retTy dstTy) with
                                                | true => intro h; cases h
                                                | false =>
                                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                  cases (!Nat.beq calleeBody.argumentCount ((argValues restTypedArgs).length + 1) ||
                                                    !typedArgsMatchV2
                                                      ((MirTy.ref (if entry.requiresMut then .mut else .shared) vt.concreteTy, .ptr recvPtr) :: restTypedArgs)
                                                      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) ||
                                                    !checkArgsMatchV2
                                                      (.ptr recvPtr :: argValues restTypedArgs)
                                                      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)) with
                                                  | true => intro h; cases h
                                                  | false =>
                                                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                    cases (!(if !tyListHasDynV2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) then
                                                        refsValidInMemList res.2.2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (.ptr recvPtr :: argValues restTypedArgs)
                                                      else
                                                        refsValidInMemListWithVTables p.vtables res.2.2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (.ptr recvPtr :: argValues restTypedArgs)) ||
                                                      !spansPairwiseDisjoint
                                                        (if !tyListHasDynV2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) then
                                                          valueAccessSpansList res.2.2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (.ptr recvPtr :: argValues restTypedArgs)
                                                        else
                                                          valueAccessSpansListWithVTables p.vtables res.2.2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (.ptr recvPtr :: argValues restTypedArgs))) with
                                                    | true => intro h; cases h
                                                    | false =>
                                                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                      intro h
                                                      injection h with hEq
                                                      subst hEq
                                                      rfl
                              | _ => intro h; cases h
                          | _ => intro h; cases h
                        | _ => intro h; cases h

private theorem evalCallIndirectV2_append_callers {p : Program} {body : Body}
    {frame : FrameState} {cs extra : List FrameState} {mem : MemoryState}
    {cm : CallerMemory} {abi : CallAbi} {func : Operand} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {unwind : UnwindAction}
    {s' : State}
    (h : evalCallIndirectV2 p body frame cs mem cm abi func args dst target
      unwind = .step s') :
    evalCallIndirectV2 p body frame (cs ++ extra) mem cm abi func args dst
      target unwind = .step (appendFramesV2 extra s') := by
  revert h
  unfold evalCallIndirectV2
  cases target with
  | none => intro h; cases h
  | some t =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases callUnwindAllowedV2 p.panicStrategy unwind with
    | false => intro h; cases h
    | true =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases (!abiAdmittedV2 abi.toAbiKind || !dst.projection.isEmpty ||
          !moveDefinitelyDisjoint (func :: args) dst ||
          callInPlaceArgsV2 frame.locals (func :: args) ||
          localIsIndirectV2 frame.locals dst.localId) with
      | true => intro h; cases h
      | false =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases Trusted.MirSemantics.getElem? body.locals dst.localId with
        | none => intro h; cases h
        | some dstTy =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases evalOperandToSlotV2 body.locals frame.locals mem func with
          | error _ => intro h; cases h
          | ok fnRes =>
            cases fnRes with
            | mk fty rest0 =>
              cases rest0 with
              | mk fv rest1 =>
                cases rest1 with
                | mk locals0 mem0 =>
                  cases fv with
                  | none => cases fty <;> (intro h; cases h)
                  | some funcVal =>
                    cases fty with
                    | fnPtr _ =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases evalArgOperandsV2 body.locals locals0 mem0 args with
                      | error _ => intro h; cases h
                      | ok res =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases Trusted.MirSemantics.getElem? res.2.1 dst.localId with
                        | none => intro h; cases h
                        | some slot =>
                          cases slot with
                          | dead => intro h; cases h
                          | _ =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases funcVal with
                            | ptr fp =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases fp.allocId with
                              | none => intro h; cases h
                              | some aid =>
                                cases aid with
                                | succ _ => intro h; cases h
                                | zero =>
                                  cases fp.offsetBytes.toNat with
                                  | zero => intro h; cases h
                                  | succ callee =>
                                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                                    cases Trusted.MirSemantics.getElem? p.bodies callee with
                                    | none => intro h; cases h
                                    | some calleeBody =>
                                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                                      cases (!bodyCallAdmittedWithProgramV2 p calleeBody) with
                                      | true => intro h; cases h
                                      | false =>
                                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                                        cases fnPtrAbiCheckV2 abi.toAbiKind calleeBody.abi with
                                        | error _ => intro h; cases h
                                        | ok _ =>
                                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                                          cases Trusted.MirSemantics.getElem? calleeBody.locals 0 with
                                          | none => intro h; cases h
                                          | some retTy =>
                                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                                            cases fnPtrSigCheckV2 retTy dstTy res.1
                                                ((calleeBody.locals.drop 1).take calleeBody.argumentCount) with
                                            | error _ => intro h; cases h
                                            | ok _ =>
                                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                                              cases (!checkArgsMatchV2 (argValues res.1)
                                                  ((calleeBody.locals.drop 1).take calleeBody.argumentCount)) with
                                              | true => intro h; cases h
                                              | false =>
                                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                cases (!(if !tyListHasDynV2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) then
                                                    refsValidInMemList res.2.2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (argValues res.1)
                                                  else
                                                    refsValidInMemListWithVTables p.vtables res.2.2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (argValues res.1)) ||
                                                  !spansPairwiseDisjoint
                                                    (if !tyListHasDynV2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) then
                                                      valueAccessSpansList res.2.2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (argValues res.1)
                                                    else
                                                      valueAccessSpansListWithVTables p.vtables res.2.2 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (argValues res.1))) with
                                                | true => intro h; cases h
                                                | false =>
                                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                                  intro h
                                                  injection h with hEq
                                                  subst hEq
                                                  rfl
                            | _ => intro h; cases h
                    | _ => intro h; cases h

private theorem except_step_lift {α : Type} {extra : List FrameState}
    {s' : State} {f g : α → StepResult State TerminalOut}
    (hFg : ∀ a, f a = .step s' → g a = .step (appendFramesV2 extra s'))
    (x : Except FaultKind α)
    (h : (match x with | .error k => StepResult.fault k | .ok a => f a) = .step s') :
    (match x with | .error k => StepResult.fault k | .ok a => g a) =
      .step (appendFramesV2 extra s') := by
  cases x with
  | error _ => cases h
  | ok a => exact hFg a h

private theorem except_ne_step {α : Type} {s' : State}
    {f : α → StepResult State TerminalOut}
    (hF : ∀ a, f a = .step s' → False)
    (x : Except FaultKind α)
    (h : (match x with | .error k => StepResult.fault k | .ok a => f a) = .step s') :
    False := by
  cases x with
  | error _ => cases h
  | ok a => exact hF a h

private theorem storeBoxCloneResultV2_append_rest {callerBb : BasicBlock}
    {caller : FrameState} {rest extra : List FrameState} {mem : MemoryState}
    {cm : CallerMemory} {dst : Place} {t : BasicBlockId} {pointee : MirTy}
    {retVal : Val} {s' : State}
    (h : storeBoxCloneResultV2 callerBb caller rest mem cm dst t pointee
      retVal = .step s') :
    storeBoxCloneResultV2 callerBb caller (rest ++ extra) mem cm dst t pointee
      retVal = .step (appendFramesV2 extra s') := by
  revert h
  unfold storeBoxCloneResultV2
  cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty || !checkValV2 retVal pointee) with
  | true => intro h; cases h
  | false =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases Trusted.MirSemantics.getElem? caller.locals dst.localId with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ => intro h; cases h
      | movedEnumDiscr _ => intro h; cases h
      | immediate optV =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases optV with
        | none => intro h; cases h
        | some v =>
          cases v with
          | boxPtr pB len? =>
            cases len? with
            | some _ => intro h; cases h
            | none =>
              cases layoutOfTyV2 pointee with
              | none => intro h; cases h
              | some lay =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                cases Nat.beq lay.size 0 with
                | true =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  intro h
                  injection h with hEq
                  subst hEq
                  rfl
                | false =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases pB.allocId with
                  | none => intro h; cases h
                  | some aid =>
                    cases encodeValV2 profileV2TargetEndian pointee retVal with
                    | error _ => intro h; cases h
                    | ok bytes =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases writeBytes mem ⟨aid, pB.offsetBytes.toNat⟩ lay.alignLog2
                          bytes with
                      | error _ => intro h; cases h
                      | ok mem2 =>
                        intro h
                        injection h with hEq
                        subst hEq
                        rfl
          | _ => intro h; cases h
      | indirect mplace =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases loadIndirectV2 mem (.box pointee) mplace with
        | error _ => intro h; cases h
        | ok optV =>
          cases optV with
          | none => intro h; cases h
          | some v =>
            cases v with
            | boxPtr pB len? =>
              cases len? with
              | some _ => intro h; cases h
              | none =>
                cases layoutOfTyV2 pointee with
                | none => intro h; cases h
                | some lay =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases Nat.beq lay.size 0 with
                  | true =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    intro h
                    injection h with hEq
                    subst hEq
                    rfl
                  | false =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases pB.allocId with
                    | none => intro h; cases h
                    | some aid =>
                      cases encodeValV2 profileV2TargetEndian pointee retVal with
                      | error _ => intro h; cases h
                      | ok bytes =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases writeBytes mem ⟨aid, pB.offsetBytes.toNat⟩ lay.alignLog2
                            bytes with
                        | error _ => intro h; cases h
                        | ok mem2 =>
                          intro h
                          injection h with hEq
                          subst hEq
                          rfl
            | _ => intro h; cases h

private theorem returnToCaller_after_resRes {callerBody : Body}
    {callerBb : BasicBlock} {caller : FrameState}
    {rest extra : List FrameState} {mem1 : MemoryState} {cm : CallerMemory}
    {dst : Place} {t : BasicBlockId} {s' : State}
    (resRes : Except FaultKind Val)
    (h : (match resRes, Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
      | .error k, _ => (StepResult.fault k : StepResult State TerminalOut)
      | .ok _, none => .fault .unsupported
      | .ok resVal, some dstTy =>
        if !Nat.beq caller.stmtIdx callerBb.statements.length ||
            !dst.projection.isEmpty then
          .fault .unsupported
        else
          match writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy resVal with
          | .error k => .fault k
          | .ok (locals2, mem2) =>
            .step ({ frames := { caller with
                      blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest,
                     callerMem := cm, mem := mem2 } : State)) = .step s') :
    (match resRes, Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
      | .error k, _ => (StepResult.fault k : StepResult State TerminalOut)
      | .ok _, none => .fault .unsupported
      | .ok resVal, some dstTy =>
        if !Nat.beq caller.stmtIdx callerBb.statements.length ||
            !dst.projection.isEmpty then
          .fault .unsupported
        else
          match writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy resVal with
          | .error k => .fault k
          | .ok (locals2, mem2) =>
            .step ({ frames := { caller with
                      blockIdx := t, stmtIdx := 0, locals := locals2 } :: (rest ++ extra),
                     callerMem := cm, mem := mem2 } : State)) =
      .step (appendFramesV2 extra s') := by
  revert h
  cases resRes with
  | error _ => intro h; cases h
  | ok resVal =>
    cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
    | none => intro h; cases h
    | some dstTy =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
          !dst.projection.isEmpty) with
      | true => intro h; cases h
      | false =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy resVal with
        | error _ => intro h; cases h
        | ok wr =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          intro h
          injection h with hEq
          subst hEq
          rfl

private theorem evalReturnToCallerV2_append_rest {p : Program} {body : Body}
    {bb : BasicBlock} {frame caller : FrameState}
    {rest extra : List FrameState} {mem : MemoryState} {cm : CallerMemory}
    {s' : State}
    (h : evalReturnToCallerV2 p body bb frame caller rest mem cm = .step s') :
    evalReturnToCallerV2 p body bb frame caller (rest ++ extra) mem cm =
      .step (appendFramesV2 extra s') := by
  revert h
  unfold evalReturnToCallerV2
  cases bb.cleanup with
  | true => intro h; cases h
  | false =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases Trusted.MirSemantics.getElem? body.locals 0 with
    | none => intro h; cases h
    | some retTy =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases Trusted.MirSemantics.getElem? frame.locals 0 with
      | none => intro h; cases h
      | some slot =>
        cases slot with
        | immediate o =>
          cases o with
          | none => intro h; cases h
          | some retVal =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases deallocateFrameLocalsV2 mem frame.locals with
            | error _ => intro h; cases h
            | ok mem1 =>
              dsimp only [ite_false_eq_true', ite_true_eq_true']
              cases (!(if !tyHasDynV2 retTy then refsValidInMem mem1 retTy retVal
                  else refsValidInMemWithVTables body.vtables mem1 retTy retVal) ||
                !spansPairwiseDisjoint
                  (if !tyHasDynV2 retTy then valueAccessSpans mem1 retTy retVal
                   else valueAccessSpansWithVTables body.vtables mem1 retTy retVal)) with
              | true => intro h; cases h
              | false =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                cases frame.retDst? with
                | none => intro h; cases h
                | some dst =>
                  cases frame.retTarget? with
                  | none => intro h; cases h
                  | some t =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases activeFrameBody p caller with
                    | none => intro h; cases h
                    | some callerBody =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases Trusted.MirSemantics.getElem? callerBody.basicBlocks
                          caller.blockIdx with
                      | none => intro h; cases h
                      | some callerBb =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases callerBb.terminator with
                        | callVia via _ _ _ _ _ =>
                          cases via with
                          | boxClone pt =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            intro h
                            exact storeBoxCloneResultV2_append_rest h
                          | refPartialEq neg =>
                            cases retVal with
                            | bool b =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                              | none => intro h; cases h
                              | some dstTy =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                    !dst.projection.isEmpty) with
                                | true => intro h; cases h
                                | false =>
                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                  cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                      (.bool (if neg then !b else b)) with
                                  | error _ => intro h; cases h
                                  | ok wr =>
                                    cases wr with
                                    | mk _ _ =>
                                      intro h
                                      injection h with hEq
                                      subst hEq
                                      rfl
                            | _ => intro h; cases h
                          | partialOrd g o =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases partialOrdResultV2 g o retVal with
                            | error _ => intro h; cases h
                            | ok v' =>
                              cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                              | none => intro h; cases h
                              | some dstTy =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                    !dst.projection.isEmpty) with
                                | true => intro h; cases h
                                | false =>
                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                  cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                      v' with
                                  | error _ => intro h; cases h
                                  | ok wr =>
                                    cases wr with
                                    | mk _ _ =>
                                      intro h
                                      injection h with hEq
                                      subst hEq
                                      rfl
                        | callNe _ _ _ _ _ =>
                          cases retVal with
                          | bool b =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                            | none => intro h; cases h
                            | some dstTy =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                  !dst.projection.isEmpty) with
                              | true => intro h; cases h
                              | false =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                    (.bool !b) with
                                | error _ => intro h; cases h
                                | ok wr =>
                                  cases wr with
                                  | mk _ _ =>
                                    intro h
                                    injection h with hEq
                                    subst hEq
                                    rfl
                          | _ => intro h; cases h
                        | call _ _ _ _ _ =>
                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                          cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                          | none => intro h; cases h
                          | some dstTy =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                !dst.projection.isEmpty) with
                            | true => intro h; cases h
                            | false =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                  retVal with
                              | error _ => intro h; cases h
                              | ok wr =>
                                cases wr with
                                | mk _ _ =>
                                  intro h
                                  injection h with hEq
                                  subst hEq
                                  rfl
                        | vtableCall _ _ _ _ _ _ =>
                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                          cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                          | none => intro h; cases h
                          | some dstTy =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                !dst.projection.isEmpty) with
                            | true => intro h; cases h
                            | false =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                  retVal with
                              | error _ => intro h; cases h
                              | ok wr =>
                                cases wr with
                                | mk _ _ =>
                                  intro h
                                  injection h with hEq
                                  subst hEq
                                  rfl
                        | callIndirect _ _ _ _ _ _ =>
                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                          cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                          | none => intro h; cases h
                          | some dstTy =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                !dst.projection.isEmpty) with
                            | true => intro h; cases h
                            | false =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                  retVal with
                              | error _ => intro h; cases h
                              | ok wr =>
                                cases wr with
                                | mk _ _ =>
                                  intro h
                                  injection h with hEq
                                  subst hEq
                                  rfl
                        | _ => intro h; cases h
        | indirect mplace =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases loadIndirectV2 mem retTy mplace with
          | error _ => intro h; cases h
          | ok o =>
            cases o with
            | none => intro h; cases h
            | some retVal =>
              dsimp only [ite_false_eq_true', ite_true_eq_true']
              cases deallocateFrameLocalsV2 mem frame.locals with
              | error _ => intro h; cases h
              | ok mem1 =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                cases (!(if !tyHasDynV2 retTy then refsValidInMem mem1 retTy retVal
                    else refsValidInMemWithVTables body.vtables mem1 retTy retVal) ||
                  !spansPairwiseDisjoint
                    (if !tyHasDynV2 retTy then valueAccessSpans mem1 retTy retVal
                     else valueAccessSpansWithVTables body.vtables mem1 retTy retVal)) with
                | true => intro h; cases h
                | false =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases frame.retDst? with
                  | none => intro h; cases h
                  | some dst =>
                    cases frame.retTarget? with
                    | none => intro h; cases h
                    | some t =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases activeFrameBody p caller with
                      | none => intro h; cases h
                      | some callerBody =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases Trusted.MirSemantics.getElem? callerBody.basicBlocks
                            caller.blockIdx with
                        | none => intro h; cases h
                        | some callerBb =>
                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                          cases callerBb.terminator with
                          | callVia via _ _ _ _ _ =>
                            cases via with
                            | boxClone pt =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              intro h
                              exact storeBoxCloneResultV2_append_rest h
                            | refPartialEq neg =>
                              cases retVal with
                              | bool b =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                                | none => intro h; cases h
                                | some dstTy =>
                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                  cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                      !dst.projection.isEmpty) with
                                  | true => intro h; cases h
                                  | false =>
                                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                                    cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                        (.bool (if neg then !b else b)) with
                                    | error _ => intro h; cases h
                                    | ok wr =>
                                      cases wr with
                                      | mk _ _ =>
                                        intro h
                                        injection h with hEq
                                        subst hEq
                                        rfl
                              | _ => intro h; cases h
                            | partialOrd g o =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases partialOrdResultV2 g o retVal with
                              | error _ => intro h; cases h
                              | ok v' =>
                                cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                                | none => intro h; cases h
                                | some dstTy =>
                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                  cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                      !dst.projection.isEmpty) with
                                  | true => intro h; cases h
                                  | false =>
                                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                                    cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                        v' with
                                    | error _ => intro h; cases h
                                    | ok wr =>
                                      cases wr with
                                      | mk _ _ =>
                                        intro h
                                        injection h with hEq
                                        subst hEq
                                        rfl
                          | callNe _ _ _ _ _ =>
                            cases retVal with
                            | bool b =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                              | none => intro h; cases h
                              | some dstTy =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                    !dst.projection.isEmpty) with
                                | true => intro h; cases h
                                | false =>
                                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                                  cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                      (.bool !b) with
                                  | error _ => intro h; cases h
                                  | ok wr =>
                                    cases wr with
                                    | mk _ _ =>
                                      intro h
                                      injection h with hEq
                                      subst hEq
                                      rfl
                            | _ => intro h; cases h
                          | call _ _ _ _ _ =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                            | none => intro h; cases h
                            | some dstTy =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                  !dst.projection.isEmpty) with
                              | true => intro h; cases h
                              | false =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                    retVal with
                                | error _ => intro h; cases h
                                | ok wr =>
                                  cases wr with
                                  | mk _ _ =>
                                    intro h
                                    injection h with hEq
                                    subst hEq
                                    rfl
                          | vtableCall _ _ _ _ _ _ =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                            | none => intro h; cases h
                            | some dstTy =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                  !dst.projection.isEmpty) with
                              | true => intro h; cases h
                              | false =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                    retVal with
                                | error _ => intro h; cases h
                                | ok wr =>
                                  cases wr with
                                  | mk _ _ =>
                                    intro h
                                    injection h with hEq
                                    subst hEq
                                    rfl
                          | callIndirect _ _ _ _ _ _ =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            cases Trusted.MirSemantics.getElem? callerBody.locals dst.localId with
                            | none => intro h; cases h
                            | some dstTy =>
                              dsimp only [ite_false_eq_true', ite_true_eq_true']
                              cases (!Nat.beq caller.stmtIdx callerBb.statements.length ||
                                  !dst.projection.isEmpty) with
                              | true => intro h; cases h
                              | false =>
                                dsimp only [ite_false_eq_true', ite_true_eq_true']
                                cases writePlaceV2 callerBody.locals caller.locals mem1 dst dstTy
                                    retVal with
                                | error _ => intro h; cases h
                                | ok wr =>
                                  cases wr with
                                  | mk _ _ =>
                                    intro h
                                    injection h with hEq
                                    subst hEq
                                    rfl
                          | _ => intro h; cases h
        | _ => intro h; cases h

private theorem propagateUnwindV2_append_step {p : Program}
    {extra : List FrameState} {cm : CallerMemory} :
    ∀ {callers : List FrameState} {mem : MemoryState} {s' : State},
      propagateUnwindV2 p mem cm callers = .step s' →
      propagateUnwindV2 p mem cm (callers ++ extra) =
        .step (appendFramesV2 extra s')
  | [], _, _, h => by cases h
  | caller :: rest, mem, s', h => by
    revert h
    change propagateUnwindV2 p mem cm (caller :: rest) = .step s' →
      propagateUnwindV2 p mem cm (caller :: (rest ++ extra)) =
        .step (appendFramesV2 extra s')
    dsimp only [propagateUnwindV2, ite_false_eq_true', ite_true_eq_true']
    cases activeFrameBody p caller with
    | none => intro h; cases h
    | some callerBody =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases Trusted.MirSemantics.getElem? callerBody.basicBlocks
          caller.blockIdx with
      | none => intro h; cases h
      | some callerBb =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases (!Nat.beq caller.stmtIdx callerBb.statements.length) with
        | true => intro h; cases h
        | false =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases callerUnwindInfoV2 callerBb.terminator with
          | none => intro h; cases h
          | some info =>
            cases info with
            | mk uw bc =>
              cases bc with
              | none =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                cases uw with
                | cleanup tgt =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases Trusted.MirSemantics.getElem? callerBody.basicBlocks tgt with
                  | none => intro h; cases h
                  | some tgtBb =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases tgtBb.cleanup with
                    | false => intro h; cases h
                    | true =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      intro h
                      injection h with hEq
                      subst hEq
                      rfl
                | terminate =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases p.hasLocalPanicHandler <;> (intro h; cases h)
                | unreachable => intro h; cases h
                | continue_ =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases deallocateFrameLocalsV2 mem caller.locals with
                  | error _ => intro h; cases h
                  | ok mem2 => intro h; exact propagateUnwindV2_append_step h
              | some dp =>
                cases dp with
                | mk dst pt =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases cleanupBoxCloneOnUnwindV2 caller mem dst pt with
                  | error _ => intro h; cases h
                  | ok r =>
                    cases r with
                    | mk locals1 mem1 =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases uw with
                      | cleanup tgt =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases Trusted.MirSemantics.getElem? callerBody.basicBlocks tgt with
                        | none => intro h; cases h
                        | some tgtBb =>
                          dsimp only [ite_false_eq_true', ite_true_eq_true']
                          cases tgtBb.cleanup with
                          | false => intro h; cases h
                          | true =>
                            dsimp only [ite_false_eq_true', ite_true_eq_true']
                            intro h
                            injection h with hEq
                            subst hEq
                            rfl
                      | terminate =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases p.hasLocalPanicHandler <;> (intro h; cases h)
                      | unreachable => intro h; cases h
                      | continue_ =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        cases deallocateFrameLocalsV2 mem1 locals1 with
                        | error _ => intro h; cases h
                        | ok mem2 => intro h; exact propagateUnwindV2_append_step h

private theorem evalUnwindPanicV2_append_step {p : Program} {body : Body}
    {frame : FrameState} {callers extra : List FrameState} {mem : MemoryState}
    {cm : CallerMemory} {uw : UnwindAction} {s' : State}
    (h : evalUnwindPanicV2 p body frame callers mem cm uw = .step s') :
    evalUnwindPanicV2 p body frame (callers ++ extra) mem cm uw =
      .step (appendFramesV2 extra s') := by
  revert h
  unfold evalUnwindPanicV2
  cases p.hasLocalPanicHandler with
  | true => intro h; cases h
  | false =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases p.panicStrategy with
    | abort => cases uw <;> (intro h; cases h)
    | unwind =>
      cases uw with
      | cleanup tgt =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases Trusted.MirSemantics.getElem? body.basicBlocks tgt with
        | none => intro h; cases h
        | some tgtBb =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases tgtBb.cleanup with
          | false => intro h; cases h
          | true =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            intro h
            injection h with hEq
            subst hEq
            rfl
      | terminate => intro h; cases h
      | unreachable => intro h; cases h
      | continue_ =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases deallocateFrameLocalsV2 mem frame.locals with
        | error _ => intro h; cases h
        | ok mem1 => intro h; exact propagateUnwindV2_append_step h

private theorem evalSingleFrameUnwindPanicV2_unwind_continue_ne_step
    {body : Body} {frame : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {lh : Bool} {s' : State}
    (h : evalSingleFrameUnwindPanicV2 body frame mem cm .unwind .continue_ lh =
      .step s') : False := by
  revert h
  unfold evalSingleFrameUnwindPanicV2
  cases lh with
  | true => intro h; cases h
  | false =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases deallocateFrameLocalsV2 mem frame.locals with
    | error _ => intro h; cases h
    | ok _ => intro h; cases h

private theorem evalTerminatorV2_return_ne_step {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {lh oc : Bool} {s' : State}
    (hTerm : bb.terminator = .return_)
    (h : evalTerminatorV2 body bb frame mem cm ps lh oc = .step s') : False := by
  revert h
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only [ite_false_eq_true', ite_true_eq_true']
  cases bb.cleanup with
  | true => intro h; cases h
  | false =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases Trusted.MirSemantics.getElem? body.locals 0 with
    | none => intro h; cases h
    | some retTy =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases Trusted.MirSemantics.getElem? frame.locals 0 with
      | none => intro h; cases h
      | some slot =>
        cases slot with
        | immediate o =>
          cases o with
          | none => intro h; cases h
          | some retVal =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases hasEscapingRodataPtr cm mem retTy retVal with
            | true => intro h; cases h
            | false =>
              dsimp only [ite_false_eq_true', ite_true_eq_true']
              cases (!refsStayInCallerMem cm retTy retVal ||
                  !(if !tyHasDynV2 retTy then refsValidInMem mem retTy retVal
                    else refsValidInMemWithVTables body.vtables mem retTy retVal) ||
                  !spansPairwiseDisjoint
                    (if !tyHasDynV2 retTy then valueAccessSpans mem retTy retVal
                     else valueAccessSpansWithVTables body.vtables mem retTy retVal)) with
              | true => intro h; cases h
              | false => intro h; cases h
        | indirect mplace =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases loadIndirectV2 mem retTy mplace with
          | error _ => intro h; cases h
          | ok o =>
            cases o with
            | none => intro h; cases h
            | some retVal =>
              dsimp only [ite_false_eq_true', ite_true_eq_true']
              cases hasEscapingRodataPtr cm mem retTy retVal with
              | true => intro h; cases h
              | false =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                cases (!refsStayInCallerMem cm retTy retVal ||
                    !(if !tyHasDynV2 retTy then refsValidInMem mem retTy retVal
                      else refsValidInMemWithVTables body.vtables mem retTy retVal) ||
                    !spansPairwiseDisjoint
                      (if !tyHasDynV2 retTy then valueAccessSpans mem retTy retVal
                       else valueAccessSpansWithVTables body.vtables mem retTy retVal)) with
                | true => intro h; cases h
                | false => intro h; cases h
        | _ => intro h; cases h

private theorem evalTerminatorV2_unwindResume_ne_step {body : Body}
    {bb : BasicBlock} {frame : FrameState} {mem : MemoryState}
    {cm : CallerMemory} {ps : PanicStrategy} {lh oc : Bool} {s' : State}
    (hTerm : bb.terminator = .unwindResume)
    (h : evalTerminatorV2 body bb frame mem cm ps lh oc = .step s') : False := by
  revert h
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only [ite_false_eq_true', ite_true_eq_true']
  cases (!bb.cleanup || lh) with
  | true => intro h; cases h
  | false =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases ps with
    | abort => intro h; cases h
    | unwind =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases deallocateFrameLocalsV2 mem frame.locals with
      | error _ => intro h; cases h
      | ok _ => intro h; cases h

private theorem coreCallOutcome_append_step {p : Program} {body : Body}
    {frame : FrameState} {cs extra : List FrameState}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {cm : CallerMemory}
    {dst : Place} {target : BasicBlockId} {unwind : UnwindAction}
    {dstTy : MirTy} {s' : State}
    (out : CoreCallOutcome)
    (h : (match out with
      | .fault k => StepResult.fault k
      | .panicked =>
        evalUnwindPanicV2 p body { frame with locals := locals1 } cs mem1 cm unwind
      | .ok resVal mem2 =>
        match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
        | .error k => .fault k
        | .ok (locals2, mem3) =>
          attachCallers cs
            (jumpToBlock { frame with locals := locals2 } mem3 cm target)) =
      .step s') :
    (match out with
      | .fault k => StepResult.fault k
      | .panicked =>
        evalUnwindPanicV2 p body { frame with locals := locals1 } (cs ++ extra)
          mem1 cm unwind
      | .ok resVal mem2 =>
        match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
        | .error k => .fault k
        | .ok (locals2, mem3) =>
          attachCallers (cs ++ extra)
            (jumpToBlock { frame with locals := locals2 } mem3 cm target)) =
      .step (appendFramesV2 extra s') := by
  revert h
  cases out with
  | fault _ => intro h; cases h
  | panicked => intro h; exact evalUnwindPanicV2_append_step h
  | ok resVal mem2 =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
    | error _ => intro h; cases h
    | ok wr => intro h; exact attachCallers_append_step cs extra _ h

private theorem coreCallOutcome_single_to_callers_step {p : Program}
    {body : Body} {frame : FrameState} {extra : List FrameState}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {cm : CallerMemory}
    {dst : Place} {target : BasicBlockId} {dstTy : MirTy} {s' : State}
    (out : CoreCallOutcome)
    (h : (match out with
      | .fault k => StepResult.fault k
      | .panicked =>
        evalSingleFrameUnwindPanicV2 body { frame with locals := locals1 }
          mem1 cm .unwind .continue_ p.hasLocalPanicHandler
      | .ok resVal mem2 =>
        match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
        | .error k => .fault k
        | .ok (locals2, mem3) =>
          jumpToBlock { frame with locals := locals2 } mem3 cm target) =
      .step s') :
    (match out with
      | .fault k => StepResult.fault k
      | .panicked =>
        evalUnwindPanicV2 p body { frame with locals := locals1 } extra mem1 cm
          .continue_
      | .ok resVal mem2 =>
        match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
        | .error k => .fault k
        | .ok (locals2, mem3) =>
          attachCallers extra
            (jumpToBlock { frame with locals := locals2 } mem3 cm target)) =
      .step (appendFramesV2 extra s') := by
  revert h
  cases out with
  | fault _ => intro h; cases h
  | panicked =>
    intro h
    exact False.elim (evalSingleFrameUnwindPanicV2_unwind_continue_ne_step h)
  | ok resVal mem2 =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
    | error _ => intro h; cases h
    | ok wr => intro h; exact attachCallers_append_step [] extra _ h

private theorem evalUnwindableTermWithCallersV2_append_step {p : Program}
    {body : Body} {bb : BasicBlock} {frame : FrameState}
    {cs extra : List FrameState} {mem : MemoryState} {cm : CallerMemory}
    {s' : State}
    (h : evalUnwindableTermWithCallersV2 p body bb frame cs mem cm = .step s') :
    evalUnwindableTermWithCallersV2 p body bb frame (cs ++ extra) mem cm =
      .step (appendFramesV2 extra s') := by
  revert h
  unfold evalUnwindableTermWithCallersV2
  cases p.panicStrategy with
  | abort =>
    intro h
    exact attachCallers_append_step cs extra _ h
  | unwind =>
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases hTerm : bb.terminator with
    | assert cond expected msg target unwind =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases evalPrimitiveOperandV2 body.locals frame.locals mem cond with
      | error _ => intro h; cases h
      | ok res =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases res.1 with
        | bool b =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases (b == expected) with
          | true => intro h; exact attachCallers_append_step cs extra _ h
          | false =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases assertMsgMayPanicV2 msg p.overflowChecks with
            | false => intro h; cases h
            | true => intro h; exact evalUnwindPanicV2_append_step h
        | _ => intro h; cases h
    | coreCall op args dst target? unwind =>
      cases target? with
      | some target =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases (!dst.projection.isEmpty ||
            !coreCallOperandsAdmittedV2 frame.locals op args dst) with
        | true => intro h; cases h
        | false =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases Trusted.MirSemantics.getElem? body.locals dst.localId with
          | none => intro h; cases h
          | some dstTy =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases evalArgOperandsV2 body.locals frame.locals mem args with
            | error _ => intro h; cases h
            | ok res =>
              dsimp only [ite_false_eq_true', ite_true_eq_true']
              cases Trusted.MirSemantics.getElem? res.2.1 dst.localId with
              | none => intro h; cases h
              | some slot =>
                cases slot with
                | dead => intro h; cases h
                | _ =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  intro h
                  exact coreCallOutcome_append_step _ h
      | none =>
        cases op with
        | panicAbort =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases (!dst.projection.isEmpty) with
          | true => intro h; cases h
          | false =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases Trusted.MirSemantics.getElem? body.locals dst.localId with
            | none => intro h; cases h
            | some dstTy =>
              cases dstTy with
              | never =>
                cases Trusted.MirSemantics.getElem? frame.locals dst.localId with
                | none => intro h; cases h
                | some slot =>
                  cases slot with
                  | immediate _ | indirect _ =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases evalArgOperandsV2 body.locals frame.locals mem args with
                    | error _ => intro h; cases h
                    | ok res =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases validatePanicAbortArgs res.2.2 res.1 with
                      | error _ => intro h; cases h
                      | ok _ => intro h; exact evalUnwindPanicV2_append_step h
                  | _ => intro h; cases h
              | _ => intro h; cases h
        | _ =>
          intro h
          exact attachCallers_append_step cs extra _ h
    | _ =>
      intro h
      exact attachCallers_append_step cs extra _ h

private theorem evalTerminatorV2_to_unwindable_append_step {p : Program}
    {body : Body} {bb : BasicBlock} {frame : FrameState}
    {extra : List FrameState} {mem : MemoryState} {cm : CallerMemory}
    {s' : State}
    (hPs : p.panicStrategy = .unwind)
    (hTerm : (∃ c e m t, bb.terminator = .assert c e m t .continue_) ∨
      (∃ op a d t?, bb.terminator = .coreCall op a d t? .continue_))
    (h : evalTerminatorV2 body bb frame mem cm .unwind p.hasLocalPanicHandler
      p.overflowChecks = .step s') :
    evalUnwindableTermWithCallersV2 p body bb frame extra mem cm =
      .step (appendFramesV2 extra s') := by
  revert h
  unfold evalTerminatorV2
  unfold evalUnwindableTermWithCallersV2
  rw [hPs]
  dsimp only [ite_false_eq_true', ite_true_eq_true']
  cases hTerm with
  | inl hAssert =>
    let ⟨cond, expected, msg, target, hEq⟩ := hAssert
    rw [hEq]
    dsimp only [ite_false_eq_true', ite_true_eq_true']
    cases evalPrimitiveOperandV2 body.locals frame.locals mem cond with
    | error _ => intro h; cases h
    | ok res =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases res.1 with
      | bool b =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases (b == expected) with
        | true => intro h; exact attachCallers_append_step [] extra _ h
        | false =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases assertMsgMayPanicV2 msg p.overflowChecks with
          | false => intro h; cases h
          | true =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            intro h
            exact False.elim
              (evalSingleFrameUnwindPanicV2_unwind_continue_ne_step h)
      | _ => intro h; cases h
  | inr hCore =>
    let ⟨op, args, dst, target?, hEq⟩ := hCore
    rw [hEq]
    cases target? with
    | some target =>
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases (!dst.projection.isEmpty ||
          !coreCallOperandsAdmittedV2 frame.locals op args dst) with
      | true => intro h; cases h
      | false =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases Trusted.MirSemantics.getElem? body.locals dst.localId with
        | none => intro h; cases h
        | some dstTy =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases evalArgOperandsV2 body.locals frame.locals mem args with
          | error _ => intro h; cases h
          | ok res =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases Trusted.MirSemantics.getElem? res.2.1 dst.localId with
            | none => intro h; cases h
            | some slot =>
              cases slot with
              | dead => intro h; cases h
              | _ =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                intro h
                exact coreCallOutcome_single_to_callers_step _ h
    | none =>
      cases op with
      | panicAbort =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases (!dst.projection.isEmpty) with
        | true => intro h; cases h
        | false =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases Trusted.MirSemantics.getElem? body.locals dst.localId with
          | none => intro h; cases h
          | some dstTy =>
            cases dstTy with
            | never =>
              cases Trusted.MirSemantics.getElem? frame.locals dst.localId with
              | none => intro h; cases h
              | some slot =>
                cases slot with
                | immediate _ | indirect _ =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true']
                  cases evalArgOperandsV2 body.locals frame.locals mem args with
                  | error _ => intro h; cases h
                  | ok res =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases validatePanicAbortArgs res.2.2 res.1 with
                    | error _ => intro h; cases h
                    | ok _ =>
                      intro h
                      exact False.elim
                        (evalSingleFrameUnwindPanicV2_unwind_continue_ne_step h)
                | _ => intro h; cases h
            | _ => intro h; cases h
      | _ => intro h; cases h

/-- General multi-frame lifting theorem for Profile v2: any continuing
transition `evalStepV2 p s = .step s'` (including statements, non-call
terminators, nested intra-crate `.call`/`.callNe`/`.callVia`/`.vtableCall`/
`.callIndirect`, nested `.return_`, and nested unwinds) lifts verbatim above
any ambient caller stack `extra : List FrameState`. -/
theorem evalStepV2_frame_lift_step {p : Program} {s s' : State}
    {extra : List FrameState}
    (hStep : evalStepV2 p s = .step s') :
    evalStepV2 p (appendFramesV2 extra s) = .step (appendFramesV2 extra s') := by
  revert hStep
  cases s with
  | mk frames cm m =>
    cases frames with
    | nil => intro h; cases h
    | cons frame callers =>
      change evalStepV2 p
          { frames := frame :: callers, callerMem := cm, mem := m } =
            .step s' →
        evalStepV2 p
          { frames := frame :: (callers ++ extra), callerMem := cm, mem := m } =
            .step (appendFramesV2 extra s')
      unfold evalStepV2
      dsimp only [ite_false_eq_true', ite_true_eq_true']
      cases activeFrameBody p frame with
      | none => intro h; cases h
      | some body =>
        dsimp only [ite_false_eq_true', ite_true_eq_true']
        cases Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
        | none => intro h; cases h
        | some bb =>
          dsimp only [ite_false_eq_true', ite_true_eq_true']
          cases Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx with
          | some stmt =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            intro h
            exact attachCallers_append_step callers extra _ h
          | none =>
            dsimp only [ite_false_eq_true', ite_true_eq_true']
            cases Nat.beq frame.stmtIdx bb.statements.length with
            | false => intro h; cases h
            | true =>
              dsimp only [ite_false_eq_true', ite_true_eq_true']
              cases hT : bb.terminator with
              | call _ _ _ _ _ =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                intro h
                exact evalCallV2_append_callers h
              | callNe _ _ _ _ _ =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                intro h
                exact evalCallV2_append_callers h
              | callVia _ _ _ _ _ _ =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                intro h
                exact evalCallViaV2_append_callers h
              | vtableCall _ _ _ _ _ _ =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                intro h
                exact evalVtableCallV2_append_callers h
              | callIndirect _ _ _ _ _ _ =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                intro h
                exact evalCallIndirectV2_append_callers h
              | return_ =>
                cases callers with
                | nil =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                    List.nil_append]
                  intro h
                  exact False.elim (evalTerminatorV2_return_ne_step hT h)
                | cons caller rest =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                    List.nil_append]
                  intro h
                  exact evalReturnToCallerV2_append_rest h
              | unwindResume =>
                cases callers with
                | nil =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                    List.nil_append]
                  intro h
                  exact False.elim (evalTerminatorV2_unwindResume_ne_step hT h)
                | cons c cs =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                    List.nil_append]
                  unfold evalUnwindResumeV2
                  cases (!bb.cleanup || p.hasLocalPanicHandler) with
                  | true => intro h; cases h
                  | false =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    cases p.panicStrategy with
                    | abort => intro h; cases h
                    | unwind =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      cases deallocateFrameLocalsV2 m frame.locals with
                      | error _ => intro h; cases h
                      | ok m1 =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        intro h
                        exact propagateUnwindV2_append_step (callers := c :: cs) h
              | assert c e msg tgt uw =>
                cases callers with
                | nil =>
                  cases extra with
                  | nil =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                      List.nil_append]
                    intro h
                    rw [h]
                    change StepResult.step s' =
                      StepResult.step { s' with frames := s'.frames ++ [] }
                    rw [list_append_nil]
                  | cons e0 es =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                      List.nil_append]
                    cases uw with
                    | continue_ =>
                      cases hPs : p.panicStrategy with
                      | abort =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        intro h
                        exact attachCallers_append_step [] (e0 :: es) _ h
                      | unwind =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        intro h
                        exact evalTerminatorV2_to_unwindable_append_step hPs
                          (.inl ⟨c, e, msg, tgt, hT⟩) h
                    | _ =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      intro h
                      exact attachCallers_append_step [] (e0 :: es) _ h
                | cons c0 cs =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                    List.nil_append]
                  cases uw with
                  | continue_ =>
                    cases p.panicStrategy with
                    | abort =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      intro h
                      exact attachCallers_append_step (c0 :: cs) extra _ h
                    | unwind =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      intro h
                      exact evalUnwindableTermWithCallersV2_append_step h
                  | _ =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    intro h
                    exact attachCallers_append_step (c0 :: cs) extra _ h
              | coreCall op args dst tgt uw =>
                cases callers with
                | nil =>
                  cases extra with
                  | nil =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                      List.nil_append]
                    intro h
                    rw [h]
                    change StepResult.step s' =
                      StepResult.step { s' with frames := s'.frames ++ [] }
                    rw [list_append_nil]
                  | cons e0 es =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                      List.nil_append]
                    cases uw with
                    | continue_ =>
                      cases hPs : p.panicStrategy with
                      | abort =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        intro h
                        exact attachCallers_append_step [] (e0 :: es) _ h
                      | unwind =>
                        dsimp only [ite_false_eq_true', ite_true_eq_true']
                        intro h
                        exact evalTerminatorV2_to_unwindable_append_step hPs
                          (.inr ⟨op, args, dst, tgt, hT⟩) h
                    | _ =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      intro h
                      exact attachCallers_append_step [] (e0 :: es) _ h
                | cons c0 cs =>
                  dsimp only [ite_false_eq_true', ite_true_eq_true', List.cons_append,
                    List.nil_append]
                  cases uw with
                  | continue_ =>
                    cases p.panicStrategy with
                    | abort =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      intro h
                      exact attachCallers_append_step (c0 :: cs) extra _ h
                    | unwind =>
                      dsimp only [ite_false_eq_true', ite_true_eq_true']
                      intro h
                      exact evalUnwindableTermWithCallersV2_append_step h
                  | _ =>
                    dsimp only [ite_false_eq_true', ite_true_eq_true']
                    intro h
                    exact attachCallers_append_step (c0 :: cs) extra _ h
              | _ =>
                dsimp only [ite_false_eq_true', ite_true_eq_true']
                intro h
                exact attachCallers_append_step callers extra _ h

/-- Any `evalStepV2 p s = .step s'` has a non-empty pre-step frame stack. -/
theorem frames_ne_nil_of_evalStepV2_step {p : Program} {s s' : State}
    (hStep : evalStepV2 p s = .step s') : s.frames ≠ [] := by
  intro hNil
  cases s with
  | mk frames cm m =>
    dsimp only at hNil
    subst hNil
    unfold evalStepV2 at hStep
    cases hStep

/-- Single-frame specialization of `evalStepV2_frame_lift_step`. -/
theorem evalStepV2_frame_lift_step_single {p : Program} {frame : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {s' : State}
    (hStep : evalStepV2 p (stateV2 frame cm m) = .step s') :
    evalStepV2 p (stackStateV2 (frame :: callers) cm m) =
      .step (appendFramesV2 callers s') :=
  evalStepV2_frame_lift_step (extra := callers) hStep

/-- Lift any multi-step deterministic `RunsToV2` trace above an arbitrary
ambient caller stack `extra`. -/
theorem runsToV2_frame_lift {p : Program} {s₁ s₂ : State}
    (extra : List FrameState) (hRun : RunsToV2 p s₁ s₂) :
    RunsToV2 p (appendFramesV2 extra s₁) (appendFramesV2 extra s₂) := by
  induction hRun with
  | refl s => exact .refl (appendFramesV2 extra s)
  | step hStep _ ih =>
    exact .step (evalStepV2_frame_lift_step hStep) ih

/-! ## Part IV: Call-Site-Safe Execution (`execSafeOutcomeStateV2`, `SafeRunsV2`, `SafeRunsToV2`) -/

/-- Fuel-bounded deterministic Profile v2 execution predicate that additionally
requires every reachable frame-push step to satisfy
`CallPushSafeV2 p safetyFn`. -/
@[expose] def execSafeOutcomeStateV2 (p : Program)
    (safetyFn : String → Query → Prop)
    (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop)
    (fuel : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun _ => False)
    (fun _ ih st =>
      match evalStepV2 p st with
      | .step st' => CallPushSafeV2 p safetyFn st st' ∧ ih st'
      | .done out => onDone out
      | .fault k => onFault k)
    fuel s

/-- Existentially fueled fault-free, call-site-safe execution to a terminal
outcome satisfying `post`. -/
abbrev SafeRunsV2 (p : Program) (safetyFn : String → Query → Prop)
    (post : TerminalOut → Prop) (s : State) : Prop :=
  ∃ fuel, execSafeOutcomeStateV2 p safetyFn post (fun _ => False) fuel s

/-- Zero or more deterministic `evalStepV2` transitions from `s` to `s'`, every
one of which satisfies `CallPushSafeV2 p safetyFn`. -/
inductive SafeRunsToV2 (p : Program) (safetyFn : String → Query → Prop) :
    State → State → Prop where
  | refl (s : State) : SafeRunsToV2 p safetyFn s s
  | step {s s' s'' : State}
      (hStep : evalStepV2 p s = .step s')
      (hSafe : CallPushSafeV2 p safetyFn s s')
      (hRest : SafeRunsToV2 p safetyFn s' s'') :
      SafeRunsToV2 p safetyFn s s''

/-- Drop call-site safety tracking from `execSafeOutcomeStateV2` to obtain
`execOutcomeStateV2`. -/
theorem execSafeOutcomeStateV2_to_execOutcomeStateV2 {p : Program}
    {safetyFn : String → Query → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} :
    ∀ {fuel : Nat} {s : State},
      execSafeOutcomeStateV2 p safetyFn onDone onFault fuel s →
      execOutcomeStateV2 p onDone onFault fuel s
  | 0, _, h => h
  | fuel + 1, s, h => by
    change (match evalStepV2 p s with
      | .step st' => CallPushSafeV2 p safetyFn s st' ∧
          execSafeOutcomeStateV2 p safetyFn onDone onFault fuel st'
      | .done out => onDone out
      | .fault k => onFault k) at h
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
      | .done out => onDone out
      | .fault k => onFault k)
    cases hEv : evalStepV2 p s with
    | step st' =>
      rw [hEv] at h
      exact execSafeOutcomeStateV2_to_execOutcomeStateV2 h.2
    | done out =>
      rw [hEv] at h
      exact h
    | fault k =>
      rw [hEv] at h
      exact h

/-- Drop call-site safety tracking from `SafeRunsV2` to obtain `RunsV2`. -/
theorem safeRunsV2_to_runsV2 {p : Program} {safetyFn : String → Query → Prop}
    {post : TerminalOut → Prop} {s : State}
    (h : SafeRunsV2 p safetyFn post s) : RunsV2 p post s :=
  let ⟨fuel, hf⟩ := h
  ⟨fuel, execSafeOutcomeStateV2_to_execOutcomeStateV2 hf⟩

/-- `execSafeOutcomeStateV2` ignores `p.entryDefId`. The statement is
pointwise because equating the two predicates as functions would need
`funext` (see Part I). -/
theorem execSafeOutcomeStateV2_entryProgForBody {p : Program} {defId : DefId}
    {safetyFn : String → Query → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} :
    ∀ (fuel : Nat) (s : State),
      execSafeOutcomeStateV2 (entryProgForBody p defId) safetyFn onDone onFault
          fuel s =
        execSafeOutcomeStateV2 p safetyFn onDone onFault fuel s
  | 0, _ => rfl
  | fuel + 1, s => by
    change (match evalStepV2 (entryProgForBody p defId) s with
      | .step st' => CallPushSafeV2 p safetyFn s st' ∧
          execSafeOutcomeStateV2 (entryProgForBody p defId) safetyFn onDone
            onFault fuel st'
      | .done out => onDone out
      | .fault k => onFault k) =
      (match evalStepV2 p s with
        | .step st' => CallPushSafeV2 p safetyFn s st' ∧
            execSafeOutcomeStateV2 p safetyFn onDone onFault fuel st'
        | .done out => onDone out
        | .fault k => onFault k)
    rw [evalStepV2_entryProgForBody]
    cases evalStepV2 p s with
    | step st' =>
      dsimp only
      rw [execSafeOutcomeStateV2_entryProgForBody fuel st']
    | done _ => rfl
    | fault _ => rfl

/-- Transport `SafeRunsV2` across `entryProgForBody`. -/
theorem safeRunsV2_entryProgForBody_iff {p : Program} {defId : DefId}
    {safetyFn : String → Query → Prop} {post : TerminalOut → Prop}
    {s : State} :
    SafeRunsV2 (entryProgForBody p defId) safetyFn post s ↔
      SafeRunsV2 p safetyFn post s := by
  constructor
  · intro h
    let ⟨fuel, hf⟩ := h
    exact ⟨fuel, Eq.mp (execSafeOutcomeStateV2_entryProgForBody fuel s) hf⟩
  · intro h
    let ⟨fuel, hf⟩ := h
    exact ⟨fuel, Eq.mpr (execSafeOutcomeStateV2_entryProgForBody fuel s) hf⟩

/-- Prepend a call-site-safe step onto `SafeRunsV2`. -/
theorem safeRunsV2_step {p : Program} {safetyFn : String → Query → Prop}
    {s s' : State} {post : TerminalOut → Prop}
    (hStep : evalStepV2 p s = .step s')
    (hSafe : CallPushSafeV2 p safetyFn s s')
    (hRest : SafeRunsV2 p safetyFn post s') :
    SafeRunsV2 p safetyFn post s :=
  let ⟨fuel, hf⟩ := hRest
  ⟨fuel + 1, by
    change (match evalStepV2 p s with
      | .step st' => CallPushSafeV2 p safetyFn s st' ∧
          execSafeOutcomeStateV2 p safetyFn post (fun _ => False) fuel st'
      | .done out => post out
      | .fault _ => False)
    rw [hStep]
    exact ⟨hSafe, hf⟩⟩

/-- Prepend a non-pushing step (`s'.frames.length ≤ s.frames.length`) onto
`SafeRunsV2` without an explicit `CallPushSafeV2` proof. -/
theorem safeRunsV2_step_le_len {p : Program} {safetyFn : String → Query → Prop}
    {s s' : State} {post : TerminalOut → Prop}
    (hStep : evalStepV2 p s = .step s')
    (hRest : SafeRunsV2 p safetyFn post s')
    (hLe : s'.frames.length ≤ s.frames.length := by exact Nat.le_refl _) :
    SafeRunsV2 p safetyFn post s :=
  safeRunsV2_step hStep (callPushSafeV2_of_le_len hLe) hRest

/-- Conclude `SafeRunsV2` on a terminal `.done out` step. -/
theorem safeRunsV2_done {p : Program} {safetyFn : String → Query → Prop}
    {s : State} {out : TerminalOut} {post : TerminalOut → Prop}
    (hDone : evalStepV2 p s = .done out) (hPost : post out) :
    SafeRunsV2 p safetyFn post s :=
  ⟨1, by
    change (match evalStepV2 p s with
      | .step st' => CallPushSafeV2 p safetyFn s st' ∧ False
      | .done o => post o
      | .fault _ => False)
    rw [hDone]
    exact hPost⟩

/-- Prepend a non-pushing step onto `SafeRunsToV2`. -/
theorem safeRunsToV2_step_le_len {p : Program}
    {safetyFn : String → Query → Prop} {s s' s'' : State}
    (hStep : evalStepV2 p s = .step s')
    (hRest : SafeRunsToV2 p safetyFn s' s'')
    (hLe : s'.frames.length ≤ s.frames.length := by exact Nat.le_refl _) :
    SafeRunsToV2 p safetyFn s s'' :=
  .step hStep (callPushSafeV2_of_le_len hLe) hRest

/-- Transitive composition of `SafeRunsToV2`. -/
theorem safeRunsToV2_trans {p : Program} {safetyFn : String → Query → Prop}
    {s₁ s₂ s₃ : State}
    (h₁ : SafeRunsToV2 p safetyFn s₁ s₂) (h₂ : SafeRunsToV2 p safetyFn s₂ s₃) :
    SafeRunsToV2 p safetyFn s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hStep hSafe _ ih => exact .step hStep hSafe (ih h₂)

/-- Compose a `SafeRunsToV2` prefix with a `SafeRunsV2` continuation. -/
theorem safeRunsToV2_safeRunsV2 {p : Program}
    {safetyFn : String → Query → Prop} {s₁ s₂ : State}
    {post : TerminalOut → Prop}
    (h₁ : SafeRunsToV2 p safetyFn s₁ s₂) (h₂ : SafeRunsV2 p safetyFn post s₂) :
    SafeRunsV2 p safetyFn post s₁ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hStep hSafe _ ih => exact safeRunsV2_step hStep hSafe (ih h₂)

/-- Multi-frame lift of `SafeRunsToV2`: any call-site-safe execution from `s₁`
to `s₂` lifts above an arbitrary ambient caller stack `extra` while preserving
`CallPushSafeV2` at every step. -/
theorem safeRunsToV2_frame_lift {p : Program}
    {safetyFn : String → Query → Prop} {s₁ s₂ : State}
    (extra : List FrameState) (hRun : SafeRunsToV2 p safetyFn s₁ s₂) :
    SafeRunsToV2 p safetyFn (appendFramesV2 extra s₁)
      (appendFramesV2 extra s₂) := by
  induction hRun with
  | refl s => exact .refl (appendFramesV2 extra s)
  | step hStep hSafe _ ih =>
    exact .step (evalStepV2_frame_lift_step hStep)
      (callPushSafeV2_append_frames (frames_ne_nil_of_evalStepV2_step hStep) hSafe)
      ih

/-- Reachability preservation for `execSafeOutcomeStateV2` when `.unsupported`
faults are excluded. -/
theorem execSafeOutcomeStateV2_of_reaches {p : Program}
    {safetyFn : String → Query → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {s₁ s₂ : State} {fuel : Nat}
    (hExec : execSafeOutcomeStateV2 p safetyFn onDone onFault fuel s₁)
    (hReach : ReachesV2 p s₁ s₂)
    (hNoUnsup : ¬ onFault .unsupported) :
    ∃ fuel', execSafeOutcomeStateV2 p safetyFn onDone onFault fuel' s₂ := by
  induction hReach with
  | refl => exact ⟨fuel, hExec⟩
  | @tail sMid sNext _ hStep ih =>
    let ⟨fuel₁, hE₁⟩ := ih
    cases fuel₁ with
    | zero => exact False.elim hE₁
    | succ fuel₂ =>
      change (match evalStepV2 p sMid with
        | .step st' => CallPushSafeV2 p safetyFn sMid st' ∧
            execSafeOutcomeStateV2 p safetyFn onDone onFault fuel₂ st'
        | .done out => onDone out
        | .fault k => onFault k) at hE₁
      have hNe : evalStepV2 p sMid ≠ .fault .unsupported := by
        intro hU
        rw [hU] at hE₁
        exact hNoUnsup hE₁
      have hEval : evalStepV2 p sMid = .step sNext :=
        (stepV2_eq_of_evalStepV2_ne_unsupported hNe hStep).symm
      rw [hEval] at hE₁
      exact ⟨fuel₂, hE₁.2⟩

/-- Derive `Trusted.MirSemantics.CallSiteSafetyV2` directly from a `SafeRunsV2`
derivation starting at the initialized entry state. -/
theorem callSiteSafetyV2_of_safeRunsV2 {p : Program}
    {safetyFn : String → Query → Prop} {q : Query} {s₀ : State}
    {post : TerminalOut → Prop}
    (hInit : initStateV2 p q = .ok s₀)
    (hRuns : SafeRunsV2 p safetyFn post s₀) :
    CallSiteSafetyV2 p safetyFn q := by
  let ⟨fuel, hExec⟩ := hRuns
  intro s₀' s s' hInit' hReach hStep
  rw [hInit] at hInit'
  injection hInit' with hEq0
  subst hEq0
  let ⟨fuel', hE'⟩ := execSafeOutcomeStateV2_of_reaches hExec hReach (fun h => h)
  cases fuel' with
  | zero => exact False.elim hE'
  | succ f' =>
    change (match evalStepV2 p s with
      | .step st' => CallPushSafeV2 p safetyFn s st' ∧
          execSafeOutcomeStateV2 p safetyFn post (fun _ => False) f' st'
      | .done out => post out
      | .fault _ => False) at hE'
    have hNe : evalStepV2 p s ≠ .fault .unsupported := by
      intro hU
      rw [hU] at hE'
      exact hE'
    have hEval : evalStepV2 p s = .step s' :=
      (stepV2_eq_of_evalStepV2_ne_unsupported hNe hStep).symm
    rw [hEval] at hE'
    exact hE'.1

/-- Full adequacy for `SafeRunsV2`: derives `WellFormedV2`, `SatisfiesPostV2`,
`¬ DivergesV2`, a terminating `BehaviorV2` satisfying `post`, AND
`CallSiteSafetyV2`. -/
theorem wellFormed_and_callSiteSafetyV2_of_safeRunsV2 {p : Program}
    {safetyFn : String → Query → Prop} {q : Query} {s₀ : State}
    {post : TerminalOut → Prop}
    (hInit : initStateV2 p q = .ok s₀)
    (hRuns : SafeRunsV2 p safetyFn post s₀) :
    WellFormedV2 p q ∧ SatisfiesPostV2 p q post ∧ ¬ DivergesV2 p q ∧
      (∃ out, BehaviorV2 p q out ∧ post out) ∧
      CallSiteSafetyV2 p safetyFn q := by
  let ⟨fuel, hExec⟩ := execProgV2_of_runsV2 hInit (safeRunsV2_to_runsV2 hRuns)
  let ⟨hSat, hNdiv, hBeh⟩ := wellFormed_and_spec_of_execV2_base p q fuel post hExec
  exact ⟨hSat.1, hSat, hNdiv, hBeh, callSiteSafetyV2_of_safeRunsV2 hInit hRuns⟩

/-- Promote per-query `SafeRunsV2 p specs.safety` derivations directly to
`Trusted.MirSemantics.BodyVerifiedWithCallSafetyV2 p defId body specs`
(handling both `programHasUnsafeCallV2 p = false` and `true`). -/
theorem bodyVerifiedWithCallSafetyV2_of_safeRunsV2 {p : Program}
    {defId : DefId} {body : Body} {specs : SpecsV2}
    (hAt : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hRuns : ∀ q : Query,
      ValidEntryArgsV2 body q →
      (body.isUnsafe = true → specs.safety body.identity q) →
      ∃ s₀, initStateV2 (entryProgForBody p defId) q = .ok s₀ ∧
        SafeRunsV2 p specs.safety (fun _ => True) s₀) :
    BodyVerifiedWithCallSafetyV2 p defId body specs := by
  have hBodyVer : BodyVerifiedV2 p defId body (specs.safety body.identity) := by
    refine ⟨hAt, hAdm, fun q hValid hPre => ?_⟩
    let ⟨s₀, hInit, hRun⟩ := hRuns q hValid hPre
    exact wellFormedV2_of_runsV2 hInit
      (safeRunsV2_to_runsV2 (safeRunsV2_entryProgForBody_iff.mpr hRun))
  unfold BodyVerifiedWithCallSafetyV2
  cases programHasUnsafeCallV2 p with
  | false => exact hBodyVer
  | true =>
    refine ⟨hBodyVer, fun q hValid hPre => ?_⟩
    let ⟨s₀, hInit, hRun⟩ := hRuns q hValid hPre
    exact callSiteSafetyV2_of_safeRunsV2 hInit
      (safeRunsV2_entryProgForBody_iff.mpr hRun)

/-! ## Part V: Modular Single-Frame Callee Summaries (`SafeCallSummaryV2`) -/

/-- Single-frame return checkpoint for callee `callee`: the active frame is at a
non-cleanup `.return_` terminator with return value `r` in `_0`, deallocating
its locals yields `memD` in which `r` passes the Profile v2 return validity and
disjointness checks, and `R r memD` holds. No caller stack appears in this
predicate; callers obtain multi-frame runs via `safeRunsToV2_frame_lift`. -/
@[expose] def CalleeAtReturnV2 (p : Program) (callee : DefId)
    (retDst? : Option Place) (retTarget? : Option BasicBlockId)
    (cm : CallerMemory) (R : Val → MemoryState → Prop) (s : State) : Prop :=
  ∃ (frame : FrameState) (body : Body) (bb : BasicBlock) (retTy : MirTy)
    (r : Val) (memD : MemoryState),
    s = stateV2 frame cm s.mem ∧
    frame.retDst? = retDst? ∧ frame.retTarget? = retTarget? ∧
    activeFrameBody p frame = some body ∧
    Trusted.MirSemantics.getElem? p.bodies callee = some body ∧
    Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb ∧
    Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none ∧
    Nat.beq frame.stmtIdx bb.statements.length = true ∧
    bb.terminator = .return_ ∧ bb.cleanup = false ∧
    Trusted.MirSemantics.getElem? body.locals 0 = some retTy ∧
    Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some r)) ∧
    deallocateFrameLocalsV2 s.mem frame.locals = .ok memD ∧
    (if !tyHasDynV2 retTy then refsValidInMem memD retTy r
     else refsValidInMemWithVTables body.vtables memD retTy r) = true ∧
    spansPairwiseDisjoint
      (if !tyHasDynV2 retTy then valueAccessSpans memD retTy r
       else valueAccessSpansWithVTables body.vtables memD retTy r) = true ∧
    R r memD

/-- Stack-independent, call-site-safe modular summary of `callee`: from its
single-frame entry state on any `(args, m)` satisfying `P args m`, `callee`
executes call-site-safely to a return checkpoint satisfying `Q args m`. -/
@[expose] def SafeCallSummaryV2 (p : Program)
    (safetyFn : String → Query → Prop) (callee : DefId)
    (P : List Val → MemoryState → Prop)
    (Q : List Val → MemoryState → Val → MemoryState → Prop) : Prop :=
  ∀ (calleeBody : Body) (args : List Val) (m : MemoryState)
    (retDst? : Option Place) (retTarget? : Option BasicBlockId)
    (cm : CallerMemory),
    Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody →
    P args m →
    ∃ sRet,
      SafeRunsToV2 p safetyFn
        (stateV2
          (callFrameV2 callee 0 0
            (initLocalsLoop calleeBody args 0 calleeBody.locals)
            retDst? retTarget?)
          cm m)
        sRet ∧
      CalleeAtReturnV2 p callee retDst? retTarget? cm (Q args m) sRet

private theorem evalStepV2_returnToCaller_of_atReturn {p : Program}
    {callee : DefId} {caller : FrameState} {rest : List FrameState}
    {cm : CallerMemory} {dst : Place} {t : BasicBlockId}
    {callerBody : Body} {callerBb : BasicBlock} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction} {R : Val → MemoryState → Prop} {sRet : State}
    (hAt : CalleeAtReturnV2 p callee (some dst) (some t) cm R sRet)
    (hCallerBody : activeFrameBody p caller = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true) :
    ∃ r memD, R r memD ∧
      ∀ locals2 mem2,
        writePlaceV2 callerBody.locals caller.locals memD dst dstTy r =
          .ok (locals2, mem2) →
        evalStepV2 p (appendFramesV2 (caller :: rest) sRet) =
          .step (stackStateV2
            ({ caller with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest)
            cm mem2) := by
  let ⟨frame, body, bb, retTy, r, memD, hSt, hDst, hTgt, hBody, _,
    hBB, hStmt, hEnd, hTerm, hClean, hRetTy, hRetSlot, hDealloc, hRefs,
    hSpans, hR⟩ := hAt
  refine ⟨r, memD, hR, fun locals2 mem2 hWr => ?_⟩
  rw [hSt]
  change evalStepV2 p (stackStateV2 (frame :: caller :: rest) cm sRet.mem) = _
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hEnd, hTerm]
  dsimp only
  unfold evalReturnToCallerV2
  rw [ite_bool_false hClean, hRetTy]
  dsimp only
  rw [hRetSlot]
  dsimp only
  rw [hDealloc]
  dsimp only
  rw [ite_bool_false
      (b := (!(if !tyHasDynV2 retTy then refsValidInMem memD retTy r
          else refsValidInMemWithVTables body.vtables memD retTy r) ||
        !spansPairwiseDisjoint
          (if !tyHasDynV2 retTy then valueAccessSpans memD retTy r
           else valueAccessSpansWithVTables body.vtables memD retTy r)))
      (by rw [hRefs, hSpans]; rfl), hDst, hTgt]
  dsimp only
  rw [hCallerBody]; dsimp only; rw [hCallerBB]; dsimp only
  rw [hCallerTerm]; dsimp only; rw [hDstTy]; dsimp only
  rw [ite_bool_false (b := (!Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty)) (by rw [hCallerEnd, hProj]; rfl), hWr]

/-- Modular call composition for `SafeRunsToV2`: steps across a `.call`
terminator by (1) discharging `CallPushSafeV2` on the call-push step from
`hSafety`, (2) frame-lifting `hSummary`'s single-frame `SafeRunsToV2` run onto
`caller1 :: rest` via `safeRunsToV2_frame_lift`, and (3) popping the callee
frame via `evalReturnToCallerV2` (whose `CallPushSafeV2` holds automatically
because stack depth decreases). -/
theorem safeRunsToV2_call_of_summary {p : Program}
    {safetyFn : String → Query → Prop}
    {caller caller1 : FrameState} {rest : List FrameState}
    {cm : CallerMemory} {mem mem1 : MemoryState}
    {callee : DefId} {calleeBody callerBody : Body} {callerBb : BasicBlock}
    {args : List Val} {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction}
    {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    {sEnd : State}
    (hSummary : SafeCallSummaryV2 p safetyFn callee P Q)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hArgLen : args.length = calleeBody.argumentCount)
    (hBound : calleeBody.argumentCount < calleeBody.locals.length)
    (hPre : P args mem1)
    (hSafety : calleeBody.isUnsafe = true →
      safetyFn calleeBody.identity { args := args, callerMem := ⟨mem1.allocations⟩ })
    (hCall : evalStepV2 p (stackStateV2 (caller :: rest) cm mem) =
      .step (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          (some dst) (some t) :: caller1 :: rest)
        cm mem1))
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hCont : ∀ r memD, Q args mem1 r memD → ∃ locals2 mem2,
      writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
        .ok (locals2, mem2) ∧
      SafeRunsToV2 p safetyFn
        (stackStateV2
          ({ caller1 with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest)
          cm mem2)
        sEnd) :
    SafeRunsToV2 p safetyFn (stackStateV2 (caller :: rest) cm mem) sEnd := by
  let ⟨sRet, hCalleeRun, hAt⟩ :=
    hSummary calleeBody args mem1 (some dst) (some t) cm hCallee hPre
  let ⟨r, memD, hQ, hRetStep⟩ :=
    evalStepV2_returnToCaller_of_atReturn (rest := rest) hAt hCallerBody
      hCallerBB hCallerTerm hDstTy hCallerEnd hProj
  let ⟨locals2, mem2, hWr, hRest⟩ := hCont r memD hQ
  have hPushSafe : CallPushSafeV2 p safetyFn
      (stackStateV2 (caller :: rest) cm mem)
      (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          (some dst) (some t) :: caller1 :: rest)
        cm mem1) :=
    callPushSafeV2_of_initLocals rfl hCallee rfl hArgLen hBound hSafety
  have hLifted : SafeRunsToV2 p safetyFn
      (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          (some dst) (some t) :: caller1 :: rest)
        cm mem1)
      (appendFramesV2 (caller1 :: rest) sRet) :=
    safeRunsToV2_frame_lift (caller1 :: rest) hCalleeRun
  have hRetLen :
      ({ caller1 with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest).length ≤
        (appendFramesV2 (caller1 :: rest) sRet).frames.length := by
    let ⟨frame, _, _, _, _, _, hSt, _⟩ := hAt
    rw [hSt]
    exact Nat.le_succ (rest.length + 1)
  exact .step hCall hPushSafe
    (safeRunsToV2_trans hLifted
      (safeRunsToV2_step_le_len (hRetStep locals2 mem2 hWr) hRest hRetLen))

/-- Modular call composition for `SafeRunsV2`. -/
theorem safeRunsV2_call_of_summary {p : Program}
    {safetyFn : String → Query → Prop}
    {caller caller1 : FrameState} {rest : List FrameState}
    {cm : CallerMemory} {mem mem1 : MemoryState}
    {callee : DefId} {calleeBody callerBody : Body} {callerBb : BasicBlock}
    {args : List Val} {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction}
    {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    {post : TerminalOut → Prop}
    (hSummary : SafeCallSummaryV2 p safetyFn callee P Q)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hArgLen : args.length = calleeBody.argumentCount)
    (hBound : calleeBody.argumentCount < calleeBody.locals.length)
    (hPre : P args mem1)
    (hSafety : calleeBody.isUnsafe = true →
      safetyFn calleeBody.identity { args := args, callerMem := ⟨mem1.allocations⟩ })
    (hCall : evalStepV2 p (stackStateV2 (caller :: rest) cm mem) =
      .step (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          (some dst) (some t) :: caller1 :: rest)
        cm mem1))
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hCont : ∀ r memD, Q args mem1 r memD → ∃ locals2 mem2,
      writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
        .ok (locals2, mem2) ∧
      SafeRunsV2 p safetyFn post
        (stackStateV2
          ({ caller1 with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest)
          cm mem2)) :
    SafeRunsV2 p safetyFn post (stackStateV2 (caller :: rest) cm mem) := by
  let ⟨sRet, hCalleeRun, hAt⟩ :=
    hSummary calleeBody args mem1 (some dst) (some t) cm hCallee hPre
  let ⟨r, memD, hQ, hRetStep⟩ :=
    evalStepV2_returnToCaller_of_atReturn (rest := rest) hAt hCallerBody
      hCallerBB hCallerTerm hDstTy hCallerEnd hProj
  let ⟨locals2, mem2, hWr, hRest⟩ := hCont r memD hQ
  have hPushSafe : CallPushSafeV2 p safetyFn
      (stackStateV2 (caller :: rest) cm mem)
      (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          (some dst) (some t) :: caller1 :: rest)
        cm mem1) :=
    callPushSafeV2_of_initLocals rfl hCallee rfl hArgLen hBound hSafety
  have hLifted : SafeRunsToV2 p safetyFn
      (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          (some dst) (some t) :: caller1 :: rest)
        cm mem1)
      (appendFramesV2 (caller1 :: rest) sRet) :=
    safeRunsToV2_frame_lift (caller1 :: rest) hCalleeRun
  have hRetLen :
      ({ caller1 with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest).length ≤
        (appendFramesV2 (caller1 :: rest) sRet).frames.length := by
    let ⟨frame, _, _, _, _, _, hSt, _⟩ := hAt
    rw [hSt]
    exact Nat.le_succ (rest.length + 1)
  exact safeRunsV2_step hCall hPushSafe
    (safeRunsToV2_safeRunsV2 hLifted
      (safeRunsV2_step_le_len (hRetStep locals2 mem2 hWr) hRest hRetLen))

/-- Convert a root-level `CalleeAtReturnV2` checkpoint into a terminal
`.done (.returned ...)` step of `evalStepV2`. -/
theorem evalStepV2_root_return_of_atReturn {p : Program} {callee : DefId}
    {cm : CallerMemory} {R : Val → MemoryState → Prop} {sRet : State}
    (hAt : CalleeAtReturnV2 p callee none none cm R sRet)
    (hRootCheck : ∀ (frame : FrameState) (body : Body) (retTy : MirTy)
      (r : Val) (memD : MemoryState),
      Trusted.MirSemantics.getElem? p.bodies callee = some body →
      Trusted.MirSemantics.getElem? body.locals 0 = some retTy →
      Trusted.MirSemantics.getElem? frame.locals 0 = some (.immediate (some r)) →
      deallocateFrameLocalsV2 sRet.mem frame.locals = .ok memD →
      R r memD →
      hasEscapingRodataPtr cm sRet.mem retTy r = false ∧
      refsStayInCallerMem cm retTy r = true ∧
      (if !tyHasDynV2 retTy then refsValidInMem sRet.mem retTy r
       else refsValidInMemWithVTables body.vtables sRet.mem retTy r) = true ∧
      spansPairwiseDisjoint
        (if !tyHasDynV2 retTy then valueAccessSpans sRet.mem retTy r
         else valueAccessSpansWithVTables body.vtables sRet.mem retTy r) = true) :
    ∃ (frame : FrameState) (r : Val) (memD : MemoryState),
      R r memD ∧
      evalStepV2 p sRet =
        .done (.returned
          ⟨r, extractReturnMemoryV2 cm sRet.mem frame.locals⟩) := by
  let ⟨frame, body, bb, retTy, r, memD, hSt, _, _, hBody, hAtB,
    hBB, hStmt, hEnd, hTerm, hClean, hRetTy, hRetSlot, hDealloc, _, _, hR⟩ := hAt
  let ⟨hNoRo, hStay, hRefs, hSpans⟩ :=
    hRootCheck frame body retTy r memD hAtB hRetTy hRetSlot hDealloc hR
  refine ⟨frame, r, memD, hR, ?_⟩
  rw [hSt]
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hEnd, hTerm]
  dsimp only
  unfold evalTerminatorV2
  rw [hTerm, ite_bool_false hClean, hRetTy]
  dsimp only
  rw [hRetSlot]
  dsimp only
  rw [ite_bool_false hNoRo,
    ite_bool_false (b := (!refsStayInCallerMem cm retTy r ||
        !(if !tyHasDynV2 retTy then refsValidInMem sRet.mem retTy r
          else refsValidInMemWithVTables body.vtables sRet.mem retTy r) ||
        !spansPairwiseDisjoint
          (if !tyHasDynV2 retTy then valueAccessSpans sRet.mem retTy r
           else valueAccessSpansWithVTables body.vtables sRet.mem retTy r)))
      (by rw [hStay, hRefs, hSpans]; rfl)]

/-- Promote a single-frame `SafeCallSummaryV2` directly to
`BodyVerifiedWithCallSafetyV2` without re-proving the body's execution. -/
theorem bodyVerifiedWithCallSafetyV2_of_summary {p : Program}
    {defId : DefId} {body : Body} {specs : SpecsV2}
    {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    (hAt : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hSummary : SafeCallSummaryV2 p specs.safety defId P Q)
    (hEntryPre : ∀ q : Query,
      ValidEntryArgsV2 body q →
      (body.isUnsafe = true → specs.safety body.identity q) →
      P q.args (entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args))
    (hRootCheck : ∀ (q : Query) (sRet : State) (frame : FrameState)
      (retTy : MirTy) (r : Val) (memD : MemoryState),
      ValidEntryArgsV2 body q →
      (body.isUnsafe = true → specs.safety body.identity q) →
      Trusted.MirSemantics.getElem? body.locals 0 = some retTy →
      Trusted.MirSemantics.getElem? frame.locals 0 = some (.immediate (some r)) →
      deallocateFrameLocalsV2 sRet.mem frame.locals = .ok memD →
      Q q.args (entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args) r memD →
      hasEscapingRodataPtr q.callerMem sRet.mem retTy r = false ∧
      refsStayInCallerMem q.callerMem retTy r = true ∧
      (if !tyHasDynV2 retTy then refsValidInMem sRet.mem retTy r
       else refsValidInMemWithVTables body.vtables sRet.mem retTy r) = true ∧
      spansPairwiseDisjoint
        (if !tyHasDynV2 retTy then valueAccessSpans sRet.mem retTy r
         else valueAccessSpansWithVTables body.vtables sRet.mem retTy r) = true) :
    BodyVerifiedWithCallSafetyV2 p defId body specs := by
  refine bodyVerifiedWithCallSafetyV2_of_safeRunsV2 hAt hAdm (fun q hValid hPre => ?_)
  have hInit :
      initStateV2 (entryProgForBody p defId) q =
        .ok (stateV2
          (frameV2 defId 0 0 (initLocalsLoop body q.args 0 body.locals))
          q.callerMem
          (entryMemoryForArgsV2 q.callerMem
            ((body.locals.drop 1).take body.argumentCount) q.args)) :=
    BodyCtx.initStateV2_ok_frameV2_forArgs ⟨p, defId, body⟩ hAt hAdm hValid
  refine ⟨_, hInit, ?_⟩
  let m0 := entryMemoryForArgsV2 q.callerMem
    ((body.locals.drop 1).take body.argumentCount) q.args
  let ⟨sRet, hRun, hAtRet⟩ :=
    hSummary body q.args m0 none none q.callerMem hAt (hEntryPre q hValid hPre)
  let ⟨_, _, _, _, hDone⟩ :=
    evalStepV2_root_return_of_atReturn hAtRet
      (fun frame b' retTy r memD hB hRetTy hSlot hDealloc hQ => by
        rw [hAt] at hB
        injection hB with hEq
        subst hEq
        exact hRootCheck q sRet frame retTy r memD hValid hPre hRetTy hSlot hDealloc hQ)
  exact safeRunsToV2_safeRunsV2 hRun (safeRunsV2_done hDone True.intro)

/-! ## Part VI: Step-Indexed Execution & Mutual-Recursion Soundness -/

/-- Step-indexed call-site-safe execution predicate: every execution of at most
`n` steps from `s` before reaching checkpoint `stop` never faults, satisfies
`CallPushSafeV2 p safetyFn` on every step, and satisfies `post` on any
terminal `.done out` outcome. -/
@[expose] def SafeWithinV2 (p : Program) (safetyFn : String → Query → Prop)
    (stop : State → Prop) (post : TerminalOut → Prop)
    (n : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop)
    (fun _ => True)
    (fun _ ih st =>
      stop st ∨
      match evalStepV2 p st with
      | .step st' => CallPushSafeV2 p safetyFn st st' ∧ ih st'
      | .done out => post out
      | .fault _ => False)
    n s

/-- `SafeWithinV2` ignores `p.entryDefId`. The statement is pointwise
because equating the two predicates as functions would need `funext` (see
Part I). -/
theorem safeWithinV2_entryProgForBody {p : Program} {defId : DefId}
    {safetyFn : String → Query → Prop} {stop : State → Prop}
    {post : TerminalOut → Prop} :
    ∀ (n : Nat) (s : State),
      SafeWithinV2 (entryProgForBody p defId) safetyFn stop post n s =
        SafeWithinV2 p safetyFn stop post n s
  | 0, _ => rfl
  | n + 1, s => by
    change (stop s ∨ match evalStepV2 (entryProgForBody p defId) s with
      | .step st' => CallPushSafeV2 p safetyFn s st' ∧
          SafeWithinV2 (entryProgForBody p defId) safetyFn stop post n st'
      | .done out => post out
      | .fault _ => False) =
      (stop s ∨ match evalStepV2 p s with
        | .step st' => CallPushSafeV2 p safetyFn s st' ∧
            SafeWithinV2 p safetyFn stop post n st'
        | .done out => post out
        | .fault _ => False)
    rw [evalStepV2_entryProgForBody]
    cases evalStepV2 p s with
    | step st' =>
      dsimp only
      rw [safeWithinV2_entryProgForBody n st']
    | done _ => rfl
    | fault _ => rfl

/-- `SafeWithinV2` holds trivially at budget `0`. -/
theorem safeWithinV2_zero (p : Program) (safetyFn : String → Query → Prop)
    (stop : State → Prop) (post : TerminalOut → Prop) (s : State) :
    SafeWithinV2 p safetyFn stop post 0 s :=
  True.intro

/-- A checkpoint state satisfies `SafeWithinV2` at every budget. -/
theorem safeWithinV2_stop {p : Program} {safetyFn : String → Query → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop}
    {n : Nat} {s : State} (h : stop s) :
    SafeWithinV2 p safetyFn stop post n s := by
  cases n with
  | zero => exact True.intro
  | succ _ => exact Or.inl h

/-- Extend `SafeWithinV2` backwards across one call-site-safe step (consuming
one budget unit: `n` -> `n + 1`). -/
theorem safeWithinV2_step {p : Program} {safetyFn : String → Query → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop}
    {n : Nat} {s s' : State}
    (hStep : evalStepV2 p s = .step s')
    (hSafe : CallPushSafeV2 p safetyFn s s')
    (hNext : SafeWithinV2 p safetyFn stop post n s') :
    SafeWithinV2 p safetyFn stop post (n + 1) s := by
  refine Or.inr ?_
  rw [hStep]
  exact ⟨hSafe, hNext⟩

/-- Extend `SafeWithinV2` backwards across a non-pushing step. -/
theorem safeWithinV2_step_le_len {p : Program}
    {safetyFn : String → Query → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop}
    {n : Nat} {s s' : State}
    (hStep : evalStepV2 p s = .step s')
    (hNext : SafeWithinV2 p safetyFn stop post n s')
    (hLe : s'.frames.length ≤ s.frames.length := by exact Nat.le_refl _) :
    SafeWithinV2 p safetyFn stop post (n + 1) s :=
  safeWithinV2_step hStep (callPushSafeV2_of_le_len hLe) hNext

/-- Terminal `.done out` introduction for `SafeWithinV2`. -/
theorem safeWithinV2_done {p : Program} {safetyFn : String → Query → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop}
    {n : Nat} {s : State} {out : TerminalOut}
    (hDone : evalStepV2 p s = .done out) (hPost : post out) :
    SafeWithinV2 p safetyFn stop post (n + 1) s := by
  refine Or.inr ?_
  rw [hDone]
  exact hPost

/-- Budget antitonicity: `SafeWithinV2` at budget `n` implies `SafeWithinV2`
at any smaller budget `m ≤ n`. -/
theorem safeWithinV2_anti {p : Program} {safetyFn : String → Query → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop} :
    ∀ {m n : Nat} {s : State},
      m ≤ n →
      SafeWithinV2 p safetyFn stop post n s →
      SafeWithinV2 p safetyFn stop post m s
  | 0, _, _, _, _ => True.intro
  | _ + 1, 0, _, hLe, _ => False.elim (Nat.not_succ_le_zero _ hLe)
  | m + 1, n + 1, s, hLe, h => by
    cases h with
    | inl hStop => exact Or.inl hStop
    | inr hStep =>
      refine Or.inr ?_
      revert hStep
      cases evalStepV2 p s with
      | step st' =>
        intro hPair
        exact ⟨hPair.1, safeWithinV2_anti (Nat.le_of_succ_le_succ hLe) hPair.2⟩
      | done out => intro hP; exact hP
      | fault _ => intro hF; exact hF

/-- Covariant rule of consequence for `SafeWithinV2`. -/
theorem safeWithinV2_mono {p : Program} {safetyFn : String → Query → Prop}
    {stop₁ stop₂ : State → Prop} {post₁ post₂ : TerminalOut → Prop}
    (hStop : ∀ s, stop₁ s → stop₂ s)
    (hPost : ∀ o, post₁ o → post₂ o) :
    ∀ {n : Nat} {s : State},
      SafeWithinV2 p safetyFn stop₁ post₁ n s →
      SafeWithinV2 p safetyFn stop₂ post₂ n s
  | 0, _, _ => True.intro
  | n + 1, s, h => by
    cases h with
    | inl hs => exact Or.inl (hStop s hs)
    | inr hr =>
      refine Or.inr ?_
      revert hr
      cases evalStepV2 p s with
      | step st' =>
        intro hPair
        exact ⟨hPair.1, safeWithinV2_mono hStop hPost hPair.2⟩
      | done out => intro hP; exact hPost out hP
      | fault _ => intro hF; exact hF

/-- Step-indexed sequential composition of checkpoints. -/
theorem safeWithinV2_bind {p : Program} {safetyFn : String → Query → Prop}
    {mid stop : State → Prop} {post : TerminalOut → Prop} :
    ∀ {n : Nat} {s : State},
      SafeWithinV2 p safetyFn mid post n s →
      (∀ m s', m ≤ n → mid s' → SafeWithinV2 p safetyFn stop post m s') →
      SafeWithinV2 p safetyFn stop post n s
  | 0, _, _, _ => True.intro
  | n + 1, s, hFirst, hCont => by
    cases hFirst with
    | inl hMid => exact hCont (n + 1) s (Nat.le_refl _) hMid
    | inr hStep =>
      refine Or.inr ?_
      revert hStep
      cases evalStepV2 p s with
      | step st' =>
        intro hPair
        exact ⟨hPair.1,
          safeWithinV2_bind hPair.2
            (fun m s' hm hM =>
              hCont m s' (Nat.le_trans hm (Nat.le_succ n)) hM)⟩
      | done out => intro hP; exact hP
      | fault _ => intro hF; exact hF

/-- Multi-frame lifting for `SafeWithinV2`: lifts a sub-stack execution that
does not terminate early (`onDone = False`) above any ambient caller stack
`extra` at the exact same step budget `n`. -/
theorem safeWithinV2_frame_lift {p : Program}
    {safetyFn : String → Query → Prop} {stop : State → Prop}
    (extra : List FrameState) :
    ∀ {n : Nat} {s : State},
      SafeWithinV2 p safetyFn stop (fun _ => False) n s →
      SafeWithinV2 p safetyFn
        (fun st => ∃ sRet, stop sRet ∧ st = appendFramesV2 extra sRet)
        (fun _ => False) n (appendFramesV2 extra s)
  | 0, _, _ => True.intro
  | n + 1, s, h => by
    cases h with
    | inl hStop => exact Or.inl ⟨s, hStop, rfl⟩
    | inr hStep =>
      revert hStep
      cases hEv : evalStepV2 p s with
      | step st' =>
        intro hPair
        exact safeWithinV2_step
          (evalStepV2_frame_lift_step hEv)
          (callPushSafeV2_append_frames (frames_ne_nil_of_evalStepV2_step hEv) hPair.1)
          (safeWithinV2_frame_lift extra hPair.2)
      | done _ => intro hF; exact False.elim hF
      | fault _ => intro hF; exact False.elim hF

/-- Transport `SafeWithinV2` forward along `ReachesV2` when `stop = False`. -/
private theorem safeWithinV2_of_reaches {p : Program}
    {safetyFn : String → Query → Prop} {post : TerminalOut → Prop}
    {s₁ s₂ : State}
    (hAll : ∀ n, SafeWithinV2 p safetyFn (fun _ => False) post n s₁)
    (hReach : ReachesV2 p s₁ s₂) :
    ∀ n, SafeWithinV2 p safetyFn (fun _ => False) post n s₂ := by
  induction hReach with
  | refl => exact hAll
  | @tail sMid sNext _ hStep ih =>
    intro n
    have hNext := ih (n + 1)
    cases hNext with
    | inl hF => exact False.elim hF
    | inr hEv =>
      have hNe : evalStepV2 p sMid ≠ .fault .unsupported := by
        intro hU
        rw [hU] at hEv
        exact hEv
      have hEq : evalStepV2 p sMid = .step sNext :=
        (stepV2_eq_of_evalStepV2_ne_unsupported hNe hStep).symm
      rw [hEq] at hEv
      exact hEv.2

/-- Adequacy of `SafeWithinV2`: proving
`SafeWithinV2 p safetyFn False post n s₀` for every `n : Nat` establishes
`WellFormedV2`, `SatisfiesPostV2`, AND `CallSiteSafetyV2` (even for diverging
mutually recursive programs). -/
theorem wellFormed_and_callSiteSafetyV2_of_safeWithinV2 {p : Program}
    {safetyFn : String → Query → Prop} {q : Query} {s₀ : State}
    {post : TerminalOut → Prop}
    (hInit : initStateV2 p q = .ok s₀)
    (hAll : ∀ n, SafeWithinV2 p safetyFn (fun _ => False) post n s₀) :
    WellFormedV2 p q ∧ SatisfiesPostV2 p q post ∧ CallSiteSafetyV2 p safetyFn q := by
  have hWf : WellFormedV2 p q := by
    refine ⟨⟨s₀, hInit, fun s _ => ⟨0, validChoiceV2_zero p s⟩⟩, ?_⟩
    intro k hFault
    unfold ReachesResultV2 at hFault
    rw [hInit] at hFault
    let ⟨s, hReach, hSt⟩ := hFault
    have h1 := safeWithinV2_of_reaches hAll hReach 1
    cases h1 with
    | inl hF => exact False.elim hF
    | inr hEv =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by
        intro hU; rw [hU] at hEv; exact hEv
      have hEq : evalStepV2 p s = .fault k :=
        (stepV2_eq_of_evalStepV2_ne_unsupported hNe hSt).symm
      rw [hEq] at hEv
      exact hEv
  have hSat : SatisfiesPostV2 p q post := by
    refine ⟨hWf, fun out hB => ?_⟩
    unfold BehaviorV2 ReachesResultV2 at hB
    rw [hInit] at hB
    let ⟨s, hReach, hSt⟩ := hB
    have h1 := safeWithinV2_of_reaches hAll hReach 1
    cases h1 with
    | inl hF => exact False.elim hF
    | inr hEv =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by
        intro hU; rw [hU] at hEv; exact hEv
      have hEq : evalStepV2 p s = .done out :=
        (stepV2_eq_of_evalStepV2_ne_unsupported hNe hSt).symm
      rw [hEq] at hEv
      exact hEv
  have hCss : CallSiteSafetyV2 p safetyFn q := by
    intro s₀' s s' hInit' hReach hSt
    rw [hInit] at hInit'
    injection hInit' with hEq0
    subst hEq0
    have h1 := safeWithinV2_of_reaches hAll hReach 1
    cases h1 with
    | inl hF => exact False.elim hF
    | inr hEv =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by
        intro hU; rw [hU] at hEv; exact hEv
      have hEq : evalStepV2 p s = .step s' :=
        (stepV2_eq_of_evalStepV2_ne_unsupported hNe hSt).symm
      rw [hEq] at hEv
      exact hEv.1
  exact ⟨hWf, hSat, hCss⟩

/-- Step-indexed single-frame callee summary at step budget `n`: every
execution of `callee` for up to `n` steps from its single-frame entry state
reaches `CalleeAtReturnV2` with `Q args m` without faulting or violating
`CallPushSafeV2`. -/
@[expose] def StepIndexedCallSummaryV2 (p : Program)
    (safetyFn : String → Query → Prop) (callee : DefId)
    (P : List Val → MemoryState → Prop)
    (Q : List Val → MemoryState → Val → MemoryState → Prop)
    (n : Nat) : Prop :=
  ∀ (calleeBody : Body) (args : List Val) (m : MemoryState)
    (retDst? : Option Place) (retTarget? : Option BasicBlockId)
    (cm : CallerMemory),
    Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody →
    P args m →
    SafeWithinV2 p safetyFn
      (CalleeAtReturnV2 p callee retDst? retTarget? cm (Q args m))
      (fun _ => False) n
      (stateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          retDst? retTarget?)
        cm m)

/-- Step-indexed modular call composition at budget `n + 1`: the caller's
`.call` step consumes 1 budget unit (dropping `n + 1` to `n`), allowing
mutually recursive callees to be invoked via their budget-`n` induction
hypothesis without circularity! -/
theorem safeWithinV2_call_of_summary {p : Program}
    {safetyFn : String → Query → Prop}
    {caller caller1 : FrameState} {rest : List FrameState}
    {cm : CallerMemory} {mem mem1 : MemoryState}
    {callee : DefId} {calleeBody callerBody : Body} {callerBb : BasicBlock}
    {args : List Val} {dst : Place} {t : BasicBlockId} {dstTy : MirTy}
    {cargs : List Operand} {cdst : Place} {ctarget : Option BasicBlockId}
    {cunwind : UnwindAction}
    {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    {stop : State → Prop} {post : TerminalOut → Prop} {n : Nat}
    (hSummary : StepIndexedCallSummaryV2 p safetyFn callee P Q n)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hArgLen : args.length = calleeBody.argumentCount)
    (hBound : calleeBody.argumentCount < calleeBody.locals.length)
    (hPre : P args mem1)
    (hSafety : calleeBody.isUnsafe = true →
      safetyFn calleeBody.identity { args := args, callerMem := ⟨mem1.allocations⟩ })
    (hCall : evalStepV2 p (stackStateV2 (caller :: rest) cm mem) =
      .step (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          (some dst) (some t) :: caller1 :: rest)
        cm mem1))
    (hCallerBody : activeFrameBody p caller1 = some callerBody)
    (hCallerBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller1.blockIdx = some callerBb)
    (hCallerTerm : callerBb.terminator = .call callee cargs cdst ctarget
      cunwind)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerEnd : Nat.beq caller1.stmtIdx callerBb.statements.length = true)
    (hProj : dst.projection.isEmpty = true)
    (hCont : ∀ (k : Nat) (r : Val) (memD : MemoryState),
      k < n → Q args mem1 r memD →
      ∃ locals2 mem2,
        writePlaceV2 callerBody.locals caller1.locals memD dst dstTy r =
          .ok (locals2, mem2) ∧
        SafeWithinV2 p safetyFn stop post k
          (stackStateV2
            ({ caller1 with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest)
            cm mem2)) :
    SafeWithinV2 p safetyFn stop post (n + 1)
      (stackStateV2 (caller :: rest) cm mem) := by
  have hPushSafe : CallPushSafeV2 p safetyFn
      (stackStateV2 (caller :: rest) cm mem)
      (stackStateV2
        (callFrameV2 callee 0 0
          (initLocalsLoop calleeBody args 0 calleeBody.locals)
          (some dst) (some t) :: caller1 :: rest)
        cm mem1) :=
    callPushSafeV2_of_initLocals rfl hCallee rfl hArgLen hBound hSafety
  refine safeWithinV2_step hCall hPushSafe ?_
  have hLifted :=
    safeWithinV2_frame_lift (caller1 :: rest)
      (hSummary calleeBody args mem1 (some dst) (some t) cm hCallee hPre)
  have hLiftedPost :=
    safeWithinV2_mono (post₂ := post) (fun _ h => h)
      (fun _ hF => False.elim hF) hLifted
  refine safeWithinV2_bind hLiftedPost (fun m sLifted hm hMid => ?_)
  let ⟨sRet, hAt, hEqLifted⟩ := hMid
  subst hEqLifted
  cases m with
  | zero => exact True.intro
  | succ k =>
    let ⟨r, memD, hQ, hRetStep⟩ :=
      evalStepV2_returnToCaller_of_atReturn (rest := rest) hAt hCallerBody
        hCallerBB hCallerTerm hDstTy hCallerEnd hProj
    have hkLt : k < n := hm
    let ⟨locals2, mem2, hWr, hRest⟩ := hCont k r memD hkLt hQ
    have hRetLen :
        ({ caller1 with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest).length ≤
          (appendFramesV2 (caller1 :: rest) sRet).frames.length := by
      let ⟨frame, _, _, _, _, _, hSt, _⟩ := hAt
      rw [hSt]
      exact Nat.le_succ (rest.length + 1)
    exact safeWithinV2_step_le_len (hRetStep locals2 mem2 hWr) hRest hRetLen

/-- Per-function contract entry for a mutually recursive SCC table. -/
structure CalleeContractV2 where
  pre : List Val → MemoryState → Prop
  post : List Val → MemoryState → Val → MemoryState → Prop

/-- Step-indexed mutual-recursion soundness principle (strong induction on the
step budget `n : Nat`): if, for every budget `n`, assuming every callee `d`
satisfies its `StepIndexedCallSummaryV2` at all budgets `k ≤ n` suffices to
establish every callee `d` at budget `n + 1`, then every callee satisfies its
`StepIndexedCallSummaryV2` at every budget `n : Nat`.

Sound for both terminating and diverging mutually recursive `unsafe fn` SCCs
because each `.call` step strictly consumes one step budget unit (`n + 1 → n`),
eliminating circularity without a termination measure. -/
theorem stepIndexed_mutual_soundness {p : Program}
    {safetyFn : String → Query → Prop}
    (contracts : DefId → CalleeContractV2)
    (hStep : ∀ n : Nat,
      (∀ (k : Nat) (d : DefId), k ≤ n →
        StepIndexedCallSummaryV2 p safetyFn d
          (contracts d).pre (contracts d).post k) →
      ∀ d : DefId,
        StepIndexedCallSummaryV2 p safetyFn d
          (contracts d).pre (contracts d).post (n + 1)) :
    ∀ (n : Nat) (d : DefId),
      StepIndexedCallSummaryV2 p safetyFn d
        (contracts d).pre (contracts d).post n := by
  have hStrong : ∀ n k d, k ≤ n →
      StepIndexedCallSummaryV2 p safetyFn d
        (contracts d).pre (contracts d).post k := by
    intro n
    induction n with
    | zero =>
      intro k d hk
      rw [nat_eq_zero_of_le_zero hk]
      intro _ _ _ _ _ _ _ _
      exact True.intro
    | succ n ih =>
      intro k d hk
      cases nat_lt_or_ge k (n + 1) with
      | inl hLt => exact ih k d (Nat.le_of_lt_succ hLt)
      | inr hGe =>
        have hEq : k = n + 1 := nat_le_antisymm hk hGe
        subst hEq
        exact hStep n ih d
  exact fun n d => hStrong n n d (Nat.le_refl n)

/-- Promote a step-indexed `StepIndexedCallSummaryV2` (proved for all `n`)
directly to `BodyVerifiedWithCallSafetyV2` (establishing both `WellFormedV2`
and `CallSiteSafetyV2` even for diverging mutually recursive functions). -/
theorem bodyVerifiedWithCallSafetyV2_of_stepIndexed_summary {p : Program}
    {defId : DefId} {body : Body} {specs : SpecsV2}
    {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    (hAt : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hSummary : ∀ n, StepIndexedCallSummaryV2 p specs.safety defId P Q n)
    (hEntryPre : ∀ q : Query,
      ValidEntryArgsV2 body q →
      (body.isUnsafe = true → specs.safety body.identity q) →
      P q.args (entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args))
    (hRootCheck : ∀ (q : Query) (sRet : State) (frame : FrameState)
      (retTy : MirTy) (r : Val) (memD : MemoryState),
      ValidEntryArgsV2 body q →
      (body.isUnsafe = true → specs.safety body.identity q) →
      Trusted.MirSemantics.getElem? body.locals 0 = some retTy →
      Trusted.MirSemantics.getElem? frame.locals 0 = some (.immediate (some r)) →
      deallocateFrameLocalsV2 sRet.mem frame.locals = .ok memD →
      Q q.args (entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args) r memD →
      hasEscapingRodataPtr q.callerMem sRet.mem retTy r = false ∧
      refsStayInCallerMem q.callerMem retTy r = true ∧
      (if !tyHasDynV2 retTy then refsValidInMem sRet.mem retTy r
       else refsValidInMemWithVTables body.vtables sRet.mem retTy r) = true ∧
      spansPairwiseDisjoint
        (if !tyHasDynV2 retTy then valueAccessSpans sRet.mem retTy r
         else valueAccessSpansWithVTables body.vtables sRet.mem retTy r) = true) :
    BodyVerifiedWithCallSafetyV2 p defId body specs := by
  have hAll : ∀ q : Query,
      ValidEntryArgsV2 body q →
      (body.isUnsafe = true → specs.safety body.identity q) →
      WellFormedV2 (entryProgForBody p defId) q ∧
      CallSiteSafetyV2 (entryProgForBody p defId) specs.safety q := by
    intro q hValid hPre
    have hInit :
        initStateV2 (entryProgForBody p defId) q =
          .ok (stateV2
            (frameV2 defId 0 0 (initLocalsLoop body q.args 0 body.locals))
            q.callerMem
            (entryMemoryForArgsV2 q.callerMem
              ((body.locals.drop 1).take body.argumentCount) q.args)) :=
      BodyCtx.initStateV2_ok_frameV2_forArgs ⟨p, defId, body⟩ hAt hAdm hValid
    have hWithin : ∀ n,
        SafeWithinV2 (entryProgForBody p defId) specs.safety
          (fun _ => False) (fun _ => True) n
          (stateV2
            (frameV2 defId 0 0 (initLocalsLoop body q.args 0 body.locals))
            q.callerMem
            (entryMemoryForArgsV2 q.callerMem
              ((body.locals.drop 1).take body.argumentCount) q.args)) := by
      intro n
      let m0 := entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args
      have hSum := hSummary n body q.args m0 none none q.callerMem hAt
        (hEntryPre q hValid hPre)
      have hSumPost :=
        safeWithinV2_mono (post₂ := fun _ => True) (fun _ h => h)
          (fun _ hF => False.elim hF) hSum
      rw [safeWithinV2_entryProgForBody]
      refine safeWithinV2_bind hSumPost (fun m sRet _ hAtRet => ?_)
      cases m with
      | zero => exact True.intro
      | succ k =>
        let ⟨_, _, _, _, hDone⟩ :=
          evalStepV2_root_return_of_atReturn hAtRet
            (fun frame b' retTy r memD hB hRetTy hSlot hDealloc hQ => by
              rw [hAt] at hB
              injection hB with hEq
              subst hEq
              exact hRootCheck q sRet frame retTy r memD hValid hPre hRetTy
                hSlot hDealloc hQ)
        exact safeWithinV2_done hDone True.intro
    let ⟨hWf, _, hCss⟩ :=
      wellFormed_and_callSiteSafetyV2_of_safeWithinV2 hInit hWithin
    exact ⟨hWf, hCss⟩
  have hBodyVer : BodyVerifiedV2 p defId body (specs.safety body.identity) :=
    ⟨hAt, hAdm, fun q hValid hPre => (hAll q hValid hPre).1⟩
  unfold BodyVerifiedWithCallSafetyV2
  cases programHasUnsafeCallV2 p with
  | false => exact hBodyVer
  | true => exact ⟨hBodyVer, fun q hValid hPre => (hAll q hValid hPre).2⟩

/-- Rank-indexed contract entry for terminating mutually recursive SCCs. -/
structure RankedContractV2 where
  pre : Nat → List Val → MemoryState → Prop
  post : Nat → List Val → MemoryState → Val → MemoryState → Prop

/-- Terminating mutual-recursion soundness principle (strong induction on
well-founded rank `k : Nat`): yields full terminating `SafeCallSummaryV2`
(implying `WellFormedV2`, `SatisfiesPostV2`, `¬ DivergesV2`, `BehaviorV2`, and
`CallSiteSafetyV2`) for every function in the SCC. -/
theorem ranked_mutual_soundness {p : Program}
    {safetyFn : String → Query → Prop}
    (contracts : DefId → RankedContractV2)
    (hStep : ∀ k : Nat,
      (∀ (j : Nat) (d : DefId), j < k →
        SafeCallSummaryV2 p safetyFn d
          ((contracts d).pre j) ((contracts d).post j)) →
      ∀ d : DefId,
        SafeCallSummaryV2 p safetyFn d
          ((contracts d).pre k) ((contracts d).post k)) :
    ∀ (k : Nat) (d : DefId),
      SafeCallSummaryV2 p safetyFn d
        ((contracts d).pre k) ((contracts d).post k) := by
  have hStrong : ∀ n j d, j < n →
      SafeCallSummaryV2 p safetyFn d
        ((contracts d).pre j) ((contracts d).post j) := by
    intro n
    induction n with
    | zero =>
      intro j _ hj
      exact False.elim (Nat.not_lt_zero j hj)
    | succ n ih =>
      intro j d hj
      cases nat_lt_or_ge j n with
      | inl hLt => exact ih j d hLt
      | inr hGe =>
        have hEq : j = n := nat_le_antisymm (Nat.le_of_lt_succ hj) hGe
        rw [hEq]
        exact hStep n ih d
  exact fun k d => hStrong (k + 1) k d (Nat.lt_succ_self k)

end Anneal.MirWp

end
