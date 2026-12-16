-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp
import Anneal.MirWp.V2Memory

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Types -/

local notation "usizeT" => MirTy.int IntWidth.isize false

/-- `E`, spelled as `Captured.body_0` spells it. -/
local notation "eT" => MirTy.adtEnum
  (AdtEnumLayout.mk 1008302603 8 2 IntWidth.isize true [0, 1] 0 IntWidth.i16
    false 0 1 AdtTagEncoding.direct)
  [MirTy.struct_ (StructLayout.mk 378963642 8 2 [4])
     [MirTy.int IntWidth.i32 false],
   MirTy.struct_ (StructLayout.mk 3368532347 8 2 [2])
     [MirTy.int IntWidth.i16 false]]

local notation "vecRefT" => MirTy.ref Mutability.shared (MirTy.vec eT)

local notation "sliceRefT" => MirTy.ref Mutability.shared (MirTy.slice eT)

private theorem layoutOfTyV2_vecE : layoutOfTyV2 (.vec eT) = some ⟨24, 3⟩ :=
  rfl

/-! ## Boolean Helpers -/

private theorem ib_false {α : Type} (c : Bool) {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

private theorem ib_true {α : Type} (c : Bool) {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

/-! ## Caller Memory -/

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
              rw [Nat.beq_refl]
              rfl
            | tail _ hInXs =>
              have hXNeA : Nat.beq x.allocId a.allocId = false := by
                cases hEq : Nat.beq x.allocId a.allocId with
                | false => rfl
                | true =>
                  exact absurd (Nat.eq_of_beq_eq_true hEq)
                    (hValidNotTail a hInXs)
              change (if Nat.beq x.allocId a.allocId then some x
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [hXNeA]
              exact ih (x.allocId :: seen)
                (fun s hs y hy => by
                  cases hs with
                  | head _ => exact hValidNotTail y hy
                  | tail _ hInS => exact hSeen s hInS y (.tail x hy))
                hVal hInXs

private theorem extractCallerMemory_append_eq {cm : CallerMemory}
    {nid' : Nat} {ext : List Allocation}
    (hCM : validCallerMemory cm = true) :
    extractCallerMemory cm ⟨nid', cm.allocations ++ ext, []⟩ = cm := by
  cases cm with
  | mk allocs =>
    have hFind := findAllocation_in_valid_prefix (ext := ext) [] allocs
      (fun _ hs => by cases hs) hCM
    have hLoop : ∀ xs : List Allocation,
        (∀ a ∈ xs, findAllocation a.allocId (allocs ++ ext) = some a) →
        extractCallerAllocations ⟨nid', allocs ++ ext, []⟩ xs = xs := by
      intro xs hF
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        dsimp only [extractCallerAllocations]
        rw [hF y (.head ys)]
        exact congrArg (y :: ·) (ih (fun a ha => hF a (.tail y ha)))
    dsimp only [extractCallerMemory]
    rw [hLoop allocs hFind]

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
  | _ :: _, h => by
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

/-- A body that allocates nothing returns exactly the caller's memory. -/
private theorem returnMem_entry {cm : CallerMemory} (locals : List LocalSlot)
    (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals = cm := by
  unfold extractReturnMemoryV2
  have hE : extractCallerMemory cm (entryMemoryWithCaller cm) = cm := by
    have h := extractCallerMemory_append_eq (cm := cm)
      (nid' := (entryMemoryWithCaller cm).nextAllocId) (ext := []) hCM
    rw [List.append_nil] at h
    exact h
  have hC : calleeLiveAllocations (allocIdsOf cm.allocations)
      (frameLocalAllocIds locals) (entryMemoryWithCaller cm).allocations = [] :=
    calleeLive_caller _ cm.allocations cm.allocations (fun _ h => h)
  rw [hE, hC, List.append_nil]

/-! ## Execution Chains -/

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

private theorem chainStepV2_reachesResultV2_aux {p : Program} {s : State}
    {r : StepResult State TerminalOut}
    (hChain : ChainStepV2 p s r) :
    ∀ {out : TerminalOut}, r = .done out →
    ∃ sEnd, ReachesV2 p s sEnd ∧ StepV2 p sEnd (.done out) := by
  induction hChain with
  | @base sEnd _ h =>
    intro out hEq; subst hEq
    have hNe : evalStepV2 p sEnd ≠ .fault .unsupported := by rw [h]; intro hx; cases hx
    exact ⟨sEnd, .refl sEnd, ⟨0, local_validChoiceV2_zero p sEnd, by
      rw [local_evalStepV2Choice_eq_of_ne_unsup 0 hNe, h]⟩⟩
  | @step s s' _ h _ ih =>
    intro out hEq
    have hNe : evalStepV2 p s ≠ .fault .unsupported := by rw [h]; intro hx; cases hx
    let ⟨sEnd, hRest, hEnd⟩ := ih hEq
    exact ⟨sEnd, ReachesV2.head ⟨0, local_validChoiceV2_zero p s, by
      rw [local_evalStepV2Choice_eq_of_ne_unsup 0 hNe, h]⟩ hRest, hEnd⟩

private theorem chainStepV2_reachesResultV2 {p : Program} {s : State}
    {out : TerminalOut}
    (hChain : ChainStepV2 p s (.done out)) :
    ∃ sEnd, ReachesV2 p s sEnd ∧ StepV2 p sEnd (.done out) :=
  chainStepV2_reachesResultV2_aux hChain rfl

private theorem spec_and_behaviorV2_of_chainStep {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 p q = .ok s₀)
    (hChain : ChainStepV2 p s₀ (.done out)) :
    WellFormedV2 p q ∧ BehaviorV2 p q out := by
  refine ⟨⟨⟨s₀, hInit, fun s _ => ⟨0, local_validChoiceV2_zero p s⟩⟩, ?_⟩, ?_⟩
  · intro k hFault
    unfold ReachesResultV2 at hFault
    rw [hInit] at hFault
    let ⟨s, hReach, c, _, hEval⟩ := hFault
    cases reachesV2_chainStepV2 hChain hReach with
    | base hDone =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by rw [hDone]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hDone] at hEval; cases hEval
    | step hStep _ =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by rw [hStep]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hStep] at hEval; cases hEval
  · unfold BehaviorV2 ReachesResultV2
    rw [hInit]
    exact chainStepV2_reachesResultV2 hChain

private inductive ChainTo (p : Program) : State → State → Prop where
  | refl (s : State) : ChainTo p s s
  | step {s s' s'' : State}
      (h : evalStepV2 p s = .step s')
      (rest : ChainTo p s' s'') : ChainTo p s s''

private theorem chainTo_chainStepV2 {p : Program} {s1 s2 : State}
    {r : StepResult State TerminalOut}
    (h1 : ChainTo p s1 s2) (h2 : ChainStepV2 p s2 r) :
    ChainStepV2 p s1 r := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact .step h (ih h2)

/-! ## Small-Step Helpers -/

private theorem getElem_statements_length_none {α : Type} :
    ∀ xs : List α, Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: rest => getElem_statements_length_none rest

private theorem evalStepV2_stmt {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = some stmt) :
    evalStepV2 p s = evalStatementV2 body frame s.mem s.callerMem stmt := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hSt]; rfl

private theorem evalStepV2_term {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hNC : (match bb.terminator with
      | .call _ _ _ _ _ | .callNe _ _ _ _ _
      | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
      | .callIndirect _ _ _ _ _ _ => false
      | _ => true) = true) :
    evalStepV2 p s =
      evalTerminatorV2 body bb frame s.mem s.callerMem p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem_statements_length_none]
  simp only [Nat.beq_refl]
  cases hT : bb.terminator <;> rw [hT] at hNC <;>
    first | rfl | (simp at hNC)

private theorem writePlaceV2_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {val : Val} :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val =
      writePlaceDestV2 locals mem (.local lid) ty val := rfl

private theorem writePlaceDestV2_imm_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val}
    {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) := by
  unfold writePlaceDestV2
  rw [ib_false (!checkValV2 val ty) (by rw [hChk]; rfl)]
  dsimp only; rw [hGet]; dsimp only; rw [hSet]

private theorem writePlaceV2_imm_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val = .ok (locals', mem) :=
  writePlaceV2_local.trans (writePlaceDestV2_imm_ok hChk hGet hSet)

private theorem writePlaceV2_local_live {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem mem' : MemoryState}
    {dst : Place} {dstTy : MirTy} {val : Val}
    (hNoProj : dst.projection.isEmpty = true)
    (hWp : writePlaceV2 bodyLocals locals mem dst dstTy val =
      .ok (locals', mem')) :
    ∃ s, Trusted.MirSemantics.getElem? locals dst.localId = some s ∧
      s ≠ .dead := by
  have hP : dst.projection = [] := by
    cases h : dst.projection with
    | nil => rfl
    | cons _ _ => rw [h] at hNoProj; cases hNoProj
  unfold writePlaceV2 resolvePlaceDestV2 writePlaceDestV2 at hWp
  rw [hP] at hWp; dsimp only at hWp
  cases hChk : checkValV2 val dstTy with
  | false =>
    rw [hChk] at hWp; rw [ib_true (!false) rfl] at hWp; cases hWp
  | true =>
    rw [hChk] at hWp; rw [ib_false (!true) rfl] at hWp
    cases hDst : Trusted.MirSemantics.getElem? locals dst.localId with
    | none => rw [hDst] at hWp; cases hWp
    | some s =>
      cases s with
      | dead => rw [hDst] at hWp; cases hWp
      | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
        exact ⟨_, rfl, by intro h; cases h⟩

private theorem evalStepV2_coreCall {p : Program} {frame : FrameState}
    {mem mem2 mem3 : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {op : CoreCallOp} {args : List Operand} {dst : Place}
    {target : BasicBlockId} {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {resVal : Val}
    {locals1 locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hNoProj : dst.projection.isEmpty = true)
    (hTy : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hArgs : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (typedArgs, locals1, mem))
    (hCall :
      execCoreCallOpWithMemOutcome mem op typedArgs dstTy = .ok resVal mem2)
    (hWp : writePlaceV2 body.locals locals1 mem2 dst dstTy resVal =
      .ok (locals2, mem3))
    (hAdm : coreCallOperandsAdmittedV2 frame.locals op args dst = true :=
      by rfl)
    (hNoDynOp : execCoreCallOpWithVTablesOutcome body.vtables mem op typedArgs dstTy =
      execCoreCallOpWithMemOutcome mem op typedArgs dstTy := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[
        { frame with
          blockIdx := target, stmtIdx := 0, locals := locals2 }], cm, mem3⟩
      := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ib_false
    (!dst.projection.isEmpty ||
      !coreCallOperandsAdmittedV2 frame.locals op args dst)
    (by rw [hNoProj, hAdm]; rfl)]
  rw [hTy]; dsimp only; rw [hArgs]; dsimp only
  let ⟨slot, hSlot, hNeDead⟩ := writePlaceV2_local_live hNoProj hWp
  rw [hSlot]
  have hBody : ∀ (out : CoreCallOutcome),
      out = .ok resVal mem2 →
      (match out with
       | .fault k => StepResult.fault k
       | .panicked =>
         evalSingleFrameUnwindPanicV2 body { frame with locals := locals1 }
           mem cm p.panicStrategy uw p.hasLocalPanicHandler
       | .ok resVal mem2 =>
         match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
         | .error k => .fault k
         | .ok (locals2, mem3) =>
           jumpToBlock { frame with locals := locals2 } mem3 cm target) =
      .step ⟨[{ frame with blockIdx := target, stmtIdx := 0, locals := locals2 }],
        cm, mem3⟩ := by
    intro out hOut; rw [hOut]; dsimp only; rw [hWp]; rfl
  cases slot with
  | dead => exact False.elim (hNeDead rfl)
  | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
    dsimp only; apply hBody
    cases op <;> first | exact hCall | exact hNoDynOp.trans hCall

private theorem evalStepV2_return_imm {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body} {bb : BasicBlock}
    {retTy : MirTy} {retVal : Val}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .return_)
    (hNoClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hRefs : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoRodata : hasEscapingRodataPtr cm mem retTy retVal = false := by rfl)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .done (.returned
        ⟨retVal, extractReturnMemoryV2 cm mem frame.locals⟩) := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ib_false bb.cleanup hNoClean]
  rw [hRetTy, hRetSlot]; dsimp only
  rw [ib_false _ hNoRodata]
  rw [ib_false _ (by
    rw [hNoDyn]
    change (!refsStayInCallerMem cm retTy retVal ||
        !refsValidInMem mem retTy retVal ||
        !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal)) = false
    rw [hStay, hRefs, hDisj]; rfl)]

private theorem initStateV2_ok_of {p : Program} {body : Body} {q : Query}
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hStatic : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false := by rfl) :
    initStateV2 p q =
      .ok ⟨[⟨p.entryDefId, 0, 0, initLocalsLoop body q.args 0 body.locals,
          none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
  have hMem : entryMemoryForArgsV2 q.callerMem
      ((body.locals.drop 1).take body.argumentCount) q.args =
      entryMemoryWithCaller q.callerMem := by
    unfold entryMemoryForArgsV2; rw [hNoRaw]; rfl
  have h0 := Anneal.MirWp.initStateV2_ok_of_admitted hEntry hStatic hValid
  rw [hMem] at h0
  exact h0
/-! ## Entry Arguments -/

private theorem checkValV2_ref_ptr_inv {pt : MirTy}
    (hNonSlice : ∀ elem, pt ≠ .slice elem) (hNonStr : pt ≠ .str) {v : Val}
    (h : checkValV2 v (.ref .shared pt) = true)
    (hNonDyn : ∀ tid, pt ≠ .dynTrait tid := by intro _ h; cases h) :
    ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  cases pt with
  | slice elem => exact absurd rfl (hNonSlice elem)
  | str => exact absurd rfl hNonStr
  | dynTrait tid => exact absurd rfl (hNonDyn tid)
  | _ =>
    cases v with
    | ptr p =>
      cases p with
      | mk aid off pw =>
        unfold checkValV2 at h
        try dsimp only at h
        cases hW : IntWidth.beq pw .isize with
        | false =>
          rw [hW] at h
          cases h
        | true =>
          have hEqW : pw = .isize := by cases pw <;> first | rfl | cases hW
          exact ⟨⟨aid, off, pw⟩, rfl, hEqW⟩
    | bool _ | scalar _ | unit | char _ | ordering _ | tuple _ | enumVal _ _
    | vec _ _ _ | range _ _ | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _
    | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | optionVal o => cases o <;> cases h
    | boxPtr _ o => cases o <;> cases h

/-- The single `&pt` entry argument and its validity. -/
private theorem entry_ref_inv {body : Body} {q : Query} {pt : MirTy}
    (hNonSlice : ∀ elem, pt ≠ .slice elem) (hNonStr : pt ≠ .str)
    (hParams : (body.locals.drop 1).take body.argumentCount = [.ref .shared pt])
    (hValid : ValidEntryArgsV2 body q)
    (hPtNoDyn : tyHasDynV2 pt = false := by rfl) :
    ∃ pv : PtrVal, q.args = [.ptr pv] ∧ pv.width = .isize ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared pt (.ptr pv) =
        .ok () := by
  rcases hValid with ⟨_, hArgs, hRefs, _, _⟩
  have hArgs' : checkArgsMatchV2 q.args [.ref .shared pt] = true := by
    rw [← hParams]; exact hArgs
  have hRefs' : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [.ref .shared pt] q.args = true := by
    rw [← hParams]; exact hRefs
  have hNonDyn : ∀ tid, pt ≠ .dynTrait tid := by
    intro tid hEq; subst hEq; cases hPtNoDyn
  cases hQ : q.args with
  | nil => rw [hQ] at hArgs'; cases hArgs'
  | cons a rest =>
    rw [hQ] at hArgs' hRefs'
    cases rest with
    | cons b rest' =>
      have h0 : (checkValV2 a (.ref .shared pt) &&
          checkArgsMatchV2 (b :: rest') []) = true := hArgs'
      have h1 : checkArgsMatchV2 (b :: rest') [] = false := rfl
      rw [h1, Bool.and_false] at h0
      cases h0
    | nil =>
      have h0 : (checkValV2 a (.ref .shared pt) && checkArgsMatchV2 [] []) =
          true := hArgs'
      have h1 : checkArgsMatchV2 [] [] = true := rfl
      rw [h1, Bool.and_true] at h0
      let ⟨pv, hv, hW⟩ := checkValV2_ref_ptr_inv hNonSlice hNonStr h0 hNonDyn
      subst hv
      unfold refsValidInMemList refsValidInMem at hRefs'
      cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) .shared pt
          (.ptr pv) with
      | error _ => rw [hR] at hRefs'; cases hRefs'
      | ok u => cases u; exact ⟨pv, rfl, hW, hR⟩


/-! ## The `Vec<E>` Behind the Argument -/

private theorem or3_false :
    ∀ {a b c : Bool}, (!a || !b || !c) = false →
      a = true ∧ b = true ∧ c = true
  | true, true, true, _ => ⟨rfl, rfl, rfl⟩
  | false, _, _, h => by cases h
  | true, false, _, h => by cases h
  | true, true, false, h => by cases h

private theorem readBytes_ok {m : MemoryState} {place : MemPlace}
    {size alignLog2 : Nat} {a : Allocation}
    (hSz : Nat.beq size 0 = false)
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hBounds : isInBounds a place.offset size = true)
    (hAlign : isAligned a place.offset alignLog2 = true) :
    readBytes m place size alignLog2 =
      .ok ((a.bytes.drop place.offset).take size) := by
  unfold readBytes
  rw [hFind]; dsimp only
  rw [ib_false (Nat.beq size 0) hSz]
  rw [ib_false
    (!a.live || !isInBounds a place.offset size ||
      !isAligned a place.offset alignLog2)
    (by rw [hLive, hBounds, hAlign]; rfl)]

private theorem loadIndirectV2_ok {m : MemoryState} {ty : MirTy}
    {place : MemPlace} {lay : LayoutData} {bs : List AllocByte}
    {optVal : Option Val}
    (hLay : layoutOfTyV2 ty = some lay)
    (hRead : readBytes m place lay.size lay.alignLog2 = .ok bs)
    (hDec : decodeValV2 profileV2TargetEndian ty bs = .ok optVal) :
    loadIndirectV2 m ty place = .ok optVal := by
  unfold loadIndirectV2; rw [hLay]; dsimp only; rw [hRead]; dsimp only
  exact hDec

/-- A decoded `Vec<E>` handle is a `.vec` value. -/
private theorem decodeVec_inv {bs : List AllocByte} {d : Val}
    (h : decodeValV2 profileV2TargetEndian (.vec eT) bs = .ok (some d)) :
    ∃ (bp : PtrVal) (c l : UInt64), d = .vec bp c l := by
  delta decodeValV2 at h; dsimp only at h; delta decodeValV2._f at h
  dsimp only at h
  cases hL : Nat.beq bs.length 24 with
  | false =>
    rw [ib_true (!Nat.beq bs.length 24) (by rw [hL]; rfl)] at h
    cases h
  | true =>
    rw [ib_false (!Nat.beq bs.length 24) (by rw [hL]; rfl)] at h
    injection h with h
    unfold decodeVecHandleV2 at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · injection h with h
        exact ⟨_, _, _, h.symm⟩
    · cases h

private theorem ovm_vec {m : MemoryState} {vis : List AllocId} {bp : PtrVal}
    {cap len : UInt64}
    (h : recOwnedValidFromV2 m false vis (.vec eT) (.vec bp cap len) = .ok ()) :
    Nat.blt cap.toNat isizeMaxBytes = true ∧
      ownedHeapBufValidInMem m false eT bp cap len = .ok () := by
  unfold recOwnedValidFromV2 recOwnedValidAtV2 at h
  dsimp only [recOwnedWalkV2] at h
  rw [show recResolveV2 none eT = some eT from rfl] at h
  dsimp only at h
  cases hCap : Nat.blt cap.toNat isizeMaxBytes with
  | false => rw [hCap] at h; cases h
  | true =>
    rw [hCap, Bool.not_true, ib_false _ rfl] at h
    dsimp only [recEnterBufV2] at h
    refine ⟨rfl, ?_⟩
    cases hP : bp.allocId with
    | none =>
      rw [hP] at h; dsimp only at h
      cases hH : ownedHeapBufValidInMem m false eT bp cap len with
      | ok u => cases u; rfl
      | error k => rw [hH] at h; cases h
    | some bid =>
      rw [hP] at h; dsimp only at h
      cases hC : allocIdListContains bid vis with
      | true => rw [hC, ib_true _ rfl] at h; cases h
      | false =>
        rw [hC, ib_false _ rfl] at h; dsimp only at h
        cases hH : ownedHeapBufValidInMem m false eT bp cap len with
        | ok u => cases u; rfl
        | error k => rw [hH] at h; cases h

/-- Everything `count` needs from a valid `&Vec<E>`: the handle it loads and
the validity of the handle's heap buffer. -/
private theorem vec_facts {m : MemoryState} {pv : PtrVal}
    (hRef : refValidInMem m .shared (.vec eT) (.ptr pv) = .ok ()) :
    ∃ (aid : AllocId) (bp : PtrVal) (cap len : UInt64),
      pv.allocId = some aid ∧
      loadIndirectV2 m (.vec eT) ⟨aid, pv.offsetBytes.toNat⟩ =
        .ok (some (.vec bp cap len)) ∧
      Nat.blt cap.toNat isizeMaxBytes = true ∧
      ownedHeapBufValidInMem m false eT bp cap len = .ok () := by
  unfold refValidInMem at hRef
  rw [layoutOfTyV2_vecE] at hRef; dsimp only at hRef
  rw [ib_false (!isSupportedV2PointeeTy (.vec eT) && !isOwnedDataTyV2 (.vec eT))
    (by decide)] at hRef
  cases hP : pv.allocId with
  | none =>
    rw [hP] at hRef; dsimp only at hRef
    rw [ib_true (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 24)
      (Bool.or_true _)] at hRef
    cases hRef
  | some vaid =>
    rw [hP] at hRef; dsimp only at hRef
    cases hF : findAllocation vaid m.allocations with
    | none => rw [hF] at hRef; cases hRef
    | some a =>
      rw [hF] at hRef; dsimp only at hRef
      cases hC : (!a.live || !isInBounds a pv.offsetBytes.toNat 24 ||
          !isAligned a pv.offsetBytes.toNat 3) with
      | true => rw [ib_true _ hC] at hRef; cases hRef
      | false =>
        rw [ib_false _ hC] at hRef
        let ⟨hLive, hInB, hAl⟩ := or3_false hC
        rw [ib_false (Mutability.beq .shared .mut && Nat.blt 0 24 &&
          !Mutability.beq a.mutability .mut) rfl] at hRef
        cases hD : decodeValV2 profileV2TargetEndian (.vec eT)
            ((a.bytes.drop pv.offsetBytes.toNat).take 24) with
        | error k => rw [hD] at hRef; cases hRef
        | ok od =>
          rw [hD] at hRef
          cases od with
          | none => cases hRef
          | some d =>
            let ⟨bp, c, l, hd⟩ := decodeVec_inv hD
            subst hd
            let ⟨hCap, hOwn⟩ := ovm_vec hRef
            exact ⟨vaid, bp, c, l, rfl,
              loadIndirectV2_ok layoutOfTyV2_vecE
                (readBytes_ok rfl hF hLive hInB hAl) hD,
              hCap, hOwn⟩

private theorem readVec_ok {m : MemoryState} {pv : PtrVal} {aid : AllocId}
    {bp : PtrVal} {cap len : UInt64}
    (hRef : refValidInMem m .shared (.vec eT) (.ptr pv) = .ok ())
    (hAid : pv.allocId = some aid)
    (hLoad : loadIndirectV2 m (.vec eT) ⟨aid, pv.offsetBytes.toNat⟩ =
      .ok (some (.vec bp cap len)))
    (hCap : Nat.blt cap.toNat isizeMaxBytes = true)
    (hOwn : ownedHeapBufValidInMem m false eT bp cap len = .ok ()) :
    readVecFromRef m false eT pv = .ok ⟨eT, bp, cap, len⟩ := by
  have hRef' : refValidInMem m (if false = true then .mut else .shared)
      (.vec eT) (.ptr pv) = .ok () := hRef
  unfold readVecFromRef
  rw [ib_false (!isOwnedDataTyV2 eT) (by decide)]
  dsimp only
  first | rw [hRef'] | rw [hRef]
  dsimp only; rw [hAid]; dsimp only; rw [hLoad]
  dsimp only [vecValidInMem]
  rw [ib_false (!isOwnedDataTyV2 eT) (by decide)]
  rw [ib_false (!Nat.blt cap.toNat isizeMaxBytes) (by rw [hCap]; rfl)]
  rw [hOwn]

private theorem heapBuf_of_owned {m : MemoryState} {bp : PtrVal}
    {cap len : UInt64}
    (hOwn : ownedHeapBufValidInMem m false eT bp cap len = .ok ()) :
    heapBufValidInMem m false eT bp cap len = .ok () := by
  unfold ownedHeapBufValidInMem at hOwn
  cases hH : heapBufValidInMem m false eT bp cap len with
  | error k => rw [hH] at hOwn; cases hOwn
  | ok u => cases u; rfl

private theorem heapBuf_width {m : MemoryState} {bp : PtrVal}
    {cap len : UInt64}
    (h : heapBufValidInMem m false eT bp cap len = .ok ()) :
    bp.width = .isize := by
  unfold heapBufValidInMem at h
  cases hW : IntWidth.beq bp.width .isize with
  | false => rw [hW] at h; cases h
  | true => cases hpw : bp.width <;> rw [hpw] at hW <;> first | rfl | cases hW

/-- A valid heap buffer of `E`s, whose padding bytes may be uninitialized, is
a valid `&[E]`. -/
private theorem slice_of_heapBuf {m : MemoryState} {bp : PtrVal}
    {cap len : UInt64}
    (h : heapBufValidInMem m false eT bp cap len = .ok ()) :
    refValidInMem m .shared (.slice eT) (.slicePtr bp len) = .ok () :=
  refValidInMem_slice_of_heapBufValidInMem (reqMut := .shared) (cap := cap)
    (by decide) rfl (by decide) (fun hT => absurd hT (by decide)) h

/-! ## Statement and Call Steps -/

/-- `dst = &(*src)` reborrowing a `&Vec<E>` local. -/
private theorem evalStepV2_assign_reborrow_vec {p : Program}
    {frame : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {body : Body} {bb : BasicBlock} {dst src : LocalId}
    {pv : PtrVal} {locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref .shared ⟨src, [.deref]⟩)))
    (hDstTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some vecRefT)
    (hSrcTy : Trusted.MirSemantics.getElem? body.locals src = some vecRefT)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals src =
      some (.immediate (some (.ptr pv))))
    (hRef : refValidInMem mem .shared (.vec eT) (.ptr pv) = .ok ())
    (hWp : writePlaceV2 body.locals frame.locals mem ⟨dst, []⟩ vecRefT
      (.ptr pv) = .ok (locals2, mem)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  rw [writePlaceV2_local] at hWp
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only; rw [hDstTy]; dsimp only
  unfold resolvePlaceDestV2; dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold evalRvalueV2 evalRefRvalueV2 refValidInMemWithVTables; dsimp only
  rw [hSrcTy, hSlot]; dsimp only
  rw [ib_false (Mutability.beq .shared .shared &&
      Mutability.beq .shared .mut) rfl]
  rw [ib_false (!MirTy.beq vecRefT vecRefT) (by rw [MirTy.beq_iff.mpr rfl]; rfl)]
  rw [hRef]; dsimp only; rw [hWp]; rfl

/-- `dst = &(*src)` reborrowing a `&[E]` local. -/
private theorem evalStepV2_assign_reborrow_slice {p : Program}
    {frame : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {body : Body} {bb : BasicBlock} {dst src : LocalId}
    {pv : PtrVal} {len : UInt64} {locals2 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref .shared ⟨src, [.deref]⟩)))
    (hDstTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some sliceRefT)
    (hSrcTy : Trusted.MirSemantics.getElem? body.locals src = some sliceRefT)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals src =
      some (.immediate (some (.slicePtr pv len))))
    (hRef : refValidInMem mem .shared (.slice eT) (.slicePtr pv len) = .ok ())
    (hWp : writePlaceV2 body.locals frame.locals mem ⟨dst, []⟩ sliceRefT
      (.slicePtr pv len) = .ok (locals2, mem)) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  rw [writePlaceV2_local] at hWp
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2; dsimp only; rw [hDstTy]; dsimp only
  unfold resolvePlaceDestV2; dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  unfold evalRvalueV2 evalRefRvalueV2 refValidInMemWithVTables; dsimp only
  rw [hSrcTy, hSlot]; dsimp only
  rw [ib_false (Mutability.beq .shared .shared &&
      Mutability.beq .shared .mut) rfl]
  rw [ib_false (!MirTy.beq sliceRefT sliceRefT)
    (by rw [MirTy.beq_iff.mpr rfl]; rfl)]
  rw [hRef]; dsimp only; rw [hWp]; rfl

/-- `Vec::deref` of a valid `&Vec<E>` (`evalVecDeref`). -/
private theorem execCoreCallOpWithMem_vecDeref {m : MemoryState}
    {pv bp : PtrVal} {cap len : UInt64}
    (hRead : readVecFromRef m false eT pv = .ok ⟨eT, bp, cap, len⟩)
    (hSl : refValidInMem m .shared (.slice eT) (.slicePtr bp len) = .ok ()) :
    execCoreCallOpWithMemOutcome m .vecDeref [(vecRefT, .ptr pv)] sliceRefT =
      .ok (.slicePtr bp len) m := by
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible evalVecDeref
  dsimp only
  rw [ib_false (!MirTy.beq sliceRefT sliceRefT)
    (by rw [MirTy.beq_iff.mpr rfl]; rfl)]
  dsimp only [Mutability.beq]
  rw [hRead]; dsimp only; rw [hSl]; rfl

private theorem execCoreCallOpWithMem_sliceLen {m : MemoryState}
    {p : PtrVal} {len : UInt64}
    (hRef : refValidInMem m .shared (.slice eT) (.slicePtr p len) = .ok ()) :
    execCoreCallOpWithMemOutcome m .sliceLen [(sliceRefT, .slicePtr p len)] usizeT =
      .ok (.scalar
        ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
        m := by
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible; dsimp only
  unfold execCoreCallWithMemOutcome; dsimp only
  unfold execCoreCallOp; dsimp only
  rw [ib_false (!MirTy.beq usizeT usizeT) rfl]
  rw [hRef]

private theorem checkValV2_usize (n : Nat) :
    checkValV2 (.scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 n)⟩) usizeT = true := by
  unfold checkValV2 checkVal Val.ty?; dsimp only
  rw [scalarWf_truncateBits]; rfl

/-! ## Body 0: `count` -/

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.ptr v] =>
      ∃ (aid : AllocId) (data : PtrVal) (cap len : UInt64),
        v.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.vec eT)
          ⟨aid, v.offsetBytes.toNat⟩ = .ok (some (.vec data cap len)) ∧
        WellFormedV2 (entryProgForBody Captured.program 0) q ∧
        BehaviorV2 (entryProgForBody Captured.program 0) q
          (TerminalOut.returned
            ⟨.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
              q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨pv, hQ, hPW, hRef⟩ := entry_ref_inv (pt := .vec eT)
    (fun _ h => by cases h) (fun h => by cases h) rfl hValid
  let ⟨aid, bp, cap, len, hAid, hLoad, hCap, hOwn⟩ := vec_facts hRef
  have hRead := readVec_ok hRef hAid hLoad hCap hOwn
  have hHeap := heapBuf_of_owned hOwn
  have hBPW := heapBuf_width hHeap
  have hSlice := slice_of_heapBuf hHeap
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  have hStatic : BodyStaticAdmittedV2 (entryProgForBody Captured.program 0)
      Captured.body_0 = true := by
    unfold BodyStaticAdmittedV2; decide
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 0)
    (body := Captured.body_0) rfl hStatic hValid
  rw [hQ] at hInit
  have hInitSt :
      initLocalsLoop Captured.body_0 [.ptr pv] 0 Captured.body_0.locals =
      [.immediate none, .immediate (some (.ptr pv)), .dead, .dead, .dead,
       .dead] := rfl
  rw [hInitSt] at hInit
  let pvV : Option Val := some (.ptr pv)
  let slV : Option Val := some (.slicePtr bp len)
  let lenVal : Val :=
    .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
  let n : LocalSlot := .immediate none
  let d : LocalSlot := .dead
  let L0 : List LocalSlot := [n, .immediate pvV, d, d, d, d]
  let L3 : List LocalSlot := [n, .immediate pvV, n, n, n, d]
  let L4 : List LocalSlot := [n, .immediate pvV, n, n, .immediate pvV, d]
  let L4m : List LocalSlot := [n, .immediate pvV, n, n, n, d]
  let L5 : List LocalSlot := [n, .immediate pvV, n, .immediate slV, n, d]
  let L6 : List LocalSlot :=
    [n, .immediate pvV, .immediate slV, .immediate slV, n, d]
  let L9 : List LocalSlot := [n, .immediate pvV, .immediate slV, d, d, n]
  let L10 : List LocalSlot :=
    [n, .immediate pvV, .immediate slV, d, d, .immediate slV]
  let L10m : List LocalSlot := [n, .immediate pvV, .immediate slV, d, d, n]
  let L11 : List LocalSlot :=
    [.immediate (some lenVal), .immediate pvV, .immediate slV, d, d, n]
  let L13 : List LocalSlot := [.immediate (some lenVal), .immediate pvV, d, d,
    d, d]
  have hVecWf : checkValV2 (.ptr pv) vecRefT = true := by
    unfold checkValV2; rw [hPW]; rfl
  have hSlWf : checkValV2 (.slicePtr bp len) sliceRefT = true := by
    unfold checkValV2; rw [hBPW]; rfl
  -- `StorageLive(_2)`, `StorageLive(_3)`, `StorageLive(_4)`.
  have c03 : ChainTo (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨0, 0, 3, L3, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.step rfl (ChainTo.step rfl (ChainTo.refl _)))
  -- `_4 = &(*_1)`.
  have h34 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 3, L3, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 0, 4, L4, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_reborrow_vec rfl rfl rfl rfl rfl rfl hRef
      (writePlaceV2_imm_ok hVecWf rfl rfl)
  -- `_3 = <Vec<E> as Deref>::deref(move _4)`.
  have h45 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 4, L4, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 1, 0, L5, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_coreCall (locals1 := L4m) rfl rfl rfl rfl rfl rfl rfl
      (execCoreCallOpWithMem_vecDeref hRead hSlice)
      (writePlaceV2_imm_ok hSlWf rfl rfl)
  -- `_2 = &(*_3)`.
  have h56 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 1, 0, L5, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 1, 1, L6, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_reborrow_slice rfl rfl rfl rfl rfl rfl hSlice
      (writePlaceV2_imm_ok hSlWf rfl rfl)
  -- `StorageDead(_4)`, `StorageDead(_3)`, `StorageLive(_5)`.
  have c69 : ChainTo (entryProgForBody Captured.program 0)
      ⟨[⟨0, 1, 1, L6, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨0, 1, 4, L9, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.step rfl (ChainTo.step rfl (ChainTo.refl _)))
  -- `_5 = &(*_2)`.
  have h910 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 1, 4, L9, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 1, 5, L10, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_assign_reborrow_slice rfl rfl rfl rfl rfl rfl hSlice
      (writePlaceV2_imm_ok hSlWf rfl rfl)
  -- `_0 = core::slice::len(move _5)`.
  have h1011 : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 1, 5, L10, none, none, none⟩], q.callerMem, m0⟩ =
      .step ⟨[⟨0, 2, 0, L11, none, none, none⟩], q.callerMem, m0⟩ :=
    evalStepV2_coreCall (locals1 := L10m) rfl rfl rfl rfl rfl rfl rfl
      (execCoreCallOpWithMem_sliceLen hSlice)
      (writePlaceV2_imm_ok (checkValV2_usize _) rfl rfl)
  -- `StorageDead(_5)`, `StorageDead(_2)`.
  have c1113 : ChainTo (entryProgForBody Captured.program 0)
      ⟨[⟨0, 2, 0, L11, none, none, none⟩], q.callerMem, m0⟩
      ⟨[⟨0, 2, 2, L13, none, none, none⟩], q.callerMem, m0⟩ :=
    ChainTo.step rfl (ChainTo.step rfl (ChainTo.refl _))
  have hRet : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 2, 2, L13, none, none, none⟩], q.callerMem, m0⟩ =
      .done (.returned ⟨lenVal, q.callerMem⟩) := by
    rw [evalStepV2_return_imm (p := entryProgForBody Captured.program 0)
      (frame := ⟨0, 2, 2, L13, none, none, none⟩) (mem := m0)
      (cm := q.callerMem)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [returnMem_entry _ hCM]
  have hChain : ChainStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
      (.done (.returned ⟨lenVal, q.callerMem⟩)) :=
    chainTo_chainStepV2 c03
      (ChainStepV2.step h34
        (ChainStepV2.step h45
          (ChainStepV2.step h56
            (chainTo_chainStepV2 c69
              (ChainStepV2.step h910
                (ChainStepV2.step h1011
                  (chainTo_chainStepV2 c1113 (.base hRet))))))))
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact ⟨aid, bp, cap, len, hAid, hLoad, hRes.1, hRes.2⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
      intro q hValid _
      exact (body0_ok q hValid).1
    | succ _ => cases hBody
  · intro q hValid
    exact (body0_ok q hValid).2

end Proof
