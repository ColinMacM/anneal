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

/-! ## Step, Prefix-Memory & CallerMemory Helpers -/

private theorem ite_bool_false {α : Type} (c : Bool) {a b : α}
    (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

private theorem ite_bool_true {α : Type} (c : Bool) {a b : α}
    (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

private theorem findAllocation_append_of_lt {id : AllocId}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < id) :
    findAllocation id (pref ++ ext) = findAllocation id ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId id then some x
        else findAllocation id (xs ++ ext)) =
      findAllocation id ext
    have hNe : Nat.beq x.allocId id = false := by
      cases hEq : Nat.beq x.allocId id with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq)
          (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact ih (fun a ha => hLt a (.tail x ha))

private theorem replaceAllocation_append_of_lt {a' : Allocation}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < a'.allocId) :
    replaceAllocation a' (pref ++ ext) =
      pref ++ replaceAllocation a' ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId a'.allocId then a' :: (xs ++ ext)
        else x :: replaceAllocation a' (xs ++ ext)) =
      x :: (xs ++ replaceAllocation a' ext)
    have hNe : Nat.beq x.allocId a'.allocId = false := by
      cases hEq : Nat.beq x.allocId a'.allocId with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq)
          (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact congrArg (x :: ·) (ih (fun a ha => hLt a (.tail x ha)))

private theorem findAllocation_cons_eq {id : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId id = true) :
    findAllocation id (x :: xs) = some x := by
  change (if Nat.beq x.allocId id = true then some x
    else findAllocation id xs) = some x
  rw [h]; rfl

private theorem replaceAllocation_cons_eq {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = true) :
    replaceAllocation a' (x :: xs) = a' :: xs := by
  change (if Nat.beq x.allocId a'.allocId = true then a' :: xs
    else x :: replaceAllocation a' xs) = a' :: xs
  rw [h]; rfl

private theorem maxAllocId_ge (a : Allocation) :
    ∀ allocs : List Allocation,
      a ∈ allocs → a.allocId ≤ maxAllocId allocs
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | head _ =>
      dsimp only [maxAllocId]
      exact Nat.le_max_left _ _
    | tail _ hIn =>
      dsimp only [maxAllocId]
      exact Nat.le_trans (maxAllocId_ge a xs hIn) (Nat.le_max_right _ _)

private theorem mem_lt_entryNextAllocId (cm : CallerMemory) :
    ∀ a ∈ cm.allocations,
      a.allocId < (entryMemoryWithCaller cm).nextAllocId := by
  intro a ha
  have h1 : a.allocId < maxAllocId cm.allocations + 1 :=
    Nat.lt_succ_of_le (maxAllocId_ge a cm.allocations ha)
  have h2 : maxAllocId cm.allocations + 1 ≤
      (entryMemoryWithCaller cm).nextAllocId := by
    dsimp only [entryMemoryWithCaller, maxAllocAndProvId]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_max_left _ _))
      (Nat.le_max_right _ _)
  exact Nat.lt_of_lt_of_le h1 h2

private theorem findAllocation_append_nid0 {cm : CallerMemory}
    {ext : List Allocation} :
    findAllocation (entryMemoryWithCaller cm).nextAllocId
        (cm.allocations ++ ext) =
      findAllocation (entryMemoryWithCaller cm).nextAllocId ext :=
  findAllocation_append_of_lt (mem_lt_entryNextAllocId cm)

private theorem replaceAllocation_append_nid0 {cm : CallerMemory}
    {a' : Allocation} {ext : List Allocation}
    (hId : a'.allocId = (entryMemoryWithCaller cm).nextAllocId) :
    replaceAllocation a' (cm.allocations ++ ext) =
      cm.allocations ++ replaceAllocation a' ext :=
  replaceAllocation_append_of_lt
    (fun x hx => hId ▸ mem_lt_entryNextAllocId cm x hx)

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
  | b :: rest, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hIn => exact .tail _ (allocId_mem_allocIdsOf hIn)

private theorem calleeLive_append (cIds fIds : List AllocId) :
    ∀ l1 l2 : List Allocation,
      calleeLiveAllocations cIds fIds (l1 ++ l2) =
        calleeLiveAllocations cIds fIds l1 ++
          calleeLiveAllocations cIds fIds l2
  | [], _ => rfl
  | a :: rest, l2 => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds (rest ++ l2)
      else calleeLiveAllocations cIds fIds (rest ++ l2)) =
      (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds rest
      else calleeLiveAllocations cIds fIds rest) ++
        calleeLiveAllocations cIds fIds l2
    cases (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) with
    | true =>
      exact congrArg (a :: ·) (calleeLive_append cIds fIds rest l2)
    | false =>
      exact calleeLive_append cIds fIds rest l2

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

private theorem calleeLive_cons_dead {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation}
    (hLive : a.live = false) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
      natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hLive]; rfl

private theorem extractReturnMemoryV2_append_dead {cm : CallerMemory}
    {nid' : Nat} {a : Allocation} {locals : List LocalSlot}
    (hCM : validCallerMemory cm = true) (hDead : a.live = false) :
    extractReturnMemoryV2 cm ⟨nid', cm.allocations ++ [a], []⟩ locals = cm := by
  unfold extractReturnMemoryV2
  rw [extractCallerMemory_append_eq hCM]
  rw [calleeLive_append, calleeLive_caller _ cm.allocations cm.allocations
    (fun _ h => h)]
  rw [calleeLive_cons_dead hDead]
  cases cm with
  | mk allocs =>
    change (⟨allocs ++ []⟩ : CallerMemory) = ⟨allocs⟩
    rw [List.append_nil]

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

/-! ## Small-Step & `Box<u32>` Helpers -/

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

private theorem writePlaceDestV2_imm_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val}
    {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) := by
  unfold writePlaceDestV2
  rw [ite_bool_false (!checkValV2 val ty) (by rw [hChk]; rfl)]
  dsimp only; rw [hGet]; dsimp only; rw [hSet]

private theorem writePlaceV2_imm_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val = .ok (locals', mem) :=
  writePlaceDestV2_imm_ok hChk hGet hSet

private theorem step_assign {p : Program} {frame : FrameState}
    {mem mem1 : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {dst : LocalId} {rv : Rvalue} {dstTy : MirTy}
    {v : Val} {locals1 locals2 : List LocalSlot} {oldOpt : Option Val}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ rv))
    (hTy : Trusted.MirSemantics.getElem? body.locals dst = some dstTy)
    (hRv : evalRvalueV2 body.locals frame.locals mem dstTy rv body.vtables =
      .ok (v, locals1, mem1))
    (hChk : checkValV2 v dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? locals1 dst = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals1 dst
      (.immediate (some v)) = some locals2)
    (hNoHaz : checkAssignCopyHazardV2 body.locals frame.locals mem
      (.local dst) dstTy rv = .ok () := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem1⟩ := by
  rw [evalStepV2_stmt rfl hB hBB hSt]
  unfold evalStatementV2
  dsimp only
  have hPT : placeStaticTyV2 body.locals ⟨dst, []⟩ = some dstTy := by
    unfold placeStaticTyV2; dsimp only; rw [hTy]
  rw [hPT]; dsimp only
  have hRes : resolvePlaceDestV2 body.locals frame.locals mem ⟨dst, []⟩ dstTy =
      .ok (.local dst) := rfl
  rw [hRes]; dsimp only
  rw [hNoHaz]; dsimp only
  rw [hRv]; dsimp only
  rw [writePlaceDestV2_imm_ok hChk hGet hSet]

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
    rw [hChk] at hWp; rw [ite_bool_true (!false) rfl] at hWp; cases hWp
  | true =>
    rw [hChk] at hWp; rw [ite_bool_false (!true) rfl] at hWp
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
          blockIdx := target, stmtIdx := 0, locals := locals2 }], cm, mem3⟩ := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ite_bool_false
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
      .step ⟨[{ frame with blockIdx := target, stmtIdx := 0, locals := locals2 }], cm, mem3⟩ := by
    intro out hOut; rw [hOut]; dsimp only; rw [hWp]; rfl
  cases slot with
  | dead => exact False.elim (hNeDead rfl)
  | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
    dsimp only; apply hBody
    cases op <;> first | exact hCall | exact hNoDynOp.trans hCall

private theorem evalStepV2_drop_imm {p : Program} {frame : FrameState}
    {mem mem1 : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {lid : LocalId} {target : BasicBlockId}
    {uw : UnwindAction} {ty : MirTy} {v : Val} {locals1 : List LocalSlot}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .drop ⟨lid, []⟩ target uw)
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true)
    (hNeeds : tyNeedsDropV2 ty = true)
    (hGlue : dropGlueV2 mem ty v = .ok mem1)
    (hSet : Trusted.MirSemantics.setElem? frame.locals lid (liveUninitSlot ty) =
      some locals1) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with blockIdx := target, stmtIdx := 0, locals := locals1 }],
        cm, mem1⟩ := by
  rw [evalStepV2_term rfl hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [hTy, hSlot]; dsimp only
  rw [ite_bool_false (!isSupportedV2LocalTy ty) (by rw [hSupp]; rfl)]
  rw [ite_bool_false (!tyNeedsDropV2 ty) (by rw [hNeeds]; rfl)]
  rw [hGlue]; dsimp only; rw [hSet]; rfl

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
  rw [ite_bool_false bb.cleanup hNoClean]
  rw [hRetTy, hRetSlot]; dsimp only
  rw [ite_bool_false _ hNoRodata]
  rw [ite_bool_false _ (by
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
  rw [ite_bool_false (Nat.beq size 0) hSz]
  rw [ite_bool_false
    (!a.live || !isInBounds a place.offset size ||
      !isAligned a place.offset alignLog2)
    (by rw [hLive, hBounds, hAlign]; rfl)]

private theorem writeBytes_ok {m : MemoryState} {place : MemPlace}
    {alignLog2 : Nat} {bs : List AllocByte} (a : Allocation)
    (hBs : Nat.beq bs.length 0 = false)
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hBounds : isInBounds a place.offset bs.length = true)
    (hAlign : isAligned a place.offset alignLog2 = true)
    (hMut : a.mutability = .mut) :
    writeBytes m place alignLog2 bs =
      .ok ⟨m.nextAllocId, replaceAllocation
        ⟨a.allocId, a.alignLog2, a.mutability,
          a.bytes.take place.offset ++ bs ++
            a.bytes.drop (place.offset + bs.length),
          a.live⟩
        m.allocations, m.exposedAllocs⟩ := by
  unfold writeBytes
  rw [hFind]; dsimp only
  rw [ite_bool_false (Nat.beq bs.length 0) hBs]
  rw [ite_bool_false
    (!a.live || !isInBounds a place.offset bs.length ||
      !isAligned a place.offset alignLog2)
    (by rw [hLive, hBounds, hAlign]; rfl)]
  rw [hMut]

private theorem deallocateStack_ok {m : MemoryState} {place : MemPlace}
    (a : Allocation)
    (hOff : Nat.beq place.offset 0 = true)
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut) :
    deallocateStack m place =
      .ok ⟨m.nextAllocId, replaceAllocation
        ⟨a.allocId, a.alignLog2, a.mutability, a.bytes, false⟩
        m.allocations, m.exposedAllocs⟩ := by
  unfold deallocateStack
  rw [ite_bool_false (!Nat.beq place.offset 0) (by rw [hOff]; rfl)]
  rw [hFind]; dsimp only
  rw [ite_bool_false (!a.live) (by rw [hLive]; rfl)]
  rw [hMut]

local macro "step_rfl" : tactic =>
  `(tactic| (refine ChainStepV2.step rfl ?_; try dsimp only))

local macro "step_by " h:term : tactic =>
  `(tactic| (refine ChainStepV2.step $h ?_; try dsimp only [argValues]))

private theorem rv_useRetag {bl : List MirTy} {vtables : List VTableDesc} {locals l1 : List LocalSlot}
    {mem m1 : MemoryState} {dstTy : MirTy} {opnd : Operand} {v : Val}
    (hOp : evalOperandToSlotV2 bl locals mem opnd = .ok (dstTy, some v, l1, m1))
    (hEq : MirTy.beq dstTy dstTy = true)
    (hRefs : refsValidInMem m1 dstTy v = true)
    (hNoDyn : tyHasDynV2 dstTy = false := by rfl) :
    evalRvalueV2 bl locals mem dstTy (.useRetag opnd) vtables = .ok (v, l1, m1) := by
  unfold evalRvalueV2; dsimp only
  rw [hOp]; dsimp only
  rw [ite_bool_false (!MirTy.beq dstTy dstTy) (by rw [hEq]; rfl)]
  rw [ite_bool_false _ (by rw [hNoDyn]; change (!refsValidInMem m1 dstTy v) = false; rw [hRefs]; rfl)]

private theorem rv_boxAsRef {bl : List MirTy} {locals l1 : List LocalSlot}
    {mem m1 : MemoryState} {dstTy srcTy castTy : MirTy} {opnd : Operand}
    {v res : Val}
    (hOp : evalOperandToSlotV2 bl locals mem opnd = .ok (srcTy, some v, l1, m1))
    (hCast : evalCastKindV2 m1 dstTy srcTy v castTy = .ok res) :
    evalRvalueV2 bl locals mem dstTy (.cast .boxAsRef opnd castTy) =
      .ok (res, l1, m1) := by
  unfold evalRvalueV2; dsimp only
  rw [hOp]; dsimp only; rw [hCast]

private theorem rv_use_deref_u32 {bl : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {aid : AllocId} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bl lid = some (.ref .shared (.int .i32 false)))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.ptr ⟨some aid, 0, .isize⟩))))
    (hLoad : loadIndirectV2 mem (.int .i32 false) ⟨aid, 0⟩ = .ok (some v)) :
    evalRvalueV2 bl locals mem (.int .i32 false)
        (.use (.copy ⟨lid, [.deref]⟩)) =
      .ok (v, locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2 readDerefProjectedV2
  dsimp only
  rw [hTy, hSlot]; dsimp only
  rw [ite_bool_false false rfl]
  rw [ite_bool_false (!([] : List ProjectionElem).isEmpty) rfl]
  rw [ite_bool_false (isUnsizedTy (.int .i32 false)) rfl]
  have hLay : layoutOfTyV2 (.int .i32 false) = some ⟨4, 2⟩ := rfl
  rw [hLay]; dsimp only
  have h0 : UInt64.toNat 0 = 0 := rfl
  rw [h0, hLoad]; rfl

private theorem rv_discriminant_option_some {bl : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {inner : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bl lid = some (.option inner))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.optionVal (some v))))) :
    evalRvalueV2 bl locals mem (.int .isize true) (.discriminant ⟨lid, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, locals, mem) := by
  unfold evalRvalueV2; dsimp only
  rw [hTy, hSlot]; rfl

private theorem rv_discriminant_moved_option {bl : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {inner : MirTy} {vi : Nat}
    (hTy : Trusted.MirSemantics.getElem? bl lid = some (.option inner))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.movedEnumDiscr vi))
    (hVi : (Nat.beq vi 0 || Nat.beq vi 1) = true) :
    evalRvalueV2 bl locals mem (.int .isize true) (.discriminant ⟨lid, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 vi⟩, locals, mem) := by
  unfold evalRvalueV2; dsimp only
  rw [hTy, hSlot]; dsimp only
  rw [ite_bool_false (!MirTy.beq (.int .isize true) (.int .isize true) ||
      !(Nat.beq vi 0 || Nat.beq vi 1)) (by rw [hVi]; rfl)]
  rfl

/-! ## Single `Box<u32>` Allocation Lemmas -/

local notation "u32T" => MirTy.int IntWidth.i32 false
local notation "boxU32T" => MirTy.box u32T

private noncomputable def aBoxU32 (nid : Nat) (b0 : UInt8) (live : Bool) :
    Allocation :=
  ⟨nid, 2, .mut, [.init b0 none, .init 0 none, .init 0 none, .init 0 none], live⟩

private noncomputable def boxPtrVal (nid : Nat) : Val :=
  .boxPtr ⟨some nid, 0, .isize⟩ none

private noncomputable def boxMem (cm : CallerMemory) (b0 : UInt8) (live : Bool) :
    MemoryState :=
  ⟨(entryMemoryWithCaller cm).nextAllocId + 1,
    cm.allocations ++ [aBoxU32 (entryMemoryWithCaller cm).nextAllocId b0 live], []⟩

private theorem find_aBoxU32 (cm : CallerMemory) (b0 : UInt8) (live : Bool) :
    findAllocation (entryMemoryWithCaller cm).nextAllocId
        (boxMem cm b0 live).allocations =
      some (aBoxU32 (entryMemoryWithCaller cm).nextAllocId b0 live) := by
  dsimp only [boxMem]
  rw [findAllocation_append_nid0]
  exact findAllocation_cons_eq (Nat.beq_refl _)

private theorem ownedHeapBufValid_aBoxU32 (cm : CallerMemory) (b0 : UInt8)
    (isMut : Bool) :
    ownedHeapBufValidInMem (boxMem cm b0 true) isMut u32T
      ⟨some (entryMemoryWithCaller cm).nextAllocId, 0, .isize⟩ 1 1 = .ok () := by
  have hFind := find_aBoxU32 cm b0 true
  unfold ownedHeapBufValidInMem heapBufValidInMem
  dsimp only
  rw [hFind]
  dsimp only [aBoxU32]
  cases isMut <;> rfl

private theorem ownedValidInMem_boxU32 (cm : CallerMemory) (b0 : UInt8)
    (isMut : Bool) :
    ownedValidInMem (boxMem cm b0 true) isMut boxU32T
      (boxPtrVal (entryMemoryWithCaller cm).nextAllocId) = .ok () := by
  have hBuf := ownedHeapBufValid_aBoxU32 cm b0 isMut
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2
  dsimp only [recOwnedWalkV2, recEnterBufV2, boxPtrVal]
  rw [show recResolveV2 none u32T = some u32T from rfl]
  dsimp only
  rw [ite_bool_false (isUnsizedTy u32T) rfl]
  rw [ite_bool_false (allocIdListContains _ []) rfl]
  dsimp only
  rw [hBuf]
  rfl

private theorem refsValidInMem_boxU32 (cm : CallerMemory) (b0 : UInt8) :
    refsValidInMem (boxMem cm b0 true) boxU32T
      (boxPtrVal (entryMemoryWithCaller cm).nextAllocId) = true := by
  show (match ownedValidInMem (boxMem cm b0 true) true boxU32T
      (boxPtrVal (entryMemoryWithCaller cm).nextAllocId) with
    | .ok () => true
    | .error _ => false) = true
  rw [ownedValidInMem_boxU32]

private theorem refsValidInMem_refU32 (cm : CallerMemory) (b0 : UInt8) :
    refValidInMem (boxMem cm b0 true) .shared u32T
      (.ptr ⟨some (entryMemoryWithCaller cm).nextAllocId, 0, .isize⟩) = .ok () := by
  have hFind := find_aBoxU32 cm b0 true
  have hDec : decodeValV2 profileV2TargetEndian u32T
      [.init b0 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok (some (.scalar ⟨.i32, false, BitVec.ofNat 128 b0.toNat⟩)) := by
    have hLt : b0.toNat < Nat.pow 2 32 :=
      Nat.lt_trans b0.toBitVec.isLt (by decide)
    have hD : decodeUInt profileV2TargetEndian [b0, 0, 0, 0] = b0.toNat := by
      change b0.toNat + 256 * (0 + 256 * (0 + 256 * (0 + 256 * 0))) = b0.toNat
      simp
    show (match (if truncateBits .i32
          (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian [b0, 0, 0, 0])) !=
          BitVec.ofNat 128 (decodeUInt profileV2TargetEndian [b0, 0, 0, 0])
        then Except.error FaultKind.unsupported
        else Except.ok (Val.scalar ⟨.i32, false, truncateBits .i32
          (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian [b0, 0, 0, 0]))⟩)) with
      | .ok v => Except.ok (some v)
      | .error k => Except.error k) = _
    rw [hD]
    have hTr : truncateBits .i32 (BitVec.ofNat 128 b0.toNat) =
        BitVec.ofNat 128 b0.toNat := by
      apply truncateBits_of_toNat_lt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hLt (by decide))]
      exact hLt
    rw [hTr, bne_self_eq_false]
    rfl
  unfold refValidInMem
  dsimp only
  rw [hFind]
  dsimp only [aBoxU32]
  have hLay : layoutOfTyV2 u32T = some ⟨4, 2⟩ := rfl
  have hGuard : (!isSupportedV2PointeeTy u32T && !isOwnedDataTyV2 u32T) = false := rfl
  rw [ite_bool_false _ hGuard, hLay]
  dsimp only
  have hBnd : (!true ||
      !isInBounds
        ⟨(entryMemoryWithCaller cm).nextAllocId, 2, .mut,
          [.init b0 none, .init 0 none, .init 0 none, .init 0 none], true⟩
        (UInt64.toNat 0) 4 ||
      !isAligned
        ⟨(entryMemoryWithCaller cm).nextAllocId, 2, .mut,
          [.init b0 none, .init 0 none, .init 0 none, .init 0 none], true⟩
        (UInt64.toNat 0) 2) = false := rfl
  rw [ite_bool_false _ hBnd]
  rw [ite_bool_false (Mutability.shared.beq .mut && Nat.blt 0 4 && !Mutability.mut.beq .mut) rfl]
  have hSlice : List.take 4 (List.drop (UInt64.toNat 0)
      ([AllocByte.init b0 none, AllocByte.init 0 none, AllocByte.init 0 none,
        AllocByte.init 0 none] : List AllocByte)) =
      [AllocByte.init b0 none, AllocByte.init 0 none, AllocByte.init 0 none,
       AllocByte.init 0 none] := rfl
  rw [hSlice, hDec]
  rfl

private theorem evalTryBranch_boxU32_ok (cm : CallerMemory) (b0 : UInt8) :
    execCoreCallOpWithMemOutcome (boxMem cm b0 true)
      (.tryBranchResult boxU32T (.int .i8 false))
      [(Captured.ty_2,
        .adtVal 0 (.tuple [boxPtrVal (entryMemoryWithCaller cm).nextAllocId]))]
      Captured.ty_11 =
      .ok (.adtVal 0 (.tuple [boxPtrVal (entryMemoryWithCaller cm).nextAllocId]))
        (boxMem cm b0 true) := by
  have hPayload :
      tryPayloadValidV2 (boxMem cm b0 true) boxU32T
        (boxPtrVal (entryMemoryWithCaller cm).nextAllocId) = true := by
    unfold tryPayloadValidV2
    rw [refsValidInMem_boxU32 cm b0]
    rfl
  change
    (match
      (if !tryPayloadValidV2 (boxMem cm b0 true) boxU32T
          (boxPtrVal (entryMemoryWithCaller cm).nextAllocId) then
        Except.error FaultKind.undefined
      else
        Except.ok
          (.adtVal 0 (.tuple [boxPtrVal (entryMemoryWithCaller cm).nextAllocId]),
           boxMem cm b0 true)) with
    | .ok (v, m') => CoreCallOutcome.ok v m'
    | .error k => CoreCallOutcome.fault k) = _
  rw [hPayload]
  rfl

private theorem evalBoxNew_u32_ok (cm : CallerMemory) (b0 : UInt8)
    (hEnc : encodeValV2 profileV2TargetEndian u32T
      (.scalar ⟨.i32, false, BitVec.ofNat 128 b0.toNat⟩) =
      .ok [.init b0 none, .init 0 none, .init 0 none, .init 0 none]) :
    execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm) (.boxNew u32T)
      [(u32T, .scalar ⟨.i32, false, BitVec.ofNat 128 b0.toNat⟩)] boxU32T =
      .ok (boxPtrVal (entryMemoryWithCaller cm).nextAllocId) (boxMem cm b0 true) := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  have hFind : findAllocation nid
      (cm.allocations ++
        [⟨nid, 2, .mut, List.replicate 4 .uninit, true⟩]) =
      some ⟨nid, 2, .mut, List.replicate 4 .uninit, true⟩ := by
    rw [findAllocation_append_nid0]
    exact findAllocation_cons_eq (Nat.beq_refl _)
  have hWr : writeBytes
      ⟨nid + 1, cm.allocations ++
        [⟨nid, 2, .mut, List.replicate 4 .uninit, true⟩], []⟩
      ⟨nid, 0⟩ 2
      [.init b0 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok (boxMem cm b0 true) := by
    rw [writeBytes_ok _ rfl hFind rfl rfl rfl rfl]
    dsimp only
    rw [replaceAllocation_append_nid0 rfl]
    rw [replaceAllocation_cons_eq (Nat.beq_refl nid)]
    rfl
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible evalBoxNew
  dsimp only
  have hChk : checkValV2 (.scalar ⟨.i32, false, BitVec.ofNat 128 b0.toNat⟩) u32T = true := by
    have hLt : b0.toNat < Nat.pow 2 32 :=
      Nat.lt_trans b0.toBitVec.isLt (by decide)
    have hTr : truncateBits .i32 (BitVec.ofNat 128 b0.toNat) =
        BitVec.ofNat 128 b0.toNat := by
      apply truncateBits_of_toNat_lt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hLt (by decide))]
      exact hLt
    show checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 b0.toNat⟩) u32T = true
    unfold checkVal Val.ty? ScalarVal.wf
    dsimp only
    rw [hTr, beq_self_eq_true]
    rfl
  rw [ite_bool_false (!MirTy.beq u32T u32T || !MirTy.beq boxU32T boxU32T) rfl]
  dsimp only
  rw [ite_bool_false _ (by rw [hChk]; rfl)]
  have hLay : layoutOfTyV2 u32T = some ⟨4, 2⟩ := rfl
  rw [hLay, hEnc]
  dsimp only [allocHeapBuffer, MemoryState.reserveAllocId, boxPtrVal]
  rw [ite_bool_false (Nat.beq 4 0) rfl]
  have hAlloc : (entryMemoryWithCaller cm).allocations = cm.allocations := rfl
  have hExp : (entryMemoryWithCaller cm).exposedAllocs = [] := rfl
  rw [hAlloc, hExp, hWr]; rfl

private theorem evalCast_boxAsRef_u32 (cm : CallerMemory) (b0 : UInt8) :
    evalCastKindV2 (boxMem cm b0 true) (.ref .shared u32T) boxU32T
      (boxPtrVal (entryMemoryWithCaller cm).nextAllocId) (.ref .shared u32T) =
      .ok (.ptr ⟨some (entryMemoryWithCaller cm).nextAllocId, 0, .isize⟩) := by
  unfold evalCastKindV2
  dsimp only [boxPtrVal]
  rw [ite_bool_false (!MirTy.beq (.ref .shared u32T) (.ref .shared u32T)) rfl]
  rw [ite_bool_false (!MirTy.beq u32T u32T) rfl]
  rw [ite_bool_false (isUnsizedTy u32T) rfl]
  dsimp only
  rw [refsValidInMem_refU32 cm b0]

private theorem loadIndirect_aBoxU32 (cm : CallerMemory) (b0 : UInt8)
    (hDec : decodeValV2 profileV2TargetEndian u32T
      [.init b0 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok (some (.scalar ⟨.i32, false, BitVec.ofNat 128 b0.toNat⟩))) :
    loadIndirectV2 (boxMem cm b0 true) u32T
      ⟨(entryMemoryWithCaller cm).nextAllocId, 0⟩ =
      .ok (some (.scalar ⟨.i32, false, BitVec.ofNat 128 b0.toNat⟩)) := by
  unfold loadIndirectV2
  have hLay : layoutOfTyV2 u32T = some ⟨4, 2⟩ := rfl
  rw [hLay]
  dsimp only
  rw [readBytes_ok rfl (find_aBoxU32 cm b0 true) rfl rfl rfl]
  exact hDec

private theorem dropGlue_boxU32 (cm : CallerMemory) (b0 : UInt8) :
    dropGlueV2 (boxMem cm b0 true) boxU32T
      (boxPtrVal (entryMemoryWithCaller cm).nextAllocId) =
      .ok (boxMem cm b0 false) := by
  have hBuf := ownedHeapBufValid_aBoxU32 cm b0 true
  have hFind := find_aBoxU32 cm b0 true
  have hDealloc : deallocateStack (boxMem cm b0 true)
      ⟨(entryMemoryWithCaller cm).nextAllocId, 0⟩ =
      .ok (boxMem cm b0 false) := by
    rw [deallocateStack_ok _ rfl hFind rfl rfl]
    dsimp only [boxMem]
    rw [replaceAllocation_append_nid0 rfl]
    rw [replaceAllocation_cons_eq (h := Nat.beq_refl (entryMemoryWithCaller cm).nextAllocId)]
    rfl
  unfold dropGlueV2 dropBoxV2 boxValidInMem boxPointeeValidInMem
  dsimp only [boxPtrVal]
  rw [hBuf]
  dsimp only [dropOwnedElemsV2, retireHeapBuffer]
  exact hDealloc

/-! ## Body 0: `opt_box_unwrap` -/

private theorem body0_static :
    BodyStaticAdmittedV2 (entryProgForBody Captured.program 0)
      Captured.body_0 = true := by
  unfold BodyStaticAdmittedV2; decide

private theorem body0_init_locals :
    initLocalsLoop Captured.body_0 [] 0 Captured.body_0.locals =
      [.immediate none, .dead, .dead, .immediate none, .dead,
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none] := rfl

private theorem body0_chain (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    ChainStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 0, initLocalsLoop Captured.body_0 [] 0 Captured.body_0.locals,
          none, none, none⟩], cm, entryMemoryWithCaller cm⟩
      (.done (.returned
        ⟨.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 42)⟩, cm⟩)) := by
  rw [body0_init_locals]
  -- bb0: `_5 = false; StorageLive(_1); StorageLive(_2); _2 = Box::new(42)`
  step_rfl
  step_rfl
  step_rfl
  step_by (evalStepV2_coreCall rfl rfl rfl rfl rfl rfl rfl
    (evalBoxNew_u32_ok cm 42 rfl)
    (writePlaceV2_imm_ok rfl rfl rfl))
  -- bb1: `_5 = true; _1 = Some(move _2); StorageDead(_2); nop; _3 = discr(_1)`
  -- and `switchInt`.
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_by (step_assign rfl rfl rfl rfl
    (rv_discriminant_option_some rfl rfl) rfl rfl rfl)
  step_rfl
  -- bb4: `StorageLive(_4); _4 = useRetag(move ((_1 as Some).0))` leaves `_1`
  -- in `.movedEnumDiscr 1`.
  step_rfl
  step_by (step_assign rfl rfl rfl rfl
    (rv_useRetag rfl rfl (refsValidInMem_boxU32 cm 42))
    rfl rfl rfl)
  -- bb4: `_9 = boxAsRef(copy _4); _0 = copy (*_9); drop(_4) -> bb5`
  step_by (step_assign rfl rfl rfl rfl
    (rv_boxAsRef rfl (evalCast_boxAsRef_u32 cm 42))
    rfl rfl rfl)
  step_by (step_assign rfl rfl rfl rfl
    (rv_use_deref_u32 rfl rfl (loadIndirect_aBoxU32 cm 42 rfl))
    rfl rfl rfl)
  step_by (evalStepV2_drop_imm rfl rfl rfl rfl rfl rfl rfl rfl
    (dropGlue_boxU32 cm 42) rfl)
  -- bb5: `StorageDead(_4); goto bb7`
  step_rfl
  step_rfl
  -- bb7: `_6 = discriminant(_1)` reads `.movedEnumDiscr 1` -> `1_isize`,
  -- then `switchInt -> bb6`.
  step_by (step_assign rfl rfl rfl rfl
    (rv_discriminant_moved_option rfl rfl rfl) rfl rfl rfl)
  step_rfl
  -- bb6: `_5 = false; StorageDead(_1); return`
  step_rfl
  step_rfl
  apply ChainStepV2.base
  rw [evalStepV2_return_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  dsimp only [boxMem]
  rw [extractReturnMemoryV2_append_dead hCM rfl]
  rfl

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    BehaviorV2 (entryProgForBody Captured.program 0) q
      (TerminalOut.returned
        ⟨.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 42)⟩,
          q.callerMem⟩) := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hInit : initStateV2 (entryProgForBody Captured.program 0) q =
      .ok ⟨[⟨0, 0, 0, initLocalsLoop Captured.body_0 [] 0 Captured.body_0.locals,
          none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
    have hBase := initStateV2_ok_of (p := entryProgForBody Captured.program 0)
      (body := Captured.body_0) rfl body0_static hValid
    have hArgsEmpty : q.args = [] := by
      have hA := hValid.2.1
      cases hQ : q.args with
      | nil => rfl
      | cons _ _ =>
        rw [hQ] at hA; unfold checkArgsMatchV2 at hA; cases hA
    rw [hBase, hArgsEmpty]; rfl
  exact spec_and_behaviorV2_of_chainStep hInit (body0_chain q.callerMem hCM)

/-! ## Body 1: `res_box_try` -/

private theorem body1_static :
    BodyStaticAdmittedV2 (entryProgForBody Captured.program 1)
      Captured.body_1 = true := by
  unfold BodyStaticAdmittedV2; decide

private theorem refsValidInMem_ty2_ok (cm : CallerMemory) (b0 : UInt8) :
    refsValidInMem (boxMem cm b0 true) Captured.ty_2
      (.adtVal 0 (.tuple [boxPtrVal (entryMemoryWithCaller cm).nextAllocId])) =
      true := by
  have hOwned : ownedValidInMem (boxMem cm b0 true) true Captured.ty_2
      (.adtVal 0 (.tuple [boxPtrVal (entryMemoryWithCaller cm).nextAllocId])) =
      .ok () := by
    unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2
    dsimp only [recOwnedWalkV2, recOwnedWalkNthV2, recOwnedWalkListV2,
      recEnterBufV2, boxPtrVal]
    rw [show recResolveV2 none u32T = some u32T from rfl]
    dsimp only
    rw [ite_bool_false (isUnsizedTy u32T) rfl]
    rw [ite_bool_false (allocIdListContains _ []) rfl]
    dsimp only
    rw [ownedHeapBufValid_aBoxU32 cm b0 true]
    rfl
  show (match ownedValidInMem (boxMem cm b0 true) true Captured.ty_2
      (.adtVal 0 (.tuple [boxPtrVal (entryMemoryWithCaller cm).nextAllocId])) with
    | .ok () => true
    | .error _ => false) = true
  rw [hOwned]

private theorem body1_init_locals :
    initLocalsLoop Captured.body_1 [] 0 Captured.body_1.locals =
      [.immediate none, .dead, .dead, .dead, .dead, .dead,
       .immediate none, .dead, .immediate none, .dead, .dead, .dead,
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none] := rfl

private theorem body1_chain (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    ChainStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨1, 0, 0, initLocalsLoop Captured.body_1 [] 0 Captured.body_1.locals,
          none, none, none⟩], cm, entryMemoryWithCaller cm⟩
      (.done (.returned
        ⟨.adtVal 0 (.tuple
          [.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 7)⟩]),
          cm⟩)) := by
  rw [body1_init_locals]
  -- bb0: `StorageLive(_1); StorageLive(_2); _2 = Box::new(7) -> bb1`
  step_rfl
  step_rfl
  step_by (evalStepV2_coreCall rfl rfl rfl rfl rfl rfl rfl
    (evalBoxNew_u32_ok cm 7 rfl)
    (writePlaceV2_imm_ok rfl rfl rfl))
  -- bb1: `_1 = Ok(move _2); StorageDead(_2); StorageLive(_3, _4, _5);`
  -- `_5 = useRetag(move _1); _4 = Try::branch(move _5) -> bb2`.
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_by (step_assign rfl rfl rfl rfl
    (rv_useRetag rfl rfl (refsValidInMem_ty2_ok cm 7))
    rfl rfl rfl)
  step_by (evalStepV2_coreCall rfl rfl rfl rfl rfl rfl rfl
    (evalTryBranch_boxU32_ok cm 7)
    (writePlaceV2_imm_ok rfl rfl rfl))
  -- bb2: `StorageDead(_5); nop; _6 = discriminant(_4); switchInt -> bb4`
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  -- bb4: `StorageLive(_10); _10 = useRetag(move ((_4 as Continue).0))` leaves
  -- `_4` in `.movedEnumDiscr 0`.
  step_rfl
  step_by (step_assign rfl rfl rfl rfl
    (rv_useRetag rfl rfl (refsValidInMem_boxU32 cm 7))
    rfl rfl rfl)
  -- bb4: `_3 = useRetag(move _10); StorageDead(_10)`
  step_by (step_assign rfl rfl rfl rfl
    (rv_useRetag rfl rfl (refsValidInMem_boxU32 cm 7))
    rfl rfl rfl)
  step_rfl
  -- bb4: `_14 = discriminant(_4)` reads `.movedEnumDiscr 0` -> `0_isize`,
  -- then `switchInt -> bb10`.
  step_rfl
  step_rfl
  -- bb10: `StorageDead(_4); StorageLive(_11); _17 = boxAsRef(copy _3);`
  -- `_11 = copy (*_17); _0 = Ok(move _11); StorageDead(_11); drop(_3) -> bb7`.
  step_rfl
  step_rfl
  step_by (step_assign rfl rfl rfl rfl
    (rv_boxAsRef rfl (evalCast_boxAsRef_u32 cm 7))
    rfl rfl rfl)
  step_by (step_assign rfl rfl rfl rfl
    (rv_use_deref_u32 rfl rfl (loadIndirect_aBoxU32 cm 7 rfl))
    rfl rfl rfl)
  step_rfl
  step_rfl
  step_by (evalStepV2_drop_imm rfl rfl rfl rfl rfl rfl rfl rfl
    (dropGlue_boxU32 cm 7) rfl)
  -- bb7: `StorageDead(_3); StorageDead(_1); goto bb8`
  step_rfl
  step_rfl
  step_rfl
  -- bb8: `return`
  apply ChainStepV2.base
  rw [evalStepV2_return_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  dsimp only [boxMem]
  rw [extractReturnMemoryV2_append_dead hCM rfl]
  rfl

private theorem body1_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    BehaviorV2 (entryProgForBody Captured.program 1) q
      (TerminalOut.returned
        ⟨.adtVal 0 (.tuple
          [.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 7)⟩]),
          q.callerMem⟩) := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hInit : initStateV2 (entryProgForBody Captured.program 1) q =
      .ok ⟨[⟨1, 0, 0, initLocalsLoop Captured.body_1 [] 0 Captured.body_1.locals,
          none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
    have hBase := initStateV2_ok_of (p := entryProgForBody Captured.program 1)
      (body := Captured.body_1) rfl body1_static hValid
    have hArgsEmpty : q.args = [] := by
      have hA := hValid.2.1
      cases hQ : q.args with
      | nil => rfl
      | cons _ _ =>
        rw [hQ] at hA; unfold checkArgsMatchV2 at hA; cases hA
    rw [hBase, hArgsEmpty]; rfl
  exact spec_and_behaviorV2_of_chainStep hInit (body1_chain q.callerMem hCM)

/-! ## Top-Level Crate Verification Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      exact ⟨rfl, body0_static, fun q hValid _ => (body0_ok q hValid).1⟩
    | succ d1 =>
      cases d1 with
      | zero =>
        cases hBody
        exact ⟨rfl, body1_static, fun q hValid _ => (body1_ok q hValid).1⟩
      | succ _ => cases hBody
  · exact ⟨body0_ok, body1_ok⟩

end Proof
