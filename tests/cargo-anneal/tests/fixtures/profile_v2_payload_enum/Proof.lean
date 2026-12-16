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
import Init.Data.Int.Order
import Spec
import Expected
import Anneal.MirWp.V2Memory

namespace Proof

/-! Each body is executed symbolically: a step whose successor depends only on
the shape of the state is closed by `rfl` (`step_rfl`), and a step that
inspects the `u32` argument (a value check, a comparison, an addition, or a
payload-enum aggregate) is closed by `step_assign` with the corresponding
lemma (`step_by`). -/

open Trusted.MirAst Trusted.MirSemantics

private theorem ib_false {α : Type} (c : Bool) {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by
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

private theorem reachesV2_head {p : Program} {s s' t : State}
    (h : StepV2 p s (.step s')) (hR : ReachesV2 p s' t) : ReachesV2 p s t := by
  induction hR with
  | refl => exact .tail (.refl _) h
  | tail _ hStep ih => exact .tail ih hStep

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
    exact ⟨sEnd, reachesV2_head ⟨0, local_validChoiceV2_zero p s, by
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
/-! ## Types -/

local notation "u32T" => MirTy.int IntWidth.i32 false

/-- `E`: `Zero` and `TooBig(u32)`, with a direct `u32` tag at offset 0 and the
`TooBig` payload at offset 4. -/
local notation "eT" => MirTy.adtEnum
  (AdtEnumLayout.mk 1008302603 8 2 IntWidth.isize true [0, 1] 0 IntWidth.i32 false 0 1
    AdtTagEncoding.direct)
  [MirTy.struct_ (StructLayout.mk 378963642 8 2 []) [],
   MirTy.struct_ (StructLayout.mk 3368532347 8 2 [4]) [u32T]]

/-- `Result<u32, E>`: `Err` is untagged and `Ok` uses `E`'s niche tag value
`2^32 - 1`, with the `Ok` payload at offset 4 and the `Err` payload at 0. -/
local notation "resT" => MirTy.adtEnum
  (AdtEnumLayout.mk 1439743249 8 2 IntWidth.isize true [0, 1] 0 IntWidth.i32 false
    4294967295 1 (AdtTagEncoding.niche 1 0 0 4294967295))
  [MirTy.struct_ (StructLayout.mk 3437174298 8 2 [4]) [u32T],
   MirTy.struct_ (StructLayout.mk 2600016691 8 2 [0]) [eT]]

/-! ## `u32` Scalars -/

private theorem bitVec_eq_of_toNat_eq {n : Nat} {a b : BitVec n}
    (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofFin fa =>
    cases b with
    | ofFin fb => exact congrArg BitVec.ofFin (Fin.eq_of_val_eq h)

private theorem toNat_trunc_i32 (x : BitVec 128) :
    (truncateBits .i32 x).toNat = Nat.mod x.toNat (Nat.pow 2 32) :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bvExtractLsb 31 0 x).isLt (by decide))

private theorem toNat_ofNat_128 {n : Nat} (h : n < Nat.pow 2 32) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem trunc_i32_ofNat {n : Nat} (h : n < Nat.pow 2 32) :
    truncateBits .i32 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply bitVec_eq_of_toNat_eq
  rw [toNat_trunc_i32, toNat_ofNat_128 h]
  exact Nat.mod_eq_of_lt h

/-- A well-formed `u32` scalar is `Spec.u32Val` of its value. -/
private theorem u32_canon {sv : ScalarVal}
    (h : checkValV2 (.scalar sv) u32T = true) :
    sv.bits.toNat < Nat.pow 2 32 ∧ Val.scalar sv = Spec.u32Val sv.bits.toNat := by
  cases sv with
  | mk w sg bits =>
    have h' : (match (if ScalarVal.wf { width := w, signed := sg, bits := bits } = true
        then some (MirTy.int w sg) else none) with
      | some vTy => vTy.beq u32T
      | none => false) = true := h
    cases hWf : ScalarVal.wf { width := w, signed := sg, bits := bits } with
    | false => rw [hWf] at h'; cases h'
    | true =>
      rw [hWf] at h'
      cases w <;> cases sg <;> cases h'
      have hEq : truncateBits .i32 bits = bits := eq_of_beq hWf
      have hLt : bits.toNat < Nat.pow 2 32 := by
        rw [← hEq, toNat_trunc_i32]
        exact Nat.mod_lt _ (by decide)
      refine ⟨hLt, ?_⟩
      show Val.scalar ⟨.i32, false, bits⟩ = Val.scalar ⟨.i32, false, BitVec.ofNat 128 bits.toNat⟩
      have hB : BitVec.ofNat 128 bits.toNat = bits :=
        bitVec_eq_of_toNat_eq (toNat_ofNat_128 hLt)
      rw [hB]

private theorem chk_u32 {n : Nat} (h : n < Nat.pow 2 32) :
    checkValV2 (Spec.u32Val n) u32T = true := by
  change checkVal (.scalar ⟨.i32, false, BitVec.ofNat 128 n⟩) u32T = true
  unfold checkVal Val.ty? ScalarVal.wf
  dsimp only
  rw [trunc_i32_ofNat h, beq_self_eq_true]
  rfl

private theorem decode_u32 {n : Nat} (h : n < Nat.pow 2 32) :
    decodeScalar ⟨.i32, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  unfold decodeScalar
  dsimp only
  rw [trunc_i32_ofNat h, toNat_ofNat_128 h]
  rfl

private theorem int_ofNat_beq (a b : Nat) :
    (Int.ofNat a == Int.ofNat b) = Nat.beq a b := by
  change decide (Int.ofNat a = Int.ofNat b) = Nat.beq a b
  cases hB : Nat.beq a b with
  | true =>
    have hEq : a = b := Nat.eq_of_beq_eq_true hB
    subst hEq
    exact decide_eq_true rfl
  | false =>
    exact decide_eq_false (fun hEq => by
      have hab : a = b := Int.ofNat.inj hEq
      subst hab
      rw [Nat.beq_refl] at hB
      cases hB)

private theorem int_ofNat_gt (a b : Nat) :
    decide (Int.ofNat a > Int.ofNat b) = Nat.blt b a := by
  cases hB : Nat.blt b a with
  | true => exact decide_eq_true (Int.ofNat_lt.mpr (Nat.le_of_ble_eq_true hB))
  | false =>
    exact decide_eq_false (fun hLt => by
      have h := Nat.ble_eq_true_of_le (Int.ofNat_lt.mp hLt)
      change Nat.blt b a = true at h
      rw [hB] at h
      cases h)

private theorem evalBinOp_u32_eq {a b : Nat} (ha : a < Nat.pow 2 32)
    (hb : b < Nat.pow 2 32) :
    evalBinOp .eq (Spec.u32Val a) (Spec.u32Val b) = .ok (.bool (Nat.beq a b)) := by
  unfold evalBinOp Spec.u32Val
  dsimp only
  rw [ib_false (BinOp.eq.isShift) rfl]
  rw [ib_false (!(IntWidth.i32.beq IntWidth.i32 && (false == false))) rfl]
  rw [decode_u32 ha, decode_u32 hb, int_ofNat_beq]

private theorem evalBinOp_u32_gt {a b : Nat} (ha : a < Nat.pow 2 32)
    (hb : b < Nat.pow 2 32) :
    evalBinOp .gt (Spec.u32Val a) (Spec.u32Val b) = .ok (.bool (Nat.blt b a)) := by
  unfold evalBinOp Spec.u32Val
  dsimp only
  rw [ib_false (BinOp.gt.isShift) rfl]
  rw [ib_false (!(IntWidth.i32.beq IntWidth.i32 && (false == false))) rfl]
  rw [decode_u32 ha, decode_u32 hb, int_ofNat_gt]

private theorem truncateScalar_u32 {m : Nat} (h : m < Nat.pow 2 32) :
    truncateScalar .i32 false (Int.ofNat m) = .ok (⟨.i32, false, BitVec.ofNat 128 m⟩, false) := by
  have hOfInt : bvOfInt 128 (Int.ofNat m) = BitVec.ofNat 128 m := by
    unfold bvOfInt intEmod
    dsimp only [Int.natAbs, Int.toNat]
    have hMod : Nat.mod m (Nat.pow 2 128) = m :=
      Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
    change BitVec.ofNat 128 (Nat.mod m (Nat.pow 2 128)) = BitVec.ofNat 128 m
    rw [hMod]
  have hBne : (BitVec.ofNat 128 m != BitVec.ofNat 128 m) = false := by
    change (!(BitVec.ofNat 128 m == BitVec.ofNat 128 m)) = false
    rw [beq_self_eq_true]; rfl
  unfold truncateScalar
  rw [ib_false false rfl]
  dsimp only
  rw [hOfInt, trunc_i32_ofNat h, hBne]

private theorem evalBinOp_u32_add {a b : Nat} (ha : a < Nat.pow 2 32)
    (hb : b < Nat.pow 2 32) (hab : a + b < Nat.pow 2 32) :
    evalBinOp .add (Spec.u32Val a) (Spec.u32Val b) = .ok (Spec.u32Val (a + b)) := by
  unfold evalBinOp Spec.u32Val
  dsimp only
  rw [ib_false (BinOp.add.isShift) rfl]
  rw [ib_false (!(IntWidth.i32.beq IntWidth.i32 && (false == false))) rfl]
  rw [decode_u32 ha, decode_u32 hb]
  unfold evalArithOp
  dsimp only
  have hAdd : Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) := rfl
  rw [hAdd, truncateScalar_u32 hab]
  try dsimp only
  have hU : BinOp.add.isUnchecked = false := rfl
  simp only [hU, Bool.and_false]
  rfl

/-! ## Rvalues -/

/-- A non-`offset` binary operation on two primitive operands. -/
private theorem rv_binop {bl : List MirTy} {locals l1 l2 : List LocalSlot}
    {mem m1 m2 : MemoryState} {dstTy : MirTy} {op : BinOp} {lhs rhs : Operand}
    {a b res : Val}
    (hOp : op = .eq ∨ op = .gt ∨ op = .add)
    (h1 : evalPrimitiveOperandV2 bl locals mem lhs = .ok (a, l1, m1))
    (h2 : evalPrimitiveOperandV2 bl l1 m1 rhs = .ok (b, l2, m2))
    (hE : evalBinOp op a b = .ok res) :
    evalRvalueV2 bl locals mem dstTy (.binaryOp op lhs rhs) = .ok (res, l2, m2) := by
  have hGen : ∀ op' : BinOp, op' = .eq ∨ op' = .gt ∨ op' = .add →
      evalRvalueV2 bl locals mem dstTy (.binaryOp op' lhs rhs) =
        evalBinaryOpNonOffsetV2 bl locals mem dstTy op' lhs rhs := by
    intro op' h
    cases h with
    | inl h => subst h; rfl
    | inr h => cases h with
      | inl h => subst h; rfl
      | inr h => subst h; rfl
  rw [hGen op hOp]; unfold evalBinaryOpNonOffsetV2; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [hE]

/-- Variant `vi` of the payload enum `.adtEnum l vs` built from `fields`. -/
private theorem rv_aggAdt {bl : List MirTy} {locals l1 : List LocalSlot}
    {mem m1 : MemoryState} {l : AdtEnumLayout} {vs : List MirTy} {lay : LayoutData}
    {vi : Nat} {sl : StructLayout} {fieldTys : List MirTy} {fields : List Operand}
    {typed : List (MirTy × Val)}
    (hLay : layoutOfTyV2 (.adtEnum l vs) = some lay)
    (hV : Trusted.MirSemantics.getElem? vs vi = some (.struct_ sl fieldTys))
    (hDst : MirTy.beq (.adtEnum l vs) (.adtEnum l vs) = true)
    (hArgs : evalArgOperandsV2 bl locals mem fields = .ok (typed, l1, m1))
    (hTyped : typedArgsMatchV2 typed fieldTys = true)
    (hChk : checkValV2List (argValues typed) fieldTys = true) :
    evalRvalueV2 bl locals mem (.adtEnum l vs) (.aggregateAdtEnum (.adtEnum l vs) vi fields) =
      .ok (.adtVal vi (.tuple (argValues typed)), l1, m1) := by
  unfold evalRvalueV2
  try dsimp only
  rw [hLay]; try dsimp only
  rw [show adtVariantsV2 (.adtEnum l vs) = some vs from rfl]; try dsimp only
  rw [hV]; try dsimp only
  rw [ib_false (!MirTy.beq (.adtEnum l vs) (.adtEnum l vs)) (by rw [hDst]; rfl)]
  try dsimp only
  rw [hArgs]; try dsimp only
  rw [ib_false (!typedArgsMatchV2 typed fieldTys || !checkValV2List (argValues typed) fieldTys)
    (by rw [hTyped, hChk]; rfl)]

/-- One `_dst = rv` statement whose rvalue evaluates to `v`, stored into the
immediate local `dst`. -/
private theorem step_assign {p : Program} {frame : FrameState}
    {mem mem1 : MemoryState} {cm : CallerMemory} {body : Body} {bb : BasicBlock}
    {dst : LocalId} {rv : Rvalue} {dstTy : MirTy} {v : Val}
    {locals1 locals2 : List LocalSlot} {oldOpt : Option Val}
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
    (hHaz : checkAssignCopyHazardV2 body.locals frame.locals mem (.local dst)
      dstTy rv = .ok () := by rfl) :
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
  rw [hRv]; dsimp only
  rw [writePlaceDestV2_imm_ok hChk hGet hSet]; dsimp only; rw [hHaz]

/-- Take one step whose successor state evaluation computes, then normalize the
successor's structure projections. -/
local macro "step_rfl" : tactic =>
  `(tactic| (refine ChainStepV2.step rfl ?_; try dsimp only))

/-- Take one step proved by `h`, then normalize the successor. -/
local macro "step_by " h:term : tactic =>
  `(tactic| (refine ChainStepV2.step $h ?_; try dsimp only [argValues]))

/-! ## Return -/

private theorem chain_return {p : Program} {frame : FrameState}
    {cm : CallerMemory} {body : Body} {bb : BasicBlock}
    {retTy : MirTy} {retVal : Val}
    (hCM : validCallerMemory cm = true)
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
    (hRefs : refsValidInMem (entryMemoryWithCaller cm) retTy retVal = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy retVal) = true)
    (hNoRodata : hasEscapingRodataPtr cm (entryMemoryWithCaller cm) retTy retVal = false)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    ChainStepV2 p ⟨[frame], cm, entryMemoryWithCaller cm⟩
      (.done (.returned ⟨retVal, cm⟩)) := by
  apply ChainStepV2.base
  rw [evalStepV2_return_imm hB hBB hEnd hTerm hNoClean hRetTy hRetSlot hStay hRefs hDisj
    hNoRodata hNoDyn, returnMem_entry _ hCM]

/-! ## Value Checks -/

private theorem chk_tuple1 {x : Val} {t : MirTy} {sl : StructLayout}
    (h : checkValV2 x t = true) : checkValV2 (.tuple [x]) (.struct_ sl [t]) = true := by
  change (checkValV2 x t && true) = true
  rw [h]; rfl

private theorem chk_list1 {x : Val} {t : MirTy} (h : checkValV2 x t = true) :
    checkValV2List [x] [t] = true := by
  change (checkValV2 x t && true) = true
  rw [h]; rfl

private theorem chk_adt0 {l : AdtEnumLayout} {s0 s1 : MirTy} {p : Val}
    (h : checkValV2 p s0 = true) : checkValV2 (.adtVal 0 p) (.adtEnum l [s0, s1]) = true :=
  h

private theorem chk_adt1 {l : AdtEnumLayout} {s0 s1 : MirTy} {p : Val}
    (h : checkValV2 p s1 = true) : checkValV2 (.adtVal 1 p) (.adtEnum l [s0, s1]) = true :=
  h

private theorem u32_scalar {x : Val} (h : checkValV2 x u32T = true) :
    ∃ sv, x = .scalar sv := by
  cases x with
  | scalar sv => exact ⟨sv, rfl⟩
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | _ => cases h

private theorem tuple0_inv {p : Val} {sl : StructLayout}
    (h : checkValV2 p (.struct_ sl []) = true) : p = .tuple [] := by
  cases p with
  | tuple xs =>
    cases xs with
    | nil => rfl
    | cons _ _ => cases h
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | _ => cases h

private theorem tuple1_inv {p : Val} {t : MirTy} {sl : StructLayout}
    (h : checkValV2 p (.struct_ sl [t]) = true) :
    ∃ x, p = .tuple [x] ∧ checkValV2 x t = true := by
  cases p with
  | tuple xs =>
    cases xs with
    | nil => cases h
    | cons x rest =>
      cases rest with
      | nil =>
        refine ⟨x, rfl, ?_⟩
        change (checkValV2 x t && true) = true at h
        rw [Bool.and_true] at h
        exact h
      | cons y ys =>
        change (checkValV2 x t && checkValV2List (y :: ys) []) = true at h
        rw [show checkValV2List (y :: ys) [] = false from rfl, Bool.and_false] at h
        cases h
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | _ => cases h

private theorem adt2_inv {r : Val} {l : AdtEnumLayout} {s0 s1 : MirTy}
    (h : checkValV2 r (.adtEnum l [s0, s1]) = true) :
    (∃ p, r = .adtVal 0 p ∧ checkValV2 p s0 = true) ∨
    (∃ p, r = .adtVal 1 p ∧ checkValV2 p s1 = true) := by
  cases r with
  | adtVal i p =>
    cases i with
    | zero => exact .inl ⟨p, rfl, h⟩
    | succ j =>
      cases j with
      | zero => exact .inr ⟨p, rfl, h⟩
      | succ _ => cases h
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | _ => cases h

/-- The three shapes of a well-typed `Result<u32, E>` value. -/
private theorem result_inv {r : Val} (h : checkValV2 r resT = true) :
    (∃ sv, r = .adtVal 0 (.tuple [.scalar sv]) ∧ checkValV2 (.scalar sv) u32T = true) ∨
    (∃ sv, r = .adtVal 1 (.tuple [.adtVal 1 (.tuple [.scalar sv])]) ∧
      checkValV2 (.scalar sv) u32T = true) ∨
    r = .adtVal 1 (.tuple [.adtVal 0 (.tuple [])]) := by
  rcases adt2_inv h with ⟨p, hr, hp⟩ | ⟨p, hr, hp⟩
  · let ⟨x, hx, hxc⟩ := tuple1_inv hp
    let ⟨sv, hsv⟩ := u32_scalar hxc
    subst hr hx hsv
    exact .inl ⟨sv, rfl, hxc⟩
  · let ⟨e, he, hec⟩ := tuple1_inv hp
    subst hr he
    rcases adt2_inv hec with ⟨p2, he2, hp2⟩ | ⟨p2, he2, hp2⟩
    · rw [he2, tuple0_inv hp2]
      exact .inr (.inr rfl)
    · let ⟨x, hx, hxc⟩ := tuple1_inv hp2
      let ⟨sv, hsv⟩ := u32_scalar hxc
      subst he2 hx hsv
      exact .inr (.inl ⟨sv, rfl, hxc⟩)

private theorem checkArgs_one {args : List Val} {t : MirTy}
    (h : checkArgsMatchV2 args [t] = true) :
    ∃ v, args = [v] ∧ checkValV2 v t = true := by
  cases args with
  | nil => cases h
  | cons v rest =>
    cases rest with
    | nil =>
      refine ⟨v, rfl, ?_⟩
      change (checkValV2 v t && true) = true at h
      rw [Bool.and_true] at h
      exact h
    | cons w ws =>
      change (checkValV2 v t && checkArgsMatchV2 (w :: ws) []) = true at h
      rw [show checkArgsMatchV2 (w :: ws) [] = false from rfl, Bool.and_false] at h
      cases h

/-! ## Body 0: `checked` -/

private theorem body0_static :
    BodyStaticAdmittedV2 (entryProgForBody Captured.program 0) Captured.body_0 = true := by
  unfold BodyStaticAdmittedV2; decide

private theorem body0_chain (n : Nat) (hn : n < Nat.pow 2 32) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    ChainStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨(entryProgForBody Captured.program 0).entryDefId, 0, 0,
        initLocalsLoop Captured.body_0 [Spec.u32Val n] 0 Captured.body_0.locals,
        none, none, none⟩], cm, entryMemoryWithCaller cm⟩
      (.done (.returned ⟨Spec.checkedResult n, cm⟩)) := by
  have hL : initLocalsLoop Captured.body_0 [Spec.u32Val n] 0 Captured.body_0.locals =
      [.immediate none, .immediate (some (Spec.u32Val n)), .dead, .dead, .dead,
       .immediate none, .dead, .dead, .dead, .dead, .immediate none, .dead, .dead,
       .dead, .dead] := rfl
  rw [hL]
  have hChk := chk_u32 hn
  -- bb0: `_4 = copy _1; _3 = Eq(move _4, 0_u32); switchInt(move _3)`.
  step_rfl
  step_rfl
  step_rfl
  step_by (step_assign rfl rfl rfl rfl rfl hChk rfl rfl)
  cases hz : Nat.beq n 0 with
  | true =>
    have hE : evalBinOp .eq (Spec.u32Val n) (Spec.u32Val 0) = .ok (.bool true) := by
      rw [evalBinOp_u32_eq hn (by decide), hz]
    have hR : Spec.checkedResult n = .adtVal 1 (.tuple [.adtVal 0 (.tuple [])]) := by
      unfold Spec.checkedResult; rw [hz]; rfl
    rw [hR]
    step_by (step_assign rfl rfl rfl rfl (rv_binop (.inl rfl) rfl rfl hE) rfl rfl rfl)
    step_rfl
    -- bb1: `_6 = E::Zero; _0 = Err(move _6)`.
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    exact chain_return hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | false =>
    have hE : evalBinOp .eq (Spec.u32Val n) (Spec.u32Val 0) = .ok (.bool false) := by
      rw [evalBinOp_u32_eq hn (by decide), hz]
    step_by (step_assign rfl rfl rfl rfl (rv_binop (.inl rfl) rfl rfl hE) rfl rfl rfl)
    step_rfl
    -- bb2: `_9 = copy _1; _8 = Gt(move _9, 100_u32); switchInt(move _8)`.
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    step_rfl
    step_by (step_assign rfl rfl rfl rfl rfl hChk rfl rfl)
    cases hg : Nat.blt 100 n with
    | true =>
      have hG : evalBinOp .gt (Spec.u32Val n) (Spec.u32Val 100) = .ok (.bool true) := by
        rw [evalBinOp_u32_gt hn (by decide), hg]
      have hR : Spec.checkedResult n =
          .adtVal 1 (.tuple [.adtVal 1 (.tuple [Spec.u32Val n])]) := by
        unfold Spec.checkedResult; rw [hz, hg]; rfl
      rw [hR]
      step_by (step_assign rfl rfl rfl rfl (rv_binop (.inr (.inl rfl)) rfl rfl hG)
        rfl rfl rfl)
      step_rfl
      -- bb3: `_12 = copy _1; _11 = E::TooBig(move _12); _0 = Err(move _11)`.
      step_rfl
      step_rfl
      step_rfl
      step_by (step_assign rfl rfl rfl rfl rfl hChk rfl rfl)
      step_by (step_assign rfl rfl rfl rfl
        (rv_aggAdt rfl rfl rfl rfl rfl (chk_list1 hChk))
        (chk_adt1 (chk_tuple1 hChk)) rfl rfl)
      step_rfl
      step_by (step_assign rfl rfl rfl rfl
        (rv_aggAdt rfl rfl rfl rfl rfl (chk_list1 (chk_adt1 (chk_tuple1 hChk))))
        (chk_adt1 (chk_tuple1 (chk_adt1 (chk_tuple1 hChk)))) rfl rfl)
      step_rfl
      step_rfl
      step_rfl
      step_rfl
      exact chain_return hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | false =>
      have hG : evalBinOp .gt (Spec.u32Val n) (Spec.u32Val 100) = .ok (.bool false) := by
        rw [evalBinOp_u32_gt hn (by decide), hg]
      have hLe : n ≤ 100 := Nat.le_of_not_lt (fun hlt => by
        rw [Nat.blt_eq.mpr hlt] at hg; cases hg)
      have hn1 : n + 1 < Nat.pow 2 32 :=
        Nat.lt_of_le_of_lt (Nat.succ_le_succ hLe) (by decide)
      have hA : evalBinOp .add (Spec.u32Val n) (Spec.u32Val 1) =
          .ok (Spec.u32Val (n + 1)) :=
        evalBinOp_u32_add hn (by decide) hn1
      have hChk1 := chk_u32 hn1
      have hR : Spec.checkedResult n = .adtVal 0 (.tuple [Spec.u32Val (n + 1)]) := by
        unfold Spec.checkedResult; rw [hz, hg]; rfl
      rw [hR]
      step_by (step_assign rfl rfl rfl rfl (rv_binop (.inr (.inl rfl)) rfl rfl hG)
        rfl rfl rfl)
      step_rfl
      -- bb4: `_14 = copy _1; _13 = Add(move _14, 1_u32); _0 = Ok(move _13)`.
      step_rfl
      step_rfl
      step_rfl
      step_rfl
      step_rfl
      step_rfl
      step_by (step_assign rfl rfl rfl rfl rfl hChk rfl rfl)
      step_by (step_assign rfl rfl rfl rfl (rv_binop (.inr (.inr rfl)) rfl rfl hA)
        hChk1 rfl rfl)
      step_rfl
      step_by (step_assign rfl rfl rfl rfl
        (rv_aggAdt rfl rfl rfl rfl rfl (chk_list1 hChk1))
        (chk_adt0 (chk_tuple1 hChk1)) rfl rfl)
      step_rfl
      step_rfl
      exact chain_return hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem body0_ok (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.scalar sv] =>
      BehaviorV2 (entryProgForBody Captured.program 0) q
        (TerminalOut.returned ⟨Spec.checkedResult sv.bits.toNat, q.callerMem⟩)
    | _ => False := by
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 0)
    (body := Captured.body_0) rfl body0_static hValid
  have ⟨hCM, hArgs, _, _, _⟩ := hValid
  let ⟨v, hQ, hv⟩ := checkArgs_one (t := u32T) hArgs
  let ⟨sv, hsv⟩ := u32_scalar hv
  subst hsv
  have ⟨hLt, hCanon⟩ := u32_canon hv
  rw [hQ, hCanon] at hInit
  have hRes := spec_and_behaviorV2_of_chainStep hInit (body0_chain _ hLt _ hCM)
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact hRes.2

/-! ## Body 1: `payload` -/

private theorem body1_static :
    BodyStaticAdmittedV2 (entryProgForBody Captured.program 1) Captured.body_1 = true := by
  unfold BodyStaticAdmittedV2; decide

private theorem body1_init_locals (r : Val) :
    initLocalsLoop Captured.body_1 [r] 0 Captured.body_1.locals =
      [.immediate none, .immediate (some r), .immediate none, .immediate none, .dead,
       .dead] := rfl

/-- `Ok(v)`: `discriminant(_1) = 0`, then
`_4 = copy (_1 as Ok).0; _0 = copy _4`. -/
private theorem body1_ok_chain (sv : ScalarVal) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) (hChk : checkValV2 (.scalar sv) u32T = true) :
    ChainStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨(entryProgForBody Captured.program 1).entryDefId, 0, 0,
        initLocalsLoop Captured.body_1 [.adtVal 0 (.tuple [.scalar sv])] 0
          Captured.body_1.locals, none, none, none⟩], cm, entryMemoryWithCaller cm⟩
      (.done (.returned ⟨.scalar sv, cm⟩)) := by
  rw [body1_init_locals]
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_by (step_assign rfl rfl rfl rfl rfl hChk rfl rfl)
  step_by (step_assign rfl rfl rfl rfl rfl hChk rfl rfl)
  step_rfl
  step_rfl
  exact chain_return hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `Err(E::TooBig(v))`: `discriminant(_1) = 1` and
`discriminant((_1 as Err).0) = 1`, then
`_5 = copy (((_1 as Err).0 as TooBig).0); _0 = copy _5`. -/
private theorem body1_tooBig_chain (sv : ScalarVal) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) (hChk : checkValV2 (.scalar sv) u32T = true) :
    ChainStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨(entryProgForBody Captured.program 1).entryDefId, 0, 0,
        initLocalsLoop Captured.body_1 [.adtVal 1 (.tuple [.adtVal 1 (.tuple [.scalar sv])])] 0
          Captured.body_1.locals, none, none, none⟩], cm, entryMemoryWithCaller cm⟩
      (.done (.returned ⟨.scalar sv, cm⟩)) := by
  rw [body1_init_locals]
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_by (step_assign rfl rfl rfl rfl rfl hChk rfl rfl)
  step_by (step_assign rfl rfl rfl rfl rfl hChk rfl rfl)
  step_rfl
  step_rfl
  exact chain_return hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `Err(E::Zero)`: `discriminant(_1) = 1` and
`discriminant((_1 as Err).0) = 0`, then `_0 = const 0_u32`. -/
private theorem body1_zero_chain (cm : CallerMemory) (hCM : validCallerMemory cm = true) :
    ChainStepV2 (entryProgForBody Captured.program 1)
      ⟨[⟨(entryProgForBody Captured.program 1).entryDefId, 0, 0,
        initLocalsLoop Captured.body_1 [.adtVal 1 (.tuple [.adtVal 0 (.tuple [])])] 0
          Captured.body_1.locals, none, none, none⟩], cm, entryMemoryWithCaller cm⟩
      (.done (.returned ⟨Spec.u32Val 0, cm⟩)) := by
  rw [body1_init_locals]
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  step_rfl
  exact chain_return hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem body1_ok (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [.adtVal 0 (.tuple [v])] =>
      BehaviorV2 (entryProgForBody Captured.program 1) q
        (TerminalOut.returned ⟨v, q.callerMem⟩)
    | [.adtVal 1 (.tuple [.adtVal 1 (.tuple [v])])] =>
      BehaviorV2 (entryProgForBody Captured.program 1) q
        (TerminalOut.returned ⟨v, q.callerMem⟩)
    | [.adtVal 1 (.tuple [.adtVal 0 (.tuple [])])] =>
      BehaviorV2 (entryProgForBody Captured.program 1) q
        (TerminalOut.returned ⟨Spec.u32Val 0, q.callerMem⟩)
    | _ => False := by
  have hInit := initStateV2_ok_of (p := entryProgForBody Captured.program 1)
    (body := Captured.body_1) rfl body1_static hValid
  have ⟨hCM, hArgs, _, _, _⟩ := hValid
  let ⟨r, hQ, hr⟩ := checkArgs_one (t := resT) hArgs
  rw [hQ] at hInit
  rcases result_inv hr with ⟨sv, hr', hChk⟩ | ⟨sv, hr', hChk⟩ | hr'
  · subst hr'
    have hRes := spec_and_behaviorV2_of_chainStep hInit (body1_ok_chain sv _ hCM hChk)
    refine ⟨hRes.1, ?_⟩
    rw [hQ]
    exact hRes.2
  · subst hr'
    have hRes := spec_and_behaviorV2_of_chainStep hInit (body1_tooBig_chain sv _ hCM hChk)
    refine ⟨hRes.1, ?_⟩
    rw [hQ]
    exact hRes.2
  · subst hr'
    have hRes := spec_and_behaviorV2_of_chainStep hInit (body1_zero_chain _ hCM)
    refine ⟨hRes.1, ?_⟩
    rw [hQ]
    exact hRes.2

/-! ## Top-Level `CrateTheoremV2` -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro defId body hGet
    cases defId with
    | zero =>
      injection hGet with hEq; subst hEq
      exact ⟨rfl, body0_static, fun q hV _ => (body0_ok q hV).1⟩
    | succ d1 =>
      cases d1 with
      | zero =>
        injection hGet with hEq; subst hEq
        exact ⟨rfl, body1_static, fun q hV _ => (body1_ok q hV).1⟩
      | succ _ => cases hGet
  · exact ⟨⟨Captured.body_0, rfl, rfl, fun q hV => (body0_ok q hV).2⟩,
      ⟨Captured.body_1, rfl, rfl, fun q hV => (body1_ok q hV).2⟩⟩

end Proof
