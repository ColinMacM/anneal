-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Data.Int.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Control.Except
import Trusted
import Trusted.Correspondence
import Anneal.MirWp
import Anneal.MirCorrespondence.Codec
import Anneal.MirCorrespondence.SimHelpers
import Anneal.MirCorrespondence.ScalarEquiv
import Anneal.MirCorrespondence.EnumEquiv
import Anneal.MirCorrespondence.MemRoundTrip
import Anneal.MirCorrespondence.RvalueStep
import Anneal.MirCorrespondence.StmtTermStep.Helpers
import Anneal.MirCorrespondence.StmtTermStep.Statement
import Anneal.MirCorrespondence.StmtTermStep.Return
import Anneal.MirCorrespondence.StmtTermStep.Terminator
import Anneal.MirCorrespondence.StmtTermStep.CallPush
import Anneal.MirCorrespondence.StmtTermStep.CallArgs
import Anneal.MirCorrespondence.StmtTermStep.CallFrame

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open StmtTermStepInternal

/-!
# `ExecutionMachine.step` Simulation (`EvalRefStepEqClaim`)
(`Anneal.MirCorrespondence.StmtTermStep.EvalStep`)

Multi-frame stack simulation helpers and the top-level single-step
correspondence theorem `evalRefStep_eq_base : EvalRefStepEqClaim`.
-/

private theorem array_eq_singleton_of_toList_reverse {α : Type} {xs : Array α} {x : α}
    (h : xs.toList.reverse = [x]) : xs = Array.mk [x] := by
  cases xs with
  | mk l =>
    dsimp only at h
    have h_rev := congrArg List.reverse h
    rw [List.reverse_reverse] at h_rev
    exact congrArg Array.mk h_rev

private theorem array_eq_push_of_toList_reverse {α : Type} {xs : Array α}
    {top : α} {rest : List α}
    (h : xs.toList.reverse = top :: rest) :
    xs = (⟨rest.reverse⟩ : Array α).push top := by
  cases xs with
  | mk l =>
    dsimp only at h
    have h_rev := congrArg List.reverse h
    rw [List.reverse_reverse, List.reverse_cons] at h_rev
    dsimp only [Array.push]
    rw [List.concat_eq_append]
    exact congrArg Array.mk h_rev

private theorem frameSimInv_root_eq_mkGenSimState (rp : RefProg) (_p : Program)
    (f : FrameState) (body : Body) (rbody : RefBody)
    (retPlace : Miri.Interpreter.MPlaceTy Miri.Memory.Provenance)
    (cache : List Bool) (topRel? : Option Nat)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (rframes : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (rf : Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra)
    (h_rev : rframes.toList.reverse = [rf])
    (h_rf : rf = mkRefMiriFrame rp.types f.defId rbody f.blockIdx f.stmtIdx
      (liftLocalsCached rp.types body.locals f.locals cache) retPlace) :
    let ctx : SimFrameCtx := { SimFrameCtx.root f.defId retPlace with topRel? := topRel? }
    mkRefMiriStackState rframes topRel? mem ctrl cm =
      mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache mem ctrl cm := by
  rw [array_eq_singleton_of_toList_reverse h_rev, h_rf]
  rfl

private theorem callFrameSimInv_push_eq_mkGenSimState (rp : RefProg) (_p : Program)
    (f : FrameState) (body : Body) (rbody : RefBody)
    (cache : List Bool) (fnTag callerIdx : Nat) (dstLocalId : LocalId) (dstTy : MirTy)
    (retTarget? : Option BasicBlockId) (topRel? : Option Nat)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (rframes : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (rcallee : Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra)
    (rrestFrames : List (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (h_rev : rframes.toList.reverse = rcallee :: rrestFrames)
    (h_rf : rcallee = mkRefMiriCallFrame rp.types fnTag rbody f.blockIdx f.stmtIdx
      (liftLocalsCached rp.types body.locals f.locals cache) callerIdx dstLocalId dstTy retTarget?) :
    let ctx : SimFrameCtx := SimFrameCtx.call rp.types ⟨rrestFrames.reverse⟩ topRel? fnTag
      callerIdx dstLocalId dstTy retTarget?
    mkRefMiriStackState rframes topRel? mem ctrl cm =
      mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache mem ctrl cm := by
  rw [array_eq_push_of_toList_reverse h_rev, h_rf]
  rfl

private theorem framesSimInv_length_eq {rp : RefProg} {p : Program}
    {retPlace : Miri.Interpreter.MPlaceTy Miri.Memory.Provenance}
    {fs : List FrameState}
    {rfs : List (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra)}
    (h : FramesSimInv rp p retPlace fs rfs) : rfs.length = fs.length := by
  induction h with
  | root => rfl
  | push _ _ _ _ _ _ _ _ _ _ _ _ ih => simp [ih]

private theorem activeThread?_mkRefMiriStackState
    (frames : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (topRel? : Option Nat)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory) :
    (match (mkRefMiriStackState frames topRel? mem ctrl cm).machine.threads.activeThread? with
     | some th => th.topUserRelevantFrame
     | none => none) = topRel? := rfl

private theorem mkRefMiriStackState_activeThread?
    (frames : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (topRel? : Option Nat)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory) :
    ∃ th,
      (mkRefMiriStackState frames topRel? mem ctrl cm).machine.threads.activeThread? = some th ∧
      th.topUserRelevantFrame = topRel? :=
  ⟨_, rfl, rfl⟩

private theorem attachCallers_nil (r : Trusted.MirSemantics.StepResult State TerminalOut) :
    attachCallers [] r = r := rfl

private theorem updateCacheLoop_stepTouchesLocal_stmt (body : Body) (f : FrameState)
    (bb : BasicBlock) (stmt : StatementKind)
    (h_bb : MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (h_st : MirSemantics.getElem? bb.statements f.stmtIdx = some stmt)
    (cache : List Bool) :
    updateCacheLoop (stepTouchesLocal body f) 0 cache = stmtCacheTouch stmt cache := by
  cases stmt with
  | nop | storageLive _ | storageDead _ | placeMention _
  | intrinsicAssume _ | intrinsicCopyNonoverlapping _ _ _ _
  | setDiscriminant _ _ | unsupported =>
    have h_fn : stepTouchesLocal body f = fun _ => false := by
      funext idx; dsimp only [stepTouchesLocal]; rw [h_bb]; dsimp only; rw [h_st]
    rw [h_fn]; exact updateCacheLoop_false _ 0 cache (fun _ _ => rfl)
  | assign dst rv =>
    have h_fn : stepTouchesLocal body f =
        fun idx => Nat.beq dst.localId idx || rvalueTouchesLocal rv idx := by
      funext idx; dsimp only [stepTouchesLocal]; rw [h_bb]; dsimp only; rw [h_st]
    rw [h_fn]; exact updateCacheLoop_rvalueCacheTouch dst.localId rv cache

private theorem updateCacheLoop_stepTouchesLocal_term (body : Body) (f : FrameState)
    (bb : BasicBlock)
    (h_bb : MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (h_st : MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (h_len : Nat.beq f.stmtIdx bb.statements.length = true)
    (cache : List Bool) :
    updateCacheLoop (stepTouchesLocal body f) 0 cache = termCacheTouch bb.terminator cache := by
  have h_fn_gen :
      stepTouchesLocal body f =
        match bb.terminator with
        | .switchInt discr _ => operandTouchesLocal discr
        | .assert cond _ _ _ _ => operandTouchesLocal cond
        | _ => fun _ => false := by
    funext idx
    dsimp only [stepTouchesLocal]
    rw [h_bb]; dsimp only; rw [h_st]; dsimp only; rw [h_len, ite_true_eq]
    cases bb.terminator <;> rfl
  rw [h_fn_gen]
  cases h_t : bb.terminator with
  | switchInt discr _ => exact updateCacheLoop_operandCacheTouch cache discr
  | assert cond _ _ _ _ => exact updateCacheLoop_operandCacheTouch cache cond
  | goto _ | return_ | unreachable | unwindResume
  | call _ _ _ _ _ | sysrootCall _ _ _ _ _ | coreCall _ _ _ _ _ | unsupported
  | callNe _ _ _ _ _ | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _
  | callIndirect _ _ _ _ _ _ | drop _ _ _ | osSync _ _ _ _ _ =>
    exact updateCacheLoop_false _ 0 cache (fun _ _ => rfl)

private theorem calleeTys_head_eq_of_beq {tys : List MirTy} {retTy dstTy : MirTy}
    (h_get : MirSemantics.getElem? tys 0 = some retTy)
    (h_beq : dstTy.beq retTy = true) :
    tys[0]?.getD .unit = dstTy := by
  cases tys with
  | nil => cases h_get
  | cons hd _ =>
    injection h_get with h_hd
    subst h_hd
    exact (MirTy.eq_of_beq h_beq).symm

private theorem decodeTerminator_call_inv {types : List MirTy}
    {callee : DefId} {rargs : List RefOperand} {rdst : RefPlace}
    {tgt : Option BasicBlockId} {unwind : UnwindAction} {t : TerminatorKind}
    (h : decodeTerminator types (.call callee rargs rdst tgt unwind) = some t) :
    ∃ args dst,
      mapOption (decodeOperand types) rargs = some args ∧
      decodePlace types rdst = some dst ∧
      t = .call callee args dst tgt unwind := by
  dsimp only [decodeTerminator, optMap2] at h
  cases h_a : mapOption (decodeOperand types) rargs with
  | none => rw [h_a] at h; cases h
  | some args =>
    rw [h_a] at h
    cases h_d : decodePlace types rdst with
    | none => rw [h_d] at h; cases h
    | some dst =>
      rw [h_d] at h
      injection h with h_eq
      exact ⟨args, dst, rfl, rfl, h_eq.symm⟩

private theorem decodeTerminator_sysrootCall_inv {types : List MirTy}
    {op : SysrootNumOp} {rargs : List RefOperand} {rdst : RefPlace}
    {tgt : Option BasicBlockId} {unwind : UnwindAction} {t : TerminatorKind}
    (h : decodeTerminator types (.sysrootCall op rargs rdst tgt unwind) = some t) :
    ∃ args dst,
      mapOption (decodeOperand types) rargs = some args ∧
      decodePlace types rdst = some dst ∧
      t = .sysrootCall op args dst tgt unwind := by
  dsimp only [decodeTerminator, optMap2] at h
  cases h_a : mapOption (decodeOperand types) rargs with
  | none => rw [h_a] at h; cases h
  | some args =>
    rw [h_a] at h
    cases h_d : decodePlace types rdst with
    | none => rw [h_d] at h; cases h
    | some dst =>
      rw [h_d] at h
      injection h with h_eq
      exact ⟨args, dst, rfl, rfl, h_eq.symm⟩

private theorem decodeBody_argumentCount {types : List MirTy} {rbody : RefBody} {body : Body}
    (h : decodeBody types rbody = some body) :
    rbody.argumentCount = body.argumentCount :=
  (decodeBody_inv h).1

private theorem decodeBody_locals {types : List MirTy} {rbody : RefBody} {body : Body}
    (h : decodeBody types rbody = some body) :
    decodeLocalTys types rbody.locals = some body.locals :=
  (decodeBody_inv h).2.1

private theorem updateCacheLoop_callTouchesCallerLocal (body : Body) (f : FrameState)
    (bb : BasicBlock) (args : List Operand) (dst : Place) (cache : List Bool)
    (h_bb : MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (h_t : (∃ callee tgt uw, bb.terminator = .call callee args dst tgt uw) ∨
      (∃ op tgt uw, bb.terminator = .sysrootCall op args dst tgt uw)) :
    updateCacheLoop (callTouchesCallerLocal body f) 0 cache =
      callCacheTouch dst.localId args cache := by
  have h_fn : callTouchesCallerLocal body f =
      fun idx => Nat.beq dst.localId idx || args.any fun a => operandTouchesLocal a idx := by
    funext idx
    dsimp only [callTouchesCallerLocal]
    rw [h_bb]; dsimp only
    cases h_t with
    | inl h1 => let ⟨_, _, _, h_bt⟩ := h1; rw [h_bt]
    | inr h2 => let ⟨_, _, _, h_bt⟩ := h2; rw [h_bt]
  rw [h_fn]
  exact updateCacheLoop_callCacheTouch dst.localId args cache

private theorem decodeTerminator_ne_call {types : List MirTy}
    {rt : RefTerminatorKind} {t : TerminatorKind}
    (h_nc : (∀ c a d g u, rt ≠ .call c a d g u) ∧ (∀ o a d g u, rt ≠ .sysrootCall o a d g u))
    (h_dec : decodeTerminator types rt = some t) :
    (∀ c a d g u, t ≠ .call c a d g u) ∧ (∀ o a d g u, t ≠ .sysrootCall o a d g u) := by
  cases rt with
  | call c a d g u => exact False.elim (h_nc.1 c a d g u rfl)
  | sysrootCall o a d g u => exact False.elim (h_nc.2 o a d g u rfl)
  | switchInt discr _ =>
    dsimp only [decodeTerminator, optMap] at h_dec
    cases h_op : decodeOperand types discr with
    | none => rw [h_op] at h_dec; cases h_dec
    | some _ =>
    rw [h_op] at h_dec; cases h_dec
    constructor <;> (intro _ _ _ _ _ h; cases h)
  | assert cond _ _ _ _ =>
    dsimp only [decodeTerminator, optMap] at h_dec
    cases h_op : decodeOperand types cond with
    | none => rw [h_op] at h_dec; cases h_dec
    | some _ =>
      rw [h_op] at h_dec; cases h_dec
      constructor <;> (intro _ _ _ _ _ h; cases h)
  | goto _ | return_ | unreachable | unwindResume | unsupported =>
    dsimp only [decodeTerminator] at h_dec
    cases h_dec
    constructor <;> (intro _ _ _ _ _ h; cases h)
  | coreCall _ rargs rdst _ _ | callNe _ rargs rdst _ _
  | callVia _ _ rargs rdst _ _ | vtableCall _ _ rargs rdst _ _
  | osSync _ rargs rdst _ _ =>
    dsimp only [decodeTerminator, optMap2] at h_dec
    cases h_a : mapOption (decodeOperand types) rargs with
    | none => rw [h_a] at h_dec; cases h_dec
    | some _ =>
      rw [h_a] at h_dec
      cases h_d : decodePlace types rdst with
      | none => rw [h_d] at h_dec; cases h_dec
      | some _ =>
        rw [h_d] at h_dec; cases h_dec
        constructor <;> (intro _ _ _ _ _ h; cases h)
  | callIndirect _ rfunc rargs rdst _ _ =>
    dsimp only [decodeTerminator] at h_dec
    cases h_f : decodeOperand types rfunc with
    | none => rw [h_f] at h_dec; cases h_dec
    | some _ =>
      rw [h_f] at h_dec
      cases h_a : mapOption (decodeOperand types) rargs with
      | none => rw [h_a] at h_dec; cases h_dec
      | some _ =>
        rw [h_a] at h_dec
        cases h_d : decodePlace types rdst with
        | none => rw [h_d] at h_dec; cases h_dec
        | some _ =>
          rw [h_d] at h_dec; cases h_dec
          constructor <;> (intro _ _ _ _ _ h; cases h)
  | drop rplace _ _ =>
    dsimp only [decodeTerminator, optMap] at h_dec
    cases h_p : decodePlace types rplace with
    | none => rw [h_p] at h_dec; cases h_dec
    | some _ =>
      rw [h_p] at h_dec; cases h_dec
      constructor <;> (intro _ _ _ _ _ h; cases h)

private theorem array_back?_push {α : Type} (arr : Array α) (x : α) :
    (arr.push x).back? = some x := by
  simp [Array.back?]

private theorem array_reverse_cons_push {α : Type} (hd : α) (tl : List α) :
    (⟨(hd :: tl).reverse⟩ : Array α) = (⟨tl.reverse⟩ : Array α).push hd := by
  simp [Array.push, List.reverse_cons, List.concat_eq_append]

private theorem getElem?_liftLocalsCached_layout_isSome (types : List MirTy) :
    ∀ (tys : List MirTy) (slots : List LocalSlot) (cache : List Bool) (id : Nat)
      {ls : Miri.Interpreter.LocalState Miri.Memory.Provenance Miri.Interpreter.LocalLayout},
      tys.length = slots.length →
      slots.length = cache.length →
      MirSemantics.getElem? (liftLocalsCached types tys slots cache) id = some ls →
      ls.layout.isSome = true →
      MirSemantics.getElem? cache id = some true
  | [], _, _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, h1, _, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, _, h2, _, _ => by cases h2
  | ty :: tys, slot :: slots, b :: bs, 0, ls, _, _, h_get, h_is => by
    dsimp only [liftLocalsCached, MirSemantics.getElem?] at h_get
    injection h_get with h_eq
    subst h_eq
    cases b with
    | true => rfl
    | false => dsimp only [refLocalStateOfSlotWithCache] at h_is; cases h_is
  | ty :: tys, slot :: slots, b :: bs, i + 1, ls, h1, h2, h_get, h_is =>
    getElem?_liftLocalsCached_layout_isSome types tys slots bs i
      (Nat.succ.inj h1) (Nat.succ.inj h2) h_get h_is

private theorem getElem?_replicate_true :
    ∀ {xs : List α} {i : Nat} {x : α},
      MirSemantics.getElem? xs i = some x →
      MirSemantics.getElem? (List.replicate xs.length true) i = some true
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, _, h => getElem?_replicate_true (xs := xs) h

private theorem decodeTerminator_ne_return {types : List MirTy}
    {rt : RefTerminatorKind} {t : TerminatorKind}
    (h_nr : rt ≠ .return_)
    (h_dec : decodeTerminator types rt = some t) :
    t ≠ .return_ := by
  cases rt with
  | return_ => exact False.elim (h_nr rfl)
  | goto _ | unreachable | unwindResume | unsupported =>
    dsimp only [decodeTerminator] at h_dec
    cases h_dec
    intro h_eq; cases h_eq
  | switchInt discr _ =>
    dsimp only [decodeTerminator, optMap] at h_dec
    cases h_op : decodeOperand types discr with
    | none => rw [h_op] at h_dec; cases h_dec
    | some _ => rw [h_op] at h_dec; cases h_dec; intro h_eq; cases h_eq
  | assert cond _ _ _ _ =>
    dsimp only [decodeTerminator, optMap] at h_dec
    cases h_op : decodeOperand types cond with
    | none => rw [h_op] at h_dec; cases h_dec
    | some _ => rw [h_op] at h_dec; cases h_dec; intro h_eq; cases h_eq
  | call _ rargs rdst _ _ | sysrootCall _ rargs rdst _ _
  | coreCall _ rargs rdst _ _ | callNe _ rargs rdst _ _
  | callVia _ _ rargs rdst _ _ | vtableCall _ _ rargs rdst _ _
  | osSync _ rargs rdst _ _ =>
    dsimp only [decodeTerminator, optMap2] at h_dec
    cases h_a : mapOption (decodeOperand types) rargs with
    | none => rw [h_a] at h_dec; cases h_dec
    | some _ =>
      rw [h_a] at h_dec
      cases h_d : decodePlace types rdst with
      | none => rw [h_d] at h_dec; cases h_dec
      | some _ => rw [h_d] at h_dec; cases h_dec; intro h_eq; cases h_eq
  | callIndirect _ rfunc rargs rdst _ _ =>
    dsimp only [decodeTerminator] at h_dec
    cases h_f : decodeOperand types rfunc with
    | none => rw [h_f] at h_dec; cases h_dec
    | some _ =>
      rw [h_f] at h_dec
      cases h_a : mapOption (decodeOperand types) rargs with
      | none => rw [h_a] at h_dec; cases h_dec
      | some _ =>
        rw [h_a] at h_dec
        cases h_d : decodePlace types rdst with
        | none => rw [h_d] at h_dec; cases h_dec
        | some _ => rw [h_d] at h_dec; cases h_dec; intro h_eq; cases h_eq
  | drop rplace _ _ =>
    dsimp only [decodeTerminator, optMap] at h_dec
    cases h_p : decodePlace types rplace with
    | none => rw [h_p] at h_dec; cases h_dec
    | some _ => rw [h_p] at h_dec; cases h_dec; intro h_eq; cases h_eq

private theorem array_set_push_last {α : Type} (arr : Array α) (x y : α)
    (h : (arr.push x).size - 1 < (arr.push x).size) :
    (arr.push x).set ((arr.push x).size - 1) y h = arr.push y := by
  apply Array.toList_inj.mp
  simp [Array.push, List.concat_eq_append]

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases h_b : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true h_b))

private theorem nat_beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases h : Nat.beq a b with
  | true =>
    have h_eq : a = b := Nat.eq_of_beq_eq_true h
    rw [h_eq]; exact (Nat.beq_refl _).symm
  | false =>
    cases h2 : Nat.beq b a with
    | false => rfl
    | true =>
      have h_eq : b = a := Nat.eq_of_beq_eq_true h2
      rw [h_eq, Nat.beq_refl] at h; cases h

/-- In Profile v1, no non-`return` terminator produces `.done` (failing
`.assert` terminators fail closed with `.fault .unsupported`). -/
private theorem evalTerminator_done_aborted_of_ne_return {body : Body}
    {bb : BasicBlock} {f : FrameState} {mem : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {lh : Bool} {out : TerminalOut}
    (h_nr : bb.terminator ≠ .return_)
    (h_ev : evalTerminator body bb f mem cm ps lh = .done out) :
    out = .aborted cm := by
  cases h_t : bb.terminator with
  | return_ => exact False.elim (h_nr h_t)
  | goto _ | unreachable | unwindResume
  | call _ _ _ _ _ | sysrootCall _ _ _ _ _ | coreCall _ _ _ _ _ | unsupported
  | callNe _ _ _ _ _ | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _
  | callIndirect _ _ _ _ _ _ | drop _ _ _ | osSync _ _ _ _ _ =>
    dsimp only [evalTerminator] at h_ev
    rw [h_t] at h_ev
    cases h_ev
  | assert cond expected _ _ _ =>
    dsimp only [evalTerminator] at h_ev
    rw [h_t] at h_ev
    dsimp only at h_ev
    cases h_op : evalPrimitiveOperand body.locals f.locals mem cond with
    | error k => rw [h_op] at h_ev; cases h_ev
    | ok tr =>
      rw [h_op] at h_ev
      dsimp only at h_ev
      cases h_v : tr.1 with
      | bool b =>
        rw [h_v] at h_ev
        dsimp only at h_ev
        cases h_b : (b == expected) with
        | true => rw [h_b] at h_ev; cases h_ev
        | false => rw [h_b] at h_ev; cases h_ev
      | scalar _ | char _ | unit | enumVal _ _ | tuple _ | ptr _ | slicePtr _ _
      | rangeTo _ | rangeFrom _ | bytes _ | array _ | ordering _ | optionVal _ | range _ _
      | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
        rw [h_v] at h_ev; dsimp only at h_ev; cases h_ev
  | switchInt discr targets =>
    dsimp only [evalTerminator] at h_ev
    rw [h_t] at h_ev
    dsimp only at h_ev
    cases h_op : evalPrimitiveOperand body.locals f.locals mem discr with
    | error k => rw [h_op] at h_ev; cases h_ev
    | ok tr =>
      rw [h_op] at h_ev
      dsimp only at h_ev
      cases h_v : tr.1 with
      | scalar sv =>
        rw [h_v] at h_ev; dsimp only at h_ev
        cases h_b : evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches <;> rw [h_b] at h_ev <;> cases h_ev
      | bool b =>
        rw [h_v] at h_ev; dsimp only at h_ev
        cases h_b : evalBoolSwitchBranches b targets.otherwise targets.branches <;> rw [h_b] at h_ev <;> cases h_ev
      | char ch =>
        rw [h_v] at h_ev; dsimp only at h_ev
        cases h_b : evalCharSwitchBranches ch targets.otherwise targets.branches <;> rw [h_b] at h_ev <;> cases h_ev
      | ptr _ | optionVal _ | range _ _ | boxPtr _ _ | vec _ _ _ | dynPtr _ _ | dynMeta _ => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | ordering _ => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | unit => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | enumVal _ _ | adtVal _ _ => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | tuple _ => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | bytes _
       => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | slicePtr _ _ => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | rangeTo _ => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | rangeFrom _ => rw [h_v] at h_ev; dsimp only at h_ev; cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;> dsimp only at h_ev <;> cases h_ev
      | array _ =>
        rw [h_v] at h_ev; dsimp only at h_ev
        cases h_brs : targets.branches <;> rw [h_brs] at h_ev <;>
          dsimp only at h_ev <;> cases h_ev

private theorem array_push_size_sub_one {α : Type} (arr : Array α) (x : α) :
    (arr.push x).size - 1 = arr.size := by
  rw [Array.size_push]
  exact Nat.add_sub_cancel _ _

private theorem evalNonRootReturn_step_inv {p : Program} {body callerBody : Body}
    {bb : BasicBlock} {f caller : FrameState} {rest : List FrameState}
    {mem : MemoryState} {cm : CallerMemory} {tgt : BasicBlockId}
    {callerLocals' : List LocalSlot} {mem' : MemoryState}
    (h_cb : activeFrameBody p caller = some callerBody)
    (h_cinv : SlotsMatchTys callerBody.locals caller.locals)
    (h_ev : evalNonRootReturn p body bb f caller rest mem cm =
      .step { frames := { caller with blockIdx := tgt, stmtIdx := 0, locals := callerLocals' } :: rest,
              callerMem := cm, mem := mem' }) :
    SlotsMatchTys callerBody.locals callerLocals' := by
  dsimp only [evalNonRootReturn] at h_ev
  cases h_cl : (bb.cleanup || localsHaveIndirect f.locals) with
  | true => rw [h_cl, ite_true_eq] at h_ev; cases h_ev
  | false =>
    rw [h_cl, ite_false_eq] at h_ev
    have h_next :
        ∀ retVal : Val,
          (show Trusted.MirSemantics.StepResult State TerminalOut from
            match f.retDst? with
            | none => Trusted.MirSemantics.StepResult.fault FaultKind.unsupported
            | some dst =>
              if !dst.projection.isEmpty then Trusted.MirSemantics.StepResult.fault FaultKind.unsupported
              else
                match activeFrameBody p caller with
                | none => Trusted.MirSemantics.StepResult.fault FaultKind.unsupported
                | some cBody =>
                  match MirSemantics.getElem? cBody.locals dst.localId with
                  | none => Trusted.MirSemantics.StepResult.fault FaultKind.unsupported
                  | some dstTy =>
                    match writePlace caller.locals mem dst.localId dstTy retVal with
                    | Except.error k => Trusted.MirSemantics.StepResult.fault k
                    | Except.ok (cLocals', amem') =>
                      match f.retTarget? with
                      | none => Trusted.MirSemantics.StepResult.fault FaultKind.undefined
                      | some tgt' =>
                        Trusted.MirSemantics.StepResult.step
                          { frames := { caller with blockIdx := tgt', stmtIdx := 0, locals := cLocals' } :: rest,
                            callerMem := cm, mem := amem' }) =
            .step { frames := { caller with blockIdx := tgt, stmtIdx := 0, locals := callerLocals' } :: rest,
                    callerMem := cm, mem := mem' } →
          SlotsMatchTys callerBody.locals callerLocals' := by
      intro retVal h_step
      cases h_rd : f.retDst? with
      | none => rw [h_rd] at h_step; cases h_step
      | some dst =>
        rw [h_rd] at h_step
        dsimp only at h_step
        cases h_pe : dst.projection.isEmpty with
        | false => rw [h_pe] at h_step; cases h_step
        | true =>
          rw [h_pe] at h_step
          dsimp only [Bool.not, ite_false_eq] at h_step
          rw [h_cb] at h_step
          dsimp only at h_step
          cases h_dty : MirSemantics.getElem? callerBody.locals dst.localId with
          | none => rw [h_dty] at h_step; cases h_step
          | some dstTy =>
            rw [h_dty] at h_step
            dsimp only at h_step
            cases h_wp : writePlace caller.locals mem dst.localId dstTy retVal with
            | error k => rw [h_wp] at h_step; cases h_step
            | ok pair =>
              cases pair with
              | mk cLocals' amem' =>
                rw [h_wp] at h_step
                dsimp only at h_step
                cases h_rt : f.retTarget? with
                | none => rw [h_rt] at h_step; cases h_step
                | some tgt' =>
                  rw [h_rt] at h_step
                  injection h_step with h_st_eq
                  have h_fr_eq : { caller with blockIdx := tgt', stmtIdx := 0, locals := cLocals' } =
                      { caller with blockIdx := tgt, stmtIdx := 0, locals := callerLocals' } := by
                    injection h_st_eq with h_fs
                    exact (List.cons.inj h_fs).1
                  have h_loc_eq : cLocals' = callerLocals' := congrArg FrameState.locals h_fr_eq
                  rw [← h_loc_eq]
                  exact (writePlace_slotsMatchTys h_cinv h_dty h_wp).1
    cases h_sl0 : MirSemantics.getElem? f.locals 0 with
    | none => rw [h_sl0] at h_ev; cases h_ev
    | some sl =>
      rw [h_sl0] at h_ev
      cases sl with
      | dead => cases h_ev
      | partialTuple _ | movedEnumDiscr _ => cases h_ev
      | immediate o =>
        cases o with
        | none => cases h_ev
        | some v => exact h_next v h_ev
      | indirect mp =>
        dsimp only at h_ev
        cases h_rty : MirSemantics.getElem? body.locals 0 with
        | none => rw [h_rty] at h_ev; cases h_ev
        | some rTy =>
          rw [h_rty] at h_ev
          dsimp only at h_ev
          cases h_ld : loadIndirect mem rTy mp with
          | error k => rw [h_ld] at h_ev; cases h_ev
          | ok ov =>
            rw [h_ld] at h_ev
            cases ov with
            | none => cases h_ev
            | some v => exact h_next v h_ev

private theorem updateMiriLocalsLoop_nonRootReturn (types : List MirTy)
    (callerBody : Body) (callerLocals callerLocals' : List LocalSlot)
    (callerCache : List Bool) (dstId : LocalId)
    (h_inv : SlotsMatchTys callerBody.locals callerLocals)
    (h_inv' : SlotsMatchTys callerBody.locals callerLocals')
    (h_c_len : callerCache.length = callerBody.locals.length)
    (h_dst_c : MirSemantics.getElem? callerCache dstId = some true) :
    updateMiriLocalsLoop types (fun idx => Nat.beq idx dstId) 0
        callerBody.locals callerLocals'
        (liftLocalsCached types callerBody.locals callerLocals callerCache) =
      liftLocalsCached types callerBody.locals callerLocals' callerCache := by
  have h_fn : (fun idx => Nat.beq idx dstId) = (fun idx => Nat.beq dstId idx) := by
    funext idx; exact nat_beq_comm idx dstId
  rw [h_fn]
  have h_upd := updateMiriLocalsLoop_liftLocalsCached types (fun idx => Nat.beq dstId idx)
    0 callerBody.locals callerLocals' callerLocals callerCache
    (SlotsMatchTys.length_eq h_inv').symm
    ((SlotsMatchTys.length_eq h_inv').trans (SlotsMatchTys.length_eq h_inv).symm)
    ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
  rw [updateCacheLoop_cacheTouch, cacheTouch_eq_self_of_true h_dst_c] at h_upd
  exact h_upd

private theorem attachCallers_step_eq (callers : List FrameState)
    (s' : State) :
    attachCallers callers (.step s') = .step { s' with frames := s'.frames ++ callers } := by
  cases callers with
  | nil => cases s'; simp [attachCallers]
  | cons _ _ => rfl

private theorem attachCallers_fault_eq (callers : List FrameState) (k : FaultKind) :
    attachCallers callers (.fault k) = .fault k := by
  cases callers <;> rfl

private theorem evalRefStep_eq_base_aux (rp : RefProg) (p : Program) (s : State) (rs : RefState)
    (f : FrameState) (callers : List FrameState) (body : Body) (rbody : RefBody)
    (h_dec : decodeProg rp = some p)
    (hs : s.frames = f :: callers)
    (h_body : activeFrameBody p f = some body)
    (h_rbody : activeRefFrameBody rp f = some rbody)
    (h_lt : Nat.blt rs.stepsExecuted rs.maxSteps = true)
    (c : Choice)
    (rframes : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (retTy : MirTy)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (topRel? : Option Nat)
    (_h_smem : s.mem = entryMemory)
    (h_ert : entryRetTy? p = some retTy)
    (h_rty : rs.retTy = retTy)
    (h_init : refInitMemoryAndRetPlace rp.types retTy = .ok (mem, rs.retPlace))
    (h_ctrl : RefControlValid ctrl)
    (h_tr : refTopRelevanceValid rframes.size topRel?)
    (h_miri : rs.miri = mkRefMiriStackState rframes topRel? mem ctrl s.callerMem)
    (rfsRev : List (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (h_rev_eq : rframes.toList.reverse = rfsRev)
    (h_fsim : FramesSimInv rp p rs.retPlace (f :: callers) rfsRev) :
    evalRefStep rp c rs =
      stepResultToRefOutcome (mapStepRes rp body rbody f rs (evalStep p c s)) := by
  have ⟨h_ps, h_lh⟩ := decodeProg_panicStrategy h_dec
  cases h_fsim with
  | @root _ rf h_defId h_sro h_rdst h_rtgt h_fs =>
    let ⟨body_sim, rbody_sim, cache, h_bs, h_rbs, h_bdec, h_arg, h_sa, h_dv, h_cv,
      h_act, h_calls, h_all_static, h_supp, h_inv, h_pc, h_crep, h_rf⟩ := h_fs
    have h_act_b : activeFrameBody p f = some body_sim := by
      dsimp only [activeFrameBody]; rw [h_sro]; exact h_bs
    have h_act_rb : activeRefFrameBody rp f = some rbody_sim := by
      dsimp only [activeRefFrameBody]; rw [h_sro]; exact h_rbs
    rw [h_body] at h_act_b; injection h_act_b with hb_eq; subst hb_eq
    rw [h_rbody] at h_act_rb; injection h_act_rb with hrb_eq; subst hrb_eq
    have h_ret_ty : MirSemantics.getElem? body.locals 0 = some retTy := by
      dsimp only [entryRetTy?] at h_ert
      rw [← h_defId, h_bs] at h_ert
      exact h_ert
    let ctx : SimFrameCtx := { SimFrameCtx.root f.defId rs.retPlace with topRel? := topRel? }
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache mem ctrl s.callerMem
    have h_miri_eq : rs.miri = st := by
      rw [h_miri]
      exact frameSimInv_root_eq_mkGenSimState rp p f body rbody rs.retPlace cache topRel?
        mem ctrl s.callerMem rframes rf h_rev_eq h_rf
    have h_rframes_sz : rframes.size = 1 := by
      rw [array_eq_singleton_of_toList_reverse h_rev_eq]; rfl
    have h_tr_ctx : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel? := by
      dsimp only [ctx, SimFrameCtx.root]
      change refTopRelevanceValid 1 topRel?
      rw [← h_rframes_sz]; exact h_tr
    let ⟨_, _, h_bbs_dec, _, _⟩ := decodeBody_inv h_bdec
    have h_c_len : cache.length = body.locals.length := by rw [h_crep, List.length_replicate]
    have h_step_eq :
        Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
          Miri.Interpreter.Step.step
            (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
            c st := by
      rw [h_miri_eq]; rfl
    have h_st_cf :
        st.stack.currentFrame? =
          some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) := rfl
    have h_mf_loc :
        (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).location =
          .mir ⟨f.blockIdx, f.stmtIdx⟩ := rfl
    have h_mframe_bb : ∀ (bbIdx : BasicBlockId),
        (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).body.basicBlocks[bbIdx]? =
          (MirSemantics.getElem? rbody.basicBlocks bbIdx).map (toMiriBasicBlock rp.types) := by
      intro bbIdx
      dsimp only [mkGenSimFrame, toMiriBody]
      rw [array_getElem?_eq_mirGetElem?, mirGetElem?_map]
    cases h_bb : MirSemantics.getElem? body.basicBlocks f.blockIdx with
    | none =>
      have h_rbb_none : MirSemantics.getElem? rbody.basicBlocks f.blockIdx = none :=
        (mapOption_getElem? h_bbs_dec f.blockIdx).1 h_bb
      have h_em_err :
          Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
            (st, .error (.invalidBlock f.blockIdx)) := by
        rw [h_step_eq]
        dsimp only [Miri.Interpreter.Step.step, Miri.Interpreter.Step.finishStatement, Miri.Interpreter.Step.runTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
        rw [h_st_cf]; dsimp only
        rw [h_mf_loc]; dsimp only
        rw [h_mframe_bb f.blockIdx, h_rbb_none]; rfl
      rw [evalRefStep_of_err rp c rs st (.invalidBlock f.blockIdx) .unsupported h_lt
        rfl h_em_err]
      dsimp only [evalStep]
      rw [hs]; dsimp only; rw [h_body]; dsimp only; rw [h_bb]; rfl
    | some bb =>
      let ⟨rbb, h_rbb, h_rbb_dec⟩ := (mapOption_getElem? h_bbs_dec f.blockIdx).2 bb h_bb
      let ⟨h_stmts_dec, h_term_dec, _⟩ := decodeBasicBlock_inv h_rbb_dec
      have h_mb :
          (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
            cache).body.basicBlocks[f.blockIdx]? =
            some (toMiriBasicBlock rp.types rbb) := by
        rw [h_mframe_bb f.blockIdx, h_rbb]; rfl
      have h_mstmt : ∀ (si : Nat),
          (toMiriBasicBlock rp.types rbb).statements[si]? =
            (MirSemantics.getElem? rbb.statements si).map (toMiriStatement rp.types) := by
        intro si
        dsimp only [toMiriBasicBlock]
        rw [array_getElem?_eq_mirGetElem?, mirGetElem?_map]
      cases h_st : MirSemantics.getElem? bb.statements f.stmtIdx with
      | some stmt =>
        let ⟨rstmt, h_rstmt, h_rstmt_dec⟩ :=
          (mapOption_getElem? h_stmts_dec f.stmtIdx).2 stmt h_st
        have h_evS := step_evalStatement_ref_eq rp c ctx rbody body f
          cache mem ctrl s.callerMem s.mem rstmt stmt h_bdec h_c_len (Or.inl h_crep) h_arg h_supp h_inv
          h_rstmt_dec
          (fun dst src srcTy ety dstTy h_st_eq =>
            discriminantTypesValid_stmt h_dv h_bb (by rw [← h_st_eq]; exact h_st) src srcTy ety dstTy rfl)
          (fun dst opnd castTy dstTy h_st_eq =>
            castTypesValid_stmt h_cv h_bb (by rw [← h_st_eq]; exact h_st) opnd castTy dstTy rfl)
        have h_step_stmt_err :
            ∀ (err : Miri.Interpreter.StepError) (st₁ : MiriStepState),
              Miri.Interpreter.Step.evalStatement
                  (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                  c (toMiriStatement rp.types rstmt) st = (st₁, .error err) →
              Miri.Interpreter.Step.step
                  (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                  c st = (st₁, .error err) := by
          intro err st₁ h_ev_err
          dsimp only [Miri.Interpreter.Step.step, Miri.Interpreter.Step.finishStatement, Miri.Interpreter.Step.runTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
          rw [h_st_cf]; dsimp only
          rw [h_mf_loc]; dsimp only
          rw [h_mb]; dsimp only
          rw [h_mstmt f.stmtIdx, h_rstmt]; dsimp only [Option.map]
          rw [h_ev_err]
        have h_step_stmt_ok :
            ∀ (slots' : List LocalSlot) (cache' : List Bool),
              Miri.Interpreter.Step.evalStatement
                  (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                  c (toMiriStatement rp.types rstmt) st =
                (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem, .ok ()) →
              Miri.Interpreter.Step.step
                  (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                  c st =
                (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals slots' cache' mem ctrl s.callerMem, .ok true) := by
          intro slots' cache' h_ev_ok
          dsimp only [Miri.Interpreter.Step.step, Miri.Interpreter.Step.finishStatement, Miri.Interpreter.Step.runTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
          rw [h_st_cf]; dsimp only
          rw [h_mf_loc]; dsimp only
          rw [h_mb]; dsimp only
          rw [h_mstmt f.stmtIdx, h_rstmt]; dsimp only [Option.map]
          rw [h_ev_ok]; dsimp only
          rw [show (st.stack.frames.size - 1 !=
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack.frames.size - 1) = false from by
            dsimp only [st, mkGenSimState, mkRefMiriStackState]
            rw [Array.size_push, Array.size_push]
            simp]
          rw [ite_false_eq]
          rw [show (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack.currentFrame? =
              some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache') from by
            dsimp only [mkGenSimState, mkRefMiriStackState]
            exact stack_currentFrame?_push _ _]
          dsimp only [mkGenSimFrame]
          rw [show ctx.locOverride = none from rfl]
          dsimp only
          have h_lt_sz :
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack.frames.size - 1 <
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack.frames.size := by
            dsimp only [mkGenSimState, mkRefMiriStackState]
            rw [Array.size_push]
            exact Nat.lt_succ_self _
          rw [dite_eq_left_of_eq_true (eq_true h_lt_sz)]
          change ({ stack := _, machine := _ }, Except.ok true) =
            (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals slots' cache' mem ctrl s.callerMem, Except.ok true)
          exact congrArg
            (fun frs =>
              (({ stack := { (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack with frames := frs },
                  machine := (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).machine } :
                  MiriStepState),
               Except.ok true))
            (array_set_push_last _ _ _ h_lt_sz)
        have h_evalStep_stmt : evalStep p c s = evalStatement body f s.mem s.callerMem stmt := by
          dsimp only [evalStep]
          rw [hs]; dsimp only; rw [h_body]; dsimp only
          rw [h_bb]; dsimp only; rw [h_st]
          exact attachCallers_nil _
        rw [h_evalStep_stmt]
        cases h_es : evalStatement body f s.mem s.callerMem stmt with
        | fault k =>
          rw [h_es] at h_evS
          let ⟨err, st', h_err, h_fk⟩ := h_evS
          have h_em_err :
              Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                (st', .error err) := by
            rw [h_step_eq, h_step_stmt_err err st' h_err]
          rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
        | done _ => rw [h_es] at h_evS; exact False.elim h_evS
        | step s' =>
          rw [h_es] at h_evS
          let ⟨slots', h_s'_eq, h_ok_s⟩ := h_evS
          subst h_s'_eq
          have h_inv' : SlotsMatchTys body.locals slots' := by
            let ⟨w', hw', _, h_w, _⟩ := evalStatement_step_inv h_bb h_st h_inv h_es
            injection hw' with h_fs
            injection h_fs with h_feq
            subst h_feq
            exact h_w
          have h_em_ok :
              Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals
                  slots' (stmtCacheTouch stmt cache) mem ctrl s.callerMem, .ok true) := by
            rw [h_step_eq, h_step_stmt_ok slots' (stmtCacheTouch stmt cache) h_ok_s]
          have h_nc : nextRefControlForStep body f ctrl = ctrl := by
            dsimp only [nextRefControlForStep]
            rw [h_bb]; dsimp only; rw [h_st]
          dsimp only [evalRefStep, mapStepRes]
          rw [h_lt, ite_not_true_eq, h_em_ok]
          change (if (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals
                slots' (stmtCacheTouch stmt cache) mem ctrl s.callerMem).stack.frames.isEmpty then _
              else _) = _
          rw [show (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals
              slots' (stmtCacheTouch stmt cache) mem ctrl s.callerMem).stack.frames.isEmpty = false from rfl,
            ite_false_eq]
          rw [h_miri_eq]
          dsimp only [liftStackStep, st, mkGenSimState]
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).stack.frames.size = 1 from rfl,
            show (Nat.beq 1 1) = true from rfl, ite_true_eq]
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).stack.frames[0]? =
              some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) from rfl]
          dsimp only
          let ⟨th, h_th, h_trel⟩ := mkRefMiriStackState_activeThread?
            (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
            ctx.topRel? mem ctrl s.callerMem
          rw [h_th]; dsimp only; rw [h_trel]
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).machine.memory = mem from rfl]
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).machine.user.control = ctrl from rfl]
          rw [h_nc]
          have h_upd := updateMiriLocalsLoop_liftLocalsCached rp.types (stepTouchesLocal body f)
            0 body.locals slots' f.locals cache
            (SlotsMatchTys.length_eq h_inv').symm
            ((SlotsMatchTys.length_eq h_inv').trans (SlotsMatchTys.length_eq h_inv).symm)
            ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
          rw [updateCacheLoop_stepTouchesLocal_stmt body f bb stmt h_bb h_st cache] at h_upd
          rw [show (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).locals.toList =
              liftLocalsCached rp.types body.locals f.locals cache from rfl, h_upd]
          rfl
      | none =>
        have h_rstmt_none : MirSemantics.getElem? rbb.statements f.stmtIdx = none :=
          (mapOption_getElem? h_stmts_dec f.stmtIdx).1 h_st
        have h_le : f.stmtIdx ≤ bb.statements.length := h_pc bb h_bb
        have h_ge : bb.statements.length ≤ f.stmtIdx := mirGetElem?_ge_of_none h_st
        have h_eq_len : f.stmtIdx = bb.statements.length := Nat.le_antisymm h_le h_ge
        have h_beq_len : Nat.beq f.stmtIdx bb.statements.length = true := by
          rw [h_eq_len]; exact Nat.beq_refl _
        have h_bt :
            (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).beforeTerminator c st =
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache
                mem (advanceRefControl ctrl) s.callerMem, .ok ()) := by
          dsimp only [Miri.Interpreter.ExecutionMachine.stepHooks,
            Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
            Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
          rw [beforeTerminator_ref_eq (st := st) h_ctrl rfl]
          rfl
        have h_step_term :
            Miri.Interpreter.Step.step
                (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                c st =
              let r := (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).terminator
                c (toMiriTerminator rp.types rbb.terminator)
                (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache
                  mem (advanceRefControl ctrl) s.callerMem)
              (r.1, r.2.map fun _ => true) := by
          dsimp only [Miri.Interpreter.Step.step, Miri.Interpreter.Step.finishStatement, Miri.Interpreter.Step.runTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
          rw [h_st_cf]; dsimp only
          rw [h_mf_loc]; dsimp only
          rw [h_mb]; dsimp only
          rw [h_mstmt f.stmtIdx, h_rstmt_none]; dsimp only [Option.map]
          change (match ((Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).beforeTerminator c st).snd with
            | Except.error error =>
              (((Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).beforeTerminator c st).fst,
                Except.error error)
            | Except.ok () =>
              let r := (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).terminator c
                (toMiriBasicBlock rp.types rbb).terminator
                ((Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).beforeTerminator c st).fst
              (r.1, r.2.map fun _ => true)) = _
          rw [h_bt]
          rfl
        have h_nc : nextRefControlForStep body f ctrl = advanceRefControl ctrl := by
          dsimp only [nextRefControlForStep]
          rw [h_bb]; dsimp only; rw [h_st]; dsimp only; rw [h_beq_len, ite_true_eq]
        have h_evalStep_term :
            evalStep p c s =
              match bb.terminator with
              | .call callee args dst target unwind =>
                match MirSemantics.getElem? p.bodies callee with
                | none => .fault .unsupported
                | some calleeBody =>
                  evalCallTerminator body bb f [] s.mem s.callerMem
                    callee none calleeBody args dst target unwind
              | .sysrootCall op args dst target unwind =>
                evalCallTerminator body bb f [] s.mem s.callerMem
                  0 (some op) (sysrootNumBody op) args dst target unwind
              | .return_ => evalTerminator body bb f s.mem s.callerMem
                  rp.panicStrategy rp.hasLocalPanicHandler
              | _ => attachCallers [] (evalTerminator body bb f s.mem s.callerMem
                  rp.panicStrategy rp.hasLocalPanicHandler) := by
          dsimp only [evalStep]
          rw [hs]; dsimp only; rw [h_body]; dsimp only; rw [h_bb]; dsimp only
          rw [h_st]; dsimp only; rw [h_beq_len, ite_true_eq, h_ps, h_lh]
          cases bb.terminator <;> rfl
        rw [h_evalStep_term]
        cases h_rterm : rbb.terminator with
        | call callee rargs rdst tgt unwind =>
          rw [h_rterm] at h_term_dec
          let ⟨args, dst, h_dargs, h_ddst, h_bterm⟩ := decodeTerminator_call_inv h_term_dec
          rw [h_bterm]
          dsimp only
          have h_calls_bb := list_all_mirGetElem? h_calls h_bb
          rw [h_bterm] at h_calls_bb
          dsimp only at h_calls_bb
          cases h_cbody : MirSemantics.getElem? p.bodies callee with
          | none => rw [h_cbody] at h_calls_bb; cases h_calls_bb
          | some calleeBody =>
            rw [h_cbody] at h_calls_bb
            dsimp only at h_calls_bb
            dsimp only
            let ⟨calleeRbody, h_rcbody, h_cbdec⟩ :=
              (mapOption_getElem? (decodeProg_inv h_dec).2.2.2.2 callee).2 calleeBody h_cbody
            have h_any : bodyHasAnyCall body = true :=
              bodyHasAnyCall_of_call body f.blockIdx bb h_bb callee args dst tgt unwind h_bterm
            have h_all_st := h_all_static
            dsimp only [allCallBodiesStaticAdmitted] at h_all_st
            rw [h_any, ite_true_eq, Bool.and_eq_true] at h_all_st
            have h_csat : callBodyStaticAdmitted p calleeBody = true :=
              all_getElem?_eq_true h_all_st.2 h_cbody
            have h_evC := callTerminator_crate_ref_eq rp p c ctx rbody calleeRbody body calleeBody
              rbb bb f [] cache mem (advanceRefControl ctrl) s.callerMem s.mem
              callee rargs args rdst dst tgt unwind
              h_dec h_bdec h_rbb h_rbb_dec h_rterm h_c_len h_tr_ctx rfl h_inv
              h_rcbody h_cbdec (bool_and_split h_calls_bb).2 h_dargs h_ddst h_csat
            dsimp only at h_evC
            dsimp only [st] at h_step_term
            rw [h_rterm] at h_step_term
            cases h_ec : evalCallTerminator body bb f [] s.mem s.callerMem callee none calleeBody args dst tgt unwind with
            | fault k =>
              rw [h_ec] at h_evC
              let ⟨err, st', h_err, h_fk⟩ := h_evC
              rw [h_rterm] at h_err
              rw [h_err] at h_step_term
              have h_em_err :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (st', .error err) := by
                rw [h_step_eq, h_step_term]; rfl
              rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
            | done _ => rw [h_ec] at h_evC; exact False.elim h_evC
            | step s' =>
              rw [h_ec] at h_evC
              let ⟨callerLocals', callerCache', h_cc_eq, h_cc_len, h_cl_inv, h_dst_true,
                dstTy, retTy, calleeLocals, argVals, h_dst_ty, h_dst_supp, h_cret_ty, h_beq,
                _, h_s'_eq, h_res_eq⟩ := h_evC
              subst h_s'_eq
              rw [h_rterm] at h_res_eq
              rw [h_res_eq] at h_step_term
              have h_em_ok :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (mkGenSimState rp (SimFrameCtx.call rp.types
                        (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'))
                        (some (ctx.below.size + 1)) (fnTagForCrate callee) ctx.below.size dst.localId dstTy tgt)
                      calleeRbody 0 0 calleeBody.locals calleeLocals
                      (calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals)
                      mem (advanceRefControl ctrl) s.callerMem, .ok true) := by
                rw [h_step_eq, h_step_term]; rfl
              dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome]
              rw [h_lt, ite_not_true_eq, h_em_ok]
              change (if (mkGenSimState _ _ _ _ _ _ _ _ _ _ _).stack.frames.isEmpty then _ else _) = _
              rw [show (mkGenSimState rp (SimFrameCtx.call rp.types
                    (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'))
                    (some (ctx.below.size + 1)) (fnTagForCrate callee) ctx.below.size dst.localId dstTy tgt)
                  calleeRbody 0 0 calleeBody.locals calleeLocals
                  (calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals)
                  mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty = false from rfl,
                ite_false_eq]
              rw [h_miri_eq]
              dsimp only [st, mkGenSimState]
              rw [show nextRefControlForStep body f (mkRefMiriStackState
                  (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).machine.user.control = advanceRefControl ctrl from h_nc]
              let ⟨th, h_th, _⟩ := mkRefMiriStackState_activeThread?
                (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem
              rw [h_th]
              dsimp only [liftStackStep]
              rw [show (Nat.beq (List.length [] + 2)
                  (mkRefMiriStackState (ctx.below.push
                    (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                    ctx.topRel? mem ctrl s.callerMem).stack.frames.size) = false from rfl,
                ite_false_eq]
              rw [show (Nat.beq (List.length [] + 2)
                  ((mkRefMiriStackState (ctx.below.push
                    (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                    ctx.topRel? mem ctrl s.callerMem).stack.frames.size + 1)) = true from rfl,
                ite_true_eq]
              rw [show (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.back? =
                  some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) from rfl]
              dsimp only
              rw [refResolveCalleeBody_crate rp callee calleeRbody calleeBody.locals h_rcbody (decodeBody_locals h_cbdec)]
              dsimp only
              rw [decodeBody_argumentCount h_cbdec]
              rw [calleeTys_head_eq_of_beq h_cret_ty h_beq]
              have h_upd := updateMiriLocalsLoop_liftLocalsCached rp.types (callTouchesCallerLocal body f)
                0 body.locals callerLocals' f.locals cache
                (SlotsMatchTys.length_eq h_cl_inv).symm
                ((SlotsMatchTys.length_eq h_cl_inv).trans (SlotsMatchTys.length_eq h_inv).symm)
                ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
              rw [updateCacheLoop_callTouchesCallerLocal body f bb args dst cache h_bb
                (Or.inl ⟨callee, tgt, unwind, h_bterm⟩), ← h_cc_eq] at h_upd
              rw [show (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).locals.toList =
                  liftLocalsCached rp.types body.locals f.locals cache from rfl, h_upd]
              rfl
        | sysrootCall op rargs rdst tgt unwind =>
          rw [h_rterm] at h_term_dec
          let ⟨args, dst, h_dargs, h_ddst, h_bterm⟩ := decodeTerminator_sysrootCall_inv h_term_dec
          rw [h_bterm]
          dsimp only
          have h_calls_bb := list_all_mirGetElem? h_calls h_bb
          rw [h_bterm] at h_calls_bb
          dsimp only at h_calls_bb
          have h_evC := callTerminator_sysroot_ref_eq rp c ctx rbody body
            rbb bb f [] cache mem (advanceRefControl ctrl) s.callerMem s.mem
            op rargs args rdst dst tgt unwind
            h_bdec h_rbb h_rbb_dec h_rterm h_c_len h_tr_ctx rfl h_inv
            h_calls_bb h_dargs h_ddst
          dsimp only at h_evC
          dsimp only [st] at h_step_term
          rw [h_rterm] at h_step_term
          cases h_ec : evalCallTerminator body bb f [] s.mem s.callerMem 0 (some op) (sysrootNumBody op) args dst tgt unwind with
          | fault k =>
            rw [h_ec] at h_evC
            let ⟨err, st', h_err, h_fk⟩ := h_evC
            rw [h_rterm] at h_err
            rw [h_err] at h_step_term
            have h_em_err :
                Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                  (st', .error err) := by
              rw [h_step_eq, h_step_term]; rfl
            rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
          | done _ => rw [h_ec] at h_evC; exact False.elim h_evC
          | step s' =>
            rw [h_ec] at h_evC
            let ⟨callerLocals', callerCache', h_cc_eq, h_cc_len, h_cl_inv, h_dst_true,
              dstTy, retTy, calleeLocals, argVals, h_dst_ty, h_dst_supp, h_cret_ty, h_beq,
              _, h_s'_eq, h_res_eq⟩ := h_evC
            subst h_s'_eq
            rw [h_rterm] at h_res_eq
            rw [h_res_eq] at h_step_term
            have h_em_ok :
                Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                  (mkGenSimState rp (SimFrameCtx.call rp.types
                      (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'))
                      (some (ctx.below.size + 1)) (fnTagForSysroot op) ctx.below.size dst.localId dstTy tgt)
                    (sysrootNumRefBody rp.types op) 0 0 (sysrootNumBody op).locals calleeLocals
                    (calleeInitCacheLoop (sysrootNumBody op).argumentCount 0 (sysrootNumBody op).locals)
                    mem (advanceRefControl ctrl) s.callerMem, .ok true) := by
              rw [h_step_eq, h_step_term]; rfl
            dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome]
            rw [h_lt, ite_not_true_eq, h_em_ok]
            change (if (mkGenSimState _ _ _ _ _ _ _ _ _ _ _).stack.frames.isEmpty then _ else _) = _
            rw [show (mkGenSimState rp (SimFrameCtx.call rp.types
                  (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'))
                  (some (ctx.below.size + 1)) (fnTagForSysroot op) ctx.below.size dst.localId dstTy tgt)
                (sysrootNumRefBody rp.types op) 0 0 (sysrootNumBody op).locals calleeLocals
                (calleeInitCacheLoop (sysrootNumBody op).argumentCount 0 (sysrootNumBody op).locals)
                mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty = false from rfl,
              ite_false_eq]
            rw [h_miri_eq]
            dsimp only [st, mkGenSimState]
            rw [show nextRefControlForStep body f (mkRefMiriStackState
                (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).machine.user.control = advanceRefControl ctrl from h_nc]
            let ⟨th, h_th, _⟩ := mkRefMiriStackState_activeThread?
              (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem
            rw [h_th]
            dsimp only [liftStackStep]
            rw [show (Nat.beq (List.length [] + 2)
                (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.size) = false from rfl,
              ite_false_eq]
            rw [show (Nat.beq (List.length [] + 2)
                ((mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.size + 1)) = true from rfl,
              ite_true_eq]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames.back? =
                some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) from rfl]
            dsimp only
            rw [refResolveCalleeBody_sysroot]
            dsimp only
            rw [show (sysrootNumRefBody rp.types op).argumentCount = (sysrootNumBody op).argumentCount from rfl]
            rw [show ([MirTy.int op.width op.signed, MirTy.int op.width op.signed, MirTy.int op.width op.signed][0]?.getD MirTy.unit) = dstTy from
              calleeTys_head_eq_of_beq h_cret_ty h_beq]
            have h_upd := updateMiriLocalsLoop_liftLocalsCached rp.types (callTouchesCallerLocal body f)
              0 body.locals callerLocals' f.locals cache
              (SlotsMatchTys.length_eq h_cl_inv).symm
              ((SlotsMatchTys.length_eq h_cl_inv).trans (SlotsMatchTys.length_eq h_inv).symm)
              ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
            rw [updateCacheLoop_callTouchesCallerLocal body f bb args dst cache h_bb
              (Or.inr ⟨op, tgt, unwind, h_bterm⟩), ← h_cc_eq] at h_upd
            rw [show (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).locals.toList =
                liftLocalsCached rp.types body.locals f.locals cache from rfl, h_upd]
            rfl
        | return_ | goto _ | unreachable | unwindResume
        | switchInt _ _ | assert _ _ _ _ _ | coreCall _ _ _ _ _
        | callNe _ _ _ _ _ | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _
        | callIndirect _ _ _ _ _ _ | drop _ _ _ | osSync _ _ _ _ _
        | unsupported =>
          have h_noncall :
              (∀ callee args dst tgt uw, rbb.terminator ≠ .call callee args dst tgt uw) ∧
              (∀ op args dst tgt uw, rbb.terminator ≠ .sysrootCall op args dst tgt uw) := by
            constructor
            · intro callee args dst tgt uw h_eq; rw [h_rterm] at h_eq; cases h_eq
            · intro op args dst tgt uw h_eq; rw [h_rterm] at h_eq; cases h_eq
          have h_evT := evalTerminator_ref_eq rp c ctx rbody body rbb bb f retTy cache
            rs.retPlace mem (advanceRefControl ctrl) s.callerMem s.mem h_bdec h_c_len h_bb h_rbb
            h_rbb_dec rfl (fun _ => ⟨f.defId, rfl, h_tr_ctx, h_ret_ty, h_init⟩) h_noncall
            h_act h_supp h_inv
          dsimp only at h_evT
          have h_bnoncall := decodeTerminator_ne_call h_noncall h_term_dec
          rw [h_rterm] at h_step_term
          have h_rhs_ev :
              (match bb.terminator with
                | .call callee args dst target unwind =>
                  match MirSemantics.getElem? p.bodies callee with
                  | none => .fault .unsupported
                  | some calleeBody =>
                    evalCallTerminator body bb f [] s.mem s.callerMem callee none calleeBody args dst target unwind
                | .sysrootCall op args dst target unwind =>
                  evalCallTerminator body bb f [] s.mem s.callerMem 0 (some op) (sysrootNumBody op) args dst target unwind
                | .return_ => evalTerminator body bb f s.mem s.callerMem
                    rp.panicStrategy rp.hasLocalPanicHandler
                | _ => attachCallers [] (evalTerminator body bb f s.mem s.callerMem
                    rp.panicStrategy rp.hasLocalPanicHandler)) =
              evalTerminator body bb f s.mem s.callerMem
                rp.panicStrategy rp.hasLocalPanicHandler := by
            cases h_rt_eq : bb.terminator with
            | return_ => rfl
            | call c a d g u => exact False.elim (h_bnoncall.1 c a d g u h_rt_eq)
            | sysrootCall o a d g u => exact False.elim (h_bnoncall.2 o a d g u h_rt_eq)
            | goto _ | unreachable | unwindResume
            | switchInt _ _ | assert _ _ _ _ _
            | coreCall _ _ _ _ _
            | callNe _ _ _ _ _
            | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _
            | callIndirect _ _ _ _ _ _ | drop _ _ _ | osSync _ _ _ _ _
            | unsupported =>
              exact attachCallers_nil _
          rw [h_rhs_ev]
          cases h_et : evalTerminator body bb f s.mem s.callerMem
              rp.panicStrategy rp.hasLocalPanicHandler with
          | fault k =>
            rw [h_et] at h_evT
            let ⟨err, st', h_err, h_fk⟩ := h_evT
            rw [h_rterm] at h_err
            rw [h_err] at h_step_term
            have h_em_err :
                Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                  (st', .error err) := by
              rw [h_step_eq, h_step_term]; rfl
            rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
          | done out =>
            rw [h_et] at h_evT
            cases out with
            | unwound uw => exact False.elim h_evT
            | aborted cm' =>
              let ⟨st', h_err_t, h_cm'⟩ := h_evT
              rw [h_rterm] at h_err_t
              rw [h_err_t] at h_step_term
              have h_em_err :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (st',
                     .error (.termination (.abort "panic abort"))) := by
                rw [h_step_eq, h_step_term]; rfl
              dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome]
              rw [h_lt, ite_not_true_eq, h_em_err]
              dsimp only
              rw [h_cm']
            | returned rv =>
              cases rv with
              | mk v cm' =>
                let ⟨st', h_st'_eq, h_empty, h_rv, h_cm'⟩ := h_evT
                rw [h_rterm] at h_st'_eq
                rw [h_st'_eq] at h_step_term
                have h_em_ok :
                    Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                      (st', .ok true) := by
                  rw [h_step_eq, h_step_term]; rfl
                dsimp only [evalRefStep, stepResultToRefOutcome, mapStepRes]
                rw [h_lt, ite_not_true_eq, h_em_ok]
                dsimp only
                rw [h_empty, ite_true_eq, h_rty, h_rv, h_cm']
          | step s' =>
            rw [h_et] at h_evT
            let ⟨tgt, slots', h_s'_eq, h_res_eq⟩ := h_evT
            subst h_s'_eq
            have h_inv' : SlotsMatchTys body.locals slots' := by
              let ⟨_, hw', _, h_w, _⟩ := evalTerminator_step_inv h_inv h_et
              injection hw' with h_fs
              injection h_fs with h_feq
              subst h_feq
              exact h_w
            rw [h_rterm] at h_res_eq
            rw [h_res_eq] at h_step_term
            have h_em_ok :
                Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                  (mkGenSimState rp ctx rbody tgt 0 body.locals
                    slots' (termCacheTouch bb.terminator cache) mem (advanceRefControl ctrl) s.callerMem, .ok true) := by
              rw [h_step_eq, h_step_term]; rfl
            dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome]
            rw [h_lt, ite_not_true_eq, h_em_ok]
            change (if (mkGenSimState rp ctx rbody tgt 0 body.locals
                  slots' (termCacheTouch bb.terminator cache) mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty then _
                else _) = _
            rw [show (mkGenSimState rp ctx rbody tgt 0 body.locals
                slots' (termCacheTouch bb.terminator cache) mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty = false from rfl,
              ite_false_eq]
            rw [h_miri_eq]
            dsimp only [liftStackStep, st, mkGenSimState]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames.size = 1 from rfl,
              show (Nat.beq 1 1) = true from rfl, ite_true_eq]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames[0]? =
                some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) from rfl]
            dsimp only
            let ⟨th, h_th, h_trel⟩ := mkRefMiriStackState_activeThread?
              (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem
            rw [h_th]; dsimp only; rw [h_trel]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).machine.memory = mem from rfl]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).machine.user.control = ctrl from rfl]
            rw [h_nc]
            have h_upd := updateMiriLocalsLoop_liftLocalsCached rp.types (stepTouchesLocal body f)
              0 body.locals slots' f.locals cache
              (SlotsMatchTys.length_eq h_inv').symm
              ((SlotsMatchTys.length_eq h_inv').trans (SlotsMatchTys.length_eq h_inv).symm)
              ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
            rw [updateCacheLoop_stepTouchesLocal_term body f bb h_bb h_st h_beq_len cache] at h_upd
            rw [show (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).locals.toList =
                liftLocalsCached rp.types body.locals f.locals cache from rfl, h_upd]
            rfl
  | @push _ caller rest rcallee rcaller rrest callerBody calleeBody dst dstTy retTy_sim
      h_caller_sim h_caller_b h_callee_b h_ret_dst h_dst_proj h_dst_ty h_dst_supp
      h_cret_ty h_beq h_ret_tgt h_rc_ls h_cf =>
    let ⟨body_sim, rbody_sim, cache, fnTag, h_bs, h_rbs, h_bdec, h_fnTag, h_crate_body,
      h_sys_defId, h_arg, h_sa, h_dv, h_cv, h_act, h_av, h_calls, h_all_static, h_supp,
      h_inv, h_pc, h_c_len, h_rf⟩ := h_cf
    rw [h_body] at h_bs; injection h_bs with hb_eq; subst hb_eq
    rw [h_body] at h_callee_b; injection h_callee_b with hcb_eq; subst hcb_eq
    rw [h_rbody] at h_rbs; injection h_rbs with hrb_eq; subst hrb_eq
    subst h_fnTag
    have h_rrest_len : rrest.length = rest.length := by
      have h_l := framesSimInv_length_eq h_caller_sim
      simp [List.length_cons] at h_l
      exact h_l
    let below : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
        Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra) :=
      ⟨(rcaller :: rrest).reverse⟩
    have h_below_sz : below.size = rest.length + 1 := by
      dsimp only [below]
      simp [List.length_reverse, List.length_cons, h_rrest_len]
    have h_rframes_sz : rframes.size = rest.length + 2 := by
      have h_l := congrArg List.length h_rev_eq
      simp [List.length_reverse, List.length_cons, h_rrest_len] at h_l
      exact h_l
    have h_tr_ctx : refTopRelevanceValid (below.size + 1) topRel? := by
      rw [show below.size + 1 = rframes.size from by rw [h_below_sz, h_rframes_sz]]
      exact h_tr
    have h_topRel_eq : topRel? = some below.size := by
      cases h_tr_c : topRel? with
      | none =>
        rw [h_tr_c] at h_tr
        dsimp only [refTopRelevanceValid] at h_tr
        rw [h_rframes_sz] at h_tr
        cases Nat.succ.inj h_tr
      | some idx =>
        rw [h_tr_c] at h_tr
        dsimp only [refTopRelevanceValid] at h_tr
        rw [h_rframes_sz] at h_tr
        have h_idx : idx = below.size :=
          (h_tr.2.trans (Nat.add_sub_cancel (rest.length + 1) 1)).trans h_below_sz.symm
        rw [h_idx]
    let ctx : SimFrameCtx := SimFrameCtx.call rp.types below topRel?
      (match f.sysrootOp? with | some op => fnTagForSysroot op | none => fnTagForCrate f.defId)
      rest.length dst.localId dstTy f.retTarget?
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache mem ctrl s.callerMem
    have h_miri_eq : rs.miri = st := by
      rw [h_miri]
      exact callFrameSimInv_push_eq_mkGenSimState rp p f body rbody cache
        (match f.sysrootOp? with | some op => fnTagForSysroot op | none => fnTagForCrate f.defId)
        rest.length dst.localId dstTy f.retTarget? topRel? mem ctrl s.callerMem
        rframes rcallee (rcaller :: rrest) h_rev_eq h_rf
    let ⟨_, _, h_bbs_dec, _, _⟩ := decodeBody_inv h_bdec
    have h_step_eq :
        Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
          Miri.Interpreter.Step.step
            (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
            c st := by
      rw [h_miri_eq]; rfl
    have h_st_cf :
        st.stack.currentFrame? =
          some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) := by
      dsimp only [st, mkGenSimState, mkRefMiriStackState]
      exact stack_currentFrame?_push _ _
    have h_mf_loc :
        (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).location =
          .mir ⟨f.blockIdx, f.stmtIdx⟩ := rfl
    have h_mframe_bb : ∀ (bbIdx : BasicBlockId),
        (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).body.basicBlocks[bbIdx]? =
          (MirSemantics.getElem? rbody.basicBlocks bbIdx).map (toMiriBasicBlock rp.types) := by
      intro bbIdx
      dsimp only [mkGenSimFrame, toMiriBody]
      rw [array_getElem?_eq_mirGetElem?, mirGetElem?_map]
    cases h_bb : MirSemantics.getElem? body.basicBlocks f.blockIdx with
    | none =>
      have h_rbb_none : MirSemantics.getElem? rbody.basicBlocks f.blockIdx = none :=
        (mapOption_getElem? h_bbs_dec f.blockIdx).1 h_bb
      have h_em_err :
          Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
            (st, .error (.invalidBlock f.blockIdx)) := by
        rw [h_step_eq]
        dsimp only [Miri.Interpreter.Step.step, Miri.Interpreter.Step.finishStatement, Miri.Interpreter.Step.runTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
        rw [h_st_cf]; dsimp only
        rw [h_mf_loc]; dsimp only
        rw [h_mframe_bb f.blockIdx, h_rbb_none]; rfl
      rw [evalRefStep_of_err rp c rs st (.invalidBlock f.blockIdx) .unsupported h_lt
        rfl h_em_err]
      dsimp only [evalStep]
      rw [hs]; dsimp only; rw [h_body]; dsimp only; rw [h_bb]; rfl
    | some bb =>
      let ⟨rbb, h_rbb, h_rbb_dec⟩ := (mapOption_getElem? h_bbs_dec f.blockIdx).2 bb h_bb
      let ⟨h_stmts_dec, h_term_dec, _⟩ := decodeBasicBlock_inv h_rbb_dec
      have h_mb :
          (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
            cache).body.basicBlocks[f.blockIdx]? =
            some (toMiriBasicBlock rp.types rbb) := by
        rw [h_mframe_bb f.blockIdx, h_rbb]; rfl
      have h_mstmt : ∀ (si : Nat),
          (toMiriBasicBlock rp.types rbb).statements[si]? =
            (MirSemantics.getElem? rbb.statements si).map (toMiriStatement rp.types) := by
        intro si
        dsimp only [toMiriBasicBlock]
        rw [array_getElem?_eq_mirGetElem?, mirGetElem?_map]
      cases h_st : MirSemantics.getElem? bb.statements f.stmtIdx with
      | some stmt =>
        let ⟨rstmt, h_rstmt, h_rstmt_dec⟩ :=
          (mapOption_getElem? h_stmts_dec f.stmtIdx).2 stmt h_st
        have h_evS := step_evalStatement_ref_eq rp c ctx rbody body f
          cache mem ctrl s.callerMem s.mem rstmt stmt h_bdec h_c_len
          (Or.inr (assignTypesValid_stmt h_av h_bb h_st))
          h_arg h_supp h_inv h_rstmt_dec
          (fun dst src srcTy ety dstTy h_st_eq =>
            discriminantTypesValid_stmt h_dv h_bb (by rw [← h_st_eq]; exact h_st) src srcTy ety dstTy rfl)
          (fun dst opnd castTy dstTy h_st_eq =>
            castTypesValid_stmt h_cv h_bb (by rw [← h_st_eq]; exact h_st) opnd castTy dstTy rfl)
        have h_step_stmt_err :
            ∀ (err : Miri.Interpreter.StepError) (st₁ : MiriStepState),
              Miri.Interpreter.Step.evalStatement
                  (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                  c (toMiriStatement rp.types rstmt) st = (st₁, .error err) →
              Miri.Interpreter.Step.step
                  (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                  c st = (st₁, .error err) := by
          intro err st₁ h_ev_err
          dsimp only [Miri.Interpreter.Step.step, Miri.Interpreter.Step.finishStatement, Miri.Interpreter.Step.runTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
          rw [h_st_cf]; dsimp only
          rw [h_mf_loc]; dsimp only
          rw [h_mb]; dsimp only
          rw [h_mstmt f.stmtIdx, h_rstmt]; dsimp only [Option.map]
          rw [h_ev_err]
        have h_step_stmt_ok :
            ∀ (slots' : List LocalSlot) (cache' : List Bool),
              Miri.Interpreter.Step.evalStatement
                  (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                  c (toMiriStatement rp.types rstmt) st =
                (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem, .ok ()) →
              Miri.Interpreter.Step.step
                  (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                  c st =
                (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals slots' cache' mem ctrl s.callerMem, .ok true) := by
          intro slots' cache' h_ev_ok
          dsimp only [Miri.Interpreter.Step.step, Miri.Interpreter.Step.finishStatement, Miri.Interpreter.Step.runTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
          rw [h_st_cf]; dsimp only
          rw [h_mf_loc]; dsimp only
          rw [h_mb]; dsimp only
          rw [h_mstmt f.stmtIdx, h_rstmt]; dsimp only [Option.map]
          rw [h_ev_ok]; dsimp only
          rw [show (st.stack.frames.size - 1 !=
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack.frames.size - 1) = false from by
            dsimp only [st, mkGenSimState, mkRefMiriStackState]
            rw [Array.size_push, Array.size_push]
            simp]
          rw [ite_false_eq]
          rw [show (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack.currentFrame? =
              some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache') from by
            dsimp only [mkGenSimState, mkRefMiriStackState]
            exact stack_currentFrame?_push _ _]
          dsimp only [mkGenSimFrame]
          rw [show ctx.locOverride = none from rfl]
          dsimp only
          have h_lt_sz :
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack.frames.size - 1 <
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack.frames.size := by
            dsimp only [mkGenSimState, mkRefMiriStackState]
            rw [Array.size_push]
            exact Nat.lt_succ_self _
          rw [dite_eq_left_of_eq_true (eq_true h_lt_sz)]
          change ({ stack := _, machine := _ }, Except.ok true) =
            (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals slots' cache' mem ctrl s.callerMem, Except.ok true)
          exact congrArg
            (fun frs =>
              (({ stack := { (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).stack with frames := frs },
                  machine := (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals slots' cache' mem ctrl s.callerMem).machine } :
                  MiriStepState),
               Except.ok true))
            (array_set_push_last _ _ _ h_lt_sz)
        have h_evalStep_stmt :
            evalStep p c s = attachCallers (caller :: rest) (evalStatement body f s.mem s.callerMem stmt) := by
          dsimp only [evalStep]
          rw [hs]; dsimp only; rw [h_body]; dsimp only; rw [h_bb]; dsimp only; rw [h_st]
        rw [h_evalStep_stmt]
        cases h_es : evalStatement body f s.mem s.callerMem stmt with
        | fault k =>
          rw [h_es] at h_evS
          let ⟨err, st', h_err, h_fk⟩ := h_evS
          have h_em_err :
              Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                (st', .error err) := by
            rw [h_step_eq, h_step_stmt_err err st' h_err]
          rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
        | done _ => rw [h_es] at h_evS; exact False.elim h_evS
        | step s' =>
          rw [h_es] at h_evS
          let ⟨slots', h_s'_eq, h_ok_s⟩ := h_evS
          subst h_s'_eq
          have h_inv' : SlotsMatchTys body.locals slots' := by
            let ⟨w', hw', _, h_w, _⟩ := evalStatement_step_inv h_bb h_st h_inv h_es
            injection hw' with h_fs
            injection h_fs with h_feq
            subst h_feq
            exact h_w
          have h_em_ok :
              Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals
                  slots' (stmtCacheTouch stmt cache) mem ctrl s.callerMem, .ok true) := by
            rw [h_step_eq, h_step_stmt_ok slots' (stmtCacheTouch stmt cache) h_ok_s]
          have h_nc : nextRefControlForStep body f ctrl = ctrl := by
            dsimp only [nextRefControlForStep]
            rw [h_bb]; dsimp only; rw [h_st]
          dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome, attachCallers]
          rw [h_lt, ite_not_true_eq, h_em_ok]
          change (if (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals
                slots' (stmtCacheTouch stmt cache) mem ctrl s.callerMem).stack.frames.isEmpty then _
              else _) = _
          have h_ne_emp : (mkGenSimState rp ctx rbody f.blockIdx (f.stmtIdx + 1) body.locals
              slots' (stmtCacheTouch stmt cache) mem ctrl s.callerMem).stack.frames.isEmpty = false := by
            dsimp only [mkGenSimState, mkRefMiriStackState]
            exact array_isEmpty_push_false _ _
          rw [h_ne_emp, ite_false_eq]
          rw [h_miri_eq]
          dsimp only [st, mkGenSimState]
          let ⟨th, h_th, h_trel⟩ := mkRefMiriStackState_activeThread?
            (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
            ctx.topRel? mem ctrl s.callerMem
          rw [h_th]; dsimp only; rw [h_trel]
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).machine.memory = mem from rfl]
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).machine.user.control = ctrl from rfl]
          rw [h_nc]
          dsimp only [liftStackStep, List.cons_append, List.nil_append]
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).stack.frames.size = rest.length + 2 from by
            dsimp only [mkRefMiriStackState]
            rw [Array.size_push]; change below.size + 1 = rest.length + 2; rw [h_below_sz]]
          rw [show (Nat.beq (rest.length + 2) (rest.length + 2)) = true from Nat.beq_refl _, ite_true_eq]
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).stack.frames.back? =
              some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) from
            array_back?_push _ _]
          dsimp only
          rw [show (mkRefMiriStackState (ctx.below.push
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem).stack.frames.pop = ctx.below from
            array_pop_push_eq _ _]
          have h_upd := updateMiriLocalsLoop_liftLocalsCached rp.types (stepTouchesLocal body f)
            0 body.locals slots' f.locals cache
            (SlotsMatchTys.length_eq h_inv').symm
            ((SlotsMatchTys.length_eq h_inv').trans (SlotsMatchTys.length_eq h_inv).symm)
            ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
          rw [updateCacheLoop_stepTouchesLocal_stmt body f bb stmt h_bb h_st cache] at h_upd
          rw [show (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).locals.toList =
              liftLocalsCached rp.types body.locals f.locals cache from rfl, h_upd]
          rfl
      | none =>
        have h_rstmt_none : MirSemantics.getElem? rbb.statements f.stmtIdx = none :=
          (mapOption_getElem? h_stmts_dec f.stmtIdx).1 h_st
        have h_le : f.stmtIdx ≤ bb.statements.length := h_pc bb h_bb
        have h_ge : bb.statements.length ≤ f.stmtIdx := mirGetElem?_ge_of_none h_st
        have h_eq_len : f.stmtIdx = bb.statements.length := Nat.le_antisymm h_le h_ge
        have h_beq_len : Nat.beq f.stmtIdx bb.statements.length = true := by
          rw [h_eq_len]; exact Nat.beq_refl _
        have h_bt :
            (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).beforeTerminator c st =
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache
                mem (advanceRefControl ctrl) s.callerMem, .ok ()) := by
          dsimp only [Miri.Interpreter.ExecutionMachine.stepHooks,
            Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
            Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
          rw [beforeTerminator_ref_eq (st := st) h_ctrl rfl]
          rfl
        have h_step_term :
            Miri.Interpreter.Step.step
                (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
                c st =
              let r := (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).terminator
                c (toMiriTerminator rp.types rbb.terminator)
                (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache
                  mem (advanceRefControl ctrl) s.callerMem)
              (r.1, r.2.map fun _ => true) := by
          dsimp only [Miri.Interpreter.Step.step, Miri.Interpreter.Step.finishStatement, Miri.Interpreter.Step.runTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
          rw [h_st_cf]; dsimp only
          rw [h_mf_loc]; dsimp only
          rw [h_mb]; dsimp only
          rw [h_mstmt f.stmtIdx, h_rstmt_none]; dsimp only [Option.map]
          change (match ((Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).beforeTerminator c st).snd with
            | Except.error error =>
              (((Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).beforeTerminator c st).fst,
                Except.error error)
            | Except.ok () =>
              let r := (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).terminator c
                (toMiriBasicBlock rp.types rbb).terminator
                ((Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).beforeTerminator c st).fst
              (r.1, r.2.map fun _ => true)) = _
          rw [h_bt]
          rfl
        have h_nc : nextRefControlForStep body f ctrl = advanceRefControl ctrl := by
          dsimp only [nextRefControlForStep]
          rw [h_bb]; dsimp only; rw [h_st]; dsimp only; rw [h_beq_len, ite_true_eq]
        have h_evalStep_term :
            evalStep p c s =
              match bb.terminator with
              | .call callee args dst target unwind =>
                match MirSemantics.getElem? p.bodies callee with
                | none => .fault .unsupported
                | some calleeBody =>
                  evalCallTerminator body bb f (caller :: rest) s.mem s.callerMem
                    callee none calleeBody args dst target unwind
              | .sysrootCall op args dst target unwind =>
                evalCallTerminator body bb f (caller :: rest) s.mem s.callerMem
                  0 (some op) (sysrootNumBody op) args dst target unwind
              | .return_ => evalNonRootReturn p body bb f caller rest s.mem s.callerMem
              | _ => attachCallers (caller :: rest) (evalTerminator body bb f s.mem s.callerMem
                  rp.panicStrategy rp.hasLocalPanicHandler) := by
          dsimp only [evalStep]
          rw [hs]; dsimp only; rw [h_body]; dsimp only; rw [h_bb]; dsimp only
          rw [h_st]; dsimp only; rw [h_beq_len, ite_true_eq, h_ps, h_lh]
          cases bb.terminator <;> rfl
        rw [h_evalStep_term]
        cases h_rterm : rbb.terminator with
        | call callee rargs rdst tgt unwind =>
          rw [h_rterm] at h_term_dec
          let ⟨args, dst', h_dargs, h_ddst, h_bterm⟩ := decodeTerminator_call_inv h_term_dec
          rw [h_bterm]
          dsimp only
          have h_calls_bb := list_all_mirGetElem? h_calls h_bb
          rw [h_bterm] at h_calls_bb
          dsimp only at h_calls_bb
          cases h_cbody : MirSemantics.getElem? p.bodies callee with
          | none => rw [h_cbody] at h_calls_bb; cases h_calls_bb
          | some nextCalleeBody =>
            rw [h_cbody] at h_calls_bb
            dsimp only at h_calls_bb
            dsimp only
            let ⟨calleeRbody, h_rcbody, h_cbdec⟩ :=
              (mapOption_getElem? (decodeProg_inv h_dec).2.2.2.2 callee).2 nextCalleeBody h_cbody
            have h_any : bodyHasAnyCall body = true :=
              bodyHasAnyCall_of_call body f.blockIdx bb h_bb callee args dst' tgt unwind h_bterm
            have h_all_st := h_all_static
            dsimp only [allCallBodiesStaticAdmitted] at h_all_st
            rw [h_any, ite_true_eq, Bool.and_eq_true] at h_all_st
            have h_csat : callBodyStaticAdmitted p nextCalleeBody = true :=
              all_getElem?_eq_true h_all_st.2 h_cbody
            have h_evC := callTerminator_crate_ref_eq rp p c ctx rbody calleeRbody body nextCalleeBody
              rbb bb f (caller :: rest) cache mem (advanceRefControl ctrl) s.callerMem s.mem
              callee rargs args rdst dst' tgt unwind
              h_dec h_bdec h_rbb h_rbb_dec h_rterm h_c_len h_tr_ctx rfl h_inv
              h_rcbody h_cbdec (bool_and_split h_calls_bb).2 h_dargs h_ddst h_csat
            dsimp only at h_evC
            dsimp only [st] at h_step_term
            rw [h_rterm] at h_step_term
            cases h_ec : evalCallTerminator body bb f (caller :: rest) s.mem s.callerMem
                callee none nextCalleeBody args dst' tgt unwind with
            | fault k =>
              rw [h_ec] at h_evC
              let ⟨err, st', h_err, h_fk⟩ := h_evC
              rw [h_rterm] at h_err
              rw [h_err] at h_step_term
              have h_em_err :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (st', .error err) := by
                rw [h_step_eq, h_step_term]; rfl
              rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
            | done _ => rw [h_ec] at h_evC; exact False.elim h_evC
            | step s' =>
              rw [h_ec] at h_evC
              let ⟨callerLocals', callerCache', h_cc_eq, h_cc_len, h_cl_inv, h_dst_true,
                dstTy', retTy', calleeLocals, argVals, h_dst_ty', h_dst_supp', h_cret_ty', h_beq',
                _, h_s'_eq, h_res_eq⟩ := h_evC
              subst h_s'_eq
              rw [h_rterm] at h_res_eq
              rw [h_res_eq] at h_step_term
              have h_em_ok :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (mkGenSimState rp (SimFrameCtx.call rp.types
                        (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'))
                        (some (ctx.below.size + 1)) (fnTagForCrate callee) ctx.below.size dst'.localId dstTy' tgt)
                      calleeRbody 0 0 nextCalleeBody.locals calleeLocals
                      (calleeInitCacheLoop nextCalleeBody.argumentCount 0 nextCalleeBody.locals)
                      mem (advanceRefControl ctrl) s.callerMem, .ok true) := by
                rw [h_step_eq, h_step_term]; rfl
              dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome]
              rw [h_lt, ite_not_true_eq, h_em_ok]
              change (if (mkGenSimState _ _ _ _ _ _ _ _ _ _ _).stack.frames.isEmpty then _ else _) = _
              have h_ne_emp : (mkGenSimState rp (SimFrameCtx.call rp.types
                    (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'))
                    (some (ctx.below.size + 1)) (fnTagForCrate callee) ctx.below.size dst'.localId dstTy' tgt)
                  calleeRbody 0 0 nextCalleeBody.locals calleeLocals
                  (calleeInitCacheLoop nextCalleeBody.argumentCount 0 nextCalleeBody.locals)
                  mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty = false := by
                dsimp only [mkGenSimState, mkRefMiriStackState]
                exact array_isEmpty_push_false _ _
              rw [h_ne_emp, ite_false_eq]
              rw [h_miri_eq]
              dsimp only [st, mkGenSimState]
              rw [show nextRefControlForStep body f (mkRefMiriStackState
                  (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).machine.user.control = advanceRefControl ctrl from h_nc]
              let ⟨th, h_th, _⟩ := mkRefMiriStackState_activeThread?
                (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem
              rw [h_th]
              dsimp only [liftStackStep]
              have h_osz : (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.size = rest.length + 2 := by
                dsimp only [mkRefMiriStackState]
                rw [Array.size_push]; change below.size + 1 = rest.length + 2; rw [h_below_sz]
              rw [h_osz]
              have h_beq_false : Nat.beq (List.length (caller :: rest) + 2) (rest.length + 2) = false := by
                dsimp only [List.length_cons]
                rw [Nat.add_right_comm rest.length 1 2]
                exact nat_beq_false_of_ne (Nat.succ_ne_self _)
              have h_beq_true : Nat.beq (List.length (caller :: rest) + 2) (rest.length + 2 + 1) = true := by
                dsimp only [List.length_cons]
                exact Nat.beq_refl _
              rw [h_beq_false, ite_false_eq, h_beq_true, ite_true_eq]
              rw [show (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.back? =
                  some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) from
                array_back?_push _ _]
              dsimp only
              rw [refResolveCalleeBody_crate rp callee calleeRbody nextCalleeBody.locals h_rcbody (decodeBody_locals h_cbdec)]
              dsimp only
              rw [decodeBody_argumentCount h_cbdec]
              rw [calleeTys_head_eq_of_beq h_cret_ty' h_beq']
              have h_upd := updateMiriLocalsLoop_liftLocalsCached rp.types (callTouchesCallerLocal body f)
                0 body.locals callerLocals' f.locals cache
                (SlotsMatchTys.length_eq h_cl_inv).symm
                ((SlotsMatchTys.length_eq h_cl_inv).trans (SlotsMatchTys.length_eq h_inv).symm)
                ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
              rw [updateCacheLoop_callTouchesCallerLocal body f bb args dst' cache h_bb
                (Or.inl ⟨callee, tgt, unwind, h_bterm⟩), ← h_cc_eq] at h_upd
              rw [show (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).locals.toList =
                  liftLocalsCached rp.types body.locals f.locals cache from rfl, h_upd]
              rw [show (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.pop = ctx.below from
                array_pop_push_eq _ _]
              rw [show rest.length + 2 - 1 = ctx.below.size from by
                change rest.length + 2 - 1 = below.size; rw [h_below_sz]; exact Nat.add_sub_cancel (rest.length + 1) 1]
              rw [show rest.length + 2 = ctx.below.size + 1 from by change rest.length + 2 = below.size + 1; rw [h_below_sz]]
              rfl
        | sysrootCall op rargs rdst tgt unwind =>
          rw [h_rterm] at h_term_dec
          let ⟨args, dst', h_dargs, h_ddst, h_bterm⟩ := decodeTerminator_sysrootCall_inv h_term_dec
          rw [h_bterm]
          dsimp only
          have h_calls_bb := list_all_mirGetElem? h_calls h_bb
          rw [h_bterm] at h_calls_bb
          dsimp only at h_calls_bb
          have h_evC := callTerminator_sysroot_ref_eq rp c ctx rbody body
            rbb bb f (caller :: rest) cache mem (advanceRefControl ctrl) s.callerMem s.mem
            op rargs args rdst dst' tgt unwind
            h_bdec h_rbb h_rbb_dec h_rterm h_c_len h_tr_ctx rfl h_inv
            h_calls_bb h_dargs h_ddst
          dsimp only at h_evC
          dsimp only [st] at h_step_term
          rw [h_rterm] at h_step_term
          cases h_ec : evalCallTerminator body bb f (caller :: rest) s.mem s.callerMem
              0 (some op) (sysrootNumBody op) args dst' tgt unwind with
          | fault k =>
            rw [h_ec] at h_evC
            let ⟨err, st', h_err, h_fk⟩ := h_evC
            rw [h_rterm] at h_err
            rw [h_err] at h_step_term
            have h_em_err :
                Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                  (st', .error err) := by
              rw [h_step_eq, h_step_term]; rfl
            rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
          | done _ => rw [h_ec] at h_evC; exact False.elim h_evC
          | step s' =>
            rw [h_ec] at h_evC
            let ⟨callerLocals', callerCache', h_cc_eq, h_cc_len, h_cl_inv, h_dst_true,
              dstTy', retTy', calleeLocals, argVals, h_dst_ty', h_dst_supp', h_cret_ty', h_beq',
              _, h_s'_eq, h_res_eq⟩ := h_evC
            subst h_s'_eq
            rw [h_rterm] at h_res_eq
            rw [h_res_eq] at h_step_term
            have h_em_ok :
                Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                  (mkGenSimState rp (SimFrameCtx.call rp.types
                      (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'))
                      (some (ctx.below.size + 1)) (fnTagForSysroot op) ctx.below.size dst'.localId dstTy' tgt)
                    (sysrootNumRefBody rp.types op) 0 0 (sysrootNumBody op).locals calleeLocals
                    (calleeInitCacheLoop (sysrootNumBody op).argumentCount 0 (sysrootNumBody op).locals)
                    mem (advanceRefControl ctrl) s.callerMem, .ok true) := by
              rw [h_step_eq, h_step_term]; rfl
            dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome]
            rw [h_lt, ite_not_true_eq, h_em_ok]
            change (if (mkGenSimState _ _ _ _ _ _ _ _ _ _ _).stack.frames.isEmpty then _ else _) = _
            have h_ne_emp : (mkGenSimState rp (SimFrameCtx.call rp.types
                  (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'))
                  (some (ctx.below.size + 1)) (fnTagForSysroot op) ctx.below.size dst'.localId dstTy' tgt)
                (sysrootNumRefBody rp.types op) 0 0 (sysrootNumBody op).locals calleeLocals
                (calleeInitCacheLoop (sysrootNumBody op).argumentCount 0 (sysrootNumBody op).locals)
                mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty = false := by
              dsimp only [mkGenSimState, mkRefMiriStackState]
              exact array_isEmpty_push_false _ _
            rw [h_ne_emp, ite_false_eq]
            rw [h_miri_eq]
            dsimp only [st, mkGenSimState]
            rw [show nextRefControlForStep body f (mkRefMiriStackState
                (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).machine.user.control = advanceRefControl ctrl from h_nc]
            let ⟨th, h_th, _⟩ := mkRefMiriStackState_activeThread?
              (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem
            rw [h_th]
            dsimp only [liftStackStep]
            have h_osz : (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames.size = rest.length + 2 := by
              dsimp only [mkRefMiriStackState]
              rw [Array.size_push]; change below.size + 1 = rest.length + 2; rw [h_below_sz]
            rw [h_osz]
            have h_beq_false : Nat.beq (List.length (caller :: rest) + 2) (rest.length + 2) = false := by
              dsimp only [List.length_cons]
              rw [Nat.add_right_comm rest.length 1 2]
              exact nat_beq_false_of_ne (Nat.succ_ne_self _)
            have h_beq_true : Nat.beq (List.length (caller :: rest) + 2) (rest.length + 2 + 1) = true := by
              dsimp only [List.length_cons]
              exact Nat.beq_refl _
            rw [h_beq_false, ite_false_eq, h_beq_true, ite_true_eq]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames.back? =
                some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) from
              array_back?_push _ _]
            dsimp only
            rw [refResolveCalleeBody_sysroot]
            dsimp only
            rw [show (sysrootNumRefBody rp.types op).argumentCount = (sysrootNumBody op).argumentCount from rfl]
            rw [show ([MirTy.int op.width op.signed, MirTy.int op.width op.signed, MirTy.int op.width op.signed][0]?.getD MirTy.unit) = dstTy' from
              calleeTys_head_eq_of_beq h_cret_ty' h_beq']
            have h_upd := updateMiriLocalsLoop_liftLocalsCached rp.types (callTouchesCallerLocal body f)
              0 body.locals callerLocals' f.locals cache
              (SlotsMatchTys.length_eq h_cl_inv).symm
              ((SlotsMatchTys.length_eq h_cl_inv).trans (SlotsMatchTys.length_eq h_inv).symm)
              ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
            rw [updateCacheLoop_callTouchesCallerLocal body f bb args dst' cache h_bb
              (Or.inr ⟨op, tgt, unwind, h_bterm⟩), ← h_cc_eq] at h_upd
            rw [show (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).locals.toList =
                liftLocalsCached rp.types body.locals f.locals cache from rfl, h_upd]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames.pop = ctx.below from
              array_pop_push_eq _ _]
            rw [show rest.length + 2 - 1 = ctx.below.size from by
              change rest.length + 2 - 1 = below.size; rw [h_below_sz]; exact Nat.add_sub_cancel (rest.length + 1) 1]
            rw [show rest.length + 2 = ctx.below.size + 1 from by change rest.length + 2 = below.size + 1; rw [h_below_sz]]
            rfl
        | return_ =>
          rw [h_rterm] at h_term_dec
          injection h_term_dec with h_bt_eq
          rw [← h_bt_eq]
          dsimp only
          have h_eq_ty : MirTy.beq retTy_sim dstTy = true := by
            rw [← MirTy.eq_of_beq h_beq]; exact MirTy.beq_refl _
          cases h_caller_sim with
          | root h_c_defId h_c_sro h_c_rdst h_c_rtgt h_c_fs =>
            let ⟨cBodySim, callerRbody, callerCache, h_c_bs, h_c_rbs, h_c_bdec, _, _, _, _,
              _, _, _, h_c_supp, h_c_inv, _, h_c_crep, h_c_rf⟩ := h_c_fs
            have h_c_act : activeFrameBody p caller = some cBodySim := by
              dsimp only [activeFrameBody]; rw [h_c_sro]; exact h_c_bs
            rw [h_caller_b] at h_c_act; injection h_c_act with hc_eq; subst hc_eq
            let callerCtx : SimFrameCtx :=
              { SimFrameCtx.root caller.defId rs.retPlace with topRel? := some 0 }
            have h_rcaller_eq : rcaller = mkGenSimFrame rp callerCtx callerRbody
                caller.blockIdx caller.stmtIdx callerBody.locals caller.locals callerCache :=
              h_c_rf
            have h_dst_c : MirSemantics.getElem? callerCache dst.localId = some true := by
              rw [h_c_crep]; exact getElem?_replicate_true h_dst_ty
            have h_ctx_below : ctx.below = callerCtx.below.push rcaller := rfl
            have h_ctx_tr : ctx.topRel? = some ctx.below.size := by
              dsimp only [ctx]; rw [h_topRel_eq]; rfl
            have h_ctx_rp : ctx.retPlace = .frameLocal callerCtx.below.size dst.localId none
                (refLocalLayoutForTy rp.types dstTy)
                (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0) := rfl
            have h_evR := nonRootReturn_ref_eq rp p c ctx callerCtx rbody callerRbody
              body callerBody rbb bb f caller retTy_sim dstTy cache callerCache rcaller []
              mem (advanceRefControl ctrl) s.callerMem s.mem dst
              h_bdec h_c_bdec h_c_len h_rbb h_rbb_dec h_rterm h_cret_ty h_dst_ty h_eq_ty
              h_dst_c h_ret_dst h_dst_proj h_caller_b h_supp h_c_supp h_inv h_c_inv
              h_rcaller_eq h_ctx_below h_ctx_tr rfl h_ctx_rp rfl rfl
            dsimp only at h_evR
            dsimp only [st] at h_step_term
            rw [h_rterm] at h_step_term
            cases h_enr : evalNonRootReturn p body bb f caller [] s.mem s.callerMem with
            | fault k =>
              rw [h_enr] at h_evR
              let ⟨err, st', h_err, h_fk⟩ := h_evR
              rw [h_err] at h_step_term
              have h_em_err :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (st', .error err) := by
                rw [h_step_eq, h_step_term]; rfl
              rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
            | done _ => rw [h_enr] at h_evR; exact False.elim h_evR
            | step s' =>
              rw [h_enr] at h_evR
              let ⟨tgt, callerLocals', h_s'_eq, h_res_eq⟩ := h_evR
              subst h_s'_eq
              have h_cinv' : SlotsMatchTys callerBody.locals callerLocals' :=
                evalNonRootReturn_step_inv h_caller_b h_c_inv h_enr
              rw [h_res_eq] at h_step_term
              have h_em_ok :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (mkGenSimState rp { callerCtx with topRel? := some callerCtx.below.size }
                      callerRbody tgt 0 callerBody.locals callerLocals' callerCache
                      mem (advanceRefControl ctrl) s.callerMem, .ok true) := by
                rw [h_step_eq, h_step_term]; rfl
              dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome]
              rw [h_lt, ite_not_true_eq, h_em_ok]
              change (if (mkGenSimState _ _ _ _ _ _ _ _ _ _ _).stack.frames.isEmpty then _ else _) = _
              rw [show (mkGenSimState rp { callerCtx with topRel? := some callerCtx.below.size }
                    callerRbody tgt 0 callerBody.locals callerLocals' callerCache
                    mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty = false from rfl,
                ite_false_eq]
              rw [h_miri_eq]
              dsimp only [st, mkGenSimState]
              rw [show nextRefControlForStep body f (mkRefMiriStackState
                  (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).machine.user.control = advanceRefControl ctrl from h_nc]
              let ⟨th, h_th, _⟩ := mkRefMiriStackState_activeThread?
                (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem
              rw [h_th]
              dsimp only [liftStackStep]
              rw [show (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.size = 2 from rfl,
                show (Nat.beq 2 1) = false from rfl, ite_false_eq,
                show (Nat.beq 2 2) = true from rfl, ite_true_eq]
              rw [show (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames[0]? = some rcaller from rfl,
                h_ret_dst]
              dsimp only
              rw [h_rcaller_eq]
              dsimp only [mkGenSimFrame]
              rw [toMiriBody_locals_filterMap_resolveTy h_c_bdec]
              have h_c_len' : callerCache.length = callerBody.locals.length := by
                rw [h_c_crep, List.length_replicate]
              rw [updateMiriLocalsLoop_nonRootReturn rp.types callerBody caller.locals callerLocals'
                callerCache dst.localId h_c_inv h_cinv' h_c_len' h_dst_c]
              rfl
          | @push _ grandCaller grandRest _ rGrandCaller rGrandRest grandBody callerBody_sim
              cDst cDstTy cRetTy_sim
              h_gc_sim h_gc_b h_c_b h_c_rdst h_c_dst_proj h_c_dst_ty h_c_dst_supp
              h_c_cret_ty h_c_beq h_c_ret_tgt h_c_rc_ls h_c_cf =>
            let ⟨cBodySim, callerRbody, callerCache, callerFnTag, h_c_bs, h_c_rbs, h_c_bdec,
              h_c_fnTag, h_c_crate_body, h_c_sys_defId, _, _, _, _, _, _, _, _, h_c_supp,
              h_c_inv, _, h_caller_c_len, h_c_rf⟩ := h_c_cf
            rw [h_caller_b] at h_c_bs; injection h_c_bs with hcb_eq; subst hcb_eq
            rw [h_caller_b] at h_c_b; injection h_c_b with hcb2_eq; subst hcb2_eq
            subst h_c_fnTag
            have h_rgr_len : rGrandRest.length = grandRest.length := by
              have h_l := framesSimInv_length_eq h_gc_sim
              simp [List.length_cons] at h_l
              exact h_l
            let callerCtx : SimFrameCtx := SimFrameCtx.call rp.types
              ⟨(rGrandCaller :: rGrandRest).reverse⟩ (some (grandRest.length + 1))
              (match caller.sysrootOp? with | some op => fnTagForSysroot op | none => fnTagForCrate caller.defId)
              grandRest.length cDst.localId cDstTy caller.retTarget?
            have h_cbelow_sz : callerCtx.below.size = grandRest.length + 1 := by
              dsimp only [callerCtx, SimFrameCtx.call]
              simp [List.length_reverse, List.length_cons, h_rgr_len]
            have h_rcaller_eq : rcaller = mkGenSimFrame rp callerCtx callerRbody
                caller.blockIdx caller.stmtIdx callerBody.locals caller.locals callerCache :=
              h_c_rf
            have h_dst_c : MirSemantics.getElem? callerCache dst.localId = some true := by
              let ⟨ls, h_rc_get, h_rc_is⟩ := h_rc_ls
              rw [h_rcaller_eq] at h_rc_get
              dsimp only [mkGenSimFrame, mkRefMiriCallFrame] at h_rc_get
              rw [array_getElem?_eq_mirGetElem?] at h_rc_get
              exact getElem?_liftLocalsCached_layout_isSome rp.types callerBody.locals caller.locals
                callerCache dst.localId (SlotsMatchTys.length_eq h_c_inv).symm
                ((SlotsMatchTys.length_eq h_c_inv).trans h_caller_c_len.symm) h_rc_get h_rc_is
            have h_ctx_below : ctx.below = callerCtx.below.push rcaller := by
              change (⟨(rcaller :: rGrandCaller :: rGrandRest).reverse⟩ : Array _) =
                (⟨(rGrandCaller :: rGrandRest).reverse⟩ : Array _).push rcaller
              exact array_reverse_cons_push _ _
            have h_ctx_tr : ctx.topRel? = some ctx.below.size := by
              dsimp only [ctx]; rw [h_topRel_eq]; rfl
            have h_ctx_rp : ctx.retPlace = .frameLocal callerCtx.below.size dst.localId none
                (refLocalLayoutForTy rp.types dstTy)
                (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0) := by
              dsimp only [ctx, SimFrameCtx.call]
              rw [h_cbelow_sz]
              rfl
            have h_evR := nonRootReturn_ref_eq rp p c ctx callerCtx rbody callerRbody
              body callerBody rbb bb f caller retTy_sim dstTy cache callerCache rcaller
              (grandCaller :: grandRest) mem (advanceRefControl ctrl) s.callerMem s.mem dst
              h_bdec h_c_bdec h_c_len h_rbb h_rbb_dec h_rterm h_cret_ty h_dst_ty h_eq_ty
              h_dst_c h_ret_dst h_dst_proj h_caller_b h_supp h_c_supp h_inv h_c_inv
              h_rcaller_eq h_ctx_below h_ctx_tr rfl h_ctx_rp rfl rfl
            dsimp only at h_evR
            dsimp only [st] at h_step_term
            rw [h_rterm] at h_step_term
            cases h_enr : evalNonRootReturn p body bb f caller (grandCaller :: grandRest) s.mem s.callerMem with
            | fault k =>
              rw [h_enr] at h_evR
              let ⟨err, st', h_err, h_fk⟩ := h_evR
              rw [h_err] at h_step_term
              have h_em_err :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (st', .error err) := by
                rw [h_step_eq, h_step_term]; rfl
              rw [evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
            | done _ => rw [h_enr] at h_evR; exact False.elim h_evR
            | step s' =>
              rw [h_enr] at h_evR
              let ⟨tgt, callerLocals', h_s'_eq, h_res_eq⟩ := h_evR
              subst h_s'_eq
              have h_cinv' : SlotsMatchTys callerBody.locals callerLocals' :=
                evalNonRootReturn_step_inv h_caller_b h_c_inv h_enr
              rw [h_res_eq] at h_step_term
              have h_em_ok :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (mkGenSimState rp { callerCtx with topRel? := some callerCtx.below.size }
                      callerRbody tgt 0 callerBody.locals callerLocals' callerCache
                      mem (advanceRefControl ctrl) s.callerMem, .ok true) := by
                rw [h_step_eq, h_step_term]; rfl
              dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome]
              rw [h_lt, ite_not_true_eq, h_em_ok]
              change (if (mkGenSimState _ _ _ _ _ _ _ _ _ _ _).stack.frames.isEmpty then _ else _) = _
              have h_ne_emp : (mkGenSimState rp { callerCtx with topRel? := some callerCtx.below.size }
                    callerRbody tgt 0 callerBody.locals callerLocals' callerCache
                    mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty = false := by
                dsimp only [mkGenSimState, mkRefMiriStackState]
                exact array_isEmpty_push_false _ _
              rw [h_ne_emp, ite_false_eq]
              rw [h_miri_eq]
              dsimp only [st, mkGenSimState]
              rw [show nextRefControlForStep body f (mkRefMiriStackState
                  (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).machine.user.control = advanceRefControl ctrl from h_nc]
              let ⟨th, h_th, _⟩ := mkRefMiriStackState_activeThread?
                (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem
              rw [h_th]
              dsimp only [liftStackStep]
              have h_osz : (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.size = grandRest.length + 3 := by
                dsimp only [mkRefMiriStackState]
                rw [Array.size_push]; change below.size + 1 = grandRest.length + 3; rw [h_below_sz]; rfl
              rw [h_osz]
              have h_beq_f1 : Nat.beq (List.length grandRest + 2) (grandRest.length + 3) = false :=
                nat_beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _))
              have h_beq_f2 : Nat.beq (List.length grandRest + 2) (grandRest.length + 3 + 1) = false :=
                nat_beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)))
              have h_beq_t : Nat.beq (List.length grandRest + 2 + 1) (grandRest.length + 3) = true :=
                Nat.beq_refl _
              rw [h_beq_f1, ite_false_eq, h_beq_f2, ite_false_eq, h_beq_t, ite_true_eq]
              have h_pop1 : (mkRefMiriStackState (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                  ctx.topRel? mem ctrl s.callerMem).stack.frames.pop = callerCtx.below.push rcaller := by
                change (ctx.below.push _).pop = callerCtx.below.push rcaller
                rw [array_pop_push_eq, h_ctx_below]
              rw [h_pop1, array_back?_push, h_ret_dst]
              dsimp only
              have h_c_res :
                  refResolveCalleeBody rp (match caller.sysrootOp? with
                    | some op => fnTagForSysroot op | none => fnTagForCrate caller.defId) =
                    some (callerRbody, callerBody.locals) := by
                cases h_csro : caller.sysrootOp? with
                | some op =>
                  dsimp only [activeFrameBody] at h_caller_b
                  dsimp only [activeRefFrameBody] at h_c_rbs
                  rw [h_csro] at h_caller_b h_c_rbs
                  injection h_caller_b with h_cb_sys
                  injection h_c_rbs with h_crb_sys
                  subst h_cb_sys h_crb_sys
                  exact refResolveCalleeBody_sysroot rp op
                | none =>
                  have h_get_cb := h_c_crate_body h_csro
                  dsimp only [activeRefFrameBody] at h_c_rbs
                  rw [h_csro] at h_c_rbs
                  exact refResolveCalleeBody_crate rp caller.defId callerRbody callerBody.locals
                    h_c_rbs (decodeBody_locals h_c_bdec)
              rw [h_rcaller_eq]
              dsimp only [mkGenSimFrame, mkRefMiriCallFrame, callerCtx, SimFrameCtx.call]
              rw [h_c_res]
              dsimp only
              rw [updateMiriLocalsLoop_nonRootReturn rp.types callerBody caller.locals callerLocals'
                callerCache dst.localId h_c_inv h_cinv' h_caller_c_len h_dst_c]
              rw [array_pop_push_eq]
              rw [array_push_size_sub_one]
              rfl
        | goto _ | unreachable | unwindResume
        | switchInt _ _ | assert _ _ _ _ _ | coreCall _ _ _ _ _
        | callNe _ _ _ _ _ | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _
        | callIndirect _ _ _ _ _ _ | drop _ _ _ | osSync _ _ _ _ _
        | unsupported =>
          have h_noncall :
              (∀ callee args dst tgt uw, rbb.terminator ≠ .call callee args dst tgt uw) ∧
              (∀ op args dst tgt uw, rbb.terminator ≠ .sysrootCall op args dst tgt uw) := by
            constructor
            · intro callee args dst tgt uw h_eq; rw [h_rterm] at h_eq; cases h_eq
            · intro op args dst tgt uw h_eq; rw [h_rterm] at h_eq; cases h_eq
          have h_evT := evalTerminator_ref_eq rp c ctx rbody body rbb bb f (MirTy.unit) cache
            rs.retPlace mem (advanceRefControl ctrl) s.callerMem s.mem h_bdec h_c_len h_bb h_rbb
            h_rbb_dec rfl (fun h_eq => by rw [h_rterm] at h_eq; cases h_eq) h_noncall
            h_act h_supp h_inv
          dsimp only at h_evT
          have h_bnoncall := decodeTerminator_ne_call h_noncall h_term_dec
          have h_bne_ret : bb.terminator ≠ .return_ :=
            decodeTerminator_ne_return (fun h_eq => by rw [h_rterm] at h_eq; cases h_eq) h_term_dec
          have h_rhs_ev :
              (match bb.terminator with
                | .call callee args dst target unwind =>
                  match MirSemantics.getElem? p.bodies callee with
                  | none => .fault .unsupported
                  | some calleeBody =>
                    evalCallTerminator body bb f (caller :: rest) s.mem s.callerMem callee none calleeBody args dst target unwind
                | .sysrootCall op args dst target unwind =>
                  evalCallTerminator body bb f (caller :: rest) s.mem s.callerMem 0 (some op) (sysrootNumBody op) args dst target unwind
                | .return_ => evalNonRootReturn p body bb f caller rest s.mem s.callerMem
                | _ => attachCallers (caller :: rest) (evalTerminator body bb f s.mem s.callerMem
                    rp.panicStrategy rp.hasLocalPanicHandler)) =
              attachCallers (caller :: rest) (evalTerminator body bb f s.mem s.callerMem
                rp.panicStrategy rp.hasLocalPanicHandler) := by
            cases h_rt_eq : bb.terminator with
            | return_ => exact False.elim (h_bne_ret h_rt_eq)
            | call c a d g u => exact False.elim (h_bnoncall.1 c a d g u h_rt_eq)
            | sysrootCall o a d g u => exact False.elim (h_bnoncall.2 o a d g u h_rt_eq)
            | goto _ | unreachable | unwindResume
            | switchInt _ _ | assert _ _ _ _ _ | coreCall _ _ _ _ _
            | callNe _ _ _ _ _
            | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _
            | callIndirect _ _ _ _ _ _ | drop _ _ _ | osSync _ _ _ _ _
            | unsupported => rfl
          rw [h_rhs_ev]
          rw [h_rterm] at h_step_term
          cases h_et : evalTerminator body bb f s.mem s.callerMem
              rp.panicStrategy rp.hasLocalPanicHandler with
          | fault k =>
            rw [h_et] at h_evT
            let ⟨err, st', h_err, h_fk⟩ := h_evT
            rw [h_rterm] at h_err
            rw [h_err] at h_step_term
            have h_em_err :
                Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                  (st', .error err) := by
              rw [h_step_eq, h_step_term]; rfl
            rw [attachCallers_fault_eq, evalRefStep_of_err rp c rs _ err k h_lt h_fk h_em_err]; rfl
          | done out =>
            rw [h_et] at h_evT
            cases out with
            | aborted cm' =>
              let ⟨st', h_err_t, h_cm'⟩ := h_evT
              rw [h_rterm] at h_err_t
              rw [h_err_t] at h_step_term
              have h_em_err :
                  Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                    (st',
                     .error (.termination (.abort "panic abort"))) := by
                rw [h_step_eq, h_step_term]; rfl
              dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome, attachCallers]
              rw [h_lt, ite_not_true_eq, h_em_err]
              dsimp only
              rw [h_cm']
            | returned _ =>
              have h_ab := evalTerminator_done_aborted_of_ne_return h_bne_ret h_et
              cases h_ab
            | unwound _ => exact False.elim h_evT
          | step s' =>
            rw [h_et] at h_evT
            let ⟨tgt, slots', h_s'_eq, h_res_eq⟩ := h_evT
            subst h_s'_eq
            have h_inv' : SlotsMatchTys body.locals slots' := by
              let ⟨_, hw', _, h_w, _⟩ := evalTerminator_step_inv h_inv h_et
              injection hw' with h_fs
              injection h_fs with h_feq
              subst h_feq
              exact h_w
            rw [h_rterm] at h_res_eq
            rw [h_res_eq] at h_step_term
            have h_em_ok :
                Miri.Interpreter.ExecutionMachine.step (refExecutionConfig rp) refLimits c rs.miri =
                  (mkGenSimState rp ctx rbody tgt 0 body.locals
                    slots' (termCacheTouch bb.terminator cache) mem (advanceRefControl ctrl) s.callerMem, .ok true) := by
              rw [h_step_eq, h_step_term]; rfl
            dsimp only [evalRefStep, mapStepRes, stepResultToRefOutcome, attachCallers, List.cons_append, List.nil_append]
            rw [h_lt, ite_not_true_eq, h_em_ok]
            change (if (mkGenSimState _ _ _ _ _ _ _ _ _ _ _).stack.frames.isEmpty then _ else _) = _
            have h_ne_emp : (mkGenSimState rp ctx rbody tgt 0 body.locals
                slots' (termCacheTouch bb.terminator cache) mem (advanceRefControl ctrl) s.callerMem).stack.frames.isEmpty = false := by
              dsimp only [mkGenSimState, mkRefMiriStackState]
              exact array_isEmpty_push_false _ _
            rw [h_ne_emp, ite_false_eq]
            rw [h_miri_eq]
            dsimp only [st, mkGenSimState]
            let ⟨th, h_th, h_trel⟩ := mkRefMiriStackState_activeThread?
              (ctx.below.push (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
              ctx.topRel? mem ctrl s.callerMem
            rw [h_th]; dsimp only; rw [h_trel]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).machine.memory = mem from rfl]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).machine.user.control = ctrl from rfl]
            rw [h_nc]
            dsimp only [liftStackStep]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames.size = rest.length + 2 from by
              dsimp only [mkRefMiriStackState]
              rw [Array.size_push]; change below.size + 1 = rest.length + 2; rw [h_below_sz]]
            rw [show (Nat.beq (rest.length + 2) (rest.length + 2)) = true from Nat.beq_refl _, ite_true_eq]
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames.back? =
                some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) from
              array_back?_push _ _]
            dsimp only
            rw [show (mkRefMiriStackState (ctx.below.push
                (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache))
                ctx.topRel? mem ctrl s.callerMem).stack.frames.pop = ctx.below from
              array_pop_push_eq _ _]
            have h_upd := updateMiriLocalsLoop_liftLocalsCached rp.types (stepTouchesLocal body f)
              0 body.locals slots' f.locals cache
              (SlotsMatchTys.length_eq h_inv').symm
              ((SlotsMatchTys.length_eq h_inv').trans (SlotsMatchTys.length_eq h_inv).symm)
              ((SlotsMatchTys.length_eq h_inv).trans h_c_len.symm)
            rw [updateCacheLoop_stepTouchesLocal_term body f bb h_bb h_st h_beq_len cache] at h_upd
            rw [show (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).locals.toList =
                liftLocalsCached rp.types body.locals f.locals cache from rfl, h_upd]
            rfl

/-- One $M_{\text{ref}}$ step via `Miri.Interpreter.ExecutionMachine.step` from
a simulated state computes exactly the lifted $M_{\text{anneal}}$ step. -/
theorem evalRefStep_eq_base : EvalRefStepEqClaim := by
  intro rp p s rs f callers body rbody h_dec h_sim hs h_body h_rbody h_lt c
  let ⟨rframes, retTy, mem, ctrl, topRel?, _, _, h_smem, h_ert, h_rty,
    h_init, h_ctrl, h_tr, h_miri, h_fsim⟩ := h_sim
  rw [hs] at h_fsim
  exact evalRefStep_eq_base_aux rp p s rs f callers body rbody h_dec hs h_body h_rbody h_lt c
    rframes retTy mem ctrl topRel? h_smem h_ert h_rty h_init h_ctrl h_tr h_miri
    rframes.toList.reverse rfl h_fsim

end Anneal.MirCorrespondence
