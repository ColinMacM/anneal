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
import Anneal.MirCorrespondence.StmtTermStep.Return
import Anneal.MirCorrespondence.StmtTermStep.CallPush

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open StmtTermStepInternal

/-!
# Call Argument Evaluation and `evalCalleeAndArgs` Correspondence
(`Anneal.MirCorrespondence.StmtTermStep.CallArgs`)

Call cache-touch lemmas, optional call-argument evaluation, `callHooks`
rewrites, and `evalCalleeAndArgs_ref_eq`.
-/

private theorem withValidation_refExecCfg_idem (rp : RefProg) :
    Miri.Interpreter.ExecutionMachine.withValidation (refExecCfg rp) refLimits =
      refExecCfg rp := rfl

private theorem cacheTouch_preserves_true {cache : List Bool} {i j : Nat}
    (h_i : MirSemantics.getElem? cache i = some true) :
    MirSemantics.getElem? (cacheTouch cache j) i = some true := by
  cases Classical.em (i = j) with
  | inl hij => subst hij; exact getElem?_cacheTouch_self h_i
  | inr hij => rw [getElem?_cacheTouch_ne (Ne.symm hij)]; exact h_i

private theorem operandCacheTouch_preserves_true {cache : List Bool} {i : Nat}
    (op : Operand) (h_i : MirSemantics.getElem? cache i = some true) :
    MirSemantics.getElem? (operandCacheTouch cache op) i = some true := by
  cases op with
  | copy p | move p => exact cacheTouch_preserves_true h_i
  | constant _ => exact h_i

namespace StmtTermStepInternal
noncomputable def callCacheTouch (dstId : LocalId)
    (args : List Operand) (cache : List Bool) : List Bool :=
  args.foldl operandCacheTouch (cacheTouch cache dstId)
end StmtTermStepInternal

private theorem callCacheTouch_length (dstId : LocalId) (args : List Operand)
    (cache : List Bool) :
    (callCacheTouch dstId args cache).length = cache.length := by
  dsimp only [callCacheTouch]
  have h_fold : ∀ (xs : List Operand) (c : List Bool),
      (xs.foldl operandCacheTouch c).length = c.length := by
    intro xs
    induction xs with
    | nil => intro c; rfl
    | cons x rest ih =>
      intro c
      dsimp only [List.foldl]
      rw [ih, operandCacheTouch_length]
  rw [h_fold, cacheTouch_length]

private theorem updateCacheLoop_args_foldl :
    ∀ (args : List Operand) (cache : List Bool),
      updateCacheLoop (fun idx => args.any fun a => operandTouchesLocal a idx) 0 cache =
        args.foldl operandCacheTouch cache
  | [], cache => updateCacheLoop_false _ 0 cache (fun _ _ => rfl)
  | op :: rest, cache => by
    have h_fn :
        (fun idx => (op :: rest).any fun a => operandTouchesLocal a idx) =
          (fun idx => operandTouchesLocal op idx ||
            rest.any fun a => operandTouchesLocal a idx) := rfl
    rw [h_fn, ← updateCacheLoop_comp (operandTouchesLocal op) _ 0 cache,
      updateCacheLoop_operandCacheTouch]
    exact updateCacheLoop_args_foldl rest (operandCacheTouch cache op)

namespace StmtTermStepInternal
theorem updateCacheLoop_callCacheTouch (dstId : LocalId)
    (args : List Operand) (cache : List Bool) :
    updateCacheLoop
        (fun idx => Nat.beq dstId idx || args.any fun a => operandTouchesLocal a idx)
        0 cache =
      callCacheTouch dstId args cache := by
  rw [← updateCacheLoop_comp (fun idx => Nat.beq dstId idx) _ 0 cache,
    updateCacheLoop_cacheTouch]
  exact updateCacheLoop_args_foldl args (cacheTouch cache dstId)
end StmtTermStepInternal

private theorem mkGenSimState_frameIndex (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory) :
    (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm).stack.frameIndex =
      .ok ctx.below.size := by
  dsimp only [mkGenSimState, mkRefMiriStackState]
  rw [stack_frameIndex_push]

private theorem evalOperand_function_tag_ok (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (fnTag : Nat) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    let funcOp : Miri.MIR.Operand :=
      .Constant { span := { id := 1 }, userType := none, value := .Val .ZeroSized (fnTyBase rp.types + fnTag) }
    calls.evalOperand c funcOp st =
      .ok { op := .immediate .uninit, layout := { ty := fnTyBase rp.types + fnTag, layout := refUnitLayoutData } } st := by
  intro st calls funcOp
  have h_deinit : (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).deinitMovedPlace = true := rfl
  have h_const :
      (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).constant =
        (refOperandLeaves rp.types).constant := rfl
  have h_leaf : ∀ (s : Miri.Interpreter.MachineHooks.State Unit RefUser),
      (refOperandLeaves rp.types).constant c
          { span := { id := 1 }, userType := none, value := .Val .ZeroSized (fnTyBase rp.types + fnTag) }
          none s =
        .ok { op := .immediate .uninit, layout := { ty := fnTyBase rp.types + fnTag, layout := refUnitLayoutData } } s := by
    intro s
    dsimp only [refOperandLeaves]
    change (if Nat.ble (fnTyBase rp.types) (fnTyBase rp.types + fnTag) = true then
        (EStateM.Result.ok
          ({ op := .immediate .uninit, layout := { ty := fnTyBase rp.types + fnTag, layout := refUnitLayoutData } } :
            Miri.Interpreter.OpTy Miri.Memory.Provenance) s :
          EStateM.Result Miri.Interpreter.StepError (Miri.Interpreter.MachineHooks.State Unit RefUser)
            (Miri.Interpreter.OpTy Miri.Memory.Provenance))
      else EStateM.Result.error (Miri.Interpreter.StepError.unsupported "invalid function TyId") s) = _
    rw [Nat.ble_eq.mpr (Nat.le_add_right _ _)]
    rfl
  dsimp only [calls, Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  dsimp only [Miri.Interpreter.ExecutionCalls.make, Miri.Interpreter.OperandMachine.evalOperand, funcOp,
    bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  rw [h_const, h_deinit, ite_true_eq]
  dsimp only [EStateM.bind, EStateM.modifyGet, EStateM.pure, ite_true_eq]
  rw [h_leaf]
  rfl

namespace StmtTermStepInternal
theorem placeToOp_local_live (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy) (optVal : Option Val)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some (.immediate optVal)) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    let rsp : Miri.Interpreter.RuntimeStackPlace Miri.Memory.Provenance :=
      .frameLocal ctx.below.size id none (refLocalLayoutForTy rp.types ty) (.ofAllocationToken 0)
    calls.placeToOp c rsp st =
      .ok ⟨.immediate (optValToMiriImm ty optVal), refLocalLayoutForTy rp.types ty⟩
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
          (cacheTouch cache id) mem ctrl cm) := by
  intro st calls rsp
  have h_fi := placeHooks_frameIndex_ok rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
  have h_dbg : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.debugAssertions = false := rfl
  have h_lo := placeMachine_localToOp_live rp c ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    id ty optVal h_locs h_c_len h_ty h_sl
  dsimp only [calls, Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  dsimp only [Miri.Interpreter.ExecutionCalls.make, rsp, Miri.Interpreter.RuntimeStackPlace.toRuntimePlace,
    Miri.Interpreter.placeToOp, Miri.Interpreter.placeToOpCore,
    bind, Bind.bind, pure, Pure.pure]
  change EStateM.bind ((Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.frameIndex) _ st = _
  rw [eStateM_bind_ok h_fi]
  rw [show (ctx.below.size != ctx.below.size) = false from by simp, ite_false_eq]
  rw [h_dbg, ite_false_eq]
  have h_lo' :
      (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.localToOp c id st =
        .ok ⟨.immediate (optValToMiriImm ty optVal), refLocalLayoutForTy rp.types ty⟩
          (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots (cacheTouch cache id) mem ctrl cm) := h_lo
  change EStateM.bind
    ((Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.localToOp c id) _ st = _
  rw [eStateM_bind_ok h_lo']
  rw [ite_false_eq]
  rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem placeToOp_local_dead (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some .dead) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    let rsp : Miri.Interpreter.RuntimeStackPlace Miri.Memory.Provenance :=
      .frameLocal ctx.below.size id none (refLocalLayoutForTy rp.types ty) (.ofAllocationToken 0)
    ∃ st', calls.placeToOp c rsp st = .error (.stack (.localExpectedLive id)) st' := by
  intro st calls rsp
  have h_fi := placeHooks_frameIndex_ok rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
  have h_dbg : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.debugAssertions = false := rfl
  let ⟨st', h_lo⟩ := placeMachine_localToOp_dead rp c ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    id ty h_locs h_c_len h_ty h_sl
  refine ⟨st', ?_⟩
  dsimp only [calls, Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  dsimp only [Miri.Interpreter.ExecutionCalls.make, rsp, Miri.Interpreter.RuntimeStackPlace.toRuntimePlace,
    Miri.Interpreter.placeToOp, Miri.Interpreter.placeToOpCore,
    bind, Bind.bind, pure, Pure.pure]
  change EStateM.bind ((Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.frameIndex) _ st = _
  rw [eStateM_bind_ok h_fi]
  rw [show (ctx.below.size != ctx.below.size) = false from by simp, ite_false_eq]
  rw [h_dbg, ite_false_eq]
  have h_lo' :
      (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.localToOp c id st =
        .error (.stack (.localExpectedLive id)) st' := h_lo
  change EStateM.bind
    ((Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.localToOp c id) _ st = _
  dsimp only [EStateM.bind]
  rw [h_lo']
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem placeMachine_layoutLocal_ok (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy) (slot : LocalSlot)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some slot) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    calls.localLayout c id st =
      .ok (refLocalLayoutForTy rp.types ty)
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
          (cacheTouch cache id) mem ctrl cm) := by
  intro st calls
  let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
  have h_gl := mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache id ty slot b h_ty h_sl h_c
  dsimp only [calls, Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  dsimp only [Miri.Interpreter.ExecutionCalls.make, Miri.Interpreter.PlaceMachine.layoutLocal,
    bind, Bind.bind]
  rw [eStateM_bind_ok h_cf]
  rw [h_gl]
  dsimp only [pure, Pure.pure]
  rw [eStateM_bind_pure]
  cases b with
  | true =>
    dsimp only [refLocalStateOfSlotWithCache, pure, Pure.pure, EStateM.pure, ite_true_eq]
    rw [cacheTouch_eq_self_of_true h_c]
  | false =>
    dsimp only [refLocalStateOfSlotWithCache, bind, Bind.bind, pure, Pure.pure]
    rw [ite_false_eq]
    dsimp only
    have h_cl : (refExecCfg rp).compiler.layout c id st = .ok (refLocalLayoutForTy rp.types ty) st :=
      operandHooks_compiler_layout_ok rp ctx c rbody blockIdx stmtIdx
        bodyLocals slots cache mem ctrl cm id ty h_locs h_ty
    have h_gc := mkGenSimFrame_getOrCacheLocalLayout_some rp ctx rbody blockIdx stmtIdx
      bodyLocals slots cache id ty slot false (refLocalLayoutForTy rp.types ty)
      h_ty h_sl h_c (fun _ => rfl)
    rw [eStateM_bind_ok h_cl, eStateM_bind_ok h_cf, h_gc]
    change (EStateM.bind (EStateM.pure _) _) st = _
    rw [eStateM_bind_pure]
    dsimp only
    rw [eStateM_bind_ok (setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
      bodyLocals slots slots cache (cacheTouch cache id) mem ctrl cm)]
    rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
noncomputable def evalCallArgOpt (callerLocalsTys : List MirTy) (locals : List LocalSlot)
    (opnd : Operand) (paramTy : MirTy) :
    Except FaultKind (Option Val × List LocalSlot) :=
  match opnd with
  | .copy place =>
    if !place.projection.isEmpty then .error .unsupported
    else
      match MirSemantics.getElem? callerLocalsTys place.localId, MirSemantics.getElem? locals place.localId with
      | some _ty, some .dead => .error .undefined
      | some ty, some (.immediate optVal) =>
        if !ty.beq paramTy then .error .unsupported
        else .ok (optVal, locals)
      | _, _ => .error .unsupported
  | .move place =>
    if !place.projection.isEmpty then .error .unsupported
    else
      match MirSemantics.getElem? callerLocalsTys place.localId, MirSemantics.getElem? locals place.localId with
      | some _ty, some .dead => .error .undefined
      | some ty, some (.immediate optVal) =>
        if !ty.beq paramTy then .error .unsupported
        else
          match MirSemantics.setElem? locals place.localId (liveUninitSlot ty) with
          | some locals' => .ok (optVal, locals')
          | none => .error .unsupported
      | _, _ => .error .unsupported
  | .constant c =>
    if !c.ty.beq paramTy then .error .unsupported
    else
      match evalConstLit c.ty c.lit with
      | .ok v => .ok (some v, locals)
      | .error k => .error k
end StmtTermStepInternal

namespace StmtTermStepInternal
noncomputable def evalCallArgsOpt (callerLocalsTys : List MirTy) :
    List LocalSlot → List Operand → List MirTy →
      Except FaultKind (List (MirTy × Option Val) × List LocalSlot)
  | locals, [], [] => .ok ([], locals)
  | locals, opnd :: restArgs, paramTy :: restParams =>
    match evalCallArgOpt callerLocalsTys locals opnd paramTy with
    | .error k => .error k
    | .ok (optVal, locals₁) =>
      match evalCallArgsOpt callerLocalsTys locals₁ restArgs restParams with
      | .error k => .error k
      | .ok (restVals, locals₂) => .ok ((paramTy, optVal) :: restVals, locals₂)
  | _, _, _ => .error .unsupported
end StmtTermStepInternal

namespace StmtTermStepInternal
def allSomeVals (xs : List (MirTy × Option Val)) : Option (List Val) :=
  xs.foldr (fun p acc => match p.2 with | none => none | some v => acc.map (v :: ·)) (some [])
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem allSomeVals_nil : allSomeVals [] = some [] := rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem allSomeVals_cons_none (t : MirTy) (rest : List (MirTy × Option Val)) :
    allSomeVals ((t, none) :: rest) = none := rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem allSomeVals_cons_some (t : MirTy) (v : Val) (rest : List (MirTy × Option Val)) :
    allSomeVals ((t, some v) :: rest) = (allSomeVals rest).map (v :: ·) := rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem evalCallArgOpt_preserves_slots_match {tys : List MirTy} {slots slots' : List LocalSlot}
    {opnd : Operand} {paramTy : MirTy} {optVal : Option Val}
    (h_inv : SlotsMatchTys tys slots)
    (h_ok : evalCallArgOpt tys slots opnd paramTy = .ok (optVal, slots')) :
    SlotsMatchTys tys slots' ∧
    (match opnd with
     | .constant c => ∃ v, optVal = some v ∧ checkVal v c.ty = true ∧ c.ty = paramTy
     | _ => SlotMatchesTy paramTy (.immediate optVal)) := by
  cases opnd with
  | copy place =>
    dsimp only [evalCallArgOpt] at h_ok
    cases h_pe : place.projection.isEmpty with
    | false => rw [h_pe] at h_ok; cases h_ok
    | true =>
      rw [h_pe, Bool.not_true, ite_false_eq] at h_ok
      cases h_ty : MirSemantics.getElem? tys place.localId with
      | none => rw [h_ty] at h_ok; cases h_ok
      | some ty =>
        rw [h_ty] at h_ok
        cases h_sl : MirSemantics.getElem? slots place.localId with
        | none => rw [h_sl] at h_ok; cases h_ok
        | some sl =>
          rw [h_sl] at h_ok
          cases sl with
          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ => cases h_ok
          | immediate ov =>
            dsimp only at h_ok
            cases h_beq : ty.beq paramTy with
            | false => rw [h_beq] at h_ok; cases h_ok
            | true =>
              rw [h_beq, Bool.not_true, ite_false_eq] at h_ok
              injection h_ok with h_tup
              injection h_tup with h_ov h_sl_eq
              cases h_ov; cases h_sl_eq
              have h_teq : ty = paramTy := MirTy.eq_of_beq h_beq
              cases h_teq
              exact ⟨h_inv, SlotsMatchTys.getElem? h_inv h_ty h_sl⟩
  | move place =>
    dsimp only [evalCallArgOpt] at h_ok
    cases h_pe : place.projection.isEmpty with
    | false => rw [h_pe] at h_ok; cases h_ok
    | true =>
      rw [h_pe, Bool.not_true, ite_false_eq] at h_ok
      cases h_ty : MirSemantics.getElem? tys place.localId with
      | none => rw [h_ty] at h_ok; cases h_ok
      | some ty =>
        rw [h_ty] at h_ok
        cases h_sl : MirSemantics.getElem? slots place.localId with
        | none => rw [h_sl] at h_ok; cases h_ok
        | some sl =>
          rw [h_sl] at h_ok
          cases sl with
          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ => cases h_ok
          | immediate ov =>
            dsimp only at h_ok
            cases h_beq : ty.beq paramTy with
            | false => rw [h_beq] at h_ok; cases h_ok
            | true =>
              rw [h_beq, Bool.not_true, ite_false_eq] at h_ok
              cases h_set : MirSemantics.setElem? slots place.localId (liveUninitSlot ty) with
              | none => rw [h_set] at h_ok; cases h_ok
              | some slots₁ =>
                rw [h_set] at h_ok
                injection h_ok with h_tup
                injection h_tup with h_ov h_sl_eq
                cases h_ov; cases h_sl_eq
                have h_teq : ty = paramTy := MirTy.eq_of_beq h_beq
                cases h_teq
                exact ⟨SlotsMatchTys.setElem? h_inv h_ty (slotMatchesTy_liveUninitSlot paramTy) h_set,
                  SlotsMatchTys.getElem? h_inv h_ty h_sl⟩
  | constant c =>
    dsimp only [evalCallArgOpt] at h_ok
    cases h_beq : c.ty.beq paramTy with
    | false => rw [h_beq] at h_ok; cases h_ok
    | true =>
      rw [h_beq, Bool.not_true, ite_false_eq] at h_ok
      cases h_lit : evalConstLit c.ty c.lit with
      | error _ => rw [h_lit] at h_ok; cases h_ok
      | ok v =>
        rw [h_lit] at h_ok
        injection h_ok with h_tup
        injection h_tup with h_ov h_sl_eq
        cases h_ov; cases h_sl_eq
        exact ⟨h_inv, ⟨v, rfl, evalConstLit_checkVal h_lit, MirTy.eq_of_beq h_beq⟩⟩
end StmtTermStepInternal

namespace StmtTermStepInternal
def callArgOpMatch (tys : List MirTy) (paramTy : MirTy) : Operand → Prop
  | .copy place | .move place =>
    place.projection.isEmpty = true ∧
    ∃ argTy, MirSemantics.getElem? tys place.localId = some argTy ∧ argTy.beq paramTy = true
  | .constant c =>
    c.ty.beq paramTy = true ∧ ∃ v, evalConstLit c.ty c.lit = .ok v
end StmtTermStepInternal

private theorem evalCallArgOpt_vs_evalCallArg {tys : List MirTy} {slots : List LocalSlot}
    (mem : MemoryState) (hasMove : Bool) (opnd : Operand) (paramTy : MirTy)
    (h_inv : SlotsMatchTys tys slots)
    (h_match : callArgOpMatch tys paramTy opnd) :
    match evalCallArgOpt tys slots opnd paramTy with
    | .error k => k = .undefined ∧ evalCallArg tys slots mem hasMove opnd paramTy = .error .undefined
    | .ok (none, _) => evalCallArg tys slots mem hasMove opnd paramTy = .error .undefined
    | .ok (some v, slots') => evalCallArg tys slots mem hasMove opnd paramTy = .ok (v, slots', mem) := by
  cases opnd with
  | copy place =>
    let ⟨h_pe, argTy, h_ty, h_beq⟩ := h_match
    let ⟨sl, h_sl⟩ := getElem?_some_of_length_eq (SlotsMatchTys.length_eq h_inv).symm h_ty
    have h_sm := SlotsMatchTys.getElem? h_inv h_ty h_sl
    cases sl with
    | indirect _ => cases h_sm
    | partialTuple _ | movedEnumDiscr _ => cases h_sm
    | dead =>
      have h_ib : (hasMove && false) = false := by cases hasMove <;> rfl
      simp [evalCallArgOpt, evalCallArg, evalOperandToSlot, h_pe, h_ty, h_sl, h_ib]
    | immediate optVal =>
      have h_ib : (hasMove && false) = false := by cases hasMove <;> rfl
      simp only [evalCallArgOpt, evalCallArg, evalOperandToSlot, h_pe, h_ty, h_sl,
        Bool.not_true, ite_false_eq, h_ib, h_beq]
      cases optVal <;> rfl
  | move place =>
    let ⟨h_pe, argTy, h_ty, h_beq⟩ := h_match
    let ⟨sl, h_sl⟩ := getElem?_some_of_length_eq (SlotsMatchTys.length_eq h_inv).symm h_ty
    have h_sm := SlotsMatchTys.getElem? h_inv h_ty h_sl
    cases sl with
    | indirect _ => cases h_sm
    | partialTuple _ | movedEnumDiscr _ => cases h_sm
    | dead =>
      simp [evalCallArgOpt, evalCallArg, evalOperandToSlot, h_pe, h_ty, h_sl]
    | immediate optVal =>
      have h_lt := mirGetElem?_lt_of_some h_ty
      rw [← SlotsMatchTys.length_eq h_inv] at h_lt
      let ⟨slots', h_set⟩ := mirSetElem?_some_of_lt slots place.localId (liveUninitSlot argTy) h_lt
      simp only [evalCallArgOpt, evalCallArg, evalOperandToSlot, h_pe, h_ty, h_sl,
        Bool.not_true, ite_false_eq, h_beq, h_set]
      cases optVal <;> rfl
  | constant c =>
    let ⟨h_beq, v, h_lit⟩ := h_match
    simp only [evalCallArgOpt, evalCallArg, evalOperandToSlot, h_beq, Bool.not_true, ite_false_eq, h_lit]

namespace StmtTermStepInternal
theorem evalCallArgsOpt_vs_evalCallArgs (tys : List MirTy)
    (mem : MemoryState) (hasMove : Bool) :
    ∀ (slots : List LocalSlot) (args : List Operand) (paramTys : List MirTy),
      SlotsMatchTys tys slots →
      callArgsMatchBody tys args paramTys = true →
      match evalCallArgsOpt tys slots args paramTys with
      | .error k => k = .undefined ∧ evalCallArgs tys slots mem hasMove args paramTys = .error .undefined
      | .ok (pairs, slots') =>
        match allSomeVals pairs with
        | none => evalCallArgs tys slots mem hasMove args paramTys = .error .undefined
        | some vals => evalCallArgs tys slots mem hasMove args paramTys = .ok (vals, slots', mem)
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h_match => by cases h_match
  | _, _ :: _, [], _, h_match => by cases h_match
  | slots, opnd :: restArgs, paramTy :: restParams, h_inv, h_match => by
    dsimp only [callArgsMatchBody] at h_match
    rw [Bool.and_eq_true] at h_match
    have h_m1 : callArgOpMatch tys paramTy opnd := by
      cases opnd with
      | copy place | move place =>
        dsimp only [callArgOpMatch] at h_match
        dsimp only [callArgOpMatch]
        cases h_pe : place.projection.isEmpty with
        | false => rw [h_pe] at h_match; cases h_match.1
        | true =>
          cases h_ty : MirSemantics.getElem? tys place.localId with
          | none => rw [h_pe, h_ty] at h_match; cases h_match.1
          | some argTy =>
            rw [h_pe, h_ty] at h_match
            exact ⟨rfl, argTy, rfl, h_match.1⟩
      | constant c =>
        dsimp only [callArgOpMatch] at h_match
        dsimp only [callArgOpMatch]
        have h_c1 := h_match.1
        rw [Bool.and_eq_true] at h_c1
        cases h_lit : evalConstLit c.ty c.lit with
        | error _ => rw [h_lit] at h_c1; cases h_c1.2
        | ok v => exact ⟨h_c1.1, v, rfl⟩
    have h1 := evalCallArgOpt_vs_evalCallArg mem hasMove opnd paramTy h_inv h_m1
    dsimp only [evalCallArgsOpt, evalCallArgs]
    cases h_opt1 : evalCallArgOpt tys slots opnd paramTy with
    | error k =>
      rw [h_opt1] at h1
      rw [h1.2]
      exact ⟨h1.1, rfl⟩
    | ok pair1 =>
      cases pair1 with
      | mk optVal slots₁ =>
        rw [h_opt1] at h1
        let ⟨h_inv₁, _⟩ := evalCallArgOpt_preserves_slots_match h_inv h_opt1
        have h_rest := evalCallArgsOpt_vs_evalCallArgs tys mem hasMove slots₁ restArgs restParams h_inv₁ h_match.2
        dsimp only
        cases optVal with
        | none =>
          cases h_opt2 : evalCallArgsOpt tys slots₁ restArgs restParams with
          | error k =>
            rw [h_opt2] at h_rest
            exact ⟨h_rest.1, by rw [h1]⟩
          | ok pair2 =>
            cases pair2 with
            | mk pairs₂ slots₂ =>
              dsimp only
              rw [allSomeVals_cons_none]
              rw [h1]
        | some v =>
          rw [h1]
          dsimp only
          cases h_opt2 : evalCallArgsOpt tys slots₁ restArgs restParams with
          | error k =>
            rw [h_opt2] at h_rest
            rw [h_rest.2]
            exact ⟨h_rest.1, rfl⟩
          | ok pair2 =>
            cases pair2 with
            | mk pairs₂ slots₂ =>
              rw [h_opt2] at h_rest
              dsimp only at h_rest
              dsimp only
              rw [allSomeVals_cons_some]
              cases h_as : allSomeVals pairs₂ with
              | none =>
                rw [h_as] at h_rest
                dsimp only at h_rest
                rw [h_rest]
                rfl
              | some vs =>
                rw [h_as] at h_rest
                dsimp only at h_rest
                rw [h_rest]
                rfl
end StmtTermStepInternal

private theorem evalCallArgsOpt_length (tys : List MirTy) :
    ∀ (slots slots' : List LocalSlot) (args : List Operand) (paramTys : List MirTy)
      (pairs : List (MirTy × Option Val)),
      evalCallArgsOpt tys slots args paramTys = .ok (pairs, slots') →
      pairs.length = args.length
  | _, _, [], [], _, h => by cases h; rfl
  | _, _, [], _ :: _, _, h => by cases h
  | _, _, _ :: _, [], _, h => by cases h
  | slots, slots', op :: restArgs, pTy :: restParams, pairs, h => by
    dsimp only [evalCallArgsOpt] at h
    cases h1 : evalCallArgOpt tys slots op pTy with
    | error _ => rw [h1] at h; cases h
    | ok p1 =>
      cases p1 with
      | mk ov s1 =>
        rw [h1] at h; dsimp only at h
        cases h2 : evalCallArgsOpt tys s1 restArgs restParams with
        | error _ => rw [h2] at h; cases h
        | ok p2 =>
          cases p2 with
          | mk pairs₂ s2 =>
            rw [h2] at h; dsimp only at h
            injection h with ht; injection ht with hp _
            cases hp
            exact congrArg Nat.succ (evalCallArgsOpt_length tys s1 s2 restArgs restParams pairs₂ h2)

private theorem evalCallArgOpt_dst_preserved {tys : List MirTy} {slots slots' : List LocalSlot}
    {opnd : Operand} {paramTy : MirTy} {optVal : Option Val} {dstId : LocalId}
    (h_nmove : ∀ p, opnd = .move p → p.localId ≠ dstId)
    (h_ok : evalCallArgOpt tys slots opnd paramTy = .ok (optVal, slots')) :
    MirSemantics.getElem? slots' dstId = MirSemantics.getElem? slots dstId := by
  cases opnd with
  | copy place =>
    dsimp only [evalCallArgOpt] at h_ok
    cases h_pe : place.projection.isEmpty <;> rw [h_pe] at h_ok
    · cases h_ok
    · cases h_ty : MirSemantics.getElem? tys place.localId with
      | none => rw [h_ty] at h_ok; cases h_ok
      | some ty =>
        rw [h_ty] at h_ok
        cases h_sl : MirSemantics.getElem? slots place.localId with
        | none => rw [h_sl] at h_ok; cases h_ok
        | some sl =>
          rw [h_sl] at h_ok
          cases sl with
          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ => cases h_ok
          | immediate ov =>
            dsimp only at h_ok
            cases h_beq : ty.beq paramTy <;> rw [h_beq] at h_ok
            · cases h_ok
            · injection h_ok with h_t; injection h_t with _ h_s; cases h_s; rfl
  | constant c =>
    dsimp only [evalCallArgOpt] at h_ok
    cases h_beq : c.ty.beq paramTy <;> rw [h_beq] at h_ok
    · cases h_ok
    · cases h_lit : evalConstLit c.ty c.lit <;> rw [h_lit] at h_ok
      · cases h_ok
      · dsimp only at h_ok; injection h_ok with h_t; injection h_t with _ h_s; cases h_s; rfl
  | move place =>
    have h_ne : place.localId ≠ dstId := h_nmove place rfl
    dsimp only [evalCallArgOpt] at h_ok
    cases h_pe : place.projection.isEmpty <;> rw [h_pe] at h_ok
    · cases h_ok
    · cases h_ty : MirSemantics.getElem? tys place.localId with
      | none => rw [h_ty] at h_ok; cases h_ok
      | some ty =>
        rw [h_ty] at h_ok
        cases h_sl : MirSemantics.getElem? slots place.localId with
        | none => rw [h_sl] at h_ok; cases h_ok
        | some sl =>
          rw [h_sl] at h_ok
          cases sl with
          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ => cases h_ok
          | immediate ov =>
            dsimp only at h_ok
            cases h_beq : ty.beq paramTy <;> rw [h_beq] at h_ok
            · cases h_ok
            · cases h_set : MirSemantics.setElem? slots place.localId (liveUninitSlot ty) <;> rw [h_set] at h_ok
              · cases h_ok
              · dsimp only at h_ok
                injection h_ok with h_t; injection h_t with _ h_s; cases h_s
                exact mirGetElem?_mirSetElem?_ne h_set h_ne.symm

namespace StmtTermStepInternal
theorem evalCallArgsOpt_dst_preserved (tys : List MirTy) (dstId : LocalId) :
    ∀ (slots slots' : List LocalSlot) (args : List Operand) (paramTys : List MirTy)
      (pairs : List (MirTy × Option Val)),
      (∀ p, p ∈ MirSemantics.movePlaceList args → p.localId ≠ dstId) →
      evalCallArgsOpt tys slots args paramTys = .ok (pairs, slots') →
      MirSemantics.getElem? slots' dstId = MirSemantics.getElem? slots dstId
  | slots, _, [], [], _, _, h_ok => by cases h_ok; rfl
  | _, _, [], _ :: _, _, _, h_ok => by cases h_ok
  | _, _, _ :: _, [], _, _, h_ok => by cases h_ok
  | slots, slots', op :: restArgs, pTy :: restParams, pairs, h_disj, h_ok => by
    dsimp only [evalCallArgsOpt] at h_ok
    cases h_1 : evalCallArgOpt tys slots op pTy with
    | error _ => rw [h_1] at h_ok; cases h_ok
    | ok pair1 =>
      cases pair1 with
      | mk ov slots₁ =>
        rw [h_1] at h_ok
        dsimp only at h_ok
        cases h_2 : evalCallArgsOpt tys slots₁ restArgs restParams with
        | error _ => rw [h_2] at h_ok; cases h_ok
        | ok pair2 =>
          cases pair2 with
          | mk pairs₂ slots₂ =>
            rw [h_2] at h_ok
            dsimp only at h_ok
            injection h_ok with h_t; injection h_t with _ h_s; cases h_s
            have h_n1 : ∀ p, op = .move p → p.localId ≠ dstId := by
              intro p hp
              apply h_disj
              cases hp
              dsimp only [MirSemantics.movePlaceList]
              exact List.mem_cons_self
            have h_n2 : ∀ p, p ∈ MirSemantics.movePlaceList restArgs → p.localId ≠ dstId := by
              intro p hp
              apply h_disj
              cases op <;> simp only [MirSemantics.movePlaceList] <;>
                first | exact hp | exact List.mem_cons_of_mem _ hp
            have h_p1 := evalCallArgOpt_dst_preserved h_n1 h_1
            have h_p2 := evalCallArgsOpt_dst_preserved tys dstId slots₁ slots' restArgs restParams pairs₂ h_n2 h_2
            exact h_p2.trans h_p1
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem refPlacesDisjointAux_not_mem_end :
    ∀ (places : List RefPlace) (seen : List LocalId) (dst : RefPlace),
      refPlacesDisjointAux seen (places ++ [dst]) = true →
      ∀ p, p ∈ places → p.localId ≠ dst.localId
  | [], _, _, _, _, hp => by cases hp
  | p :: rest, seen, dst, h_disj, q, hq => by
    rw [List.cons_append] at h_disj
    dsimp only [refPlacesDisjointAux] at h_disj
    cases h_pe : p.projection.isEmpty with
    | false => rw [h_pe] at h_disj; cases h_disj
    | true =>
      rw [h_pe, Bool.not_true, Bool.false_or] at h_disj
      cases h_c : refNatListContains p.localId seen with
      | true => rw [h_c] at h_disj; cases h_disj
      | false =>
        rw [h_c, ite_false_eq] at h_disj
        simp only [List.mem_cons] at hq
        cases hq with
        | inl hqp =>
          cases hqp
          intro h_eq
          have h_fail : ∀ (xs : List RefPlace) (s : List LocalId),
              refNatListContains dst.localId s = true →
              refPlacesDisjointAux s (xs ++ [dst]) = false := by
            intro xs
            induction xs with
            | nil =>
              intro s hs
              rw [List.nil_append]
              dsimp only [refPlacesDisjointAux]
              rw [hs, Bool.or_true, ite_true_eq]
            | cons r rs ih =>
              intro s hs
              rw [List.cons_append]
              dsimp only [refPlacesDisjointAux]
              cases h_bad : (!r.projection.isEmpty || refNatListContains r.localId s) with
              | true => rw [ite_true_eq]
              | false =>
                rw [ite_false_eq]
                apply ih
                dsimp only [refNatListContains]
                rw [hs, Bool.or_true]
          have h_in : refNatListContains dst.localId (p.localId :: seen) = true := by
            dsimp only [refNatListContains]; rw [h_eq, Nat.beq_refl]; rfl
          rw [h_fail rest (p.localId :: seen) h_in] at h_disj
          cases h_disj
        | inr hqr => exact refPlacesDisjointAux_not_mem_end rest (p.localId :: seen) dst h_disj q hqr
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem movePlaceList_decode_eq (types : List MirTy) :
    ∀ (rargs : List RefOperand) (args : List Operand),
      mapOption (decodeOperand types) rargs = some args →
      ∀ p, p ∈ MirSemantics.movePlaceList args →
        ∃ rp, rp ∈ refMovePlaceList rargs ∧ p.localId = rp.localId
  | [], [], _, _, hp => by cases hp
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by
    dsimp only [mapOption, optMap2] at h
    cases h1 : decodeOperand types _ <;> cases h2 : mapOption (decodeOperand types) _ <;>
      rw [h1, h2] at h <;> cases h
  | ro :: rrest, op :: rest, h_dec, p, hp => by
    dsimp only [mapOption, optMap2] at h_dec
    cases h1 : decodeOperand types ro with
    | none => rw [h1] at h_dec; cases h_dec
    | some op' =>
      cases h2 : mapOption (decodeOperand types) rrest with
      | none => rw [h1, h2] at h_dec; cases h_dec
      | some rest' =>
        rw [h1, h2] at h_dec
        injection h_dec with h_eq; injection h_eq with ho hr
        cases ho; cases hr
        cases ro with
        | copy rp =>
          dsimp only [decodeOperand, optMap] at h1
          cases h_p : decodePlace types rp <;> rw [h_p] at h1
          · cases h1
          · injection h1 with h_o; cases h_o
            dsimp only [MirSemantics.movePlaceList] at hp
            dsimp only [refMovePlaceList]
            exact movePlaceList_decode_eq types rrest rest h2 p hp
        | constant rc =>
          dsimp only [decodeOperand, optMap] at h1
          cases h_t : MirSemantics.getElem? types rc.ty <;> rw [h_t] at h1
          · cases h1
          · injection h1 with h_o; cases h_o
            dsimp only [MirSemantics.movePlaceList] at hp
            dsimp only [refMovePlaceList]
            exact movePlaceList_decode_eq types rrest rest h2 p hp
        | move rp =>
          dsimp only [decodeOperand, optMap] at h1
          cases h_p : decodePlace types rp <;> rw [h_p] at h1
          · cases h1
          · injection h1 with h_o; cases h_o
            dsimp only [MirSemantics.movePlaceList] at hp
            dsimp only [refMovePlaceList]
            cases hp with
            | head => exact ⟨rp, List.mem_cons_self, (decodePlace_inv h_p).1.symm⟩
            | tail _ h_mem =>
              let ⟨rp', h_m', h_id⟩ := movePlaceList_decode_eq types rrest rest h2 p h_mem
              exact ⟨rp', List.mem_cons_of_mem _ h_m', h_id⟩
end StmtTermStepInternal

private theorem callHooks_evalOperand_eq (rp : RefProg) (c : Choice)
    (op : Miri.MIR.Operand) (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).evalOperand c op st =
      match Miri.Interpreter.OperandMachine.evalOperand
          (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)) c op none st with
      | .error e s' => .error e s'
      | .ok v s' => .ok v { s' with machine := { s'.machine with pendingMoveDeinit := false } } := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  dsimp only [Miri.Interpreter.ExecutionCalls.make, bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  cases Miri.Interpreter.OperandMachine.evalOperand
      (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)) c op none st with
  | error _ _ => rfl
  | ok _ s' =>
    cases s' with
    | mk stk mach =>
      cases mach
      have h_de : (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).deinitMovedPlace = true := rfl
      dsimp only
      rw [h_de, ite_true_eq]
      dsimp only [EStateM.bind, EStateM.modifyGet, EStateM.pure]

private theorem callHooks_evalPlace_eq (rp : RefProg) (c : Choice) (pl : Miri.MIR.Place) (skip : Bool)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).evalPlace c pl skip st =
      match Miri.Interpreter.PlaceDynamic.evalPlace
          (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)) c pl skip st with
      | .ok r s' => .ok r.stackView s'
      | .error e s' => .error e s' := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  dsimp only [Miri.Interpreter.ExecutionCalls.make, bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure]
  cases Miri.Interpreter.PlaceDynamic.evalPlace
    (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)) c pl skip st <;> rfl

namespace StmtTermStepInternal
theorem callHooks_evalPlace_local_ok (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (skip : Bool) (ty : MirTy) (slot : LocalSlot)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some slot) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).evalPlace c
      { localId := id, projection := Array.empty } skip
      (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm) =
      .ok (⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types ty⟩ : Miri.Interpreter.RuntimePlace Miri.Memory.Provenance).stackView
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots (cacheTouch cache id) mem ctrl cm) := by
  rw [callHooks_evalPlace_eq]
  change (match Miri.Interpreter.PlaceDynamic.evalPlace
      (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)) c
      ⟨id, Array.empty⟩ skip
      (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm) with
    | EStateM.Result.ok r s' => EStateM.Result.ok r.stackView s'
    | EStateM.Result.error e s' => EStateM.Result.error e s') = _
  rw [placeDynamic_evalPlace_local_ok rp c ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    id skip ty slot h_locs h_c_len h_ty h_sl]
end StmtTermStepInternal

private theorem callHooks_functionSignature_eq (rp : RefProg) (c : Choice)
    (layout : Miri.Interpreter.LocalLayout) (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).functionSignature c layout st =
      if Nat.blt layout.ty (fnTyBase rp.types) = true then
        .error (.unsupported "invalid callee TyId") st
      else
        match refResolveCalleeBody rp (layout.ty - fnTyBase rp.types) with
        | none => .error (.unsupported "missing callee signature") st
        | some (rbody, _) => .ok (rbody.argumentCount, ()) st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  rfl

private theorem callHooks_functionKind_eq (rp : RefProg)
    (tyId : Miri.MIR.TyId) (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).functionKind tyId st =
      if Nat.blt tyId (fnTyBase rp.types) = true then
        .error (.unsupported "invalid callee TyId") st
      else .ok (.FnDef (tyId - fnTyBase rp.types) Array.empty) st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  rfl

private theorem callHooks_resolve_eq (rp : RefProg) (c : Choice)
    (defId : Miri.MIR.DefId) (gargs : Array Miri.MIR.GenericArg)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).resolve c defId gargs st =
      .ok defId st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  rfl

namespace StmtTermStepInternal
theorem callHooks_instanceKind_eq (rp : RefProg)
    (fnInst : Miri.Interpreter.CallInstance)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).instanceKind fnInst st =
      .ok (.Item fnInst) st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  rfl

theorem callHooks_fnAbiOfInstance_eq (rp : RefProg) (c : Choice)
    (fnInst : Miri.Interpreter.CallInstance) (extra : Array Miri.MIR.TyId)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).fnAbiOfInstance c fnInst extra st =
      if (!extra.isEmpty) = true then
        .error (.unsupported "variadic calls unsupported") st
      else
        match refResolveCalleeBody rp fnInst with
        | none => .error (.unsupported "missing callee ABI") st
        | some (rbody, localTys) =>
          match refFnAbiOfBody rp.types rbody localTys with
          | .ok abi => .ok abi st
          | .error e => .error e st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem callHooks_requiresCallerLocation_eq (rp : RefProg)
    (fnInst : Miri.Interpreter.CallInstance)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).requiresCallerLocation fnInst st =
      .ok false st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks]
  rw [withValidation_refExecCfg_idem]
  rfl
end StmtTermStepInternal

private theorem evalFnCallArgument_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (rop : RefOperand) (op : Operand) (paramTy : MirTy)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_dec : decodeOperand rp.types rop = some op)
    (h_match : callArgOpMatch bodyLocals paramTy op) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    match evalCallArgOpt bodyLocals slots op paramTy with
    | .error k =>
      k = .undefined ∧
      ∃ err st',
        Miri.Interpreter.Call.evalFnCallArgument calls c (toMiriOperand rp.types rop) true st = .error err st' ∧
        stepErrorFaultKind err = some .undefined
    | .ok (optVal, slots') =>
      Miri.Interpreter.Call.evalFnCallArgument calls c (toMiriOperand rp.types rop) true st =
        .ok (.Copy ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩)
          (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots'
            (operandCacheTouch cache op) mem ctrl cm) := by
  intro st calls
  dsimp only [st]
  cases rop with
  | copy rplace =>
    dsimp only [decodeOperand, optMap] at h_dec
    cases h_pdec : decodePlace rp.types rplace with
    | none => rw [h_pdec] at h_dec; cases h_dec
    | some place =>
      rw [h_pdec] at h_dec
      injection h_dec with hop_eq; cases hop_eq
      let ⟨h_pe, argTy, h_ty, h_beq⟩ := h_match
      have h_eq_ty : argTy = paramTy := MirTy.eq_of_beq h_beq
      cases h_eq_ty
      have h_ev := operandMachine_evalOperand_eq rp c ctx rbody blockIdx stmtIdx bodyLocals slots cache
        entryMemory mem ctrl cm (.copy rplace) (.copy place) (fun _ => true) none
        h_locs h_c_len
        h_inv (by dsimp only [decodeOperand, optMap]; rw [h_pdec]) (fun _ _ => True.intro)
      dsimp only [evalOperandToSlot] at h_ev
      rw [h_ty] at h_ev
      cases h_sl : MirSemantics.getElem? slots place.localId with
      | none =>
        let ⟨_, h_some⟩ := getElem?_some_of_length_eq (SlotsMatchTys.length_eq h_inv).symm h_ty
        rw [h_some] at h_sl; cases h_sl
      | some sl =>
        have h_sm := SlotsMatchTys.getElem? h_inv h_ty h_sl
        dsimp only [evalCallArgOpt]
        rw [h_pe, h_ty, h_sl]
        have h_rp_inv := decodePlace_inv h_pdec
        have h_rpe : rplace.projection.isEmpty = true := h_rp_inv.2.trans h_pe
        have h_rid : rplace.localId = place.localId := h_rp_inv.1
        have h_miri_pl : toMiriPlace rplace = { localId := place.localId, projection := Array.empty } := by
          dsimp only [toMiriPlace]; rw [h_rpe, h_rid]; rfl
        cases sl with
        | indirect _ => cases h_sm
        | partialTuple _ | movedEnumDiscr _ => cases h_sm
        | dead =>
          rw [h_sl] at h_ev
          let ⟨err, st', h_err, h_fk⟩ := h_ev
          refine ⟨rfl, err, st', ?_, h_fk⟩
          dsimp only [calls, Miri.Interpreter.Call.evalFnCallArgument, toMiriOperand,
            bind, Bind.bind, pure, Pure.pure]
          rw [h_miri_pl]
          have h_err' :
              (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).evalOperand c
                (Miri.MIR.Operand.Copy { localId := place.localId, projection := Array.empty }) st =
                .error err st' := by
            rw [callHooks_evalOperand_eq]; dsimp only [toMiriOperand] at h_err; rw [h_miri_pl] at h_err; rw [h_err]
          rw [eStateM_bind_err h_err']
        | immediate optVal =>
          rw [h_sl, h_pe] at h_ev
          dsimp only at h_ev
          dsimp only
          rw [Bool.not_true, ite_false_eq, h_beq, Bool.not_true, ite_false_eq]
          dsimp only [calls, Miri.Interpreter.Call.evalFnCallArgument, toMiriOperand,
            bind, Bind.bind, pure, Pure.pure]
          rw [h_miri_pl]
          have h_ev' :
              (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).evalOperand c
                (Miri.MIR.Operand.Copy { localId := place.localId, projection := Array.empty }) st =
                .ok ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩
                  (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
                    (cacheTouch cache place.localId) mem ctrl cm) := by
            rw [callHooks_evalOperand_eq]; dsimp only [toMiriOperand] at h_ev; rw [h_miri_pl] at h_ev; rw [h_ev]; rfl
          rw [eStateM_bind_ok h_ev']
          rfl
  | constant rc =>
    dsimp only [decodeOperand, optMap] at h_dec
    cases h_t : MirSemantics.getElem? rp.types rc.ty with
    | none => rw [h_t] at h_dec; cases h_dec
    | some cTy =>
      rw [h_t] at h_dec
      injection h_dec with hop_eq; cases hop_eq
      let ⟨h_beq, v, h_lit⟩ := h_match
      have h_eq_ty : cTy = paramTy := MirTy.eq_of_beq h_beq
      cases h_eq_ty
      have h_ev := operandMachine_evalOperand_eq rp c ctx rbody blockIdx stmtIdx bodyLocals slots cache
        entryMemory mem ctrl cm (.constant rc) (.constant { ty := paramTy, lit := rc.lit })
        (fun _ => true) none h_locs h_c_len
        h_inv
        (by dsimp only [decodeOperand, optMap]; rw [h_t]) True.intro
      dsimp only [evalOperandToSlot] at h_ev
      rw [h_lit] at h_ev
      dsimp only [evalCallArgOpt]
      rw [h_beq, Bool.not_true, ite_false_eq, h_lit]
      dsimp only [calls, Miri.Interpreter.Call.evalFnCallArgument, toMiriOperand,
        bind, Bind.bind, pure, Pure.pure]
      have h_ev' :
          (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).evalOperand c
            (toMiriOperand rp.types (.constant rc)) st =
            .ok ⟨.immediate (optValToMiriImm paramTy v), refLocalLayoutForTy rp.types paramTy⟩ st := by
        rw [callHooks_evalOperand_eq]; rw [h_ev]; rfl
      dsimp only [toMiriOperand] at h_ev'
      rw [eStateM_bind_ok h_ev']
      rfl
  | move rplace =>
    dsimp only [decodeOperand, optMap] at h_dec
    cases h_pdec : decodePlace rp.types rplace with
    | none => rw [h_pdec] at h_dec; cases h_dec
    | some place =>
      rw [h_pdec] at h_dec
      injection h_dec with hop_eq; cases hop_eq
      let ⟨h_pe, argTy, h_ty, h_beq⟩ := h_match
      have h_eq_ty : argTy = paramTy := MirTy.eq_of_beq h_beq
      cases h_eq_ty
      have h_rp_inv := decodePlace_inv h_pdec
      have h_rpe : rplace.projection.isEmpty = true := h_rp_inv.2.trans h_pe
      have h_rid : rplace.localId = place.localId := h_rp_inv.1
      have h_miri_pl : toMiriPlace rplace = { localId := place.localId, projection := Array.empty } := by
        dsimp only [toMiriPlace]; rw [h_rpe, h_rid]; rfl
      have h_miri_pe : (toMiriPlace rplace).projection.isEmpty = true := by rw [h_miri_pl]; rfl
      cases h_sl : MirSemantics.getElem? slots place.localId with
      | none =>
        let ⟨_, h_some⟩ := getElem?_some_of_length_eq (SlotsMatchTys.length_eq h_inv).symm h_ty
        rw [h_some] at h_sl; cases h_sl
      | some sl =>
        have h_sm := SlotsMatchTys.getElem? h_inv h_ty h_sl
        have h_ep_call := callHooks_evalPlace_local_ok rp c ctx rbody blockIdx stmtIdx
          bodyLocals slots cache mem ctrl cm place.localId true paramTy sl h_locs h_c_len h_ty h_sl
        dsimp only [evalCallArgOpt]
        rw [h_pe, h_ty, h_sl]
        cases sl with
        | indirect _ => cases h_sm
        | partialTuple _ | movedEnumDiscr _ => cases h_sm
        | dead =>
          have h_c1 : (cacheTouch cache place.localId).length = bodyLocals.length := by
            rw [cacheTouch_length, h_c_len]
          let ⟨st', h_pto⟩ := placeToOp_local_dead rp c ctx rbody blockIdx stmtIdx
            bodyLocals slots (cacheTouch cache place.localId) mem ctrl cm place.localId paramTy
            h_locs h_c1 h_ty h_sl
          refine ⟨rfl, .stack (.localExpectedLive place.localId), st', ?_, rfl⟩
          dsimp only [calls, Miri.Interpreter.Call.evalFnCallArgument, toMiriOperand,
            bind, Bind.bind, pure, Pure.pure]
          rw [h_miri_pl]
          rw [eStateM_bind_ok h_ep_call]
          dsimp only [Miri.Interpreter.RuntimePlace.stackView]
          have h_de : (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).deinitMovedPlace = true := rfl
          rw [h_de, show (!(Array.empty : Array Miri.MIR.ProjectionElem).isEmpty) = false from rfl]
          rw [ite_true_eq, Bool.true_and, ite_false_eq]
          rw [eStateM_bind_err h_pto]
        | immediate optVal =>
          dsimp only
          rw [Bool.not_true, ite_false_eq, h_beq, Bool.not_true, ite_false_eq]
          have h_lt := mirGetElem?_lt_of_some h_ty
          rw [← SlotsMatchTys.length_eq h_inv] at h_lt
          cases h_set : MirSemantics.setElem? slots place.localId (liveUninitSlot paramTy) with
          | none =>
            let ⟨_, h_some⟩ := mirSetElem?_some_of_lt slots place.localId (liveUninitSlot paramTy) h_lt
            rw [h_some] at h_set; cases h_set
          | some slots' =>
            dsimp only
            have h_c1 : (cacheTouch cache place.localId).length = bodyLocals.length := by
              rw [cacheTouch_length, h_c_len]
            have h_pto := placeToOp_local_live rp c ctx rbody blockIdx stmtIdx
              bodyLocals slots (cacheTouch cache place.localId) mem ctrl cm place.localId paramTy optVal
              h_locs h_c1 h_ty h_sl
            rw [cacheTouch_idem] at h_pto
            let ⟨b₁, h_c₁⟩ := getElem?_some_of_length_eq h_c1.symm h_ty
            have h_cf1 := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
              bodyLocals slots (cacheTouch cache place.localId) mem ctrl cm
            have h_rep := mkGenSimFrame_replaceLocalValue_some rp ctx rbody blockIdx stmtIdx
              bodyLocals slots slots' (cacheTouch cache place.localId) place.localId paramTy
              (.immediate optVal) (liveUninitSlot paramTy) b₁ h_ty h_sl h_c₁ h_set
            have h_deinit_eq :
                (if (refLocalLayoutForTy rp.types paramTy).layout.isZst = true then
                    Miri.Interpreter.Operand.immediate (optValToMiriImm paramTy optVal)
                  else Miri.Interpreter.Operand.immediate .uninit) =
                  Miri.Interpreter.Operand.immediate .uninit :=
              refLayoutDataForTy_isZst_move_deinit paramTy optVal h_sm
            dsimp only [calls, Miri.Interpreter.Call.evalFnCallArgument, toMiriOperand,
              bind, Bind.bind, pure, Pure.pure]
            rw [h_miri_pl]
            rw [eStateM_bind_ok h_ep_call]
            dsimp only [Miri.Interpreter.RuntimePlace.stackView]
            have h_de : (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).deinitMovedPlace = true := rfl
            rw [h_de, show (!(Array.empty : Array Miri.MIR.ProjectionElem).isEmpty) = false from rfl]
            rw [ite_true_eq, Bool.true_and, ite_false_eq]
            rw [eStateM_bind_ok h_pto]
            dsimp only
            rw [ite_true_eq, h_deinit_eq, ← slotToMiriLocalValue_liveUninit paramTy]
            have h_gf : (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).getFrame =
                Miri.Interpreter.MachineHooks.currentFrame := rfl
            have h_sf : (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).setFrame =
                Miri.Interpreter.MachineHooks.setCurrentFrame := rfl
            rw [h_gf, h_sf, eStateM_bind_ok h_cf1]
            rw [h_rep]
            dsimp only
            rw [eStateM_bind_ok (setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
              bodyLocals slots slots' (cacheTouch cache place.localId)
              (cacheTouch cache place.localId) mem ctrl cm)]
            rfl

namespace StmtTermStepInternal
theorem deallocateTempArgs_empty
    {P S C E Other Extern FnABI ArgABI : Type}
    (calls : Miri.Interpreter.CallHooks P S C E Other Extern FnABI ArgABI) (c : C) (s : S) :
    Miri.Interpreter.Call.deallocateTempArgs calls c (List.toArray []) s = .ok () s := rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
noncomputable def miriCleanupMirror
    {P S C E Other Extern FnABI ArgABI A : Type}
    (calls : Miri.Interpreter.CallHooks P S C E Other Extern FnABI ArgABI) (c : C)
    (tempAllocs : Array (Miri.Memory.Pointer (Option P)))
    (action : Miri.Interpreter.CallM S A) : Miri.Interpreter.CallM S A := fun s =>
  match action s with
  | .ok val s' => .ok val s'
  | .error err s' =>
    match Miri.Interpreter.Call.deallocateTempArgs calls c tempAllocs s' with
    | .ok () s'' => .error err s''
    | .error _ s'' => .error err s''
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem miriCleanupMirror_empty
    {P S C E Other Extern FnABI ArgABI A : Type}
    (calls : Miri.Interpreter.CallHooks P S C E Other Extern FnABI ArgABI) (c : C)
    (action : Miri.Interpreter.CallM S A) (s : S) :
    miriCleanupMirror calls c (List.toArray []) action s = action s := by
  dsimp only [miriCleanupMirror]
  cases action s with
  | ok _ _ => rfl
  | error _ _ => dsimp only; rw [deallocateTempArgs_empty]
end StmtTermStepInternal

private theorem miriCleanupMirror_empty_fn
    {P S C E Other Extern FnABI ArgABI A : Type}
    (calls : Miri.Interpreter.CallHooks P S C E Other Extern FnABI ArgABI) (c : C)
    (action : Miri.Interpreter.CallM S A) :
    miriCleanupMirror calls c (List.toArray []) action = action :=
  funext (miriCleanupMirror_empty calls c action)

namespace StmtTermStepInternal
def miriRequireMirror {S : Type} (condition : Bool) (message : String) :
    Miri.Interpreter.CallM S Unit :=
  if condition then pure () else throw (.invalidProgram message)
end StmtTermStepInternal

private noncomputable def evalCalleeAndArgsLoop
    (calls : Miri.Interpreter.CallHooks Miri.Memory.Provenance
      (Miri.Interpreter.MachineHooks.State Unit RefUser) Choice
      Miri.Interpreter.MachineHooks.FrameExtra Unit Unit
      (Miri.ABI.FnAbi Miri.MIR.TyId) (Miri.ABI.ArgAbi Miri.MIR.TyId))
    (c : Choice) (disjoint hasMove : Bool)
    (args : List Miri.MIR.SpannedOperand)
    (acc : Array (Miri.Interpreter.FnArg Miri.Memory.Provenance)) :
    Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser)
      (Array (Miri.Memory.Pointer (Option Miri.Memory.Provenance)) ×
        Array (Miri.Interpreter.FnArg Miri.Memory.Provenance)) :=
  forIn args ((List.toArray [] : Array (Miri.Memory.Pointer (Option Miri.Memory.Provenance))), acc)
    (fun arg __s =>
      EStateM.bind
        (miriCleanupMirror calls c __s.fst
          (Miri.Interpreter.Call.evalFnCallArgument calls c arg.operand disjoint))
        fun fnArg =>
        match fnArg with
        | .InPlace _ (some { op := .indirect tmpMplace, layout := _ }) =>
          pure (ForInStep.yield (__s.fst.push tmpMplace.ptr, __s.snd.push fnArg))
        | .InPlace _ _ =>
          pure (ForInStep.yield (__s.fst, __s.snd.push fnArg))
        | .Copy op =>
          if hasMove = true then
            match op.op with
            | .immediate _ =>
              pure (ForInStep.yield (__s.fst, __s.snd.push fnArg))
            | .indirect _ =>
              if (!op.layout.layout.isSized) = true then
                EStateM.bind
                  (miriCleanupMirror calls c __s.fst
                    (throw (Miri.Interpreter.StepError.unsupported
                      "unsized indirect copy argument materialization unsupported") :
                      Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit))
                  fun _ =>
                EStateM.bind (miriCleanupMirror calls c __s.fst (calls.allocateStack c op.layout)) fun tmpCopy =>
                EStateM.bind
                  (miriCleanupMirror calls c (__s.fst.push tmpCopy.mplace.ptr) (calls.copyToMemory c op tmpCopy))
                  fun _ =>
                pure (ForInStep.yield (__s.fst.push tmpCopy.mplace.ptr,
                  __s.snd.push (.Copy ⟨.indirect tmpCopy.mplace, tmpCopy.layout⟩)))
              else
                EStateM.bind (miriCleanupMirror calls c __s.fst (calls.allocateStack c op.layout)) fun tmpCopy =>
                EStateM.bind
                  (miriCleanupMirror calls c (__s.fst.push tmpCopy.mplace.ptr) (calls.copyToMemory c op tmpCopy))
                  fun _ =>
                pure (ForInStep.yield (__s.fst.push tmpCopy.mplace.ptr,
                  __s.snd.push (.Copy ⟨.indirect tmpCopy.mplace, tmpCopy.layout⟩)))
          else
            pure (ForInStep.yield (__s.fst, __s.snd.push fnArg)))

namespace StmtTermStepInternal
theorem list_drop_eq_getElem?_cons {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases h
  | cons a rest ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      rw [List.drop_succ_cons]
      exact ih h
end StmtTermStepInternal

private theorem evalCalleeAndArgs_loop_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (hasMove : Bool)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals) :
    ∀ (rargs : List RefOperand) (opnds : List Operand)
      (paramTys : List MirTy) (slots : List LocalSlot) (cache : List Bool)
      (acc : Array (Miri.Interpreter.FnArg Miri.Memory.Provenance)),
      mapOption (decodeOperand rp.types) rargs = some opnds →
      callArgsMatchBody bodyLocals opnds paramTys = true →
      SlotsMatchTys bodyLocals slots →
      cache.length = bodyLocals.length →
      let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
      let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
      let loop := evalCalleeAndArgsLoop calls c true hasMove (rargs.map (toMiriSpannedOperand rp.types)) acc st
      match evalCallArgsOpt bodyLocals slots opnds paramTys with
      | .error k =>
        k = .undefined ∧ ∃ err st', loop = .error err st' ∧ stepErrorFaultKind err = some .undefined
      | .ok (pairs, slots') =>
        ∃ cache',
          cache' = opnds.foldl operandCacheTouch cache ∧
          cache'.length = bodyLocals.length ∧
          (∀ k, MirSemantics.getElem? cache k = some true → MirSemantics.getElem? cache' k = some true) ∧
          SlotsMatchTys bodyLocals slots' ∧
          loop =
            .ok (List.toArray [], ⟨acc.toList ++ pairs.map (fun (ty, ov) =>
                Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩)
              (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache' mem ctrl cm)
  | [], opnds, paramTys, slots, cache, acc, h_dec, h_match, h_inv, h_c_len => by
    cases h_dec
    cases paramTys with
    | cons _ _ => cases h_match
    | nil =>
      refine ⟨cache, rfl, h_c_len, fun _ h => h, h_inv, ?_⟩
      dsimp only [evalCalleeAndArgsLoop, List.map, evalCallArgsOpt]
      rw [List.forIn_nil (m := Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser))]
      simp [pure, Pure.pure, EStateM.pure]
  | ro :: restRargs, opnds, paramTys, slots, cache, acc, h_dec, h_match, h_inv, h_c_len => by
    dsimp only [mapOption, optMap2] at h_dec
    cases h_d1 : decodeOperand rp.types ro with
    | none => rw [h_d1] at h_dec; cases h_dec
    | some op =>
      cases h_d2 : mapOption (decodeOperand rp.types) restRargs with
      | none => rw [h_d1, h_d2] at h_dec; cases h_dec
      | some restOpnds =>
        rw [h_d1, h_d2] at h_dec
        injection h_dec with h_opnds
        cases h_opnds
        cases paramTys with
        | nil => cases h_match
        | cons paramTy restParams =>
          dsimp only [callArgsMatchBody] at h_match
          rw [Bool.and_eq_true] at h_match
          have h_m1 : callArgOpMatch bodyLocals paramTy op := by
            cases op with
            | copy place | move place =>
              dsimp only [callArgOpMatch] at h_match
              dsimp only [callArgOpMatch]
              cases h_pe : place.projection.isEmpty with
              | false => rw [h_pe] at h_match; cases h_match.1
              | true =>
                cases h_ty : MirSemantics.getElem? bodyLocals place.localId with
                | none => rw [h_pe, h_ty] at h_match; cases h_match.1
                | some argTy => rw [h_pe, h_ty] at h_match; exact ⟨rfl, argTy, rfl, h_match.1⟩
            | constant c =>
              dsimp only [callArgOpMatch] at h_match
              dsimp only [callArgOpMatch]
              have h_c1 := h_match.1
              rw [Bool.and_eq_true] at h_c1
              cases h_lit : evalConstLit c.ty c.lit with
              | error _ => rw [h_lit] at h_c1; cases h_c1.2
              | ok v => exact ⟨h_c1.1, v, rfl⟩
          have h_arg := evalFnCallArgument_ref_eq rp c ctx rbody blockIdx stmtIdx
            bodyLocals slots cache mem ctrl cm ro op paramTy h_locs h_c_len h_inv h_d1 h_m1
          dsimp only [evalCalleeAndArgsLoop, List.map]
          rw [List.forIn_cons]
          dsimp only [evalCallArgsOpt, bind, Bind.bind, toMiriSpannedOperand]
          rw [miriCleanupMirror_empty_fn, eStateM_bind_assoc]
          cases h_opt1 : evalCallArgOpt bodyLocals slots op paramTy with
          | error k =>
            rw [h_opt1] at h_arg
            let ⟨hk, err, st', h_err, h_fk⟩ := h_arg
            rw [eStateM_bind_err h_err]
            exact ⟨hk, err, st', rfl, h_fk⟩
          | ok pair1 =>
            cases pair1 with
            | mk optVal slots₁ =>
              rw [h_opt1] at h_arg
              rw [eStateM_bind_ok h_arg]
              dsimp only
              have h_hm :
                  (if hasMove = true then
                      (pure (ForInStep.yield ((List.toArray [] : Array (Miri.Memory.Pointer (Option Miri.Memory.Provenance))),
                        acc.push (Miri.Interpreter.FnArg.Copy
                          ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩))) :
                        Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) _)
                    else
                      pure (ForInStep.yield ((List.toArray [] : Array (Miri.Memory.Pointer (Option Miri.Memory.Provenance))),
                        acc.push (Miri.Interpreter.FnArg.Copy
                          ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩)))) =
                    pure (ForInStep.yield ((List.toArray [] : Array (Miri.Memory.Pointer (Option Miri.Memory.Provenance))),
                      acc.push (Miri.Interpreter.FnArg.Copy
                        ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩))) := by
                cases hasMove <;> rfl
              rw [h_hm]
              dsimp only [pure, Pure.pure]
              rw [eStateM_bind_pure]
              dsimp only
              let ⟨h_inv₁, _⟩ := evalCallArgOpt_preserves_slots_match h_inv h_opt1
              have h_c1 : (operandCacheTouch cache op).length = bodyLocals.length := by
                rw [operandCacheTouch_length, h_c_len]
              have h_ih := evalCalleeAndArgs_loop_ref_eq rp c ctx rbody blockIdx stmtIdx bodyLocals mem ctrl cm
                hasMove h_locs restRargs restOpnds restParams
                slots₁ (operandCacheTouch cache op)
                (acc.push (Miri.Interpreter.FnArg.Copy
                  ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩))
                h_d2 h_match.2 h_inv₁ h_c1
              cases h_opt2 : evalCallArgsOpt bodyLocals slots₁ restOpnds restParams with
              | error k =>
                rw [h_opt2] at h_ih
                exact h_ih
              | ok pair2 =>
                cases pair2 with
                | mk pairs₂ slots₂ =>
                  rw [h_opt2] at h_ih
                  let ⟨cache', h_c'_eq, h_c'_len, h_c'_pres, h_inv₂, h_eq⟩ := h_ih
                  refine ⟨cache', h_c'_eq, h_c'_len, ?_, h_inv₂, ?_⟩
                  · intro k hk
                    exact h_c'_pres k (operandCacheTouch_preserves_true op hk)
                  · change evalCalleeAndArgsLoop (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits) c
                        true hasMove (restRargs.map (toMiriSpannedOperand rp.types))
                        (acc.push (Miri.Interpreter.FnArg.Copy
                          ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩))
                        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots₁
                          (operandCacheTouch cache op) mem ctrl cm) = _
                    rw [h_eq]
                    simp only [Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]

namespace StmtTermStepInternal
theorem forIn_congr_body {m : Type u → Type v} [Monad m] {α β : Type u}
    {f g : α → β → m (ForInStep β)} (h : ∀ a b, f a b = g a b) :
    ∀ (xs : List α) (init : β), forIn xs init f = forIn xs init g
  | [], _ => rfl
  | x :: xs, init => by
    rw [List.forIn_cons, List.forIn_cons, h x init]
    apply congrArg (Bind.bind (g x init))
    funext step
    cases step with
    | done _ => rfl
    | yield _ => exact forIn_congr_body h xs _
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem evalCalleeAndArgs_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (calleeFnTag : Nat) (calleeRbody : RefBody) (calleeLocalTys : List MirTy)
    (rargs : List RefOperand) (opnds : List Operand) (rdst : RefPlace)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_callee : refResolveCalleeBody rp calleeFnTag = some (calleeRbody, calleeLocalTys))
    (h_disj : refMoveDefinitelyDisjoint rargs rdst = true)
    (h_dec_args : mapOption (decodeOperand rp.types) rargs = some opnds)
    (h_argc : opnds.length = calleeRbody.argumentCount)
    (h_blt : calleeRbody.argumentCount < calleeLocalTys.length)
    (h_match : callArgsMatchBody bodyLocals opnds (List.take calleeRbody.argumentCount (List.drop 1 calleeLocalTys)) = true) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    let funcOp : Miri.MIR.Operand :=
      .Constant { span := { id := 1 }, userType := none, value := .Val .ZeroSized (fnTyBase rp.types + calleeFnTag) }
    let miriArgs : Array Miri.MIR.SpannedOperand := ⟨rargs.map (toMiriSpannedOperand rp.types)⟩
    let paramTys := List.take calleeRbody.argumentCount (List.drop 1 calleeLocalTys)
    match evalCallArgsOpt bodyLocals slots opnds paramTys with
    | .error k =>
      k = .undefined ∧
      ∃ err st',
        Miri.Interpreter.Call.evalCalleeAndArgs calls c funcOp miriArgs (toMiriPlace rdst) st = .error err st' ∧
        stepErrorFaultKind err = some .undefined
    | .ok (pairs, slots') =>
      ∃ cache' calleeAbi,
        refFnAbiOfBody rp.types calleeRbody calleeLocalTys = .ok calleeAbi ∧
        cache' = opnds.foldl operandCacheTouch cache ∧
        cache'.length = bodyLocals.length ∧
        (∀ k, MirSemantics.getElem? cache k = some true → MirSemantics.getElem? cache' k = some true) ∧
        SlotsMatchTys bodyLocals slots' ∧
        Miri.Interpreter.Call.evalCalleeAndArgs calls c funcOp miriArgs (toMiriPlace rdst) st =
          .ok {
            callee := .Instance calleeFnTag
            args := ⟨pairs.map (fun (ty, ov) =>
              Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩
            callerAbi := ()
            fnAbi := some calleeAbi
            withCallerLocation := false
            tempAllocs := List.toArray []
          }
          (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache' mem ctrl cm) := by
  intro st calls funcOp miriArgs paramTys
  have h_fn_op := evalOperand_function_tag_ok rp c ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm calleeFnTag
  have h_md : Miri.Interpreter.Call.moveDefinitelyDisjoint miriArgs (toMiriPlace rdst) = true :=
    moveDefinitelyDisjoint_toMiri_of_ref rp rargs rdst h_disj
  have h_abi : ∃ calleeAbi, refFnAbiOfBody rp.types calleeRbody calleeLocalTys = .ok calleeAbi := by
    dsimp only [refFnAbiOfBody]
    have h_plen : (List.take calleeRbody.argumentCount (List.drop 1 calleeLocalTys)).length = calleeRbody.argumentCount := by
      rw [List.length_take, List.length_drop]
      exact Nat.min_eq_left (Nat.le_sub_one_of_lt h_blt)
    rw [show ((List.take calleeRbody.argumentCount (List.drop 1 calleeLocalTys)).length != calleeRbody.argumentCount) = false from by
      rw [h_plen]; simp]
    dsimp only [Bool.false_eq_true, ite_false_eq]
    have h_0_lt : 0 < calleeLocalTys.length := Nat.lt_of_le_of_lt (Nat.zero_le _) h_blt
    cases h_g0 : calleeLocalTys with
    | nil =>
      rw [h_g0] at h_blt
      cases h_blt
    | cons _ _ => exact ⟨_, rfl⟩
  let ⟨calleeAbi, h_abi_ok⟩ := h_abi
  have h_rargs_len : rargs.length = calleeRbody.argumentCount := by
    have h1 : rargs.length = opnds.length := mapOption_length h_dec_args
    exact h1.trans h_argc
  let hasMove := false || miriArgs.any fun a => match a.operand with | .Move _ => true | _ => false
  have h_ite_false :
      ∀ {α : Type} {b : Bool} (_hb : b = false) (t e : α),
        (if b = true then t else e) = e := fun hb _t e => by rw [hb]; rfl
  have h_ite_true :
      ∀ {α : Type} {b : Bool} (_hb : b = true) (t e : α),
        (if b = true then t else e) = t := fun hb t _e => by rw [hb]; rfl
  have h_ite_cases :
      ∀ {α β : Type} {b : Bool} {t e : β → α} {s : β} {r : α},
        (b = true → t s = r) → (b = false → e s = r) →
          (if b = true then t else e) s = r := by
    intro α β b t e s r ht he
    cases b with
    | true => exact ht rfl
    | false => exact he rfl
  have h_deinit_true : calls.deinitMovedPlace = true := rfl
  have h_eval_steps :
      Miri.Interpreter.Call.evalCalleeAndArgs calls c funcOp miriArgs (toMiriPlace rdst) st =
        EStateM.bind
          (evalCalleeAndArgsLoop calls c true hasMove (rargs.map (toMiriSpannedOperand rp.types)) (List.toArray []))
          (fun p => Miri.Interpreter.Call.finishEvalCallee calls c
            { op := .immediate .uninit, layout := { ty := fnTyBase rp.types + calleeFnTag, layout := refUnitLayoutData } }
            p.snd p.fst) st := by
    dsimp only [Miri.Interpreter.Call.evalCalleeAndArgs, bind, Bind.bind]
    rw [h_deinit_true, show ((!true) = false) from rfl, ite_false_eq]
    change EStateM.bind (calls.evalOperand c funcOp) _ st = _
    rw [eStateM_bind_ok h_fn_op]
    dsimp only [funcOp]
    refine h_ite_cases (fun h_c => ?_) (fun h_cf => ?_)
    · have h_hm : hasMove = true :=
        (congrArg (Bool.or false) (congrArg (Array.any miriArgs)
          (funext fun a => by cases a.operand <;> rfl))).trans h_c
      rw [h_c, h_hm, h_md, ← Array.forIn_toList]
      apply congrFun (congr (congrArg EStateM.bind _) (by rfl))
      dsimp only [evalCalleeAndArgsLoop]
      apply forIn_congr_body
      intro arg __s
      exact congr (congrArg EStateM.bind rfl) (funext fun fnArg => by
        cases fnArg with
        | InPlace _ snap =>
          cases snap with
          | none => rfl
          | some op => cases op with | mk o l => cases o <;> rfl
        | Copy op =>
          dsimp only
          rw [ite_true_eq]
          cases op.op
          · rfl
          · cases (!op.layout.layout.isSized) <;> rfl)
    · have h_hm : hasMove = false :=
        (congrArg (Bool.or false) (congrArg (Array.any miriArgs)
          (funext fun a => by cases a.operand <;> rfl))).trans h_cf
      rw [h_cf, h_hm, h_md, ← Array.forIn_toList]
      apply congrFun (congr (congrArg EStateM.bind _) (by rfl))
      dsimp only [evalCalleeAndArgsLoop]
      apply forIn_congr_body
      intro arg __s
      exact congr (congrArg EStateM.bind rfl) (funext fun fnArg => by
        cases fnArg with
        | InPlace _ snap =>
          cases snap with
          | none => rfl
          | some op => cases op with | mk o l => cases o <;> rfl
        | Copy op =>
          dsimp only
          rw [ite_false_eq, ite_false_eq])
  have h_loop := evalCalleeAndArgs_loop_ref_eq rp c ctx rbody blockIdx stmtIdx bodyLocals mem ctrl cm
    hasMove h_locs rargs opnds paramTys slots cache (List.toArray [])
    h_dec_args h_match h_inv h_c_len
  cases h_eval : evalCallArgsOpt bodyLocals slots opnds paramTys with
  | error k =>
    rw [h_eval] at h_loop
    let ⟨hk, err, st', h_err, h_fk⟩ := h_loop
    rw [h_eval_steps, eStateM_bind_err h_err]
    exact ⟨hk, err, st', rfl, h_fk⟩
  | ok pair =>
    cases pair with
    | mk pairs slots' =>
      rw [h_eval] at h_loop
      let ⟨cache', h_c'_eq, h_c'_len, h_c'_pres, h_inv', h_loop_ok⟩ := h_loop
      rw [h_eval_steps, eStateM_bind_ok h_loop_ok]
      dsimp only
      refine ⟨cache', calleeAbi, h_abi_ok, h_c'_eq, h_c'_len, h_c'_pres, h_inv', ?_⟩
      let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache' mem ctrl cm
      change Miri.Interpreter.Call.finishEvalCallee calls c _
        ⟨pairs.map (fun (ty, ov) =>
          Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩
        (List.toArray []) st' = _
      dsimp only [Miri.Interpreter.Call.finishEvalCallee]
      rw [Miri.Interpreter.Call.cleanupTempArgsOnError_empty calls c (List.toArray []) rfl]
      dsimp only [bind, Bind.bind, pure, Pure.pure]
      have h_blt_fn : Nat.blt (fnTyBase rp.types + calleeFnTag) (fnTyBase rp.types) = false := by
        cases h_b : Nat.blt (fnTyBase rp.types + calleeFnTag) (fnTyBase rp.types) with
        | false => rfl
        | true => exact False.elim (Nat.not_le_of_gt (Nat.blt_eq.mp h_b) (Nat.le_add_right _ _))
      have h_sig : calls.functionSignature c { ty := fnTyBase rp.types + calleeFnTag, layout := refUnitLayoutData } st' =
          .ok (calleeRbody.argumentCount, ()) st' := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
        rw [callHooks_functionSignature_eq]
        dsimp only
        rw [h_blt_fn, ite_false_eq, Nat.add_sub_cancel_left, h_callee]
      rw [eStateM_bind_ok h_sig]
      have h_ev_sz :
          (⟨pairs.map (fun (ty, ov) =>
              Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩ :
              Array (Miri.Interpreter.FnArg Miri.Memory.Provenance)).size = calleeRbody.argumentCount := by
        have h_plen := evalCallArgsOpt_length bodyLocals slots slots' opnds paramTys pairs h_eval
        simp [h_plen, h_argc]
      have h_req : decide (calleeRbody.argumentCount ≤
          (⟨pairs.map (fun (ty, ov) =>
              Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩ :
              Array (Miri.Interpreter.FnArg Miri.Memory.Provenance)).size) = true := by
        rw [h_ev_sz]; exact decide_eq_true (Nat.le_refl _)
      rw [Miri.Interpreter.Call.require_eq, h_req, ite_true_eq]
      dsimp only [pure, Pure.pure]
      rw [eStateM_bind_pure]
      have h_fk : calls.functionKind (fnTyBase rp.types + calleeFnTag) st' = .ok (.FnDef calleeFnTag (List.toArray [])) st' := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
        rw [callHooks_functionKind_eq]
        rw [h_blt_fn, ite_false_eq, Nat.add_sub_cancel_left]
        rfl
      rw [eStateM_bind_ok h_fk]
      dsimp only
      have h_res : calls.resolve c calleeFnTag (List.toArray []) st' = .ok calleeFnTag st' := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
        exact callHooks_resolve_eq rp c calleeFnTag (List.toArray []) st'
      rw [eStateM_bind_ok h_res]
      have h_ik : calls.instanceKind calleeFnTag st' = .ok (.Item calleeFnTag) st' := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
        exact callHooks_instanceKind_eq rp calleeFnTag st'
      rw [eStateM_bind_ok h_ik]
      dsimp only
      have h_ext_empty :
          Array.map (fun (arg : Miri.Interpreter.FnArg Miri.Memory.Provenance) => arg.layout.ty)
            ((⟨pairs.map (fun (ty, ov) =>
                Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩ :
                Array (Miri.Interpreter.FnArg Miri.Memory.Provenance)).extract calleeRbody.argumentCount
              (⟨pairs.map (fun (ty, ov) =>
                Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩ :
                Array (Miri.Interpreter.FnArg Miri.Memory.Provenance)).size) = List.toArray [] := by
        apply Array.ext_getElem?
        simp [h_ev_sz]
      rw [h_ext_empty]
      have h_fabi :
          calls.fnAbiOfInstance c calleeFnTag (List.toArray []) st' = .ok calleeAbi st' := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
        rw [callHooks_fnAbiOfInstance_eq]
        rw [show ((!(List.toArray [] : Array Miri.MIR.TyId).isEmpty) = false) from rfl, ite_false_eq]
        rw [h_callee]
        dsimp only
        rw [h_abi_ok]
      rw [eStateM_bind_ok h_fabi]
      rw [eStateM_bind_pure]
      have h_rcl : calls.requiresCallerLocation calleeFnTag st' = .ok false st' := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
        exact callHooks_requiresCallerLocation_eq rp calleeFnTag st'
      rw [eStateM_bind_ok h_rcl]
      rfl
end StmtTermStepInternal

end Anneal.MirCorrespondence
