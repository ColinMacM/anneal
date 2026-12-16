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
import Anneal.MirCorrespondence.ValidateLocal
import Anneal.MirCorrespondence.RvalueStep.Frame

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open RvalueStepInternal

/-!
# `OperandMachine` (`localToOp`, `evalPlaceToOp`) Correspondence
(`Anneal.MirCorrespondence.RvalueStep.Operand`)

Per-operand simulation lemmas for `OperandMachine.localToOp` and
`OperandMachine.evalPlaceToOp`.
-/

/-! ## Section 2: `OperandMachine` (`localToOp`, `evalPlaceToOp`) -/

theorem currentFrame_mkGenSimState (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) :
    Miri.Interpreter.MachineHooks.currentFrame
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) =
      .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache)
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) := by
  dsimp only [Miri.Interpreter.MachineHooks.currentFrame, mkGenSimState,
    mkRefMiriStackState, bind, Bind.bind, EStateM.bind, pure, Pure.pure,
    EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  rw [stack_currentFrame?_push]
  rfl

theorem operandHooks_compiler_layout_ok (rp : RefProg) (ctx : SimFrameCtx)
    (c : Choice) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty) :
    (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).compiler.layout c id
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) =
      .ok (refLocalLayoutForTy rp.types ty)
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) := by
  let ⟨h_loc, h_lay⟩ := refLayoutOfTyId_of_decodeLocalTys h_locs h_ty
  dsimp only [Miri.Interpreter.ExecutionMachine.operandHooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refOperandLeaves]
  change (match (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm).stack.currentFrame? with
    | none => _
    | some frame =>
      match frame.body.locals[id]? with
      | none => _
      | some tyId =>
        match refLayoutOfTyId rp.types tyId with
        | Except.ok l => EStateM.Result.ok l _
        | Except.error e => EStateM.Result.error e _) = _
  dsimp only [mkGenSimState, mkRefMiriStackState]
  rw [stack_currentFrame?_push]
  dsimp only [mkGenSimFrame]
  rw [h_loc]
  dsimp only
  rw [h_lay]

theorem operandHooks_validationInProgress_false (rp : RefProg)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).compiler.validationInProgress st =
      .ok false st := rfl

theorem afterLocalRead_mkGenSimState (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) :
    Miri.Interpreter.MachineHooks.afterLocalRead id
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) =
      .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
        mem ctrl cm) := by
  dsimp only [Miri.Interpreter.MachineHooks.afterLocalRead, bind, Bind.bind,
    pure, Pure.pure, EStateM.pure]
  rw [eStateM_bind_ok (currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm)]
  rfl

theorem afterLocalWrite_mkGenSimState (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (sl : Bool) :
    Miri.Interpreter.MachineHooks.afterLocalWrite id sl
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) =
      .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
        mem ctrl cm) := by
  dsimp only [Miri.Interpreter.MachineHooks.afterLocalWrite, bind, Bind.bind,
    pure, Pure.pure, EStateM.pure]
  rw [eStateM_bind_ok (currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm)]
  rfl

theorem operandMachine_localToOp_ok (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (known : Option LocalLayout)
    (ty : MirTy) (optVal : Option Val)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some (.immediate optVal))
    (h_known : localKnownOk rp.types bodyLocals cache id known) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.OperandMachine.localToOp
        (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
        c id known st =
      .ok ⟨.immediate (optValToMiriImm ty optVal),
        refLocalLayoutForTy rp.types ty⟩
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
          (cacheTouch cache id) mem ctrl cm) := by
  intro st
  let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_gl := mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache id ty (.immediate optVal) b h_ty h_sl h_c
  have h_c' := getElem?_cacheTouch_self h_c
  have h_cf' := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots (cacheTouch cache id) mem ctrl cm
  have h_go' := mkGenSimFrame_getLocalOperand_live rp ctx rbody blockIdx stmtIdx
    bodyLocals slots (cacheTouch cache id) id ty optVal true h_ty h_sl h_c'
  have h_un : (refLocalLayoutForTy rp.types ty).layout.backendRepr.isUnsized = false :=
    refLayoutDataForTy_isUnsized ty
  cases b with
  | true =>
    rw [cacheTouch_eq_self_of_true h_c] at h_cf' h_go'
    rw [cacheTouch_eq_self_of_true h_c]
    dsimp only [Miri.Interpreter.OperandMachine.localToOp, bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_ok h_cf, h_gl]
    dsimp only [refLocalStateOfSlotWithCache]
    rw [ite_true_eq]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure]
    dsimp only
    rw [eStateM_bind_pure, eStateM_bind_ok h_cf, h_go']
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure]
    simp only [h_un, Bool.false_eq_true, ite_false]
    rw [eStateM_bind_ok (operandHooks_validationInProgress_false rp st)]
    rw [ite_false_eq, eStateM_bind_ok (afterLocalRead_mkGenSimState rp ctx rbody blockIdx
      stmtIdx bodyLocals slots cache mem ctrl cm id)]
    rfl
  | false =>
    have h_gc := mkGenSimFrame_getOrCacheLocalLayout_some rp ctx rbody blockIdx
      stmtIdx bodyLocals slots cache id ty (.immediate optVal) false
      (refLocalLayoutForTy rp.types ty) h_ty h_sl h_c (fun _ => rfl)
    have h_set := setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
      bodyLocals slots slots cache (cacheTouch cache id) mem ctrl cm
    let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
      (cacheTouch cache id) mem ctrl cm
    dsimp only [Miri.Interpreter.OperandMachine.localToOp, bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_ok h_cf, h_gl]
    dsimp only [refLocalStateOfSlotWithCache]
    rw [ite_false_eq]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure]
    dsimp only
    cases known with
    | none =>
      dsimp only
      have h_rl := operandHooks_compiler_layout_ok rp ctx c rbody blockIdx stmtIdx
        bodyLocals slots cache mem ctrl cm id ty h_locs h_ty
      rw [eStateM_bind_ok h_rl]
      rw [eStateM_bind_ok h_cf, h_gc]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [eStateM_bind_ok h_set]
      change (EStateM.bind (EStateM.pure _) _ _) = _
      rw [eStateM_bind_pure]
      rw [eStateM_bind_ok h_cf', h_go']
      change (EStateM.bind (EStateM.pure _) _ _) = _
      rw [eStateM_bind_pure]
      simp only [h_un, Bool.false_eq_true, ite_false]
      rw [eStateM_bind_ok (operandHooks_validationInProgress_false rp st')]
      rw [ite_false_eq, eStateM_bind_ok (afterLocalRead_mkGenSimState rp ctx rbody blockIdx
        stmtIdx bodyLocals slots (cacheTouch cache id) mem ctrl cm id)]
      rfl
    | some kl =>
      dsimp only
      have h_kl := h_known h_c
      dsimp only at h_kl
      rw [h_ty] at h_kl
      subst h_kl
      have h_da : (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).compiler.debugAssertions = false := rfl
      rw [h_da]
      simp only [Bool.false_eq_true, ite_false]
      rw [eStateM_bind_pure]
      rw [eStateM_bind_ok h_cf, h_gc]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [eStateM_bind_ok h_set]
      change (EStateM.bind (EStateM.pure _) _ _) = _
      rw [eStateM_bind_pure]
      rw [eStateM_bind_ok h_cf', h_go']
      change (EStateM.bind (EStateM.pure _) _ _) = _
      rw [eStateM_bind_pure]
      simp only [h_un, Bool.false_eq_true, ite_false]
      rw [eStateM_bind_ok (operandHooks_validationInProgress_false rp st')]
      rw [ite_false_eq, eStateM_bind_ok (afterLocalRead_mkGenSimState rp ctx rbody blockIdx
        stmtIdx bodyLocals slots (cacheTouch cache id) mem ctrl cm id)]
      rfl

theorem operandMachine_localToOp_dead (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (known : Option LocalLayout)
    (ty : MirTy)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some .dead) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    ∃ st', Miri.Interpreter.OperandMachine.localToOp
        (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
        c id known st =
      .error (.stack (.localExpectedLive id)) st' := by
  intro st
  let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_gl := mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache id ty .dead b h_ty h_sl h_c
  cases b with
  | true =>
    have h_go := mkGenSimFrame_getLocalOperand_dead rp ctx rbody blockIdx stmtIdx
      bodyLocals slots cache id ty true h_ty h_sl h_c
    refine ⟨st, ?_⟩
    dsimp only [Miri.Interpreter.OperandMachine.localToOp, bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_ok h_cf, h_gl]
    dsimp only [refLocalStateOfSlotWithCache]
    rw [ite_true_eq]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure]
    dsimp only
    rw [eStateM_bind_pure, eStateM_bind_ok h_cf, h_go]
    rfl
  | false =>
    dsimp only [Miri.Interpreter.OperandMachine.localToOp, bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_ok h_cf, h_gl]
    dsimp only [refLocalStateOfSlotWithCache]
    rw [ite_false_eq]
    cases known with
    | none =>
      have h_rl := operandHooks_compiler_layout_ok rp ctx c rbody blockIdx stmtIdx
        bodyLocals slots cache mem ctrl cm id ty h_locs h_ty
      let ⟨fr', h_gc, h_go'⟩ := mkGenSimFrame_getOrCacheLocalLayout_dead rp ctx rbody
        blockIdx stmtIdx bodyLocals slots cache id ty false
        (refLocalLayoutForTy rp.types ty) h_ty h_sl h_c
      let st' := mkRefMiriStackState (ctx.below.push fr') ctx.topRel? mem ctrl cm
      have h_set' : Miri.Interpreter.MachineHooks.setCurrentFrame fr' st = .ok () st' := by
        dsimp only [Miri.Interpreter.MachineHooks.setCurrentFrame, get, getThe,
          MonadStateOf.get, set, MonadStateOf.set, EStateM.get, EStateM.set,
          st, st', mkGenSimState, mkRefMiriStackState, bind, Bind.bind, pure, Pure.pure,
          EStateM.bind, EStateM.pure]
        rw [array_isEmpty_push_false]
        simp only [Bool.false_eq_true, ite_false]
        rw [array_pop_push_eq]
        rfl
      have h_cf' : Miri.Interpreter.MachineHooks.currentFrame st' = .ok fr' st' := by
        dsimp only [Miri.Interpreter.MachineHooks.currentFrame, st', mkRefMiriStackState,
          bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
          get, getThe, MonadStateOf.get, EStateM.get]
        rw [stack_currentFrame?_push]
        rfl
      refine ⟨st', ?_⟩
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [eStateM_bind_ok h_rl]
      rw [eStateM_bind_ok h_cf, h_gc]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [eStateM_bind_ok h_set']
      change (EStateM.bind (EStateM.pure _) _ st') = _
      rw [eStateM_bind_pure]
      rw [eStateM_bind_ok h_cf', h_go']
      rfl
    | some kl =>
      have h_da : (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).compiler.debugAssertions = false := rfl
      let ⟨fr', h_gc, h_go'⟩ := mkGenSimFrame_getOrCacheLocalLayout_dead rp ctx rbody
        blockIdx stmtIdx bodyLocals slots cache id ty false kl h_ty h_sl h_c
      let st' := mkRefMiriStackState (ctx.below.push fr') ctx.topRel? mem ctrl cm
      have h_set' : Miri.Interpreter.MachineHooks.setCurrentFrame fr' st = .ok () st' := by
        dsimp only [Miri.Interpreter.MachineHooks.setCurrentFrame, get, getThe,
          MonadStateOf.get, set, MonadStateOf.set, EStateM.get, EStateM.set,
          st, st', mkGenSimState, mkRefMiriStackState, bind, Bind.bind, pure, Pure.pure,
          EStateM.bind, EStateM.pure]
        rw [array_isEmpty_push_false]
        simp only [Bool.false_eq_true, ite_false]
        rw [array_pop_push_eq]
        rfl
      have h_cf' : Miri.Interpreter.MachineHooks.currentFrame st' = .ok fr' st' := by
        dsimp only [Miri.Interpreter.MachineHooks.currentFrame, st', mkRefMiriStackState,
          bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
          get, getThe, MonadStateOf.get, EStateM.get]
        rw [stack_currentFrame?_push]
        rfl
      refine ⟨st', ?_⟩
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [h_da]
      simp only [Bool.false_eq_true, ite_false]
      rw [eStateM_bind_pure]
      rw [eStateM_bind_ok h_cf, h_gc]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [eStateM_bind_ok h_set']
      change (EStateM.bind (EStateM.pure _) _ st') = _
      rw [eStateM_bind_pure]
      rw [eStateM_bind_ok h_cf', h_go']
      rfl

theorem operandMachine_localToOp_none (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (known : Option LocalLayout)
    (h_oob : MirSemantics.getElem? bodyLocals id = none ∨
      MirSemantics.getElem? slots id = none) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.OperandMachine.localToOp
        (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
        c id known st =
      .error (.stack (.invalidLocal id (liftLocalsCached rp.types bodyLocals slots cache).length)) st := by
  intro st
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_gl :
      (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getLocal id =
        .error (.invalidLocal id (liftLocalsCached rp.types bodyLocals slots cache).length) := by
    cases h_oob with
    | inl h =>
      exact mkGenSimFrame_getLocal_none_left rp ctx rbody blockIdx
        stmtIdx bodyLocals slots cache id h
    | inr h =>
      exact mkGenSimFrame_getLocal_none_right rp ctx rbody blockIdx
        stmtIdx bodyLocals slots cache id h
  dsimp only [Miri.Interpreter.OperandMachine.localToOp, bind, Bind.bind, pure, Pure.pure]
  rw [eStateM_bind_ok h_cf, h_gl]
  rfl

theorem operandMachine_evalPlaceToOp_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (rpl : RefPlace) (pl : Place)
    (known : Option LocalLayout)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_pl : decodePlace rp.types rpl = some pl)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_known : placeKnownOk rp.types bodyLocals cache pl known) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let res := Miri.Interpreter.OperandMachine.evalPlaceToOp
      (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
      c (toMiriPlace rpl) known st
    match MirSemantics.getElem? bodyLocals pl.localId,
        MirSemantics.getElem? slots pl.localId with
    | some _, some .dead =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .undefined
    | some ty, some (.immediate optVal) =>
      if !pl.projection.isEmpty then
        ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .unsupported
      else
        res = .ok ⟨.immediate (optValToMiriImm ty optVal),
            refLocalLayoutForTy rp.types ty⟩
          (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
            (cacheTouch cache pl.localId) mem ctrl cm)
    | _, _ =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .unsupported := by
  intro st res
  let ⟨h_id, h_emp⟩ := decodePlace_inv h_pl
  have h_deinit : (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).deinitMovedPlace = true := rfl
  have h_unfold :
      res =
        EStateM.bind
          (Miri.Interpreter.OperandMachine.localToOp
            (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
            c rpl.localId (if (toMiriPlace rpl).projection.isEmpty then known else none))
          (fun op =>
            EStateM.bind
              (forIn (toMiriPlace rpl).projection op
                (fun elem op =>
                  EStateM.bind
                    (Miri.Interpreter.OperandMachine.project
                      (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
                      c op elem)
                    (fun op' => EStateM.pure (ForInStep.yield op'))))
              (fun op =>
                EStateM.bind
                  ((Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).checkPlaceType
                    c (toMiriPlace rpl) op)
                  (fun _ => EStateM.pure op)))
          st := by
    dsimp only [res, Miri.Interpreter.OperandMachine.evalPlaceToOp]
    rw [h_deinit]
    rfl
  rw [h_unfold, h_id]
  cases h_ty : MirSemantics.getElem? bodyLocals pl.localId with
  | none =>
    rw [eStateM_bind_err (operandMachine_localToOp_none rp c ctx rbody
      blockIdx stmtIdx bodyLocals slots cache mem ctrl cm pl.localId _
      (Or.inl h_ty))]
    exact ⟨_, _, rfl, rfl⟩
  | some ty =>
    cases h_sl : MirSemantics.getElem? slots pl.localId with
    | none =>
      rw [eStateM_bind_err (operandMachine_localToOp_none rp c ctx rbody
        blockIdx stmtIdx bodyLocals slots cache mem ctrl cm pl.localId _
        (Or.inr h_sl))]
      exact ⟨_, _, rfl, rfl⟩
    | some slot =>
      cases slot with
      | dead =>
        let ⟨st', h_dead⟩ := operandMachine_localToOp_dead rp c ctx rbody
          blockIdx stmtIdx bodyLocals slots cache mem ctrl cm pl.localId
          (if (toMiriPlace rpl).projection.isEmpty then known else none)
          ty h_locs h_c_len h_ty h_sl
        rw [eStateM_bind_err h_dead]
        exact ⟨_, _, rfl, rfl⟩
      | indirect _ => exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h_sl)
      | partialTuple _ =>
        exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h_sl)
      | movedEnumDiscr _ =>
        exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h_sl)
      | immediate optVal =>
        have h_lk : localKnownOk rp.types bodyLocals cache pl.localId
            (if (toMiriPlace rpl).projection.isEmpty then known else none) := by
          cases h_p : (toMiriPlace rpl).projection.isEmpty with
          | false => exact localKnownOk_none _ _ _ _
          | true =>
            have h_rpe : rpl.projection.isEmpty = true := by
              dsimp only [toMiriPlace] at h_p
              cases h_r : rpl.projection.isEmpty with
              | true => rfl
              | false => rw [h_r] at h_p; cases h_p
            exact h_known (h_emp.symm.trans h_rpe)
        rw [eStateM_bind_ok (operandMachine_localToOp_ok rp c ctx rbody
          blockIdx stmtIdx bodyLocals slots cache mem ctrl cm pl.localId _
          ty optVal h_locs h_c_len h_ty h_sl h_lk)]
        dsimp only
        cases h_pe : pl.projection.isEmpty with
        | true =>
          have h_rpe : rpl.projection.isEmpty = true := h_emp.trans h_pe
          have h_proj_empty : (toMiriPlace rpl).projection = Array.empty := by
            dsimp only [toMiriPlace]; rw [h_rpe]; rfl
          rw [h_proj_empty, ite_not_true_eq]
          dsimp only [EStateM.bind]
          rw [array_forIn_empty]
          rfl
        | false =>
          have h_rpe : rpl.projection.isEmpty = false := h_emp.trans h_pe
          have h_proj_deref : (toMiriPlace rpl).projection = Array.mk [.Deref] := by
            dsimp only [toMiriPlace]; rw [h_rpe]; rfl
          rw [h_proj_deref, ite_not_false_eq]
          dsimp only [EStateM.bind]
          rw [array_forIn_singleton]
          exact ⟨_, _, rfl, rfl⟩

theorem operandMachine_evalOperand_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory)
    (rop : RefOperand) (op : Operand) (tyOk : MirTy → Bool)
    (known : Option LocalLayout)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_op : decodeOperand rp.types rop = some op)
    (h_known : operandKnownOk rp.types bodyLocals cache op known) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let res := Miri.Interpreter.OperandMachine.evalOperand
      (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
      c (toMiriOperand rp.types rop) known st
    match evalOperandToSlot bodyLocals slots amem tyOk op with
    | .error k =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
    | .ok (ty, optVal, slots', _) =>
      res = .ok ⟨.immediate (optValToMiriImm ty optVal),
          refLocalLayoutForTy rp.types ty⟩
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots'
          (operandCacheTouch cache op) mem ctrl cm) := by
  intro st res
  cases rop with
  | copy rpl =>
    dsimp only [decodeOperand, optMap] at h_op
    cases h_pl : decodePlace rp.types rpl with
    | none => rw [h_pl] at h_op; cases h_op
    | some pl =>
      rw [h_pl] at h_op; injection h_op with h_eq; subst h_eq
      have h_ev := operandMachine_evalPlaceToOp_eq rp c ctx rbody blockIdx
        stmtIdx bodyLocals slots cache mem ctrl cm rpl pl known h_locs h_c_len
        h_pl h_inv h_known
      change (match evalOperandToSlot bodyLocals slots amem tyOk (.copy pl) with
        | .error k => ∃ err st', Miri.Interpreter.OperandMachine.evalPlaceToOp
            (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
            c (toMiriPlace rpl) known st = .error err st' ∧ stepErrorFaultKind err = some k
        | .ok (ty, optVal, slots', _) =>
          Miri.Interpreter.OperandMachine.evalPlaceToOp
            (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
            c (toMiriPlace rpl) known st =
            .ok ⟨.immediate (optValToMiriImm ty optVal), refLocalLayoutForTy rp.types ty⟩
              (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots'
                (cacheTouch cache pl.localId) mem ctrl cm))
      dsimp only [evalOperandToSlot]
      cases h_ty : MirSemantics.getElem? bodyLocals pl.localId with
      | none => rw [h_ty] at h_ev; exact h_ev
      | some ty =>
        cases h_sl : MirSemantics.getElem? slots pl.localId with
        | none => rw [h_ty, h_sl] at h_ev; exact h_ev
        | some slot =>
          rw [h_ty, h_sl] at h_ev
          cases slot with
          | dead => exact h_ev
          | indirect _ => exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h_sl)
          | partialTuple _ =>
            exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h_sl)
          | movedEnumDiscr _ =>
            exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h_sl)
          | immediate optVal =>
            cases h_pe : pl.projection.isEmpty with
            | false => rw [h_pe] at h_ev; exact h_ev
            | true => rw [h_pe] at h_ev; exact h_ev
  | move rpl =>
    dsimp only [decodeOperand, optMap] at h_op
    cases h_pl : decodePlace rp.types rpl with
    | none => rw [h_pl] at h_op; cases h_op
    | some pl =>
      rw [h_pl] at h_op; injection h_op with h_eq; subst h_eq
      let ⟨h_id, h_emp⟩ := decodePlace_inv h_pl
      have h_ev := operandMachine_evalPlaceToOp_eq rp c ctx rbody blockIdx
        stmtIdx bodyLocals slots cache mem ctrl cm rpl pl known h_locs h_c_len
        h_pl h_inv h_known
      have h_deinit : (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp)).deinitMovedPlace = true := rfl
      dsimp only [evalOperandToSlot]
      cases h_ty : MirSemantics.getElem? bodyLocals pl.localId with
      | none =>
        rw [h_ty] at h_ev
        let ⟨err, st', h_err, h_fk⟩ := h_ev
        refine ⟨err, st', ?_, h_fk⟩
        dsimp only [res, Miri.Interpreter.OperandMachine.evalOperand, toMiriOperand]
        rw [h_deinit]
        dsimp only [Bool.not, ite_false_eq, bind, Bind.bind, EStateM.bind]
        rw [h_err]
      | some ty =>
        cases h_sl : MirSemantics.getElem? slots pl.localId with
        | none =>
          rw [h_ty, h_sl] at h_ev
          let ⟨err, st', h_err, h_fk⟩ := h_ev
          refine ⟨err, st', ?_, h_fk⟩
          dsimp only [res, Miri.Interpreter.OperandMachine.evalOperand, toMiriOperand]
          rw [h_deinit]
          dsimp only [Bool.not, ite_false_eq, bind, Bind.bind, EStateM.bind]
          rw [h_err]
        | some slot =>
          rw [h_ty, h_sl] at h_ev
          cases slot with
          | dead =>
            let ⟨err, st', h_err, h_fk⟩ := h_ev
            refine ⟨err, st', ?_, h_fk⟩
            dsimp only [res, Miri.Interpreter.OperandMachine.evalOperand, toMiriOperand]
            rw [h_deinit]
            dsimp only [Bool.not, ite_false_eq, bind, Bind.bind, EStateM.bind]
            rw [h_err]
          | indirect _ => exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h_sl)
          | partialTuple _ =>
            exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h_sl)
          | movedEnumDiscr _ =>
            exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h_sl)
          | immediate optVal =>
            cases h_pe : pl.projection.isEmpty with
            | false =>
              rw [h_pe] at h_ev
              let ⟨err, st', h_err, h_fk⟩ := h_ev
              refine ⟨err, st', ?_, h_fk⟩
              dsimp only [res, Miri.Interpreter.OperandMachine.evalOperand, toMiriOperand]
              rw [h_deinit]
              dsimp only [Bool.not, ite_false_eq, bind, Bind.bind, EStateM.bind]
              rw [h_err]
            | true =>
              rw [h_pe] at h_ev
              have h_rpe : rpl.projection.isEmpty = true := h_emp.trans h_pe
              have h_proj_empty : (toMiriPlace rpl).projection.isEmpty = true := by
                dsimp only [toMiriPlace]; rw [h_rpe]; rfl
              have h_sm := SlotsMatchTys.getElem? h_inv h_ty h_sl
              have h_deinit_eq :
                  (if (refLocalLayoutForTy rp.types ty).layout.isZst then
                      Miri.Interpreter.Operand.immediate (optValToMiriImm ty optVal)
                    else Miri.Interpreter.Operand.immediate .uninit) =
                    Miri.Interpreter.Operand.immediate .uninit :=
                refLayoutDataForTy_isZst_move_deinit ty optVal h_sm
              let ⟨slots', h_set⟩ := mirSetElem?_some_of_lt slots pl.localId
                (liveUninitSlot ty) (mirGetElem?_lt_of_some h_sl)
              let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
              have h_c' := getElem?_cacheTouch_self h_c
              dsimp only
              rw [ite_not_true_eq, h_set]
              have h_rep := mkGenSimFrame_replaceLocalValue_some rp ctx rbody
                blockIdx stmtIdx bodyLocals slots slots' (cacheTouch cache pl.localId)
                pl.localId ty (.immediate optVal) (liveUninitSlot ty) true
                h_ty h_sl h_c' h_set
              rw [slotToMiriLocalValue_liveUninit ty] at h_rep
              have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
                bodyLocals slots (cacheTouch cache pl.localId) mem ctrl cm
              have h_set_fr := setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
                bodyLocals slots slots' (cacheTouch cache pl.localId)
                (cacheTouch cache pl.localId) mem ctrl cm
              dsimp only [res, Miri.Interpreter.OperandMachine.evalOperand, toMiriOperand]
              rw [h_deinit]
              dsimp only [Bool.not, ite_false_eq, bind, Bind.bind, pure, Pure.pure]
              rw [eStateM_bind_ok h_ev]
              simp only [h_proj_empty, ite_true]
              dsimp only [toMiriPlace]
              rw [h_id, h_deinit_eq, eStateM_bind_ok h_cf, h_rep]
              change (EStateM.bind (EStateM.pure _) _ _) = _
              rw [eStateM_bind_pure]
              rw [eStateM_bind_ok h_set_fr]
              rfl
  | constant rc =>
    dsimp only [decodeOperand, optMap] at h_op
    cases h_ty : MirSemantics.getElem? rp.types rc.ty with
    | none => rw [h_ty] at h_op; cases h_op
    | some ty =>
      rw [h_ty] at h_op; injection h_op with h_eq; subst h_eq
      have h_can := canonicalTyId_of_some h_ty
      have h_get_can : MirSemantics.getElem? rp.types (tyIdFor rp.types ty) = some ty := by
        let ⟨idx, h_idx⟩ := indexOfTy_some_of_mirGetElem? h_ty
        dsimp only [tyIdFor]
        rw [h_idx]
        exact (indexOfTy_some_getElem? h_idx).1
      cases rc with
      | mk tyId lit =>
        dsimp only at h_ty h_can
        cases lit with
        | scalar bits =>
          have h_step :
              res =
                refEvalConstOperand rp.types
                  ⟨⟨0⟩, none, .Val (.Scalar (.Int bits.toNat 16))
                    (canonicalTyId rp.types tyId)⟩ st := rfl
          dsimp only [evalOperandToSlot]
          rw [h_step]
          dsimp only [refEvalConstOperand]
          rw [h_can.1, h_get_can, bitVec128_ofNat_toNat bits]
          dsimp only
          rw [evalRefConstLit_eq]
          cases evalConstLit ty (.scalar bits) with
          | error k => cases k <;> exact ⟨_, _, rfl, rfl⟩
          | ok v => rfl
        | zeroSized =>
          have h_step :
              res =
                refEvalConstOperand rp.types
                  ⟨⟨0⟩, none, .Val .ZeroSized (canonicalTyId rp.types tyId)⟩ st := rfl
          dsimp only [evalOperandToSlot]
          rw [h_step]
          dsimp only [refEvalConstOperand]
          rw [h_can.1, h_get_can]
          dsimp only
          rw [evalRefConstLit_eq]
          cases evalConstLit ty .zeroSized with
          | error k => cases k <;> exact ⟨_, _, rfl, rfl⟩
          | ok v => rfl
        | rodataBytes _ | rodataRef _ _ _ _ | fnPtr _ =>
          have h_step :
              res =
                refEvalConstOperand rp.types
                  ⟨⟨0⟩, none, .Val (.Indirect 0 0) (canonicalTyId rp.types tyId)⟩ st := rfl
          dsimp only [evalOperandToSlot]
          rw [h_step]
          dsimp only [refEvalConstOperand]
          exact ⟨_, _, rfl, rfl⟩

end Anneal.MirCorrespondence
