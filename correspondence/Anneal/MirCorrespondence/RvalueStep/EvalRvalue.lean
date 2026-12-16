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
import Anneal.MirCorrespondence.RvalueStep.Operand
import Anneal.MirCorrespondence.RvalueStep.PrimRead
import Anneal.MirCorrespondence.RvalueStep.ScalarOps
import Anneal.MirCorrespondence.RvalueStep.Discriminant
import Anneal.MirCorrespondence.RvalueStep.Place
import Anneal.MirCorrespondence.RvalueStep.Cast

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open RvalueStepInternal

/-!
# `evalRvalueIntoPlace` Correspondence
(`Anneal.MirCorrespondence.RvalueStep.EvalRvalue`)

`mirAssignStmtOk` and the top-level `evalRvalueIntoPlace_ref_eq`
simulation theorem.
-/

noncomputable def mirAssignStmtOk (localTys : List MirTy) :
    StatementKind → Bool
  | .assign dst rv =>
    if dst.projection.isEmpty then
      match MirSemantics.getElem? localTys dst.localId with
      | none => true
      | some dstTy =>
        match rv with
        | .use opnd => localOperandMatchesTy localTys opnd dstTy
        | .binaryOp op lhs rhs =>
          let lhsOk : Bool :=
            if binOpLeftHomogeneous op then
              localOperandMatchesTy localTys lhs dstTy
            else
              true
          let rhsOk : Bool :=
            if binOpRightHomogeneous op then
              match operandTy? localTys lhs with
              | none => true
              | some lTy => localOperandMatchesTy localTys rhs lTy
            else
              true
          lhsOk && rhsOk
        | .unaryOp op opnd =>
          if unOpHomogeneous op then
            localOperandMatchesTy localTys opnd dstTy
          else
            true
        | _ => true
    else
      true
  | _ => true

private theorem decodeBody_locals_eq {ts : List MirTy} {rbody : RefBody}
    {body : Body} (h : decodeBody ts rbody = some body) :
    decodeLocalTys ts rbody.locals = some body.locals := by
  dsimp only [decodeBody, optMap2] at h
  cases h_l : decodeLocalTys ts rbody.locals with
  | none => rw [h_l] at h; cases h
  | some locs =>
    cases h_b : mapOption (decodeBasicBlock ts) rbody.basicBlocks with
    | none => rw [h_l, h_b] at h; cases h
    | some _ =>
      rw [h_l, h_b] at h
      cases h_vts : mapOption (decodeVTableDesc ts) rbody.vtables with
      | none => rw [h_vts] at h; cases h
      | some _ =>
        rw [h_vts] at h
        injection h with h_eq
        rw [← h_eq]

/-- Complete per-assignment step simulation of
`Miri.Interpreter.evalRvalueIntoPlace (ExecutionMachine.rvalueHooks (refExecCfg
rp) refLimits)` against `Trusted.MirSemantics.evalStatement`'s `.assign` arm. -/
theorem evalRvalueIntoPlace_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (body : Body)
    (blockIdx : BasicBlockId) (stmtIdx : Nat) (slots : List LocalSlot)
    (cache : List Bool) (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (rdst : RefPlace) (dst : Place)
    (rrv : RefRvalue) (rv : Rvalue)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_c_len : cache.length = body.locals.length)
    (h_assign_ok :
      cache = List.replicate body.locals.length true ∨
      mirAssignStmtOk body.locals (.assign dst rv) = true)
    (h_supp : body.locals.all isSupportedScalarOrUnitTy = true)
    (h_inv : SlotsMatchTys body.locals slots)
    (h_pl : decodePlace rp.types rdst = some dst)
    (h_rv : decodeRvalue rp.types rrv = some rv)
    (h_discr_ty :
      ∀ (src : Place) (srcTy : MirTy) (ety : EnumTy) (dstTy : MirTy),
        rv = .discriminant src →
        dst.projection.isEmpty = true →
        src.projection.isEmpty = true →
        MirSemantics.getElem? body.locals src.localId = some srcTy →
        refAsEnumTy? srcTy = some ety →
        MirSemantics.getElem? body.locals dst.localId = some dstTy →
        enumAdmitted ety = true →
        dstTy = .int ety.discrWidth ety.discrSigned)
    (h_cast_ty :
      ∀ (opnd : Operand) (castTy dstTy : MirTy),
        rv = .cast .intToInt opnd castTy →
        dst.projection.isEmpty = true →
        MirSemantics.getElem? body.locals dst.localId = some dstTy →
        dstTy = castTy) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots cache
      mem ctrl cm
    let res := Miri.Interpreter.evalRvalueIntoPlace
      (Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecCfg rp) refLimits)
      c (toMiriRvalue rp.types rrv) (toMiriPlace rdst) st
    match
      (if !dst.projection.isEmpty then
        .error .unsupported
      else
        match MirSemantics.getElem? body.locals dst.localId with
        | none => .error .unsupported
        | some dstTy =>
          match evalRvalue body.locals slots amem dstTy rv with
          | .error k => .error k
          | .ok (val, localsAfterRval, memAfterRval) =>
            writePlace localsAfterRval memAfterRval dst.localId dstTy val :
              Except FaultKind (List LocalSlot × MemoryState)) with
    | .error k =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
    | .ok (slots', _) =>
      res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals
        slots' (rvalueCacheTouch dst.localId rv cache) mem ctrl cm) := by
  intro st res
  have h_locs := decodeBody_locals_eq h_bdec
  have h_len : slots.length = body.locals.length := SlotsMatchTys.length_eq h_inv
  have h_loc_res : ∀ (id : LocalId) (ty : MirTy),
      MirSemantics.getElem? body.locals id = some ty →
      resolveTy rp.types (tyIdFor rp.types ty) = some ty := by
    intro id ty h_get
    let ⟨tid, _, h_ts⟩ := decodeBody_local_mem_types h_bdec h_get
    exact (resolveTy_tyIdFor_of_mem h_ts).2
  let ⟨h_did, h_demp⟩ := decodePlace_inv h_pl
  have h_rvh_eq :
      Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecCfg rp) refLimits =
      Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecutionConfig rp) refLimits := by
    dsimp only [Miri.Interpreter.ExecutionMachine.rvalueHooks]
    rw [refExecCfg_idempotent]
  cases h_dpe : dst.projection.isEmpty with
  | false =>
    have h_rdpe : rdst.projection.isEmpty = false := h_demp.trans h_dpe
    have h_tp : toMiriPlace rdst = ⟨dst.localId, Array.mk [.Deref]⟩ := by
      dsimp only [toMiriPlace]; rw [h_rdpe, h_did]; rfl
    dsimp only [Bool.not, ite_true_eq]
    cases h_dty : MirSemantics.getElem? body.locals dst.localId with
    | none =>
      have h_err : res = .error (.stack (.invalidLocal dst.localId (liftLocalsCached rp.types body.locals slots cache).length)) st := by
        dsimp only [res, Miri.Interpreter.evalRvalueIntoPlace, bind, Bind.bind]
        rw [h_rvh_eq, h_tp]
        change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
          (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
          c ⟨dst.localId, Array.mk [.Deref]⟩ true) _ st) = _
        rw [eStateM_bind_err (placeDynamic_evalPlace_oob rp c ctx rbody blockIdx
          stmtIdx body.locals slots cache mem ctrl cm ⟨dst.localId, Array.mk [.Deref]⟩
          true (Or.inl h_dty))]
      exact ⟨_, _, h_err, rfl⟩
    | some dstTy =>
      let ⟨dstSlot, h_dsl⟩ := getElem?_some_of_length_eq h_len.symm h_dty
      have h_err : res = .error (.unsupported "projections unsupported on Day 1")
          (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots
            (cacheTouch cache dst.localId) mem ctrl cm) := by
        dsimp only [res, Miri.Interpreter.evalRvalueIntoPlace, bind, Bind.bind]
        rw [h_rvh_eq, h_tp]
        change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
          (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
          c ⟨dst.localId, Array.mk [.Deref]⟩ true) _ st) = _
        rw [eStateM_bind_err (placeDynamic_evalPlace_deref_err rp c ctx rbody
          blockIdx stmtIdx body.locals slots cache mem ctrl cm dst.localId
          dstTy dstSlot h_locs h_c_len h_dty h_dsl)]
      exact ⟨_, _, h_err, rfl⟩
  | true =>
    have h_rdpe : rdst.projection.isEmpty = true := h_demp.trans h_dpe
    have h_tp : toMiriPlace rdst = ⟨dst.localId, Array.empty⟩ := by
      dsimp only [toMiriPlace]; rw [h_rdpe, h_did]; rfl
    dsimp only [Bool.not, ite_false_eq]
    cases h_dty : MirSemantics.getElem? body.locals dst.localId with
    | none =>
      have h_err : res = .error (.stack (.invalidLocal dst.localId (liftLocalsCached rp.types body.locals slots cache).length)) st := by
        dsimp only [res, Miri.Interpreter.evalRvalueIntoPlace, bind, Bind.bind]
        rw [h_rvh_eq, h_tp]
        change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
          (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
          c ⟨dst.localId, Array.empty⟩ true) _ st) = _
        rw [eStateM_bind_err (placeDynamic_evalPlace_oob rp c ctx rbody blockIdx
          stmtIdx body.locals slots cache mem ctrl cm ⟨dst.localId, Array.empty⟩
          true (Or.inl h_dty))]
      exact ⟨_, _, h_err, rfl⟩
    | some dstTy =>
      let ⟨dstSlot, h_dsl⟩ := getElem?_some_of_length_eq h_len.symm h_dty
      have h_dst_res := h_loc_res dst.localId dstTy h_dty
      have h_dst_supp : isSupportedScalarOrUnitTy dstTy = true :=
        list_all_mirGetElem? (p := isSupportedScalarOrUnitTy) h_supp h_dty
      have h_eval_dst := placeDynamic_evalPlace_local_ok rp c ctx rbody blockIdx
        stmtIdx body.locals slots cache mem ctrl cm dst.localId true dstTy dstSlot
        h_locs h_c_len h_dty h_dsl
      let cache₁ := cacheTouch cache dst.localId
      have h_c1_len : cache₁.length = body.locals.length :=
        (cacheTouch_length cache dst.localId).trans h_c_len
      let ⟨_, h_dst_c0⟩ := getElem?_some_of_length_eq h_c_len.symm h_dty
      have h_dst_c1 : MirSemantics.getElem? cache₁ dst.localId = some true :=
        getElem?_cacheTouch_self h_dst_c0
      let st₁ := mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots
        cache₁ mem ctrl cm
      have h_copy_for_deref_err :
          Miri.Interpreter.evalRvalueIntoPlace
            (Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecCfg rp) refLimits)
            c (.CopyForDeref ⟨0, Array.empty⟩) (toMiriPlace rdst) st =
          .error (.invalidProgram "CopyForDeref in runtime MIR") st₁ := by
        dsimp only [Miri.Interpreter.evalRvalueIntoPlace, bind, Bind.bind]
        rw [h_rvh_eq, h_tp]
        change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
          (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
          c ⟨dst.localId, Array.empty⟩ true) _ st) = _
        rw [eStateM_bind_ok h_eval_dst]; rfl
      cases rrv with
      | ref _ _ =>
        dsimp only [decodeRvalue, optMap] at h_rv
        cases h_p : decodePlace rp.types _ with
        | none => rw [h_p] at h_rv; cases h_rv
        | some _ =>
          rw [h_p] at h_rv; injection h_rv with h_eq; subst h_eq
          exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | addressOf _ _ =>
        dsimp only [decodeRvalue, optMap] at h_rv
        cases h_p : decodePlace rp.types _ with
        | none => rw [h_p] at h_rv; cases h_rv
        | some _ =>
          rw [h_p] at h_rv; injection h_rv with h_eq; subst h_eq
          exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | fakeAddressOf _ =>
        dsimp only [decodeRvalue, optMap] at h_rv
        cases h_p : decodePlace rp.types _ with
        | none => rw [h_p] at h_rv; cases h_rv
        | some _ =>
          rw [h_p] at h_rv; injection h_rv with h_eq; subst h_eq
          exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | useRetag rop =>
        dsimp only [decodeRvalue, optMap] at h_rv
        cases h_op : decodeOperand rp.types rop with
        | none => rw [h_op] at h_rv; cases h_rv
        | some _ =>
          rw [h_op] at h_rv; injection h_rv with h_eq; subst h_eq
          exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateTuple rops =>
        dsimp only [decodeRvalue, optMap] at h_rv
        cases h_ops : mapOption (decodeOperand rp.types) rops with
        | none => rw [h_ops] at h_rv; cases h_rv
        | some _ =>
          rw [h_ops] at h_rv; injection h_rv with h_eq; subst h_eq
          exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateArray tyId rops =>
        dsimp only [decodeRvalue, optMap2] at h_rv
        cases h_ty : MirSemantics.getElem? rp.types tyId with
        | none => rw [h_ty] at h_rv; cases h_rv
        | some _ =>
          cases h_ops : mapOption (decodeOperand rp.types) rops with
          | none => rw [h_ty, h_ops] at h_rv; cases h_rv
          | some _ =>
            rw [h_ty, h_ops] at h_rv; injection h_rv with h_eq; subst h_eq
            exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | repeat_ rop tyId _ =>
        dsimp only [decodeRvalue, optMap2] at h_rv
        cases h_op : decodeOperand rp.types rop with
        | none => rw [h_op] at h_rv; cases h_rv
        | some _ =>
          cases h_ty : MirSemantics.getElem? rp.types tyId with
          | none => rw [h_op, h_ty] at h_rv; cases h_rv
          | some _ =>
            rw [h_op, h_ty] at h_rv; injection h_rv with h_eq; subst h_eq
            exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateRangeTo tyId rop =>
        dsimp only [decodeRvalue, optMap2] at h_rv
        cases h_ty : MirSemantics.getElem? rp.types tyId with
        | none => rw [h_ty] at h_rv; cases h_rv
        | some _ =>
          cases h_op : decodeOperand rp.types rop with
          | none => rw [h_ty, h_op] at h_rv; cases h_rv
          | some _ =>
            rw [h_ty, h_op] at h_rv; injection h_rv with h_eq; subst h_eq
            exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateRangeFrom tyId rop =>
        dsimp only [decodeRvalue, optMap2] at h_rv
        cases h_ty : MirSemantics.getElem? rp.types tyId with
        | none => rw [h_ty] at h_rv; cases h_rv
        | some _ =>
          cases h_op : decodeOperand rp.types rop with
          | none => rw [h_ty, h_op] at h_rv; cases h_rv
          | some _ =>
            rw [h_ty, h_op] at h_rv; injection h_rv with h_eq; subst h_eq
            exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateRange tyId sOp eOp =>
        dsimp only [decodeRvalue] at h_rv
        cases h_ty : MirSemantics.getElem? rp.types tyId with
        | none => rw [h_ty] at h_rv; cases h_rv
        | some _ =>
          cases h_s : decodeOperand rp.types sOp with
          | none => rw [h_ty, h_s] at h_rv; cases h_rv
          | some _ =>
            cases h_e : decodeOperand rp.types eOp with
            | none => rw [h_ty, h_s, h_e] at h_rv; cases h_rv
            | some _ =>
              rw [h_ty, h_s, h_e] at h_rv; injection h_rv with h_eq
              subst h_eq; exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateOption v tyId payload =>
        dsimp only [decodeRvalue] at h_rv
        cases h_ty : MirSemantics.getElem? rp.types tyId with
        | none => rw [h_ty] at h_rv; cases h_rv
        | some _ =>
          rw [h_ty] at h_rv
          cases payload with
          | none =>
            dsimp only at h_rv; injection h_rv with h_eq; subst h_eq
            exact ⟨_, _, h_copy_for_deref_err, rfl⟩
          | some pOp =>
            dsimp only [optMap] at h_rv
            cases h_op : decodeOperand rp.types pOp with
            | none => rw [h_op] at h_rv; cases h_rv
            | some _ =>
              rw [h_op] at h_rv; injection h_rv with h_eq; subst h_eq
              exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateStruct tyId rops | aggregateAdtEnum tyId _ rops =>
        dsimp only [decodeRvalue, optMap2] at h_rv
        cases h_ty : MirSemantics.getElem? rp.types tyId with
        | none => rw [h_ty] at h_rv; cases h_rv
        | some _ =>
          cases h_ops : mapOption (decodeOperand rp.types) rops with
          | none => rw [h_ty, h_ops] at h_rv; cases h_rv
          | some _ =>
            rw [h_ty, h_ops] at h_rv; injection h_rv with h_eq; subst h_eq
            exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateUnion tyId _ rval =>
        dsimp only [decodeRvalue, optMap2] at h_rv
        cases h_ty : MirSemantics.getElem? rp.types tyId with
        | none => rw [h_ty] at h_rv; cases h_rv
        | some _ =>
          cases h_val : decodeOperand rp.types rval with
          | none => rw [h_ty, h_val] at h_rv; cases h_rv
          | some _ =>
            rw [h_ty, h_val] at h_rv; injection h_rv with h_eq; subst h_eq
            exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateRawPtr tyId _ rdata rmeta =>
        dsimp only [decodeRvalue] at h_rv
        cases h_ty : MirSemantics.getElem? rp.types tyId with
        | none => rw [h_ty] at h_rv; cases h_rv
        | some _ =>
          cases h_d : decodeOperand rp.types rdata with
          | none => rw [h_ty, h_d] at h_rv; cases h_rv
          | some _ =>
            cases h_m : decodeOperand rp.types rmeta with
            | none => rw [h_ty, h_d, h_m] at h_rv; cases h_rv
            | some _ =>
              rw [h_ty, h_d, h_m] at h_rv; injection h_rv with h_eq; subst h_eq
              exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | reifyFnPtr _ rop tyId =>
        dsimp only [decodeRvalue] at h_rv
        cases h_o : decodeOperand rp.types rop with
        | none => rw [h_o] at h_rv; cases h_rv
        | some _ =>
          cases h_ty : MirSemantics.getElem? rp.types tyId with
          | none => rw [h_o, h_ty] at h_rv; cases h_rv
          | some _ =>
            rw [h_o, h_ty] at h_rv; injection h_rv with h_eq; subst h_eq
            exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | aggregateOrdering _ =>
        injection h_rv with h_eq; subst h_eq
        exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | unsupported =>
        injection h_rv with h_eq; subst h_eq
        exact ⟨_, _, h_copy_for_deref_err, rfl⟩
      | cast k rop rtid =>
        dsimp only [decodeRvalue, optMap2] at h_rv
        cases h_op : decodeOperand rp.types rop with
        | none => rw [h_op] at h_rv; cases h_rv
        | some opnd =>
          cases h_ct : MirSemantics.getElem? rp.types rtid with
          | none => rw [h_op, h_ct] at h_rv; cases h_rv
          | some castTy =>
            rw [h_op, h_ct] at h_rv; injection h_rv with h_eq; subst h_eq
            cases k with
            | unsupported | ptrToPtr | intToPtr | ptrToInt | unsize | boxAsRef | transmute | unsafeFnPointer =>
              exact ⟨_, _, h_copy_for_deref_err, rfl⟩
            | intToInt =>
              have h_dst_eq : dstTy = castTy :=
                h_cast_ty opnd castTy dstTy rfl h_dpe h_dty
              subst h_dst_eq
              have h_canon : canonicalTyId rp.types rtid = tyIdFor rp.types dstTy :=
                (canonicalTyId_of_some h_ct).1
              have h_ev := operandMachine_evalOperand_eq rp c ctx rbody blockIdx
                stmtIdx body.locals slots cache₁ amem mem ctrl cm
                rop opnd isIntLikeTy none h_locs h_c1_len
                h_inv h_op (operandKnownOk_none _ _ _ _)
              have h_res_step :
                  res =
                    EStateM.bind
                      (Miri.Interpreter.OperandMachine.evalOperand
                        (Miri.Interpreter.ExecutionMachine.operandHooks
                          (refExecCfg rp))
                        c (toMiriOperand rp.types rop) none)
                      (fun srcOp =>
                        Miri.Interpreter.Cast.cast
                          (Miri.Interpreter.ExecutionMachine.castHooks
                            (refExecCfg rp) refLimits)
                          c refLimits.casts srcOp .IntToInt (tyIdFor rp.types dstTy)
                          ⟨.local ctx.below.size dst.localId none
                              (LocalsIdentity.ofAllocationToken 0),
                            refLocalLayoutForTy rp.types dstTy⟩)
                      st₁ := by
                dsimp only [res, toMiriRvalue, Miri.Interpreter.evalRvalueIntoPlace,
                  bind, Bind.bind]
                rw [h_rvh_eq, h_tp, h_canon]
                change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
                  (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
                  c ⟨dst.localId, Array.empty⟩ true) _ st) = _
                rw [eStateM_bind_ok h_eval_dst]
                rfl
              rw [h_res_step]
              dsimp only [evalRvalue]
              cases h_es : evalOperandToSlot body.locals slots amem isIntLikeTy
                  opnd with
              | error k =>
                rw [h_es] at h_ev
                let ⟨err, st', h_err, h_fk⟩ := h_ev
                rw [eStateM_bind_err h_err]
                exact ⟨err, st', rfl, h_fk⟩
              | ok tup =>
                let ⟨srcTy, optVal, slots₁, amem₁⟩ := tup
                rw [h_es] at h_ev
                rw [eStateM_bind_ok h_ev]
                let ⟨h_inv₁, h_sm₁, _⟩ := evalOperandToSlot_slotsMatchTys h_inv h_es
                have h_src_res := evalOperandToSlot_res rp h_op h_loc_res h_es
                let ⟨dstSlot₁, h_dsl₁⟩ := getElem?_some_of_length_eq
                  (SlotsMatchTys.length_eq h_inv₁).symm h_dty
                have h_dst_c2 : MirSemantics.getElem? (operandCacheTouch cache₁ opnd)
                    dst.localId = some true :=
                  getElem?_operandCacheTouch_mono h_dst_c1
                have h_c := cast_intToInt_local_eq rp c ctx rbody blockIdx
                  stmtIdx body.locals slots₁ (operandCacheTouch cache₁ opnd)
                  amem₁ mem ctrl cm dst.localId
                  srcTy dstTy optVal dstSlot₁ h_dty h_dsl₁ h_dst_c2
                  h_src_res h_dst_res h_inv₁ h_sm₁
                dsimp only at h_c
                dsimp only [rvalueCacheTouch]
                cases h_il : isIntLikeTy srcTy with
                | false =>
                  rw [h_il] at h_c
                  exact h_c
                | true =>
                  rw [h_il] at h_c
                  dsimp only [Bool.not, ite_false_eq] at h_c
                  dsimp only [Bool.not, ite_false_eq]
                  cases optVal with
                  | none => exact h_c
                  | some v =>
                    dsimp only at h_c
                    dsimp only
                    cases h_cst : evalIntToIntCast v dstTy with
                    | error k => rw [h_cst] at h_c; exact h_c
                    | ok r => rw [h_cst] at h_c; exact h_c
      | use rop =>
        dsimp only [decodeRvalue, optMap] at h_rv
        cases h_op : decodeOperand rp.types rop with
        | none => rw [h_op] at h_rv; cases h_rv
        | some op =>
          rw [h_op] at h_rv; injection h_rv with h_eq; subst h_eq
          have h_known : operandKnownOk rp.types body.locals cache₁ op
              (some (refLocalLayoutForTy rp.types dstTy)) := by
            cases h_assign_ok with
            | inl h_rep =>
              dsimp only [cache₁]
              rw [h_rep, cacheTouch_replicate_true]
              exact operandKnownOk_of_replicate_true _ _ _ _ _
            | inr h_st =>
              dsimp only [mirAssignStmtOk] at h_st
              rw [h_dpe, ite_true_eq, h_dty] at h_st
              exact operandKnownOk_of_localOperandMatchesTy _ _ _ _ _ h_st
          have h_ev := operandMachine_evalOperand_eq rp c ctx rbody blockIdx
            stmtIdx body.locals slots cache₁ amem mem ctrl cm
            rop op
            (fun srcTy => MirTy.beq srcTy dstTy)
            (some (refLocalLayoutForTy rp.types dstTy)) h_locs h_c1_len
            h_inv h_op h_known
          have h_res_step :
              res =
                EStateM.bind
                  (Miri.Interpreter.OperandMachine.evalOperand
                    (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
                    c (toMiriOperand rp.types rop)
                    (some (refLocalLayoutForTy rp.types dstTy)))
                  (fun srcOp =>
                    Miri.Interpreter.MachineHooks.withRetagMode .None
                      (Miri.Interpreter.copyRuntimePlace
                        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
                        (refExecCfg rp).copy c srcOp
                        ⟨.local ctx.below.size dst.localId none (LocalsIdentity.ofAllocationToken 0),
                          refLocalLayoutForTy rp.types dstTy⟩ false))
                  st₁ := by
            dsimp only [res, toMiriRvalue, Miri.Interpreter.evalRvalueIntoPlace,
              bind, Bind.bind]
            rw [h_rvh_eq, h_tp]
            change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
              (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
              c ⟨dst.localId, Array.empty⟩ true) _ st) = _
            rw [eStateM_bind_ok h_eval_dst]
            rfl
          rw [h_res_step]
          dsimp only [evalRvalue]
          cases h_es : evalOperandToSlot body.locals slots amem
              (fun srcTy => MirTy.beq srcTy dstTy) op with
          | error k =>
            rw [h_es] at h_ev
            let ⟨err, st', h_err, h_fk⟩ := h_ev
            rw [eStateM_bind_err h_err]
            exact ⟨err, st', rfl, h_fk⟩
          | ok tup =>
            let ⟨srcTy, optVal, slots₁, amem₁⟩ := tup
            rw [h_es] at h_ev
            rw [eStateM_bind_ok h_ev]
            let ⟨h_inv₁, h_sm₁, _⟩ := evalOperandToSlot_slotsMatchTys h_inv h_es
            have h_src_res := evalOperandToSlot_res rp h_op h_loc_res h_es
            let ⟨dstSlot₁, h_dsl₁⟩ := getElem?_some_of_length_eq
              (SlotsMatchTys.length_eq h_inv₁).symm h_dty
            have h_dst_c2 : MirSemantics.getElem? (operandCacheTouch cache₁ op)
                dst.localId = some true :=
              getElem?_operandCacheTouch_mono h_dst_c1
            have h_wr_none :
                Miri.Interpreter.MachineHooks.withRetagMode .None
                  (Miri.Interpreter.copyRuntimePlace
                    (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
                    (refExecCfg rp).copy c
                    ⟨.immediate (optValToMiriImm srcTy optVal),
                      refLocalLayoutForTy rp.types srcTy⟩
                    ⟨.local ctx.below.size dst.localId none (LocalsIdentity.ofAllocationToken 0),
                      refLocalLayoutForTy rp.types dstTy⟩ false)
                  (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots₁
                    (operandCacheTouch cache₁ op) mem ctrl cm) =
                Miri.Interpreter.copyRuntimePlace
                  (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
                  (refExecCfg rp).copy c
                  ⟨.immediate (optValToMiriImm srcTy optVal),
                    refLocalLayoutForTy rp.types srcTy⟩
                  ⟨.local ctx.below.size dst.localId none (LocalsIdentity.ofAllocationToken 0),
                    refLocalLayoutForTy rp.types dstTy⟩ false
                  (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots₁
                    (operandCacheTouch cache₁ op) mem ctrl cm) := rfl
            rw [h_wr_none]
            have h_cp := copyRuntimePlace_imm_to_local rp c ctx rbody blockIdx
              stmtIdx body.locals slots₁ (operandCacheTouch cache₁ op) amem₁
              mem ctrl cm dst.localId srcTy
              dstTy optVal dstSlot₁ h_dty h_dsl₁ h_dst_c2 h_src_res h_dst_res
              h_dst_supp h_inv₁ h_sm₁
            dsimp only [rvalueCacheTouch]
            cases h_b : MirTy.beq srcTy dstTy with
            | false => rw [h_b] at h_cp; exact h_cp
            | true =>
              rw [h_b] at h_cp
              cases optVal with
              | none => exact h_cp
              | some v => exact h_cp
      | binaryOp op rlhs rrhs =>
        dsimp only [decodeRvalue, optMap2] at h_rv
        cases h_l : decodeOperand rp.types rlhs with
        | none => rw [h_l] at h_rv; cases h_rv
        | some lhs =>
          cases h_r : decodeOperand rp.types rrhs with
          | none => rw [h_l, h_r] at h_rv; cases h_rv
          | some rhs =>
            rw [h_l, h_r] at h_rv; injection h_rv with h_eq; subst h_eq
            have h_res_step :
                res =
                  EStateM.bind
                    (Miri.Interpreter.OperandMachine.evalOperand
                      (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
                      c (toMiriOperand rp.types rlhs)
                      (if (toMiriBinOp op).leftHomogeneous then
                        some (refLocalLayoutForTy rp.types dstTy) else none))
                    (fun leftOp =>
                      EStateM.bind
                        (Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig leftOp)
                        (fun leftImm =>
                          EStateM.bind
                            (Miri.Interpreter.OperandMachine.evalOperand
                              (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
                              c (toMiriOperand rp.types rrhs)
                              (if (toMiriBinOp op).rightHomogeneous then
                                some leftImm.layout else none))
                            (fun rightOp =>
                              EStateM.bind
                                (Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig rightOp)
                                (fun rightImm =>
                                  EStateM.bind
                                    (Miri.Interpreter.ScalarOps.binary
                                      (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp))
                                      c (toMiriBinOp op) leftImm rightImm)
                                    (fun outImm =>
                                      EStateM.bind
                                        (if (outImm.layout == refLocalLayoutForTy rp.types dstTy) = true then
                                          EStateM.pure ()
                                        else EStateM.throw (.invalidProgram "rvalue result layout mismatch"))
                                        (fun _ =>
                                          Miri.Interpreter.writePlaceImmediate
                                            (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
                                            c outImm.imm
                                            ⟨.local ctx.below.size dst.localId none (LocalsIdentity.ofAllocationToken 0),
                                              refLocalLayoutForTy rp.types dstTy⟩))))))
                    st₁ := by
              dsimp only [res, toMiriRvalue, Miri.Interpreter.evalRvalueIntoPlace,
                bind, Bind.bind]
              rw [h_rvh_eq, h_tp]
              change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
                (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
                c ⟨dst.localId, Array.empty⟩ true) _ st) = _
              rw [eStateM_bind_ok h_eval_dst]
              rfl
            rw [h_res_step, ← eStateM_bind_assoc]
            dsimp only [evalRvalue]
            have h_knownL : operandKnownOk rp.types body.locals cache₁ lhs
                (if (toMiriBinOp op).leftHomogeneous then
                  some (refLocalLayoutForTy rp.types dstTy) else none) := by
              cases h_lh : (toMiriBinOp op).leftHomogeneous with
              | false => exact operandKnownOk_none _ _ _ _
              | true =>
                cases h_assign_ok with
                | inl h_rep =>
                  dsimp only [cache₁]
                  rw [h_rep, cacheTouch_replicate_true]
                  exact operandKnownOk_of_replicate_true _ _ _ _ _
                | inr h_st =>
                  dsimp only [mirAssignStmtOk] at h_st
                  rw [h_dpe, ite_true_eq, h_dty] at h_st
                  dsimp only at h_st
                  have h_st' := ((Bool.and_eq_true _ _).mp h_st).1
                  rw [← toMiriBinOp_leftHomogeneous op, h_lh, ite_true_eq] at h_st'
                  exact operandKnownOk_of_localOperandMatchesTy _ _ _ _ _ h_st'
            have h_evL := evalPrimitiveOperand_ref_eq rp c ctx rbody blockIdx
              stmtIdx body.locals slots cache₁ amem mem ctrl cm
              rlhs lhs
              (if (toMiriBinOp op).leftHomogeneous then
                some (refLocalLayoutForTy rp.types dstTy) else none)
              h_locs h_c1_len
              h_inv h_l h_knownL h_loc_res
            cases h_pL : evalPrimitiveOperand body.locals slots amem lhs with
            | error k =>
              rw [h_pL] at h_evL
              let ⟨err, st', h_err, h_fk⟩ := h_evL
              rw [eStateM_bind_err h_err]
              exact ⟨err, st', rfl, h_fk⟩
            | ok tupL =>
              let ⟨lVal, slots₁, amem₁⟩ := tupL
              rw [h_pL] at h_evL
              let ⟨lTy, h_lcv, h_lpr, h_lres, h_l_oty, h_okL⟩ := h_evL
              dsimp only
              rw [eStateM_bind_ok h_okL, ← eStateM_bind_assoc]
              have h_inv₁ := (evalPrimitiveOperand_slotsMatchTys h_inv h_pL).1
              let cache₂ := operandCacheTouch cache₁ lhs
              have h_c2_len : cache₂.length = body.locals.length :=
                (operandCacheTouch_length cache₁ lhs).trans h_c1_len
              have h_knownR : operandKnownOk rp.types body.locals cache₂ rhs
                  (if (toMiriBinOp op).rightHomogeneous then
                    some (refLocalLayoutForTy rp.types lTy) else none) := by
                cases h_rh : (toMiriBinOp op).rightHomogeneous with
                | false => exact operandKnownOk_none _ _ _ _
                | true =>
                  cases h_assign_ok with
                  | inl h_rep =>
                    dsimp only [cache₂, cache₁]
                    rw [h_rep, cacheTouch_replicate_true, operandCacheTouch_replicate_true]
                    exact operandKnownOk_of_replicate_true _ _ _ _ _
                  | inr h_st =>
                    dsimp only [mirAssignStmtOk] at h_st
                    rw [h_dpe, ite_true_eq, h_dty] at h_st
                    dsimp only at h_st
                    have h_st' := ((Bool.and_eq_true _ _).mp h_st).2
                    rw [← toMiriBinOp_rightHomogeneous op, h_rh, ite_true_eq, h_l_oty] at h_st'
                    exact operandKnownOk_of_localOperandMatchesTy _ _ _ _ _ h_st'
              have h_evR := evalPrimitiveOperand_ref_eq rp c ctx rbody blockIdx
                stmtIdx body.locals slots₁ cache₂ amem₁ mem ctrl cm
                rrhs rhs
                (if (toMiriBinOp op).rightHomogeneous then
                  some (refLocalLayoutForTy rp.types lTy) else none)
                h_locs h_c2_len
                h_inv₁ h_r h_knownR h_loc_res
              cases h_pR : evalPrimitiveOperand body.locals slots₁ amem₁ rhs with
              | error k =>
                rw [h_pR] at h_evR
                let ⟨err, st', h_err, h_fk⟩ := h_evR
                rw [eStateM_bind_err h_err]
                exact ⟨err, st', rfl, h_fk⟩
              | ok tupR =>
                let ⟨rVal, slots₂, amem₂⟩ := tupR
                rw [h_pR] at h_evR
                let ⟨rTy, h_rcv, h_rpr, _, _, h_okR⟩ := h_evR
                dsimp only
                rw [eStateM_bind_ok h_okR]
                have h_inv₂ := (evalPrimitiveOperand_slotsMatchTys h_inv₁ h_pR).1
                let cache₃ := operandCacheTouch cache₂ rhs
                have h_dst_c3 : MirSemantics.getElem? cache₃ dst.localId = some true :=
                  getElem?_operandCacheTouch_mono (getElem?_operandCacheTouch_mono h_dst_c1)
                have h_bin := scalarOps_binary_ref_eq rp c op lTy rTy lVal rVal
                  (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots₂
                    cache₃ mem ctrl cm) h_lcv h_lpr h_rcv h_rpr h_lres
                cases h_eb : evalBinOp op lVal rVal with
                | error k =>
                  rw [h_eb] at h_bin
                  let ⟨err, st', h_err, h_fk⟩ := h_bin
                  rw [eStateM_bind_err h_err]
                  exact ⟨err, st', rfl, h_fk⟩
                | ok v =>
                  rw [h_eb] at h_bin
                  let ⟨resTy, h_vcv, h_vpr, h_okB⟩ := h_bin
                  rw [eStateM_bind_ok h_okB, eStateM_bind_ite_pure]
                  let ⟨dstSlot₂, h_dsl₂⟩ := getElem?_some_of_length_eq
                    (SlotsMatchTys.length_eq h_inv₂).symm h_dty
                  exact assertAndWrite_local_eq rp c ctx rbody blockIdx stmtIdx
                    body.locals slots₂ cache₃ amem₂ mem ctrl cm dst.localId resTy
                    dstTy v dstSlot₂ h_dty h_dsl₂ h_dst_c3
                    h_dst_res h_inv₂ h_vcv
      | unaryOp op rop =>
        dsimp only [decodeRvalue, optMap] at h_rv
        cases h_op : decodeOperand rp.types rop with
        | none => rw [h_op] at h_rv; cases h_rv
        | some opnd =>
          rw [h_op] at h_rv; injection h_rv with h_eq; subst h_eq
          have h_res_step :
              res =
                EStateM.bind
                  (Miri.Interpreter.OperandMachine.evalOperand
                    (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
                    c (toMiriOperand rp.types rop)
                    (if (toMiriUnOp op).homogeneous then
                      some (refLocalLayoutForTy rp.types dstTy) else none))
                  (fun opVal =>
                    EStateM.bind
                      (Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig opVal)
                      (fun opImm =>
                        EStateM.bind
                          (Miri.Interpreter.ScalarOps.unary
                            (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp))
                            c (toMiriUnOp op) opImm)
                          (fun outImm =>
                            EStateM.bind
                              (if (outImm.layout == refLocalLayoutForTy rp.types dstTy) = true then
                                EStateM.pure ()
                              else EStateM.throw (.invalidProgram "rvalue result layout mismatch"))
                              (fun _ =>
                                Miri.Interpreter.writePlaceImmediate
                                  (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
                                  c outImm.imm
                                  ⟨.local ctx.below.size dst.localId none (LocalsIdentity.ofAllocationToken 0),
                                    refLocalLayoutForTy rp.types dstTy⟩))))
                  st₁ := by
            dsimp only [res, toMiriRvalue, Miri.Interpreter.evalRvalueIntoPlace,
              bind, Bind.bind]
            rw [h_rvh_eq, h_tp]
            change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
              (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
              c ⟨dst.localId, Array.empty⟩ true) _ st) = _
            rw [eStateM_bind_ok h_eval_dst]
            rfl
          rw [h_res_step, ← eStateM_bind_assoc]
          dsimp only [evalRvalue]
          have h_knownO : operandKnownOk rp.types body.locals cache₁ opnd
              (if (toMiriUnOp op).homogeneous then
                some (refLocalLayoutForTy rp.types dstTy) else none) := by
            cases h_uh : (toMiriUnOp op).homogeneous with
            | false => exact operandKnownOk_none _ _ _ _
            | true =>
              cases h_assign_ok with
              | inl h_rep =>
                dsimp only [cache₁]
                rw [h_rep, cacheTouch_replicate_true]
                exact operandKnownOk_of_replicate_true _ _ _ _ _
              | inr h_st =>
                dsimp only [mirAssignStmtOk] at h_st
                rw [h_dpe, ite_true_eq, h_dty] at h_st
                dsimp only at h_st
                rw [← toMiriUnOp_homogeneous op, h_uh, ite_true_eq] at h_st
                exact operandKnownOk_of_localOperandMatchesTy _ _ _ _ _ h_st
          have h_evO := evalPrimitiveOperand_ref_eq rp c ctx rbody blockIdx
            stmtIdx body.locals slots cache₁ amem mem ctrl cm
            rop opnd
            (if (toMiriUnOp op).homogeneous then
              some (refLocalLayoutForTy rp.types dstTy) else none)
            h_locs h_c1_len
            h_inv h_op h_knownO h_loc_res
          cases h_pO : evalPrimitiveOperand body.locals slots amem opnd with
          | error k =>
            rw [h_pO] at h_evO
            let ⟨err, st', h_err, h_fk⟩ := h_evO
            rw [eStateM_bind_err h_err]
            exact ⟨err, st', rfl, h_fk⟩
          | ok tupO =>
            let ⟨v, slots₁, amem₁⟩ := tupO
            rw [h_pO] at h_evO
            let ⟨vTy, h_vcv, h_vpr, _, _, h_okO⟩ := h_evO
            dsimp only
            rw [eStateM_bind_ok h_okO]
            have h_inv₁ := (evalPrimitiveOperand_slotsMatchTys h_inv h_pO).1
            let cache₂ := operandCacheTouch cache₁ opnd
            have h_dst_c2 : MirSemantics.getElem? cache₂ dst.localId = some true :=
              getElem?_operandCacheTouch_mono h_dst_c1
            have h_un := scalarOps_unary_ref_eq rp c op vTy v
              (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots₁
                cache₂ mem ctrl cm) h_vcv h_vpr
            cases h_eu : evalUnOp op v with
            | error k =>
              rw [h_eu] at h_un
              let ⟨err, st', h_err, h_fk⟩ := h_un
              rw [eStateM_bind_err h_err]
              exact ⟨err, st', rfl, h_fk⟩
            | ok u =>
              rw [h_eu] at h_un
              let ⟨resTy, h_ucv, h_upr, h_okU⟩ := h_un
              rw [eStateM_bind_ok h_okU, eStateM_bind_ite_pure]
              let ⟨dstSlot₁, h_dsl₁⟩ := getElem?_some_of_length_eq
                (SlotsMatchTys.length_eq h_inv₁).symm h_dty
              exact assertAndWrite_local_eq rp c ctx rbody blockIdx stmtIdx
                body.locals slots₁ cache₂ amem₁ mem ctrl cm dst.localId resTy dstTy
                u dstSlot₁ h_dty h_dsl₁ h_dst_c2 h_dst_res h_inv₁ h_ucv
      | discriminant rsrc =>
        dsimp only [decodeRvalue, optMap] at h_rv
        cases h_sp : decodePlace rp.types rsrc with
        | none => rw [h_sp] at h_rv; cases h_rv
        | some src =>
          rw [h_sp] at h_rv; injection h_rv with h_eq; subst h_eq
          have h_res_step :
              res =
                EStateM.bind
                  (Miri.Interpreter.OperandMachine.evalPlaceToOp
                    (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
                    c (toMiriPlace rsrc) none)
                  (fun srcOp =>
                    EStateM.bind
                      (Miri.Interpreter.Discriminant.readDiscriminant
                        (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp))
                        c srcOp)
                      (fun variant =>
                        EStateM.bind
                          (Miri.Interpreter.Discriminant.discriminantForVariant
                            (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp))
                            c srcOp.layout.ty variant)
                          (fun discr =>
                            Miri.Interpreter.writePlaceImmediate
                              (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
                              c discr.imm
                              ⟨.local ctx.below.size dst.localId none (LocalsIdentity.ofAllocationToken 0),
                                refLocalLayoutForTy rp.types dstTy⟩)))
                  st₁ := by
            dsimp only [res, toMiriRvalue, Miri.Interpreter.evalRvalueIntoPlace,
              bind, Bind.bind]
            rw [h_rvh_eq, h_tp]
            change (EStateM.bind (Miri.Interpreter.PlaceDynamic.evalPlace
              (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
              c ⟨dst.localId, Array.empty⟩ true) _ st) = _
            rw [eStateM_bind_ok h_eval_dst]
            rfl
          rw [h_res_step]
          have h_evS := operandMachine_evalPlaceToOp_eq rp c ctx rbody blockIdx
            stmtIdx body.locals slots cache₁ mem ctrl cm rsrc src none h_locs
            h_c1_len h_sp h_inv (placeKnownOk_none _ _ _ _)
          dsimp only [evalRvalue]
          cases h_sty : MirSemantics.getElem? body.locals src.localId with
          | none =>
            rw [h_sty] at h_evS
            let ⟨err, st', h_err, h_fk⟩ := h_evS
            rw [eStateM_bind_err h_err]
            exact ⟨err, st', rfl, h_fk⟩
          | some srcTy =>
            cases h_ssl : MirSemantics.getElem? slots src.localId with
            | none =>
              rw [h_sty, h_ssl] at h_evS
              let ⟨err, st', h_err, h_fk⟩ := h_evS
              rw [eStateM_bind_err h_err]
              exact ⟨err, st', rfl, h_fk⟩
            | some srcSlot =>
              rw [h_sty, h_ssl] at h_evS
              cases srcSlot with
              | dead =>
                let ⟨err, st', h_err, h_fk⟩ := h_evS
                rw [eStateM_bind_err h_err]
                exact ⟨err, st', rfl, h_fk⟩
              | indirect _ =>
                exact False.elim (SlotsMatchTys.not_indirect h_inv h_sty h_ssl)
              | partialTuple _ =>
                exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_sty h_ssl)
              | movedEnumDiscr _ =>
                exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_sty h_ssl)
              | immediate srcOpt =>
                cases h_spe : src.projection.isEmpty with
                | false =>
                  rw [h_spe] at h_evS
                  let ⟨err, st', h_err, h_fk⟩ := h_evS
                  rw [eStateM_bind_err h_err]
                  exact ⟨err, st', rfl, h_fk⟩
                | true =>
                  rw [h_spe] at h_evS
                  dsimp only
                  rw [ite_not_true_eq, eStateM_bind_ok h_evS]
                  let cache₂ := cacheTouch cache₁ src.localId
                  have h_dst_c2 : MirSemantics.getElem? cache₂ dst.localId = some true :=
                    getElem?_cacheTouch_mono h_dst_c1
                  let st₂ := mkGenSimState rp ctx rbody blockIdx stmtIdx
                    body.locals slots cache₂ mem ctrl cm
                  have h_src_res := h_loc_res src.localId srcTy h_sty
                  have h_dl_non_enum :
                      ∀ (t : MirTy),
                        refAsEnumTy? t = none →
                        resolveTy rp.types (tyIdFor rp.types t) = some t →
                        Miri.Interpreter.Discriminant.readDiscriminant
                          (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
                          ⟨.immediate (optValToMiriImm t srcOpt),
                            refLocalLayoutForTy rp.types t⟩ st₂ =
                          .error (.unsupported "discriminant on non-enum type") st₂ := by
                    intro t h_ne h_tr
                    dsimp only [Miri.Interpreter.Discriminant.readDiscriminant, bind, Bind.bind]
                    change (EStateM.bind
                      ((Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)).discriminantLayout
                        c (tyIdFor rp.types t)) _ st₂) = _
                    dsimp only [EStateM.bind]
                    rw [discrHooks_discriminantLayout rp c t st₂ h_tr, h_ne]
                  have h_finish_discr :
                      ∀ (rhs : Except FaultKind (List LocalSlot × MemoryState))
                        {t : MirTy} {ety : EnumTy} {opt : Option Val}
                        {v disc : Nat},
                        EnumLike rp.types t ety →
                        enumAdmitted ety = true →
                        dstTy = .int ety.discrWidth ety.discrSigned →
                        MirSemantics.getElem? ety.discriminants v = some disc →
                        Miri.Interpreter.Discriminant.readDiscriminant
                          (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
                          ⟨.immediate (optValToMiriImm t opt),
                            refLocalLayoutForTy rp.types t⟩ st₂ = .ok v st₂ →
                        (truncateBits ety.discrWidth (BitVec.ofNat 128 disc) =
                          BitVec.ofNat 128 disc →
                          rhs = writePlace slots amem dst.localId dstTy
                            (.scalar ⟨ety.discrWidth, ety.discrSigned,
                              BitVec.ofNat 128 disc⟩)) →
                        match rhs with
                        | .error k =>
                          ∃ err st',
                            EStateM.bind
                              (Miri.Interpreter.Discriminant.readDiscriminant
                                (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
                                ⟨.immediate (optValToMiriImm t opt),
                                  refLocalLayoutForTy rp.types t⟩)
                              (fun variant =>
                                EStateM.bind
                                  (Miri.Interpreter.Discriminant.discriminantForVariant
                                    (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp))
                                    c (tyIdFor rp.types t) variant)
                                  (fun discr =>
                                    Miri.Interpreter.writePlaceImmediate
                                      (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
                                      c discr.imm
                                      ⟨.local ctx.below.size dst.localId none (LocalsIdentity.ofAllocationToken 0),
                                        refLocalLayoutForTy rp.types dstTy⟩)) st₂ =
                              .error err st' ∧ stepErrorFaultKind err = some k
                        | .ok (slots', _) =>
                          EStateM.bind
                            (Miri.Interpreter.Discriminant.readDiscriminant
                              (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
                              ⟨.immediate (optValToMiriImm t opt),
                                refLocalLayoutForTy rp.types t⟩)
                            (fun variant =>
                              EStateM.bind
                                (Miri.Interpreter.Discriminant.discriminantForVariant
                                  (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp))
                                  c (tyIdFor rp.types t) variant)
                                (fun discr =>
                                  Miri.Interpreter.writePlaceImmediate
                                    (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
                                    c discr.imm
                                    ⟨.local ctx.below.size dst.localId none (LocalsIdentity.ofAllocationToken 0),
                                      refLocalLayoutForTy rp.types dstTy⟩)) st₂ =
                            .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx
                              body.locals slots' cache₂ mem ctrl cm) := by
                    intro rhs t ety opt v disc h_el h_adm h_dst_eq h_dv h_rd h_rhs_fn
                    subst h_dst_eq
                    let ⟨h_all, _, _⟩ := enumAdmitted_parts h_adm
                    have hd_blt : Nat.blt disc (Nat.pow 2 ety.discrWidth.bitWidth) = true :=
                      list_all_mirGetElem?
                        (p := fun d => Nat.blt d (Nat.pow 2 ety.discrWidth.bitWidth))
                        h_all h_dv
                    have hd_mod : disc < Nat.pow 2 ety.discrWidth.bitWidth :=
                      Nat.blt_eq.mp hd_blt
                    have hd_u128 : disc < Nat.pow 2 128 :=
                      Nat.lt_of_lt_of_le hd_mod (intWidth_pow_le_128 ety.discrWidth)
                    have h_trunc_eq :
                        truncateBits ety.discrWidth (BitVec.ofNat 128 disc) =
                          BitVec.ofNat 128 disc := by
                      apply BitVec.eq_of_toNat_eq
                      rw [toNat_truncateBits, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt hd_u128]
                      exact Nat.mod_eq_of_lt hd_mod
                    have h_rhs := h_rhs_fn h_trunc_eq
                    subst h_rhs
                    have h_dfv := discrHooks_discriminantForVariant_ok rp c t ety
                      v disc st₂ h_el h_adm h_dv
                    rw [eStateM_bind_ok h_rd]
                    change (match (_ : Except FaultKind (List LocalSlot × MemoryState)) with
                      | Except.error k =>
                        ∃ err st',
                          EStateM.bind
                            (Miri.Interpreter.Discriminant.discriminantForVariant _ c
                              (tyIdFor rp.types t) v) _ st₂ =
                            EStateM.Result.error err st' ∧ _
                      | Except.ok (slots', _) =>
                        EStateM.bind
                          (Miri.Interpreter.Discriminant.discriminantForVariant _ c
                            (tyIdFor rp.types t) v) _ st₂ = _)
                    rw [eStateM_bind_ok h_dfv]
                    have h_cv_d :
                        checkVal (.scalar ⟨ety.discrWidth, ety.discrSigned,
                          BitVec.ofNat 128 disc⟩)
                          (.int ety.discrWidth ety.discrSigned) = true :=
                      checkVal_scalar_of_trunc ety.discrWidth ety.discrSigned _
                        h_trunc_eq
                    have h_aw := assertAndWrite_local_eq rp c ctx rbody blockIdx
                      stmtIdx body.locals slots cache₂ amem mem ctrl cm dst.localId
                      (.int ety.discrWidth ety.discrSigned)
                      (.int ety.discrWidth ety.discrSigned)
                      (.scalar ⟨ety.discrWidth, ety.discrSigned, BitVec.ofNat 128 disc⟩)
                      dstSlot h_dty h_dsl h_dst_c2 h_dst_res h_inv h_cv_d
                    dsimp only at h_aw
                    rw [beq_self_eq_true, ite_true_eq] at h_aw
                    exact h_aw
                  cases srcTy with
                  | bool | int _ _ | unit | never | char | tuple _ | ref _ _
                  | rawPtr _ _ | slice _ | vec _ | box _ | str | array _ _ | rangeTo _
                  | rangeFrom _ | range _ | option _ | unsupported
                  | struct_ _ _ | recAdt _ _ | recSelf _ | adtEnum _ _
                  | nonZero _ _ | float _ | dynTrait _ | dynMetadata _
                  | fmtFormatter | simd _ _ _ | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
                    rw [eStateM_bind_err (h_dl_non_enum _ rfl h_src_res)]
                    exact ⟨_, _, rfl, rfl⟩
                  | ordering =>
                    have h_el : EnumLike rp.types .ordering refOrderingEnumTy :=
                      ⟨rfl, h_src_res⟩
                    have h_dst_eq : dstTy = .int .i8 true :=
                      h_discr_ty src .ordering refOrderingEnumTy dstTy rfl h_dpe
                        h_spe h_sty rfl h_dty mem_refOrderingEnumTy_admitted
                    have h_smS := SlotsMatchTys.getElem? h_inv h_sty h_ssl
                    dsimp only [evalOrderingDiscriminantOfVal]
                    cases srcOpt with
                    | none =>
                      dsimp only [optValToMiriImm]
                      let ⟨_, h_ub⟩ := discrHooks_readDiscriminant_scalar_uninit_ub
                        rp c .ordering refOrderingEnumTy .i8 true st₂ h_el rfl
                        mem_refOrderingEnumTy_admitted rfl
                      rw [eStateM_bind_err h_ub]
                      exact ⟨_, _, rfl, rfl⟩
                    | some sv =>
                      let ⟨ord, h_sv_eq⟩ := checkVal_ordering_inv h_smS
                      subst h_sv_eq
                      have h_imm_eq :
                          optValToMiriImm .ordering (some (.ordering ord)) =
                            .scalar (.fromScalarInt
                              (miriScalar .i8 (BitVec.ofNat 128 (orderingTagBits ord)))) :=
                        valToMiriImmediate_scalar_enumLike rfl
                          (orderingVariant_enumVariantOfVal ord) rfl
                          (orderingVariant_getElem? ord)
                      have h_rd :
                          Miri.Interpreter.Discriminant.readDiscriminant
                            (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
                            ⟨.immediate (optValToMiriImm .ordering (some (.ordering ord))),
                              refLocalLayoutForTy rp.types .ordering⟩ st₂ =
                            .ok (orderingVariantIdx ord) st₂ := by
                        rw [h_imm_eq]
                        exact discrHooks_readDiscriminant_scalar_ok rp c .ordering
                          refOrderingEnumTy .i8 true (orderingVariantIdx ord)
                          (orderingTagBits ord) st₂ h_el rfl
                          mem_refOrderingEnumTy_admitted
                          (orderingVariant_getElem? ord) rfl
                      exact h_finish_discr _ h_el mem_refOrderingEnumTy_admitted
                        h_dst_eq (orderingVariant_getElem? ord) h_rd
                        (fun _ => rfl)
                  | enum ety =>
                    dsimp only [evalDiscriminantOfVal]
                    cases h_adm : enumAdmitted ety with
                    | false =>
                      have h_ref_adm : refEnumAdmitted ety = false := by
                        rw [refEnumAdmitted_eq]; exact h_adm
                      have h_dl_err :
                          Miri.Interpreter.Discriminant.readDiscriminant
                            (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
                            ⟨.immediate (optValToMiriImm (.enum ety) srcOpt),
                              refLocalLayoutForTy rp.types (.enum ety)⟩ st₂ =
                            .error (.unsupported "unadmitted enum in discriminantLayout") st₂ := by
                        dsimp only [Miri.Interpreter.Discriminant.readDiscriminant,
                          bind, Bind.bind]
                        change (EStateM.bind
                          ((Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)).discriminantLayout
                            c (tyIdFor rp.types (.enum ety))) _ st₂) = _
                        dsimp only [EStateM.bind]
                        rw [discrHooks_discriminantLayout rp c (.enum ety) st₂ h_src_res]
                        dsimp only [refAsEnumTy?]; rw [h_ref_adm]; rfl
                      rw [eStateM_bind_err h_dl_err]
                      exact ⟨_, _, rfl, rfl⟩
                    | true =>
                      have h_el : EnumLike rp.types (.enum ety) ety :=
                        ⟨rfl, h_src_res⟩
                      have h_dst_eq : dstTy = .int ety.discrWidth ety.discrSigned :=
                        h_discr_ty src (.enum ety) ety dstTy rfl h_dpe h_spe h_sty
                          rfl h_dty h_adm
                      have h_smS := SlotsMatchTys.getElem? h_inv h_sty h_ssl
                      have h_ref_adm : refEnumAdmitted ety = true := by
                        rw [refEnumAdmitted_eq]; exact h_adm
                      dsimp only [Bool.not, ite_false_eq]
                      cases h_tr : ety.tagRepr with
                      | zeroSized =>
                        have h_zst_rd :
                            ∀ (opt : Option Val),
                              Miri.Interpreter.Discriminant.readDiscriminant
                                (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
                                ⟨.immediate (optValToMiriImm (.enum ety) opt),
                                  refLocalLayoutForTy rp.types (.enum ety)⟩ st₂ =
                                .ok 0 st₂ := by
                          intro opt
                          dsimp only [Miri.Interpreter.Discriminant.readDiscriminant, bind, Bind.bind]
                          have h_dl := discrHooks_discriminantLayout_enumLike rp c
                            st₂ h_el h_adm
                          change (EStateM.bind
                            ((Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)).discriminantLayout
                              c (tyIdFor rp.types (.enum ety))) _ st₂) = _
                          rw [eStateM_bind_ok h_dl]
                          have h_vars : (refLocalLayoutForTy rp.types (.enum ety)).layout.variants = .Single 0 := by
                            dsimp only [refLocalLayoutForTy, refLayoutDataForTy,
                              refAsEnumTy?, refEnumLayoutData]
                            rw [h_tr]; rfl
                          have h_uninh : (refLocalLayoutForTy rp.types (.enum ety)).layout.isUninhabited = false := by
                            dsimp only [refLocalLayoutForTy, refLayoutDataForTy,
                              refAsEnumTy?, refEnumLayoutData]
                            rw [h_tr]; rfl
                          rw [h_vars, h_uninh]; rfl
                        let ⟨_, _, h_tag_len⟩ := enumAdmitted_parts h_adm
                        rw [h_tr] at h_tag_len
                        have h_len1 : ety.discriminants.length = 1 :=
                          Nat.eq_of_beq_eq_true h_tag_len
                        let ⟨disc, h_d0⟩ := mirGetElem?_some_of_lt
                          (xs := ety.discriminants) (i := 0) (by rw [h_len1]; exact Nat.zero_lt_one)
                        cases srcOpt with
                        | none =>
                          exact h_finish_discr _ h_el h_adm h_dst_eq h_d0
                            (h_zst_rd none) (fun h_trunc_eq => by
                              dsimp only
                              rw [h_d0]
                              dsimp only
                              rw [h_trunc_eq])
                        | some sv =>
                          let ⟨v, h_sv_eq, _, h_v_lt⟩ := checkVal_enum_inv h_smS
                          subst h_sv_eq
                          rw [h_len1] at h_v_lt
                          have h_v0 : v = 0 := by
                            cases v with
                            | zero => rfl
                            | succ n =>
                              exact False.elim (Nat.not_lt_zero n
                                (Nat.lt_of_succ_lt_succ h_v_lt))
                          subst h_v0
                          exact h_finish_discr _ h_el h_adm h_dst_eq h_d0
                            (h_zst_rd _) (fun h_trunc_eq => by
                              dsimp only
                              rw [EnumTy.beq_refl, h_d0]
                              dsimp only
                              rw [h_trunc_eq]
                              rfl)
                      | scalar tagW tagS =>
                        cases srcOpt with
                        | none =>
                          dsimp only [optValToMiriImm]
                          let ⟨msg, h_ub⟩ := discrHooks_readDiscriminant_scalar_uninit_ub
                            rp c (.enum ety) ety tagW tagS st₂ h_el h_tr h_adm rfl
                          rw [eStateM_bind_err h_ub]
                          exact ⟨_, _, rfl, rfl⟩
                        | some sv =>
                          let ⟨v, h_sv_eq, _, h_v_lt⟩ := checkVal_enum_inv h_smS
                          subst h_sv_eq
                          let ⟨disc, h_dv⟩ := mirGetElem?_some_of_lt h_v_lt
                          have h_imm_eq :
                              optValToMiriImm (.enum ety) (some (.enumVal ety v)) =
                                .scalar (.fromScalarInt (miriScalar tagW (BitVec.ofNat 128 disc))) :=
                            valToMiriImmediate_scalar_enumLike (ty := .enum ety)
                              (v := .enumVal ety v) rfl rfl h_tr h_dv
                          have h_rd :
                              Miri.Interpreter.Discriminant.readDiscriminant
                                (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
                                ⟨.immediate (optValToMiriImm (.enum ety) (some (.enumVal ety v))),
                                  refLocalLayoutForTy rp.types (.enum ety)⟩ st₂ =
                                .ok v st₂ := by
                            rw [h_imm_eq]
                            exact discrHooks_readDiscriminant_scalar_ok rp c
                              (.enum ety) ety tagW tagS v disc st₂ h_el h_tr h_adm
                              h_dv rfl
                          exact h_finish_discr _ h_el h_adm h_dst_eq h_dv h_rd
                            (fun h_trunc_eq => by
                              dsimp only
                              rw [EnumTy.beq_refl, Nat.blt_eq.mpr h_v_lt,
                                Bool.and_self, ite_true_eq, h_dv]
                              dsimp only
                              rw [h_trunc_eq])

end Anneal.MirCorrespondence
