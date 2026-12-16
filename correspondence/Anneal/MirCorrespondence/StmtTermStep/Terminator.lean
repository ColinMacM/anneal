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

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open StmtTermStepInternal

/-!
# `Assert` and `ControlFlow.evalTerminator` Correspondence
(`Anneal.MirCorrespondence.StmtTermStep.Terminator`)

Assertion condition typing, panic hooks, and `ControlFlow.evalTerminator`
correspondence (`evalTerminator_ref_eq`).
-/

private theorem bvToInt_eq_toInt {n : Nat} (x : BitVec n) :
    bvToInt x = x.toInt := rfl

private theorem bitVec_ofNat_toNat_128 (x : BitVec 128) :
    BitVec.ofNat 128 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.isLt

private theorem compareSwitchCase_scalar_ref_eq (rp : RefProg) (c : Choice)
    (w : IntWidth) (s : Bool) (bits caseBits : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_tr : truncateBits w bits = bits) :
    let h := refExecCfg rp
    let val : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromScalarInt (miriScalar w bits)),
        refLocalLayoutForTy rp.types (.int w s)⟩
    let res : Miri.Interpreter.StepResult
        (Miri.Interpreter.MachineHooks.State Unit RefUser) Bool :=
      Miri.Interpreter.MachineHooks.run
        (EStateM.bind
          (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
              (BitVec.ofNat 128 caseBits.toNat) val.layout.layout.size).mapError
              Miri.Interpreter.ScalarOps.scalarError with
           | .ok v => EStateM.pure v | .error e => EStateM.throw e)
          (fun caseScalar =>
            EStateM.bind
              (Miri.Interpreter.ScalarOps.binary
                (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
                val ⟨.scalar caseScalar, val.layout⟩)
              (fun result =>
                EStateM.bind
                  (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                   | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                  (fun sc =>
                    match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                    | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
        st
    if truncateBits w caseBits != caseBits then
      ∃ err, res = (st, .error err) ∧ stepErrorFaultKind err = some .unsupported
    else
      res = (st, .ok (truncateBits w bits == truncateBits w caseBits)) := by
  intro h val res
  have h_sz : val.layout.layout.size = toMiriSize w := by
    cases w <;> cases s <;> rfl
  have h_from :
      Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
        (BitVec.ofNat 128 caseBits.toNat) val.layout.layout.size =
      if truncateBits w caseBits != caseBits then
        .error (.scalarInt (.integerConversionOverflow caseBits.toNat))
      else
        .ok (.fromScalarInt (miriScalar w caseBits)) := by
    rw [bitVec_ofNat_toNat_128, h_sz]
    dsimp only [Miri.Memory.Scalar.fromUInt]
    rw [tryFromUInt_eq_truncateFromUInt, truncateFromUInt_eq_miriScalar w caseBits]
    cases h_ne : (truncateBits w caseBits != caseBits) with
    | true => rfl
    | false => rfl
  cases h_ne : (truncateBits w caseBits != caseBits) with
  | true =>
    rw [h_ne] at h_from
    dsimp only [ite_true_eq] at h_from
    dsimp only [ite_true_eq]
    refine ⟨Miri.Interpreter.ScalarOps.scalarError (.scalarInt (.integerConversionOverflow caseBits.toNat)), ?_, rfl⟩
    dsimp only [res, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
    rw [h_from]
    rfl
  | false =>
    rw [h_ne] at h_from
    dsimp only [ite_false_eq] at h_from
    dsimp only [ite_false_eq]
    have h_ceq := truncateBits_eq_of_beq_false h_ne
    have h_lwf : ({ width := w, signed := s, bits := bits } : ScalarVal).wf = true := by
      dsimp only [ScalarVal.wf]; rw [h_tr, beq_self_eq_true]
    have h_lcv : checkVal (.scalar ⟨w, s, bits⟩) (.int w s) = true := by
      dsimp only [checkVal, Val.ty?]
      rw [h_lwf, ite_true_eq]
      dsimp only [MirTy.beq]
      rw [IntWidth.beq_refl]; cases s <;> rfl
    have h_rwf : ({ width := w, signed := s, bits := caseBits } : ScalarVal).wf = true := by
      dsimp only [ScalarVal.wf]; rw [h_ceq, beq_self_eq_true]
    have h_rcv : checkVal (.scalar ⟨w, s, caseBits⟩) (.int w s) = true := by
      dsimp only [checkVal, Val.ty?]
      rw [h_rwf, ite_true_eq]
      dsimp only [MirTy.beq]
      rw [IntWidth.beq_refl]; cases s <;> rfl
    have h_bin := scalarOps_binary_ref_eq rp c .eq (.int w s) (.int w s)
      (.scalar ⟨w, s, bits⟩) (.scalar ⟨w, s, caseBits⟩) st h_lcv rfl h_rcv rfl
      (resolveTy_tyIdFor_int rp.types w s)
    have h_ev : evalBinOp .eq (.scalar ⟨w, s, bits⟩) (.scalar ⟨w, s, caseBits⟩) =
        .ok (.bool (truncateBits w bits == truncateBits w caseBits)) := by
      dsimp only [evalBinOp]
      rw [IntWidth.beq_refl, beq_self_eq_true, Bool.and_self]
      change Except.ok (Val.bool
        (decodeScalar { width := w, signed := s, bits := bits } ==
         decodeScalar { width := w, signed := s, bits := caseBits })) = _
      rw [decodeScalar_beq_eq]
    rw [h_ev] at h_bin
    let ⟨resTy, h_res_cv, _, h_ok_bin⟩ := h_bin
    have h_rty : resTy = .bool := by
      dsimp only [checkVal, Val.ty?] at h_res_cv
      exact (MirTy.eq_of_beq h_res_cv).symm
    subst h_rty
    dsimp only [res, h, val, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
    rw [h_from]
    dsimp only [Except.mapError]
    rw [eStateM_bind_pure]
    dsimp only [toMiriBinOp, valToMiriImmediate] at h_ok_bin
    rw [eStateM_bind_ok h_ok_bin]
    cases (truncateBits w bits == truncateBits w caseBits) <;> rfl

private theorem scalarOps_classify_bool' (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify c
        (tyIdFor rp.types .bool) st = .ok .boolean st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
    Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refScalarLeaves]
  rw [resolveTy_tyIdFor_of_aux (code := 0) rfl]

private theorem eStateM_bind_congr {ε σ α β : Type}
    {x y : EStateM ε σ α} {f g : α → EStateM ε σ β} {s : σ}
    (hx : x s = y s) (hf : ∀ a s', f a s' = g a s') :
    EStateM.bind x f s = EStateM.bind y g s := by
  dsimp only [EStateM.bind]
  rw [hx]
  cases y s with
  | error _ _ => rfl
  | ok a s' => exact hf a s'

private theorem compareSwitchCase_bool_ref_eq (rp : RefProg) (c : Choice)
    (b : Bool) (caseBits : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    let h := refExecCfg rp
    let val : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromBool b), refLocalLayoutForTy rp.types .bool⟩
    let res : Miri.Interpreter.StepResult
        (Miri.Interpreter.MachineHooks.State Unit RefUser) Bool :=
      Miri.Interpreter.MachineHooks.run
        (EStateM.bind
          (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
              (BitVec.ofNat 128 caseBits.toNat) val.layout.layout.size).mapError
              Miri.Interpreter.ScalarOps.scalarError with
           | .ok v => EStateM.pure v | .error e => EStateM.throw e)
          (fun caseScalar =>
            EStateM.bind
              (Miri.Interpreter.ScalarOps.binary
                (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
                val ⟨.scalar caseScalar, val.layout⟩)
              (fun result =>
                EStateM.bind
                  (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                   | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                  (fun sc =>
                    match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                    | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
        st
    match evalConstLit .bool (.scalar caseBits) with
    | .error k =>
      ∃ err, res = (st, .error err) ∧ stepErrorFaultKind err = some k
    | .ok (.bool cb) =>
      res = (st, .ok (b == cb))
    | .ok _ => False := by
  intro h val res
  have h_from :
      Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
        (BitVec.ofNat 128 caseBits.toNat) val.layout.layout.size =
      if truncateBits .i8 caseBits != caseBits then
        .error (.scalarInt (.integerConversionOverflow caseBits.toNat))
      else
        .ok (.fromScalarInt (miriScalar .i8 caseBits)) := by
    rw [bitVec_ofNat_toNat_128]
    have h_sz : val.layout.layout.size = toMiriSize .i8 := rfl
    rw [h_sz]
    dsimp only [Miri.Memory.Scalar.fromUInt]
    rw [tryFromUInt_eq_truncateFromUInt, truncateFromUInt_eq_miriScalar .i8 caseBits]
    cases h_ne : (truncateBits .i8 caseBits != caseBits) with
    | true => rfl
    | false => rfl
  dsimp only [evalConstLit]
  cases h_ne : (truncateBits .i8 caseBits != caseBits) with
  | true =>
    rw [h_ne] at h_from
    dsimp only [ite_true_eq] at h_from
    dsimp only [ite_true_eq]
    refine ⟨Miri.Interpreter.ScalarOps.scalarError (.scalarInt (.integerConversionOverflow caseBits.toNat)), ?_, rfl⟩
    dsimp only [res, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
    rw [h_from]
    rfl
  | false =>
    rw [h_ne] at h_from
    dsimp only [ite_false_eq] at h_from
    dsimp only [ite_false_eq]
    have h_step_bin :
        Miri.Interpreter.ScalarOps.binary
          (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
          val ⟨.scalar (.fromScalarInt (miriScalar .i8 caseBits)), val.layout⟩ st =
        let v := UInt8.ofNat (truncateBits .i8 caseBits).toNat
        if v == 0 then
          .ok ⟨.scalar (.fromBool (b == false)), refLocalLayoutForTy rp.types .bool⟩ st
        else if v == 1 then
          .ok ⟨.scalar (.fromBool (b == true)), refLocalLayoutForTy rp.types .bool⟩ st
        else
          .error (Miri.Interpreter.ScalarOps.scalarError (.scalarInt (.invalidBool v))) st := by
      dsimp only [Miri.Interpreter.ScalarOps.binary, bind, Bind.bind, val]
      change (EStateM.bind
        ((Miri.Interpreter.ExecutionMachine.scalarHooks h).classify c (tyIdFor rp.types .bool))
        _ st) = _
      rw [eStateM_bind_ok (scalarOps_classify_bool' rp c st)]
      dsimp only
      change (EStateM.bind
        (if (tyIdFor rp.types .bool == tyIdFor rp.types .bool) = true then
          EStateM.pure ()
        else EStateM.throw (StepError.invalidProgram "asymmetric scalar operand types")) _ st) = _
      rw [beq_self_eq_true, ite_true_eq, eStateM_bind_pure]
      have h_r_tobool :
          (Miri.Memory.Scalar.fromScalarInt (Prov := Miri.Memory.Provenance)
            (miriScalar .i8 caseBits)).toBool =
          let v := UInt8.ofNat (truncateBits .i8 caseBits).toNat
          if v == 0 then .ok false
          else if v == 1 then .ok true
          else .error (.scalarInt (.invalidBool v)) := by
        dsimp only [Miri.Memory.Scalar.toBool, Miri.Memory.Scalar.toUInt8,
          Miri.Memory.Scalar.toUInt, Miri.Memory.Scalar.toBits,
          Miri.Memory.Scalar.toScalarInt, Miri.Memory.Scalar.tryToScalarInt,
          Miri.Memory.Scalar.fromScalarInt, Miri.Memory.ScalarInt.tryToBool,
          Miri.Memory.ScalarInt.toUInt8, bind, Bind.bind, Except.bind,
          pure, Pure.pure, Except.pure]
        have h_u8 :
            (miriScalar .i8 caseBits).toBits (Miri.ABI.Size.ofBytes 1) =
              .ok (truncateBits .i8 caseBits) :=
          miriScalar_toUInt .i8 caseBits
        rw [h_u8]
        have h10 : ((Miri.ABI.Size.ofBytes 1).bytes == 0) = false := rfl
        rw [h10, ite_false_eq]
        dsimp only [Except.mapError]
        cases h0 : (UInt8.ofNat (truncateBits .i8 caseBits).toNat == 0) with
        | true => simp only [ite_true]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases h1 : (UInt8.ofNat (truncateBits .i8 caseBits).toNat == 1) with
          | true => simp only [ite_true]
          | false => simp only [Bool.false_eq_true, ite_false]; rfl
      cases b with
      | false =>
        change (EStateM.bind (EStateM.pure _) _ st) = _
        rw [eStateM_bind_pure]
        change (EStateM.bind (EStateM.pure _) _ st) = _
        rw [eStateM_bind_pure]
        change (EStateM.bind (EStateM.pure false) _ st) = _
        rw [eStateM_bind_pure]
        rw [h_r_tobool]
        dsimp only
        cases h0 : (UInt8.ofNat (truncateBits .i8 caseBits).toNat == 0) with
        | true => simp only [ite_true]; rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases h1 : (UInt8.ofNat (truncateBits .i8 caseBits).toNat == 1) with
          | true => simp only [ite_true]; rfl
          | false => simp only [Bool.false_eq_true, ite_false]; rfl
      | true =>
        change (EStateM.bind (EStateM.pure _) _ st) = _
        rw [eStateM_bind_pure]
        change (EStateM.bind (EStateM.pure _) _ st) = _
        rw [eStateM_bind_pure]
        change (EStateM.bind (EStateM.pure true) _ st) = _
        rw [eStateM_bind_pure]
        rw [h_r_tobool]
        dsimp only
        cases h0 : (UInt8.ofNat (truncateBits .i8 caseBits).toNat == 0) with
        | true => simp only [ite_true]; rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases h1 : (UInt8.ofNat (truncateBits .i8 caseBits).toNat == 1) with
          | true => simp only [ite_true]; rfl
          | false => simp only [Bool.false_eq_true, ite_false]; rfl
    dsimp only [res, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
    rw [h_from]
    dsimp only [Except.mapError]
    rw [eStateM_bind_pure]
    cases h0 : (UInt8.ofNat (truncateBits .i8 caseBits).toNat == 0) with
    | true =>
      dsimp only at h_step_bin
      rw [h0, ite_true_eq] at h_step_bin
      dsimp only [ite_true_eq]
      rw [eStateM_bind_ok h_step_bin]
      cases b <;> rfl
    | false =>
      dsimp only at h_step_bin
      rw [h0, ite_false_eq] at h_step_bin
      dsimp only [ite_false_eq]
      cases h1 : (UInt8.ofNat (truncateBits .i8 caseBits).toNat == 1) with
      | true =>
        rw [h1, ite_true_eq] at h_step_bin
        dsimp only [ite_true_eq]
        rw [eStateM_bind_ok h_step_bin]
        cases b <;> rfl
      | false =>
        rw [h1, ite_false_eq] at h_step_bin
        dsimp only [ite_false_eq]
        rw [eStateM_bind_err h_step_bin]
        exact ⟨_, rfl, rfl⟩

private theorem forIn_list_map_congr {α β σ : Type} (l : List α) (init : σ)
    (m : α → β) (f g : β → σ → Id (ForInStep σ))
    (h : ∀ x s, f (m x) s = g (m x) s) :
    forIn (m := Id) (l.map m) init f = forIn (m := Id) (l.map m) init g := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    rw [List.map_cons, List.forIn_cons, List.forIn_cons, h]
    cases g (m a) init with
    | done s => rfl
    | yield s => exact ih s

private theorem evalConstLit_bool_scalar_is_bool (bits : BitVec 128) (v : Val)
    (h : evalConstLit .bool (.scalar bits) = .ok v) :
    ∃ cb : Bool, v = .bool cb := by
  dsimp only [evalConstLit] at h
  cases h1 : (truncateBits .i8 bits != bits) with
  | true => simp [h1] at h
  | false =>
    simp only [h1, Bool.false_eq_true, ite_false] at h
    cases h2 : (UInt8.ofNat (truncateBits .i8 bits).toNat == 0) with
    | true =>
      simp only [h2, ite_true] at h
      injection h with hv
      exact ⟨false, hv.symm⟩
    | false =>
      simp only [h2, Bool.false_eq_true, ite_false] at h
      cases h3 : (UInt8.ofNat (truncateBits .i8 bits).toNat == 1) with
      | true =>
        simp only [h3, ite_true] at h
        injection h with hv
        exact ⟨true, hv.symm⟩
      | false => simp [h3] at h

private theorem evalSwitchBranches_error_eq_unsupported (w : IntWidth)
    (bits : BitVec 128) (otherwise : BasicBlockId)
    (branches : List (BitVec 128 × BasicBlockId)) (k : FaultKind)
    (h : evalSwitchBranches w bits otherwise branches = .error k) :
    k = .unsupported := by
  induction branches with
  | nil => dsimp only [evalSwitchBranches] at h; cases h
  | cons hd rest ih =>
    cases hd with
    | mk cb tgt =>
      dsimp only [evalSwitchBranches] at h
      cases h1 : (truncateBits w cb != cb) with
      | true => simp [h1] at h; exact h.symm
      | false =>
        simp only [h1, Bool.false_eq_true, ite_false] at h
        cases h2 : (truncateBits w bits == truncateBits w cb) with
        | true => simp [h2] at h
        | false =>
          simp only [h2, Bool.false_eq_true, ite_false] at h
          exact ih h

private theorem switchInt_forIn_cons {st : MiriStepState}
    (cmp : Nat → MiriStepState → Miri.Interpreter.StepResult MiriStepState Bool)
    (caseBits : BitVec 128) (target otherwise : BasicBlockId)
    (rest : List (BitVec 128 × BasicBlockId)) :
    forIn (m := Id)
      (((caseBits, target) :: rest).map
        (fun b => Miri.MIR.SwitchTarget.Case b.1.toNat b.2))
      ((none : Option (Miri.Interpreter.StepResult MiriStepState Unit)),
        st, otherwise)
      (fun case __s =>
        have __s := __s.snd
        have state := __s.fst
        have target := __s.snd
        match case with
        | Miri.MIR.SwitchTarget.Case bits block =>
          match cmp bits state with
          | (next, comparison) =>
            have state := next
            match comparison with
            | Except.error error =>
              pure (ForInStep.done
                (some (state, Except.error error), state, target))
            | Except.ok true =>
              have target := block
              pure (ForInStep.done (none, state, target))
            | Except.ok false =>
              pure (ForInStep.yield (none, state, target))) =
    match cmp caseBits.toNat st with
    | (next, Except.error error) =>
      (some (next, Except.error error), next, otherwise)
    | (next, Except.ok true) => (none, next, target)
    | (next, Except.ok false) =>
      forIn (m := Id)
        (rest.map (fun b => Miri.MIR.SwitchTarget.Case b.1.toNat b.2))
        ((none : Option (Miri.Interpreter.StepResult MiriStepState Unit)),
          next, otherwise)
        (fun case __s =>
          have __s := __s.snd
          have state := __s.fst
          have target := __s.snd
          match case with
          | Miri.MIR.SwitchTarget.Case bits block =>
            match cmp bits state with
            | (next, comparison) =>
              have state := next
              match comparison with
              | Except.error error =>
                pure (ForInStep.done
                  (some (state, Except.error error), state, target))
              | Except.ok true =>
                have target := block
                pure (ForInStep.done (none, state, target))
              | Except.ok false =>
                pure (ForInStep.yield (none, state, target))) := by
  rw [List.map_cons, List.forIn_cons]
  dsimp only [Bind.bind, Pure.pure, Id.run]
  cases cmp caseBits.toNat st with
  | mk next comparison =>
    cases comparison with
    | error _ => rfl
    | ok flag => cases flag <;> rfl

private theorem switchInt_forIn_scalar (rp : RefProg) (c : Choice)
    (st : MiriStepState) (w : IntWidth) (s : Bool) (bits : BitVec 128)
    (otherwise : BasicBlockId) (branches : List (BitVec 128 × BasicBlockId))
    (h_tr : truncateBits w bits = bits) :
    let h := refExecCfg rp
    let val : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromScalarInt (miriScalar w bits)),
        refLocalLayoutForTy rp.types (.int w s)⟩
    let cmp : Nat → MiriStepState → Miri.Interpreter.StepResult MiriStepState Bool :=
      fun caseNat state =>
        Miri.Interpreter.MachineHooks.run
          (EStateM.bind
            (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                (BitVec.ofNat 128 caseNat) val.layout.layout.size).mapError
                Miri.Interpreter.ScalarOps.scalarError with
             | .ok v => EStateM.pure v | .error e => EStateM.throw e)
            (fun caseScalar =>
              EStateM.bind
                (Miri.Interpreter.ScalarOps.binary
                  (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
                  val ⟨.scalar caseScalar, val.layout⟩)
                (fun result =>
                  EStateM.bind
                    (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                     | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                    (fun sc =>
                      match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                      | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
          state
    let loopRes :=
      forIn (m := Id)
        (branches.map (fun b => Miri.MIR.SwitchTarget.Case b.1.toNat b.2))
        ((none : Option (Miri.Interpreter.StepResult MiriStepState Unit)),
          st, otherwise)
        (fun case __s =>
          have __s := __s.snd
          have state := __s.fst
          have target := __s.snd
          match case with
          | Miri.MIR.SwitchTarget.Case bits block =>
            match cmp bits state with
            | (next, comparison) =>
              have state := next
              match comparison with
              | Except.error error =>
                pure (ForInStep.done
                  (some (state, Except.error error), state, target))
              | Except.ok true =>
                have target := block
                pure (ForInStep.done (none, state, target))
              | Except.ok false =>
                pure (ForInStep.yield (none, state, target)))
    match evalSwitchBranches w bits otherwise branches with
    | .error k =>
      ∃ err, loopRes = (some (st, .error err), st, otherwise) ∧
        stepErrorFaultKind err = some k
    | .ok target =>
      loopRes = (none, st, target) := by
  intro h val cmp
  induction branches with
  | nil =>
    dsimp only [evalSwitchBranches]
    rw [List.map_nil, List.forIn_nil]
    rfl
  | cons hd rest ih =>
    cases hd with
    | mk caseBits target =>
      dsimp only
      rw [switchInt_forIn_cons (cmp := cmp)]
      have h_cmp := compareSwitchCase_scalar_ref_eq rp c w s bits caseBits st h_tr
      dsimp only [evalSwitchBranches]
      cases h_ne : (truncateBits w caseBits != caseBits) with
      | true =>
        rw [h_ne] at h_cmp
        dsimp only [ite_true_eq] at h_cmp
        dsimp only [ite_true_eq]
        let ⟨err, h_err, h_fk⟩ := h_cmp
        dsimp only [cmp]
        rw [h_err]
        exact ⟨err, rfl, h_fk⟩
      | false =>
        rw [h_ne] at h_cmp
        dsimp only [ite_false_eq] at h_cmp
        dsimp only [ite_false_eq]
        dsimp only [cmp]
        rw [h_cmp]
        cases (truncateBits w bits == truncateBits w caseBits) with
        | true => rfl
        | false => exact ih

private theorem switchInt_forIn_bool (rp : RefProg) (c : Choice)
    (st : MiriStepState) (b : Bool) (otherwise : BasicBlockId)
    (branches : List (BitVec 128 × BasicBlockId)) :
    let h := refExecCfg rp
    let val : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromBool b), refLocalLayoutForTy rp.types .bool⟩
    let cmp : Nat → MiriStepState → Miri.Interpreter.StepResult MiriStepState Bool :=
      fun caseNat state =>
        Miri.Interpreter.MachineHooks.run
          (EStateM.bind
            (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                (BitVec.ofNat 128 caseNat) val.layout.layout.size).mapError
                Miri.Interpreter.ScalarOps.scalarError with
             | .ok v => EStateM.pure v | .error e => EStateM.throw e)
            (fun caseScalar =>
              EStateM.bind
                (Miri.Interpreter.ScalarOps.binary
                  (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
                  val ⟨.scalar caseScalar, val.layout⟩)
                (fun result =>
                  EStateM.bind
                    (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                     | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                    (fun sc =>
                      match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                      | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
          state
    let loopRes :=
      forIn (m := Id)
        (branches.map (fun b => Miri.MIR.SwitchTarget.Case b.1.toNat b.2))
        ((none : Option (Miri.Interpreter.StepResult MiriStepState Unit)),
          st, otherwise)
        (fun case __s =>
          have __s := __s.snd
          have state := __s.fst
          have target := __s.snd
          match case with
          | Miri.MIR.SwitchTarget.Case bits block =>
            match cmp bits state with
            | (next, comparison) =>
              have state := next
              match comparison with
              | Except.error error =>
                pure (ForInStep.done
                  (some (state, Except.error error), state, target))
              | Except.ok true =>
                have target := block
                pure (ForInStep.done (none, state, target))
              | Except.ok false =>
                pure (ForInStep.yield (none, state, target)))
    match evalBoolSwitchBranches b otherwise branches with
    | .error k =>
      ∃ err, loopRes = (some (st, .error err), st, otherwise) ∧
        stepErrorFaultKind err = some k
    | .ok target =>
      loopRes = (none, st, target) := by
  intro h val cmp
  induction branches with
  | nil =>
    dsimp only [evalBoolSwitchBranches]
    rw [List.map_nil, List.forIn_nil]
    rfl
  | cons hd rest ih =>
    cases hd with
    | mk caseBits target =>
      dsimp only
      rw [switchInt_forIn_cons (cmp := cmp)]
      have h_cmp := compareSwitchCase_bool_ref_eq rp c b caseBits st
      dsimp only [evalBoolSwitchBranches]
      cases h_cl : evalConstLit .bool (.scalar caseBits) with
      | error k =>
        rw [h_cl] at h_cmp
        let ⟨err, h_err, h_fk⟩ := h_cmp
        dsimp only [cmp]
        rw [h_err]
        exact ⟨err, rfl, h_fk⟩
      | ok v =>
        let ⟨cb, h_cb⟩ := evalConstLit_bool_scalar_is_bool caseBits v h_cl
        subst h_cb
        rw [h_cl] at h_cmp
        dsimp only [cmp]
        rw [h_cmp]
        cases cb <;> cases b
        · rfl
        · exact ih
        · exact ih
        · rfl

private theorem scalar_toChar_miriScalar_i32 (bits : BitVec 128)
    (h_tr : truncateBits .i32 bits = bits) :
    (Miri.Memory.Scalar.fromScalarInt (Prov := Miri.Memory.Provenance)
      (miriScalar .i32 bits)).toChar =
    if isUnicodeScalar bits.toNat then .ok (Char.ofNat bits.toNat)
    else .error (.scalarInt (.invalidChar (UInt32.ofNat bits.toNat))) := by
  dsimp only [Miri.Memory.Scalar.toChar, Miri.Memory.Scalar.toScalarInt,
    Miri.Memory.Scalar.tryToScalarInt, Miri.Memory.Scalar.fromScalarInt,
    bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
  rw [miriScalar_i32_toChar h_tr]
  cases isUnicodeScalar bits.toNat <;> rfl

private theorem char_beq_eq_nat_beq (a b : Char) :
    (a == b) = Nat.beq a.toNat b.toNat := by
  cases h : Nat.beq a.toNat b.toNat with
  | true =>
    have h_eq : a = b :=
      Char.ext (UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h))
    rw [h_eq]; exact beq_self_eq_true b
  | false =>
    apply beq_false_of_ne
    intro h_eq
    rw [h_eq, Nat.beq_refl] at h
    cases h

private theorem scalarOps_classify_char' (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types .char) = some .char) :
    (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify c
        (tyIdFor rp.types .char) st = .ok .character st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
    Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refScalarLeaves]
  rw [h_res]

private theorem compareSwitchCase_char_ref_eq (rp : RefProg) (c : Choice)
    (ch : Char) (caseBits : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types .char) = some .char) :
    let h := refExecCfg rp
    let val : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromChar ch), refLocalLayoutForTy rp.types .char⟩
    let res : Miri.Interpreter.StepResult
        (Miri.Interpreter.MachineHooks.State Unit RefUser) Bool :=
      Miri.Interpreter.MachineHooks.run
        (EStateM.bind
          (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
              (BitVec.ofNat 128 caseBits.toNat) val.layout.layout.size).mapError
              Miri.Interpreter.ScalarOps.scalarError with
           | .ok v => EStateM.pure v | .error e => EStateM.throw e)
          (fun caseScalar =>
            EStateM.bind
              (Miri.Interpreter.ScalarOps.binary
                (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
                val ⟨.scalar caseScalar, val.layout⟩)
              (fun result =>
                EStateM.bind
                  (match result.imm.toScalar.mapError
                      Miri.Interpreter.ScalarOps.immediateError with
                   | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                  (fun sc =>
                    match sc.toBool.mapError
                        Miri.Interpreter.ScalarOps.scalarError with
                    | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
        st
    match evalConstLit .char (.scalar caseBits) with
    | .error k =>
      ∃ err, res = (st, .error err) ∧ stepErrorFaultKind err = some k
    | .ok (.char cc) =>
      res = (st, .ok (Nat.beq ch.toNat cc.toNat))
    | .ok _ => False := by
  intro h val res
  have h_from :
      Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
        (BitVec.ofNat 128 caseBits.toNat) val.layout.layout.size =
      if truncateBits .i32 caseBits != caseBits then
        .error (.scalarInt (.integerConversionOverflow caseBits.toNat))
      else
        .ok (.fromScalarInt (miriScalar .i32 caseBits)) := by
    rw [bitVec_ofNat_toNat_128]
    have h_sz : val.layout.layout.size = toMiriSize .i32 := rfl
    rw [h_sz]
    dsimp only [Miri.Memory.Scalar.fromUInt]
    rw [tryFromUInt_eq_truncateFromUInt,
      truncateFromUInt_eq_miriScalar .i32 caseBits]
    cases (truncateBits .i32 caseBits != caseBits) <;> rfl
  dsimp only [evalConstLit]
  cases h_ne : (truncateBits .i32 caseBits != caseBits) with
  | true =>
    rw [h_ne] at h_from
    dsimp only [ite_true_eq] at h_from
    dsimp only [ite_true_eq]
    refine ⟨Miri.Interpreter.ScalarOps.scalarError
      (.scalarInt (.integerConversionOverflow caseBits.toNat)), ?_, rfl⟩
    dsimp only [res, Miri.Interpreter.MachineHooks.run,
      Miri.Interpreter.Call.run]
    rw [h_from]
    rfl
  | false =>
    rw [h_ne] at h_from
    dsimp only [ite_false_eq] at h_from
    dsimp only [ite_false_eq]
    have h_tr := truncateBits_eq_of_beq_false h_ne
    have h_rc := scalar_toChar_miriScalar_i32 caseBits h_tr
    have h_step_bin :
        Miri.Interpreter.ScalarOps.binary
          (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
          val ⟨.scalar (.fromScalarInt (miriScalar .i32 caseBits)),
            val.layout⟩ st =
        if isUnicodeScalar caseBits.toNat then
          .ok ⟨.scalar (.fromBool (ch == Char.ofNat caseBits.toNat)),
            refLocalLayoutForTy rp.types .bool⟩ st
        else
          .error (Miri.Interpreter.ScalarOps.scalarError
            (.scalarInt (.invalidChar (UInt32.ofNat caseBits.toNat)))) st := by
      dsimp only [Miri.Interpreter.ScalarOps.binary, bind, Bind.bind, val]
      change (EStateM.bind
        ((Miri.Interpreter.ExecutionMachine.scalarHooks h).classify c
          (tyIdFor rp.types .char))
        _ st) = _
      rw [eStateM_bind_ok (scalarOps_classify_char' rp c st h_res)]
      dsimp only
      change (EStateM.bind
        (if (tyIdFor rp.types .char == tyIdFor rp.types .char) = true then
          EStateM.pure ()
        else EStateM.throw
          (StepError.invalidProgram "asymmetric scalar operand types"))
        _ st) = _
      rw [beq_self_eq_true, ite_true_eq, eStateM_bind_pure]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      rw [scalar_toChar_fromChar, h_rc]
      cases isUnicodeScalar caseBits.toNat <;> rfl
    dsimp only [res, Miri.Interpreter.MachineHooks.run,
      Miri.Interpreter.Call.run]
    rw [h_from]
    dsimp only [Except.mapError]
    rw [eStateM_bind_pure]
    cases h_u : isUnicodeScalar caseBits.toNat with
    | false =>
      rw [h_u, ite_false_eq] at h_step_bin
      dsimp only [ite_false_eq]
      rw [eStateM_bind_err h_step_bin]
      exact ⟨_, rfl, rfl⟩
    | true =>
      rw [h_u, ite_true_eq] at h_step_bin
      dsimp only [ite_true_eq]
      rw [eStateM_bind_ok h_step_bin, char_beq_eq_nat_beq]
      cases Nat.beq ch.toNat (Char.ofNat caseBits.toNat).toNat <;> rfl

private theorem scalar_fromUInt_toMiriSize (w : IntWidth) (v : BitVec 128) :
    Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance) v
        (toMiriSize w) =
      if truncateBits w v != v then
        .error (.scalarInt (.integerConversionOverflow v.toNat))
      else
        .ok (.fromScalarInt (miriScalar w v)) := by
  dsimp only [Miri.Memory.Scalar.fromUInt]
  rw [tryFromUInt_eq_truncateFromUInt, truncateFromUInt_eq_miriScalar w v]
  cases (truncateBits w v != v) <;> rfl

private theorem scalar_fromUInt_pair_err_unsupported (rp : RefProg)
    (w : IntWidth) (s : Bool) (v : BitVec 128) (e : ScalarError)
    (h : Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance) v
        (refLocalLayoutForTy rp.types (.tuple [.int w s, .bool])).layout.size =
      .error e) :
    stepErrorFaultKind (Miri.Interpreter.ScalarOps.scalarError e) =
      some .unsupported := by
  have h_gen : ∀ w' : IntWidth,
      Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance) v
          (toMiriSize w') = .error e →
      stepErrorFaultKind (Miri.Interpreter.ScalarOps.scalarError e) =
        some .unsupported := by
    intro w' h'
    rw [scalar_fromUInt_toMiriSize] at h'
    cases h_ne : (truncateBits w' v != v) with
    | true =>
      rw [h_ne, ite_true_eq] at h'
      injection h' with h_e
      rw [← h_e]
      rfl
    | false =>
      rw [h_ne, ite_false_eq] at h'
      cases h'
  cases w with
  | i8 => exact h_gen .i16 h
  | i16 => exact h_gen .i32 h
  | i32 => exact h_gen .i64 h
  | i64 => exact h_gen .i128 h
  | isize => exact h_gen .i128 h
  | i128 =>
    have h32 : Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance) v
        (Miri.ABI.Size.ofBytes 32) =
        .error (.scalarInt (.sizeTooLarge (Miri.ABI.Size.ofBytes 32))) := rfl
    have h_sz : (refLocalLayoutForTy rp.types
        (.tuple [.int .i128 s, .bool])).layout.size =
        Miri.ABI.Size.ofBytes 32 := rfl
    rw [h_sz, h32] at h
    injection h with h_e
    rw [← h_e]
    rfl

private theorem scalarOps_classify_pair' (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (w : IntWidth) (s : Bool)
    (h_res : resolveTy rp.types (tyIdFor rp.types (.tuple [.int w s, .bool])) =
      some (.tuple [.int w s, .bool])) :
    (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify c
        (tyIdFor rp.types (.tuple [.int w s, .bool])) st =
      .error (.invalidProgram "non-scalar operand type") st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
    Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refScalarLeaves]
  rw [h_res]

private theorem compareSwitchCase_pair_ref_eq (rp : RefProg) (c : Choice)
    (w : IntWidth) (s : Bool) (bits : BitVec 128) (b : Bool) (caseNat : Nat)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types (.tuple [.int w s, .bool])) =
      some (.tuple [.int w s, .bool])) :
    let h := refExecCfg rp
    let val : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalarPair (.fromScalarInt (miriScalar w bits)) (.fromBool b),
        refLocalLayoutForTy rp.types (.tuple [.int w s, .bool])⟩
    let res : Miri.Interpreter.StepResult
        (Miri.Interpreter.MachineHooks.State Unit RefUser) Bool :=
      Miri.Interpreter.MachineHooks.run
        (EStateM.bind
          (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
              (BitVec.ofNat 128 caseNat) val.layout.layout.size).mapError
              Miri.Interpreter.ScalarOps.scalarError with
           | .ok v => EStateM.pure v | .error e => EStateM.throw e)
          (fun caseScalar =>
            EStateM.bind
              (Miri.Interpreter.ScalarOps.binary
                (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
                val ⟨.scalar caseScalar, val.layout⟩)
              (fun result =>
                EStateM.bind
                  (match result.imm.toScalar.mapError
                      Miri.Interpreter.ScalarOps.immediateError with
                   | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                  (fun sc =>
                    match sc.toBool.mapError
                        Miri.Interpreter.ScalarOps.scalarError with
                    | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
        st
    ∃ err, res = (st, .error err) ∧ stepErrorFaultKind err = some .unsupported := by
  intro h val res
  dsimp only [res, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
  cases h_fu : Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
      (BitVec.ofNat 128 caseNat) val.layout.layout.size with
  | error e =>
    refine ⟨Miri.Interpreter.ScalarOps.scalarError e, rfl,
      scalar_fromUInt_pair_err_unsupported rp w s _ e h_fu⟩
  | ok caseScalar =>
    dsimp only [Except.mapError]
    rw [eStateM_bind_pure]
    have h_bin :
        Miri.Interpreter.ScalarOps.binary
          (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
          val ⟨.scalar caseScalar, val.layout⟩ st =
        .error (.invalidProgram "non-scalar operand type") st := by
      dsimp only [Miri.Interpreter.ScalarOps.binary, bind, Bind.bind, val]
      change (EStateM.bind
        ((Miri.Interpreter.ExecutionMachine.scalarHooks h).classify c
          (tyIdFor rp.types (.tuple [.int w s, .bool])))
        _ st) = _
      rw [eStateM_bind_err (scalarOps_classify_pair' rp c st w s h_res)]
    rw [eStateM_bind_err h_bin]
    exact ⟨_, rfl, rfl⟩

private theorem switchInt_forIn_char (rp : RefProg) (c : Choice)
    (st : MiriStepState) (ch : Char) (otherwise : BasicBlockId)
    (branches : List (BitVec 128 × BasicBlockId))
    (h_res : resolveTy rp.types (tyIdFor rp.types .char) = some .char) :
    let h := refExecCfg rp
    let val : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromChar ch), refLocalLayoutForTy rp.types .char⟩
    let cmp : Nat → MiriStepState →
        Miri.Interpreter.StepResult MiriStepState Bool :=
      fun caseNat state =>
        Miri.Interpreter.MachineHooks.run
          (EStateM.bind
            (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                (BitVec.ofNat 128 caseNat) val.layout.layout.size).mapError
                Miri.Interpreter.ScalarOps.scalarError with
             | .ok v => EStateM.pure v | .error e => EStateM.throw e)
            (fun caseScalar =>
              EStateM.bind
                (Miri.Interpreter.ScalarOps.binary
                  (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
                  val ⟨.scalar caseScalar, val.layout⟩)
                (fun result =>
                  EStateM.bind
                    (match result.imm.toScalar.mapError
                        Miri.Interpreter.ScalarOps.immediateError with
                     | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                    (fun sc =>
                      match sc.toBool.mapError
                          Miri.Interpreter.ScalarOps.scalarError with
                      | .ok v => EStateM.pure v
                      | .error e => EStateM.throw e))))
          state
    let loopRes :=
      forIn (m := Id)
        (branches.map (fun b => Miri.MIR.SwitchTarget.Case b.1.toNat b.2))
        ((none : Option (Miri.Interpreter.StepResult MiriStepState Unit)),
          st, otherwise)
        (fun case __s =>
          have __s := __s.snd
          have state := __s.fst
          have target := __s.snd
          match case with
          | Miri.MIR.SwitchTarget.Case bits block =>
            match cmp bits state with
            | (next, comparison) =>
              have state := next
              match comparison with
              | Except.error error =>
                pure (ForInStep.done
                  (some (state, Except.error error), state, target))
              | Except.ok true =>
                have target := block
                pure (ForInStep.done (none, state, target))
              | Except.ok false =>
                pure (ForInStep.yield (none, state, target)))
    match evalCharSwitchBranches ch otherwise branches with
    | .error k =>
      ∃ err, loopRes = (some (st, .error err), st, otherwise) ∧
        stepErrorFaultKind err = some k
    | .ok target =>
      loopRes = (none, st, target) := by
  intro h val cmp
  induction branches with
  | nil =>
    dsimp only [evalCharSwitchBranches]
    rw [List.map_nil, List.forIn_nil]
    rfl
  | cons hd rest ih =>
    cases hd with
    | mk caseBits target =>
      dsimp only
      rw [switchInt_forIn_cons (cmp := cmp)]
      have h_cmp := compareSwitchCase_char_ref_eq rp c ch caseBits st h_res
      dsimp only [evalCharSwitchBranches]
      cases h_cl : evalConstLit .char (.scalar caseBits) with
      | error k =>
        rw [h_cl] at h_cmp
        let ⟨err, h_err, h_fk⟩ := h_cmp
        dsimp only [cmp]
        rw [h_err]
        exact ⟨err, rfl, h_fk⟩
      | ok v =>
        rw [h_cl] at h_cmp
        cases v with
        | char cc =>
          dsimp only [cmp]
          rw [h_cmp]
          cases Nat.beq ch.toNat cc.toNat
          · exact ih
          · rfl
        | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _ | rangeFrom _ | range _ _
        | optionVal _ | bool _
        | ordering _ | unit | enumVal _ _ | tuple _ | array _ | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
          exact False.elim h_cmp

private theorem switchInt_forIn_pair (rp : RefProg) (c : Choice)
    (st : MiriStepState) (w : IntWidth) (s : Bool) (bits : BitVec 128)
    (b : Bool) (otherwise : BasicBlockId)
    (branches : List (BitVec 128 × BasicBlockId))
    (h_res : resolveTy rp.types (tyIdFor rp.types (.tuple [.int w s, .bool])) =
      some (.tuple [.int w s, .bool])) :
    let h := refExecCfg rp
    let val : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalarPair (.fromScalarInt (miriScalar w bits)) (.fromBool b),
        refLocalLayoutForTy rp.types (.tuple [.int w s, .bool])⟩
    let cmp : Nat → MiriStepState →
        Miri.Interpreter.StepResult MiriStepState Bool :=
      fun caseNat state =>
        Miri.Interpreter.MachineHooks.run
          (EStateM.bind
            (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                (BitVec.ofNat 128 caseNat) val.layout.layout.size).mapError
                Miri.Interpreter.ScalarOps.scalarError with
             | .ok v => EStateM.pure v | .error e => EStateM.throw e)
            (fun caseScalar =>
              EStateM.bind
                (Miri.Interpreter.ScalarOps.binary
                  (Miri.Interpreter.ExecutionMachine.scalarHooks h) c .Eq
                  val ⟨.scalar caseScalar, val.layout⟩)
                (fun result =>
                  EStateM.bind
                    (match result.imm.toScalar.mapError
                        Miri.Interpreter.ScalarOps.immediateError with
                     | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                    (fun sc =>
                      match sc.toBool.mapError
                          Miri.Interpreter.ScalarOps.scalarError with
                      | .ok v => EStateM.pure v
                      | .error e => EStateM.throw e))))
          state
    let loopRes :=
      forIn (m := Id)
        (branches.map (fun b => Miri.MIR.SwitchTarget.Case b.1.toNat b.2))
        ((none : Option (Miri.Interpreter.StepResult MiriStepState Unit)),
          st, otherwise)
        (fun case __s =>
          have __s := __s.snd
          have state := __s.fst
          have target := __s.snd
          match case with
          | Miri.MIR.SwitchTarget.Case bits block =>
            match cmp bits state with
            | (next, comparison) =>
              have state := next
              match comparison with
              | Except.error error =>
                pure (ForInStep.done
                  (some (state, Except.error error), state, target))
              | Except.ok true =>
                have target := block
                pure (ForInStep.done (none, state, target))
              | Except.ok false =>
                pure (ForInStep.yield (none, state, target)))
    match branches with
    | [] => loopRes = (none, st, otherwise)
    | _ :: _ =>
      ∃ err, loopRes = (some (st, .error err), st, otherwise) ∧
        stepErrorFaultKind err = some .unsupported := by
  intro h val cmp
  cases branches with
  | nil =>
    dsimp only
    rw [List.map_nil, List.forIn_nil]
    rfl
  | cons hd rest =>
    cases hd with
    | mk caseBits target =>
      dsimp only
      rw [switchInt_forIn_cons (cmp := cmp)]
      let ⟨err, h_err, h_fk⟩ :=
        compareSwitchCase_pair_ref_eq rp c w s bits b caseBits.toNat st h_res
      dsimp only [cmp]
      rw [h_err]
      exact ⟨err, rfl, h_fk⟩

private theorem assertConditionTypesValid_cond_bool {body : Body}
    {bb : BasicBlock} {blockIdx : BasicBlockId} {slots slots1 : List LocalSlot}
    {amem amem1 : MemoryState} {cond : Operand} {expected : Bool}
    {msg : AssertKind} {target : BasicBlockId} {unwind : UnwindAction}
    {condVal : Val}
    (h_act : assertConditionTypesValid body = true)
    (h_bb : MirSemantics.getElem? body.basicBlocks blockIdx = some bb)
    (h_term : bb.terminator = .assert cond expected msg target unwind)
    (h_inv : SlotsMatchTys body.locals slots)
    (h_p : evalPrimitiveOperand body.locals slots amem cond =
      .ok (condVal, slots1, amem1)) :
    ∃ b : Bool, condVal = .bool b := by
  have h_bb_ok := list_all_mirGetElem? h_act h_bb
  rw [h_term] at h_bb_ok
  dsimp only [evalPrimitiveOperand] at h_p
  cases h_eos : evalOperandToSlot body.locals slots amem
      isPrimitiveReadableTy cond with
  | error _ => rw [h_eos] at h_p; cases h_p
  | ok tup =>
    cases tup with | mk ty rest =>
    cases rest with | mk optVal rest₂ =>
    cases rest₂ with | mk slots' mem' =>
    rw [h_eos] at h_p
    dsimp only at h_p
    cases h_pr : isPrimitiveReadableTy ty with
    | false => rw [h_pr] at h_p; cases h_p
    | true =>
      rw [h_pr] at h_p
      dsimp only [Bool.not, ite_false_eq] at h_p
      cases optVal with
      | none => cases h_p
      | some v =>
        injection h_p with htup
        injection htup with hv_eq _
        subst hv_eq
        let ⟨_, h_sm, _⟩ := evalOperandToSlot_slotsMatchTys h_inv h_eos
        have h_cv : checkVal v ty = true := h_sm
        have h_ty_bool : ty = .bool := by
          cases cond with
          | copy p =>
            dsimp only [evalOperandToSlot] at h_eos
            cases h_l : MirSemantics.getElem? body.locals p.localId with
            | none => rw [h_l] at h_eos; cases h_eos
            | some lt =>
              rw [h_l] at h_eos
              cases h_s : MirSemantics.getElem? slots p.localId with
              | none => rw [h_s] at h_eos; cases h_eos
              | some sl =>
                rw [h_s] at h_eos
                cases sl with
                | dead => cases h_eos
                | immediate _ =>
                  cases h_pe : p.projection.isEmpty with
                  | false => rw [h_pe] at h_eos; cases h_eos
                  | true =>
                    rw [h_pe] at h_eos
                    injection h_eos with h_e
                    injection h_e with h_teq _
                    dsimp only at h_bb_ok
                    rw [h_pe, h_l] at h_bb_ok
                    dsimp only at h_bb_ok
                    exact (MirTy.eq_of_beq h_bb_ok) ▸ h_teq.symm
                | indirect _ =>
                  cases h_pe : p.projection.isEmpty with
                  | false => rw [h_pe] at h_eos; cases h_eos
                  | true =>
                    rw [h_pe] at h_eos
                    dsimp only [Bool.not, ite_false_eq] at h_eos
                    cases h_ok : isPrimitiveReadableTy lt with
                    | false => rw [h_ok] at h_eos; cases h_eos
                    | true =>
                      rw [h_ok] at h_eos
                      dsimp only [Bool.not, ite_false_eq] at h_eos
                      cases h_ld : loadIndirect amem lt _ with
                      | error _ => rw [h_ld] at h_eos; cases h_eos
                      | ok _ =>
                        rw [h_ld] at h_eos
                        injection h_eos with h_e
                        injection h_e with h_teq _
                        dsimp only at h_bb_ok
                        rw [h_pe, h_l] at h_bb_ok
                        dsimp only at h_bb_ok
                        exact (MirTy.eq_of_beq h_bb_ok) ▸ h_teq.symm
                | partialTuple _ | movedEnumDiscr _ => cases h_eos
          | move p =>
            dsimp only [evalOperandToSlot] at h_eos
            cases h_l : MirSemantics.getElem? body.locals p.localId with
            | none => rw [h_l] at h_eos; cases h_eos
            | some lt =>
              rw [h_l] at h_eos
              cases h_s : MirSemantics.getElem? slots p.localId with
              | none => rw [h_s] at h_eos; cases h_eos
              | some sl =>
                rw [h_s] at h_eos
                cases sl with
                | dead => cases h_eos
                | immediate _ =>
                  cases h_pe : p.projection.isEmpty with
                  | false => rw [h_pe] at h_eos; cases h_eos
                  | true =>
                    rw [h_pe] at h_eos
                    dsimp only [Bool.not, ite_false_eq] at h_eos
                    cases h_st : MirSemantics.setElem? slots p.localId
                        (liveUninitSlot lt) with
                    | none => rw [h_st] at h_eos; cases h_eos
                    | some _ =>
                      rw [h_st] at h_eos
                      injection h_eos with h_e
                      injection h_e with h_teq _
                      dsimp only at h_bb_ok
                      rw [h_pe, h_l] at h_bb_ok
                      dsimp only at h_bb_ok
                      exact (MirTy.eq_of_beq h_bb_ok) ▸ h_teq.symm
                | indirect _ =>
                  cases h_pe : p.projection.isEmpty with
                  | false => rw [h_pe] at h_eos; cases h_eos
                  | true =>
                    rw [h_pe] at h_eos
                    dsimp only [Bool.not, ite_false_eq] at h_eos
                    cases h_ok : isPrimitiveReadableTy lt with
                    | false => rw [h_ok] at h_eos; cases h_eos
                    | true =>
                      rw [h_ok] at h_eos
                      dsimp only [Bool.not, ite_false_eq] at h_eos
                      cases h_ld : loadIndirect amem lt _ with
                      | error _ => rw [h_ld] at h_eos; cases h_eos
                      | ok _ =>
                        rw [h_ld] at h_eos
                        dsimp only at h_eos
                        cases h_di : deinitIndirect amem lt _ with
                        | error _ => rw [h_di] at h_eos; cases h_eos
                        | ok _ =>
                          rw [h_di] at h_eos
                          injection h_eos with h_e
                          injection h_e with h_teq _
                          dsimp only at h_bb_ok
                          rw [h_pe, h_l] at h_bb_ok
                          dsimp only at h_bb_ok
                          exact (MirTy.eq_of_beq h_bb_ok) ▸ h_teq.symm
                | partialTuple _ | movedEnumDiscr _ => cases h_eos
          | constant c =>
            dsimp only [evalOperandToSlot] at h_eos
            cases h_ec : evalConstLit c.ty c.lit with
            | error _ => rw [h_ec] at h_eos; cases h_eos
            | ok _ =>
              rw [h_ec] at h_eos
              injection h_eos with h_e
              injection h_e with h_teq _
              dsimp only at h_bb_ok
              exact (MirTy.eq_of_beq h_bb_ok) ▸ h_teq.symm
        rw [h_ty_bool] at h_cv
        exact checkVal_bool_inv h_cv

private noncomputable def refAssertPanicHooks (rp : RefProg) :
    Miri.Interpreter.Panic.Hooks Unit RefUser Choice Unit := {
  driver := Miri.Interpreter.FunctionCalls.bindUnwind
    (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).panic.driver
    (Miri.Interpreter.ExecutionCalls.helpers
      (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).helpers
      (Miri.Interpreter.ExecutionMachine.callHooks (refExecutionConfig rp) refLimits))
  allocateStringDedup :=
    (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).panic.allocateStringDedup
  toImmediatePointer :=
    (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).panic.toImmediatePointer
  langItem :=
    (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).panic.langItem
  genericParameters :=
    (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).panic.genericParameters
  itemInstance :=
    (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).panic.itemInstance
  evalOperand := fun c op => Miri.Interpreter.OperandMachine.evalOperand
    (Miri.Interpreter.ExecutionMachine.operandHooks
      (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits)) c op none
}

private noncomputable def safePanicMono (rp : RefProg) (c : Choice)
    (item : Miri.Interpreter.Panic.LangItem) :
    Miri.Interpreter.MachineHooks.M Unit RefUser
      Miri.Interpreter.CallInstance :=
  Bind.bind ((refAssertPanicHooks rp).langItem c item) fun __x =>
    match __x with
    | some definition =>
      have args : Array Miri.MIR.GenericArg := List.toArray List.nil
      Bind.bind ((refAssertPanicHooks rp).genericParameters c definition)
        fun (__do_lift : Array Miri.Interpreter.MainGenericParameter) =>
          Bind.bind
            (ForIn.forIn __do_lift args
              fun (parameter : Miri.Interpreter.MainGenericParameter)
                  (__s : Array Miri.MIR.GenericArg) =>
                have args : Array Miri.MIR.GenericArg := __s
                match parameter with
                | .lifetime =>
                  have args : Array Miri.MIR.GenericArg :=
                    args.push (.Lifetime .Erased)
                  Pure.pure (ForInStep.yield args)
                | .typeParameter =>
                  Bind.bind
                    (MonadExcept.throw
                      (.invalidProgram
                        "Instance::mono called on type/const generic panic item") :
                      Miri.Interpreter.MachineHooks.M Unit RefUser Unit)
                    fun (_ : Unit) => Pure.pure (ForInStep.yield args)
                | .constParameter =>
                  Bind.bind
                    (MonadExcept.throw
                      (.invalidProgram
                        "Instance::mono called on type/const generic panic item") :
                      Miri.Interpreter.MachineHooks.M Unit RefUser Unit)
                    fun (_ : Unit) => Pure.pure (ForInStep.yield args))
            fun (__s : Array Miri.MIR.GenericArg) =>
              have args : Array Miri.MIR.GenericArg := __s
              (refAssertPanicHooks rp).itemInstance c definition args
    | _ => MonadExcept.throw (.invalidProgram "missing panic language item")

private noncomputable def safePanicCall (rp : RefProg) (c : Choice)
    (item : Miri.Interpreter.Panic.LangItem)
    (args : Array (Miri.Interpreter.RvalueImmTy Miri.Memory.Provenance))
    (unwind : Miri.MIR.UnwindAction)
    (st₁ : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    Miri.Interpreter.MachineHooks.State Unit RefUser ×
      Except Miri.Interpreter.StepError Unit :=
  Miri.Interpreter.MachineHooks.run
    (Bind.bind (safePanicMono rp c item) fun fnInstance =>
      (refAssertPanicHooks rp).driver.callFunction c fnInstance args
        (.goto none unwind))
    st₁

private theorem evalOperand_dummy_isize (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    (refAssertPanicHooks rp).evalOperand c
        (refAssertDummyOperand rp.types) st =
      .ok ⟨.immediate (.scalar (.fromScalarInt (miriScalar .isize 0))),
            refLocalLayoutForTy rp.types (.int .isize false)⟩ st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd; rfl

private theorem readImmediate_dummy_isize (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    (refAssertPanicHooks rp).driver.readImmediate c
        ⟨.immediate (.scalar (.fromScalarInt (miriScalar .isize 0))),
          refLocalLayoutForTy rp.types (.int .isize false)⟩ st =
      .ok ⟨.scalar (.fromScalarInt (miriScalar .isize 0)),
            refLocalLayoutForTy rp.types (.int .isize false)⟩ st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd; rfl

private theorem safePanicCall_unsupported (rp : RefProg) (c : Choice)
    (item : Miri.Interpreter.Panic.LangItem)
    (args : Array (Miri.Interpreter.RvalueImmTy Miri.Memory.Provenance))
    (unwind : Miri.MIR.UnwindAction)
    (st₁ : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    safePanicCall rp c item args unwind st₁ =
      (st₁, .error (.unsupported "panic language item shims unmodeled")) :=
  rfl

private theorem assertPanic_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody)
    (blockIdx : BasicBlockId) (stmtIdx : Nat) (bodyLocals : List MirTy)
    (slots1 : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (msg : AssertKind) (unwind : UnwindAction) :
    let st₁ := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots1
      cache mem ctrl cm
    let res := Miri.Interpreter.MachineHooks.run
      (Miri.Interpreter.Panic.assertPanic (refAssertPanicHooks rp) c
        (toMiriAssertKind rp.types msg) (toMiriUnwindAction unwind)) st₁
    ∃ err st', res = (st', .error err) ∧ stepErrorFaultKind err = some .unsupported := by
  intro st₁ res
  cases msg with
  | boundsCheck =>
    have h_eq :
        res =
          safePanicCall rp c .PanicBoundsCheck
            ([⟨.scalar (.fromScalarInt (miriScalar .isize 0)),
                refLocalLayoutForTy rp.types (.int .isize false)⟩,
              ⟨.scalar (.fromScalarInt (miriScalar .isize 0)),
                refLocalLayoutForTy rp.types (.int .isize false)⟩].toArray)
            (toMiriUnwindAction unwind) st₁ := by
      dsimp only [res, Miri.Interpreter.MachineHooks.run,
        Miri.Interpreter.Call.run, Miri.Interpreter.Panic.assertPanic,
        toMiriAssertKind, bind, Bind.bind, EStateM.bind]
      rw [evalOperand_dummy_isize rp c st₁ rfl]
      dsimp only
      rw [readImmediate_dummy_isize rp c st₁ rfl]
      dsimp only
      rw [evalOperand_dummy_isize rp c st₁ rfl]
      dsimp only
      rw [readImmediate_dummy_isize rp c st₁ rfl]
      rfl
    rw [h_eq, safePanicCall_unsupported]
    exact ⟨_, st₁, rfl, rfl⟩
  | misalignedPtrDeref =>
    have h_eq :
        res =
          safePanicCall rp c .PanicMisalignedPointerDereference
            ([⟨.scalar (.fromScalarInt (miriScalar .isize 0)),
                refLocalLayoutForTy rp.types (.int .isize false)⟩,
              ⟨.scalar (.fromScalarInt (miriScalar .isize 0)),
                refLocalLayoutForTy rp.types (.int .isize false)⟩].toArray)
            (toMiriUnwindAction unwind) st₁ := by
      dsimp only [res, Miri.Interpreter.MachineHooks.run,
        Miri.Interpreter.Call.run, Miri.Interpreter.Panic.assertPanic,
        toMiriAssertKind, bind, Bind.bind, EStateM.bind]
      rw [evalOperand_dummy_isize rp c st₁ rfl]
      dsimp only
      rw [readImmediate_dummy_isize rp c st₁ rfl]
      dsimp only
      rw [evalOperand_dummy_isize rp c st₁ rfl]
      dsimp only
      rw [readImmediate_dummy_isize rp c st₁ rfl]
      rfl
    rw [h_eq, safePanicCall_unsupported]
    exact ⟨_, st₁, rfl, rfl⟩
  | overflow op =>
    cases op <;> exact ⟨_, st₁, rfl, rfl⟩
  | _ =>
    exact ⟨_, st₁, rfl, rfl⟩

private theorem switchForIn_pair_rel
    (cmp : Nat → MiriStepState → MiriStepState × Except Miri.Interpreter.StepError Bool)
    (cases : List Miri.MIR.SwitchTarget) (st : MiriStepState) (otherwise : BasicBlockId) :
    let r1 :=
      forIn (m := Id) cases
        ((none : Option (Miri.Interpreter.StepResult MiriStepState BasicBlockId)), st, otherwise)
        (fun case __s =>
          match (cmp case.1 __s.snd.fst).snd with
          | Except.error error =>
            ForInStep.done (some ((cmp case.1 __s.snd.fst).fst, Except.error error),
              (cmp case.1 __s.snd.fst).fst, __s.snd.snd)
          | Except.ok true =>
            ForInStep.done (none, (cmp case.1 __s.snd.fst).fst, case.2)
          | Except.ok false =>
            ForInStep.yield (none, (cmp case.1 __s.snd.fst).fst, __s.snd.snd))
    let r2 :=
      forIn (m := Id) cases
        ((none : Option (Miri.Interpreter.StepResult MiriStepState Unit)), st, otherwise)
        (fun case __s =>
          match (cmp case.1 __s.snd.fst).snd with
          | Except.error error =>
            ForInStep.done (some ((cmp case.1 __s.snd.fst).fst, Except.error error),
              (cmp case.1 __s.snd.fst).fst, __s.snd.snd)
          | Except.ok true =>
            ForInStep.done (none, (cmp case.1 __s.snd.fst).fst, case.2)
          | Except.ok false =>
            ForInStep.yield (none, (cmp case.1 __s.snd.fst).fst, __s.snd.snd))
    (∃ err st' p1 p2, r1 = (some (st', Except.error err), p1) ∧ r2 = (some (st', Except.error err), p2)) ∨
    (∃ st' tgt, r1 = (none, st', tgt) ∧ r2 = (none, st', tgt)) := by
  induction cases generalizing st otherwise with
  | nil =>
    exact Or.inr ⟨st, otherwise, rfl, rfl⟩
  | cons hd tl ih =>
    cases hd with
    | Case bits block =>
      simp only [forIn, List.forIn'_cons, bind, Bind.bind, pure, Pure.pure]
      cases h : cmp bits st with
      | mk next comparison =>
        cases comparison with
        | error err =>
          exact Or.inl ⟨err, next, (next, otherwise), (next, otherwise), rfl, rfl⟩
        | ok b =>
          cases b with
          | true =>
            exact Or.inr ⟨next, block, rfl, rfl⟩
          | false =>
            exact ih next otherwise

namespace StmtTermStepInternal
theorem evalTerminator_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (body : Body) (rbb : RefBasicBlock)
    (bb : BasicBlock) (f : FrameState) (retTy : MirTy) (cache : List Bool)
    (retPlace : MPlaceTy Miri.Memory.Provenance)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (amem : MemoryState)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_c_len : cache.length = body.locals.length)
    (h_bb : MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (h_rbb : MirSemantics.getElem? rbody.basicBlocks f.blockIdx = some rbb)
    (h_rbb_dec : decodeBasicBlock rp.types rbb = some bb)
    (h_loc : ctx.locOverride = none)
    (h_root : rbb.terminator = .return_ →
      ∃ defId,
        ctx = { below := Array.empty
                topRel? := ctx.topRel?
                fnTag := defId
                retCont := .stop false
                retPlace := .memory retPlace } ∧
        refTopRelevanceValid 1 ctx.topRel? ∧
        MirSemantics.getElem? body.locals 0 = some retTy ∧
        refInitMemoryAndRetPlace rp.types retTy = .ok (mem, retPlace))
    (h_noncall :
      (∀ callee args dst tgt uw, rbb.terminator ≠ .call callee args dst tgt uw) ∧
      (∀ op args dst tgt uw, rbb.terminator ≠ .sysrootCall op args dst tgt uw))
    (h_act : assertConditionTypesValid body = true)
    (h_supp : body.locals.all isSupportedScalarOrUnitTy = true)
    (h_inv : SlotsMatchTys body.locals f.locals) :
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
      f.locals cache mem ctrl cm
    let res := (Miri.Interpreter.ExecutionMachine.stepHooks
      (refExecutionConfig rp) refLimits).terminator c
      (toMiriTerminator rp.types rbb.terminator) st
    match evalTerminator body bb f amem cm rp.panicStrategy
        rp.hasLocalPanicHandler with
    | .fault k =>
      ∃ err st', res = (st', .error err) ∧ stepErrorFaultKind err = some k
    | .done (.returned ⟨v, cm'⟩) =>
      ∃ st',
        res = (st', .ok ()) ∧
        st'.stack.frames.isEmpty = true ∧
        refReadReturnVal st'.machine.memory retTy retPlace = .ok v ∧
        st'.machine.user.callerMem = cm'
    | .done (.aborted cm') =>
      ∃ st',
        res = (st', .error (.termination (.abort "panic abort"))) ∧
        st'.machine.user.callerMem = cm'
    | .done (.unwound _) => False
    | .step s' =>
      ∃ tgt slots',
        s' = { frames := [{ f with blockIdx := tgt, stmtIdx := 0, locals := slots' }],
               callerMem := cm, mem := amem } ∧
        res = (mkGenSimState rp ctx rbody tgt 0 body.locals slots'
          (termCacheTouch bb.terminator cache) mem ctrl cm, .ok ()) := by
  intro st
  let ⟨_, h_term_dec, _⟩ := decodeBasicBlock_inv h_rbb_dec
  cases h_rt : rbb.terminator with
  | goto target =>
    intro res
    rw [h_rt] at h_term_dec
    injection h_term_dec with h_eq
    dsimp only [evalTerminator]
    rw [← h_eq]
    dsimp only [termCacheTouch]
    exact ⟨target, f.locals, rfl, by
      dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
        Miri.Interpreter.ControlFlow.evalTerminator,
        toMiriTerminator, Id.run]
      exact goToBlock_mkGenSimState rp ctx rbody f.blockIdx target f.stmtIdx
        body.locals f.locals cache mem ctrl cm h_loc⟩
  | return_ =>
    intro res
    rw [h_rt] at h_term_dec
    injection h_term_dec with h_eq
    let ⟨defId, h_ctx_eq, h_tr, h_ret_ty, h_init⟩ := h_root h_rt
    have h_ret := returnFromCurrentFrame_ref_eq rp c defId rbody body rbb bb f
      retTy cache ctx.topRel? retPlace mem ctrl cm amem h_bdec h_c_len h_rbb
      h_rbb_dec h_rt h_ret_ty h_init h_tr h_supp h_inv rp.panicStrategy
      rp.hasLocalPanicHandler
    rw [← h_eq]
    dsimp only [evalTerminator, termCacheTouch] at h_ret
    dsimp only [evalTerminator, termCacheTouch]
    dsimp only [res, st]
    rw [h_ctx_eq]
    exact h_ret
  | unreachable =>
    intro res
    rw [h_rt] at h_term_dec
    injection h_term_dec with h_eq
    dsimp only [evalTerminator]
    rw [← h_eq]
    exact ⟨_, _, rfl, rfl⟩
  | unwindResume =>
    intro res
    rw [h_rt] at h_term_dec
    injection h_term_dec with h_eq
    dsimp only [evalTerminator]
    rw [← h_eq]
    exact ⟨_, _, rfl, rfl⟩
  | assert rcond expected rmsg target runwind =>
    intro res
    rw [h_rt] at h_term_dec
    dsimp only [decodeTerminator, optMap] at h_term_dec
    cases h_c : decodeOperand rp.types rcond with
    | none => rw [h_c] at h_term_dec; cases h_term_dec
    | some cond =>
      rw [h_c] at h_term_dec
      injection h_term_dec with h_eq
      dsimp only [evalTerminator]
      rw [← h_eq]
      dsimp only [termCacheTouch]
      have h_locs := (decodeBody_inv h_bdec).2.1
      have h_evC := evalPrimitiveOperand_ref_eq rp c ctx rbody f.blockIdx
        f.stmtIdx body.locals f.locals cache amem mem ctrl cm
        rcond cond none h_locs h_c_len
        h_inv h_c
        (operandKnownOk_none _ _ _ _)
        (fun _ _ h_ty =>
          let ⟨_, _, h_ts⟩ := decodeBody_local_mem_types h_bdec h_ty
          (resolveTy_tyIdFor_of_mem h_ts).2)
      cases h_pC : evalPrimitiveOperand body.locals f.locals amem cond with
      | error k =>
        rw [h_pC] at h_evC
        dsimp only
        let ⟨err, st', h_err, h_fk⟩ := h_evC
        refine ⟨err, st', ?_, h_fk⟩
        have h_err' :
            EStateM.bind
              (Miri.Interpreter.OperandMachine.evalOperand
                (Miri.Interpreter.ExecutionMachine.operandHooks
                  (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits))
                c (toMiriOperand rp.types rcond) none)
              (fun __do_lift =>
                Miri.Interpreter.PlaceMachine.readImmediate
                  (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).access
                  __do_lift)
              st = .error err st' := h_err
        dsimp only [EStateM.bind] at h_err'
        dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
          Miri.Interpreter.ControlFlow.evalTerminator,
          Miri.Interpreter.ControlFlow.evalAssert,
          Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run,
          toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure,
          EStateM.bind]
        rw [h_err']
      | ok triple =>
        cases triple with | mk condVal rest =>
        cases rest with | mk slots1 amem1 =>
        have h_amem : amem1 = amem :=
          (evalPrimitiveOperand_slotsMatchTys h_inv h_pC).2
        rw [h_pC] at h_evC
        dsimp only
        let ⟨condTy, h_ccv, _, _, _, h_okC⟩ := h_evC
        let ⟨b, h_cv_b⟩ := assertConditionTypesValid_cond_bool
          h_act h_bb h_eq.symm h_inv h_pC
        subst h_cv_b
        have h_cty : condTy = .bool := by
          dsimp only [checkVal] at h_ccv
          cases condTy <;> cases h_ccv
          rfl
        subst h_cty
        dsimp only [valToMiriImmediate] at h_okC
        have h_okC' :
            EStateM.bind
              (Miri.Interpreter.OperandMachine.evalOperand
                (Miri.Interpreter.ExecutionMachine.operandHooks
                  (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits))
                c (toMiriOperand rp.types rcond) none)
              (fun __do_lift =>
                Miri.Interpreter.PlaceMachine.readImmediate
                  (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).access
                  __do_lift)
              st =
            .ok ⟨.scalar (.fromBool b),
                  refLocalLayoutForTy rp.types .bool⟩
              (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
                slots1 (operandCacheTouch cache cond) mem ctrl cm) := h_okC
        dsimp only [EStateM.bind] at h_okC'
        have h_res_bool :
            res =
              if (expected == b) = true then
                Miri.Interpreter.ControlFlow.goToBlock target
                  (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
                    slots1 (operandCacheTouch cache cond) mem ctrl cm)
              else
                Miri.Interpreter.MachineHooks.run
                  (Miri.Interpreter.Panic.assertPanic (refAssertPanicHooks rp)
                    c (toMiriAssertKind rp.types rmsg)
                    (toMiriUnwindAction runwind))
                  (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
                    slots1 (operandCacheTouch cache cond) mem ctrl cm) := by
          dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
            Miri.Interpreter.ControlFlow.evalTerminator,
            Miri.Interpreter.ControlFlow.evalAssert,
            Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run,
            toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure,
            EStateM.bind]
          rw [h_okC']
          cases b <;> cases expected <;> rfl
        have h_bcomm : (expected == b) = (b == expected) := by
          cases b <;> cases expected <;> rfl
        rw [h_res_bool, h_bcomm]
        dsimp only
        cases h_eqb : (b == expected) with
        | true =>
          dsimp only [ite_true_eq, jumpToBlock]
          exact ⟨target, slots1, by rw [h_amem],
            goToBlock_mkGenSimState rp ctx rbody f.blockIdx target f.stmtIdx
              body.locals slots1 (operandCacheTouch cache cond) mem ctrl cm h_loc⟩
        | false =>
          dsimp only [ite_false_eq]
          exact assertPanic_ref_eq rp c ctx rbody f.blockIdx f.stmtIdx
            body.locals slots1 (operandCacheTouch cache cond) mem ctrl cm
            rmsg runwind
  | call callee rargs rdst tgt uw =>
    exact False.elim (h_noncall.1 callee rargs rdst tgt uw h_rt)
  | sysrootCall op rargs rdst tgt uw =>
    exact False.elim (h_noncall.2 op rargs rdst tgt uw h_rt)
  | coreCall _ rargs rdst _ _ | callNe _ rargs rdst _ _
  | callVia _ _ rargs rdst _ _ | vtableCall _ _ rargs rdst _ _
  | osSync _ rargs rdst _ _ =>
    intro res
    rw [h_rt] at h_term_dec
    dsimp only [decodeTerminator, optMap2] at h_term_dec
    cases h_a : mapOption (decodeOperand rp.types) rargs with
    | none => rw [h_a] at h_term_dec; cases h_term_dec
    | some _ =>
      cases h_d : decodePlace rp.types rdst with
      | none => rw [h_a, h_d] at h_term_dec; cases h_term_dec
      | some _ =>
        rw [h_a, h_d] at h_term_dec
        injection h_term_dec with h_eq
        dsimp only [evalTerminator]
        rw [← h_eq]
        exact ⟨_, _, rfl, rfl⟩
  | callIndirect _ rfunc rargs rdst _ _ =>
    intro res
    rw [h_rt] at h_term_dec
    dsimp only [decodeTerminator] at h_term_dec
    cases h_f : decodeOperand rp.types rfunc with
    | none => rw [h_f] at h_term_dec; cases h_term_dec
    | some _ =>
      cases h_a : mapOption (decodeOperand rp.types) rargs with
      | none => rw [h_f, h_a] at h_term_dec; cases h_term_dec
      | some _ =>
        cases h_d : decodePlace rp.types rdst with
        | none => rw [h_f, h_a, h_d] at h_term_dec; cases h_term_dec
        | some _ =>
          rw [h_f, h_a, h_d] at h_term_dec
          injection h_term_dec with h_eq
          dsimp only [evalTerminator]
          rw [← h_eq]
          exact ⟨_, _, rfl, rfl⟩
  | drop rplace _ _ =>
    intro res
    rw [h_rt] at h_term_dec
    dsimp only [decodeTerminator, optMap] at h_term_dec
    cases h_p : decodePlace rp.types rplace with
    | none => rw [h_p] at h_term_dec; cases h_term_dec
    | some _ =>
      rw [h_p] at h_term_dec
      injection h_term_dec with h_eq
      dsimp only [evalTerminator]
      rw [← h_eq]
      exact ⟨_, _, rfl, rfl⟩
  | unsupported =>
    intro res
    rw [h_rt] at h_term_dec
    injection h_term_dec with h_eq
    dsimp only [evalTerminator]
    rw [← h_eq]
    exact ⟨_, _, rfl, rfl⟩
  | switchInt rdiscr targets =>
    intro res
    rw [h_rt] at h_term_dec
    dsimp only [decodeTerminator, optMap] at h_term_dec
    cases h_d : decodeOperand rp.types rdiscr with
    | none => rw [h_d] at h_term_dec; cases h_term_dec
    | some discr =>
      rw [h_d] at h_term_dec
      injection h_term_dec with h_eq
      dsimp only [evalTerminator]
      rw [← h_eq]
      dsimp only [termCacheTouch]
      have h_locs := (decodeBody_inv h_bdec).2.1
      have h_evD := evalPrimitiveOperand_ref_eq rp c ctx rbody f.blockIdx
        f.stmtIdx body.locals f.locals cache amem mem ctrl cm
        rdiscr discr none h_locs h_c_len
        h_inv h_d
        (operandKnownOk_none _ _ _ _)
        (fun _ _ h_ty =>
          let ⟨_, _, h_ts⟩ := decodeBody_local_mem_types h_bdec h_ty
          (resolveTy_tyIdFor_of_mem h_ts).2)
      cases h_pD : evalPrimitiveOperand body.locals f.locals amem discr with
      | error k =>
        rw [h_pD] at h_evD
        dsimp only
        let ⟨err, st', h_err, h_fk⟩ := h_evD
        refine ⟨err, st', ?_, h_fk⟩
        have h_err' :
            EStateM.bind
              (Miri.Interpreter.OperandMachine.evalOperand
                (Miri.Interpreter.ExecutionMachine.operandHooks
                  (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits))
                c (toMiriOperand rp.types rdiscr) none)
              (fun __do_lift =>
                Miri.Interpreter.PlaceMachine.readImmediate
                  (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).access
                  __do_lift)
              st = .error err st' := h_err
        dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
          Miri.Interpreter.ControlFlow.evalTerminator,
          Miri.Interpreter.ControlFlow.evalSwitchInt,
          Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run,
          toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
        rw [h_err']
      | ok pair =>
        cases pair with
        | mk discrVal rest =>
        cases rest with
        | mk slotsAfterDiscr amemAfterDiscr =>
          have h_amem : amemAfterDiscr = amem :=
            (evalPrimitiveOperand_slotsMatchTys h_inv h_pD).2
          rw [h_pD] at h_evD
          dsimp only
          let ⟨discrTy, h_dcv, h_dpr, h_dres, _, h_okD⟩ := h_evD
          let st₁ := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
            slotsAfterDiscr (operandCacheTouch cache discr) mem ctrl cm
          have h_after_discr :
              res =
                match forIn (m := Id)
                    (targets.branches.map (fun b : BitVec 128 × BasicBlockId =>
                      Miri.MIR.SwitchTarget.Case b.1.toNat b.2))
                    ((none : Option (Miri.Interpreter.StepResult MiriStepState Unit)),
                      st₁, targets.otherwise)
                    (fun case __s =>
                      have __s := __s.snd
                      have state := __s.fst
                      have target := __s.snd
                      match case with
                      | Miri.MIR.SwitchTarget.Case bits block =>
                        match Miri.Interpreter.MachineHooks.run
                            (EStateM.bind
                              (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                                  (BitVec.ofNat 128 bits)
                                  (refLocalLayoutForTy rp.types discrTy).layout.size).mapError
                                  Miri.Interpreter.ScalarOps.scalarError with
                               | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                              (fun caseScalar =>
                                EStateM.bind
                                  (Miri.Interpreter.ScalarOps.binary
                                    (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)) c .Eq
                                    ⟨valToMiriImmediate discrTy discrVal, refLocalLayoutForTy rp.types discrTy⟩
                                    ⟨.scalar caseScalar, refLocalLayoutForTy rp.types discrTy⟩)
                                  (fun result =>
                                    EStateM.bind
                                      (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                                       | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                                      (fun sc =>
                                        match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                                        | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
                            state with
                        | (next, comparison) =>
                          have state := next
                          match comparison with
                          | Except.error error =>
                            pure (ForInStep.done
                              (some (state, Except.error error), state, target))
                          | Except.ok true =>
                            have target := block
                            pure (ForInStep.done (none, state, target))
                          | Except.ok false =>
                            pure (ForInStep.yield (none, state, target))) with
                | (some early, _, _) => early
                | (none, state, target) =>
                  Miri.Interpreter.ControlFlow.goToBlock target state := by
            have h_okD_raw :
                EStateM.bind
                  (Miri.Interpreter.OperandMachine.evalOperand
                    (Miri.Interpreter.ExecutionMachine.operandHooks
                      (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits))
                    c (toMiriOperand rp.types rdiscr) none)
                  (fun __do_lift =>
                    Miri.Interpreter.PlaceMachine.readImmediate
                      (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).access
                      __do_lift)
                  st =
                .ok ⟨valToMiriImmediate discrTy discrVal, refLocalLayoutForTy rp.types discrTy⟩ st₁ := h_okD
            have h_okD' :
                Miri.Interpreter.MachineHooks.run
                  (EStateM.bind
                    (Miri.Interpreter.OperandMachine.evalOperand
                      (Miri.Interpreter.ExecutionMachine.operandHooks
                        (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits))
                      c (toMiriOperand rp.types rdiscr) none)
                    (fun __do_lift =>
                      Miri.Interpreter.PlaceMachine.readImmediate
                        (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).access
                        __do_lift))
                  st =
                (st₁, .ok ⟨valToMiriImmediate discrTy discrVal, refLocalLayoutForTy rp.types discrTy⟩) := by
              dsimp only [Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
              rw [h_okD_raw]
            dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
              Miri.Interpreter.ControlFlow.evalTerminator,
              Miri.Interpreter.ControlFlow.evalSwitchInt,
              Miri.Interpreter.ControlFlow.selectSwitchTarget,
              toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
            rw [h_okD']
            dsimp only
            rw [← Array.forIn_toList]
            have h_al :
                ({ toList := targets.branches.map (fun b : BitVec 128 × BasicBlockId =>
                    Miri.MIR.SwitchTarget.Case b.1.toNat b.2) } :
                  Array Miri.MIR.SwitchTarget).toList =
                targets.branches.map (fun b : BitVec 128 × BasicBlockId =>
                  Miri.MIR.SwitchTarget.Case b.1.toNat b.2) := rfl
            rw [h_al]
            rw [forIn_list_map_congr (g :=
              fun case __s =>
                have __s := __s.snd
                have state := __s.fst
                have target := __s.snd
                match case with
                | Miri.MIR.SwitchTarget.Case bits block =>
                  match Miri.Interpreter.MachineHooks.run
                      (EStateM.bind
                        (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                            (BitVec.ofNat 128 bits)
                            (refLocalLayoutForTy rp.types discrTy).layout.size).mapError
                            Miri.Interpreter.ScalarOps.scalarError with
                         | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                        (fun caseScalar =>
                          EStateM.bind
                            (Miri.Interpreter.ScalarOps.binary
                              (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)) c .Eq
                              ⟨valToMiriImmediate discrTy discrVal, refLocalLayoutForTy rp.types discrTy⟩
                              ⟨.scalar caseScalar, refLocalLayoutForTy rp.types discrTy⟩)
                            (fun result =>
                              EStateM.bind
                                (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                                 | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                                (fun sc =>
                                  match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                                  | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
                      state with
                  | (next, comparison) =>
                    have state := next
                    match comparison with
                    | Except.error error =>
                      pure (ForInStep.done
                        (some (state, Except.error error), state, target))
                    | Except.ok true =>
                      have target := block
                      pure (ForInStep.done (none, state, target))
                    | Except.ok false =>
                      pure (ForInStep.yield (none, state, target)))]
            · dsimp only [pure, Pure.pure]
              have h_rel := switchForIn_pair_rel
                (fun bits state =>
                  Miri.Interpreter.MachineHooks.run
                    (EStateM.bind
                      (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                          (BitVec.ofNat 128 bits)
                          (refLocalLayoutForTy rp.types discrTy).layout.size).mapError
                          Miri.Interpreter.ScalarOps.scalarError with
                       | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                      (fun caseScalar =>
                        EStateM.bind
                          (Miri.Interpreter.ScalarOps.binary
                            (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)) c .Eq
                            ⟨valToMiriImmediate discrTy discrVal, refLocalLayoutForTy rp.types discrTy⟩
                            ⟨.scalar caseScalar, refLocalLayoutForTy rp.types discrTy⟩)
                          (fun result =>
                            EStateM.bind
                              (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                               | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                              (fun sc =>
                                match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                                | .ok v => EStateM.pure v | .error e => EStateM.throw e))))
                    state)
                (targets.branches.map (fun b : BitVec 128 × BasicBlockId =>
                  Miri.MIR.SwitchTarget.Case b.1.toNat b.2))
                st₁ targets.otherwise
              cases h_rel with
              | inl h_err =>
                let ⟨err, st', p1, p2, h1, h2⟩ := h_err
                rw [h1, h2]
              | inr h_ok =>
                let ⟨st', tgt, h1, h2⟩ := h_ok
                rw [h1, h2]
            · intro b s
              cases s with | mk r p => cases p with | mk state target =>
              dsimp only [Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run, refExecCfg]
              rw [eStateM_bind_congr
                (y := match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                    (BitVec.ofNat 128 b.1.toNat)
                    (refLocalLayoutForTy rp.types discrTy).layout.size).mapError
                    Miri.Interpreter.ScalarOps.scalarError with
                  | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                (g := fun caseScalar =>
                  EStateM.bind
                    (Miri.Interpreter.ScalarOps.binary
                      (Miri.Interpreter.ExecutionMachine.scalarHooks
                        (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits))
                      c .Eq
                      ⟨valToMiriImmediate discrTy discrVal, refLocalLayoutForTy rp.types discrTy⟩
                      ⟨.scalar caseScalar, refLocalLayoutForTy rp.types discrTy⟩)
                    (fun result =>
                      EStateM.bind
                        (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                         | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                        (fun sc =>
                          match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                          | .ok v => EStateM.pure v | .error e => EStateM.throw e)))]
              · cases EStateM.bind
                    (match (Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                        (BitVec.ofNat 128 b.1.toNat)
                        (refLocalLayoutForTy rp.types discrTy).layout.size).mapError
                        Miri.Interpreter.ScalarOps.scalarError with
                     | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                    (fun caseScalar =>
                      EStateM.bind
                        (Miri.Interpreter.ScalarOps.binary
                          (Miri.Interpreter.ExecutionMachine.scalarHooks
                            (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits))
                          c .Eq
                          ⟨valToMiriImmediate discrTy discrVal, refLocalLayoutForTy rp.types discrTy⟩
                          ⟨.scalar caseScalar, refLocalLayoutForTy rp.types discrTy⟩)
                        (fun result =>
                          EStateM.bind
                            (match result.imm.toScalar.mapError Miri.Interpreter.ScalarOps.immediateError with
                             | .ok v => EStateM.pure v | .error e => EStateM.throw e)
                            (fun sc =>
                              match sc.toBool.mapError Miri.Interpreter.ScalarOps.scalarError with
                              | .ok v => EStateM.pure v | .error e => EStateM.throw e)))
                    state with
                | error _ _ => rfl
                | ok v _ => cases v <;> rfl
              · cases Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
                    (BitVec.ofNat 128 b.1.toNat)
                    (refLocalLayoutForTy rp.types discrTy).layout.size <;> rfl
              · intro caseScalar s₁
                apply eStateM_bind_congr rfl
                intro result s₂
                apply eStateM_bind_congr
                · cases result with | mk imm _ => cases imm <;> rfl
                · intro sc s₃
                  cases sc.toBool <;> rfl
          rw [h_after_discr]
          cases checkVal_eq_true_inv h_dcv with
          | inl h_i =>
            let ⟨w, s, bits, h_ty_eq, h_val_eq, h_tr⟩ := h_i
            subst h_ty_eq h_val_eq
            have h_loop := switchInt_forIn_scalar rp c st₁ w s bits
              targets.otherwise targets.branches h_tr
            dsimp only [valToMiriImmediate]
            cases h_sw : evalSwitchBranches w bits targets.otherwise targets.branches with
            | error k =>
              rw [h_sw] at h_loop
              dsimp only
              let ⟨err, h_lr, h_fk⟩ := h_loop
              rw [h_lr]
              exact ⟨err, st₁, rfl, h_fk⟩
            | ok tgt =>
              rw [h_sw] at h_loop
              dsimp only
              rw [h_loop]
              exact ⟨tgt, slotsAfterDiscr, by rw [h_amem],
                goToBlock_mkGenSimState rp ctx rbody f.blockIdx tgt f.stmtIdx
                  body.locals slotsAfterDiscr
                  (operandCacheTouch cache discr) mem ctrl cm h_loc⟩
          | inr h_rest =>
            cases h_rest with
            | inl h_b =>
              let ⟨b, h_ty_eq, h_val_eq⟩ := h_b
              subst h_ty_eq h_val_eq
              have h_loop := switchInt_forIn_bool rp c st₁ b
                targets.otherwise targets.branches
              dsimp only [valToMiriImmediate]
              cases h_sw : evalBoolSwitchBranches b targets.otherwise targets.branches with
              | error k =>
                rw [h_sw] at h_loop
                dsimp only
                let ⟨err, h_lr, h_fk⟩ := h_loop
                rw [h_lr]
                exact ⟨err, st₁, rfl, h_fk⟩
              | ok tgt =>
                rw [h_sw] at h_loop
                dsimp only
                rw [h_loop]
                exact ⟨tgt, slotsAfterDiscr, by rw [h_amem],
                  goToBlock_mkGenSimState rp ctx rbody f.blockIdx tgt f.stmtIdx
                    body.locals slotsAfterDiscr
                    (operandCacheTouch cache discr) mem ctrl cm h_loc⟩
            | inr h_rest2 =>
              cases h_rest2 with
              | inl h_u => rw [h_u.1] at h_dpr; cases h_dpr
              | inr h_rest3 =>
              cases h_rest3 with
              | inl h_e =>
                let ⟨_, _, h_ty_eq, _, _, _⟩ := h_e
                rw [h_ty_eq] at h_dpr; cases h_dpr
              | inr h_rest4 =>
              cases h_rest4 with
              | inl h_c =>
                let ⟨ch, h_ty_eq, h_val_eq⟩ := h_c
                subst h_ty_eq h_val_eq
                have h_loop := switchInt_forIn_char rp c st₁ ch
                  targets.otherwise targets.branches h_dres
                dsimp only [valToMiriImmediate]
                cases h_sw : evalCharSwitchBranches ch targets.otherwise
                    targets.branches with
                | error k =>
                  rw [h_sw] at h_loop
                  dsimp only
                  let ⟨err, h_lr, h_fk⟩ := h_loop
                  rw [h_lr]
                  exact ⟨err, st₁, rfl, h_fk⟩
                | ok tgt =>
                  rw [h_sw] at h_loop
                  dsimp only
                  rw [h_loop]
                  exact ⟨tgt, slotsAfterDiscr, by rw [h_amem],
                    goToBlock_mkGenSimState rp ctx rbody f.blockIdx tgt f.stmtIdx
                      body.locals slotsAfterDiscr
                      (operandCacheTouch cache discr) mem ctrl cm h_loc⟩
              | inr h_rest5 =>
              cases h_rest5 with
              | inl h_o =>
                let ⟨_, h_ty_eq, _⟩ := h_o
                rw [h_ty_eq] at h_dpr; cases h_dpr
              | inr h_p =>
                let ⟨w, s, bits, b, h_ty_eq, h_val_eq, _⟩ := h_p
                subst h_ty_eq h_val_eq
                have h_loop := switchInt_forIn_pair rp c st₁ w s bits b
                  targets.otherwise targets.branches h_dres
                dsimp only [valToMiriImmediate]
                cases h_br : targets.branches with
                | nil =>
                  rw [h_br] at h_loop
                  dsimp only at h_loop
                  dsimp only
                  rw [h_loop]
                  exact ⟨targets.otherwise, slotsAfterDiscr, by rw [h_amem],
                    goToBlock_mkGenSimState rp ctx rbody f.blockIdx targets.otherwise f.stmtIdx
                      body.locals slotsAfterDiscr
                      (operandCacheTouch cache discr) mem ctrl cm h_loc⟩
                | cons hd tl =>
                  rw [h_br] at h_loop
                  dsimp only at h_loop
                  let ⟨err, h_lr, h_fk⟩ := h_loop
                  dsimp only
                  rw [h_lr]
                  exact ⟨err, st₁, rfl, h_fk⟩
end StmtTermStepInternal

end Anneal.MirCorrespondence
