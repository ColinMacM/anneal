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

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open RvalueStepInternal

/-!
# Primitive Read (`PlaceMachine.readImmediate`) Correspondence
(`Anneal.MirCorrespondence.RvalueStep.PrimRead`)

Primitive-read simulation lemmas for `PlaceMachine.readImmediate` and
operand-to-slot evaluation.
-/

/-! ## Section 3: Primitive Read (`PlaceMachine.readImmediate`) -/

namespace RvalueStepInternal
theorem readImmediate_imm_int_ok (w : IntWidth) (s : Bool)
    (bits : BitVec 128) (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
        ⟨.immediate (.scalar (.fromScalarInt (miriScalar w bits))),
          refLocalLayoutForTy types (.int w s)⟩ st =
      .ok ⟨.scalar (.fromScalarInt (miriScalar w bits)),
        refLocalLayoutForTy types (.int w s)⟩ st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd
      cases w <;> cases s <;> rfl

theorem readImmediate_imm_int_uninit (w : IntWidth) (s : Bool)
    (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    ∃ msg,
      Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
          ⟨.immediate .uninit, refLocalLayoutForTy types (.int w s)⟩ st =
        .error (.undefinedBehavior msg) st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd
      cases w <;> cases s <;> exact ⟨_, rfl⟩

theorem readImmediate_imm_bool_ok (b : Bool) (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
        ⟨.immediate (.scalar (.fromBool b)),
          refLocalLayoutForTy types .bool⟩ st =
      .ok ⟨.scalar (.fromBool b), refLocalLayoutForTy types .bool⟩ st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd
      rfl

theorem readImmediate_imm_bool_uninit (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    ∃ msg,
      Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
          ⟨.immediate .uninit, refLocalLayoutForTy types .bool⟩ st =
        .error (.undefinedBehavior msg) st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd
      exact ⟨_, rfl⟩

theorem readImmediate_imm_char_ok (ch : Char) (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
        ⟨.immediate (.scalar (.fromChar ch)),
          refLocalLayoutForTy types .char⟩ st =
      .ok ⟨.scalar (.fromChar ch), refLocalLayoutForTy types .char⟩ st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd
      rfl

theorem readImmediate_imm_char_uninit (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    ∃ msg,
      Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
          ⟨.immediate .uninit, refLocalLayoutForTy types .char⟩ st =
        .error (.undefinedBehavior msg) st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd
      exact ⟨_, rfl⟩
end RvalueStepInternal

private theorem readImmediate_imm_pair_ok (w : IntWidth) (s : Bool)
    (bits : BitVec 128) (b : Bool) (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
        ⟨.immediate (.scalarPair (.fromScalarInt (miriScalar w bits))
            (.fromBool b)),
          refLocalLayoutForTy types (.tuple [.int w s, .bool])⟩ st =
      .ok ⟨.scalarPair (.fromScalarInt (miriScalar w bits)) (.fromBool b),
        refLocalLayoutForTy types (.tuple [.int w s, .bool])⟩ st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd
      cases w <;> cases s <;> rfl

private theorem readImmediate_imm_pair_uninit (w : IntWidth) (s : Bool)
    (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    ∃ msg,
      Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
          ⟨.immediate .uninit,
            refLocalLayoutForTy types (.tuple [.int w s, .bool])⟩ st =
        .error (.undefinedBehavior msg) st := by
  cases st with
  | mk stack machine =>
    cases machine with
    | mk memory borrowTracker dataRace threads raceAllocations allocationSpans
        user pendingMoveDeinit =>
      dsimp only at h_pmd; subst h_pmd
      cases w <;> cases s <;> exact ⟨_, rfl⟩

/-- The primitive-readable local types are `bool`, integers, `char`, and
overflow pairs. -/
theorem isPrimitiveReadableTy_cases {ty : MirTy}
    (h : isPrimitiveReadableTy ty = true) :
    ty = .bool ∨ (∃ w s, ty = .int w s) ∨ ty = .char ∨
      (∃ w s, ty = .tuple [.int w s, .bool]) := by
  cases ty with
  | bool => exact Or.inl rfl
  | int w s => exact Or.inr (Or.inl ⟨w, s, rfl⟩)
  | char => exact Or.inr (Or.inr (Or.inl rfl))
  | tuple fs =>
    cases fs with
    | nil => cases h
    | cons f rest =>
      cases rest with
      | nil => cases f <;> cases h
      | cons g rest₂ =>
        cases rest₂ with
        | cons _ _ => cases f <;> cases g <;> cases h
        | nil =>
          cases f with
          | int w s =>
            cases g with
            | bool => exact Or.inr (Or.inr (Or.inr ⟨w, s, rfl⟩))
            | _ => cases h
          | _ => cases h
  | _ =>
    cases h

private theorem readImmediate_imm_nonprim_err (ty : MirTy)
    (imm : Miri.Interpreter.Immediate Miri.Memory.Provenance)
    (types : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_np : isPrimitiveReadableTy ty = false) :
    ∃ err st',
      Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
          ⟨.immediate imm, refLocalLayoutForTy types ty⟩ st =
        .error err st' ∧
      stepErrorFaultKind err = some .unsupported := by
  cases ty with
  | bool | int _ _ | char => cases h_np
  | tuple fs =>
    cases fs with
    | nil => exact ⟨_, _, rfl, rfl⟩
    | cons f rest =>
      cases rest with
      | nil => cases f <;> exact ⟨_, _, rfl, rfl⟩
      | cons g rest₂ =>
        cases rest₂ with
        | cons _ _ => cases f <;> cases g <;> exact ⟨_, _, rfl, rfl⟩
        | nil =>
          cases f with
          | int w s =>
            cases g with
            | bool => cases h_np
            | _ => exact ⟨_, _, rfl, rfl⟩
          | _ => exact ⟨_, _, rfl, rfl⟩
  | enum ety =>
    cases h_tr : ety.tagRepr with
    | zeroSized =>
      have h_eq :
          Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
              ⟨.immediate imm, refLocalLayoutForTy types (.enum ety)⟩ st =
            .error (refAccessConfig.memoryError .invalidPrimitiveRead)
              { st with machine :=
                  { st.machine with pendingMoveDeinit := false } } := by
        dsimp only [Miri.Interpreter.PlaceMachine.readImmediate,
          localMemoryLayout, refLocalLayoutForTy, refLayoutDataForTy,
          refAsEnumTy?, refEnumLayoutData]
        rw [h_tr]; rfl
      exact ⟨_, _, h_eq, rfl⟩
    | scalar tagW tagS =>
      have h_eq :
          Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
              ⟨.immediate imm, refLocalLayoutForTy types (.enum ety)⟩ st =
            .error (refAccessConfig.memoryError .invalidPrimitiveRead)
              { st with machine :=
                  { st.machine with pendingMoveDeinit := false } } := by
        dsimp only [Miri.Interpreter.PlaceMachine.readImmediate,
          localMemoryLayout, refLocalLayoutForTy, refLayoutDataForTy,
          refAsEnumTy?, refEnumLayoutData]
        rw [h_tr]
        cases tagW <;> rfl
      exact ⟨_, _, h_eq, rfl⟩
  | _ =>
    exact ⟨_, _, rfl, rfl⟩

/-- The type of every successfully evaluated operand is interned in
`rp.types` (locals by `h_loc_res`, constants by `decodeOperand`), so its
canonical `TyId` resolves back to it. -/
theorem evalOperandToSlot_res (rp : RefProg) {bodyLocals : List MirTy}
    {slots : List LocalSlot} {amem : MemoryState} {tyOk : MirTy → Bool}
    {rop : RefOperand} {op : Operand} {ty : MirTy} {optVal : Option Val}
    {slots' : List LocalSlot} {amem' : MemoryState}
    (h_op : decodeOperand rp.types rop = some op)
    (h_loc_res : ∀ (id : LocalId) (t : MirTy),
      MirSemantics.getElem? bodyLocals id = some t →
      resolveTy rp.types (tyIdFor rp.types t) = some t)
    (h_es : evalOperandToSlot bodyLocals slots amem tyOk op =
      .ok (ty, optVal, slots', amem')) :
    resolveTy rp.types (tyIdFor rp.types ty) = some ty := by
  have h_local : ∀ (pl : Place) (t : MirTy),
      MirSemantics.getElem? bodyLocals pl.localId = some t → ty = t →
      resolveTy rp.types (tyIdFor rp.types ty) = some ty := by
    intro pl t h_t h_eq
    subst h_eq
    exact h_loc_res pl.localId ty h_t
  cases op with
  | copy pl =>
    dsimp only [evalOperandToSlot] at h_es
    cases h_t : MirSemantics.getElem? bodyLocals pl.localId with
    | none => rw [h_t] at h_es; cases h_es
    | some t =>
      rw [h_t] at h_es
      cases h_s : MirSemantics.getElem? slots pl.localId with
      | none => rw [h_s] at h_es; cases h_es
      | some sl =>
        rw [h_s] at h_es
        cases sl with
        | dead => cases h_es
        | partialTuple _ | movedEnumDiscr _ => cases h_es
        | immediate _ =>
          cases h_pe : pl.projection.isEmpty with
          | false => rw [h_pe] at h_es; cases h_es
          | true =>
            rw [h_pe] at h_es
            injection h_es with htup; injection htup with h_teq _
            exact h_local pl t h_t h_teq.symm
        | indirect mp =>
          cases h_pe : pl.projection.isEmpty with
          | false => rw [h_pe] at h_es; cases h_es
          | true =>
            rw [h_pe] at h_es
            dsimp only [Bool.not, ite_false_eq] at h_es
            cases h_ok : tyOk t with
            | false => rw [h_ok] at h_es; cases h_es
            | true =>
              rw [h_ok] at h_es
              dsimp only [Bool.not, ite_false_eq] at h_es
              cases h_ld : loadIndirect amem t mp with
              | error _ => rw [h_ld] at h_es; cases h_es
              | ok _ =>
                rw [h_ld] at h_es
                injection h_es with htup; injection htup with h_teq _
                exact h_local pl t h_t h_teq.symm
  | move pl =>
    dsimp only [evalOperandToSlot] at h_es
    cases h_t : MirSemantics.getElem? bodyLocals pl.localId with
    | none => rw [h_t] at h_es; cases h_es
    | some t =>
      rw [h_t] at h_es
      cases h_s : MirSemantics.getElem? slots pl.localId with
      | none => rw [h_s] at h_es; cases h_es
      | some sl =>
        rw [h_s] at h_es
        cases sl with
        | dead => cases h_es
        | partialTuple _ | movedEnumDiscr _ => cases h_es
        | immediate _ =>
          cases h_pe : pl.projection.isEmpty with
          | false => rw [h_pe] at h_es; cases h_es
          | true =>
            rw [h_pe] at h_es
            dsimp only [Bool.not, ite_false_eq] at h_es
            cases h_st : MirSemantics.setElem? slots pl.localId
                (liveUninitSlot t) with
            | none => rw [h_st] at h_es; cases h_es
            | some _ =>
              rw [h_st] at h_es
              injection h_es with htup; injection htup with h_teq _
              exact h_local pl t h_t h_teq.symm
        | indirect mp =>
          cases h_pe : pl.projection.isEmpty with
          | false => rw [h_pe] at h_es; cases h_es
          | true =>
            rw [h_pe] at h_es
            dsimp only [Bool.not, ite_false_eq] at h_es
            cases h_ok : tyOk t with
            | false => rw [h_ok] at h_es; cases h_es
            | true =>
              rw [h_ok] at h_es
              dsimp only [Bool.not, ite_false_eq] at h_es
              cases h_ld : loadIndirect amem t mp with
              | error _ => rw [h_ld] at h_es; cases h_es
              | ok _ =>
                rw [h_ld] at h_es
                dsimp only at h_es
                cases h_di : deinitIndirect amem t mp with
                | error _ => rw [h_di] at h_es; cases h_es
                | ok _ =>
                  rw [h_di] at h_es
                  injection h_es with htup; injection htup with h_teq _
                  exact h_local pl t h_t h_teq.symm
  | constant cst =>
    cases rop with
    | copy rpl =>
      dsimp only [decodeOperand, optMap] at h_op
      cases h_p : decodePlace rp.types rpl with
      | none => rw [h_p] at h_op; cases h_op
      | some _ =>
        rw [h_p] at h_op; injection h_op with h_o; cases h_o
    | move rpl =>
      dsimp only [decodeOperand, optMap] at h_op
      cases h_p : decodePlace rp.types rpl with
      | none => rw [h_p] at h_op; cases h_op
      | some _ =>
        rw [h_p] at h_op; injection h_op with h_o; cases h_o
    | constant rc =>
      dsimp only [decodeOperand, optMap] at h_op
      cases h_t : MirSemantics.getElem? rp.types rc.ty with
      | none => rw [h_t] at h_op; cases h_op
      | some t =>
        rw [h_t] at h_op
        injection h_op with h_oeq
        injection h_oeq with h_ceq
        subst h_ceq
        dsimp only [evalOperandToSlot] at h_es
        cases h_c : evalConstLit t rc.lit with
        | error _ => rw [h_c] at h_es; cases h_es
        | ok _ =>
          rw [h_c] at h_es
          injection h_es with htup; injection htup with h_teq _
          subst h_teq
          exact (resolveTy_tyIdFor_of_mem h_t).2

private theorem evalOperandToSlot_operandTy? {bodyLocals : List MirTy}
    {slots : List LocalSlot} {amem : MemoryState} {tyOk : MirTy → Bool}
    {op : Operand} {ty : MirTy} {optVal : Option Val}
    {slots' : List LocalSlot} {amem' : MemoryState}
    (h_es : evalOperandToSlot bodyLocals slots amem tyOk op =
      .ok (ty, optVal, slots', amem')) :
    operandTy? bodyLocals op = some ty := by
  cases op with
  | copy pl =>
    dsimp only [evalOperandToSlot] at h_es
    cases h_t : MirSemantics.getElem? bodyLocals pl.localId with
    | none => rw [h_t] at h_es; cases h_es
    | some t =>
      rw [h_t] at h_es
      cases h_s : MirSemantics.getElem? slots pl.localId with
      | none => rw [h_s] at h_es; cases h_es
      | some sl =>
        rw [h_s] at h_es
        cases sl with
        | dead => cases h_es
        | partialTuple _ | movedEnumDiscr _ => cases h_es
        | immediate _ =>
          cases h_pe : pl.projection.isEmpty with
          | false => rw [h_pe] at h_es; cases h_es
          | true =>
            rw [h_pe] at h_es; dsimp only at h_es; injection h_es with h_t'
            have h_eq : t = ty := congrArg Prod.fst h_t'
            subst h_eq
            dsimp only [operandTy?]
            rw [h_pe, ite_true_eq, h_t]
        | indirect _ =>
          cases h_pe : pl.projection.isEmpty with
          | false => rw [h_pe] at h_es; cases h_es
          | true =>
            rw [h_pe] at h_es; dsimp only at h_es
            cases h_ok : tyOk t with
            | false => rw [h_ok] at h_es; cases h_es
            | true =>
              rw [h_ok] at h_es
              cases h_ld : loadIndirect amem t _ with
              | error _ => rw [h_ld] at h_es; cases h_es
              | ok _ =>
                rw [h_ld] at h_es; injection h_es with h_t'
                have h_eq : t = ty := congrArg Prod.fst h_t'
                subst h_eq
                dsimp only [operandTy?]
                rw [h_pe, ite_true_eq, h_t]
  | move pl =>
    dsimp only [evalOperandToSlot] at h_es
    cases h_t : MirSemantics.getElem? bodyLocals pl.localId with
    | none => rw [h_t] at h_es; cases h_es
    | some t =>
      rw [h_t] at h_es
      cases h_s : MirSemantics.getElem? slots pl.localId with
      | none => rw [h_s] at h_es; cases h_es
      | some sl =>
        rw [h_s] at h_es
        cases sl with
        | dead => cases h_es
        | partialTuple _ | movedEnumDiscr _ => cases h_es
        | immediate _ =>
          cases h_pe : pl.projection.isEmpty with
          | false => rw [h_pe] at h_es; cases h_es
          | true =>
            rw [h_pe] at h_es; dsimp only at h_es
            cases h_set : MirSemantics.setElem? slots pl.localId (liveUninitSlot t) with
            | none => rw [h_set] at h_es; cases h_es
            | some _ =>
              rw [h_set] at h_es; injection h_es with h_t'
              have h_eq : t = ty := congrArg Prod.fst h_t'
              subst h_eq
              dsimp only [operandTy?]
              rw [h_pe, ite_true_eq, h_t]
        | indirect _ =>
          cases h_pe : pl.projection.isEmpty with
          | false => rw [h_pe] at h_es; cases h_es
          | true =>
            rw [h_pe] at h_es; dsimp only at h_es
            cases h_ok : tyOk t with
            | false => rw [h_ok] at h_es; cases h_es
            | true =>
              rw [h_ok] at h_es
              cases h_ld : loadIndirect amem t _ with
              | error _ => rw [h_ld] at h_es; cases h_es
              | ok _ =>
                rw [h_ld] at h_es
                cases h_di : deinitIndirect amem t _ with
                | error _ => rw [h_di] at h_es; cases h_es
                | ok _ =>
                  rw [h_di] at h_es; injection h_es with h_t'
                  have h_eq : t = ty := congrArg Prod.fst h_t'
                  subst h_eq
                  dsimp only [operandTy?]
                  rw [h_pe, ite_true_eq, h_t]
  | constant c =>
    dsimp only [evalOperandToSlot] at h_es
    cases h_ev : evalConstLit c.ty c.lit with
    | error _ => rw [h_ev] at h_es; cases h_es
    | ok _ =>
      rw [h_ev] at h_es; injection h_es with h_t'
      have h_eq : c.ty = ty := congrArg Prod.fst h_t'
      subst h_eq
      rfl

theorem evalPrimitiveOperand_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory)
    (rop : RefOperand) (op : Operand) (known : Option LocalLayout)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_op : decodeOperand rp.types rop = some op)
    (h_known : operandKnownOk rp.types bodyLocals cache op known)
    (h_loc_res : ∀ (id : LocalId) (ty : MirTy),
      MirSemantics.getElem? bodyLocals id = some ty →
      resolveTy rp.types (tyIdFor rp.types ty) = some ty) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let res := EStateM.bind
      (Miri.Interpreter.OperandMachine.evalOperand
        (Miri.Interpreter.ExecutionMachine.operandHooks (refExecCfg rp))
        c (toMiriOperand rp.types rop) known)
      (Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig) st
    match evalPrimitiveOperand bodyLocals slots amem op with
    | .error k =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
    | .ok (v, slots', _) =>
      ∃ ty : MirTy,
        checkVal v ty = true ∧
        isPrimitiveReadableTy ty = true ∧
        resolveTy rp.types (tyIdFor rp.types ty) = some ty ∧
        operandTy? bodyLocals op = some ty ∧
        res = .ok ⟨valToMiriImmediate ty v, refLocalLayoutForTy rp.types ty⟩
          (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots'
            (operandCacheTouch cache op) mem ctrl cm) := by
  intro st res
  have h_ev := operandMachine_evalOperand_eq rp c ctx rbody blockIdx stmtIdx
    bodyLocals slots cache amem mem ctrl cm rop op
    isPrimitiveReadableTy known h_locs h_c_len h_inv h_op h_known
  dsimp only [evalPrimitiveOperand]
  cases h_es : evalOperandToSlot bodyLocals slots amem isPrimitiveReadableTy
      op with
  | error k =>
    rw [h_es] at h_ev
    let ⟨err, st', h_err, h_fk⟩ := h_ev
    dsimp only [res]
    rw [eStateM_bind_err h_err]
    exact ⟨err, st', rfl, h_fk⟩
  | ok tup =>
    let ⟨ty, optVal, slots', _⟩ := tup
    have h_tres := evalOperandToSlot_res rp h_op h_loc_res h_es
    have h_opty := evalOperandToSlot_operandTy? h_es
    rw [h_es] at h_ev
    dsimp only [res]
    rw [eStateM_bind_ok h_ev]
    let ⟨_, h_sm, _⟩ := evalOperandToSlot_slotsMatchTys h_inv h_es
    cases h_pr : isPrimitiveReadableTy ty with
    | false =>
      dsimp only [Bool.not, ite_true_eq]
      exact readImmediate_imm_nonprim_err ty (optValToMiriImm ty optVal)
        rp.types _ h_pr
    | true =>
      dsimp only [Bool.not, ite_false_eq]
      cases optVal with
      | none =>
        dsimp only
        let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots'
          (operandCacheTouch cache op) mem ctrl cm
        cases isPrimitiveReadableTy_cases h_pr with
        | inl hb =>
          subst hb
          let ⟨_, h_u⟩ := readImmediate_imm_bool_uninit rp.types st' rfl
          exact ⟨_, _, h_u, rfl⟩
        | inr h1 =>
          cases h1 with
          | inl hi =>
            let ⟨w, s, hty⟩ := hi
            subst hty
            let ⟨_, h_u⟩ := readImmediate_imm_int_uninit w s rp.types st' rfl
            exact ⟨_, _, h_u, rfl⟩
          | inr h2 =>
            cases h2 with
            | inl hc =>
              subst hc
              let ⟨_, h_u⟩ := readImmediate_imm_char_uninit rp.types st' rfl
              exact ⟨_, _, h_u, rfl⟩
            | inr hp =>
              let ⟨w, s, hty⟩ := hp
              subst hty
              let ⟨_, h_u⟩ := readImmediate_imm_pair_uninit w s rp.types st' rfl
              exact ⟨_, _, h_u, rfl⟩
      | some v =>
        dsimp only
        let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots'
          (operandCacheTouch cache op) mem ctrl cm
        have h_cv : checkVal v ty = true := h_sm
        cases checkVal_eq_true_inv h_cv with
        | inl hi =>
          let ⟨w, s, bits, hty, hv, _⟩ := hi
          subst hty; subst hv
          exact ⟨.int w s, h_cv, rfl, h_tres, h_opty,
            readImmediate_imm_int_ok w s bits rp.types st' rfl⟩
        | inr h1 =>
          cases h1 with
          | inl hb =>
            let ⟨b, hty, hv⟩ := hb
            subst hty; subst hv
            exact ⟨.bool, h_cv, rfl, h_tres, h_opty,
              readImmediate_imm_bool_ok b rp.types st' rfl⟩
          | inr h2 =>
            cases h2 with
            | inl hu => let ⟨hty, _⟩ := hu; subst hty; cases h_pr
            | inr h3 =>
              cases h3 with
              | inl he =>
                let ⟨_, _, hty, _, _, _⟩ := he; subst hty; cases h_pr
              | inr h4 =>
                cases h4 with
                | inl hc =>
                  let ⟨ch, hty, hv⟩ := hc
                  subst hty; subst hv
                  exact ⟨.char, h_cv, rfl, h_tres, h_opty,
                    readImmediate_imm_char_ok ch rp.types st' rfl⟩
                | inr h5 =>
                  cases h5 with
                  | inl ho => let ⟨_, hty, _⟩ := ho; subst hty; cases h_pr
                  | inr hp =>
                    let ⟨w, s, bits, b, hty, hv, _⟩ := hp
                    subst hty; subst hv
                    exact ⟨_, h_cv, rfl, h_tres, h_opty,
                      readImmediate_imm_pair_ok w s bits b rp.types st' rfl⟩

end Anneal.MirCorrespondence
