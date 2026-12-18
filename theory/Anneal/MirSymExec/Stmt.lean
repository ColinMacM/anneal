-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Int.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.Framework.StepWp
public import Anneal.MirWp
public import Anneal.MirTotal.Ops
public import Anneal.MirTotal.StepCore
public import Anneal.PureLift.BvLin
public import Anneal.MirSymExec.TyEq
public import Anneal.MirSymExec.Expr

public section

namespace Anneal.MirSymExec

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp Anneal.MirWp
open Anneal.MirTotal Anneal.PureLift.BvLin
open Internal

/-!
# Symbolic binary/unary/cast operations, `SymState`, rvalues, and statement soundness. (`Anneal.MirSymExec.Stmt`)
-/

/-! ## Part III: Symbolic Operations, Step Engine, and `MirWp` Adequacy -/

/-- Whether `op` is a shift binary operator handled symbolically. -/
@[expose] noncomputable def symIsShiftOp : BinOp → Bool
  | .shl | .shr => true
  | _ => false

/-- Whether `op` is a boolean-producing binary operator handled symbolically. -/
@[expose] noncomputable def symIsBoolBinOp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge | .bitAnd | .bitOr | .bitXor => true
  | _ => false

/-- Symbolic binary operator dispatch when at least one operand is symbolic. -/
@[expose] noncomputable def symBinOpSym (op : BinOp) (l r : SymVal) : Option SymVal :=
  match l.asScalar?, r.asScalar? with
  | some sa, some sb =>
    if symIsShiftOp op then
      some (.scalar (.shift op sa sb))
    else if intWidthBeqComp sa.width sb.width &&
        boolBeqComp sa.signed sb.signed then
      match op with
      | .add | .sub | .mul | .bitAnd | .bitOr | .bitXor =>
        some (.scalar (.binOp op sa sb))
      | .eq =>
        if symBvLinEq sa.width sa sb then some (.conc (.bool true))
        else if symBvLinNe sa.width sa sb then some (.conc (.bool false))
        else some (.bool (.cmp .eq sa sb))
      | .ne =>
        if symBvLinNe sa.width sa sb then some (.conc (.bool true))
        else if symBvLinEq sa.width sa sb then some (.conc (.bool false))
        else some (.bool (.cmp .ne sa sb))
      | .lt | .le | .gt | .ge =>
        some (.bool (.cmp op sa sb))
      | _ => none
    else none
  | _, _ =>
    match l.asBool?, r.asBool? with
    | some ba, some bb =>
      if symIsBoolBinOp op then
        some (.bool (.bin op ba bb))
      else none
    | _, _ => none

/-- Symbolic `evalBinOp` with concrete fast-path, `BvLin` equality/disequality
collapse, and symbolic scalar/boolean/shift constructors. -/
@[expose] noncomputable def symBinOp (op : BinOp) (l r : SymVal) : Option SymVal :=
  match l, r with
  | .conc a, .conc b =>
    match evalBinOpComp op a b with
    | .ok v => some (.conc v)
    | .error _ => none
  | _, _ => symBinOpSym op l r

private theorem symBinOpSym_arith (env : SymEnv) (op : BinOp)
    (sa sb : SymScalar)
    (hWfa : sa.wf = true) (hWfb : sb.wf = true)
    (hWab : (sa.eval env).width = (sb.eval env).width)
    (hSab : (sa.eval env).signed = (sb.eval env).signed)
    (hAnd : intWidthBeqComp sa.width sb.width = true ∧
      boolBeqComp sa.signed sb.signed = true)
    (hOp : (match op with
      | .add | .sub | .mul | .bitAnd | .bitOr | .bitXor => true
      | _ => false) = true) :
    evalBinOp op (.scalar (sa.eval env)) (.scalar (sb.eval env)) =
        .ok ((SymVal.scalar (.binOp op sa sb)).eval env) ∧
      (SymVal.scalar (.binOp op sa sb)).wf = true := by
  let ⟨sv, hEq, _⟩ :=
    evalBinOpComp_scalar_total op (sa.eval env) (sb.eval env) hWab hSab hOp
  have hWf : (SymScalar.binOp op sa sb).wf = true := by
    dsimp only [SymScalar.wf]
    rw [hWfa, hWfb, hAnd.1, hAnd.2]
    exact hOp
  refine ⟨?_, ?_⟩
  · rw [← evalBinOpComp_eq]
    dsimp only [SymVal.eval, SymScalar.eval]
    rw [hEq]
  · dsimp only [SymVal.wf, SymVal.ty?]
    rw [hWf]
    rfl

private theorem symBinOpSym_cmp (env : SymEnv) (op : BinOp)
    (sa sb : SymScalar)
    (hWfa : sa.wf = true) (hWfb : sb.wf = true)
    (hWab : (sa.eval env).width = (sb.eval env).width)
    (hSab : (sa.eval env).signed = (sb.eval env).signed)
    (hAnd : intWidthBeqComp sa.width sb.width = true ∧
      boolBeqComp sa.signed sb.signed = true)
    (hOp : (match op with
      | .eq | .ne | .lt | .le | .gt | .ge => true
      | _ => false) = true) :
    evalBinOp op (.scalar (sa.eval env)) (.scalar (sb.eval env)) =
        .ok ((SymVal.bool (.cmp op sa sb)).eval env) ∧
      (SymVal.bool (.cmp op sa sb)).wf = true := by
  let ⟨b, hEq⟩ := evalBinOpComp_cmp_total op (sa.eval env) (sb.eval env) hWab hSab hOp
  have hWf : (SymBool.cmp op sa sb).wf = true := by
    dsimp only [SymBool.wf]
    rw [hWfa, hWfb, hAnd.1, hAnd.2]
    cases op <;> first | rfl | cases hOp
  refine ⟨?_, ?_⟩
  · rw [← evalBinOpComp_eq]
    dsimp only [SymVal.eval, SymBool.eval]
    rw [hEq]
  · dsimp only [SymVal.wf, SymVal.ty?]
    rw [hWf]
    rfl

private theorem symBinOp_sym_sound {op : BinOp} {l r res : SymVal}
    (h : symBinOpSym op l r = some res) (env : SymEnv) :
    evalBinOp op (l.eval env) (r.eval env) = .ok (res.eval env) ∧
      res.wf = true := by
  dsimp only [symBinOpSym] at h
  cases hl : l.asScalar? with
  | some sa =>
    cases hr : r.asScalar? with
    | some sb =>
      rw [hl, hr] at h
      dsimp only at h
      have ⟨hWfa, hEva⟩ := symVal_asScalar?_sound hl env
      have ⟨hWfb, hEvb⟩ := symVal_asScalar?_sound hr env
      rw [hEva, hEvb]
      cases hSh : symIsShiftOp op with
      | true =>
        rw [hSh] at h
        cases h
        let ⟨sv, hEq, _⟩ :=
          evalShiftComp_scalar_total op (sa.eval env) (sb.eval env)
            (by cases op <;> first | rfl | cases hSh)
        rw [← evalBinOpComp_eq]
        have hWf : (SymScalar.shift op sa sb).wf = true := by
          dsimp only [SymScalar.wf]
          rw [hWfa, hWfb]
          cases op <;> first | rfl | cases hSh
        refine ⟨?_, ?_⟩
        · dsimp only [SymVal.eval, SymScalar.eval]
          rw [hEq]
        · dsimp only [SymVal.wf, SymVal.ty?]
          rw [hWf]
          rfl
      | false =>
        rw [hSh] at h
        cases hWS : intWidthBeqComp sa.width sb.width &&
            boolBeqComp sa.signed sb.signed with
        | false => rw [hWS] at h; cases h
        | true =>
          rw [hWS] at h
          have hAnd := (Bool.and_eq_true _ _).mp hWS
          have hW : sa.width = sb.width := by
            rw [intWidthBeqComp_eq] at hAnd
            exact IntWidth.beq_iff.mp hAnd.1
          have hS : sa.signed = sb.signed := by
            rw [boolBeqComp_eq] at hAnd
            exact beq_iff_eq.mp hAnd.2
          have hMa := symScalar_eval_meta env sa hWfa
          have hMb := symScalar_eval_meta env sb hWfb
          have hWab : (sa.eval env).width = (sb.eval env).width :=
            hMa.1.trans (hW.trans hMb.1.symm)
          have hSab : (sa.eval env).signed = (sb.eval env).signed :=
            hMa.2.1.trans (hS.trans hMb.2.1.symm)
          cases op with
          | add | sub | mul | bitAnd | bitOr | bitXor =>
            cases h
            exact symBinOpSym_arith env _ sa sb hWfa hWfb hWab hSab hAnd rfl
          | eq =>
            dsimp only at h
            cases hEqB : symBvLinEq sa.width sa sb with
            | true =>
              rw [hEqB] at h; cases h
              have hEq := symBvLinEq_sound hWfa hWfb rfl hW.symm hS hEqB env
              rw [evalBinOp_cmp_eq_ne .eq (Or.inl rfl) (sa.eval env) (sb.eval env)
                hWab hSab, hEq]
              dsimp only [SymVal.eval]
              rw [int_beq_self_eq_true (decodeScalar (sb.eval env))]
              exact ⟨rfl, rfl⟩
            | false =>
              rw [hEqB] at h
              cases hNeB : symBvLinNe sa.width sa sb with
              | true =>
                rw [hNeB] at h; cases h
                have hNe := symBvLinNe_sound hWfa hWfb hNeB env
                rw [evalBinOp_cmp_eq_ne .eq (Or.inl rfl) (sa.eval env) (sb.eval env)
                  hWab hSab]
                dsimp only
                cases hDec : decodeScalar (sa.eval env) ==
                    decodeScalar (sb.eval env) with
                | false => exact ⟨rfl, rfl⟩
                | true =>
                  have hDecEq := int_beq_iff_eq.mp hDec
                  have hBvDec :
                      BitVec.ofNat sa.width.bitWidth (sa.eval env).bits.toNat =
                        BitVec.ofNat sa.width.bitWidth (sb.eval env).bits.toNat := by
                    have hDa := bvOfInt_decodeScalar (sa.eval env)
                    have hDb := bvOfInt_decodeScalar (sb.eval env)
                    rw [hMa.1] at hDa
                    rw [hMb.1, ← hW] at hDb
                    rw [← hDa, ← hDb, hDecEq]
                  exact False.elim (hNe (scalarVal_bits_eq_of_bvOfNat_eq hMa.1
                    (hMb.1.trans hW.symm) hSab hMa.2.2 hMb.2.2 hBvDec))
              | false =>
                rw [hNeB] at h; cases h
                let ⟨b, hEq⟩ := evalBinOpComp_cmp_total .eq
                  (sa.eval env) (sb.eval env) hWab hSab rfl
                have hWf : (SymBool.cmp .eq sa sb).wf = true := by
                  dsimp only [SymBool.wf]
                  rw [hWfa, hWfb, hAnd.1, hAnd.2]
                  rfl
                refine ⟨?_, ?_⟩
                · rw [← evalBinOpComp_eq]
                  dsimp only [SymVal.eval, SymBool.eval]
                  rw [hEq]
                · dsimp only [SymVal.wf, SymVal.ty?]
                  rw [hWf]
                  rfl
          | ne =>
            dsimp only at h
            cases hNeB : symBvLinNe sa.width sa sb with
            | true =>
              rw [hNeB] at h; cases h
              have hNe := symBvLinNe_sound hWfa hWfb hNeB env
              rw [evalBinOp_cmp_eq_ne .ne (Or.inr rfl) (sa.eval env) (sb.eval env)
                hWab hSab]
              dsimp only
              cases hDec : decodeScalar (sa.eval env) !=
                  decodeScalar (sb.eval env) with
              | true => exact ⟨rfl, rfl⟩
              | false =>
                have hDecEq : decodeScalar (sa.eval env) = decodeScalar (sb.eval env) := by
                  cases hb : decodeScalar (sa.eval env) == decodeScalar (sb.eval env) with
                  | true => exact int_beq_iff_eq.mp hb
                  | false =>
                    have hN : (decodeScalar (sa.eval env) !=
                        decodeScalar (sb.eval env)) = true := by
                      change (!(decodeScalar (sa.eval env) ==
                        decodeScalar (sb.eval env))) = true
                      rw [hb]
                      rfl
                    rw [hN] at hDec
                    cases hDec
                have hBvDec :
                    BitVec.ofNat sa.width.bitWidth (sa.eval env).bits.toNat =
                      BitVec.ofNat sa.width.bitWidth (sb.eval env).bits.toNat := by
                  have hDa := bvOfInt_decodeScalar (sa.eval env)
                  have hDb := bvOfInt_decodeScalar (sb.eval env)
                  rw [hMa.1] at hDa
                  rw [hMb.1, ← hW] at hDb
                  rw [← hDa, ← hDb, hDecEq]
                exact False.elim (hNe (scalarVal_bits_eq_of_bvOfNat_eq hMa.1
                  (hMb.1.trans hW.symm) hSab hMa.2.2 hMb.2.2 hBvDec))
            | false =>
              rw [hNeB] at h
              cases hEqB : symBvLinEq sa.width sa sb with
              | true =>
                rw [hEqB] at h; cases h
                have hEq := symBvLinEq_sound hWfa hWfb rfl hW.symm hS hEqB env
                rw [evalBinOp_cmp_eq_ne .ne (Or.inr rfl) (sa.eval env) (sb.eval env)
                  hWab hSab, hEq]
                dsimp only [SymVal.eval]
                rw [int_bne_self_eq_false (decodeScalar (sb.eval env))]
                exact ⟨rfl, rfl⟩
              | false =>
                rw [hEqB] at h; cases h
                let ⟨b, hEq⟩ := evalBinOpComp_cmp_total .ne
                  (sa.eval env) (sb.eval env) hWab hSab rfl
                have hWf : (SymBool.cmp .ne sa sb).wf = true := by
                  dsimp only [SymBool.wf]
                  rw [hWfa, hWfb, hAnd.1, hAnd.2]
                  rfl
                refine ⟨?_, ?_⟩
                · rw [← evalBinOpComp_eq]
                  dsimp only [SymVal.eval, SymBool.eval]
                  rw [hEq]
                · dsimp only [SymVal.wf, SymVal.ty?]
                  rw [hWf]
                  rfl
          | lt | le | gt | ge =>
            cases h
            exact symBinOpSym_cmp env _ sa sb hWfa hWfb hWab hSab hAnd rfl
          | div | rem | addUnchecked | subUnchecked | mulUnchecked
          | addWithOverflow | subWithOverflow | mulWithOverflow
          | shl | shr | shlUnchecked | shrUnchecked | cmp | offset =>
            cases h
    | none =>
      rw [hl, hr] at h
      dsimp only at h
      cases hBl : l.asBool? with
      | none => rw [hBl] at h; cases h
      | some ba =>
        cases hBr : r.asBool? with
        | none => rw [hBl, hBr] at h; cases h
        | some bb =>
          rw [hBl, hBr] at h
          cases hOp : symIsBoolBinOp op with
          | false => rw [hOp] at h; cases h
          | true =>
            rw [hOp] at h; cases h
            have ⟨hWfa, hEva⟩ := symVal_asBool?_sound hBl env
            have ⟨hWfb, hEvb⟩ := symVal_asBool?_sound hBr env
            rw [hEva, hEvb]
            let ⟨b, hEq⟩ := evalBinOpComp_bool_total op (ba.eval env) (bb.eval env)
              (by cases op <;> first | rfl | cases hOp)
            have hWf : (SymBool.bin op ba bb).wf = true := by
              dsimp only [SymBool.wf]
              rw [hWfa, hWfb]
              cases op <;> first | rfl | cases hOp
            refine ⟨?_, ?_⟩
            · rw [← evalBinOpComp_eq]
              dsimp only [SymVal.eval, SymBool.eval]
              rw [hEq]
            · dsimp only [SymVal.wf, SymVal.ty?]
              rw [hWf]
              rfl
  | none =>
    rw [hl] at h
    dsimp only at h
    cases hBl : l.asBool? with
    | none => rw [hBl] at h; cases h
    | some ba =>
      cases hBr : r.asBool? with
      | none => rw [hBl, hBr] at h; cases h
      | some bb =>
        rw [hBl, hBr] at h
        cases hOp : symIsBoolBinOp op with
        | false => rw [hOp] at h; cases h
        | true =>
          rw [hOp] at h; cases h
          have ⟨hWfa, hEva⟩ := symVal_asBool?_sound hBl env
          have ⟨hWfb, hEvb⟩ := symVal_asBool?_sound hBr env
          rw [hEva, hEvb]
          let ⟨b, hEq⟩ := evalBinOpComp_bool_total op (ba.eval env) (bb.eval env)
            (by cases op <;> first | rfl | cases hOp)
          have hWf : (SymBool.bin op ba bb).wf = true := by
            dsimp only [SymBool.wf]
            rw [hWfa, hWfb]
            cases op <;> first | rfl | cases hOp
          refine ⟨?_, ?_⟩
          · rw [← evalBinOpComp_eq]
            dsimp only [SymVal.eval, SymBool.eval]
            rw [hEq]
          · dsimp only [SymVal.wf, SymVal.ty?]
            rw [hWf]
            rfl

theorem symBinOp_sound {op : BinOp} {l r res : SymVal}
    (h : symBinOp op l r = some res) (env : SymEnv) :
    evalBinOp op (l.eval env) (r.eval env) = .ok (res.eval env) := by
  cases l with
  | conc a =>
    cases r with
    | conc b =>
      dsimp only [symBinOp] at h
      cases hEv : evalBinOpComp op a b with
      | error _ => rw [hEv] at h; cases h
      | ok v =>
        rw [hEv] at h; cases h
        rw [← evalBinOpComp_eq]
        exact hEv
    | scalar _ | bool _ | pair _ _ =>
      dsimp only [symBinOp] at h
      exact (symBinOp_sym_sound h env).1
  | scalar _ | bool _ | pair _ _ =>
    dsimp only [symBinOp] at h
    exact (symBinOp_sym_sound h env).1

/-- Symbolic `evalUnOp`. -/
@[expose] noncomputable def symUnOp (op : UnOp) (v : SymVal) : Option SymVal :=
  match v with
  | .conc a =>
    match evalUnOpComp op a with
    | .ok res => some (.conc res)
    | .error _ => none
  | .scalar s =>
    if !s.wf then none
    else
      match op with
      | .not => some (.scalar (.unOp .not s))
      | .neg => if s.signed then some (.scalar (.unOp .neg s)) else none
      | .ptrMetadata => none
  | .bool b =>
    if !b.wf then none
    else
      match op with
      | .not => some (.bool (.not b))
      | .neg | .ptrMetadata => none
  | .pair _ _ => none

theorem symUnOp_sound {op : UnOp} {v res : SymVal}
    (h : symUnOp op v = some res) (env : SymEnv) :
    evalUnOp op (v.eval env) = .ok (res.eval env) := by
  cases v with
  | pair _ _ => cases h
  | conc a =>
    dsimp only [symUnOp] at h
    cases hEv : evalUnOpComp op a with
    | error _ => rw [hEv] at h; cases h
    | ok r =>
      rw [hEv] at h; cases h
      rw [← evalUnOpComp_eq]
      exact hEv
  | scalar s =>
    dsimp only [symUnOp] at h
    cases hWf : s.wf with
    | false => rw [hWf] at h; cases h
    | true =>
      rw [hWf] at h
      have hM := symScalar_eval_meta env s hWf
      cases op with
      | not =>
        cases h
        let ⟨sv', hEq, _⟩ := evalUnOpComp_scalar_total .not (s.eval env) (Or.inl rfl)
        rw [← evalUnOpComp_eq]
        dsimp only [SymVal.eval, SymScalar.eval]
        rw [hEq]
      | neg =>
        cases hS : s.signed with
        | false => rw [hS] at h; cases h
        | true =>
          rw [hS] at h; cases h
          have hSig : (s.eval env).signed = true := hM.2.1.trans hS
          let ⟨sv', hEq, _⟩ :=
            evalUnOpComp_scalar_total .neg (s.eval env) (Or.inr ⟨rfl, hSig⟩)
          rw [← evalUnOpComp_eq]
          dsimp only [SymVal.eval, SymScalar.eval]
          rw [hEq]
      | ptrMetadata => cases h
  | bool b =>
    dsimp only [symUnOp] at h
    cases hWf : b.wf with
    | false => rw [hWf] at h; cases h
    | true =>
      rw [hWf] at h
      cases op with
      | not => cases h; rfl
      | neg | ptrMetadata => cases h

/-- Symbolic `evalIntToIntCast` supporting concrete values and symbolic scalar
widening/narrowing/sign casts. -/
@[expose] noncomputable def symCastIntToInt (v : SymVal) (castTy : MirTy) : Option SymVal :=
  match v with
  | .conc a =>
    match evalIntToIntCastComp a castTy with
    | .ok res => some (.conc res)
    | .error _ => none
  | .scalar s =>
    if !s.wf then none
    else
      match castTy with
      | .int dstW dstS => some (.scalar (.cast dstW dstS s))
      | _ => none
  | .bool _ | .pair _ _ => none

theorem symCastIntToInt_sound {v res : SymVal} {castTy : MirTy}
    (h : symCastIntToInt v castTy = some res) (env : SymEnv) :
    evalIntToIntCast (v.eval env) castTy = .ok (res.eval env) := by
  cases v with
  | bool _ | pair _ _ => cases h
  | conc a =>
    dsimp only [symCastIntToInt] at h
    cases hEv : evalIntToIntCastComp a castTy with
    | error _ => rw [hEv] at h; cases h
    | ok r =>
      rw [hEv] at h; cases h
      rw [← evalIntToIntCastComp_eq]
      exact hEv
  | scalar s =>
    dsimp only [symCastIntToInt] at h
    cases hWf : s.wf with
    | false => rw [hWf] at h; cases h
    | true =>
      rw [hWf] at h
      cases castTy with
      | int dstW dstS =>
        cases h
        dsimp only [SymVal.eval, SymScalar.eval]
        rw [evalIntToIntCastComp_eq]
        dsimp only [evalIntToIntCast, intLikeBits]
        cases (s.eval env).signed <;> rfl
      | bool | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
      | unsupported | option _ | range _ | box _ | vec _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | dynTrait _
      | dynMetadata _ | fmtFormatter | simd _ _ _ | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ =>
        cases h

/-- Symbolic local slot (uninitialized/initialized immediate or dead; indirect
slots are never allocated by `symEntry` / `storageLive`). -/
inductive SymSlot where
  | dead
  | immediate (v : Option SymVal)

/-- Evaluate `SymSlot` to `LocalSlot` under `env`. -/
@[expose] noncomputable def SymSlot.eval (env : SymEnv) : SymSlot → LocalSlot
  | .dead => .dead
  | .immediate opt => .immediate (opt.map (SymVal.eval env))

/-- Uninitialized live `SymSlot` mirror of `liveUninitSlotComp`. -/
@[expose] noncomputable def liveSymUninitSlot (ty : MirTy) : SymSlot :=
  match ty with
  | .unit => .immediate (some (.conc .unit))
  | .enum ety =>
    if isZstEnumTyComp ety then .immediate (some (.conc (.enumVal ety 0)))
    else .immediate none
  | _ => .immediate none

theorem liveSymUninitSlot_eval (env : SymEnv) (ty : MirTy) :
    (liveSymUninitSlot ty).eval env = liveUninitSlot ty := by
  cases ty with
  | enum ety =>
    dsimp only [liveSymUninitSlot, SymSlot.eval, liveUninitSlot]
    rw [isZstEnumTyComp_eq]
    cases isZstEnumTy ety <;> rfl
  | bool | int _ _ | char | ordering | unit | never | tuple _ | ref _ _
  | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
  | unsupported | option _ | range _ | box _ | vec _ | struct_ _ _
  | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | dynTrait _
  | dynMetadata _ | fmtFormatter | simd _ _ _ | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => rfl

/-- Symbolic single-frame MIR execution state (always at `defId = 0`, `mem =
entryMemory`, `callerMem = ⟨[]⟩`). -/
structure SymState where
  block : BasicBlockId
  stmt : Nat
  slots : List SymSlot

/-- Concrete `State` denoted by `SymState` under `env`. -/
@[expose] noncomputable def SymState.toState (env : SymEnv) (s : SymState) : State :=
  { frames := [{ defId := 0, blockIdx := s.block, stmtIdx := s.stmt,
                 locals := s.slots.map (SymSlot.eval env) }],
    callerMem := ⟨[]⟩, mem := entryMemory }

/-- Concrete `FrameState` denoted by `SymState` under `env`. -/
@[expose] noncomputable def SymState.toFrame (env : SymEnv) (s : SymState) : FrameState :=
  { defId := 0, blockIdx := s.block, stmtIdx := s.stmt,
    locals := s.slots.map (SymSlot.eval env) }

namespace Internal
theorem getElem?_symSlots (env : SymEnv) :
    ∀ (ls : List SymSlot) (n : Nat),
      Trusted.MirSemantics.getElem? (ls.map (SymSlot.eval env)) n =
        (compGetElem? ls n).map (SymSlot.eval env)
  | [], _ => by rw [compGetElem?_eq]; rfl
  | _ :: _, 0 => rfl
  | _ :: tl, n + 1 => by
    have ih := getElem?_symSlots env tl n
    rw [compGetElem?_eq] at ih
    rw [compGetElem?_eq]
    exact ih
end Internal
open Internal


private theorem setElem?_symSlots (env : SymEnv) :
    ∀ (ls : List SymSlot) (n : Nat) (v : SymSlot),
      Trusted.MirSemantics.setElem? (ls.map (SymSlot.eval env)) n (v.eval env) =
        (compSetElem? ls n v).map (List.map (SymSlot.eval env))
  | [], _, _ => by rw [compSetElem?_eq]; rfl
  | _ :: _, 0, _ => by rw [compSetElem?_eq]; rfl
  | x :: tl, n + 1, v => by
    have ih := setElem?_symSlots env tl n v
    rw [compSetElem?_eq] at ih
    rw [compSetElem?_eq]
    dsimp only [List.map, Trusted.MirSemantics.setElem?]
    rw [ih]
    cases Trusted.MirSemantics.setElem? tl n v <;> rfl

/-- Symbolic `evalOperandToSlot` (immediate locals & constants). -/
@[expose] noncomputable def symOperand (tys : List MirTy) (ls : List SymSlot) :
    Operand → Option (MirTy × Option SymVal × List SymSlot)
  | .copy p =>
    if p.projection.isEmpty then
      match compGetElem? tys p.localId, compGetElem? ls p.localId with
      | some ty, some (.immediate v) => some (ty, v, ls)
      | _, _ => none
    else none
  | .move p =>
    if p.projection.isEmpty then
      match compGetElem? tys p.localId, compGetElem? ls p.localId with
      | some ty, some (.immediate v) =>
        (compSetElem? ls p.localId (liveSymUninitSlot ty)).map
          fun ls' => (ty, v, ls')
      | _, _ => none
    else none
  | .constant c =>
    match evalConstLitComp c.ty c.lit with
    | .ok v => some (c.ty, some (.conc v), ls)
    | .error _ => none

theorem symOperand_sound {tys : List MirTy} {ls ls' : List SymSlot}
    {op : Operand} {ty : MirTy} {v : Option SymVal} {tyOk : MirTy → Bool}
    (h : symOperand tys ls op = some (ty, v, ls')) (env : SymEnv) :
    evalOperandToSlot tys (ls.map (SymSlot.eval env)) entryMemory tyOk op =
      .ok (ty, v.map (SymVal.eval env), ls'.map (SymSlot.eval env), entryMemory) := by
  cases op with
  | copy p =>
    dsimp only [symOperand] at h
    cases hp : p.projection.isEmpty with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      cases ht : compGetElem? tys p.localId with
      | none => rw [ht] at h; cases h
      | some ty0 =>
        cases hs : compGetElem? ls p.localId with
        | none => rw [ht, hs] at h; cases h
        | some sl =>
          cases sl with
          | dead => rw [ht, hs] at h; cases h
          | immediate v0 =>
            rw [ht, hs] at h; cases h
            dsimp only [evalOperandToSlot]
            rw [← compGetElem?_eq, ht, getElem?_symSlots, hs]
            dsimp only [Option.map, SymSlot.eval]
            rw [hp]
            rfl
  | move p =>
    dsimp only [symOperand] at h
    cases hp : p.projection.isEmpty with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      cases ht : compGetElem? tys p.localId with
      | none => rw [ht] at h; cases h
      | some ty0 =>
        cases hs : compGetElem? ls p.localId with
        | none => rw [ht, hs] at h; cases h
        | some sl =>
          cases sl with
          | dead => rw [ht, hs] at h; cases h
          | immediate v0 =>
            rw [ht, hs] at h
            dsimp only at h
            cases hSet : compSetElem? ls p.localId (liveSymUninitSlot ty0) with
            | none => rw [hSet] at h; cases h
            | some l1 =>
              rw [hSet] at h; cases h
              have hMap := setElem?_symSlots env ls p.localId (liveSymUninitSlot ty)
              rw [liveSymUninitSlot_eval, hSet] at hMap
              dsimp only [evalOperandToSlot]
              rw [← compGetElem?_eq, ht, getElem?_symSlots, hs]
              dsimp only [Option.map, SymSlot.eval]
              rw [hp, hMap]
              rfl
  | constant c =>
    dsimp only [symOperand] at h
    cases hc : evalConstLitComp c.ty c.lit with
    | error _ => rw [hc] at h; cases h
    | ok val =>
      rw [hc] at h; cases h
      dsimp only [evalOperandToSlot]
      rw [← evalConstLitComp_eq, hc]
      rfl

/-- Symbolic `evalPrimitiveOperand`. -/
@[expose] noncomputable def symPrim (tys : List MirTy) (ls : List SymSlot) (op : Operand) :
    Option (SymVal × List SymSlot) :=
  match symOperand tys ls op with
  | some (ty, some v, ls') =>
    if isPrimitiveReadableTyComp ty then some (v, ls') else none
  | _ => none

theorem symPrim_sound {tys : List MirTy} {ls ls' : List SymSlot}
    {op : Operand} {v : SymVal}
    (h : symPrim tys ls op = some (v, ls')) (env : SymEnv) :
    evalPrimitiveOperand tys (ls.map (SymSlot.eval env)) entryMemory op =
      .ok (v.eval env, ls'.map (SymSlot.eval env), entryMemory) := by
  dsimp only [symPrim] at h
  cases ho : symOperand tys ls op with
  | none => rw [ho] at h; cases h
  | some triple =>
    cases triple with
    | mk ty rest =>
      cases rest with
      | mk optv l1 =>
        cases optv with
        | none => rw [ho] at h; cases h
        | some v0 =>
          rw [ho] at h
          dsimp only at h
          cases hTy : isPrimitiveReadableTyComp ty with
          | false => rw [hTy] at h; cases h
          | true =>
            rw [hTy] at h; cases h
            dsimp only [evalPrimitiveOperand]
            rw [symOperand_sound ho env]
            dsimp only
            rw [← isPrimitiveReadableTyComp_eq, hTy]
            rfl

/-- Symbolic `evalRvalue` covering `.use`, `.binaryOp`, `.unaryOp`,
`.cast .intToInt`, and `.discriminant` (concrete enum & ordering values). -/
@[expose] noncomputable def symRvalue (tys : List MirTy) (ls : List SymSlot) (dst : MirTy) :
    Rvalue → Option (SymVal × List SymSlot)
  | .use op =>
    match symOperand tys ls op with
    | some (ty, some v, ls') =>
      match mirTyEqExact 16 ty dst with
      | some true => some (v, ls')
      | _ => none
    | _ => none
  | .binaryOp bop a b =>
    match symPrim tys ls a with
    | some (va, l1) =>
      match symPrim tys l1 b with
      | some (vb, l2) =>
        (symBinOp bop va vb).map fun v => (v, l2)
      | none => none
    | none => none
  | .unaryOp uop a =>
    match symPrim tys ls a with
    | some (va, l1) => (symUnOp uop va).map fun v => (v, l1)
    | none => none
  | .cast .intToInt a castTy =>
    match symOperand tys ls a with
    | some (srcTy, some va, l1) =>
      if isIntLikeTyComp srcTy then
        (symCastIntToInt va castTy).map fun v => (v, l1)
      else none
    | _ => none
  | .discriminant p =>
    if p.projection.isEmpty then
      match compGetElem? tys p.localId, compGetElem? ls p.localId with
      | some (.enum ety), some (.immediate (some (.conc v))) =>
        match evalDiscriminantOfValComp ety (some v) [] entryMemoryComp with
        | .ok (d, _, _) => some (.conc d, ls)
        | .error _ => none
      | some .ordering, some (.immediate (some (.conc v))) =>
        match evalOrderingDiscriminantOfValComp (some v) [] entryMemoryComp with
        | .ok (d, _, _) => some (.conc d, ls)
        | .error _ => none
      | _, _ => none
    else none
  | _ => none

theorem symRvalue_sound {tys : List MirTy} {ls ls' : List SymSlot}
    {dst : MirTy} {rv : Rvalue} {v : SymVal}
    (h : symRvalue tys ls dst rv = some (v, ls')) (env : SymEnv) :
    evalRvalue tys (ls.map (SymSlot.eval env)) entryMemory dst rv =
      .ok (v.eval env, ls'.map (SymSlot.eval env), entryMemory) := by
  cases rv with
  | ref _ _ | addressOf _ _ | fakeAddressOf _ | aggregateTuple _
  | aggregateArray _ _
  | repeat_ _ _ _ | useRetag _ | aggregateRangeTo _ _ | aggregateRangeFrom _ _
  | unsupported | aggregateOption _ _ _ | aggregateRange _ _ _
  | aggregateStruct _ _ | aggregateOrdering _ | aggregateAdtEnum _ _ _ | aggregateUnion _ _ _ | aggregateRawPtr _ _ _ _ | reifyFnPtr _ _ _ => cases h
  | cast ck a castTy =>
    cases ck with
    | ptrToPtr | intToPtr | ptrToInt | intToFloat | floatToInt | floatToFloat | unsize | unsupported | boxAsRef | transmute | unsafeFnPointer => cases h
    | intToInt =>
      dsimp only [symRvalue] at h
      cases ho : symOperand tys ls a with
      | none => rw [ho] at h; cases h
      | some triple =>
        cases triple with
        | mk srcTy rest =>
          cases rest with
          | mk optv l1 =>
            cases optv with
            | none => rw [ho] at h; cases h
            | some va =>
              rw [ho] at h
              dsimp only at h
              cases hInt : isIntLikeTyComp srcTy with
              | false => rw [hInt] at h; cases h
              | true =>
                rw [hInt] at h
                cases hC : symCastIntToInt va castTy with
                | none => rw [hC] at h; cases h
                | some res =>
                  rw [hC] at h; cases h
                  dsimp only [evalRvalue]
                  rw [symOperand_sound ho env]
                  dsimp only
                  rw [← isIntLikeTyComp_eq, hInt]
                  rw [Bool.not_true, ite_prop_false (by decide)]
                  dsimp only [Option.map]
                  rw [symCastIntToInt_sound hC env]
  | use op =>
    dsimp only [symRvalue] at h
    cases ho : symOperand tys ls op with
    | none => rw [ho] at h; cases h
    | some triple =>
      cases triple with
      | mk ty rest =>
        cases rest with
        | mk optv l1 =>
          cases optv with
          | none => rw [ho] at h; cases h
          | some v0 =>
            rw [ho] at h
            dsimp only at h
            cases hTy : mirTyEqExact 16 ty dst with
            | none => rw [hTy] at h; cases h
            | some b =>
              cases b with
              | false => rw [hTy] at h; cases h
              | true =>
                rw [hTy] at h; cases h
                have hNotBeq : (!(ty.beq dst)) = false := by
                  rw [← mirTyEqExact_eq 16 ty dst true hTy]
                  rfl
                dsimp only [evalRvalue]
                rw [symOperand_sound ho env]
                dsimp only
                rw [hNotBeq]
                rfl
  | binaryOp bop a b =>
    dsimp only [symRvalue] at h
    cases ha : symPrim tys ls a with
    | none => rw [ha] at h; cases h
    | some pa =>
      cases pa with
      | mk va l1 =>
        rw [ha] at h
        dsimp only at h
        cases hb : symPrim tys l1 b with
        | none => rw [hb] at h; cases h
        | some pb =>
          cases pb with
          | mk vb l2 =>
            rw [hb] at h
            dsimp only at h
            cases hOp : symBinOp bop va vb with
            | none => rw [hOp] at h; cases h
            | some res =>
              rw [hOp] at h; cases h
              dsimp only [evalRvalue]
              rw [symPrim_sound ha env]
              dsimp only
              rw [symPrim_sound hb env]
              dsimp only
              rw [symBinOp_sound hOp env]
  | unaryOp uop a =>
    dsimp only [symRvalue] at h
    cases ha : symPrim tys ls a with
    | none => rw [ha] at h; cases h
    | some pa =>
      cases pa with
      | mk va l1 =>
        rw [ha] at h
        dsimp only at h
        cases hOp : symUnOp uop va with
        | none => rw [hOp] at h; cases h
        | some res =>
          rw [hOp] at h; cases h
          dsimp only [evalRvalue]
          rw [symPrim_sound ha env]
          dsimp only
          rw [symUnOp_sound hOp env]
  | discriminant p =>
    dsimp only [symRvalue] at h
    cases hp : p.projection.isEmpty with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      cases ht : compGetElem? tys p.localId with
      | none => rw [ht] at h; cases h
      | some srcTy =>
        cases hs : compGetElem? ls p.localId with
        | none => cases srcTy <;> (rw [ht, hs] at h; cases h)
        | some sl =>
          cases sl with
          | dead => cases srcTy <;> (rw [ht, hs] at h; cases h)
          | immediate optv =>
            cases optv with
            | none => cases srcTy <;> (rw [ht, hs] at h; cases h)
            | some sv =>
              cases sv with
              | scalar _ | bool _ | pair _ _ =>
                cases srcTy <;> (rw [ht, hs] at h; cases h)
              | conc v0 =>
                cases srcTy with
                | enum ety =>
                  rw [ht, hs] at h
                  dsimp only at h
                  cases hEv : evalDiscriminantOfValComp ety (some v0) []
                      entryMemoryComp with
                  | error _ => rw [hEv] at h; cases h
                  | ok tri =>
                    cases tri with
                    | mk d r1 =>
                      cases r1 with
                      | mk _ _ =>
                        rw [hEv] at h; cases h
                        dsimp only [evalRvalue]
                        rw [← compGetElem?_eq, ht, getElem?_symSlots, hs]
                        dsimp only [Option.map, SymSlot.eval, SymVal.eval]
                        rw [entryMemoryComp_eq, evalDiscriminantOfValComp_eq] at hEv
                        rw [hp]
                        cases hE : evalDiscriminantOfVal ety (some v0) [] entryMemory with
                        | error _ => rw [hE] at hEv; cases hEv
                        | ok t2 =>
                          rw [hE] at hEv; cases hEv
                          dsimp only [evalDiscriminantOfVal] at hE
                          dsimp only [evalDiscriminantOfVal]
                          cases hAdm : enumAdmitted ety with
                          | false =>
                            rw [hAdm, Bool.not_false, ite_prop_true rfl] at hE
                            cases hE
                          | true =>
                            rw [hAdm, Bool.not_true, sym_ite_bool_false] at hE
                            rw [Bool.not_true, sym_ite_bool_false]
                            revert hE
                            cases ety.tagRepr with
                            | zeroSized =>
                              cases v0 with
                              | enumVal ty' var' =>
                                intro hE
                                dsimp only at hE
                                dsimp only
                                cases hB : (ety.beq ty' && Nat.beq var' 0) with
                                | false => rw [hB, sym_ite_bool_false] at hE; cases hE
                                | true =>
                                  rw [hB, sym_ite_bool_true] at hE
                                  rw [sym_ite_bool_true]
                                  cases hDisc : Trusted.MirSemantics.getElem? ety.discriminants 0 with
                                  | none => rw [hDisc] at hE; cases hE
                                  | some _ => rw [hDisc] at hE; cases hE; rfl
                              | ptr _ | slicePtr _ _ | scalar _ | bool _ | char _ | ordering _
                              | unit | tuple _ | array _ | bytes _
                              | rangeTo _ | rangeFrom _ | optionVal _
                              | range _ _ | boxPtr _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
                                intro hE; dsimp only at hE; cases hE
                            | scalar _ _ =>
                              cases v0 with
                              | enumVal ty' var' =>
                                intro hE
                                dsimp only at hE
                                dsimp only
                                cases hB : (ety.beq ty' && Nat.blt var' ety.discriminants.length) with
                                | false => rw [hB, sym_ite_bool_false] at hE; cases hE
                                | true =>
                                  rw [hB, sym_ite_bool_true] at hE
                                  rw [sym_ite_bool_true]
                                  cases hDisc : Trusted.MirSemantics.getElem? ety.discriminants var' with
                                  | none => rw [hDisc] at hE; cases hE
                                  | some _ => rw [hDisc] at hE; cases hE; rfl
                              | ptr _ | slicePtr _ _ | scalar _ | bool _ | char _ | ordering _
                              | unit | tuple _ | array _ | bytes _
                              | rangeTo _ | rangeFrom _ | optionVal _
                              | range _ _ | boxPtr _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
                                intro hE; dsimp only at hE; cases hE
                | ordering =>
                  rw [ht, hs] at h
                  dsimp only at h
                  cases hEv : evalOrderingDiscriminantOfValComp (some v0) []
                      entryMemoryComp with
                  | error _ => rw [hEv] at h; cases h
                  | ok tri =>
                    cases tri with
                    | mk d r1 =>
                      cases r1 with
                      | mk _ _ =>
                        rw [hEv] at h; cases h
                        dsimp only [evalRvalue]
                        rw [← compGetElem?_eq, ht, getElem?_symSlots, hs]
                        dsimp only [Option.map, SymSlot.eval, SymVal.eval]
                        rw [hp]
                        rw [entryMemoryComp_eq, evalOrderingDiscriminantOfValComp_eq] at hEv
                        cases v0 with
                        | ordering ord => cases hEv; rfl
                        | ptr _ | slicePtr _ _ | scalar _ | bool _ | char _ | unit | enumVal _ _
                        | tuple _ | array _ | bytes _ | rangeTo _
                        | rangeFrom _ | range _ _ | boxPtr _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
                          cases hEv
                        | optionVal optV => cases optV <;> (cases hEv)
                | bool | int _ _ | char | unit | never | tuple _ | ref _ _
                | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
                | unsupported | option _ | range _ | box _ | vec _
                | struct_ _ _ | recAdt _ _ | recSelf _ | adtEnum _ _
                | nonZero _ _ | float _ | dynTrait _ | dynMetadata _
                | fmtFormatter | simd _ _ _ | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ =>
                  rw [ht, hs] at h; cases h

/-- Symbolic `evalStatement`. -/
@[expose] noncomputable def symStatement (body : Body) (s : SymState) :
    StatementKind → Option SymState
  | .nop => some { s with stmt := s.stmt + 1 }
  | .storageLive l =>
    match compGetElem? body.locals l, compGetElem? s.slots l with
    | some ty, some _ =>
      (compSetElem? s.slots l (liveSymUninitSlot ty)).map fun ls =>
        { s with stmt := s.stmt + 1, slots := ls }
    | _, _ => none
  | .storageDead l =>
    if Nat.beq l 0 then none
    else
      match compGetElem? s.slots l with
      | some _ =>
        (compSetElem? s.slots l .dead).map fun ls =>
          { s with stmt := s.stmt + 1, slots := ls }
      | none => none
  | .assign dst rv =>
    if !dst.projection.isEmpty then none
    else
      match compGetElem? body.locals dst.localId with
      | none => none
      | some dstTy =>
        match symRvalue body.locals s.slots dstTy rv with
        | none => none
        | some (v, ls1) =>
          if symValCheckTy v dstTy then
            match compGetElem? ls1 dst.localId with
            | some (.immediate _) =>
              (compSetElem? ls1 dst.localId (.immediate (some v))).map
                fun ls2 => { s with stmt := s.stmt + 1, slots := ls2 }
            | _ => none
          else none
  | .placeMention _ | .intrinsicAssume _ | .intrinsicCopyNonoverlapping _ _ _ _
  | .setDiscriminant _ _ | .unsupported => none

private theorem deallocateLocal_symSlot (slot : SymSlot) (env : SymEnv) :
    deallocateLocal entryMemory (slot.eval env) = .ok entryMemory := by
  cases slot <;> rfl

theorem symStatement_sound {body : Body} {s s' : SymState}
    {stmt : StatementKind} (h : symStatement body s stmt = some s')
    (env : SymEnv) :
    evalStatement body (s.toFrame env) entryMemory ⟨[]⟩ stmt =
      .step (s'.toState env) := by
  cases stmt with
  | placeMention _ | intrinsicAssume _ | intrinsicCopyNonoverlapping _ _ _ _
  | setDiscriminant _ _ | unsupported => cases h
  | nop =>
    cases h
    rfl
  | storageLive l =>
    dsimp only [symStatement] at h
    cases ht : compGetElem? body.locals l with
    | none => rw [ht] at h; cases h
    | some ty =>
      cases hs : compGetElem? s.slots l with
      | none => rw [ht, hs] at h; cases h
      | some old =>
        rw [ht, hs] at h
        dsimp only at h
        cases hSet : compSetElem? s.slots l (liveSymUninitSlot ty) with
        | none => rw [hSet] at h; cases h
        | some ls' =>
          rw [hSet] at h; cases h
          have hMap := setElem?_symSlots env s.slots l (liveSymUninitSlot ty)
          rw [liveSymUninitSlot_eval, hSet] at hMap
          dsimp only [evalStatement, SymState.toFrame]
          rw [← compGetElem?_eq, ht]
          dsimp only
          rw [getElem?_symSlots, hs]
          dsimp only [Option.map]
          rw [hMap, deallocateLocal_symSlot]
          rfl
  | storageDead l =>
    dsimp only [symStatement] at h
    cases hz : Nat.beq l 0 with
    | true => rw [hz] at h; cases h
    | false =>
      rw [hz] at h
      cases hs : compGetElem? s.slots l with
      | none => rw [hs] at h; cases h
      | some old =>
        rw [hs] at h
        dsimp only at h
        cases hSet : compSetElem? s.slots l .dead with
        | none => rw [hSet] at h; cases h
        | some ls' =>
          rw [hSet] at h; cases h
          have hMap := setElem?_symSlots env s.slots l .dead
          rw [hSet] at hMap
          dsimp only [SymSlot.eval] at hMap
          dsimp only [evalStatement, SymState.toFrame]
          rw [hz, ite_prop_false (by decide), getElem?_symSlots, hs]
          dsimp only [Option.map]
          rw [hMap, deallocateLocal_symSlot]
          rfl
  | assign dst rv =>
    dsimp only [symStatement] at h
    cases hp : dst.projection.isEmpty with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp, Bool.not_true, ite_prop_false (by decide)] at h
      cases ht : compGetElem? body.locals dst.localId with
      | none => rw [ht] at h; cases h
      | some dstTy =>
        rw [ht] at h
        dsimp only at h
        cases hr : symRvalue body.locals s.slots dstTy rv with
        | none => rw [hr] at h; cases h
        | some p =>
          cases p with
          | mk v ls1 =>
            rw [hr] at h
            dsimp only at h
            cases hChk : symValCheckTy v dstTy with
            | false => rw [hChk] at h; cases h
            | true =>
              rw [hChk] at h
              cases hs : compGetElem? ls1 dst.localId with
              | none => rw [hs] at h; cases h
              | some sl =>
                cases sl with
                | dead => rw [hs] at h; cases h
                | immediate _ =>
                  rw [hs] at h
                  dsimp only at h
                  cases hSet : compSetElem? ls1 dst.localId (.immediate (some v)) with
                  | none => rw [hSet] at h; cases h
                  | some ls2 =>
                    rw [hSet] at h; cases h
                    have hMap := setElem?_symSlots env ls1 dst.localId
                      (.immediate (some v))
                    rw [hSet] at hMap
                    dsimp only [SymSlot.eval, Option.map] at hMap
                    dsimp only [evalStatement, SymState.toFrame]
                    rw [hp, Bool.not_true, sym_ite_bool_false, ← compGetElem?_eq, ht]
                    dsimp only
                    rw [symRvalue_sound hr env]
                    dsimp only [writePlace]
                    rw [checkVal_of_symValCheckTy hChk env, Bool.not_true,
                      sym_ite_bool_false, getElem?_symSlots, hs]
                    dsimp only [Option.map, SymSlot.eval]
                    rw [hMap]
                    rfl

end Anneal.MirSymExec

end
