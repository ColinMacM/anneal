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
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2ReturnMem
public import Anneal.MirWp.V2StepShield
public import Anneal.SccSharding.BinChunkTree
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec
public import Anneal.MirSymExec.V2.SoundnessOperand

public section

/-!
# Soundness Helpers: Rvalues & Codecs (`Anneal.MirSymExec.V2.SoundnessHelpers`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) soundness lemmas for `symEvalRvalueWithTreesV2` and ergonomic
codec/projection verification helpers, re-exporting
`Anneal.MirSymExec.V2.SoundnessOperand`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.SccSharding

/-! ## 6. Rvalue Soundness & Aggregate / Discriminant / Cast Helpers -/

theorem symMirTyListEq_length :
    ∀ {xs ys : List MirTy}, symMirTyListEq xs ys = true → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: r1, _ :: r2, h =>
    congrArg Nat.succ (symMirTyListEq_length (symBoolAndRight h))

theorem typedArgsMatchV2_of_symMirTyListEq :
    ∀ {typedVals : List (MirTy × Val)} {fieldTys : List MirTy}
      {tys : List MirTy},
      typedVals.map Prod.fst = tys →
      symMirTyListEq tys fieldTys = true →
      typedArgsMatchV2 typedVals fieldTys = true
  | [], [], _, hMap, _ => by cases hMap; rfl
  | [], _ :: _, _, hMap, hEq => by cases hMap; cases hEq
  | _ :: _, [], _, hMap, hEq => by cases hMap; cases hEq
  | hd :: rest, f :: fs, _, hMap, hEq => by
    cases hd with
    | mk ty0 _ =>
      cases hMap
      change (symMirTyEq ty0 f && symMirTyListEq (rest.map Prod.fst) fs) = true at hEq
      change (MirTy.beq ty0 f && typedArgsMatchV2 rest fs) = true
      rw [symMirTyEq_mirTyBeq (symBoolAndLeft hEq),
        typedArgsMatchV2_of_symMirTyListEq rfl (symBoolAndRight hEq)]
      rfl

theorem checkValV2List_of_obs {args : List Val} {base : MemoryState} :
    ∀ {typedSvs : List (MirTy × SymValV2)} {vs : List Val}
      {fieldTys : List MirTy},
      evalSymValsV2From args base (typedSvs.map Prod.snd) = some vs →
      symMirTyListEq (typedSvs.map Prod.fst) fieldTys = true →
      symObligationsHoldV2From args base
        (typedSvs.map (fun p => SymObligationV2.checkVal p.2 p.1)) →
      checkValV2List vs fieldTys = true
  | [], vs, [], hEv, _, _ => by cases hEv; rfl
  | [], _, _ :: _, _, hEq, _ => by cases hEq
  | _ :: _, _, [], _, hEq, _ => by cases hEq
  | (ty, sv) :: rest, vs, fty :: frest, hEv, hEq, hObs => by
    change (match sv.evalFrom args base with
      | none => none
      | some vh =>
        match evalSymValsV2From args base (rest.map Prod.snd) with
        | none => none
        | some vt => some (vh :: vt)) = some vs at hEv
    cases hS : sv.evalFrom args base with
    | none => rw [hS] at hEv; cases hEv
    | some vh =>
      rw [hS] at hEv
      cases hT : evalSymValsV2From args base (rest.map Prod.snd) with
      | none => rw [hT] at hEv; cases hEv
      | some vt =>
        rw [hT] at hEv; cases hEv
        change (symMirTyEq ty fty &&
          symMirTyListEq (rest.map Prod.fst) frest) = true at hEq
        have hTyEq : ty = fty := symMirTyEq_sound (symBoolAndLeft hEq)
        let ⟨⟨v0, hEv0, hChk0⟩, hObsRest⟩ := hObs
        rw [hS] at hEv0; cases hEv0
        change (checkValV2 vh fty && checkValV2List vt frest) = true
        rw [← hTyEq, hChk0]
        exact checkValV2List_of_obs hT (symBoolAndRight hEq) hObsRest

theorem checkValUniformV2_of_obs {args : List Val} {base : MemoryState}
    {dstElem : MirTy} :
    ∀ {typedSvs : List (MirTy × SymValV2)} {vs : List Val},
      evalSymValsV2From args base (typedSvs.map Prod.snd) = some vs →
      symObligationsHoldV2From args base
        (typedSvs.map (fun p => SymObligationV2.checkVal p.2 dstElem)) →
      checkValUniformV2 (fun v => checkValV2 v dstElem) vs = true
  | [], vs, hEv, _ => by cases hEv; rfl
  | (_, sv) :: rest, vs, hEv, hObs => by
    change (match sv.evalFrom args base with
      | none => none
      | some vh =>
        match evalSymValsV2From args base (rest.map Prod.snd) with
        | none => none
        | some vt => some (vh :: vt)) = some vs at hEv
    cases hS : sv.evalFrom args base with
    | none => rw [hS] at hEv; cases hEv
    | some vh =>
      rw [hS] at hEv
      cases hT : evalSymValsV2From args base (rest.map Prod.snd) with
      | none => rw [hT] at hEv; cases hEv
      | some vt =>
        rw [hT] at hEv; cases hEv
        let ⟨⟨v0, hEv0, hChk0⟩, hObsRest⟩ := hObs
        rw [hS] at hEv0; cases hEv0
        change (checkValV2 vh dstElem &&
          checkValUniformV2 (fun v => checkValV2 v dstElem) vt) = true
        rw [hChk0]
        exact checkValUniformV2_of_obs hT hObsRest

private theorem refValidInMem_nonStr_nonSlice_ptr {m : MemoryState}
    {reqMut : Mutability} {pt : MirTy} {v : Val}
    (hUns : isUnsizedTy pt = false)
    (hRef : refValidInMem m reqMut pt v = .ok ()) :
    ∃ p, v = .ptr p := by
  cases v with
  | ptr p => exact ⟨p, rfl⟩
  | slicePtr _ _ =>
    cases pt with
    | str => cases hUns
    | slice _ => cases hUns
    | dynTrait _ => cases hUns
    | ref rm rp =>
      cases rm with
      | shared => cases rp <;> cases hRef
      | «mut» => cases rp <;> cases hRef
    | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
    | rawPtr _ _ | array _ _ | vec _ | box _ | rangeTo _
    | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
    | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRef
  | bool _ | scalar _ | vec _ _ _ | boxPtr _ _ | rangeTo _ | rangeFrom _
  | range _ _ | optionVal _ | char _ | ordering _ | unit | enumVal _ _
  | tuple _ | array _ | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ =>
    cases pt with
    | str => cases hUns
    | slice _ => cases hUns
    | dynTrait _ => cases hUns
    | ref rm rp =>
      cases rm with
      | shared => cases rp <;> cases hRef
      | «mut» => cases rp <;> cases hRef
    | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
    | rawPtr _ _ | array _ _ | vec _ | box _ | rangeTo _ | rangeFrom _
    | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
    | adtEnum _ _ | unsupported => cases hRef

private theorem checkValV2_rawPtr_sized_ptr {reqMut : Mutability} {pt : MirTy}
    {v : Val} (hUns : isUnsizedTy pt = false)
    (hChk : checkValV2 v (.rawPtr reqMut pt) = true) :
    ∃ p, v = .ptr p := by
  cases v with
  | ptr p => exact ⟨p, rfl⟩
  | slicePtr _ _ =>
    cases pt with
    | slice _ | str | dynTrait _ => cases hUns
    | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
    | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _ | rangeTo _
    | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
    | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hChk
  | dynPtr _ _ =>
    cases pt with
    | dynTrait _ => cases hUns
    | bool | int _ _ | unit | never | char | str | ordering | enum _ | tuple _
    | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
    | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
    | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | adtEnum _ _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hChk
  | optionVal o => cases o <;> cases hChk
  | boxPtr _ o => cases o <;> cases hChk
  | bool _ | scalar _ | vec _ _ _ | rangeTo _ | rangeFrom _ | range _ _
  | char _ | ordering _ | unit | enumVal _ _ | tuple _ | array _
  | adtVal _ _ | dynMeta _ | bytes _ => cases hChk

private theorem evalRvalueV2_addressOf_deref_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {srcMut reqMut : Mutability} {pt : MirTy} {v : Val}
    {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.rawPtr srcMut pt))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hMut : (Mutability.beq srcMut .shared &&
      Mutability.beq reqMut .mut) = false) :
    evalRvalueV2 bodyLocals locals mem (.rawPtr reqMut pt)
      (.addressOf reqMut ⟨lid, [.deref]⟩) vtables = .ok (v, locals, mem) := by
  dsimp only [evalRvalueV2, evalAddressOfRvalueV2]
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false hMut, ite_bool_false (by rw [mirTy_beq_refl]; rfl)]

private theorem evalRvalueV2_fakeAddressOf_deref_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {isRef : Bool} {srcMut : Mutability} {pt : MirTy} {v : Val}
    {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (if isRef then .ref srcMut pt else .rawPtr srcMut pt))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hOv : isOverflowPairTy pt = false)
    (hNoDyn : isRef = true → tyHasDynV2 pt = false)
    (hRef : isRef = true → refValidInMem mem srcMut pt v = .ok ()) :
    evalRvalueV2 bodyLocals locals mem (.rawPtr .shared pt)
      (.fakeAddressOf ⟨lid, [.deref]⟩) vtables = .ok (v, locals, mem) := by
  cases isRef with
  | true =>
    rw [ite_bool_true rfl] at hTy
    have hRefVT : refValidInMemWithVTables vtables mem srcMut pt v = .ok () := by
      have hR := hRef rfl
      have hND := hNoDyn rfl
      cases pt with
      | dynTrait _ => cases hND
      | bool | int _ _ | unit | never | char | str | ordering | enum _
      | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
      | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
      | unsupported => exact hR
    dsimp only [evalRvalueV2, evalFakeAddressOfRvalueV2]
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_false (by rw [hOv, mirTy_beq_refl]; rfl), hRefVT]
  | false =>
    rw [ite_bool_false rfl] at hTy
    dsimp only [evalRvalueV2, evalFakeAddressOfRvalueV2]
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_false (by rw [hOv, mirTy_beq_refl]; rfl)]

private theorem evalDiscriminant_val_eq {bodyLocals : List MirTy}
    {ls : List LocalSlot} {memState : MemoryState} {place : Place}
    {srcTy dstTy : MirTy} {v0 dv : Val} {vtables : List VTableDesc}
    (hPlace :
      (place.projection = [] ∧
        Trusted.MirSemantics.getElem? bodyLocals place.localId = some srcTy ∧
        Trusted.MirSemantics.getElem? ls place.localId = some (.immediate (some v0))) ∨
      (place.projection = [.deref] ∧
        readPlaceV2 bodyLocals ls memState false place =
          .ok (srcTy, some v0, ls, memState)))
    (hDisc : valDiscriminant? srcTy dstTy v0 = some dv) :
    evalRvalueV2 bodyLocals ls memState dstTy (.discriminant place) vtables =
      .ok (dv, ls, memState) := by
  dsimp only [evalRvalueV2]
  refine Or.elim hPlace ?_ ?_ <;> (
    intro h
    first
      | (have hEmpty : (!place.projection.isEmpty) = false := by rw [h.1]; rfl
         rw [ite_bool_false hEmpty, h.2.1, h.2.2]
         dsimp only)
      | (have hNotEmpty : (!place.projection.isEmpty) = true := by rw [h.1]; rfl
         rw [ite_bool_true hNotEmpty, h.2]
         dsimp only)
    dsimp only [valDiscriminant?] at hDisc
    cases srcTy with
    | enum ety =>
      dsimp only at hDisc; dsimp only
      cases hEq : MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned) with
      | false =>
        rw [hEq, Bool.not_false, ite_bool_true rfl] at hDisc; cases hDisc
      | true =>
        rw [hEq] at hDisc
        rw [Bool.not_true] at hDisc; rw [Bool.not_true]
        rw [ite_bool_false rfl] at hDisc; rw [ite_bool_false rfl]
        dsimp only [evalDiscriminantOfVal] at hDisc; dsimp only [evalDiscriminantOfVal]
        cases hAdm : enumAdmitted ety with
        | false =>
          rw [hAdm, Bool.not_false, ite_bool_true rfl] at hDisc; cases hDisc
        | true =>
          rw [hAdm] at hDisc
          rw [Bool.not_true] at hDisc; rw [Bool.not_true]
          rw [ite_bool_false rfl] at hDisc; rw [ite_bool_false rfl]
          cases hTR : ety.tagRepr with
          | zeroSized =>
            rw [hTR] at hDisc
            cases v0 with
            | enumVal ety' idx =>
              dsimp only at hDisc; dsimp only
              cases hCond : (EnumTy.beq ety ety' && Nat.beq idx 0) with
              | false => rw [hCond] at hDisc; cases hDisc
              | true =>
                rw [hCond, ite_bool_true rfl] at hDisc
                rw [ite_bool_true rfl]
                cases hG : Trusted.MirSemantics.getElem? ety.discriminants 0 with
                | none => rw [hG] at hDisc; cases hDisc
                | some d => rw [hG] at hDisc; cases hDisc; rfl
            | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
            | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
            | ordering _ | unit | tuple _ | array _ | adtVal _ _
            | dynPtr _ _ | dynMeta _ | bytes _ =>
              dsimp only at hDisc; cases hDisc
          | scalar _ _ =>
            rw [hTR] at hDisc
            cases v0 with
            | enumVal ety' idx =>
              dsimp only at hDisc; dsimp only
              cases hCond : (EnumTy.beq ety ety' &&
                  Nat.blt idx ety.discriminants.length) with
              | false => rw [hCond] at hDisc; cases hDisc
              | true =>
                rw [hCond, ite_bool_true rfl] at hDisc
                rw [ite_bool_true rfl]
                cases hG : Trusted.MirSemantics.getElem? ety.discriminants idx with
                | none => rw [hG] at hDisc; cases hDisc
                | some d => rw [hG] at hDisc; cases hDisc; rfl
            | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
            | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
            | ordering _ | unit | tuple _ | array _ | adtVal _ _
            | dynPtr _ _ | dynMeta _ | bytes _ =>
              dsimp only at hDisc; cases hDisc
    | ordering =>
      dsimp only at hDisc; dsimp only
      cases hEq : MirTy.beq dstTy (.int .i8 true) with
      | false => rw [hEq] at hDisc; cases hDisc
      | true =>
        rw [hEq] at hDisc
        rw [Bool.not_true] at hDisc; rw [Bool.not_true]
        rw [ite_bool_false rfl] at hDisc; rw [ite_bool_false rfl]
        cases v0 with
        | ordering ord => cases hDisc; rfl
        | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
        | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _ | unit
        | enumVal _ _ | tuple _ | array _ | adtVal _ _ | dynPtr _ _
        | dynMeta _ | bytes _ => cases hDisc
    | option inner =>
      dsimp only at hDisc; dsimp only
      cases hEq : MirTy.beq dstTy (.int .isize true) with
      | false => rw [hEq] at hDisc; cases hDisc
      | true =>
        rw [hEq] at hDisc
        rw [Bool.not_true] at hDisc; rw [Bool.not_true]
        rw [ite_bool_false rfl] at hDisc; rw [ite_bool_false rfl]
        cases v0 with
        | optionVal optV => cases hDisc; rfl
        | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
        | rangeTo _ | rangeFrom _ | range _ _ | char _ | ordering _ | unit
        | enumVal _ _ | tuple _ | array _ | adtVal _ _ | dynPtr _ _
        | dynMeta _ | bytes _ => cases hDisc
    | adtEnum l vs =>
      dsimp only at hDisc; dsimp only
      dsimp only [evalAdtDiscriminantOfVal] at hDisc; dsimp only [evalAdtDiscriminantOfVal]
      cases hEq : MirTy.beq dstTy (.int l.discrWidth l.discrSigned) with
      | false =>
        rw [hEq, Bool.not_false, ite_bool_true rfl] at hDisc
        cases hDisc
      | true =>
        rw [hEq] at hDisc
        rw [Bool.not_true] at hDisc; rw [Bool.not_true]
        rw [ite_bool_false rfl] at hDisc
        rw [ite_bool_false rfl]
        cases v0 with
        | adtVal vi pv =>
          dsimp only at hDisc; dsimp only
          cases hG : Trusted.MirSemantics.getElem? l.discriminants vi with
          | none => rw [hG] at hDisc; cases hDisc
          | some d => rw [hG] at hDisc; cases hDisc; rfl
        | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
        | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
        | ordering _ | unit | enumVal _ _ | tuple _ | array _ | dynPtr _ _
        | dynMeta _ | bytes _ =>
          cases hDisc
    | recAdt id defn =>
      cases defn with
      | adtEnum l vs =>
        dsimp only at hDisc; dsimp only
        dsimp only [evalAdtDiscriminantOfVal] at hDisc; dsimp only [evalAdtDiscriminantOfVal]
        cases hEq : MirTy.beq dstTy (.int l.discrWidth l.discrSigned) with
        | false =>
          rw [hEq, Bool.not_false, ite_bool_true rfl] at hDisc
          cases hDisc
        | true =>
          rw [hEq] at hDisc
          rw [Bool.not_true] at hDisc; rw [Bool.not_true]
          rw [ite_bool_false rfl] at hDisc
          rw [ite_bool_false rfl]
          cases v0 with
          | adtVal vi pv =>
            dsimp only at hDisc; dsimp only
            cases hG : Trusted.MirSemantics.getElem? l.discriminants vi with
            | none => rw [hG] at hDisc; cases hDisc
            | some d => rw [hG] at hDisc; cases hDisc; rfl
          | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
          | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
          | ordering _ | unit | enumVal _ _ | tuple _ | array _ | dynPtr _ _
          | dynMeta _ | bytes _ =>
            cases hDisc
      | bool | int _ _ | unit | never | char | str | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
      | unsupported => cases hDisc
    | bool | int _ _ | unit | never | char | str | tuple _ | ref _ _
    | rawPtr _ _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
    | rangeFrom _ | range _ | struct_ _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hDisc)

theorem symEvalRvalueWithTreesV2_sound {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState}
    {slots slots1 : BinTree SymSlotV2} {ls : List LocalSlot}
    {m : SymMemV2} {memState : MemoryState} {dstTy : MirTy}
    {rv : Rvalue} {sv : SymValV2} {obs : List SymObligationV2} {v : Val}
    {vtables : List VTableDesc}
    (hMem : m.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hRv : symEvalRvalueWithTreesV2 (binTreeOfList bodyLocals) slots m dstTy rv =
      some (sv, slots1, obs))
    (hObs : symObligationsHoldV2From args base obs)
    (hEv : sv.evalFrom args base = some v) :
    ∃ ls1,
      BinChunkTree.wf slots1 = true ∧
      concretizeLocalsV2From args base slots1 = some ls1 ∧
      evalRvalueV2 bodyLocals ls memState dstTy rv vtables = .ok (v, ls1, memState) := by
  cases rv with
  | use opnd =>
    dsimp only [symEvalRvalueWithTreesV2] at hRv
    cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m opnd with
    | none => rw [hOp] at hRv; cases hRv
    | some r =>
      let (srcTy, sv0, s1, opObs) := r
      rw [hOp] at hRv; dsimp only at hRv
      cases hEq : symMirTyEq srcTy dstTy with
      | false => rw [hEq] at hRv; cases hRv
      | true =>
        rw [hEq, ite_bool_true rfl] at hRv; cases hRv
        let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
          symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hObs hEv
        refine ⟨ls1, hWf1, hConc1, ?_⟩
        dsimp only [evalRvalueV2]; rw [hSlot]; dsimp only
        rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl)]
  | useRetag opnd =>
    dsimp only [symEvalRvalueWithTreesV2] at hRv
    cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m opnd with
    | none => rw [hOp] at hRv; cases hRv
    | some r =>
      let (srcTy, sv0, s1, opObs) := r
      rw [hOp] at hRv; dsimp only at hRv
      cases hCond : (symMirTyEq srcTy dstTy && !tyHasDynV2 srcTy) with
      | false => rw [hCond] at hRv; cases hRv
      | true =>
        rw [hCond, ite_bool_true rfl] at hRv; cases hRv
        have hEq : symMirTyEq srcTy dstTy = true := symBoolAndLeft hCond
        have hNoDyn : tyHasDynV2 srcTy = false :=
          bool_not_true_eq_false (symBoolAndRight hCond)
        let ⟨hOpObs, hRefObs⟩ := symObligationsHoldV2_appendObs.mp hObs
        let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
          symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs hEv
        let ⟨⟨ms0, v0, hM0, hEv0, hRef0⟩, _⟩ := hRefObs
        rw [hMem] at hM0; cases hM0
        rw [hEv] at hEv0; cases hEv0
        refine ⟨ls1, hWf1, hConc1, ?_⟩
        dsimp only [evalRvalueV2]; rw [hSlot]; dsimp only
        rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl)]
        rw [hNoDyn, Bool.not_false, ite_bool_true rfl]
        rw [ite_bool_false (by rw [hRef0]; rfl)]
  | ref reqMut p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | nil => cases hRv
      | cons e rest =>
        cases e with
        | field _ _ | index _ | constantIndex _ _ _ | subslice _ _ _
        | downcast _ | unsupported =>
          cases rest <;> cases hRv
        | deref =>
          cases rest with
          | cons _ _ => cases hRv
          | nil =>
            dsimp only [symEvalRvalueWithTreesV2, isSingleDerefProj, isDerefProj]
              at hRv
            cases dstTy with
            | ref dstMut dstPt =>
              dsimp only [asRefTy?] at hRv
              rw [binTreeGet?_ofList] at hRv
              cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
              | none => rw [hTy] at hRv; cases hRv
              | some sty =>
                rw [hTy] at hRv
                cases hSl : binTreeGet? slots lid with
                | none => rw [hSl] at hRv; cases hRv
                | some sl =>
                  rw [hSl] at hRv
                  cases sl with
                  | dead | uninit _ | partialTuple _ => cases hRv
                  | val sv0 =>
                    cases sty with
                    | ref srcMut srcPt =>
                      dsimp only [asRefTy?] at hRv
                      cases hCond : (Mutability.beq reqMut dstMut &&
                          symMirTyEq srcPt dstPt &&
                          !(Mutability.beq srcMut .shared &&
                            Mutability.beq reqMut .mut) && !tyHasDynV2 dstPt) with
                      | false => rw [hCond] at hRv; cases hRv
                      | true =>
                        rw [hCond, ite_bool_true rfl] at hRv; cases hRv
                        have hCond3 := symBoolAndLeft hCond
                        have hMutEq : reqMut = dstMut :=
                          symMut_beq_sound
                            (symBoolAndLeft (symBoolAndLeft hCond3))
                        have hPtEq : srcPt = dstPt :=
                          symMirTyEq_sound
                            (symBoolAndRight (symBoolAndLeft hCond3))
                        have hMutOk : (Mutability.beq srcMut .shared &&
                            Mutability.beq reqMut .mut) = false :=
                          bool_not_true_eq_false (symBoolAndRight hCond3)
                        have hNoDyn : tyHasDynV2 dstPt = false :=
                          bool_not_true_eq_false (symBoolAndRight hCond)
                        subst hMutEq; subst hPtEq
                        let ⟨c, hSlC, hLsGet⟩ :=
                          binTreeToListMapOpt_get? hWf hConc hSl
                        dsimp only [SymSlotV2.concretizeFrom] at hSlC
                        rw [hEv] at hSlC; cases hSlC
                        let ⟨⟨ms0, v0, hM0, hEv0, hRefOk⟩, _⟩ := hObs
                        rw [hMem] at hM0; cases hM0
                        rw [hEv] at hEv0; cases hEv0
                        exact ⟨ls, hWf, hConc,
                          evalRvalueV2_ref_deref_ok hTy hLsGet hMutOk hRefOk hNoDyn⟩
                    | bool | int _ _ | char | ordering | unit | never | enum _
                    | tuple _ | rawPtr _ _ | slice _ | str | array _ _ | vec _
                    | box _ | rangeTo _ | rangeFrom _ | range _ | option _
                    | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                    | unsupported =>
                      dsimp only [asRefTy?] at hRv; cases hRv
            | bool | int _ _ | char | ordering | unit | never | enum _
            | tuple _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _
            | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
            | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
              dsimp only [asRefTy?] at hRv; cases hRv
  | addressOf reqMut p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | nil => cases hRv
      | cons e rest =>
        cases e with
        | field _ _ | index _ | constantIndex _ _ _ | subslice _ _ _
        | downcast _ | unsupported =>
          cases rest <;> cases hRv
        | deref =>
          cases rest with
          | cons _ _ => cases hRv
          | nil =>
            dsimp only [symEvalRvalueWithTreesV2, isSingleDerefProj, isDerefProj]
              at hRv
            cases dstTy with
            | rawPtr dstMut dstPt =>
              dsimp only [asRawPtrTy?] at hRv
              rw [binTreeGet?_ofList] at hRv
              cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
              | none => rw [hTy] at hRv; cases hRv
              | some sty =>
                rw [hTy] at hRv
                cases hSl : binTreeGet? slots lid with
                | none => rw [hSl] at hRv; cases hRv
                | some sl =>
                  rw [hSl] at hRv
                  cases sl with
                  | dead | uninit _ | partialTuple _ => cases hRv
                  | val sv0 =>
                    cases sty with
                    | rawPtr srcMut srcPt =>
                      dsimp only [asRawPtrTy?] at hRv
                      cases hCond : (Mutability.beq reqMut dstMut &&
                          symMirTyEq srcPt dstPt &&
                          !(Mutability.beq srcMut .shared &&
                            Mutability.beq reqMut .mut)) with
                      | false => rw [hCond] at hRv; cases hRv
                      | true =>
                        rw [hCond, ite_bool_true rfl] at hRv; cases hRv
                        have hMutEq : reqMut = dstMut :=
                          symMut_beq_sound
                            (symBoolAndLeft (symBoolAndLeft hCond))
                        have hPtEq : srcPt = dstPt :=
                          symMirTyEq_sound
                            (symBoolAndRight (symBoolAndLeft hCond))
                        have hMutOk : (Mutability.beq srcMut .shared &&
                            Mutability.beq reqMut .mut) = false :=
                          bool_not_true_eq_false (symBoolAndRight hCond)
                        subst hMutEq; subst hPtEq
                        let ⟨c, hSlC, hLsGet⟩ :=
                          binTreeToListMapOpt_get? hWf hConc hSl
                        dsimp only [SymSlotV2.concretizeFrom] at hSlC
                        rw [hEv] at hSlC; cases hSlC
                        exact ⟨ls, hWf, hConc,
                          evalRvalueV2_addressOf_deref_ok hTy hLsGet hMutOk⟩
                    | bool | int _ _ | char | ordering | unit | never | enum _
                    | tuple _ | ref _ _ | slice _ | str | array _ _ | vec _
                    | box _ | rangeTo _ | rangeFrom _ | range _ | option _
                    | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                    | unsupported =>
                      dsimp only [asRawPtrTy?] at hRv; cases hRv
            | bool | int _ _ | char | ordering | unit | never | enum _
            | tuple _ | ref _ _ | slice _ | str | array _ _ | vec _ | box _
            | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
            | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
              dsimp only [asRawPtrTy?] at hRv; cases hRv
  | fakeAddressOf p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | nil => cases hRv
      | cons e rest =>
        cases e with
        | field _ _ | index _ | constantIndex _ _ _ | subslice _ _ _
        | downcast _ | unsupported =>
          cases rest <;> cases hRv
        | deref =>
          cases rest with
          | cons _ _ => cases hRv
          | nil =>
            dsimp only [symEvalRvalueWithTreesV2, isSingleDerefProj, isDerefProj]
              at hRv
            rw [binTreeGet?_ofList] at hRv
            cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
            | none => rw [hTy] at hRv; cases hRv
            | some baseTy =>
              rw [hTy] at hRv
              cases hSl : binTreeGet? slots lid with
              | none => rw [hSl] at hRv; cases hRv
              | some sl =>
                rw [hSl] at hRv
                cases sl with
                | dead | uninit _ | partialTuple _ => cases hRv
                | val sv0 =>
                  cases baseTy with
                  | ref srcMut pt =>
                    dsimp only [asPtrOrRefTy?] at hRv
                    cases hCond : (!isOverflowPairTy pt &&
                        symMirTyEq dstTy (.rawPtr .shared pt) &&
                        (!true || !tyHasDynV2 pt)) with
                    | false => rw [hCond] at hRv; cases hRv
                    | true =>
                      rw [hCond, ite_bool_true rfl] at hRv; cases hRv
                      have hCond2 := symBoolAndLeft hCond
                      have hOv : isOverflowPairTy pt = false :=
                        bool_not_true_eq_false (symBoolAndLeft hCond2)
                      have hDstEq : dstTy = .rawPtr .shared pt :=
                        symMirTyEq_sound (symBoolAndRight hCond2)
                      have hNoDyn : tyHasDynV2 pt = false :=
                        bool_not_true_eq_false (symBoolAndRight hCond)
                      subst hDstEq
                      let ⟨c, hSlC, hLsGet⟩ :=
                        binTreeToListMapOpt_get? hWf hConc hSl
                      dsimp only [SymSlotV2.concretizeFrom] at hSlC
                      rw [hEv] at hSlC; cases hSlC
                      let ⟨⟨ms0, v0, hM0, hEv0, hRefOk⟩, _⟩ := hObs
                      rw [hMem] at hM0; cases hM0
                      rw [hEv] at hEv0; cases hEv0
                      exact ⟨ls, hWf, hConc,
                        evalRvalueV2_fakeAddressOf_deref_ok (isRef := true)
                          hTy hLsGet hOv (fun _ => hNoDyn) (fun _ => hRefOk)⟩
                  | rawPtr srcMut pt =>
                    dsimp only [asPtrOrRefTy?] at hRv
                    cases hCond : (!isOverflowPairTy pt &&
                        symMirTyEq dstTy (.rawPtr .shared pt) &&
                        (!false || !tyHasDynV2 pt)) with
                    | false => rw [hCond] at hRv; cases hRv
                    | true =>
                      rw [hCond, ite_bool_true rfl] at hRv; cases hRv
                      have hCond2 := symBoolAndLeft hCond
                      have hOv : isOverflowPairTy pt = false :=
                        bool_not_true_eq_false (symBoolAndLeft hCond2)
                      have hDstEq : dstTy = .rawPtr .shared pt :=
                        symMirTyEq_sound (symBoolAndRight hCond2)
                      subst hDstEq
                      let ⟨c, hSlC, hLsGet⟩ :=
                        binTreeToListMapOpt_get? hWf hConc hSl
                      dsimp only [SymSlotV2.concretizeFrom] at hSlC
                      rw [hEv] at hSlC; cases hSlC
                      exact ⟨ls, hWf, hConc,
                        evalRvalueV2_fakeAddressOf_deref_ok (isRef := false)
                          hTy hLsGet hOv (fun h => by cases h) (fun h => by cases h)⟩
                  | bool | int _ _ | char | ordering | unit | never | enum _
                  | tuple _ | slice _ | str | array _ _ | vec _ | box _
                  | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
                  | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
                    dsimp only [asPtrOrRefTy?] at hRv; cases hRv
  | unaryOp uop opnd =>
    cases uop with
    | not =>
      dsimp only [symEvalRvalueWithTreesV2] at hRv
      cases dstTy with
      | bool =>
        dsimp only [isBoolTy] at hRv
        cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m
            opnd with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          let (srcTy, sv0, s1, opObs) := r
          rw [hOp] at hRv
          cases srcTy with
          | bool =>
            cases hRv
            let ⟨hOpObs, hChkObs⟩ := symObligationsHoldV2_appendObs.mp hObs
            let ⟨⟨v0, hEv0, hChkB⟩, _⟩ := hChkObs
            let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
              symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs hEv0
            cases hV0 : v0 with
            | bool b =>
              have hEvRes :
                  (SymValV2.boolNot sv0).evalFrom args base = some (.bool (!b)) := by
                rw [SymValV2.evalFrom_boolNot, hEv0, hV0]; rfl
              rw [hEvRes] at hEv; cases hEv
              refine ⟨ls1, hWf1, hConc1, ?_⟩
              dsimp only [evalRvalueV2]
              rw [evalPrimitiveOperandV2_of_slot (hV0 ▸ hSlot)]
              rfl
            | optionVal o => rw [hV0] at hChkB; cases o <;> cases hChkB
            | boxPtr _ o => rw [hV0] at hChkB; cases o <;> cases hChkB
            | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
            | slicePtr _ _ | tuple _ | array _ | rangeTo _ | rangeFrom _
            | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _
            | bytes _ =>
              rw [hV0] at hChkB; cases hChkB
          | int _ _ | char | ordering | unit | never | tuple _ | enum _
          | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _
          | rangeFrom _ | option _ | range _ | box _ | vec _ | struct_ _ _
          | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRv
      | int dw ds =>
        dsimp only [isBoolTy, asIntTy?] at hRv
        cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m
            opnd with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          let (srcTy, sv0, s1, opObs) := r
          rw [hOp] at hRv; dsimp only at hRv
          cases hEq : symMirTyEq srcTy (.int dw ds) with
          | false => rw [hEq] at hRv; cases hRv
          | true =>
            rw [hEq, ite_bool_true rfl] at hRv; cases hRv
            rw [SymValV2.evalFrom_unOp] at hEv
            cases hEv0 : sv0.evalFrom args base with
            | none => rw [hEv0] at hEv; cases hEv
            | some v0 =>
              rw [hEv0] at hEv
              dsimp only [valUnOp?] at hEv
              cases hUn : evalUnOp .not v0 with
              | error _ => rw [hUn] at hEv; cases hEv
              | ok res =>
                rw [hUn] at hEv; cases hEv
                let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
                  symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hObs hEv0
                have hSrcEq : srcTy = .int dw ds := symMirTyEq_sound hEq
                subst hSrcEq
                refine ⟨ls1, hWf1, hConc1, ?_⟩
                dsimp only [evalRvalueV2]
                rw [evalPrimitiveOperandV2_of_slot_ty rfl hSlot]
                dsimp only; rw [hUn]
      | char | ordering | unit | never | tuple _ | enum _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
      | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
      | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
        dsimp only [isBoolTy, asIntTy?] at hRv; cases hRv
    | neg =>
      dsimp only [symEvalRvalueWithTreesV2] at hRv
      cases dstTy with
      | int dw ds =>
        dsimp only [asIntTy?] at hRv
        cases ds with
        | false => cases hRv
        | true =>
          cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m
              opnd with
          | none => rw [hOp] at hRv; cases hRv
          | some r =>
            let (srcTy, sv0, s1, opObs) := r
            rw [hOp] at hRv; dsimp only at hRv
            cases hEq : symMirTyEq srcTy (.int dw true) with
            | false => rw [hEq] at hRv; cases hRv
            | true =>
              rw [hEq, ite_bool_true rfl] at hRv; cases hRv
              rw [SymValV2.evalFrom_unOp] at hEv
              cases hEv0 : sv0.evalFrom args base with
              | none => rw [hEv0] at hEv; cases hEv
              | some v0 =>
                rw [hEv0] at hEv
                dsimp only [valUnOp?] at hEv
                cases hUn : evalUnOp .neg v0 with
                | error _ => rw [hUn] at hEv; cases hEv
                | ok res =>
                  rw [hUn] at hEv; cases hEv
                  let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
                    symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hObs hEv0
                  have hSrcEq : srcTy = .int dw true := symMirTyEq_sound hEq
                  subst hSrcEq
                  refine ⟨ls1, hWf1, hConc1, ?_⟩
                  dsimp only [evalRvalueV2]
                  rw [evalPrimitiveOperandV2_of_slot_ty rfl hSlot]
                  dsimp only; rw [hUn]
      | bool | char | ordering | unit | never | tuple _ | enum _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
      | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
      | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
        dsimp only [asIntTy?] at hRv; cases hRv
    | ptrMetadata =>
      dsimp only [symEvalRvalueWithTreesV2] at hRv
      cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m
          opnd with
      | none => rw [hOp] at hRv; cases hRv
      | some r =>
        let (srcTy, sv0, s1, opObs) := r
        rw [hOp] at hRv; dsimp only at hRv
        cases srcTy with
        | ref srcMut pt =>
          cases pt with
          | slice elem =>
            cases hEq : symMirTyEq dstTy (.int .isize false) with
            | false => rw [hEq] at hRv; cases hRv
            | true =>
              rw [hEq, ite_bool_true rfl] at hRv; cases hRv
              rw [SymValV2.evalFrom_sliceLen] at hEv
              cases hEv0 : sv0.evalFrom args base with
              | none => rw [hEv0] at hEv; cases hEv
              | some v0 =>
                rw [hEv0] at hEv
                cases v0 with
                | slicePtr p len =>
                  cases hEv
                  let ⟨hOpObs, hRefObs⟩ := symObligationsHoldV2_appendObs.mp hObs
                  let ⟨⟨ms0, v1, hM0, hEv1, hRefOk⟩, _⟩ := hRefObs
                  rw [hMem] at hM0; cases hM0
                  rw [hEv0] at hEv1; cases hEv1
                  let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
                    symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs hEv0
                  refine ⟨ls1, hWf1, hConc1, ?_⟩
                  dsimp only [evalRvalueV2]
                  rw [hSlot]
                  dsimp only
                  rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl), hRefOk]
                | bool _ | scalar _ | ptr _ | vec _ _ _ | boxPtr _ _
                | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
                | ordering _ | unit | enumVal _ _ | tuple _ | array _
                | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hEv
          | str =>
            cases hEq : symMirTyEq dstTy (.int .isize false) with
            | false => rw [hEq] at hRv; cases hRv
            | true =>
              rw [hEq, ite_bool_true rfl] at hRv; cases hRv
              rw [SymValV2.evalFrom_sliceLen] at hEv
              cases hEv0 : sv0.evalFrom args base with
              | none => rw [hEv0] at hEv; cases hEv
              | some v0 =>
                rw [hEv0] at hEv
                cases v0 with
                | slicePtr p len =>
                  cases hEv
                  let ⟨hOpObs, hRefObs⟩ := symObligationsHoldV2_appendObs.mp hObs
                  let ⟨⟨ms0, v1, hM0, hEv1, hRefOk⟩, _⟩ := hRefObs
                  rw [hMem] at hM0; cases hM0
                  rw [hEv0] at hEv1; cases hEv1
                  let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
                    symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs hEv0
                  refine ⟨ls1, hWf1, hConc1, ?_⟩
                  dsimp only [evalRvalueV2]
                  rw [hSlot]
                  dsimp only
                  rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl), hRefOk]
                | bool _ | scalar _ | ptr _ | vec _ _ _ | boxPtr _ _
                | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
                | ordering _ | unit | enumVal _ _ | tuple _ | array _
                | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hEv
          | dynTrait _ => dsimp only at hRv; cases hRv
          | bool | int _ _ | unit | never | char | ordering | enum _
          | tuple _ | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _
          | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
          | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
            dsimp only at hRv
            let ⟨hCond, hEqSome⟩ := ite_some_eq_some hRv
            cases hEqSome
            cases hEv
            have hUns := bool_not_true_eq_false (symBoolAndLeft hCond)
            have hDst := symMirTyEq_mirTyBeq (symBoolAndRight hCond)
            let ⟨hOpObs, hRefObs⟩ := symObligationsHoldV2_appendObs.mp hObs
            let ⟨⟨ms0, v0, hM0, hEv0, hRefOk⟩, _⟩ := hRefObs
            rw [hMem] at hM0; cases hM0
            let ⟨p, hPEq⟩ := refValidInMem_nonStr_nonSlice_ptr hUns hRefOk
            subst hPEq
            let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
              symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs hEv0
            refine ⟨ls1, hWf1, hConc1, ?_⟩
            dsimp only [evalRvalueV2]
            rw [hSlot]
            dsimp only
            rw [ite_bool_false (by rw [hUns, hDst]; rfl), hRefOk]
        | rawPtr srcMut pt =>
          cases pt with
          | slice elem =>
            cases hEq : symMirTyEq dstTy (.int .isize false) with
            | false => rw [hEq] at hRv; cases hRv
            | true =>
              rw [hEq, ite_bool_true rfl] at hRv; cases hRv
              rw [SymValV2.evalFrom_sliceLen] at hEv
              cases hEv0 : sv0.evalFrom args base with
              | none => rw [hEv0] at hEv; cases hEv
              | some v0 =>
                rw [hEv0] at hEv
                cases v0 with
                | slicePtr p len =>
                  cases hEv
                  let ⟨hOpObs, _⟩ := symObligationsHoldV2_appendObs.mp hObs
                  let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
                    symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs hEv0
                  refine ⟨ls1, hWf1, hConc1, ?_⟩
                  dsimp only [evalRvalueV2]
                  rw [hSlot]
                  dsimp only
                  rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl)]
                | bool _ | scalar _ | ptr _ | vec _ _ _ | boxPtr _ _
                | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
                | ordering _ | unit | enumVal _ _ | tuple _ | array _
                | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hEv
          | dynTrait _ => dsimp only at hRv; cases hRv
          | str | bool | int _ _ | unit | never | char | ordering | enum _
          | tuple _ | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _
          | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
          | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
            dsimp only at hRv
            let ⟨hCond, hEqSome⟩ := ite_some_eq_some hRv
            cases hEqSome
            cases hEv
            have hUns := bool_not_true_eq_false (symBoolAndLeft hCond)
            have hDst := symMirTyEq_mirTyBeq (symBoolAndRight hCond)
            let ⟨hOpObs, hChkObs⟩ := symObligationsHoldV2_appendObs.mp hObs
            let ⟨⟨v0, hEv0, hChk⟩, _⟩ := hChkObs
            let ⟨p, hPEq⟩ := checkValV2_rawPtr_sized_ptr hUns hChk
            subst hPEq
            let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
              symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs hEv0
            refine ⟨ls1, hWf1, hConc1, ?_⟩
            dsimp only [evalRvalueV2]
            rw [hSlot]
            dsimp only
            rw [ite_bool_false (by rw [hUns, hDst]; rfl)]
        | bool | int _ _ | unit | never | char | str | ordering | enum _
        | tuple _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
        | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
        | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRv
  | binaryOp op lhs rhs =>
    dsimp only [symEvalRvalueWithTreesV2] at hRv
    cases hNoOff : isNotOffsetBinOp op with
    | false => rw [hNoOff] at hRv; cases hRv
    | true =>
      rw [hNoOff, ite_bool_true rfl] at hRv
      cases hL : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m lhs with
      | none => rw [hL] at hRv; cases hRv
      | some rl =>
        let (lTy, lSv, s1, obs1) := rl
        rw [hL] at hRv; dsimp only at hRv
        cases hPL : isPrimitiveReadableTy lTy with
        | false => rw [hPL] at hRv; cases hRv
        | true =>
          rw [hPL, ite_bool_true rfl] at hRv
          cases hR : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) s1 m rhs with
          | none => rw [hR] at hRv; cases hRv
          | some rr =>
            let (rTy, rSv, s2, obs2) := rr
            rw [hR] at hRv; dsimp only at hRv
            cases hPR : isPrimitiveReadableTy rTy with
            | false => rw [hPR] at hRv; cases hRv
            | true =>
              rw [hPR, ite_bool_true rfl] at hRv
              cases hRet : symBinOpRetTy? op lTy rTy with
              | none => rw [hRet] at hRv; cases hRv
              | some resTy =>
                rw [hRet] at hRv; dsimp only at hRv
                cases hEq : symMirTyEq resTy dstTy with
                | false => rw [hEq] at hRv; cases hRv
                | true =>
                  rw [hEq, ite_bool_true rfl] at hRv; cases hRv
                  let ⟨hObs1, hObs2⟩ := symObligationsHoldV2_appendObs.mp hObs
                  rw [SymValV2.evalFrom_binOp] at hEv
                  cases hEvL : lSv.evalFrom args base with
                  | none => rw [hEvL] at hEv; cases hEv
                  | some lv =>
                    rw [hEvL] at hEv
                    cases hEvR : rSv.evalFrom args base with
                    | none => rw [hEvR] at hEv; cases hEv
                    | some rv0 =>
                      rw [hEvR] at hEv
                      dsimp only [valBinOp?] at hEv
                      cases hBin : evalBinOp op lv rv0 with
                      | error _ => rw [hBin] at hEv; cases hEv
                      | ok res =>
                        rw [hBin] at hEv; cases hEv
                        let ⟨ls1, hWf1, hConc1, hSlotL⟩ :=
                          symEvalOperandWithTreesV2_sound hMem hWf hConc hL hObs1 hEvL
                        let ⟨ls2, hWf2, hConc2, hSlotR⟩ :=
                          symEvalOperandWithTreesV2_sound hMem hWf1 hConc1 hR hObs2 hEvR
                        have hPrimL := evalPrimitiveOperandV2_of_slot_ty hPL hSlotL
                        have hPrimR := evalPrimitiveOperandV2_of_slot_ty hPR hSlotR
                        refine ⟨ls2, hWf2, hConc2, ?_⟩
                        cases op with
                        | offset => cases hNoOff
                        | add | addUnchecked | addWithOverflow
                        | sub | subUnchecked | subWithOverflow
                        | mul | mulUnchecked | mulWithOverflow
                        | div | rem | bitXor | bitAnd | bitOr
                        | shl | shlUnchecked | shr | shrUnchecked
                        | eq | lt | le | ne | ge | gt | cmp =>
                          dsimp only [evalRvalueV2]
                          rw [hPrimL]; dsimp only; rw [hPrimR]; dsimp only; rw [hBin]
  | cast kind opnd castTy =>
    cases kind with
    | intToPtr | ptrToInt | unsize | boxAsRef | transmute | unsafeFnPointer | unsupported => cases hRv
    | intToInt =>
      dsimp only [symEvalRvalueWithTreesV2] at hRv
      cases hCond : (symMirTyEq dstTy castTy && isIntCastTargetTy castTy) with
      | false => rw [hCond, ite_bool_false rfl] at hRv; cases hRv
      | true =>
        rw [hCond, ite_bool_true rfl] at hRv
        cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m opnd with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          let (srcTy, sv0, s1, opObs) := r
          rw [hOp] at hRv; dsimp only at hRv
          cases hIntLike : isIntLikeTy srcTy with
          | false => rw [hIntLike] at hRv; cases hRv
          | true =>
            rw [hIntLike, ite_bool_true rfl] at hRv; cases hRv
            rw [SymValV2.evalFrom_intCast] at hEv
            cases hEv0 : sv0.evalFrom args base with
            | none => rw [hEv0] at hEv; cases hEv
            | some v0 =>
              rw [hEv0] at hEv
              dsimp only [valIntCast?] at hEv
              cases hCast : evalIntToIntCast v0 castTy with
              | error _ => rw [hCast] at hEv; cases hEv
              | ok res =>
                rw [hCast] at hEv; cases hEv
                let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
                  symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hObs hEv0
                have hDstEq := symMirTyEq_mirTyBeq (symBoolAndLeft hCond)
                refine ⟨ls1, hWf1, hConc1, ?_⟩
                dsimp only [evalRvalueV2]
                rw [hSlot]; dsimp only
                rw [ite_bool_false (by rw [hIntLike, hDstEq]; rfl), hCast]
    | ptrToPtr =>
      dsimp only [symEvalRvalueWithTreesV2] at hRv
      cases hDst : symMirTyEq dstTy castTy with
      | false => rw [hDst, ite_bool_false rfl] at hRv; cases hRv
      | true =>
        rw [hDst, ite_bool_true rfl] at hRv
        cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m opnd with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          let (srcTy, sv0, s1, opObs) := r
          rw [hOp] at hRv; dsimp only at hRv
          cases hAllow : symPtrToPtrAllowedV2 srcTy castTy with
          | false => rw [hAllow, ite_bool_false rfl] at hRv; cases hRv
          | true =>
            rw [hAllow, ite_bool_true rfl] at hRv; cases hRv
            rw [SymValV2.evalFrom_ptrToPtr] at hEv
            cases hEv0 : sv0.evalFrom args base with
            | none => rw [hEv0] at hEv; cases hEv
            | some v0 =>
              rw [hEv0] at hEv
              dsimp only [valPtrToPtr?] at hEv
              cases hCast : evalPtrToPtrCastV2 srcTy v0 castTy with
              | error _ => rw [hCast] at hEv; cases hEv
              | ok res =>
                rw [hCast] at hEv; cases hEv
                let hOpObs := (symObligationsHoldV2_appendObs.mp hObs).1
                let ⟨ls1, hWf1, hConc1, hSlot⟩ :=
                  symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs hEv0
                refine ⟨ls1, hWf1, hConc1, ?_⟩
                dsimp only [evalRvalueV2]
                rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hDst]; rfl), hSlot]
                dsimp only; rw [hCast]
  | discriminant place =>
    cases place with
    | mk lid proj =>
      cases proj with
      | nil =>
        dsimp only [symEvalRvalueWithTreesV2] at hRv
        rw [binTreeGet?_ofList] at hRv
        cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
        | none => rw [hTy] at hRv; cases hRv
        | some srcTy =>
          rw [hTy] at hRv
          cases hSl : binTreeGet? slots lid with
          | none => rw [hSl] at hRv; cases hRv
          | some sl =>
            rw [hSl] at hRv
            dsimp only at hRv
            cases hDT : symDiscrTargetTy? srcTy with
            | none => rw [hDT] at hRv; cases hRv
            | some expDst =>
              rw [hDT] at hRv; dsimp only at hRv
              cases hEq : symMirTyEq dstTy expDst with
              | false => rw [hEq] at hRv; cases hRv
              | true =>
                rw [hEq, Bool.not_true, ite_bool_false rfl] at hRv
                let ⟨c, hSlC, hLsGet⟩ := binTreeToListMapOpt_get? hWf hConc hSl
                cases sl with
                | dead | partialTuple _ => cases hRv
                | val sv0 =>
                  cases hRv
                  dsimp only [SymSlotV2.concretizeFrom] at hSlC
                  rw [SymValV2.evalFrom_discriminant] at hEv
                  cases hEv0 : sv0.evalFrom args base with
                  | none => rw [hEv0] at hEv; cases hEv
                  | some v0 =>
                    rw [hEv0] at hEv hSlC; cases hSlC
                    refine ⟨ls, hWf, hConc, ?_⟩
                    exact evalDiscriminant_val_eq (Or.inl ⟨rfl, hTy, hLsGet⟩) hEv
                | uninit ut =>
                  dsimp only at hRv
                  cases hUtEq : symMirTyEq ut srcTy with
                  | false => rw [hUtEq, ite_bool_false rfl] at hRv; cases hRv
                  | true =>
                    rw [hUtEq, ite_bool_true rfl] at hRv
                    have hUtEq' : ut = srcTy := symMirTyEq_sound hUtEq
                    subst ut
                    cases hZst : enumZeroSizedDiscrConst? srcTy with
                    | none => rw [hZst] at hRv; cases hRv
                    | some dv =>
                      rw [hZst] at hRv; cases hRv
                      cases hEv
                      dsimp only [SymSlotV2.concretizeFrom] at hSlC; cases hSlC
                      cases srcTy with
                      | enum ety =>
                        dsimp only [enumZeroSizedDiscrConst?] at hZst
                        cases hAdm : enumAdmitted ety with
                        | false => rw [hAdm, Bool.not_false, ite_bool_true rfl] at hZst; cases hZst
                        | true =>
                          rw [hAdm, Bool.not_true, ite_bool_false rfl] at hZst
                          cases hTR : ety.tagRepr with
                          | scalar _ _ => rw [hTR] at hZst; cases hZst
                          | zeroSized =>
                            rw [hTR] at hZst
                            cases hG0 : Trusted.MirSemantics.getElem? ety.discriminants 0 with
                            | none => rw [hG0] at hZst; cases hZst
                            | some d0 =>
                              rw [hG0] at hZst; cases hZst
                              dsimp only [symDiscrTargetTy?] at hDT; cases hDT
                              refine ⟨ls, hWf, hConc, ?_⟩
                              have hLiveUninit : liveUninitSlot (.enum ety) =
                                  .immediate (some (.enumVal ety 0)) := by
                                dsimp only [liveUninitSlot]
                                have hZ : isZstEnumTy ety = true := by
                                  dsimp only [isZstEnumTy]; rw [hTR, hAdm]
                                rw [hZ]; rfl
                              have hNotDst : (!MirTy.beq dstTy
                                  (.int ety.discrWidth ety.discrSigned)) = false := by
                                rw [symMirTyEq_mirTyBeq hEq]; rfl
                              have hCond0 : (EnumTy.beq ety ety && Nat.beq 0 0) = true := by
                                rw [symEnumTy_beq_self ety]; rfl
                              dsimp only [evalRvalueV2]
                              rw [hTy, hLsGet, hLiveUninit]
                              dsimp only
                              rw [ite_bool_false hNotDst]
                              dsimp only [evalDiscriminantOfVal]
                              rw [hAdm, Bool.not_true, ite_bool_false rfl, hTR]
                              dsimp only
                              rw [ite_bool_true hCond0, hG0]
                              rfl
                      | bool | int _ _ | unit | never | char | str | ordering
                      | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _
                      | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
                      | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                      | adtEnum _ _ | unsupported => cases hZst
      | cons pr rest =>
        cases pr with
        | deref =>
          cases rest with
          | cons _ _ => cases hRv
          | nil =>
            dsimp only [symEvalRvalueWithTreesV2] at hRv
            cases hRes : symResolveDerefPlaceV2 (binTreeOfList bodyLocals) slots
                m ⟨lid, [.deref]⟩ with
            | none => rw [hRes] at hRv; cases hRv
            | some r =>
              let (ptrSv, srcTy, isSliceElem, ptrObs) := r
              rw [hRes] at hRv; dsimp only at hRv
              cases hDT : symDiscrTargetTy? srcTy with
              | none => rw [hDT] at hRv; cases hRv
              | some expDst =>
                rw [hDT] at hRv; dsimp only at hRv
                cases hEq : symMirTyEq dstTy expDst with
                | false => rw [hEq] at hRv; cases hRv
                | true =>
                  rw [hEq, Bool.not_true, ite_bool_false rfl] at hRv; cases hRv
                  rw [SymValV2.evalFrom_discriminant, SymValV2.evalFrom_load,
                    hMem] at hEv
                  cases hEvPtr : ptrSv.evalFrom args base with
                  | none => rw [hEvPtr] at hEv; cases hEv
                  | some pVal =>
                    rw [hEvPtr] at hEv
                    dsimp only [valLoadMem?] at hEv
                    cases pVal with
                    | ptr pv =>
                      dsimp only at hEv
                      cases hRead : readMemPtrV2 memState srcTy pv with
                      | error _ => rw [hRead] at hEv; cases hEv
                      | ok v0 =>
                        rw [hRead] at hEv
                        have hPtrObs := (symObligationsHoldV2_appendObs.mp hObs).1
                        have hDeref := symResolveDerefPlaceV2_sound hMem hWf hConc
                          hRes hPtrObs (fun _ => ⟨pv, hEvPtr⟩)
                        cases isSliceElem with
                        | false =>
                          let ⟨lid', isRef, baseMut, pv', hPEq, hTy, hLsGet, _,
                            _, _, hPtrEv'⟩ := hDeref
                          rw [hEvPtr] at hPtrEv'; cases hPtrEv'
                          cases hPEq
                          refine ⟨ls, hWf, hConc, ?_⟩
                          exact evalDiscriminant_val_eq
                            (Or.inr ⟨rfl, readMemPtrV2_to_readPlaceV2_deref hTy hLsGet hRead⟩)
                            hEv
                        | true =>
                          let ⟨_, _, _, _, _, _, _, _, ⟨tail, hPEq, hResIdx⟩, _,
                            _, hAddr, _⟩ := hDeref
                          cases hPEq
                          cases hResIdx
                          cases hAddr
                    | bool _ | scalar _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
                    | rangeTo _ | rangeFrom _ | range _ _ | optionVal _
                    | char _ | ordering _ | unit | enumVal _ _ | tuple _
                    | array _ | adtVal _ _ | dynPtr _ _ | dynMeta _
                    | bytes _ => cases hEv
        | field _ _ | constantIndex _ _ _ | subslice _ _ _ | downcast _
        | index _ | unsupported =>
          cases hRv
  | aggregateTuple fields =>
    dsimp only [symEvalRvalueWithTreesV2] at hRv
    cases dstTy with
    | unit =>
      dsimp only [asTupleOrUnitTy?] at hRv
      cases hEmp : fields.isEmpty with
      | false => rw [hEmp] at hRv; cases hRv
      | true =>
        rw [hEmp, ite_bool_true rfl] at hRv; cases hRv
        cases hEv
        refine ⟨ls, hWf, hConc, ?_⟩
        dsimp only [evalRvalueV2]; rw [hEmp]; rfl
    | tuple fieldTys =>
      dsimp only [asTupleOrUnitTy?] at hRv
      cases hOps : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
          slots fields with
      | none => rw [hOps] at hRv; cases hRv
      | some r =>
        let (typedSvs, s1, opsObs) := r
        rw [hOps] at hRv; dsimp only at hRv
        cases hEq : symMirTyListEq (typedSvs.map Prod.fst) fieldTys with
        | false => rw [hEq] at hRv; cases hRv
        | true =>
          rw [hEq, ite_bool_true rfl] at hRv; cases hRv
          let ⟨hOpsObs, hChkObs⟩ := symObligationsHoldV2_appendObs.mp hObs
          rw [SymValV2.evalFrom_tuple] at hEv
          cases hEvList : evalSymValsV2From args base (typedSvs.map Prod.snd) with
          | none => rw [hEvList] at hEv; cases hEv
          | some vs =>
            rw [hEvList] at hEv; cases hEv
            let ⟨typedVals, ls1, hArgVs, _, hWf1, hConc1, hArgEval⟩ :=
              symEvalOperandsWithTreesV2_sound hMem hWf hConc hOps hOpsObs hEvList
            have hChkList : checkValV2List (argValues typedVals) fieldTys = true := by
              rw [hArgVs]; exact checkValV2List_of_obs hEvList hEq hChkObs
            refine ⟨ls1, hWf1, hConc1, ?_⟩
            dsimp only [evalRvalueV2]; rw [hArgEval]; dsimp only
            rw [ite_bool_false (by rw [hChkList]; rfl), hArgVs]
    | bool | int _ _ | char | ordering | never | enum _ | ref _ _
    | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
    | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
    | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
      dsimp only [asTupleOrUnitTy?] at hRv; cases hRv
  | aggregateStruct structTy fields =>
    dsimp only [symEvalRvalueWithTreesV2] at hRv
    cases hDstEq : symMirTyEq dstTy structTy with
    | false => rw [hDstEq, Bool.not_false, ite_bool_true rfl] at hRv; cases hRv
    | true =>
      rw [hDstEq, Bool.not_true, ite_bool_false rfl] at hRv
      cases hFs : asStructFields? structTy with
      | none => rw [hFs] at hRv; cases hRv
      | some fieldTys =>
        rw [hFs] at hRv
        cases hOps : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
            slots fields with
        | none => rw [hOps] at hRv; cases hRv
        | some r =>
          let (typedSvs, s1, opsObs) := r
          rw [hOps] at hRv; dsimp only at hRv
          cases hEq : symMirTyListEq (typedSvs.map Prod.fst) fieldTys with
          | false => rw [hEq] at hRv; cases hRv
          | true =>
            rw [hEq, ite_bool_true rfl] at hRv; cases hRv
            let ⟨hOpsObs, hChkObs⟩ := symObligationsHoldV2_appendObs.mp hObs
            rw [SymValV2.evalFrom_structVal] at hEv
            cases hEvList : evalSymValsV2From args base (typedSvs.map Prod.snd) with
            | none => rw [hEvList] at hEv; cases hEv
            | some vs =>
              rw [hEvList] at hEv; cases hEv
              let ⟨typedVals, ls1, hArgVs, hTysEq, hWf1, hConc1, hArgEval⟩ :=
                symEvalOperandsWithTreesV2_sound hMem hWf hConc hOps hOpsObs hEvList
              have hTyped : typedArgsMatchV2 typedVals fieldTys = true :=
                typedArgsMatchV2_of_symMirTyListEq hTysEq hEq
              have hChkList : checkValV2List (argValues typedVals) fieldTys = true := by
                rw [hArgVs]; exact checkValV2List_of_obs hEvList hEq hChkObs
              have hDstBeq : MirTy.beq dstTy structTy = true :=
                symMirTyEq_mirTyBeq hDstEq
              cases structTy with
              | struct_ _ _ =>
                cases hFs
                refine ⟨ls1, hWf1, hConc1, ?_⟩
                dsimp only [evalRvalueV2]
                rw [ite_bool_false (by rw [hDstBeq]; rfl), hArgEval]
                dsimp only
                rw [ite_bool_false (by rw [hTyped, hChkList]; rfl), hArgVs]
              | recAdt id defn =>
                dsimp only [asStructFields?] at hFs
                cases hUnf : unfoldRecV2 id defn with
                | struct_ _ _ =>
                  rw [hUnf] at hFs; cases hFs
                  refine ⟨ls1, hWf1, hConc1, ?_⟩
                  dsimp only [evalRvalueV2]; rw [hUnf]
                  dsimp only
                  rw [ite_bool_false (by rw [hDstBeq]; rfl), hArgEval]
                  dsimp only
                  rw [ite_bool_false (by rw [hTyped, hChkList]; rfl), hArgVs]
                | bool | int _ _ | unit | never | char | ordering | enum _
                | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str | array _ _
                | vec _ | box _ | rangeTo _ | rangeFrom _ | range _ | option _
                | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
                  rw [hUnf] at hFs; cases hFs
              | bool | int _ _ | unit | never | char | ordering | enum _
              | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str | array _ _
              | vec _ | box _ | rangeTo _ | rangeFrom _ | range _ | option _
              | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
                dsimp only [asStructFields?] at hFs; cases hFs
  | aggregateArray elemTy elems =>
    dsimp only [symEvalRvalueWithTreesV2] at hRv
    cases dstTy with
    | array dstElem dstLen =>
      dsimp only [asArrayTy?] at hRv
      cases hCond : (symMirTyEq elemTy dstElem &&
          Nat.beq elems.length dstLen) with
      | false => rw [hCond, ite_bool_false rfl] at hRv; cases hRv
      | true =>
        rw [hCond, ite_bool_true rfl] at hRv
        cases hOps : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
            slots elems with
        | none => rw [hOps] at hRv; cases hRv
        | some r =>
          let (typedSvs, s1, opsObs) := r
          rw [hOps] at hRv; dsimp only at hRv
          cases hAll : typedSvs.all (fun p => symMirTyEq p.1 dstElem) with
          | false => rw [hAll, ite_bool_false rfl] at hRv; cases hRv
          | true =>
            rw [hAll, ite_bool_true rfl] at hRv; cases hRv
            let ⟨hOpsObs, hChkObs⟩ := symObligationsHoldV2_appendObs.mp hObs
            rw [SymValV2.evalFrom_array] at hEv
            cases hEvList : evalSymValsV2From args base (typedSvs.map Prod.snd) with
            | none => rw [hEvList] at hEv; cases hEv
            | some vs =>
              rw [hEvList] at hEv; cases hEv
              let ⟨typedVals, ls1, hArgVs, _, hWf1, hConc1, hArgEval⟩ :=
                symEvalOperandsWithTreesV2_sound hMem hWf hConc hOps hOpsObs hEvList
              have hChkUnif : checkValUniformV2 (fun v => checkValV2 v dstElem)
                  (argValues typedVals) = true := by
                rw [hArgVs]; exact checkValUniformV2_of_obs hEvList hChkObs
              have hNotCond :
                  (!MirTy.beq elemTy dstElem || !Nat.beq elems.length dstLen) =
                    false := by
                rw [symMirTyEq_mirTyBeq (symBoolAndLeft hCond),
                  symBoolAndRight hCond]; rfl
              refine ⟨ls1, hWf1, hConc1, ?_⟩
              dsimp only [evalRvalueV2]
              rw [ite_bool_false hNotCond, hArgEval]; dsimp only
              rw [ite_bool_false (by rw [hChkUnif]; rfl), hArgVs]
    | bool | int _ _ | char | ordering | unit | never | tuple _ | enum _
    | ref _ _ | rawPtr _ _ | slice _ | str | vec _ | box _ | rangeTo _
    | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
    | adtEnum _ _ | unsupported =>
      dsimp only [asArrayTy?] at hRv; cases hRv
  | repeat_ _ _ _ | aggregateRangeTo _ _ | aggregateRangeFrom _ _
  | aggregateRange _ _ _ | aggregateOption _ _ _ | aggregateAdtEnum _ _ _ | aggregateUnion _ _ _ | aggregateRawPtr _ _ _ _ | reifyFnPtr _ _ _
  | aggregateOrdering _ | unsupported => cases hRv

/-! ## 7. Ergonomic Codec & Projection Proof Helpers -/

theorem checkValV2_int_inv {v : Val} {w : IntWidth} {s : Bool}
    (h : checkValV2 v (.int w s) = true) :
    ∃ sv, v = .scalar sv ∧ sv.width = w ∧ sv.signed = s ∧ sv.wf = true := by
  cases v with
  | scalar sv =>
    dsimp only [checkValV2, checkVal, Val.ty?] at h
    cases hWf : sv.wf with
    | false => rw [hWf, ite_bool_false rfl] at h; cases h
    | true =>
      rw [hWf, ite_bool_true rfl] at h
      dsimp only [MirTy.beq] at h
      have hW := symIntWidth_beq_sound (symBoolAndLeft h)
      have hS := symBool_beq_sound (symBoolAndRight h)
      exact ⟨sv, rfl, hW, hS, hWf⟩
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | tuple _ | array _ | rangeTo _ | rangeFrom _
  | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _
  | bytes _ => cases h

theorem checkValV2_byte_scalar (b : UInt8) :
    checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) (.int .i8 false) =
      true := by
  have hMod : (BitVec.ofNat 128 b.toNat).toNat = b.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.toBitVec.isLt (by decide))
  have hLt : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i8 := by
    rw [hMod]; exact b.toBitVec.isLt
  have hWf : ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt hLt, beq_self_eq_true]
  dsimp only [checkValV2, checkVal, Val.ty?]
  rw [hWf, ite_bool_true rfl]
  rfl

private theorem checkValUniformV2_byte_map :
    ∀ bs : List UInt8,
      checkValUniformV2 (fun x => checkValV2 x (.int .i8 false))
        (bs.map (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) =
        true
  | [] => rfl
  | b :: rest => by
    change (checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
        (.int .i8 false) &&
      checkValUniformV2 (fun x => checkValV2 x (.int .i8 false))
        (rest.map (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩))) =
      true
    rw [checkValV2_byte_scalar b, checkValUniformV2_byte_map rest]
    rfl

private theorem byteArrayVals?_of_uniform_u8 :
    ∀ {vs : List Val},
      checkValUniformV2 (fun x => checkValV2 x (.int .i8 false)) vs = true →
      ∃ bs, byteArrayVals? vs = some bs
  | [], _ => ⟨[], rfl⟩
  | v :: rest, h => by
    change (checkValV2 v (.int .i8 false) &&
      checkValUniformV2 (fun x => checkValV2 x (.int .i8 false)) rest) = true at h
    let ⟨sv, hV, hW, hS, hWf⟩ := checkValV2_int_inv (symBoolAndLeft h)
    subst hV
    let ⟨bs, hBs⟩ := byteArrayVals?_of_uniform_u8 (symBoolAndRight h)
    refine ⟨UInt8.ofNat sv.bits.toNat :: bs, ?_⟩
    dsimp only [byteArrayVals?]
    have hCond : (IntWidth.beq sv.width .i8 && !sv.signed && sv.wf) = true := by
      rw [hW, hS, hWf]; rfl
    rw [ite_bool_true hCond, hBs]

theorem list_length_map {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_length_map f rest)

theorem checkValV2_valIntToLeBytes {v : Val} {w : IntWidth} {s : Bool}
    (h : checkValV2 v (.int w s) = true) :
    ∃ out, valIntToBytes? .little w s v = some out ∧
      checkValV2 out (.array (.int .i8 false) w.byteSize) = true := by
  let ⟨sv, hV, hW, hS, hWf⟩ := checkValV2_int_inv h
  subst hV; subst hW; subst hS
  refine ⟨.array ((leBytesOfNat sv.width.byteSize sv.bits.toNat).map
      (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)), ?_, ?_⟩
  · dsimp only [valIntToBytes?, encodeUInt]
    rw [symIntWidth_beq_self sv.width, symBool_beq_self sv.signed, hWf]
    rfl
  · dsimp only [checkValV2]
    rw [list_length_map, leBytesOfNat_length, Nat.beq_refl,
      checkValUniformV2_byte_map]
    rfl

theorem checkValV2_valIntFromLeBytes {v : Val} {w : IntWidth} {s : Bool}
    (h : checkValV2 v (.array (.int .i8 false) w.byteSize) = true) :
    ∃ out, valIntFromBytes? .little w s v = some out ∧
      checkValV2 out (.int w s) = true := by
  cases v with
  | array vs =>
    dsimp only [checkValV2] at h
    have hLen := symBoolAndLeft h
    have hAll := symBoolAndRight h
    let ⟨bs, hBs⟩ := byteArrayVals?_of_uniform_u8 hAll
    refine ⟨.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 (natOfLeBytes bs))⟩,
      ?_, ?_⟩
    · dsimp only [valIntFromBytes?, decodeUInt]
      rw [hLen, ite_bool_true rfl, hBs]
    · dsimp only [checkValV2, checkVal, Val.ty?]
      rw [scalarWf_truncateBits, ite_bool_true rfl]
      dsimp only [MirTy.beq]
      rw [symIntWidth_beq_self w, symBool_beq_self s]
      rfl
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | tuple _ | rangeTo _ | rangeFrom _ | range _ _
  | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases h

private theorem getElem?_of_uniform {p : Val → Bool} :
    ∀ (xs : List Val) (idx : Nat),
      checkValUniformV2 p xs = true → idx < xs.length →
      ∃ x, Trusted.MirSemantics.getElem? xs idx = some x ∧ p x = true
  | [], _, _, hLt => False.elim (Nat.not_lt_zero _ hLt)
  | x :: _, 0, hAll, _ =>
    ⟨x, rfl, symBoolAndLeft (by change (p x && _) = true at hAll; exact hAll)⟩
  | _ :: rest, n + 1, hAll, hLt => by
    change (p _ && checkValUniformV2 p rest) = true at hAll
    exact getElem?_of_uniform rest n (symBoolAndRight hAll)
      (Nat.lt_of_succ_lt_succ hLt)

theorem checkValV2_valProjIndex {v : Val} {elemTy : MirTy} {len idx : Nat}
    (h : checkValV2 v (.array elemTy len) = true) (hLt : idx < len) :
    ∃ elemV, valProjIndex? len idx v = some elemV ∧
      checkValV2 elemV elemTy = true := by
  cases v with
  | array vs =>
    dsimp only [checkValV2] at h
    have hLenB := symBoolAndLeft h
    have hAll := symBoolAndRight h
    have hLen : vs.length = len := Nat.eq_of_beq_eq_true hLenB
    let ⟨elemV, hGet, hChk⟩ :=
      getElem?_of_uniform vs idx hAll (by rw [hLen]; exact hLt)
    refine ⟨elemV, ?_, hChk⟩
    dsimp only [valProjIndex?]
    rw [hLenB, ite_bool_true rfl, hGet]
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | tuple _ | rangeTo _ | rangeFrom _ | range _ _
  | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases h

private theorem checkValV2List_getElem? :
    ∀ (vs : List Val) (ts : List MirTy) (idx : Nat) (elemTy : MirTy),
      checkValV2List vs ts = true →
      Trusted.MirSemantics.getElem? ts idx = some elemTy →
      ∃ elemV, Trusted.MirSemantics.getElem? vs idx = some elemV ∧
        checkValV2 elemV elemTy = true
  | [], [], _, _, _, hG => by cases hG
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | v :: _, t :: _, 0, elemTy, h, hG => by
    cases hG
    change (checkValV2 v t && _) = true at h
    exact ⟨v, rfl, symBoolAndLeft h⟩
  | _ :: vr, _ :: tr, n + 1, elemTy, h, hG => by
    change (_ && checkValV2List vr tr) = true at h
    exact checkValV2List_getElem? vr tr n elemTy (symBoolAndRight h) hG

theorem checkValV2_valProjField {v : Val} {ts : List MirTy} {idx : Nat}
    {elemTy : MirTy}
    (h : checkValV2 v (.tuple ts) = true)
    (hG : Trusted.MirSemantics.getElem? ts idx = some elemTy) :
    ∃ elemV, valProjField? idx v = some elemV ∧
      checkValV2 elemV elemTy = true := by
  cases v with
  | tuple vs =>
    let ⟨elemV, hGet, hChk⟩ := checkValV2List_getElem? vs ts idx elemTy h hG
    exact ⟨elemV, hGet, hChk⟩
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | range _ _
  | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases h

private theorem refsValidInMemArray_int (mem : MemoryState) (w : IntWidth)
    (s : Bool) :
    ∀ vs : List Val, refsValidInMemArray mem (.int w s) vs = true
  | [] => rfl
  | v :: rest => by
    change (refsValidInMem mem (.int w s) v &&
      refsValidInMemArray mem (.int w s) rest) = true
    have h1 : refsValidInMem mem (.int w s) v = true := by cases v <;> rfl
    rw [h1, refsValidInMemArray_int mem w s rest]
    rfl

theorem refsValidInMem_array_int (mem : MemoryState) (w : IntWidth) (s : Bool)
    (n : Nat) (vs : List Val) :
    refsValidInMem mem (.array (.int w s) n) (.array vs) = true :=
  refsValidInMemArray_int mem w s vs

private theorem refAccessSpansArray_int (w : IntWidth) (s : Bool) :
    ∀ vs : List Val, refAccessSpansArray (.int w s) vs = []
  | [] => rfl
  | v :: rest => by
    change refAccessSpans (.int w s) v ++ refAccessSpansArray (.int w s) rest = []
    have h1 : refAccessSpans (.int w s) v = [] := by cases v <;> rfl
    rw [h1, refAccessSpansArray_int w s rest]
    rfl

theorem spansPairwiseDisjoint_array_int (mem : MemoryState) (w : IntWidth)
    (s : Bool) (n : Nat) (vs : List Val) :
    spansPairwiseDisjoint
        (valueAccessSpans mem (.array (.int w s) n) (.array vs)) =
      true := by
  have hNH : (!tyHasNestedHeapHandleV2 (.array (.int w s) n)) = true := rfl
  dsimp only [valueAccessSpans]
  rw [ite_bool_true hNH]
  change spansPairwiseDisjoint (refAccessSpansArray (.int w s) vs) = true
  rw [refAccessSpansArray_int w s vs]
  rfl

end Anneal.MirSymExec.V2

end
