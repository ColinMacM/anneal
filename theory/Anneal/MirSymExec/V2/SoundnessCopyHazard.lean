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
public import Anneal.MirWp.V2StepShield
public import Anneal.SccSharding.BinChunkTree
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec
public import Anneal.MirSymExec.V2.SoundnessHelpers

public section

/-!
# Copy-Hazard & Destination Helpers (`Anneal.MirSymExec.V2.SoundnessCopyHazard`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) pointer write, `BinTree` slot-preservation, operand
copy-span, and aggregate copy-hazard loop lemmas backing
`Anneal.MirSymExec.V2.SoundnessStmt`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.SccSharding

/-! ## 1. Pointer Write & Destination Resolution Bridges -/

theorem writeMemPtrV2_allocId_of_posSize {memState memNext : MemoryState}
    {pt : MirTy} {lay : LayoutData} {pv : PtrVal} {v : Val}
    (hLay : layoutOfTyV2 pt = some lay)
    (hPos : Nat.blt 0 lay.size = true)
    (hW : writeMemPtrV2 memState pt pv v = .ok memNext) :
    ∃ aid, pv.allocId = some aid := by
  unfold writeMemPtrV2 at hW
  cases hBad : (isUnsizedTy pt || !checkValV2 v pt) with
  | true => rw [hBad, ite_bool_true rfl] at hW; cases hW
  | false =>
    rw [hBad, ite_bool_false rfl, hLay] at hW
    dsimp only at hW
    cases hAid : pv.allocId with
    | some aid => exact ⟨aid, rfl⟩
    | none =>
      rw [hAid] at hW
      dsimp only at hW
      have hCond :
          (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0) =
            true := by
        rw [hPos]; cases Nat.beq pv.offsetBytes.toNat 0 <;> rfl
      rw [hCond, ite_bool_true rfl] at hW; cases hW

theorem writeMemPtrV2_to_writePlaceDestV2_deref {ls : List LocalSlot}
    {memState memNext : MemoryState} {pt : MirTy} {lay : LayoutData}
    {pv : PtrVal} {v : Val}
    (hLay : layoutOfTyV2 pt = some lay)
    (hW : writeMemPtrV2 memState pt pv v = .ok memNext) :
    checkValV2 v pt = true ∧
    writePlaceDestV2 ls memState (.deref pt lay pv) pt v = .ok (ls, memNext) := by
  unfold writeMemPtrV2 at hW
  cases hBad : (isUnsizedTy pt || !checkValV2 v pt) with
  | true => rw [hBad, ite_bool_true rfl] at hW; cases hW
  | false =>
    rw [hBad, ite_bool_false rfl, hLay] at hW
    dsimp only at hW
    have hBadParts := bool_or_eq_false hBad
    have hChk : checkValV2 v pt = true := by
      cases hC : checkValV2 v pt with
      | true => rfl
      | false => rw [hC] at hBadParts; cases hBadParts.2
    refine ⟨hChk, ?_⟩
    unfold writePlaceDestV2
    rw [ite_bool_false (by rw [hChk]; rfl)]
    dsimp only
    cases hAid : pv.allocId with
    | none =>
      rw [hAid] at hW
      dsimp only at hW; dsimp only
      cases hCond :
          (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0) with
      | true => rw [hCond, ite_bool_true rfl] at hW; cases hW
      | false =>
        rw [hCond, ite_bool_false rfl] at hW
        rw [ite_bool_false rfl]
        cases hEnc : encodeValV2 profileV2TargetEndian pt v with
        | error _ => rw [hEnc] at hW; cases hW
        | ok bs =>
          rw [hEnc] at hW
          cases bs with
          | nil => cases hW; rfl
          | cons _ _ => cases hW
    | some aid =>
      rw [hAid] at hW
      dsimp only at hW; dsimp only
      cases hFind : findAllocation aid memState.allocations with
      | none => rw [hFind] at hW; cases hW
      | some a =>
        rw [hFind] at hW
        dsimp only at hW; dsimp only
        cases hCond : (Nat.blt 0 lay.size &&
            (!a.live || !Mutability.beq a.mutability .mut)) with
        | true => rw [hCond, ite_bool_true rfl] at hW; cases hW
        | false =>
          rw [hCond, ite_bool_false rfl] at hW
          rw [ite_bool_false rfl, hW]

theorem writeMemPtrV2_to_writePlaceDestV2_slice {ls : List LocalSlot}
    {memState memNext : MemoryState} {elemTy : MirTy} {elemLay : LayoutData}
    {aid offOut : Nat} {v : Val}
    (_hUns : isUnsizedTy elemTy = false)
    (hLay : layoutOfTyV2 elemTy = some elemLay)
    (hPos : Nat.blt 0 elemLay.size = true)
    (hLt64 : Nat.blt offOut (Nat.pow 2 64) = true)
    (hW : writeMemPtrV2 memState elemTy ⟨some aid, UInt64.ofNat offOut, .isize⟩ v =
      .ok memNext) :
    checkValV2 v elemTy = true ∧
    writePlaceDestV2 ls memState (.derefSlice elemTy aid offOut) elemTy v =
      .ok (ls, memNext) := by
  unfold writeMemPtrV2 at hW
  cases hBad : (isUnsizedTy elemTy || !checkValV2 v elemTy) with
  | true => rw [hBad, ite_bool_true rfl] at hW; cases hW
  | false =>
    rw [hBad, ite_bool_false rfl, hLay] at hW
    dsimp only at hW
    have hBadParts := bool_or_eq_false hBad
    have hChk : checkValV2 v elemTy = true := by
      cases hC : checkValV2 v elemTy with
      | true => rfl
      | false => rw [hC] at hBadParts; cases hBadParts.2
    rw [symU64_ofNat_toNat_of_blt hLt64] at hW
    cases hFind : findAllocation aid memState.allocations with
    | none => rw [hFind] at hW; cases hW
    | some a =>
      rw [hFind] at hW
      dsimp only at hW
      cases hCond : (Nat.blt 0 elemLay.size &&
          (!a.live || !Mutability.beq a.mutability .mut)) with
      | true => rw [hCond, ite_bool_true rfl] at hW; cases hW
      | false =>
        rw [hCond, ite_bool_false rfl] at hW
        have hLive : a.live = true := by
          rw [hPos, Bool.true_and] at hCond
          have hP := bool_or_eq_false hCond
          cases hL : a.live with
          | true => rfl
          | false => rw [hL] at hP; cases hP.1
        refine ⟨hChk, ?_⟩
        unfold writePlaceDestV2
        rw [ite_bool_false (by rw [hChk]; rfl)]
        dsimp only
        rw [hFind]
        dsimp only
        rw [ite_bool_false (by rw [hLive]; rfl), hW]

theorem resolvePlaceDestV2_deref_ok {bodyLocals : List MirTy}
    {ls : List LocalSlot} {memState : MemoryState} {lid : LocalId}
    {isRef : Bool} {pt : MirTy} {lay : LayoutData} {pv : PtrVal}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (if isRef then MirTy.ref .mut pt else MirTy.rawPtr .mut pt))
    (hSlot : Trusted.MirSemantics.getElem? ls lid =
      some (.immediate (some (.ptr pv))))
    (hUns : isUnsizedTy pt = false)
    (hLay : layoutOfTyV2 pt = some lay) :
    resolvePlaceDestV2 bodyLocals ls memState ⟨lid, [.deref]⟩ pt =
      .ok (.deref pt lay pv) := by
  cases isRef with
  | true =>
    rw [ite_bool_true rfl] at hTy
    dsimp only [resolvePlaceDestV2, resolveIndexProjsV2, consResolvedProjV2]
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_false (by rw [hUns, mirTy_beq_refl]; rfl),
      ite_bool_false (show (!Mutability.beq .mut .mut) = false from by
        dsimp only [Mutability.beq]; rfl), hLay]
  | false =>
    rw [ite_bool_false rfl] at hTy
    dsimp only [resolvePlaceDestV2, resolveIndexProjsV2, consResolvedProjV2]
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_false (by rw [hUns, mirTy_beq_refl]; rfl),
      ite_bool_false (show (!Mutability.beq .mut .mut) = false from by
        dsimp only [Mutability.beq]; rfl), hLay]

theorem resolvePlaceDestV2_slice_ok {bodyLocals : List MirTy}
    {ls : List LocalSlot} {memState : MemoryState} {lid : LocalId}
    {isRef : Bool} {elemTy : MirTy} {tail resolvedRest : List ProjectionElem}
    {sp : PtrVal} {slen : UInt64} {aid offOut : Nat}
    (hTail : ∃ e, tail = [e])
    (hIdx : resolveIndexProjsV2 bodyLocals ls memState tail = .ok resolvedRest)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (if isRef then MirTy.ref .mut (.slice elemTy)
            else MirTy.rawPtr .mut (.slice elemTy)))
    (hSlot : Trusted.MirSemantics.getElem? ls lid =
      some (.immediate (some (.slicePtr sp slen))))
    (hAddr : sliceElemAddrV2 memState elemTy sp slen.toNat resolvedRest =
      .ok (elemTy, aid, offOut)) :
    resolvePlaceDestV2 bodyLocals ls memState ⟨lid, .deref :: tail⟩ elemTy =
      .ok (.derefSlice elemTy aid offOut) := by
  have hResSingle : ∃ rh, resolvedRest = [rh] := by
    let ⟨e, hEq⟩ := hTail
    subst hEq
    cases e with
    | index l =>
      dsimp only [resolveIndexProjsV2] at hIdx
      cases hR : readIndexLocalV2 bodyLocals ls memState l with
      | error _ => rw [hR] at hIdx; cases hIdx
      | ok i => rw [hR] at hIdx; cases hIdx; exact ⟨_, rfl⟩
    | deref | field _ _ | constantIndex _ _ _ | subslice _ _ _ | downcast _ | unsupported =>
      dsimp only [resolveIndexProjsV2] at hIdx
      cases hIdx
      exact ⟨_, rfl⟩
  let ⟨rh, hResEq⟩ := hResSingle
  subst hResEq
  cases isRef with
  | true =>
    rw [ite_bool_true rfl] at hTy
    dsimp only [resolvePlaceDestV2, resolveIndexProjsV2, consResolvedProjV2]
    rw [hIdx]
    dsimp only
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_true (show isUnsizedTy (.slice elemTy) = true from rfl),
      ite_bool_false (show (!Mutability.beq .mut .mut) = false from by
        dsimp only [Mutability.beq]; rfl)]
    rw [hAddr]
    dsimp only
    rw [ite_bool_false (by rw [mirTy_beq_refl]; rfl)]
  | false =>
    rw [ite_bool_false rfl] at hTy
    dsimp only [resolvePlaceDestV2, resolveIndexProjsV2, consResolvedProjV2]
    rw [hIdx]
    dsimp only
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_true (show isUnsizedTy (.slice elemTy) = true from rfl),
      ite_bool_false (show (!Mutability.beq .mut .mut) = false from by
        dsimp only [Mutability.beq]; rfl)]
    rw [hAddr]
    dsimp only
    rw [ite_bool_false (by rw [mirTy_beq_refl]; rfl)]

/-! ## 2. Copy-Hazard Auxiliary Span Lemmas -/

theorem copySpansOverlapV2_immPath_ne {a b : LocalId}
    {sa sb : List ImmProjStepV2} (hNe : Nat.beq a b = false) :
    copySpansOverlapV2 (.immPath a sa) (.immPath b sb) = false := by
  dsimp only [copySpansOverlapV2]; rw [hNe]; rfl

private theorem copySpansOverlapV2_memRange_immPath (aid off sz : Nat)
    (lid : LocalId) (steps : List ImmProjStepV2) :
    copySpansOverlapV2 (.memRange aid off sz) (.immPath lid steps) = false := rfl

private theorem copySpansOverlapV2_immPath_memRange (lid : LocalId)
    (steps : List ImmProjStepV2) (aid off sz : Nat) :
    copySpansOverlapV2 (.immPath lid steps) (.memRange aid off sz) = false := rfl

private theorem list_any_immPath_ne {dstLid srcLid : LocalId}
    {srcSteps : List ImmProjStepV2} (hNe : Nat.beq dstLid srcLid = false) :
    ∀ {ws : List CopyPlaceSpanV2},
      (∀ w, w ∈ ws → ∃ steps, w = .immPath dstLid steps) →
      ws.any (fun w => copySpansOverlapV2 w (.immPath srcLid srcSteps)) = false
  | [], _ => rfl
  | w :: rest, hW => by
    let ⟨steps, hEq⟩ := hW w (.head _)
    change (copySpansOverlapV2 w (.immPath srcLid srcSteps) ||
      rest.any (fun w0 => copySpansOverlapV2 w0 (.immPath srcLid srcSteps))) = false
    rw [hEq, copySpansOverlapV2_immPath_ne hNe]
    exact list_any_immPath_ne hNe (fun x hx => hW x (.tail _ hx))

private theorem list_any_immPath_memRange {dstLid aid off sz : Nat} :
    ∀ {ws : List CopyPlaceSpanV2},
      (∀ w, w ∈ ws → ∃ steps, w = .immPath dstLid steps) →
      ws.any (fun w => copySpansOverlapV2 w (.memRange aid off sz)) = false
  | [], _ => rfl
  | w :: rest, hW => by
    let ⟨steps, hEq⟩ := hW w (.head _)
    change (copySpansOverlapV2 w (.memRange aid off sz) ||
      rest.any (fun w0 => copySpansOverlapV2 w0 (.memRange aid off sz))) = false
    rw [hEq, copySpansOverlapV2_immPath_memRange]
    exact list_any_immPath_memRange (fun x hx => hW x (.tail _ hx))

private theorem list_any_memRange_immPath {srcLid : LocalId}
    {srcSteps : List ImmProjStepV2} :
    ∀ {ws : List CopyPlaceSpanV2},
      (∀ w, w ∈ ws → ∃ a o s, w = .memRange a o s) →
      ws.any (fun w => copySpansOverlapV2 w (.immPath srcLid srcSteps)) = false
  | [], _ => rfl
  | w :: rest, hW => by
    let ⟨a, o, s, hEq⟩ := hW w (.head _)
    change (copySpansOverlapV2 w (.immPath srcLid srcSteps) ||
      rest.any (fun w0 => copySpansOverlapV2 w0 (.immPath srcLid srcSteps))) = false
    rw [hEq, copySpansOverlapV2_memRange_immPath]
    exact list_any_memRange_immPath (fun x hx => hW x (.tail _ hx))

private theorem list_any_eq_false_of_all {α : Type} (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = false) :
    ∀ {xs : List α}, xs.all p = true → xs.any q = false
  | [], _ => rfl
  | x :: rest, h => by
    change (q x || rest.any q) = false
    rw [hpq x (symBoolAndLeft h)]
    exact list_any_eq_false_of_all p q hpq (symBoolAndRight h)

private theorem immNonDerefPlace_span {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState} {slots : BinTree SymSlotV2}
    {ls : List LocalSlot} {m : MemoryState} {src : LocalId}
    {proj : List ProjectionElem} {baseTy : MirTy} {sl : SymSlotV2}
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals src = some baseTy)
    (hSl : binTreeGet? slots src = some sl)
    (hImm : isImmediateSlot sl = true)
    (hProjSpec : proj = [] ∨
      (proj.all isStaticFieldOrIndexProj = true ∧
       (normalizeImmProjPathV2 baseTy proj).isSome = true)) :
    proj.all isStaticFieldOrIndexProj = true ∧
    True ∧
    (∀ ws : List CopyPlaceSpanV2,
      operandIndexClobberedByV2 bodyLocals ls m ws (.copy ⟨src, proj⟩) = false ∧
      operandIndexClobberedByV2 bodyLocals ls m ws (.move ⟨src, proj⟩) = false) ∧
    (∃ steps,
      srcPlaceCopySpanV2 bodyLocals ls m ⟨src, proj⟩ =
        some (.immPath src steps)) := by
  let ⟨c, hSlC, hLsGet⟩ := binTreeToListMapOpt_get? hWf hConc hSl
  have hKind := immediateOrPartial_of_concretize hImm hSlC
  cases proj with
  | nil =>
    refine ⟨rfl, trivial, fun _ => ⟨rfl, rfl⟩, [], ?_⟩
    dsimp only [srcPlaceCopySpanV2]
    rw [hTy, hLsGet]
    cases hKind with
    | inl hI => let ⟨_, hEq⟩ := hI; subst hEq; rfl
    | inr hP => let ⟨_, hEq⟩ := hP; subst hEq; rfl
  | cons pr rest =>
    have hSpec : (pr :: rest).all isStaticFieldOrIndexProj = true ∧
        (normalizeImmProjPathV2 baseTy (pr :: rest)).isSome = true := by
      cases hProjSpec with
      | inl hNil => cases hNil
      | inr hS => exact hS
    have hStatic := hSpec.1
    have hNormSome := hSpec.2
    cases hNorm : normalizeImmProjPathV2 baseTy (pr :: rest) with
    | none => rw [hNorm] at hNormSome; cases hNormSome
    | some steps =>
      have hNoIdx : ∀ ws : List CopyPlaceSpanV2,
          operandIndexClobberedByV2 bodyLocals ls m ws
            (.copy ⟨src, pr :: rest⟩) = false ∧
          operandIndexClobberedByV2 bodyLocals ls m ws
            (.move ⟨src, pr :: rest⟩) = false := fun ws => by
        dsimp only [operandIndexClobberedByV2]
        refine ⟨list_any_eq_false_of_all isStaticFieldOrIndexProj _
          (fun x hx => by
            cases x with
            | field _ _ | constantIndex _ _ _ => rfl
            | deref | subslice _ _ _ | downcast _ | index _ | unsupported => cases hx)
          hStatic, list_any_eq_false_of_all isStaticFieldOrIndexProj _
          (fun x hx => by
            cases x with
            | field _ _ | constantIndex _ _ _ => rfl
            | deref | subslice _ _ _ | downcast _ | index _ | unsupported => cases hx)
          hStatic⟩
      have hRes : resolveIndexProjsV2 bodyLocals ls m (pr :: rest) =
          .ok (pr :: rest) := resolveIndexProjsV2_static hStatic
      refine ⟨hStatic, trivial, hNoIdx, steps, ?_⟩
      cases pr with
      | field idx fTy =>
        dsimp only [srcPlaceCopySpanV2]
        rw [hTy, hLsGet]
        cases hKind with
        | inl hI =>
          let ⟨_, hEq⟩ := hI; subst hEq
          dsimp only; rw [hRes]; dsimp only; rw [hNorm]; rfl
        | inr hP =>
          let ⟨_, hEq⟩ := hP; subst hEq
          dsimp only; rw [hRes]; dsimp only; rw [hNorm]; rfl
      | constantIndex off minLen fromEnd =>
        dsimp only [srcPlaceCopySpanV2]
        rw [hTy, hLsGet]
        cases hKind with
        | inl hI =>
          let ⟨_, hEq⟩ := hI; subst hEq
          dsimp only; rw [hRes]; dsimp only; rw [hNorm]; rfl
        | inr hP =>
          let ⟨_, hEq⟩ := hP; subst hEq
          dsimp only; rw [hRes]; dsimp only; rw [hNorm]; rfl
      | deref | subslice _ _ _ | downcast _ | index _ | unsupported =>
        cases (symBoolAndLeft hStatic)

private theorem operandDerefBaseSpanV2_static
    (bodyLocals : List MirTy) (ls : List LocalSlot) (m : MemoryState)
    (src : LocalId) :
    ∀ proj : List ProjectionElem,
      proj.all isStaticFieldOrIndexProj = true →
      operandDerefBaseSpanV2 bodyLocals ls m (.copy ⟨src, proj⟩) = none ∧
      operandDerefBaseSpanV2 bodyLocals ls m (.move ⟨src, proj⟩) = none
  | [], _ => ⟨rfl, rfl⟩
  | e :: rest, h => by
    cases e with
    | field _ _ | constantIndex _ _ _ =>
      exact operandDerefBaseSpanV2_static bodyLocals ls m src rest h
    | deref | subslice _ _ _ | downcast _ | index _ | unsupported => cases h

theorem operandIsConstOrImm_span {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState} {slots : BinTree SymSlotV2}
    {ls : List LocalSlot} {m : MemoryState} {op : Operand}
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hImmOp : symOperandIsConstOrImm (binTreeOfList bodyLocals) slots op = true) :
    operandDerefBaseSpanV2 bodyLocals ls m op = none ∧
    (∀ ws, operandIndexClobberedByV2 bodyLocals ls m ws op = false) ∧
    ((∃ c, op = .constant c ∧ operandCopySpanV2 bodyLocals ls m op = none) ∨
     (∃ src steps, operandCopySpanV2 bodyLocals ls m op = some (.immPath src steps))) := by
  cases op with
  | constant c => exact ⟨rfl, fun _ => rfl, .inl ⟨c, rfl, rfl⟩⟩
  | copy p =>
    cases p with
    | mk src proj =>
      dsimp only [symOperandIsConstOrImm, symPlaceImmOk] at hImmOp
      rw [binTreeGet?_ofList] at hImmOp
      cases hTy : Trusted.MirSemantics.getElem? bodyLocals src with
      | none => rw [hTy] at hImmOp; cases hImmOp
      | some baseTy =>
        rw [hTy] at hImmOp
        cases hSl : binTreeGet? slots src with
        | none => rw [hSl] at hImmOp; cases hImmOp
        | some sl =>
          rw [hSl] at hImmOp
          dsimp only at hImmOp
          have hImm : isImmediateSlot sl = true := symBoolAndLeft hImmOp
          have hProjOk := symBoolAndRight hImmOp
          have hProjSpec : proj = [] ∨
              (proj.all isStaticFieldOrIndexProj = true ∧
               (normalizeImmProjPathV2 baseTy proj).isSome = true) := by
            cases proj with
            | nil => exact .inl rfl
            | cons _ _ => exact .inr ⟨symBoolAndLeft hProjOk, symBoolAndRight hProjOk⟩
          have hImmRes :=
            immNonDerefPlace_span (m := m) hWf hConc hTy hSl hImm hProjSpec
          let ⟨hSt, _, hNoIdx, steps, hSpan⟩ := hImmRes
          exact ⟨(operandDerefBaseSpanV2_static bodyLocals ls m src proj hSt).1,
            fun ws => (hNoIdx ws).1, .inr ⟨src, steps, hSpan⟩⟩
  | move p =>
    cases p with
    | mk src proj =>
      dsimp only [symOperandIsConstOrImm, symPlaceImmOk] at hImmOp
      rw [binTreeGet?_ofList] at hImmOp
      cases hTy : Trusted.MirSemantics.getElem? bodyLocals src with
      | none => rw [hTy] at hImmOp; cases hImmOp
      | some baseTy =>
        rw [hTy] at hImmOp
        cases hSl : binTreeGet? slots src with
        | none => rw [hSl] at hImmOp; cases hImmOp
        | some sl =>
          rw [hSl] at hImmOp
          dsimp only at hImmOp
          have hImm : isImmediateSlot sl = true := symBoolAndLeft hImmOp
          have hProjOk := symBoolAndRight hImmOp
          have hProjSpec : proj = [] ∨
              (proj.all isStaticFieldOrIndexProj = true ∧
               (normalizeImmProjPathV2 baseTy proj).isSome = true) := by
            cases proj with
            | nil => exact .inl rfl
            | cons _ _ => exact .inr ⟨symBoolAndLeft hProjOk, symBoolAndRight hProjOk⟩
          have hImmRes :=
            immNonDerefPlace_span (m := m) hWf hConc hTy hSl hImm hProjSpec
          let ⟨hSt, _, hNoIdx, steps, hSpan⟩ := hImmRes
          exact ⟨(operandDerefBaseSpanV2_static bodyLocals ls m src proj hSt).2,
            fun ws => (hNoIdx ws).2, .inr ⟨src, steps, hSpan⟩⟩

/-! ### `BinTree` Read-After-Write & `.val` Slot Preservation -/

private theorem nat_sub_beq_false {a b half : Nat}
    (hNe : Nat.beq a b = false) (ha : Nat.blt a half = false)
    (hb : Nat.blt b half = false) :
    Nat.beq (a - half) (b - half) = false := by
  have hLeA : half ≤ a := Nat.not_lt.mp (fun h => by
    have ht : Nat.blt a half = true := Nat.ble_eq.mpr h
    rw [ht] at ha; cases ha)
  have hLeB : half ≤ b := Nat.not_lt.mp (fun h => by
    have ht : Nat.blt b half = true := Nat.ble_eq.mpr h
    rw [ht] at hb; cases hb)
  cases hSub : Nat.beq (a - half) (b - half) with
  | false => rfl
  | true =>
    have hEqSub : a - half = b - half := Nat.eq_of_beq_eq_true hSub
    have hEq : a = b := by
      rw [← Nat.sub_add_cancel hLeA, hEqSub, Nat.sub_add_cancel hLeB]
    rw [hEq, Nat.beq_refl] at hNe; cases hNe

private theorem binTreeGet?_set?_eq {α : Type} :
    ∀ {t t' : BinTree α} {idx : Nat} {v : α},
      binTreeSet? t idx v = some t' →
      binTreeGet? t' idx = some v
  | .empty, _, _, _, h => by cases h
  | .leaf _, _, idx, v, h => by
    change (if Nat.beq idx 0 then some (BinChunkTree.leaf v) else none) = some _ at h
    cases hZ : Nat.beq idx 0 with
    | false => rw [hZ, ite_bool_false rfl] at h; cases h
    | true =>
      rw [hZ, ite_bool_true rfl] at h; cases h
      dsimp only [binTreeGet?, BinChunkTree.get?]
      rw [hZ]; rfl
  | .branch half l r, t', idx, v, h => by
    change (if Nat.blt idx half then
      match binTreeSet? l idx v with
      | some l' => some (.branch half l' r)
      | none => none
    else
      match binTreeSet? r (idx - half) v with
      | some r' => some (.branch half l r')
      | none => none) = some t' at h
    cases hLt : Nat.blt idx half with
    | true =>
      rw [hLt, ite_bool_true rfl] at h
      cases hL : binTreeSet? l idx v with
      | none => rw [hL] at h; cases h
      | some l' =>
        rw [hL] at h; cases h
        change (if Nat.blt idx half then binTreeGet? l' idx
                else binTreeGet? r (idx - half)) = some v
        rw [hLt, ite_bool_true rfl]
        exact binTreeGet?_set?_eq hL
    | false =>
      rw [hLt, ite_bool_false rfl] at h
      cases hR : binTreeSet? r (idx - half) v with
      | none => rw [hR] at h; cases h
      | some r' =>
        rw [hR] at h; cases h
        change (if Nat.blt idx half then binTreeGet? l idx
                else binTreeGet? r' (idx - half)) = some v
        rw [hLt, ite_bool_false rfl]
        exact binTreeGet?_set?_eq hR

private theorem binTreeGet?_set?_ne {α : Type} :
    ∀ {t t' : BinTree α} {idx idx' : Nat} {v : α},
      binTreeSet? t idx v = some t' →
      Nat.beq idx' idx = false →
      binTreeGet? t' idx' = binTreeGet? t idx'
  | .empty, _, _, _, _, h, _ => by cases h
  | .leaf _, _, idx, idx', v, h, hNe => by
    change (if Nat.beq idx 0 then some (BinChunkTree.leaf v) else none) = some _ at h
    cases hZ : Nat.beq idx 0 with
    | false => rw [hZ, ite_bool_false rfl] at h; cases h
    | true =>
      rw [hZ, ite_bool_true rfl] at h; cases h
      have hIdx0 := Nat.eq_of_beq_eq_true hZ; subst hIdx0
      dsimp only [binTreeGet?, BinChunkTree.get?]
      rw [hNe]; rfl
  | .branch half l r, t', idx, idx', v, h, hNe => by
    change (if Nat.blt idx half then
      match binTreeSet? l idx v with
      | some l' => some (.branch half l' r)
      | none => none
    else
      match binTreeSet? r (idx - half) v with
      | some r' => some (.branch half l r')
      | none => none) = some t' at h
    cases hLt : Nat.blt idx half with
    | true =>
      rw [hLt, ite_bool_true rfl] at h
      cases hL : binTreeSet? l idx v with
      | none => rw [hL] at h; cases h
      | some l' =>
        rw [hL] at h; cases h
        change (if Nat.blt idx' half then binTreeGet? l' idx'
                else binTreeGet? r (idx' - half)) =
          (if Nat.blt idx' half then binTreeGet? l idx'
           else binTreeGet? r (idx' - half))
        cases hLt' : Nat.blt idx' half with
        | true =>
          rw [ite_bool_true rfl, ite_bool_true rfl]
          exact binTreeGet?_set?_ne hL hNe
        | false => rfl
    | false =>
      rw [hLt, ite_bool_false rfl] at h
      cases hR : binTreeSet? r (idx - half) v with
      | none => rw [hR] at h; cases h
      | some r' =>
        rw [hR] at h; cases h
        change (if Nat.blt idx' half then binTreeGet? l idx'
                else binTreeGet? r' (idx' - half)) =
          (if Nat.blt idx' half then binTreeGet? l idx'
           else binTreeGet? r (idx' - half))
        cases hLt' : Nat.blt idx' half with
        | true => rfl
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl]
          exact binTreeGet?_set?_ne hR (nat_sub_beq_false hNe hLt' hLt)

private theorem slotValPreserved_of_operand {localsT : BinTree MirTy}
    {m : SymMemV2} {slots0 slots1 : BinTree SymSlotV2} {op : Operand}
    {ty : MirTy} {sv : SymValV2} {obs : List SymObligationV2}
    (hOp : symEvalOperandWithTreesV2 localsT slots0 m op =
      some (ty, sv, slots1, obs)) :
    ∀ lid ptrSym, binTreeGet? slots1 lid = some (.val ptrSym) →
      binTreeGet? slots0 lid = some (.val ptrSym) := by
  cases op with
  | constant c =>
    dsimp only [symEvalOperandWithTreesV2] at hOp
    cases hEvC : evalSymConstV2 c with
    | none => rw [hEvC] at hOp; cases hOp
    | some _ => rw [hEvC] at hOp; cases hOp; exact fun _ _ h => h
  | copy p =>
    dsimp only [symEvalOperandWithTreesV2] at hOp
    cases p with
    | mk lid proj =>
      cases proj with
      | nil =>
        dsimp only at hOp
        cases hTy : binTreeGet? localsT lid with
        | none => rw [hTy] at hOp; cases hOp
        | some baseTy =>
          rw [hTy] at hOp
          cases hSl : binTreeGet? slots0 lid with
          | none => rw [hSl] at hOp; cases hOp
          | some sl =>
            rw [hSl] at hOp
            cases sl with
            | dead | uninit _ | partialTuple _ => cases hOp
            | val sv0 =>
              dsimp only at hOp
              cases hSup : isSupportedV2LocalTy baseTy with
              | false => rw [hSup, ite_bool_false rfl] at hOp; cases hOp
              | true =>
                rw [hSup, ite_bool_true rfl] at hOp; cases hOp
                exact fun _ _ h => h
      | cons pr rest =>
        have hCopyProj : ∀ (projE : ProjectionElem) (restP : List ProjectionElem)
            (optTy : Option MirTy) (optSl : Option SymSlotV2),
            (match optTy with
             | none => none
             | some baseTy =>
               match optSl with
               | some (.val sv0) =>
                 match symProjectValV2 baseTy sv0 (projE :: restP) with
                 | some (leafTy, leafSv) => some (leafTy, leafSv, slots0, [])
                 | none => none
               | some (.partialTuple fs) =>
                 match asFieldProj? projE with
                 | none => none
                 | some (idx, fTy) =>
                   match restP with
                   | _ :: _ => none
                   | [] =>
                     match asTupleFields? baseTy with
                     | none => none
                     | some ts =>
                       match symGetElem? ts idx with
                       | none => none
                       | some elemTy =>
                         match symGetElem? fs idx with
                         | some (some elemSv) =>
                           if symMirTyEq elemTy fTy then
                             some (elemTy, elemSv, slots0, [])
                           else none
                         | none | some none => none
               | none | some .dead | some (.uninit _) => none) =
              some (ty, sv, slots1, obs) →
            ∀ id s, binTreeGet? slots1 id = some (.val s) →
              binTreeGet? slots0 id = some (.val s) := by
          intro projE restP optTy optSl hOp'
          cases optTy with
          | none => cases hOp'
          | some baseTy =>
            cases optSl with
            | none => cases hOp'
            | some sl =>
              cases sl with
              | dead | uninit _ => cases hOp'
              | val sv0 =>
                dsimp only at hOp'
                cases hP : symProjectValV2 baseTy sv0 (projE :: restP) with
                | none => rw [hP] at hOp'; cases hOp'
                | some _ => rw [hP] at hOp'; cases hOp'; exact fun _ _ h => h
              | partialTuple fs =>
                dsimp only at hOp'
                cases hFP : asFieldProj? projE with
                | none => rw [hFP] at hOp'; cases hOp'
                | some fp =>
                  rw [hFP] at hOp'; dsimp only at hOp'
                  cases restP with
                  | cons _ _ => cases hOp'
                  | nil =>
                    cases hTF : asTupleFields? baseTy with
                    | none => rw [hTF] at hOp'; cases hOp'
                    | some ts =>
                      rw [hTF] at hOp'; dsimp only at hOp'
                      cases hGT : symGetElem? ts fp.1 with
                      | none => rw [hGT] at hOp'; cases hOp'
                      | some elemTy =>
                        rw [hGT] at hOp'
                        cases hGF : symGetElem? fs fp.1 with
                        | none => rw [hGF] at hOp'; cases hOp'
                        | some o =>
                          rw [hGF] at hOp'
                          cases o with
                          | none => cases hOp'
                          | some _ =>
                            dsimp only at hOp'
                            cases hEq : symMirTyEq elemTy fp.2 with
                            | false => rw [hEq, ite_bool_false rfl] at hOp'; cases hOp'
                            | true => rw [hEq, ite_bool_true rfl] at hOp'; cases hOp'; exact fun _ _ h => h
        cases pr with
        | deref =>
          dsimp only at hOp
          cases hRes : symResolveDerefPlaceV2 localsT slots0 m
              ⟨lid, .deref :: rest⟩ with
          | none => rw [hRes] at hOp; cases hOp
          | some _ => rw [hRes] at hOp; cases hOp; exact fun _ _ h => h
        | field i fTy =>
          dsimp only at hOp
          exact hCopyProj (.field i fTy) rest _ _ hOp
        | constantIndex o ml fe =>
          dsimp only at hOp
          exact hCopyProj (.constantIndex o ml fe) rest _ _ hOp
        | subslice f t fe =>
          dsimp only at hOp
          exact hCopyProj (.subslice f t fe) rest _ _ hOp
        | downcast i =>
          dsimp only at hOp
          exact hCopyProj (.downcast i) rest _ _ hOp
        | index i =>
          dsimp only at hOp
          exact hCopyProj (.index i) rest _ _ hOp
        | unsupported =>
          dsimp only at hOp
          exact hCopyProj .unsupported rest _ _ hOp
  | move p =>
    dsimp only [symEvalOperandWithTreesV2] at hOp
    cases p with
    | mk lid proj =>
      cases proj with
      | nil =>
        dsimp only at hOp
        cases hTy : binTreeGet? localsT lid with
        | none => rw [hTy] at hOp; cases hOp
        | some baseTy =>
          rw [hTy] at hOp
          cases hSl : binTreeGet? slots0 lid with
          | none => rw [hSl] at hOp; cases hOp
          | some sl =>
            rw [hSl] at hOp
            cases sl with
            | dead | uninit _ | partialTuple _ => cases hOp
            | val sv0 =>
              dsimp only at hOp
              cases hSup : isSupportedV2LocalTy baseTy with
              | false => rw [hSup, ite_bool_false rfl] at hOp; cases hOp
              | true =>
                rw [hSup, ite_bool_true rfl] at hOp
                cases hS : binTreeSet? slots0 lid (.uninit baseTy) with
                | none => rw [hS] at hOp; cases hOp
                | some s1 =>
                  rw [hS] at hOp; cases hOp
                  intro lid' ptrSym hGet
                  cases hEq : Nat.beq lid' lid with
                  | true =>
                    have hId := Nat.eq_of_beq_eq_true hEq; subst hId
                    rw [binTreeGet?_set?_eq hS] at hGet; cases hGet
                  | false =>
                    rw [binTreeGet?_set?_ne hS hEq] at hGet; exact hGet
      | cons pr rest =>
        dsimp only at hOp
        cases hFP : asFieldProj? pr with
        | none => rw [hFP] at hOp; cases hOp
        | some fp =>
          rw [hFP] at hOp
          cases rest with
          | cons _ _ => cases hOp
          | nil =>
            cases hTy : binTreeGet? localsT lid with
            | none => rw [hTy] at hOp; cases hOp
            | some baseTy =>
              rw [hTy] at hOp
              dsimp only at hOp
              cases hTF : asTupleFields? baseTy with
              | none => rw [hTF] at hOp; cases hOp
              | some ts =>
                rw [hTF] at hOp
                dsimp only at hOp
                cases hGT : symGetElem? ts fp.1 with
                | none => rw [hGT] at hOp; cases hOp
                | some elemTy =>
                  rw [hGT] at hOp; dsimp only at hOp
                  cases hEq : symMirTyEq elemTy fp.2 with
                  | false => rw [hEq, Bool.not_false, ite_bool_true rfl] at hOp; cases hOp
                  | true =>
                    rw [hEq, Bool.not_true, ite_bool_false rfl] at hOp
                    have hMoveSplit :
                        ∀ {fs0 : List (Option SymValV2)}
                          {fs' : List (Option SymValV2)},
                          symSetElem? fs0 fp.1 (movedFieldSym? elemTy) =
                            some fs' →
                          binTreeSet? slots0 lid
                              (if fs'.all Option.isNone then .uninit baseTy
                               else .partialTuple fs') = some slots1 →
                          ∀ lid' ptrSym,
                            binTreeGet? slots1 lid' = some (.val ptrSym) →
                            binTreeGet? slots0 lid' = some (.val ptrSym) := by
                      intro fs0 fs' _ hS lid' ptrSym hGet
                      cases hEqId : Nat.beq lid' lid with
                      | true =>
                        have hId := Nat.eq_of_beq_eq_true hEqId; subst hId
                        rw [binTreeGet?_set?_eq hS] at hGet
                        cases hAllNone : fs'.all Option.isNone with
                        | true => rw [ite_bool_true hAllNone] at hGet; cases hGet
                        | false => rw [ite_bool_false hAllNone] at hGet; cases hGet
                      | false =>
                        rw [binTreeGet?_set?_ne hS hEqId] at hGet; exact hGet
                    have hMoveFromSlots : ∀ (fsSrc : List (Option SymValV2))
                        (obsSrc : List SymObligationV2),
                        (match symGetElem? fsSrc fp.1 with
                         | some (some elemSv) =>
                           match symSetElem? fsSrc fp.1 (movedFieldSym? elemTy) with
                           | none => none
                           | some fs' =>
                             match binTreeSet? slots0 lid
                                 (if fs'.all Option.isNone then .uninit baseTy
                                  else .partialTuple fs') with
                             | some slots1 => some (elemTy, elemSv, slots1, obsSrc)
                             | none => none
                         | none | some none => none) = some (ty, sv, slots1, obs) →
                        ∀ lid' ptrSym,
                          binTreeGet? slots1 lid' = some (.val ptrSym) →
                          binTreeGet? slots0 lid' = some (.val ptrSym) := by
                      intro fsSrc obsSrc hSrc
                      cases hGF : symGetElem? fsSrc fp.1 with
                      | none => rw [hGF] at hSrc; cases hSrc
                      | some o =>
                        rw [hGF] at hSrc
                        cases o with
                        | none => cases hSrc
                        | some elemSv =>
                          cases hSF : symSetElem? fsSrc fp.1
                              (movedFieldSym? elemTy) with
                          | none => rw [hSF] at hSrc; cases hSrc
                          | some fs' =>
                            rw [hSF] at hSrc; dsimp only at hSrc
                            cases hS : binTreeSet? slots0 lid
                                (if fs'.all Option.isNone then .uninit baseTy
                                 else .partialTuple fs') with
                            | none => rw [hS] at hSrc; cases hSrc
                            | some s1 =>
                              rw [hS] at hSrc; cases hSrc
                              exact hMoveSplit hSF hS
                    cases hSl : binTreeGet? slots0 lid with
                    | none => rw [hSl] at hOp; cases hOp
                    | some sl =>
                      rw [hSl] at hOp
                      cases sl with
                      | dead | uninit _ => cases hOp
                      | partialTuple fs =>
                        dsimp only at hOp
                        exact hMoveFromSlots fs [] hOp
                      | val sv0 =>
                        dsimp only at hOp
                        cases hTup : asSymTuple? sv0 with
                        | none =>
                          rw [hTup] at hOp; dsimp only at hOp
                          exact hMoveFromSlots (mkProjFieldSlots sv0 0 ts.length)
                            [.checkVal sv0 baseTy] hOp
                        | some svs =>
                          rw [hTup] at hOp; dsimp only at hOp
                          cases hSLen : Nat.beq svs.length ts.length with
                          | true =>
                            rw [hSLen, ite_bool_true rfl] at hOp; dsimp only at hOp
                            exact hMoveFromSlots (svs.map some) [] hOp
                          | false =>
                            rw [hSLen, ite_bool_false rfl] at hOp; dsimp only at hOp
                            exact hMoveFromSlots (mkProjFieldSlots sv0 0 ts.length)
                              [.checkVal sv0 baseTy] hOp

private theorem derefOperand_srcPlaceCopySpanV2 {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState} {slots0 slotsK : BinTree SymSlotV2}
    {ls0 : List LocalSlot} {m : SymMemV2} {memState : MemoryState}
    {lid : LocalId} {rest : List ProjectionElem} {pt : MirTy}
    {ptrSv : SymValV2} {isSliceElem : Bool} {ptrObs : List SymObligationV2}
    (hMem : m.evalFrom args base = some memState)
    (hWf0 : BinChunkTree.wf slots0 = true)
    (hConc0 : concretizeLocalsV2From args base slots0 = some ls0)
    (hPres : ∀ id s, binTreeGet? slotsK id = some (.val s) →
      binTreeGet? slots0 id = some (.val s))
    (hRes : symResolveDerefPlaceV2 (binTreeOfList bodyLocals) slotsK m
      ⟨lid, .deref :: rest⟩ = some (ptrSv, pt, isSliceElem, ptrObs))
    (hObs : symObligationsHoldV2From args base ptrObs)
    (hPosIfFull : isSliceElem = false →
      ∃ lay, layoutOfTyV2 pt = some lay ∧ Nat.blt 0 lay.size = true ∧
        ∃ pv v, ptrSv.evalFrom args base = some (.ptr pv) ∧
          readMemPtrV2 memState pt pv = .ok v) :
    ∃ aid off sz,
      srcPlaceCopySpanV2 bodyLocals ls0 memState ⟨lid, .deref :: rest⟩ =
        some (.memRange aid off sz) := by
  dsimp only [symResolveDerefPlaceV2] at hRes
  rw [binTreeGet?_ofList] at hRes
  cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
  | none => rw [hTy] at hRes; cases hRes
  | some baseTy =>
    rw [hTy] at hRes
    cases hSl : binTreeGet? slotsK lid with
    | none => rw [hSl] at hRes; cases hRes
    | some slK =>
      rw [hSl] at hRes
      cases slK with
      | dead | uninit _ | partialTuple _ => cases hRes
      | val ptrSym =>
        dsimp only at hRes
        have hSl0 := hPres lid ptrSym hSl
        let ⟨c0, hSlC0, hLsGet0⟩ := binTreeToListMapOpt_get? hWf0 hConc0 hSl0
        dsimp only [SymSlotV2.concretizeFrom] at hSlC0
        cases hBase : asPtrOrRefTy? baseTy with
        | none => rw [hBase] at hRes; cases hRes
        | some r =>
          let (isRef, baseMut, ptBase) := r
          rw [hBase] at hRes; dsimp only at hRes
          have hBaseTyEq : baseTy =
              if isRef then .ref baseMut ptBase else .rawPtr baseMut ptBase := by
            cases baseTy with
            | ref _ _ => cases hBase; rfl
            | rawPtr _ _ => cases hBase; rfl
            | bool | int _ _ | unit | never | char | str | ordering | enum _
            | tuple _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
            | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
            | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hBase
          cases rest with
          | nil =>
            cases hCond : (!isUnsizedTy ptBase && (layoutOfTyV2 ptBase).isSome) with
            | false => rw [hCond] at hRes; cases hRes
            | true =>
              rw [hCond, ite_bool_true rfl] at hRes; cases hRes
              let ⟨lay, hLay, hPos, pv, rv, hEvPtr, hRead⟩ := hPosIfFull rfl
              rw [hEvPtr] at hSlC0; cases hSlC0
              have hAid : ∃ aid, pv.allocId = some aid := by
                unfold readMemPtrV2 at hRead
                rw [bool_not_true_eq_false (symBoolAndLeft hCond),
                  ite_bool_false rfl, hLay] at hRead
                dsimp only at hRead
                cases hA : pv.allocId with
                | some aid => exact ⟨aid, rfl⟩
                | none =>
                  rw [hA] at hRead
                  dsimp only at hRead
                  have hBad :
                      (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
                        !Nat.beq (Nat.mod pv.offsetBytes.toNat
                          (Nat.pow 2 lay.alignLog2)) 0) = true := by
                    rw [hPos]; cases Nat.beq pv.offsetBytes.toNat 0 <;> rfl
                  rw [hBad, ite_bool_true rfl] at hRead; cases hRead
              let ⟨aid, hAidEq⟩ := hAid
              refine ⟨aid, pv.offsetBytes.toNat, lay.size, ?_⟩
              subst hBaseTyEq
              cases isRef <;>
                · first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
                  dsimp only [srcPlaceCopySpanV2]
                  rw [hTy, hLsGet0]
                  dsimp only
                  rw [hAidEq]
                  dsimp only
                  rw [hLay]; rfl
          | cons elemProj tail =>
            cases tail with
            | cons _ _ => cases hRes
            | nil =>
              cases hSlTy : asSliceTy? ptBase with
              | none => rw [hSlTy] at hRes; cases hRes
              | some sElem =>
                rw [hSlTy] at hRes; dsimp only at hRes
                have hPtEq : ptBase = .slice sElem := by
                  cases ptBase with
                  | slice _ => cases hSlTy; rfl
                  | bool | int _ _ | unit | never | char | str | ordering
                  | enum _ | tuple _ | ref _ _ | rawPtr _ _ | array _ _
                  | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
                  | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                  | adtEnum _ _ | unsupported => cases hSlTy
                cases hBad : (isUnsizedTy sElem || isRefTy sElem ||
                    (layoutOfTyV2 sElem).isNone) with
                | true => rw [hBad, ite_bool_true rfl] at hRes; cases hRes
                | false =>
                  rw [hBad, ite_bool_false rfl] at hRes
                  have hG1 := bool_or_eq_false hBad
                  cases hLayS : layoutOfTyV2 sElem with
                  | none => rw [hLayS] at hG1; cases hG1.2
                  | some elemLay =>
                    cases elemProj with
                    | constantIndex off minLen fromEnd =>
                      cases hRes
                      let ⟨⟨ms1, sp, slen, aid, offOut, hM1, hEvSp, hAddr, _⟩,
                          _⟩ := hObs
                      rw [hMem] at hM1; cases hM1
                      rw [hEvSp] at hSlC0; cases hSlC0
                      refine ⟨aid, offOut, elemLay.size, ?_⟩
                      subst hBaseTyEq; subst hPtEq
                      cases isRef <;>
                        · first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
                          dsimp only [srcPlaceCopySpanV2]
                          rw [hTy, hLsGet0]
                          dsimp only
                          rw [resolveIndexProjsV2_static (by rfl)]
                          dsimp only
                          rw [hAddr]
                          dsimp only
                          rw [hLayS]; rfl
                    | index idxLid =>
                      dsimp only at hRes
                      rw [binTreeGet?_ofList] at hRes
                      cases hIdxTy : Trusted.MirSemantics.getElem? bodyLocals idxLid with
                      | none => rw [hIdxTy] at hRes; cases hRes
                      | some idxTy =>
                        rw [hIdxTy] at hRes
                        cases idxTy with
                        | int iw is =>
                          cases iw with
                          | isize =>
                            cases is with
                            | true => cases hRes
                            | false =>
                              cases hIdxSl : binTreeGet? slotsK idxLid with
                              | none => rw [hIdxSl] at hRes; cases hRes
                              | some idxSl =>
                                rw [hIdxSl] at hRes
                                cases idxSl with
                                | dead | uninit _ | partialTuple _ => cases hRes
                                | val idxSym =>
                                  cases hRes
                                  have hIdxSl0 := hPres idxLid idxSym hIdxSl
                                  let ⟨cI, hCI, hIdxLs0⟩ :=
                                    binTreeToListMapOpt_get? hWf0 hConc0 hIdxSl0
                                  dsimp only [SymSlotV2.concretizeFrom] at hCI
                                  let ⟨⟨ms1, sp, slen, iSv, aid, offOut,
                                      hM1, hEvSp, hEvIdx, hW, hS, hAddr, _⟩, _⟩ :=
                                    hObs
                                  rw [hMem] at hM1; cases hM1
                                  rw [hEvSp] at hSlC0; cases hSlC0
                                  rw [hEvIdx] at hCI; cases hCI
                                  have hResIdx : resolveIndexProjsV2 bodyLocals
                                      ls0 memState [.index idxLid] =
                                      .ok [.constantIndex iSv.bits.toNat
                                        (iSv.bits.toNat + 1) false] := by
                                    dsimp only [resolveIndexProjsV2,
                                      readIndexLocalV2]
                                    rw [hIdxTy, hIdxLs0]
                                    dsimp only
                                    rw [hW, hS]; rfl
                                  refine ⟨aid, offOut, elemLay.size, ?_⟩
                                  subst hBaseTyEq; subst hPtEq
                                  cases isRef <;>
                                    · first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
                                      dsimp only [srcPlaceCopySpanV2]
                                      rw [hTy, hLsGet0]
                                      dsimp only
                                      rw [hResIdx]
                                      dsimp only
                                      rw [hAddr]
                                      dsimp only
                                      rw [hLayS]; rfl
                          | i8 | i16 | i32 | i64 | i128 => cases hRes
                        | bool | unit | never | char | str | ordering | enum _
                        | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _
                        | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
                        | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                        | adtEnum _ _ | unsupported => cases hRes
                    | deref | field _ _ | subslice _ _ _ | downcast _ | unsupported => cases hRes

theorem operandSafeForLocal_props {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState}
    {slots0 slotsK slotsNext : BinTree SymSlotV2} {ls0 : List LocalSlot}
    {m : SymMemV2} {memState : MemoryState} {dstLid : LocalId}
    {op : Operand} {opTy : MirTy} {opSv : SymValV2}
    {opObs : List SymObligationV2}
    (hMem : m.evalFrom args base = some memState)
    (hWf0 : BinChunkTree.wf slots0 = true)
    (hConc0 : concretizeLocalsV2From args base slots0 = some ls0)
    (hPres : ∀ id s, binTreeGet? slotsK id = some (.val s) →
      binTreeGet? slots0 id = some (.val s))
    (hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slotsK m op =
      some (opTy, opSv, slotsNext, opObs))
    (hObs : symObligationsHoldV2From args base opObs)
    (hSafe : symAggOperandSafeForLocal (binTreeOfList bodyLocals) slots0
      dstLid op = true) :
    (operandDerefBaseSpanV2 bodyLocals ls0 memState op = none ∨
     ∃ ptrSpan,
       operandDerefBaseSpanV2 bodyLocals ls0 memState op = some (some ptrSpan) ∧
       ∀ (ws : List CopyPlaceSpanV2),
         (∀ w, w ∈ ws → ∃ steps, w = CopyPlaceSpanV2.immPath dstLid steps) →
         ws.any (fun w => copySpansOverlapV2 w ptrSpan) = false) ∧
    (∀ (ws : List CopyPlaceSpanV2),
      (∀ w, w ∈ ws → ∃ steps, w = CopyPlaceSpanV2.immPath dstLid steps) →
      operandIndexClobberedByV2 bodyLocals ls0 memState ws op = false) ∧
    ((∃ c, op = .constant c ∧
       operandCopySpanV2 bodyLocals ls0 memState op = none) ∨
     (∃ src steps, Nat.beq dstLid src = false ∧
       operandCopySpanV2 bodyLocals ls0 memState op =
         some (.immPath src steps)) ∨
     (∃ aid off sz,
       operandCopySpanV2 bodyLocals ls0 memState op =
         some (.memRange aid off sz))) := by
  cases op with
  | constant c => exact ⟨.inl rfl, fun _ _ => rfl, .inl ⟨c, rfl, rfl⟩⟩
  | move p =>
    cases p with
    | mk src proj =>
      dsimp only [symAggOperandSafeForLocal] at hSafe
      rw [binTreeGet?_ofList] at hSafe
      have hNe : Nat.beq dstLid src = false :=
        bool_not_true_eq_false (symBoolAndLeft hSafe)
      have hSafeR := symBoolAndRight hSafe
      cases hTy : Trusted.MirSemantics.getElem? bodyLocals src with
      | none => rw [hTy] at hSafeR; cases hSafeR
      | some baseTy =>
        rw [hTy] at hSafeR
        cases hSl : binTreeGet? slots0 src with
        | none => rw [hSl] at hSafeR; cases hSafeR
        | some sl =>
          rw [hSl] at hSafeR
          dsimp only at hSafeR
          have hImm : isImmediateSlot sl = true := symBoolAndLeft hSafeR
          have hProjOk := symBoolAndRight hSafeR
          have hProjSpec : proj = [] ∨
              (proj.all isStaticFieldOrIndexProj = true ∧
               (normalizeImmProjPathV2 baseTy proj).isSome = true) := by
            cases proj with
            | nil => exact .inl rfl
            | cons _ _ => exact .inr ⟨symBoolAndLeft hProjOk, symBoolAndRight hProjOk⟩
          have hImmRes :=
            immNonDerefPlace_span (m := memState) hWf0 hConc0 hTy hSl hImm
              hProjSpec
          let ⟨hSt, _, hNoIdx, steps, hSpan⟩ := hImmRes
          refine ⟨.inl (operandDerefBaseSpanV2_static bodyLocals ls0 memState
              src proj hSt).2,
            fun ws _ => (hNoIdx ws).2, .inr (.inl ⟨src, steps, hNe, hSpan⟩)⟩
  | copy p =>
    cases p with
    | mk src proj =>
      dsimp only [symAggOperandSafeForLocal] at hSafe
      rw [binTreeGet?_ofList] at hSafe
      have hNe : Nat.beq dstLid src = false :=
        bool_not_true_eq_false (symBoolAndLeft hSafe)
      have hSafeR := symBoolAndRight hSafe
      cases hTy : Trusted.MirSemantics.getElem? bodyLocals src with
      | none => rw [hTy] at hSafeR; cases hSafeR
      | some baseTy =>
        rw [hTy] at hSafeR
        cases hSl : binTreeGet? slots0 src with
        | none => rw [hSl] at hSafeR; cases hSafeR
        | some sl =>
          rw [hSl] at hSafeR
          dsimp only at hSafeR
          cases hImm : isImmediateSlot sl with
          | false => rw [hImm] at hSafeR; cases hSafeR
          | true =>
            rw [hImm, Bool.not_true, ite_bool_false rfl] at hSafeR
            cases proj with
            | nil =>
              have hImmRes :=
                immNonDerefPlace_span (m := memState) hWf0 hConc0 hTy hSl hImm
                  (.inl rfl)
              let ⟨hNoDeref, _, hNoIdx, steps, hSpan⟩ := hImmRes
              exact ⟨.inl rfl, fun ws _ => (hNoIdx ws).1,
                .inr (.inl ⟨src, steps, hNe, hSpan⟩)⟩
            | cons pr rest =>
              cases pr with
              | deref =>
                dsimp only [symEvalOperandWithTreesV2] at hOp
                cases hRes : symResolveDerefPlaceV2 (binTreeOfList bodyLocals)
                    slotsK m ⟨src, .deref :: rest⟩ with
                | none => rw [hRes] at hOp; cases hOp
                | some res =>
                  let (ptrSv, pt, isSliceElem, ptrObs) := res
                  rw [hRes] at hOp; cases hOp
                  let ⟨hPtrObs, hRdObs⟩ := symObligationsHoldV2_appendObs.mp hObs
                  let ⟨msRd, pvRd, vRd, hMRd, hEvPtrRd, hRdMem⟩ := hRdObs.1
                  rw [hMem] at hMRd; cases hMRd
                  let ⟨cSrc, hSrcC, hSrcLs⟩ :=
                    binTreeToListMapOpt_get? hWf0 hConc0 hSl
                  have hKindSrc := immediateOrPartial_of_concretize hImm hSrcC
                  have hBaseSpan : srcPlaceCopySpanV2 bodyLocals ls0 memState
                      { localId := src, projection := [] } =
                      some (.immPath src []) := by
                    dsimp only [srcPlaceCopySpanV2]; rw [hTy, hSrcLs]
                    cases hKindSrc with
                    | inl hI => let ⟨_, hEq⟩ := hI; subst hEq; rfl
                    | inr hP => let ⟨_, hEq⟩ := hP; subst hEq; rfl
                  have hDerefBase : operandDerefBaseSpanV2 bodyLocals ls0 memState
                      (.copy ⟨src, .deref :: rest⟩) =
                      some (some (.immPath src [])) := by
                    dsimp only [operandDerefBaseSpanV2]
                    change (if true then some (srcPlaceCopySpanV2 bodyLocals ls0
                      memState { localId := src, projection := [] }) else none) = _
                    rw [hBaseSpan]; rfl
                  have hPtrOk : operandDerefBaseSpanV2 bodyLocals ls0 memState
                        (.copy ⟨src, .deref :: rest⟩) = none ∨
                      ∃ ptrSpan,
                        operandDerefBaseSpanV2 bodyLocals ls0 memState
                          (.copy ⟨src, .deref :: rest⟩) = some (some ptrSpan) ∧
                        ∀ (ws : List CopyPlaceSpanV2),
                          (∀ w, w ∈ ws → ∃ steps, w = CopyPlaceSpanV2.immPath dstLid steps) →
                          ws.any (fun w => copySpansOverlapV2 w ptrSpan) = false :=
                    .inr ⟨.immPath src [], hDerefBase,
                      fun _ hWs => list_any_immPath_ne hNe hWs⟩
                  have hPosFull : isSliceElem = false →
                      ∃ lay, layoutOfTyV2 opTy = some lay ∧ Nat.blt 0 lay.size = true ∧
                        ∃ pv v, ptrSv.evalFrom args base = some (.ptr pv) ∧
                          readMemPtrV2 memState opTy pv = .ok v := by
                    intro hSlFalse
                    subst hSlFalse
                    cases rest with
                    | cons ep tail =>
                      dsimp only [symResolveDerefPlaceV2] at hRes
                      cases hB1 : binTreeGet? (binTreeOfList bodyLocals) src with
                      | none => rw [hB1] at hRes; cases hRes
                      | some baseTyK =>
                        rw [hB1] at hRes
                        cases hS1 : binTreeGet? slotsK src with
                        | none => rw [hS1] at hRes; cases hRes
                        | some slK =>
                          rw [hS1] at hRes
                          cases slK with
                          | dead | uninit _ | partialTuple _ => cases hRes
                          | val _ =>
                            dsimp only at hRes
                            cases hAsK : asPtrOrRefTy? baseTyK with
                            | none => rw [hAsK] at hRes; cases hRes
                            | some rK =>
                              rw [hAsK] at hRes; dsimp only at hRes
                              cases tail with
                              | cons _ _ => cases hRes
                              | nil =>
                                cases hAsSlK : asSliceTy? rK.2.2 with
                                | none => rw [hAsSlK] at hRes; cases hRes
                                | some sElK =>
                                  rw [hAsSlK] at hRes; dsimp only at hRes
                                  cases hBadK : (isUnsizedTy sElK || isRefTy sElK ||
                                      (layoutOfTyV2 sElK).isNone) with
                                  | true => rw [hBadK, ite_bool_true rfl] at hRes; cases hRes
                                  | false =>
                                    rw [hBadK, ite_bool_false rfl] at hRes
                                    cases ep with
                                    | constantIndex _ _ _ => cases hRes
                                    | index idxL =>
                                      dsimp only at hRes
                                      cases hBTI : binTreeGet? (binTreeOfList bodyLocals) idxL with
                                      | none => rw [hBTI] at hRes; cases hRes
                                      | some ity =>
                                        rw [hBTI] at hRes
                                        cases ity with
                                        | int iw is =>
                                          cases iw with
                                          | isize =>
                                            cases is with
                                            | true => cases hRes
                                            | false =>
                                              cases hBSI : binTreeGet? slotsK idxL with
                                              | none => rw [hBSI] at hRes; cases hRes
                                              | some isl =>
                                                rw [hBSI] at hRes
                                                cases isl <;> cases hRes
                                          | i8 | i16 | i32 | i64 | i128 => cases hRes
                                        | bool | unit | never | char | str | ordering
                                        | enum _ | tuple _ | ref _ _ | rawPtr _ _
                                        | slice _ | array _ _ | vec _ | box _
                                        | rangeTo _ | rangeFrom _ | range _
                                        | option _ | struct_ _ _ | recAdt _ _
                                        | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRes
                                    | deref | field _ _ | subslice _ _ _ | downcast _ | unsupported => cases hRes
                    | nil =>
                      cases hAsPR : asPtrOrRefTy? baseTy with
                      | none => rw [hAsPR] at hSafeR; cases hSafeR
                      | some r =>
                        let (_, _, ptBase) := r
                        rw [hAsPR] at hSafeR
                        dsimp only at hSafeR
                        have hPtEq : ptBase = opTy := by
                          dsimp only [symResolveDerefPlaceV2] at hRes
                          rw [binTreeGet?_ofList, hTy] at hRes
                          cases hSK : binTreeGet? slotsK src with
                          | none => rw [hSK] at hRes; cases hRes
                          | some slk =>
                            rw [hSK] at hRes
                            cases slk with
                            | dead | uninit _ | partialTuple _ => cases hRes
                            | val _ =>
                              dsimp only at hRes
                              rw [hAsPR] at hRes; dsimp only at hRes
                              cases hC1 : (!isUnsizedTy ptBase && (layoutOfTyV2 ptBase).isSome) with
                              | false => rw [hC1] at hRes; cases hRes
                              | true => rw [hC1, ite_bool_true rfl] at hRes; cases hRes; rfl
                        have hLayS := symBoolAndRight hSafeR
                        rw [hPtEq] at hLayS
                        cases hLay : layoutOfTyV2 opTy with
                        | none => rw [hLay] at hLayS; cases hLayS
                        | some lay =>
                          rw [hLay] at hLayS
                          refine ⟨lay, rfl, hLayS, pvRd, vRd, hEvPtrRd, hRdMem⟩
                  let ⟨aid, off, sz, hSrcSpan⟩ :=
                    derefOperand_srcPlaceCopySpanV2 hMem hWf0 hConc0 hPres hRes
                      hPtrObs hPosFull
                  have hIdxOk : ∀ ws, (∀ w, w ∈ ws → ∃ steps, w = .immPath dstLid steps) →
                      operandIndexClobberedByV2 bodyLocals ls0 memState ws
                        (.copy ⟨src, .deref :: rest⟩) = false := by
                    intro ws hWs
                    cases rest with
                    | nil => rfl
                    | cons elemProj tail =>
                      cases tail with
                      | cons _ _ =>
                        dsimp only at hSafeR
                        cases hAsPR : asPtrOrRefTy? baseTy with
                        | none => rw [hAsPR] at hSafeR; cases hSafeR
                        | some _ => rw [hAsPR] at hSafeR; cases hSafeR
                      | nil =>
                        cases hAsPR : asPtrOrRefTy? baseTy with
                        | none => rw [hAsPR] at hSafeR; cases hSafeR
                        | some r =>
                          rw [hAsPR] at hSafeR; dsimp only at hSafeR
                          cases hSlT : asSliceTy? r.2.2 with
                          | none => rw [hSlT] at hSafeR; cases hSafeR
                          | some sEl =>
                            rw [hSlT] at hSafeR; dsimp only at hSafeR
                            cases hBad : (isUnsizedTy sEl || isRefTy sEl ||
                                (layoutOfTyV2 sEl).isNone) with
                            | true => rw [hBad, ite_bool_true rfl] at hSafeR; cases hSafeR
                            | false =>
                              rw [hBad, ite_bool_false rfl] at hSafeR
                              cases elemProj with
                              | constantIndex _ _ _ => rfl
                              | index idxLid =>
                                dsimp only at hSafeR
                                rw [binTreeGet?_ofList] at hSafeR
                                have hNeIdx : Nat.beq dstLid idxLid = false :=
                                  bool_not_true_eq_false (symBoolAndLeft hSafeR)
                                have hIdxSafe := symBoolAndRight hSafeR
                                cases hITy : Trusted.MirSemantics.getElem? bodyLocals idxLid with
                                | none => rw [hITy] at hIdxSafe; cases hIdxSafe
                                | some iTy =>
                                  rw [hITy] at hIdxSafe
                                  cases iTy with
                                  | int iw is =>
                                    cases iw with
                                    | isize =>
                                      cases is with
                                      | true => cases hIdxSafe
                                      | false =>
                                        cases hISl : binTreeGet? slots0 idxLid with
                                        | none => rw [hISl] at hIdxSafe; cases hIdxSafe
                                        | some isl =>
                                          rw [hISl] at hIdxSafe
                                          cases isl with
                                          | dead | uninit _ | partialTuple _ => cases hIdxSafe
                                          | val isym =>
                                            let ⟨ci, hCi, hILs⟩ :=
                                              binTreeToListMapOpt_get? hWf0 hConc0 hISl
                                            have hIKind :=
                                              immediateOrPartial_of_concretize rfl hCi
                                            have hISpan : srcPlaceCopySpanV2 bodyLocals
                                                ls0 memState
                                                { localId := idxLid, projection := [] } =
                                                some (.immPath idxLid []) := by
                                              dsimp only [srcPlaceCopySpanV2]
                                              rw [hITy, hILs]
                                              cases hIKind with
                                              | inl hI => let ⟨_, hE⟩ := hI; subst hE; rfl
                                              | inr hP => let ⟨_, hE⟩ := hP; subst hE; rfl
                                            dsimp only [operandIndexClobberedByV2]
                                            change (false || ((match srcPlaceCopySpanV2
                                                bodyLocals ls0 memState
                                                { localId := idxLid, projection := [] } with
                                              | none => !ws.isEmpty
                                              | some idxSpan =>
                                                ws.any (fun w =>
                                                  copySpansOverlapV2 w idxSpan)) || false)) =
                                              false
                                            rw [hISpan, Bool.false_or, Bool.or_false]
                                            exact list_any_immPath_ne hNeIdx hWs
                                    | i8 | i16 | i32 | i64 | i128 => cases hIdxSafe
                                  | bool | unit | never | char | str | ordering | enum _
                                  | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _
                                  | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
                                  | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                                  | adtEnum _ _ | unsupported => cases hIdxSafe
                              | deref | field _ _ | subslice _ _ _ | downcast _ | unsupported => cases hSafeR
                  exact ⟨hPtrOk, hIdxOk, .inr (.inr ⟨aid, off, sz, hSrcSpan⟩)⟩
              | field i fTy =>
                have hProjSpec : (ProjectionElem.field i fTy :: rest) = [] ∨
                    ((ProjectionElem.field i fTy :: rest).all
                      isStaticFieldOrIndexProj = true ∧
                     (normalizeImmProjPathV2 baseTy
                       (.field i fTy :: rest)).isSome = true) :=
                  .inr ⟨symBoolAndLeft hSafeR, symBoolAndRight hSafeR⟩
                let ⟨hSt, _, hNoIdx, steps, hSpan⟩ :=
                  immNonDerefPlace_span (m := memState) hWf0 hConc0 hTy hSl hImm
                    hProjSpec
                exact ⟨.inl (operandDerefBaseSpanV2_static bodyLocals ls0
                    memState src (.field i fTy :: rest) hSt).1,
                  fun ws _ => (hNoIdx ws).1, .inr (.inl ⟨src, steps, hNe, hSpan⟩)⟩
              | constantIndex off minLen fromEnd =>
                have hProjSpec :
                    (ProjectionElem.constantIndex off minLen fromEnd :: rest) = [] ∨
                    ((ProjectionElem.constantIndex off minLen fromEnd :: rest).all
                      isStaticFieldOrIndexProj = true ∧
                     (normalizeImmProjPathV2 baseTy
                       (.constantIndex off minLen fromEnd :: rest)).isSome = true) :=
                  .inr ⟨symBoolAndLeft hSafeR, symBoolAndRight hSafeR⟩
                let ⟨hSt, _, hNoIdx, steps, hSpan⟩ :=
                  immNonDerefPlace_span (m := memState) hWf0 hConc0 hTy hSl hImm
                    hProjSpec
                exact ⟨.inl (operandDerefBaseSpanV2_static bodyLocals ls0
                    memState src (.constantIndex off minLen fromEnd :: rest) hSt).1,
                  fun ws _ => (hNoIdx ws).1, .inr (.inl ⟨src, steps, hNe, hSpan⟩)⟩
              | subslice _ _ _ | downcast _ | index _ | unsupported =>
                cases (symBoolAndLeft hSafeR)

/-! ## 3. Copy-Hazard Loops for Immediate & Memory Aggregate Destinations -/

theorem checkAggregateCopyHazardLoopV2_disjoint
    {bodyLocals : List MirTy} {args : List Val} {base : MemoryState}
    {slots0 : BinTree SymSlotV2} {ls0 : List LocalSlot} {m : SymMemV2}
    {memState : MemoryState} {dstLid : LocalId} {aggTy : MirTy}
    {isArray : Bool}
    (hMem : m.evalFrom args base = some memState)
    (hWf0 : BinChunkTree.wf slots0 = true)
    (hConc0 : concretizeLocalsV2From args base slots0 = some ls0) :
    ∀ {slotsK slotsEnd : BinTree SymSlotV2} {typedSvs : List (MirTy × SymValV2)}
      {opsObs : List SymObligationV2} (idx : Nat) (ws : List CopyPlaceSpanV2)
      (fieldTys : List MirTy) (ops : List Operand),
      (∀ id s, binTreeGet? slotsK id = some (.val s) →
        binTreeGet? slots0 id = some (.val s)) →
      symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m slotsK ops =
        some (typedSvs, slotsEnd, opsObs) →
      symObligationsHoldV2From args base opsObs →
      fieldTys.length = ops.length →
      (∀ w, w ∈ ws → ∃ steps, w = .immPath dstLid steps) →
      ops.all (symAggOperandSafeForLocal (binTreeOfList bodyLocals) slots0
        dstLid) = true →
      checkAggregateCopyHazardLoopV2 bodyLocals ls0 memState (.immPath dstLid [])
        aggTy isArray idx ws fieldTys ops = .ok ()
  | _, _, _, _, _, _, [], [], _, _, _, _, _, _ => rfl
  | _, _, _, _, _, _, _ :: _, [], _, _, _, hLen, _, _ => by cases hLen
  | _, _, _, _, _, _, [], _ :: _, _, _, _, hLen, _, _ => by cases hLen
  | slotsK, slotsEnd, typedSvs, opsObs, idx, ws, fty :: restTys, op :: restOps,
      hPres, hOps, hObs, hLen, hWs, hAll => by
    unfold symEvalOperandsWithTreesV2 at hOps
    cases hOp1 : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slotsK m
        op with
    | none => rw [hOp1] at hOps; cases hOps
    | some r1 =>
      let (opTy, opSv, slotsMid, obs1) := r1
      rw [hOp1] at hOps; dsimp only at hOps
      cases hOpsRest : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
          slotsMid restOps with
      | none => rw [hOpsRest] at hOps; cases hOps
      | some r2 =>
        let (moreSvs, sEnd, obs2) := r2
        rw [hOpsRest] at hOps; cases hOps
        let ⟨hObs1, hObs2⟩ := symObligationsHoldV2_appendObs.mp hObs
        have hPresMid : ∀ id s, binTreeGet? slotsMid id = some (.val s) →
            binTreeGet? slots0 id = some (.val s) :=
          fun id s hG => hPres id s (slotValPreserved_of_operand hOp1 id s hG)
        have hHead : symAggOperandSafeForLocal (binTreeOfList bodyLocals) slots0
            dstLid op = true := symBoolAndLeft hAll
        have hTail : restOps.all (symAggOperandSafeForLocal
            (binTreeOfList bodyLocals) slots0 dstLid) = true :=
          symBoolAndRight hAll
        let ⟨hPtrOk, hIdxOk, hSpan⟩ := operandSafeForLocal_props hMem hWf0 hConc0
          hPres hOp1 hObs1 hHead
        have hLen' : restTys.length = restOps.length := Nat.succ.inj hLen
        have hWsNext : ∀ (s : List ImmProjStepV2) (w : CopyPlaceSpanV2),
            w ∈ CopyPlaceSpanV2.immPath dstLid s :: ws →
            ∃ steps, w = .immPath dstLid steps := by
          intro s w hw
          cases hw with
          | head _ => exact ⟨s, rfl⟩
          | tail _ ht => exact hWs w ht
        have hStepIdx := hIdxOk ws hWs
        cases hSpan with
        | inl hConst =>
          let ⟨c, hOpEq, _⟩ := hConst
          subst hOpEq
          dsimp only [checkAggregateCopyHazardLoopV2, operandCopySpanV2,
            operandDerefBaseSpanV2, operandIndexClobberedByV2,
            destAggregateSubSpanV2]
          exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf0 hConc0
            (idx + 1) _ restTys restOps hPresMid hOpsRest hObs2 hLen'
            (hWsNext _) hTail
        | inr hNonConst =>
          cases hNonConst with
          | inl hImmLoc =>
            let ⟨src, srcSteps, hNe, hSpanEq⟩ := hImmLoc
            have hClob : ws.any (fun w =>
                copySpansOverlapV2 w (.immPath src srcSteps)) = false :=
              list_any_immPath_ne hNe hWs
            have hSelf : (copySpansOverlapV2
                (.immPath dstLid
                  ([] ++ [if isArray = true then ImmProjStepV2.index idx
                          else .field idx]))
                (.immPath src srcSteps) && isMemoryCopyReprTyV2 fty) = false := by
              rw [copySpansOverlapV2_immPath_ne hNe]; rfl
            have hUnresZero : ∀ (bUnr : Bool) (hB : bUnr = false),
                (if ws.any (fun w => copySpansOverlapV2 w (.immPath src srcSteps)) then
                    Except.error FaultKind.unsupported
                  else if bUnr && (!ws.isEmpty || isMemoryCopyReprTyV2 fty) then
                    Except.error FaultKind.unsupported
                  else if (match operandDerefBaseSpanV2 bodyLocals ls0 memState op with
                      | none => false
                      | some none => !ws.isEmpty
                      | some (some ptrSpan) =>
                        ws.any (fun w => copySpansOverlapV2 w ptrSpan)) then
                    Except.error FaultKind.unsupported
                  else if operandIndexClobberedByV2 bodyLocals ls0 memState ws op then
                    Except.error FaultKind.unsupported
                  else
                    match destAggregateSubSpanV2 (.immPath dstLid []) aggTy fty
                        isArray idx with
                    | none => Except.error FaultKind.unsupported
                    | some subSpan =>
                      if copySpansOverlapV2 subSpan (.immPath src srcSteps) &&
                          isMemoryCopyReprTyV2 fty then
                        Except.error FaultKind.undefined
                      else
                        checkAggregateCopyHazardLoopV2 bodyLocals ls0 memState
                          (.immPath dstLid []) aggTy isArray (idx + 1)
                          (subSpan :: ws) restTys restOps) = Except.ok () := by
              intro bUnr hB
              subst hB
              rw [hStepIdx]
              cases hPtrOk with
              | inl hPtrNone =>
                rw [hPtrNone]; dsimp only [destAggregateSubSpanV2]
                rw [ite_bool_false hClob, ite_bool_false rfl, ite_bool_false hSelf]
                exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf0 hConc0
                  (idx + 1) _ restTys restOps hPresMid hOpsRest hObs2 hLen'
                  (hWsNext _) hTail
              | inr hPtrP =>
                let ⟨ptrSpan, hPtrSome, hPtrOverlap⟩ := hPtrP
                rw [hPtrSome]; dsimp only [destAggregateSubSpanV2]
                rw [ite_bool_false hClob, ite_bool_false rfl,
                  ite_bool_false (hPtrOverlap ws hWs), ite_bool_false hSelf]
                exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf0 hConc0
                  (idx + 1) _ restTys restOps hPresMid hOpsRest hObs2 hLen'
                  (hWsNext _) hTail
            dsimp only [checkAggregateCopyHazardLoopV2]
            rw [hSpanEq]
            cases op with
            | constant _ => cases hSpanEq
            | copy _ => exact hUnresZero false rfl
            | move _ => exact hUnresZero false rfl
          | inr hMemRng =>
            let ⟨aid, off, sz, hSpanEq⟩ := hMemRng
            have hClob : ws.any (fun w =>
                copySpansOverlapV2 w (.memRange aid off sz)) = false :=
              list_any_immPath_memRange hWs
            have hSelf : (copySpansOverlapV2
                (.immPath dstLid
                  ([] ++ [if isArray = true then ImmProjStepV2.index idx
                          else .field idx]))
                (.memRange aid off sz) && isMemoryCopyReprTyV2 fty) = false := rfl
            have hUnresZero : ∀ (bUnr : Bool) (hB : bUnr = false),
                (if ws.any (fun w => copySpansOverlapV2 w (.memRange aid off sz)) then
                    Except.error FaultKind.unsupported
                  else if bUnr && (!ws.isEmpty || isMemoryCopyReprTyV2 fty) then
                    Except.error FaultKind.unsupported
                  else if (match operandDerefBaseSpanV2 bodyLocals ls0 memState op with
                      | none => false
                      | some none => !ws.isEmpty
                      | some (some ptrSpan) =>
                        ws.any (fun w => copySpansOverlapV2 w ptrSpan)) then
                    Except.error FaultKind.unsupported
                  else if operandIndexClobberedByV2 bodyLocals ls0 memState ws op then
                    Except.error FaultKind.unsupported
                  else
                    match destAggregateSubSpanV2 (.immPath dstLid []) aggTy fty
                        isArray idx with
                    | none => Except.error FaultKind.unsupported
                    | some subSpan =>
                      if copySpansOverlapV2 subSpan (.memRange aid off sz) &&
                          isMemoryCopyReprTyV2 fty then
                        Except.error FaultKind.undefined
                      else
                        checkAggregateCopyHazardLoopV2 bodyLocals ls0 memState
                          (.immPath dstLid []) aggTy isArray (idx + 1)
                          (subSpan :: ws) restTys restOps) = Except.ok () := by
              intro bUnr hB
              subst hB
              rw [hStepIdx]
              cases hPtrOk with
              | inl hPtrNone =>
                rw [hPtrNone]; dsimp only [destAggregateSubSpanV2]
                rw [ite_bool_false hClob, ite_bool_false rfl, ite_bool_false hSelf]
                exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf0 hConc0
                  (idx + 1) _ restTys restOps hPresMid hOpsRest hObs2 hLen'
                  (hWsNext _) hTail
              | inr hPtrP =>
                let ⟨ptrSpan, hPtrSome, hPtrOverlap⟩ := hPtrP
                rw [hPtrSome]; dsimp only [destAggregateSubSpanV2]
                rw [ite_bool_false hClob, ite_bool_false rfl,
                  ite_bool_false (hPtrOverlap ws hWs), ite_bool_false hSelf]
                exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf0 hConc0
                  (idx + 1) _ restTys restOps hPresMid hOpsRest hObs2 hLen'
                  (hWsNext _) hTail
            dsimp only [checkAggregateCopyHazardLoopV2]
            rw [hSpanEq]
            cases op with
            | constant _ => cases hSpanEq
            | copy _ => exact hUnresZero false rfl
            | move _ => exact hUnresZero false rfl

theorem checkAggregateCopyHazardLoopV2_of_constOrImm_memRange
    {bodyLocals : List MirTy} {args : List Val} {base : MemoryState}
    {slots : BinTree SymSlotV2} {ls : List LocalSlot} {m : MemoryState}
    {baseAid baseOff baseSz : Nat} {aggTy : MirTy} {isArray : Bool}
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls) :
    ∀ (idx : Nat) (ws : List CopyPlaceSpanV2) (fieldTys : List MirTy)
      (ops : List Operand),
      fieldTys.length = ops.length →
      (∀ w, w ∈ ws → ∃ a o s, w = .memRange a o s) →
      ops.all (symOperandIsConstOrImm (binTreeOfList bodyLocals) slots) = true →
      checkAggregateCopyHazardLoopV2 bodyLocals ls m
        (.memRange baseAid baseOff baseSz) aggTy isArray idx ws fieldTys ops =
          .ok ()
  | _, _, [], [], _, _, _ => rfl
  | _, _, _ :: _, [], hLen, _, _ => by cases hLen
  | _, _, [], _ :: _, hLen, _, _ => by cases hLen
  | idx, ws, fty :: restTys, op :: restOps, hLen, hWs, hAll => by
    have hHead : symOperandIsConstOrImm (binTreeOfList bodyLocals) slots op =
        true := symBoolAndLeft hAll
    have hTail : restOps.all (symOperandIsConstOrImm (binTreeOfList bodyLocals)
        slots) = true := symBoolAndRight hAll
    have hConstImm := operandIsConstOrImm_span (m := m) hWf hConc hHead
    let ⟨hNoDeref, hNoIdx, hSpan⟩ := hConstImm
    have hLen' : restTys.length = restOps.length := Nat.succ.inj hLen
    have hWsSub : ∀ subAid subOff subSz (w : CopyPlaceSpanV2),
        w ∈ CopyPlaceSpanV2.memRange subAid subOff subSz :: ws →
        ∃ a o s, w = .memRange a o s := by
      intro subAid subOff subSz w hw
      cases hw with
      | head _ => exact ⟨subAid, subOff, subSz, rfl⟩
      | tail _ ht => exact hWs w ht
    have hNextMemRange : ∀ (w : CopyPlaceSpanV2),
        (destAggregateSubSpanV2 (.memRange baseAid baseOff baseSz) aggTy fty
          isArray idx = some w ∨
         w = .memRange baseAid baseOff baseSz) →
        ∃ a o s, w = .memRange a o s := by
      intro w hw
      cases hw with
      | inr hEq => exact ⟨baseAid, baseOff, baseSz, hEq⟩
      | inl hSub =>
        cases isArray with
        | true =>
          dsimp only [destAggregateSubSpanV2] at hSub
          cases hEL : layoutOfTyV2 fty with
          | none => rw [hEL] at hSub; cases hSub
          | some lay =>
            rw [hEL] at hSub; cases hSub
            exact ⟨baseAid, baseOff + idx * lay.size, lay.size, rfl⟩
        | false =>
          dsimp only [destAggregateSubSpanV2] at hSub
          cases aggTy with
          | tuple fs =>
            cases fs with
            | nil => cases hSub
            | cons t0 r0 =>
              cases t0 <;> first
                | cases hSub
                | cases r0 with
                  | nil => cases hSub
                  | cons t1 r1 =>
                    cases t1 <;> first
                      | cases hSub
                      | cases r1 with
                        | cons _ _ => cases hSub
                        | nil =>
                          dsimp only at hSub
                          cases hZ0 : Nat.beq idx 0 with
                          | true => rw [hZ0] at hSub; cases hSub; exact ⟨_, _, _, rfl⟩
                          | false =>
                            rw [hZ0] at hSub
                            cases hZ1 : Nat.beq idx 1 with
                            | true => rw [hZ1] at hSub; cases hSub; exact ⟨_, _, _, rfl⟩
                            | false => rw [hZ1] at hSub; cases hSub
          | bool | int _ _ | unit | never | char | str | ordering | enum _
          | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
          | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
          | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hSub
    cases hSpan with
    | inl hConst =>
      let ⟨c, hOpEq, _⟩ := hConst
      subst hOpEq
      dsimp only [checkAggregateCopyHazardLoopV2, operandCopySpanV2,
        operandDerefBaseSpanV2, operandIndexClobberedByV2]
      cases hSub : destAggregateSubSpanV2 (.memRange baseAid baseOff baseSz) aggTy
          fty isArray idx with
      | none =>
        dsimp only
        exact checkAggregateCopyHazardLoopV2_of_constOrImm_memRange hWf hConc
          (idx + 1) _ restTys restOps hLen'
          (fun w hw => by
            cases hw with
            | head _ => exact ⟨baseAid, baseOff, baseSz, rfl⟩
            | tail _ ht => exact hWs w ht)
          hTail
      | some sub =>
        let ⟨a, o, s, hSubEq⟩ := hNextMemRange sub (.inl hSub)
        subst hSubEq
        dsimp only
        exact checkAggregateCopyHazardLoopV2_of_constOrImm_memRange hWf hConc
          (idx + 1) _ restTys restOps hLen' (hWsSub a o s) hTail
    | inr hImm =>
      let ⟨src, srcSteps, hSpanEq⟩ := hImm
      have hClob : ws.any (fun w =>
          copySpansOverlapV2 w (.immPath src srcSteps)) = false :=
        list_any_memRange_immPath hWs
      -- Split on `op` so `unresolved` closes by `rfl` without capture.
      have hTailImm :
          (match destAggregateSubSpanV2 (.memRange baseAid baseOff baseSz) aggTy
              fty isArray idx with
           | none =>
             let wholeOverlap :=
               copySpansOverlapV2 (.memRange baseAid baseOff baseSz)
                 (.immPath src srcSteps)
             if wholeOverlap then Except.error FaultKind.unsupported
             else
               checkAggregateCopyHazardLoopV2 bodyLocals ls m
                 (.memRange baseAid baseOff baseSz) aggTy isArray (idx + 1)
                 (.memRange baseAid baseOff baseSz :: ws) restTys restOps
           | some subSpan =>
             let selfOverlap :=
               copySpansOverlapV2 subSpan (.immPath src srcSteps)
             if selfOverlap && isMemoryCopyReprTyV2 fty then Except.error FaultKind.undefined
             else
               checkAggregateCopyHazardLoopV2 bodyLocals ls m
                 (.memRange baseAid baseOff baseSz) aggTy isArray (idx + 1)
                 (subSpan :: ws) restTys restOps) = Except.ok () := by
        cases hSub : destAggregateSubSpanV2 (.memRange baseAid baseOff baseSz) aggTy
            fty isArray idx with
        | none =>
          dsimp only
          rw [ite_bool_false (show copySpansOverlapV2
            (.memRange baseAid baseOff baseSz) (.immPath src srcSteps) = false from rfl)]
          exact checkAggregateCopyHazardLoopV2_of_constOrImm_memRange hWf hConc
            (idx + 1) _ restTys restOps hLen'
            (fun w hw => by
              cases hw with
              | head _ => exact ⟨baseAid, baseOff, baseSz, rfl⟩
              | tail _ ht => exact hWs w ht)
            hTail
        | some sub =>
          let ⟨a, o, s, hSubEq⟩ := hNextMemRange sub (.inl hSub)
          subst hSubEq
          dsimp only
          rw [ite_bool_false (show (copySpansOverlapV2 (.memRange a o s)
            (.immPath src srcSteps) && isMemoryCopyReprTyV2 fty) = false from rfl)]
          exact checkAggregateCopyHazardLoopV2_of_constOrImm_memRange hWf hConc
            (idx + 1) _ restTys restOps hLen' (hWsSub a o s) hTail
      cases hOpEq : op with
      | constant _ => rw [hOpEq] at hSpanEq; cases hSpanEq
      | copy p =>
        rw [hOpEq] at hSpanEq hNoDeref
        have hNoIdxP := hNoIdx ws; rw [hOpEq] at hNoIdxP
        dsimp only [checkAggregateCopyHazardLoopV2]
        rw [hSpanEq, hNoDeref, hNoIdxP]
        dsimp only
        rw [ite_bool_false hClob, ite_bool_false rfl]
        exact hTailImm
      | move p =>
        rw [hOpEq] at hSpanEq hNoDeref
        have hNoIdxP := hNoIdx ws; rw [hOpEq] at hNoIdxP
        dsimp only [checkAggregateCopyHazardLoopV2]
        rw [hSpanEq, hNoDeref, hNoIdxP]
        dsimp only
        rw [ite_bool_false hClob, ite_bool_false rfl]
        exact hTailImm

end Anneal.MirSymExec.V2

end
