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
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws

public section

/-!
# Profile v2 Symbolic Memory, Values, Frames & Trees (`Anneal.MirSymExec.V2.Values`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `{propext}`-only) core data
definitions, evaluation semantics, caller-scope return safety lemmas, and tree
predicate `SymTreeHoldsV2` for `Anneal.MirSymExec.V2`:

1. **Caller-Scope Entry & Return Safety:**
   `refsStayInCallerMem_of_callerScope_refsValid` and
   `refsStayInCallerMem_of_entry_refsValid` establish return safety across both
   `entryMemoryWithCaller cm` and any memory reachable via `SymMemV2.store`.
2. **Mutual `SymMemV2` & `SymValV2`:** Symbolic memory terms (`.entry`,
   `.store mem ptr ty val`) paired with pure symbolic value terms (including
   `.structVal`, `.ptrAdd`, `.load`, `.ptrToPtr`, `.sliceLen`,
   `.sliceConstElemPtr`, `.sliceDynElemPtr`, and `.discriminant`).
3. **`BinTree` Symbolic Frames & Multi-Branch Trees (`SymFrameV2`,
   `SymTreeV2`):** `O(log N)` balanced local frames plus `.splitInt`
   multi-branch switch DAG nodes and `(frame, mem)` modular cutpoints.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.SccSharding

/-! ## 1. Universal Profile v2 Entry & Return-Safety Lemmas -/

private theorem ite_err_eq_ok {α : Type} {c : Bool} {k : FaultKind}
    {t : Except FaultKind α} {v : α}
    (h : (if c then .error k else t) = .ok v) :
    c = false ∧ t = .ok v := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem bool_and_eq_true_left {a b : Bool} (h : (a && b) = true) :
    a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_eq_true_right {a b : Bool} (h : (a && b) = true) :
    b = true := by
  cases a with
  | true => exact h
  | false => cases h

private theorem list_all_append {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), (xs ++ ys).all p = (xs.all p && ys.all p)
  | [], _ => rfl
  | _ :: xs, ys => by
    change (p _ && (xs ++ ys).all p) = ((p _ && xs.all p) && ys.all p)
    rw [list_all_append p xs ys, Bool.and_assoc]

private noncomputable def isIntMirTy : MirTy → Bool
  | .int _ _ => true
  | .bool | .unit | .never | .char | .str | .ordering | .enum _
  | .rawPtr _ _ | .ref _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _
  | .unsupported => false

private noncomputable def isStrTy : MirTy → Bool
  | .str => true
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .rawPtr _ _ | .ref _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _
  | .unsupported => false

private noncomputable def isSharedIntRef : MirTy → Bool
  | .ref .shared pt => isIntMirTy pt
  | .ref .mut _
  | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
  | .enum _ | .rawPtr _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _
  | .unsupported => false

private noncomputable def isSharedStrRef : MirTy → Bool
  | .ref .shared pt => isStrTy pt
  | .ref .mut _
  | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
  | .enum _ | .rawPtr _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _
  | .unsupported => false

private noncomputable def isRefOrStrTy : MirTy → Bool
  | .ref _ _ => true
  | .str => true
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .rawPtr _ _ | .slice _ | .rangeTo _ | .rangeFrom _ | .range _
  | .option _ | .tuple _ | .array _ _ | .vec _ | .box _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => false

private noncomputable def isSliceTy : MirTy → Bool
  | .slice _ => true
  | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
  | .enum _ | .rawPtr _ _ | .ref _ _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _
  | .unsupported => false

private noncomputable def isPtrOrSliceVal : Val → Bool
  | .ptr _ => true
  | .slicePtr _ _ => true
  | .scalar _ | .bool _ | .char _ | .ordering _ | .unit | .enumVal _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .tuple _
  | .array _ | .vec _ _ _ | .boxPtr _ _ | .bytes _ | .adtVal _ _
  | .dynPtr _ _ | .dynMeta _ => false

private noncomputable def isDynPtrVal : Val → Bool
  | .dynPtr _ _ => true
  | .ptr _ | .slicePtr _ _ | .scalar _ | .bool _ | .char _ | .ordering _
  | .unit | .enumVal _ _ | .rangeTo _ | .rangeFrom _ | .range _ _
  | .optionVal _ | .tuple _ | .array _ | .vec _ _ _ | .boxPtr _ _ | .bytes _
  | .adtVal _ _ | .dynMeta _ => false

private noncomputable def isDynTraitTy : MirTy → Bool
  | .dynTrait _ => true
  | .bool | .int _ _ | .nonZero _ _ | .float _ | .unit | .never | .char
  | .ordering | .enum _ | .ref _ _ | .rawPtr _ _ | .slice _ | .str
  | .array _ _ | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _
  | .option _
  | .tuple _
  | .struct_ _ _
  | .recAdt _ _
  | .recSelf _
  | .adtEnum _ _
  | .dynMetadata _
  | .unsupported
  | .simd _ _ _ | .fmtFormatter
  | .union_ _ _
  | .fnDef _
  | .fnPtr _
  | .unsafeCell _
  | .atomic _ => false

private noncomputable def isDirectCellOrAtomic : MirTy → Bool
  | .unsafeCell _ | .atomic _ => true
  | .bool | .int _ _ | .nonZero _ _ | .float _ | .unit | .never | .char
  | .ordering | .enum _ | .ref _ _ | .rawPtr _ _ | .slice _ | .str
  | .array _ _ | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _
  | .option _ | .tuple _ | .struct_ _ _ | .recAdt _ _ | .recSelf _
  | .adtEnum _ _ | .dynTrait _ | .dynMetadata _ | .unsupported
  | .simd _ _ _ | .fmtFormatter | .union_ _ _ | .fnDef _ | .fnPtr _ => false

private theorem bool_false_ne_true : false ≠ true := Bool.noConfusion

private theorem eq_dynPtr_of_isDynPtrVal {v : Val} :
    isDynPtrVal v = true → ∃ p vt, v = .dynPtr p vt := by
  cases v with
  | dynPtr p vt => intro _; exact ⟨p, vt, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_dynTrait_of_isDynTraitTy {t : MirTy} :
    isDynTraitTy t = true → ∃ tid, t = .dynTrait tid := by
  cases t with
  | dynTrait tid => intro _; exact ⟨tid, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_ptr_or_slicePtr_of_isPtrOrSliceVal {v : Val} :
    isPtrOrSliceVal v = true →
    (∃ p, v = .ptr p) ∨ (∃ p len, v = .slicePtr p len) := by
  cases v with
  | ptr p => intro _; exact Or.inl ⟨p, rfl⟩
  | slicePtr p len => intro _; exact Or.inr ⟨p, len, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_slice_of_isSliceTy {t : MirTy} :
    isSliceTy t = true → ∃ elem, t = .slice elem := by
  cases t with
  | slice elem => intro _; exact ⟨elem, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_int_of_isIntMirTy {t : MirTy} :
    isIntMirTy t = true → ∃ w s, t = .int w s := by
  cases t with
  | int w s => intro _; exact ⟨w, s, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_ref_or_str_of_isRefOrStrTy {t : MirTy} :
    isRefOrStrTy t = true → t = .str ∨ ∃ rm rpt, t = .ref rm rpt := by
  cases t with
  | str => intro _; exact Or.inl rfl
  | ref rm rpt => intro _; exact Or.inr ⟨rm, rpt, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_shared_int_ref_of_isSharedIntRef {rm : Mutability}
    {rpt : MirTy} :
    isSharedIntRef (.ref rm rpt) = true →
    rm = .shared ∧ ∃ w s, rpt = .int w s := by
  cases rm with
  | «mut» => exact Function.comp False.elim bool_false_ne_true
  | shared =>
    cases rpt with
    | int w s => intro _; exact ⟨rfl, w, s, rfl⟩
    | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_str_of_isStrTy {t : MirTy} :
    isStrTy t = true → t = .str := by
  cases t with
  | str => intro _; rfl
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_shared_str_ref_of_isSharedStrRef {rm : Mutability}
    {rpt : MirTy} :
    isSharedStrRef (.ref rm rpt) = true →
    rm = .shared ∧ rpt = .str := by
  cases rm with
  | «mut» => exact Function.comp False.elim bool_false_ne_true
  | shared =>
    cases rpt with
    | str => intro _; exact ⟨rfl, rfl⟩
    | _ => exact Function.comp False.elim bool_false_ne_true

private noncomputable def sliceNonIntBody (m : MemoryState) (isMut : Bool)
    (elem : MirTy) (lay : LayoutData) (p : PtrVal) (len : UInt64) :
    Except FaultKind Unit :=
  if Nat.blt 0 len.toNat && !isInhabitedV2Ty elem then
    .error .undefined
  else
    match sliceRefRawCheck m isMut lay.size lay.alignLog2 p len with
    | .error k => .error k
    | .ok optAlloc =>
      if Nat.beq len.toNat 0 || Nat.beq lay.size 0 then .ok ()
      else match optAlloc with
        | none => .error .undefined
        | some a =>
          if tyContainsUnsafeCellOrAtomic elem then
            if isDirectCellOrAtomic elem then .ok ()
            else
              refChunksValidWith
                (refPointeeBytesValidV2 m isMut [a.allocId] elem)
                lay.size len.toNat
                ((a.bytes.drop p.offsetBytes.toNat).take
                  (len.toNat * lay.size))
          else
            match validateSliceElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
                len.toNat with
            | .error k => .error k
            | .ok () =>
              if !tyHasHeapHandleV2 elem then .ok ()
              else match decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
                  len.toNat with
                | .error k => .error k
                | .ok vs =>
                  match recAllValsV2
                      (fun vis v => recOwnedValidAtV2 m isMut
                        (m.allocations.length + 2) vis elem v)
                      [a.allocId] vs with
                  | .ok _ => .ok ()
                  | .error k => .error k

private noncomputable def refPtrBody (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (p : PtrVal) : Except FaultKind Unit :=
  if !isSupportedV2PointeeTy pointee && !isOwnedDataTyV2 pointee then
    if isSharedRefStructOrEnumTy pointee && Mutability.beq reqMut .shared then
      sharedRefValValidInMem m (m.allocations.length + 4) (.ref .shared pointee) (.ptr p)
    else
      .error .unsupported
  else
    match layoutOfTyV2 pointee with
    | none => .error .unsupported
    | some lay =>
      match p.allocId with
      | none =>
        if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size then
          .error .undefined
        else if !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then
          .error .undefined
        else if tyContainsUnsafeCellOrAtomic pointee then
          refPointeeBytesValidV2 m (Mutability.beq reqMut .mut) [] pointee []
        else match decodeValV2 profileV2TargetEndian pointee [] with
          | .ok (some decVal) =>
            ownedValidInMem m (Mutability.beq reqMut .mut) pointee decVal
          | .ok none => .error .undefined
          | .error k => .error k
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
              !isAligned a p.offsetBytes.toNat lay.alignLog2 then
            .error .undefined
          else if Mutability.beq reqMut .mut && Nat.blt 0 lay.size &&
              !Mutability.beq a.mutability .mut then
            .error .undefined
          else
            let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take lay.size
            if tyContainsUnsafeCellOrAtomic pointee then
              refPointeeBytesValidV2 m (Mutability.beq reqMut .mut) [aid]
                pointee sliceBytes
            else
              match decodeValV2 profileV2TargetEndian pointee sliceBytes with
              | .ok (some decVal) =>
                recOwnedValidFromV2 m (Mutability.beq reqMut .mut) [aid] pointee decVal
              | .ok none => .error .undefined
              | .error k => .error k

private noncomputable def refNestedRefBody (m : MemoryState)
    (reqMut innerMut : Mutability) (innerPt : MirTy) (p : PtrVal) :
    Except FaultKind Unit :=
  if !Mutability.beq reqMut .shared || !isNestedRefInnerPointeeV2 innerPt then
    .error .unsupported
  else
    match p.allocId with
    | none => .error .undefined
    | some aid =>
      match findAllocation aid m.allocations with
      | none => .error .undefined
      | some a =>
        if !a.live || !isInBounds a p.offsetBytes.toNat 8 ||
            !isAligned a p.offsetBytes.toNat 3 then
          .error .undefined
        else
          let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take 8
          match decodeValV2 profileV2TargetEndian (.ref innerMut innerPt)
              sliceBytes with
          | .ok (some (.ptr innerP)) =>
            ptrValidInMemFromV2 m (Mutability.beq innerMut .mut) [aid] innerPt innerP
          | .ok (some (.scalar _)) | .ok (some (.bool _)) | .ok (some (.char _))
          | .ok (some (.ordering _)) | .ok (some .unit) | .ok (some (.enumVal _ _))
          | .ok (some (.slicePtr _ _)) | .ok (some (.rangeTo _))
          | .ok (some (.rangeFrom _)) | .ok (some (.range _ _))
          | .ok (some (.optionVal _)) | .ok (some (.tuple _))
          | .ok (some (.array _)) | .ok (some (.vec _ _ _))
          | .ok (some (.boxPtr _ _)) | .ok (some (.bytes _))
          | .ok (some (.adtVal _ _)) | .ok (some (.dynPtr _ _))
          | .ok (some (.dynMeta _)) => .error .unsupported
          | .ok none => .error .undefined
          | .error k => .error k

private theorem refValidInMem_slice_int_eq (m : MemoryState)
    (reqMut : Mutability) (w : IntWidth) (s : Bool) (p : PtrVal)
    (len : UInt64) :
    refValidInMem m reqMut (.slice (.int w s)) (.slicePtr p len) =
      if !isSizedNoRefV2Ty (.int w s) && !isOwnedDataTyV2 (.int w s) then
        .error .unsupported
      else match layoutOfTyV2 (.int w s) with
        | none => .error .unsupported
        | some lay =>
          match sliceFromRawPartsCheck m (Mutability.beq reqMut .mut) lay.size
              lay.alignLog2 p len with
          | .error k => .error k
          | .ok _ => .ok () := rfl

private theorem refValidInMem_slice_nonint_eq (m : MemoryState)
    (reqMut : Mutability) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (hNotInt : isIntMirTy elem = false) :
    refValidInMem m reqMut (.slice elem) (.slicePtr p len) =
      if !isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem then
        if isSharedRefStructOrEnumTy elem && Mutability.beq reqMut .shared then
          sharedRefValValidInMem m (m.allocations.length + 4) (.ref .shared (.slice elem)) (.slicePtr p len)
        else
          .error .unsupported
      else match layoutOfTyV2 elem with
        | none => .error .unsupported
        | some lay =>
          sliceNonIntBody m (Mutability.beq reqMut .mut) elem lay p len := by
  cases elem with
  | int _ _ => cases hNotInt
  | _ => rfl

private theorem refValidInMem_other_val_err (m : MemoryState)
    (reqMut : Mutability) (pointee : MirTy) (v : Val)
    (hNot : isPtrOrSliceVal v = false)
    (hNotDyn : isDynPtrVal v = false) :
    refValidInMem m reqMut pointee v = .error .unsupported := by
  cases v with
  | ptr _ => cases hNot
  | slicePtr _ _ => cases hNot
  | dynPtr _ _ => cases hNotDyn
  | _ =>
    cases pointee with
    | ref rm rpt => cases rm <;> (cases rpt <;> rfl)
    | _ => rfl

private theorem refValidInMem_dynPtr_nonDyn_err (m : MemoryState)
    (reqMut : Mutability) (pointee : MirTy) (p : PtrVal) (vt : Nat)
    (hNotDyn : isDynTraitTy pointee = false) :
    refValidInMem m reqMut pointee (.dynPtr p vt) = .error .unsupported := by
  cases pointee with
  | dynTrait _ => cases hNotDyn
  | ref rm rpt => cases rm <;> (cases rpt <;> rfl)
  | _ => rfl

private theorem eq_fmtFormatter_of_beq {t : MirTy} :
    MirTy.beq t .fmtFormatter = true → t = .fmtFormatter := by
  cases t with
  | fmtFormatter => intro _; rfl
  | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _
  | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _ | union_ _ _ | recAdt _ _
  | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | unsupported =>
    exact Function.comp False.elim bool_false_ne_true

private theorem refValidInMem_ptr_eq (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (p : PtrVal) (hNotRS : isRefOrStrTy pointee = false)
    (hNotFmt : MirTy.beq pointee .fmtFormatter = false) :
    refValidInMem m reqMut pointee (.ptr p) =
      refPtrBody m reqMut pointee p := by
  cases pointee with
  | ref _ _ => cases hNotRS
  | str => cases hNotRS
  | fmtFormatter => cases hNotFmt
  | _ => rfl

private theorem refValidInMem_nestedRef_eq (m : MemoryState)
    (reqMut innerMut : Mutability) (innerPt : MirTy) (p : PtrVal)
    (hNotSR : isSharedIntRef (.ref innerMut innerPt) = false)
    (hNotStr : isStrTy innerPt = false)
    (hNotSl : isSliceTy innerPt = false) :
    refValidInMem m reqMut (.ref innerMut innerPt) (.ptr p) =
      refNestedRefBody m reqMut innerMut innerPt p := by
  cases h1 : (!Mutability.beq reqMut .shared || !isNestedRefInnerPointeeV2 innerPt) with
  | true =>
    cases innerMut with
    | «mut» =>
      cases innerPt with
      | str => cases hNotStr
      | slice _ => cases hNotSl
      | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1]; rfl
    | shared =>
      cases innerPt with
      | int _ _ => cases hNotSR
      | str => cases hNotStr
      | slice _ => cases hNotSl
      | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1]; rfl
  | false =>
    cases p with | mk pAid pOff pW =>
    cases pAid with
    | none =>
      cases innerMut with
      | «mut» =>
        cases innerPt with
        | str => cases hNotStr
        | slice _ => cases hNotSl
        | _ => rfl
      | shared =>
        cases innerPt with
        | int _ _ => cases hNotSR
        | str => cases hNotStr
        | slice _ => cases hNotSl
        | _ => rfl
    | some aid =>
      cases hF : findAllocation aid m.allocations with
      | none =>
        cases innerMut with
        | «mut» =>
          cases innerPt with
          | str => cases hNotStr
          | slice _ => cases hNotSl
          | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]
        | shared =>
          cases innerPt with
          | int _ _ => cases hNotSR
          | str => cases hNotStr
          | slice _ => cases hNotSl
          | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]
      | some a =>
        cases hB : (!a.live || !isInBounds a pOff.toNat 8 || !isAligned a pOff.toNat 3) with
        | true =>
          cases innerMut with
          | «mut» =>
            cases innerPt with
            | str => cases hNotStr
            | slice _ => cases hNotSl
            | _ =>
              unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB]; rfl
          | shared =>
            cases innerPt with
            | int _ _ => cases hNotSR
            | str => cases hNotStr
            | slice _ => cases hNotSl
            | _ =>
              unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB]; rfl
        | false =>
          cases hDec : decodeValV2 profileV2TargetEndian (.ref innerMut innerPt)
              ((a.bytes.drop pOff.toNat).take 8) with
          | error k =>
            cases innerMut with
            | «mut» =>
              cases innerPt with
              | str => cases hNotStr
              | slice _ => cases hNotSl
              | _ =>
                unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
            | shared =>
              cases innerPt with
              | int _ _ => cases hNotSR
              | str => cases hNotStr
              | slice _ => cases hNotSl
              | _ =>
                unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
          | ok opt =>
            cases opt with
            | none =>
              cases innerMut with
              | «mut» =>
                cases innerPt with
                | str => cases hNotStr
                | slice _ => cases hNotSl
                | _ =>
                  unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
              | shared =>
                cases innerPt with
                | int _ _ => cases hNotSR
                | str => cases hNotStr
                | slice _ => cases hNotSl
                | _ =>
                  unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
            | some dv =>
              cases innerMut with
              | «mut» =>
                cases innerPt with
                | str => cases hNotStr
                | slice _ => cases hNotSl
                | _ =>
                  unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
                  cases dv <;> rfl
              | shared =>
                cases innerPt with
                | int _ _ => cases hNotSR
                | str => cases hNotStr
                | slice _ => cases hNotSl
                | _ =>
                  unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
                  cases dv <;> rfl

private theorem refAllocIds_ref_ptr (reqMut : Mutability) (pt : MirTy)
    (p : PtrVal) :
    refAllocIds (.ref reqMut pt) (.ptr p) =
      match p.allocId with | some aid => [aid] | none => [] := by
  cases pt <;> rfl

private theorem refAllocIds_ref_slicePtr_none (allocs : List Allocation)
    (reqMut : Mutability) (pt : MirTy) (pOff : UInt64) (pW : IntWidth)
    (len : UInt64) :
    (refAllocIds (.ref reqMut pt) (.slicePtr ⟨none, pOff, pW⟩ len)).all
      (fun aid => (findAllocation aid allocs).isSome) = true := by
  cases pt <;> rfl

private theorem refAllocIds_ref_slice_or_str_some (reqMut : Mutability)
    (pt : MirTy) (aid : AllocId) (pOff : UInt64) (pW : IntWidth)
    (len : UInt64) (hOk : isSliceTy pt = true ∨ pt = .str) :
    refAllocIds (.ref reqMut pt) (.slicePtr ⟨some aid, pOff, pW⟩ len) = [aid] := by
  cases hOk with
  | inl hSl =>
    let ⟨_, heq⟩ := eq_slice_of_isSliceTy hSl
    subst heq; rfl
  | inr hStr => subst hStr; rfl

private theorem refValidInMem_nonSlice_nonStr_slicePtr_err (m : MemoryState)
    (reqMut : Mutability) (pointee : MirTy) (p : PtrVal) (len : UInt64)
    (hNotSl : isSliceTy pointee = false) (hNotStr : pointee ≠ .str) :
    refValidInMem m reqMut pointee (.slicePtr p len) = .error .unsupported := by
  cases pointee with
  | slice _ => cases hNotSl
  | str => exact False.elim (hNotStr rfl)
  | ref rm rpt => cases rm <;> (cases rpt <;> rfl)
  | _ => rfl

private theorem refsStay_of_refValid_callerScope {cm : CallerMemory}
    {mem : MemoryState} (hScope : memInCallerScope cm mem)
    (reqMut : Mutability) (pt : MirTy) (v : Val)
    (h : refsValidInMem mem (.ref reqMut pt) v = true) :
    refsStayInCallerMem cm (.ref reqMut pt) v = true := by
  have hOk : refValidInMem mem reqMut pt v = .ok () := by
    rw [Trusted.MirSemantics.refsValidInMem.eq_1] at h
    cases hR : refValidInMem mem reqMut pt v with
    | ok u => cases u; rfl
    | error _ => rw [hR] at h; cases h
  unfold refsStayInCallerMem
  cases hPS : isPtrOrSliceVal v with
  | false =>
    cases hDP : isDynPtrVal v with
    | false =>
      rw [refValidInMem_other_val_err mem reqMut pt v hPS hDP] at hOk
      cases hOk
    | true =>
      let ⟨p, vt, hV⟩ := eq_dynPtr_of_isDynPtrVal hDP
      subst hV
      cases hDT : isDynTraitTy pt with
      | false =>
        rw [refValidInMem_dynPtr_nonDyn_err mem reqMut pt p vt hDT] at hOk
        cases hOk
      | true =>
        let ⟨tid, hPt⟩ := eq_dynTrait_of_isDynTraitTy hDT
        subst hPt
        cases p with
        | mk pAid pOff pW =>
          cases pAid with
          | none => rfl
          | some aid =>
            unfold refValidInMem at hOk
            dsimp only at hOk
            cases hF : findAllocation aid mem.allocations with
            | none => rw [hF] at hOk; cases hOk
            | some _ =>
              have hFound := findAllocation_caller_isSome_of_callerScope hScope hF
              change (findAllocation aid cm.allocations).isSome && true = true
              rw [hFound]
              rfl
  | true =>
    cases eq_ptr_or_slicePtr_of_isPtrOrSliceVal hPS with
    | inl hPtr =>
      let ⟨p, hp⟩ := hPtr
      subst hp
      cases p with
      | mk pAid pOff pW =>
        cases pAid with
        | none => rw [refAllocIds_ref_ptr]; rfl
        | some aid =>
          have hFound : (findAllocation aid cm.allocations).isSome = true := by
            cases hRS : isRefOrStrTy pt with
            | false =>
              cases hFmt : MirTy.beq pt .fmtFormatter with
              | true =>
                have hPt : pt = .fmtFormatter := eq_fmtFormatter_of_beq hFmt
                subst hPt
                cases reqMut with
                | shared => unfold refValidInMem at hOk; cases hOk
                | «mut» =>
                  unfold refValidInMem at hOk
                  dsimp only at hOk
                  cases hF : findAllocation aid mem.allocations with
                  | none => rw [hF] at hOk; dsimp only at hOk; cases hOk
                  | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
              | false =>
                rw [refValidInMem_ptr_eq mem reqMut pt ⟨some aid, pOff, pW⟩ hRS hFmt] at hOk
                unfold refPtrBody at hOk
                split at hOk
                · split at hOk
                  · rename_i hSh
                    have hSh1 : isSharedRefStructOrEnumTy pt = true := (Bool.and_eq_true _ _ |>.mp hSh).1
                    cases pt with
                    | str | slice _ => cases hSh1
                    | _ =>
                      unfold sharedRefValValidInMem at hOk
                      rw [ite_bool_true hSh1] at hOk
                      cases hLay : layoutOfTyV2 _ with
                      | none => rw [hLay] at hOk; cases hOk
                      | some lay =>
                        rw [hLay] at hOk; dsimp only at hOk
                        cases hF : findAllocation aid mem.allocations with
                        | none => rw [hF] at hOk; cases hOk
                        | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
                  · cases hOk
                · cases hLay : layoutOfTyV2 pt with
                  | none => rw [hLay] at hOk; dsimp only at hOk; cases hOk
                  | some lay =>
                    rw [hLay] at hOk; dsimp only at hOk
                    cases hF : findAllocation aid mem.allocations with
                    | none => rw [hF] at hOk; dsimp only at hOk; cases hOk
                    | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
            | true =>
              cases eq_ref_or_str_of_isRefOrStrTy hRS with
              | inl hStr => subst hStr; unfold refValidInMem at hOk; cases hOk
              | inr hRef =>
                let ⟨innerMut, innerPt, hRefEq⟩ := hRef
                subst hRefEq
                cases hSR : isSharedIntRef (.ref innerMut innerPt) with
                | true =>
                  let ⟨hMutEq, w, s, hPtEq⟩ := eq_shared_int_ref_of_isSharedIntRef hSR
                  subst hMutEq; subst hPtEq
                  unfold refValidInMem at hOk
                  dsimp only at hOk
                  let ⟨_, h0⟩ := ite_err_eq_ok hOk
                  cases hF : findAllocation aid mem.allocations with
                  | none => rw [hF] at h0; dsimp only at h0; cases h0
                  | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
                | false =>
                  cases hStr : isStrTy innerPt with
                  | true =>
                    have hPtEq := eq_str_of_isStrTy hStr
                    subst hPtEq
                    cases innerMut <;> (
                      unfold refValidInMem at hOk
                      dsimp only at hOk
                      let ⟨_, h0⟩ := ite_err_eq_ok hOk
                      cases hF : findAllocation aid mem.allocations with
                      | none => rw [hF] at h0; dsimp only at h0; cases h0
                      | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF)
                  | false =>
                    cases hSl : isSliceTy innerPt with
                    | true =>
                      let ⟨elem, hPtEq⟩ := eq_slice_of_isSliceTy hSl
                      subst hPtEq
                      cases innerMut <;> (
                        unfold refValidInMem at hOk
                        dsimp only at hOk
                        let ⟨_, h0⟩ := ite_err_eq_ok hOk
                        cases hF : findAllocation aid mem.allocations with
                        | none => rw [hF] at h0; dsimp only at h0; cases h0
                        | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF)
                    | false =>
                      rw [refValidInMem_nestedRef_eq mem reqMut innerMut innerPt
                        ⟨some aid, pOff, pW⟩ hSR hStr hSl] at hOk
                      unfold refNestedRefBody at hOk
                      let ⟨_, h0⟩ := ite_err_eq_ok hOk
                      dsimp only at h0
                      cases hF : findAllocation aid mem.allocations with
                      | none => rw [hF] at h0; dsimp only at h0; cases h0
                      | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
          rw [refAllocIds_ref_ptr]
          change (findAllocation aid cm.allocations).isSome && true = true
          rw [hFound]; rfl
    | inr hSp =>
      let ⟨p, len, hsp⟩ := hSp
      subst hsp
      cases p with
      | mk pAid pOff pW =>
        cases pAid with
        | none =>
          exact refAllocIds_ref_slicePtr_none cm.allocations reqMut pt pOff pW len
        | some aid =>
          have hFind : (isSliceTy pt = true ∨ pt = .str) ∧
              (findAllocation aid cm.allocations).isSome = true := by
            cases hSl : isSliceTy pt with
            | true =>
              refine ⟨Or.inl rfl, ?_⟩
              let ⟨elem, helem⟩ := eq_slice_of_isSliceTy hSl
              subst helem
              cases hInt : isIntMirTy elem with
              | true =>
                let ⟨w, s, hws⟩ := eq_int_of_isIntMirTy hInt
                subst hws
                rw [refValidInMem_slice_int_eq mem reqMut w s
                  ⟨some aid, pOff, pW⟩ len] at hOk
                let ⟨_, h1⟩ := ite_err_eq_ok hOk
                cases hLay : layoutOfTyV2 (.int w s) with
                | none => rw [hLay] at h1; cases h1
                | some lay =>
                  rw [hLay] at h1; dsimp only at h1
                  cases hRes : sliceFromRawPartsCheck mem
                      (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                      ⟨some aid, pOff, pW⟩ len with
                  | error k => rw [hRes] at h1; cases h1
                  | ok _ =>
                    unfold sliceFromRawPartsCheck at hRes
                    cases hRaw : sliceRefRawCheck mem
                        (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                        ⟨some aid, pOff, pW⟩ len with
                    | error k => rw [hRaw] at hRes; cases hRes
                    | ok _ =>
                      unfold sliceRefRawCheck at hRaw
                      let ⟨_, h2⟩ := ite_err_eq_ok hRaw
                      dsimp only at h2
                      cases hF : findAllocation aid mem.allocations with
                      | none => rw [hF] at h2; dsimp only at h2; cases h2
                      | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
              | false =>
                rw [refValidInMem_slice_nonint_eq mem reqMut elem
                  ⟨some aid, pOff, pW⟩ len hInt] at hOk
                split at hOk
                · split at hOk
                  · unfold sharedRefValValidInMem at hOk
                    cases hLay : layoutOfTyV2 elem with
                    | none => rw [hLay] at hOk; cases hOk
                    | some lay =>
                      rw [hLay] at hOk; dsimp only at hOk
                      cases hRes : sliceRefRawCheck mem
                          false lay.size lay.alignLog2
                          ⟨some aid, pOff, pW⟩ len with
                      | error k => rw [hRes] at hOk; cases hOk
                      | ok _ =>
                        unfold sliceRefRawCheck at hRes
                        let ⟨_, h2⟩ := ite_err_eq_ok hRes
                        dsimp only at h2
                        cases hF : findAllocation aid mem.allocations with
                        | none => rw [hF] at h2; dsimp only at h2; cases h2
                        | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
                  · cases hOk
                · cases hLay : layoutOfTyV2 elem with
                  | none => rw [hLay] at hOk; cases hOk
                  | some lay =>
                    rw [hLay] at hOk; dsimp only at hOk
                    unfold sliceNonIntBody at hOk
                    let ⟨_, h1b⟩ := ite_err_eq_ok hOk
                    cases hRes : sliceRefRawCheck mem
                        (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                        ⟨some aid, pOff, pW⟩ len with
                    | error k => rw [hRes] at h1b; cases h1b
                    | ok _ =>
                      unfold sliceRefRawCheck at hRes
                      let ⟨_, h2⟩ := ite_err_eq_ok hRes
                      dsimp only at h2
                      cases hF : findAllocation aid mem.allocations with
                      | none => rw [hF] at h2; dsimp only at h2; cases h2
                      | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
            | false =>
              cases pt with
              | str =>
                refine ⟨Or.inr rfl, ?_⟩
                unfold refValidInMem at hOk
                dsimp only at hOk
                cases hRes : sliceFromRawPartsCheck mem
                    (Mutability.beq reqMut .mut) 1 0 ⟨some aid, pOff, pW⟩ len with
                | error k => rw [hRes] at hOk; cases hOk
                | ok _ =>
                  unfold sliceFromRawPartsCheck at hRes
                  cases hRaw : sliceRefRawCheck mem
                      (Mutability.beq reqMut .mut) 1 0 ⟨some aid, pOff, pW⟩ len with
                  | error k => rw [hRaw] at hRes; cases hRes
                  | ok _ =>
                    unfold sliceRefRawCheck at hRaw
                    let ⟨_, h1⟩ := ite_err_eq_ok hRaw
                    dsimp only at h1
                    cases hF : findAllocation aid mem.allocations with
                    | none => rw [hF] at h1; dsimp only at h1; cases h1
                    | some _ => exact findAllocation_caller_isSome_of_callerScope hScope hF
              | slice _ => cases hSl
              | _ =>
                rw [refValidInMem_nonSlice_nonStr_slicePtr_err mem reqMut _
                  ⟨some aid, pOff, pW⟩ len hSl (fun hc => by cases hc)] at hOk
                cases hOk
          let ⟨hOkSp, hFound⟩ := hFind
          rw [refAllocIds_ref_slice_or_str_some reqMut pt aid pOff pW len hOkSp]
          change (findAllocation aid cm.allocations).isSome && true = true
          rw [hFound]; rfl

@[expose] noncomputable def mirTyListAll (p : MirTy → Bool) : List MirTy → Bool
  | [] => true
  | t :: ts => p t && mirTyListAll p ts

/-- Fuelled structural check (`Nat` recursion, zero `MirTy.brecOn` /
`_sparseCasesOn`) returning `true` when `ty` contains no `.ref` inside any
tuple, struct, `Option`, array, or `adtEnum` variant traversed by
`refAllocIds`. -/
@[expose] noncomputable def tyHasNoRefV2Go : Nat → MirTy → Bool
  | 0, _ => false
  | fuel + 1, ty =>
    match ty with
    | .bool => true
    | .int _ _ => true
    | .unit => true
    | .never => true
    | .char => true
    | .ordering => true
    | .enum _ => true
    | .tuple ts => mirTyListAll (tyHasNoRefV2Go fuel) ts
    | .ref _ _ => false
    | .rawPtr _ _ => true
    | .slice _ => true
    | .str => true
    | .array elem _ => tyHasNoRefV2Go fuel elem
    | .vec _ => true
    | .box _ => true
    | .rangeTo _ => true
    | .rangeFrom _ => true
    | .range _ => true
    | .option inner => tyHasNoRefV2Go fuel inner
    | .struct_ _ ts => mirTyListAll (tyHasNoRefV2Go fuel) ts
    | .recAdt _ _ => true
    | .recSelf _ => true
    | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => true
    | .adtEnum _ ts => mirTyListAll (tyHasNoRefV2Go fuel) ts
    | .dynTrait _ => true
    | .dynMetadata _ => true
    | .unsupported => true

private theorem refAllocIds_nil_of_noRefGo :
    ∀ (fuel : Nat) (ty : MirTy) (v : Val),
      tyHasNoRefV2Go fuel ty = true → refAllocIds ty v = []
  | 0, _, _, hN => by cases hN
  | fuel + 1, ty, v, hN => by
    have ihList : ∀ (ts : List MirTy) (vs : List Val),
        mirTyListAll (tyHasNoRefV2Go fuel) ts = true → refAllocIdsList ts vs = [] := by
      intro ts
      induction ts with
      | nil => intro vs _; cases vs <;> rfl
      | cons t rest ihTs =>
        intro vs hAll
        cases vs with
        | nil => rfl
        | cons x xs =>
          change refAllocIds t x ++ refAllocIdsList rest xs = []
          rw [refAllocIds_nil_of_noRefGo fuel t x (bool_and_eq_true_left hAll),
            ihTs xs (bool_and_eq_true_right hAll)]
          rfl
    have ihNth : ∀ (ts : List MirTy) (i : Nat) (t : MirTy) (p : Val),
        mirTyListAll (tyHasNoRefV2Go fuel) ts = true →
        Trusted.MirSemantics.getElem? ts i = some t →
        refAllocIds t p = [] := by
      intro ts
      induction ts with
      | nil => intro i _ _ _ hG; cases i <;> cases hG
      | cons hd tl ihTs =>
        intro i t p hAll hG
        cases i with
        | zero =>
          cases hG
          exact refAllocIds_nil_of_noRefGo fuel hd p (bool_and_eq_true_left hAll)
        | succ i' =>
          exact ihTs i' t p (bool_and_eq_true_right hAll) hG
    cases ty with
    | bool | int _ _ | unit | never | char | ordering | enum _
    | rawPtr _ _ | slice _ | str | vec _ | box _ | rangeTo _ | rangeFrom _
    | range _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases v <;> rfl
    | ref _ _ => cases hN
    | tuple ts =>
      cases v with
      | tuple vs => exact ihList ts vs hN
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | array _ | rangeTo _
      | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | bytes _ => rfl
    | struct_ _ ts =>
      cases v with
      | tuple vs => exact ihList ts vs hN
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | array _ | rangeTo _
      | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | bytes _ => rfl
    | array elem _ =>
      cases v with
      | array vs =>
        have hArr : ∀ xs : List Val, refAllocIdsArray elem xs = [] := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x rest ihX =>
            change refAllocIds elem x ++ refAllocIdsArray elem rest = []
            rw [refAllocIds_nil_of_noRefGo fuel elem x hN, ihX]; rfl
        exact hArr vs
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | tuple _ | rangeTo _
      | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | bytes _ => rfl
    | option inner =>
      cases v with
      | optionVal o =>
        cases o with
        | none => rfl
        | some w => exact refAllocIds_nil_of_noRefGo fuel inner w hN
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | tuple _ | array _
      | rangeTo _ | rangeFrom _ | range _ _ | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | bytes _ => rfl
    | adtEnum _ ts =>
      cases v with
      | adtVal i p =>
        change (match Trusted.MirSemantics.getElem? ts i with
          | some t => refAllocIds t p
          | none => []) = []
        cases hG : Trusted.MirSemantics.getElem? ts i with
        | none => rfl
        | some t => exact ihNth ts i t p hN hG
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | tuple _ | array _
      | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _
      | vec _ _ _ | bytes _ => rfl

/-- Fuelled structural check (`Nat` recursion, zero `MirTy.brecOn` /
`_sparseCasesOn`) returning `true` when every `.ref` traversed by `refAllocIds`
inside `ty` is validated by `refsValidInMem`. -/
@[expose] noncomputable def refsTrackedByValidV2Go : Nat → MirTy → Bool
  | 0, _ => false
  | fuel + 1, ty =>
    match ty with
    | .bool => true
    | .int _ _ => true
    | .unit => true
    | .never => true
    | .char => true
    | .ordering => true
    | .enum _ => true
    | .tuple ts => mirTyListAll (refsTrackedByValidV2Go fuel) ts
    | .ref _ _ => true
    | .rawPtr _ _ => true
    | .slice _ => true
    | .str => true
    | .array elem _ =>
      if tyHasHeapHandleV2 elem then tyHasNoRefV2Go fuel elem
      else refsTrackedByValidV2Go fuel elem
    | .vec _ => true
    | .box _ => true
    | .rangeTo _ => true
    | .rangeFrom _ => true
    | .range _ => true
    | .option inner => refsTrackedByValidV2Go fuel inner
    | .struct_ _ ts => mirTyListAll (refsTrackedByValidV2Go fuel) ts
    | .recAdt _ _ => true
    | .recSelf _ => true
    | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => true
    | .adtEnum l ts =>
      if isRefEnumTyV2 (.adtEnum l ts) then mirTyListAll (refsTrackedByValidV2Go fuel) ts
      else mirTyListAll (tyHasNoRefV2Go fuel) ts
    | .dynTrait _ => true
    | .dynMetadata _ => true
    | .unsupported => true

/-- Bounded depth-64 entrypoint for `refsTrackedByValidV2Go` (true for every
admitted Profile v2 type of nesting depth `< 64`). -/
@[expose] noncomputable def refsTrackedByValidV2 (ty : MirTy) : Bool :=
  refsTrackedByValidV2Go 64 ty

private theorem refsStayInCallerMem_of_callerScope_refsValidGo (cm : CallerMemory)
    (mem : MemoryState) (hScope : memInCallerScope cm mem) :
    ∀ (fuel : Nat) (ty : MirTy) (v : Val),
      refsTrackedByValidV2Go fuel ty = true →
      refsValidInMem mem ty v = true →
      refsStayInCallerMem cm ty v = true
  | 0, _, _, hTr, _ => by cases hTr
  | fuel + 1, ty, v, hTr, hV => by
    have ihList : ∀ (ts : List MirTy) (vs : List Val),
        mirTyListAll (refsTrackedByValidV2Go fuel) ts = true →
        refsValidInMemList mem ts vs = true →
        (refAllocIdsList ts vs).all
          (fun aid => (findAllocation aid cm.allocations).isSome) = true := by
      intro ts
      induction ts with
      | nil => intro vs _ _; cases vs <;> rfl
      | cons t rest ihTs =>
        intro vs hAll hVL
        cases vs with
        | nil => cases hVL
        | cons x xs =>
          change (refsValidInMem mem t x &&
            refsValidInMemList mem rest xs) = true at hVL
          change (refAllocIds t x ++ refAllocIdsList rest xs).all
            (fun aid => (findAllocation aid cm.allocations).isSome) = true
          have h1 : (refAllocIds t x).all
              (fun aid => (findAllocation aid cm.allocations).isSome) = true :=
            refsStayInCallerMem_of_callerScope_refsValidGo cm mem hScope fuel t x
              (bool_and_eq_true_left hAll) (bool_and_eq_true_left hVL)
          rw [list_all_append, h1,
            ihTs xs (bool_and_eq_true_right hAll) (bool_and_eq_true_right hVL)]
          rfl
    have ihNth : ∀ (ts : List MirTy) (i : Nat) (t : MirTy) (p : Val),
        mirTyListAll (refsTrackedByValidV2Go fuel) ts = true →
        Trusted.MirSemantics.getElem? ts i = some t →
        refsValidInMem mem t p = true →
        refsStayInCallerMem cm t p = true := by
      intro ts
      induction ts with
      | nil => intro i _ _ _ hG _; cases i <;> cases hG
      | cons hd tl ihTs =>
        intro i t p hAll hG hVP
        cases i with
        | zero =>
          cases hG
          exact refsStayInCallerMem_of_callerScope_refsValidGo cm mem hScope fuel hd p
            (bool_and_eq_true_left hAll) hVP
        | succ i' =>
          exact ihTs i' t p (bool_and_eq_true_right hAll) hG hVP
    cases ty with
    | bool | int _ _ | unit | never | char | ordering | enum _
    | rawPtr _ _ | slice _ | str | vec _ | box _ | rangeTo _ | rangeFrom _
    | range _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases v <;> rfl
    | ref reqMut pt =>
      exact refsStay_of_refValid_callerScope hScope reqMut pt v hV
    | tuple ts =>
      cases v with
      | tuple vs => exact ihList ts vs hTr hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | array _ | rangeTo _
      | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | bytes _ => rfl
    | struct_ _ ts =>
      cases v with
      | tuple vs => exact ihList ts vs hTr hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | array _ | rangeTo _
      | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | bytes _ => rfl
    | array elem n =>
      cases v with
      | array vs =>
        dsimp only [refsTrackedByValidV2Go] at hTr
        dsimp only [refsValidInMem] at hV
        cases hH : tyHasHeapHandleV2 elem with
        | true =>
          rw [hH, ite_bool_true rfl] at hTr
          have hNil : refAllocIds (.array elem n) (.array vs) = [] :=
            refAllocIds_nil_of_noRefGo (fuel + 1) (.array elem n) (.array vs) hTr
          unfold refsStayInCallerMem
          rw [hNil]; rfl
        | false =>
          rw [hH, ite_bool_false rfl] at hTr hV
          have hArr : ∀ xs : List Val,
              refsValidInMemArray mem elem xs = true →
              (refAllocIdsArray elem xs).all
                (fun aid => (findAllocation aid cm.allocations).isSome) = true := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons x rest ihX =>
              intro hX
              change (refsValidInMem mem elem x &&
                refsValidInMemArray mem elem rest) = true at hX
              change (refAllocIds elem x ++ refAllocIdsArray elem rest).all
                (fun aid => (findAllocation aid cm.allocations).isSome) = true
              have h1 : (refAllocIds elem x).all
                  (fun aid => (findAllocation aid cm.allocations).isSome) = true :=
                refsStayInCallerMem_of_callerScope_refsValidGo cm mem hScope fuel elem x hTr
                  (bool_and_eq_true_left hX)
              rw [list_all_append, h1, ihX (bool_and_eq_true_right hX)]
              rfl
          exact hArr vs hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | tuple _ | rangeTo _
      | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | bytes _ => rfl
    | option inner =>
      cases v with
      | optionVal o =>
        cases o with
        | none => rfl
        | some w =>
          exact refsStayInCallerMem_of_callerScope_refsValidGo cm mem hScope
            fuel inner w hTr hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | tuple _ | array _
      | rangeTo _ | rangeFrom _ | range _ _ | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | bytes _ => rfl
    | adtEnum l ts =>
      cases v with
      | adtVal i p =>
        dsimp only [refsTrackedByValidV2Go] at hTr
        cases hRE : isRefEnumTyV2 (.adtEnum l ts) with
        | false =>
          rw [hRE, ite_bool_false rfl] at hTr
          have hNil : refAllocIds (.adtEnum l ts) (.adtVal i p) = [] :=
            refAllocIds_nil_of_noRefGo (fuel + 1) (.adtEnum l ts) (.adtVal i p) hTr
          unfold refsStayInCallerMem
          rw [hNil]; rfl
        | true =>
          rw [hRE, ite_bool_true rfl] at hTr
          cases p with
          | tuple pvs =>
            dsimp only [refsValidInMem] at hV
            rw [hRE, ite_bool_true rfl] at hV
            cases hG : Trusted.MirSemantics.getElem? ts i with
            | none => rw [hG] at hV; cases hV
            | some t =>
              rw [hG] at hV
              cases t with
              | struct_ l' fs =>
                have hStayT : refsStayInCallerMem cm (.struct_ l' fs) (.tuple pvs) = true :=
                  ihNth ts i (.struct_ l' fs) (.tuple pvs) hTr hG hV
                unfold refsStayInCallerMem
                change ((match Trusted.MirSemantics.getElem? ts i with
                  | some t => refAllocIds t (.tuple pvs)
                  | none => []).all
                    (fun aid => (findAllocation aid cm.allocations).isSome)) = true
                rw [hG]
                exact hStayT
              | bool | int _ _ | unit | never | char | ordering | enum _
              | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str | array _ _
              | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
              | option _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _
              | unsupported => cases hV
          | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
          | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | array _
          | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _
          | vec _ _ _ | adtVal _ _ | bytes _ =>
            dsimp only [refsValidInMem] at hV
            rw [hRE, ite_bool_true rfl] at hV
            cases hV
      | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _
      | ptr _ | slicePtr _ _ | dynPtr _ _ | dynMeta _ | tuple _ | array _
      | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | boxPtr _ _
      | vec _ _ _ | bytes _ => rfl

/-- In any memory satisfying `memInCallerScope cm mem`, reference validity
for `ty` (`refsTrackedByValidV2 ty = true`) implies
`refsStayInCallerMem cm ty v`. -/
theorem refsStayInCallerMem_of_callerScope_refsValid (cm : CallerMemory)
    (mem : MemoryState) (hScope : memInCallerScope cm mem)
    (ty : MirTy) (v : Val) (hTr : refsTrackedByValidV2 ty = true)
    (hV : refsValidInMem mem ty v = true) :
    refsStayInCallerMem cm ty v = true :=
  refsStayInCallerMem_of_callerScope_refsValidGo cm mem hScope 64 ty v hTr hV

/-- For every `MirTy` satisfying `refsTrackedByValidV2` and every `Val`,
reference validity in `entryMemoryWithCaller cm` implies
`refsStayInCallerMem cm ty v = true`. -/
theorem refsStayInCallerMem_of_entry_refsValid (cm : CallerMemory)
    (ty : MirTy) (v : Val) (hTr : refsTrackedByValidV2 ty = true)
    (hV : refsValidInMem (entryMemoryWithCaller cm) ty v = true) :
    refsStayInCallerMem cm ty v = true :=
  refsStayInCallerMem_of_callerScope_refsValid cm (entryMemoryWithCaller cm)
    (memInCallerScope_entry cm) ty v hTr hV

/-- No value can point to a callee-allocated `.rodata` block when memory is
still `entryMemoryWithCaller cm`. -/
theorem hasEscapingRodataPtr_entry_false (cm : CallerMemory)
    (ty : MirTy) (v : Val) :
    hasEscapingRodataPtr cm (entryMemoryWithCaller cm) ty v = false :=
  hasEscapingRodataPtr_of_callerScope (memInCallerScope_entry cm) ty v

/-! ## 2. Mutual Symbolic Memory (`SymMemV2`) & Values (`SymValV2`) -/

mutual
  /-- Pure term representation of memory states reachable via caller/pointee
  dereference stores starting from `entryMemoryWithCaller q.callerMem`. -/
  inductive SymMemV2 where
    | entry
    | store (mem : SymMemV2) (ptr : SymValV2) (pointeeTy : MirTy)
        (val : SymValV2)

  /-- Symbolic values tracked by `Anneal.MirSymExec.V2`. `.arg idx` denotes the
  `idx`-th entry argument of `Query.args`; `.load mem ptr ty` denotes a typed
  dereference load from `SymMemV2`; `.structVal` denotes an aggregated
  compound struct value. -/
  inductive SymValV2 where
    | arg (idx : Nat)
    | conc (v : Val)
    | boolNot (inner : SymValV2)
    | unOp (op : UnOp) (inner : SymValV2)
    | binOp (op : BinOp) (lhs rhs : SymValV2)
    | intCast (castTy : MirTy) (inner : SymValV2)
    | projField (idx : Nat) (inner : SymValV2)
    | projIndex (len idx : Nat) (inner : SymValV2)
    | intToBytes (endian : TargetEndian) (width : IntWidth) (signed : Bool) (inner : SymValV2)
    | intFromBytes (endian : TargetEndian) (width : IntWidth) (signed : Bool) (inner : SymValV2)
    | tuple (elems : List SymValV2)
    | structVal (structTy : MirTy) (fields : List SymValV2)
    | array (elems : List SymValV2)
    | ptrAdd (mem : SymMemV2) (elemTy : MirTy) (ptr count : SymValV2)
    | load (mem : SymMemV2) (ptr : SymValV2) (pointeeTy : MirTy)
    | ptrToPtr (srcTy castTy : MirTy) (inner : SymValV2)
    | sliceLen (inner : SymValV2)
    | sliceConstElemPtr (mem : SymMemV2) (elemTy : MirTy) (slice : SymValV2)
        (off minLen : Nat) (fromEnd : Bool)
    | sliceDynElemPtr (mem : SymMemV2) (elemTy : MirTy) (slice idx : SymValV2)
    | discriminant (srcTy dstTy : MirTy) (inner : SymValV2)
end

/-- Total boolean negation on `Val` with explicit arms (`0` `_sparseCasesOn`).
-/
@[expose] def valBoolNot? : Val → Option Val
  | .bool b => some (.bool (!b))
  | .scalar _ => none
  | .ptr _ => none
  | .slicePtr _ _ => none
  | .vec _ _ _ => none
  | .boxPtr _ _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ _ => none
  | .optionVal _ => none
  | .char _ => none
  | .ordering _ => none
  | .unit => none
  | .enumVal _ _ => none
  | .tuple _ => none
  | .array _ => none
  | .adtVal _ _ => none
  | .dynPtr _ _ => none
  | .dynMeta _ => none
  | .bytes _ => none

/-- Total unary-operator evaluator on `Val` delegating to `evalUnOp`. -/
@[expose] noncomputable def valUnOp? (op : UnOp) (v : Val) : Option Val :=
  match evalUnOp op v with
  | .ok res => some res
  | .error _ => none

/-- Total binary-operator evaluator on `Val` delegating to `evalBinOp`. -/
@[expose] noncomputable def valBinOp? (op : BinOp) (l r : Val) : Option Val :=
  match evalBinOp op l r with
  | .ok res => some res
  | .error _ => none

/-- Total `CastKind.intToInt` evaluator on `Val` delegating to
`evalIntToIntCast`. -/
@[expose] noncomputable def valIntCast? (castTy : MirTy) (v : Val) :
    Option Val :=
  match evalIntToIntCast v castTy with
  | .ok res => some res
  | .error _ => none

/-- Total tuple/struct field projection on `Val` with explicit arms (`0`
`_sparseCasesOn`). Both `.tuple` and `.struct_` runtime values use `Val.tuple`.
-/
@[expose] noncomputable def valProjField? (idx : Nat) : Val → Option Val
  | .tuple vs => Trusted.MirSemantics.getElem? vs idx
  | .bool _ => none
  | .scalar _ => none
  | .ptr _ => none
  | .slicePtr _ _ => none
  | .vec _ _ _ => none
  | .boxPtr _ _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ _ => none
  | .optionVal _ => none
  | .char _ => none
  | .ordering _ => none
  | .unit => none
  | .enumVal _ _ => none
  | .array _ => none
  | .adtVal _ _ => none
  | .dynPtr _ _ => none
  | .dynMeta _ => none
  | .bytes _ => none

/-- Total fixed-size array element projection on `Val` with explicit arms (`0`
`_sparseCasesOn`). -/
@[expose] noncomputable def valProjIndex? (len idx : Nat) : Val → Option Val
  | .array vs =>
    if Nat.beq vs.length len then Trusted.MirSemantics.getElem? vs idx else none
  | .bool _ => none
  | .scalar _ => none
  | .ptr _ => none
  | .slicePtr _ _ => none
  | .vec _ _ _ => none
  | .boxPtr _ _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ _ => none
  | .optionVal _ => none
  | .char _ => none
  | .ordering _ => none
  | .unit => none
  | .enumVal _ _ => none
  | .tuple _ => none
  | .adtVal _ _ => none
  | .dynPtr _ _ => none
  | .dynMeta _ => none
  | .bytes _ => none

/-- Total `CoreCallOp.intTo{Le,Be,Ne}Bytes` evaluator on `Val` parameterized by
`endian` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def valIntToBytes? (endian : TargetEndian)
    (w : IntWidth) (s : Bool) : Val → Option Val
  | .scalar sv =>
    if IntWidth.beq sv.width w && (sv.signed == s) && sv.wf then
      let bytes := encodeUInt endian w.byteSize sv.bits.toNat
      some (.array (bytes.map (fun b =>
        .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)))
    else none
  | .bool _ => none
  | .ptr _ => none
  | .slicePtr _ _ => none
  | .vec _ _ _ => none
  | .boxPtr _ _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ _ => none
  | .optionVal _ => none
  | .char _ => none
  | .ordering _ => none
  | .unit => none
  | .enumVal _ _ => none
  | .tuple _ => none
  | .array _ => none
  | .adtVal _ _ => none
  | .dynPtr _ _ => none
  | .dynMeta _ => none
  | .bytes _ => none

/-- Total `CoreCallOp.intFrom{Le,Be,Ne}Bytes` evaluator on `Val` parameterized
by `endian` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def valIntFromBytes? (endian : TargetEndian)
    (w : IntWidth) (s : Bool) : Val → Option Val
  | .array vs =>
    if Nat.beq vs.length w.byteSize then
      match byteArrayVals? vs with
      | some bs =>
        some (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 (decodeUInt endian bs))⟩)
      | none => none
    else none
  | .bool _ => none
  | .scalar _ => none
  | .ptr _ => none
  | .slicePtr _ _ => none
  | .vec _ _ _ => none
  | .boxPtr _ _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ _ => none
  | .optionVal _ => none
  | .char _ => none
  | .ordering _ => none
  | .unit => none
  | .enumVal _ _ => none
  | .tuple _ => none
  | .adtVal _ _ => none
  | .dynPtr _ _ => none
  | .dynMeta _ => none
  | .bytes _ => none

/-- Total `CastKind.ptrToPtr` evaluator delegating to `evalPtrToPtrCastV2`. -/
@[expose] noncomputable def valPtrToPtr? (srcTy castTy : MirTy) (v : Val) :
    Option Val :=
  match evalPtrToPtrCastV2 srcTy v castTy with
  | .ok res => some res
  | .error _ => none

/-- Total slice length / pointer metadata reader on `Val.slicePtr` (`0`
`_sparseCasesOn`). -/
@[expose] noncomputable def valSliceLen? : Val → Option Val
  | .slicePtr _ len =>
    some (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
  | .bool _ => none
  | .scalar _ => none
  | .ptr _ => none
  | .vec _ _ _ => none
  | .boxPtr _ _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ _ => none
  | .optionVal _ => none
  | .char _ => none
  | .ordering _ => none
  | .unit => none
  | .enumVal _ _ => none
  | .tuple _ => none
  | .array _ => none
  | .adtVal _ _ => none
  | .dynPtr _ _ => none
  | .dynMeta _ => none
  | .bytes _ => none

/-- Total typed `CoreCallOp.ptrAdd` evaluator in `mem`. -/
@[expose] noncomputable def valPtrAddMem? (mem : MemoryState) (elemTy : MirTy)
    (pVal cVal : Val) : Option Val :=
  match pVal with
  | .ptr p =>
    match cVal with
    | .scalar countSv =>
      match layoutOfTyV2 elemTy with
      | none => none
      | some lay =>
        match ptrAddInMem mem lay.size p countSv.bits.toNat with
        | .ok p' => some (.ptr p')
        | .error _ => none
    | .bool _ | .ptr _ | .slicePtr _ _ | .vec _ _ _ | .boxPtr _ _
    | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .char _
    | .ordering _ | .unit | .enumVal _ _ | .tuple _ | .array _ | .adtVal _ _
    | .dynPtr _ _ | .dynMeta _ | .bytes _ => none
  | .bool _ | .scalar _ | .slicePtr _ _ | .vec _ _ _ | .boxPtr _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .char _
  | .ordering _ | .unit | .enumVal _ _ | .tuple _ | .array _ | .adtVal _ _
  | .dynPtr _ _ | .dynMeta _ | .bytes _ => none

/-- Total `[.deref]` memory load evaluator in `mem`. -/
@[expose] noncomputable def valLoadMem? (mem : MemoryState) (pt : MirTy)
    (pVal : Val) : Option Val :=
  match pVal with
  | .ptr pv =>
    match readMemPtrV2 mem pt pv with
    | .ok v => some v
    | .error _ => none
  | .bool _ | .scalar _ | .slicePtr _ _ | .vec _ _ _ | .boxPtr _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .char _
  | .ordering _ | .unit | .enumVal _ _ | .tuple _ | .array _ | .adtVal _ _
  | .dynPtr _ _ | .dynMeta _ | .bytes _ => none

/-- Total `[.deref]` memory store evaluator in `mem`. -/
@[expose] noncomputable def valStoreMem? (mem : MemoryState) (pt : MirTy)
    (pVal v : Val) : Option MemoryState :=
  match pVal with
  | .ptr pv =>
    match writeMemPtrV2 mem pt pv v with
    | .ok mem' => some mem'
    | .error _ => none
  | .bool _ | .scalar _ | .slicePtr _ _ | .vec _ _ _ | .boxPtr _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .char _
  | .ordering _ | .unit | .enumVal _ _ | .tuple _ | .array _ | .adtVal _ _
  | .dynPtr _ _ | .dynMeta _ | .bytes _ => none

/-- Total `[.deref, .constantIndex ...]` slice element pointer resolver in
`mem`. Returns `.ptr ⟨some aid, UInt64.ofNat offOut, .isize⟩` only when
`offOut < 2^64`. -/
@[expose] noncomputable def valSliceConstElemPtr? (mem : MemoryState)
    (elemTy : MirTy) (sliceVal : Val) (off minLen : Nat)
    (fromEnd : Bool) : Option Val :=
  match sliceVal with
  | .slicePtr p len =>
    match sliceElemAddrV2 mem elemTy p len.toNat
        [.constantIndex off minLen fromEnd] with
    | .ok (_, aid, offOut) =>
      if Nat.blt offOut (Nat.pow 2 64) then
        some (.ptr ⟨some aid, UInt64.ofNat offOut, .isize⟩)
      else
        none
    | .error _ => none
  | .bool _ | .scalar _ | .ptr _ | .vec _ _ _ | .boxPtr _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .char _
  | .ordering _ | .unit | .enumVal _ _ | .tuple _ | .array _ | .adtVal _ _
  | .dynPtr _ _ | .dynMeta _ | .bytes _ => none

/-- Total `[.deref, .index idx]` slice element pointer resolver in `mem`. -/
@[expose] noncomputable def valSliceDynElemPtr? (mem : MemoryState)
    (elemTy : MirTy) (sliceVal idxVal : Val) : Option Val :=
  match idxVal with
  | .scalar iSv =>
    if IntWidth.beq iSv.width .isize && !iSv.signed then
      let i := iSv.bits.toNat
      valSliceConstElemPtr? mem elemTy sliceVal i (i + 1) false
    else
      none
  | .bool _ | .ptr _ | .slicePtr _ _ | .vec _ _ _ | .boxPtr _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .char _
  | .ordering _ | .unit | .enumVal _ _ | .tuple _ | .array _ | .adtVal _ _
  | .dynPtr _ _ | .dynMeta _ | .bytes _ => none

/-- Total discriminant evaluator matching `evalRvalueV2 (.discriminant _)` for
initialized values (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def valDiscriminant? (srcTy dstTy : MirTy) (v : Val) :
    Option Val :=
  let emptyMem : MemoryState := { allocations := [], nextAllocId := 1 }
  let res : Except FaultKind (Val × List LocalSlot × MemoryState) :=
    match srcTy with
    | .enum ety =>
      if !MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned) then
        .error .unsupported
      else
        evalDiscriminantOfVal ety (some v) [] emptyMem
    | .ordering =>
      if !MirTy.beq dstTy (.int .i8 true) then
        .error .unsupported
      else
        evalOrderingDiscriminantOfVal (some v) [] emptyMem
    | .option _ =>
      if !MirTy.beq dstTy (.int .isize true) then
        .error .unsupported
      else
        evalOptionDiscriminantOfVal (some v) [] emptyMem
    | .adtEnum l _ => evalAdtDiscriminantOfVal l dstTy (some v) [] emptyMem
    | .recAdt _ inner =>
      match inner with
      | .adtEnum l _ => evalAdtDiscriminantOfVal l dstTy (some v) [] emptyMem
      | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
      | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .array _ _
      | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
      | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ =>
        .error .unsupported
    | .bool | .int _ _ | .unit | .never | .char | .str
    | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .array _ _ | .vec _
    | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .struct_ _ _
    | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => .error .unsupported
  match res with
  | .ok (dVal, _, _) => some dVal
  | .error _ => none

/-- Simultaneous evaluator for `SymMemV2` and `SymValV2` over `args` and an
entry `base : MemoryState` (`@SymMemV2.rec`, zero `._unsafe_rec`, zero
`_sparseCasesOn`). -/
@[expose] noncomputable def symTermEvalPack (args : List Val)
    (base : MemoryState) :
    SymMemV2 → Option MemoryState :=
  @SymMemV2.rec
    (fun _ => Option MemoryState)
    (fun _ => Option Val)
    (fun _ => Option (List Val))
    (some base)
    (fun _ _ pt _ ihMem ihPtr ihVal =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with
        | none => none
        | some pVal =>
          match ihVal with
          | none => none
          | some v => valStoreMem? mState pt pVal v)
    (fun idx => Trusted.MirSemantics.getElem? args idx)
    (fun v => some v)
    (fun _ ih =>
      match ih with
      | some v => valBoolNot? v
      | none => none)
    (fun op _ ih =>
      match ih with
      | some v => valUnOp? op v
      | none => none)
    (fun op _ _ ihL ihR =>
      match ihL with
      | none => none
      | some l =>
        match ihR with
        | none => none
        | some r => valBinOp? op l r)
    (fun castTy _ ih =>
      match ih with
      | some v => valIntCast? castTy v
      | none => none)
    (fun idx _ ih =>
      match ih with
      | some v => valProjField? idx v
      | none => none)
    (fun len idx _ ih =>
      match ih with
      | some v => valProjIndex? len idx v
      | none => none)
    (fun endian w s _ ih =>
      match ih with
      | some v => valIntToBytes? endian w s v
      | none => none)
    (fun endian w s _ ih =>
      match ih with
      | some v => valIntFromBytes? endian w s v
      | none => none)
    (fun _ ih =>
      match ih with
      | some vs => some (Val.tuple vs)
      | none => none)
    (fun _ _ ih =>
      match ih with
      | some vs => some (Val.tuple vs)
      | none => none)
    (fun _ ih =>
      match ih with
      | some vs => some (Val.array vs)
      | none => none)
    (fun _ elemTy _ _ ihMem ihPtr ihCnt =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with
        | none => none
        | some pVal =>
          match ihCnt with
          | none => none
          | some cVal => valPtrAddMem? mState elemTy pVal cVal)
    (fun _ _ pt ihMem ihPtr =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with
        | none => none
        | some pVal => valLoadMem? mState pt pVal)
    (fun srcTy castTy _ ih =>
      match ih with
      | some v => valPtrToPtr? srcTy castTy v
      | none => none)
    (fun _ ih =>
      match ih with
      | some v => valSliceLen? v
      | none => none)
    (fun _ elemTy _ off minLen fromEnd ihMem ihSlice =>
      match ihMem with
      | none => none
      | some mState =>
        match ihSlice with
        | none => none
        | some sVal => valSliceConstElemPtr? mState elemTy sVal off minLen fromEnd)
    (fun _ elemTy _ _ ihMem ihSlice ihIdx =>
      match ihMem with
      | none => none
      | some mState =>
        match ihSlice with
        | none => none
        | some sVal =>
          match ihIdx with
          | none => none
          | some iVal => valSliceDynElemPtr? mState elemTy sVal iVal)
    (fun srcTy dstTy _ ih =>
      match ih with
      | some v => valDiscriminant? srcTy dstTy v
      | none => none)
    (some [])
    (fun _ _ ihH ihT =>
      match ihH with
      | none => none
      | some v =>
        match ihT with
        | none => none
        | some vs => some (v :: vs))

/-- Symbolic-value half of the mutual evaluator (`@SymValV2.rec`, zero
`._unsafe_rec`). -/
@[expose] noncomputable def symValEvalRaw (args : List Val)
    (base : MemoryState) : SymValV2 → Option Val :=
  @SymValV2.rec
    (fun _ => Option MemoryState)
    (fun _ => Option Val)
    (fun _ => Option (List Val))
    (some base)
    (fun _ _ pt _ ihMem ihPtr ihVal =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with
        | none => none
        | some pVal =>
          match ihVal with
          | none => none
          | some v => valStoreMem? mState pt pVal v)
    (fun idx => Trusted.MirSemantics.getElem? args idx)
    (fun v => some v)
    (fun _ ih =>
      match ih with
      | some v => valBoolNot? v
      | none => none)
    (fun op _ ih =>
      match ih with
      | some v => valUnOp? op v
      | none => none)
    (fun op _ _ ihL ihR =>
      match ihL with
      | none => none
      | some l =>
        match ihR with
        | none => none
        | some r => valBinOp? op l r)
    (fun castTy _ ih =>
      match ih with
      | some v => valIntCast? castTy v
      | none => none)
    (fun idx _ ih =>
      match ih with
      | some v => valProjField? idx v
      | none => none)
    (fun len idx _ ih =>
      match ih with
      | some v => valProjIndex? len idx v
      | none => none)
    (fun endian w s _ ih =>
      match ih with
      | some v => valIntToBytes? endian w s v
      | none => none)
    (fun endian w s _ ih =>
      match ih with
      | some v => valIntFromBytes? endian w s v
      | none => none)
    (fun _ ih =>
      match ih with
      | some vs => some (Val.tuple vs)
      | none => none)
    (fun _ _ ih =>
      match ih with
      | some vs => some (Val.tuple vs)
      | none => none)
    (fun _ ih =>
      match ih with
      | some vs => some (Val.array vs)
      | none => none)
    (fun _ elemTy _ _ ihMem ihPtr ihCnt =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with
        | none => none
        | some pVal =>
          match ihCnt with
          | none => none
          | some cVal => valPtrAddMem? mState elemTy pVal cVal)
    (fun _ _ pt ihMem ihPtr =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with
        | none => none
        | some pVal => valLoadMem? mState pt pVal)
    (fun srcTy castTy _ ih =>
      match ih with
      | some v => valPtrToPtr? srcTy castTy v
      | none => none)
    (fun _ ih =>
      match ih with
      | some v => valSliceLen? v
      | none => none)
    (fun _ elemTy _ off minLen fromEnd ihMem ihSlice =>
      match ihMem with
      | none => none
      | some mState =>
        match ihSlice with
        | none => none
        | some sVal => valSliceConstElemPtr? mState elemTy sVal off minLen fromEnd)
    (fun _ elemTy _ _ ihMem ihSlice ihIdx =>
      match ihMem with
      | none => none
      | some mState =>
        match ihSlice with
        | none => none
        | some sVal =>
          match ihIdx with
          | none => none
          | some iVal => valSliceDynElemPtr? mState elemTy sVal iVal)
    (fun srcTy dstTy _ ih =>
      match ih with
      | some v => valDiscriminant? srcTy dstTy v
      | none => none)
    (some [])
    (fun _ _ ihH ihT =>
      match ihH with
      | none => none
      | some v =>
        match ihT with
        | none => none
        | some vs => some (v :: vs))

/-- Evaluate a `SymMemV2` term under `args` starting from an arbitrary base
memory state `base` (e.g. `entryMemoryWithCaller cm` or
`entryMemoryForArgsV2 cm paramTys args`). -/
@[expose] noncomputable def SymMemV2.evalFrom (args : List Val)
    (base : MemoryState) (m : SymMemV2) : Option MemoryState :=
  symTermEvalPack args base m

/-- Evaluate a `SymValV2` term under `args` starting from an arbitrary base
memory state `base`. -/
@[expose] noncomputable def SymValV2.evalFrom (args : List Val)
    (base : MemoryState) (sv : SymValV2) : Option Val :=
  symValEvalRaw args base sv

/-- Evaluate a list of `SymValV2` starting from `base` (`List.foldr`, zero
`._unsafe_rec`). -/
@[expose] noncomputable def evalSymValsV2From (args : List Val)
    (base : MemoryState) (svs : List SymValV2) : Option (List Val) :=
  svs.foldr
    (fun sv acc =>
      match sv.evalFrom args base with
      | none => none
      | some v =>
        match acc with
        | none => none
        | some vs => some (v :: vs))
    (some [])

/-- Evaluate a `SymMemV2` term under `(args, cm)` starting at
`entryMemoryWithCaller cm`. -/
noncomputable abbrev SymMemV2.eval (args : List Val) (cm : CallerMemory)
    (m : SymMemV2) : Option MemoryState :=
  m.evalFrom args (entryMemoryWithCaller cm)

/-- Evaluate a `SymValV2` term under `(args, cm)` starting from
`entryMemoryWithCaller cm`. -/
noncomputable abbrev SymValV2.evalInMem (args : List Val)
    (cm : CallerMemory) (sv : SymValV2) : Option Val :=
  sv.evalFrom args (entryMemoryWithCaller cm)

/-- Evaluate a list of `SymValV2` in caller memory `cm`. -/
noncomputable abbrev evalSymValsV2InMem (args : List Val)
    (cm : CallerMemory) (svs : List SymValV2) : Option (List Val) :=
  evalSymValsV2From args (entryMemoryWithCaller cm) svs

private noncomputable def symValListEvalRaw (args : List Val)
    (base : MemoryState) : List SymValV2 → Option (List Val) :=
  @SymMemV2.rec_1
    (fun _ => Option MemoryState)
    (fun _ => Option Val)
    (fun _ => Option (List Val))
    (some base)
    (fun _ _ pt _ ihMem ihPtr ihVal =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with
        | none => none
        | some pVal =>
          match ihVal with
          | none => none
          | some v => valStoreMem? mState pt pVal v)
    (fun idx => Trusted.MirSemantics.getElem? args idx)
    (fun v => some v)
    (fun _ ih => match ih with | some v => valBoolNot? v | none => none)
    (fun op _ ih => match ih with | some v => valUnOp? op v | none => none)
    (fun op _ _ ihL ihR =>
      match ihL with
      | none => none
      | some l => match ihR with | none => none | some r => valBinOp? op l r)
    (fun castTy _ ih =>
      match ih with | some v => valIntCast? castTy v | none => none)
    (fun idx _ ih =>
      match ih with | some v => valProjField? idx v | none => none)
    (fun len idx _ ih =>
      match ih with | some v => valProjIndex? len idx v | none => none)
    (fun endian w s _ ih =>
      match ih with | some v => valIntToBytes? endian w s v | none => none)
    (fun endian w s _ ih =>
      match ih with | some v => valIntFromBytes? endian w s v | none => none)
    (fun _ ih =>
      match ih with | some vs => some (Val.tuple vs) | none => none)
    (fun _ _ ih =>
      match ih with | some vs => some (Val.tuple vs) | none => none)
    (fun _ ih =>
      match ih with | some vs => some (Val.array vs) | none => none)
    (fun _ elemTy _ _ ihMem ihPtr ihCnt =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with
        | none => none
        | some pVal =>
          match ihCnt with | none => none | some cVal => valPtrAddMem? mState elemTy pVal cVal)
    (fun _ _ pt ihMem ihPtr =>
      match ihMem with
      | none => none
      | some mState =>
        match ihPtr with | none => none | some pVal => valLoadMem? mState pt pVal)
    (fun srcTy castTy _ ih =>
      match ih with | some v => valPtrToPtr? srcTy castTy v | none => none)
    (fun _ ih =>
      match ih with | some v => valSliceLen? v | none => none)
    (fun _ elemTy _ off minLen fromEnd ihMem ihSlice =>
      match ihMem with
      | none => none
      | some mState =>
        match ihSlice with
        | none => none
        | some sVal => valSliceConstElemPtr? mState elemTy sVal off minLen fromEnd)
    (fun _ elemTy _ _ ihMem ihSlice ihIdx =>
      match ihMem with
      | none => none
      | some mState =>
        match ihSlice with
        | none => none
        | some sVal =>
          match ihIdx with
          | none => none
          | some iVal => valSliceDynElemPtr? mState elemTy sVal iVal)
    (fun srcTy dstTy _ ih =>
      match ih with | some v => valDiscriminant? srcTy dstTy v | none => none)
    (some [])
    (fun _ _ ihH ihT =>
      match ihH with
      | none => none
      | some v => match ihT with | none => none | some vs => some (v :: vs))

private theorem listSymVal_evalRaw_eq (args : List Val) (base : MemoryState) :
    ∀ svs : List SymValV2,
      symValListEvalRaw args base svs =
      svs.foldr
        (fun sv acc =>
          match symValEvalRaw args base sv with
          | none => none
          | some v => match acc with | none => none | some vs => some (v :: vs))
        (some [])
  | [] => rfl
  | sv :: rest => by
    have ih := listSymVal_evalRaw_eq args base rest
    change (match symValEvalRaw args base sv with
      | none => none
      | some v =>
        match symValListEvalRaw args base rest with
        | none => none
        | some vs => some (v :: vs)) =
      match symValEvalRaw args base sv with
      | none => none
      | some v =>
        match rest.foldr
          (fun sv acc =>
            match symValEvalRaw args base sv with
            | none => none
            | some v => match acc with | none => none | some vs => some (v :: vs))
          (some []) with
        | none => none
        | some vs => some (v :: vs)
    rw [ih]

/-! ## 3. Concretization of `BinTree` Frames & Obligations -/

/-- Concretize a list of optional symbolic tuple fields starting from `base`.
-/
@[expose] noncomputable def concretizeOptSymValsV2From (args : List Val)
    (base : MemoryState) (opts : List (Option SymValV2)) :
    Option (List (Option Val)) :=
  opts.foldr
    (fun o acc =>
      match o with
      | none =>
        match acc with
        | none => none
        | some rest => some (none :: rest)
      | some sv =>
        match sv.evalFrom args base with
        | none => none
        | some v =>
          match acc with
          | none => none
          | some rest => some (some v :: rest))
    (some [])

/-- Concretize a list of optional symbolic tuple fields in caller memory `cm`.
-/
noncomputable abbrev concretizeOptSymValsV2 (args : List Val)
    (cm : CallerMemory) (opts : List (Option SymValV2)) :
    Option (List (Option Val)) :=
  concretizeOptSymValsV2From args (entryMemoryWithCaller cm) opts

/-- Symbolic local slot inside a `SymFrameV2`. -/
inductive SymSlotV2 where
  | dead
  | uninit (ty : MirTy)
  | val (sv : SymValV2)
  | partialTuple (fields : List (Option SymValV2))

/-- Concretize a symbolic local slot under `(args, base)`. -/
@[expose] noncomputable def SymSlotV2.concretizeFrom (args : List Val)
    (base : MemoryState) : SymSlotV2 → Option LocalSlot
  | .dead => some .dead
  | .uninit ty => some (liveUninitSlot ty)
  | .val sv =>
    match sv.evalFrom args base with
    | some v => some (.immediate (some v))
    | none => none
  | .partialTuple fs =>
    match concretizeOptSymValsV2From args base fs with
    | some cfs => some (.partialTuple cfs)
    | none => none

/-- Concretize a symbolic local slot under `(args, cm)`. -/
noncomputable abbrev SymSlotV2.concretize (args : List Val)
    (cm : CallerMemory) (sl : SymSlotV2) : Option LocalSlot :=
  sl.concretizeFrom args (entryMemoryWithCaller cm)

/-- Concretize a `BinTree SymSlotV2` frame starting from `base` using
`BinTreeLocals.binTreeToListMapOpt` (`@BinChunkTree.rec`, zero
`._unsafe_rec`). -/
@[expose] noncomputable def concretizeLocalsV2From (args : List Val)
    (base : MemoryState) (slots : BinTree SymSlotV2) :
    Option (List LocalSlot) :=
  binTreeToListMapOpt (SymSlotV2.concretizeFrom args base) slots

/-- Concretize a `BinTree SymSlotV2` frame in caller memory `cm`. -/
noncomputable abbrev concretizeLocalsV2 (args : List Val)
    (cm : CallerMemory) (slots : BinTree SymSlotV2) :
    Option (List LocalSlot) :=
  concretizeLocalsV2From args (entryMemoryWithCaller cm) slots

/-- Symbolic single-frame + memory state for Profile v2 execution. -/
structure SymFrameV2 where
  defId : DefId
  blockIdx : BasicBlockId
  stmtIdx : Nat
  locals : BinTree SymSlotV2
  mem : SymMemV2

/-- Concretize a `SymFrameV2`'s locals into a `FrameState` starting from `base`
(callers evaluate `f.mem` separately via `SymMemV2.evalFrom`). -/
@[expose] noncomputable def SymFrameV2.concretizeFrom (args : List Val)
    (base : MemoryState) (f : SymFrameV2) : Option FrameState :=
  match concretizeLocalsV2From args base f.locals with
  | some ls => some (frameV2 f.defId f.blockIdx f.stmtIdx ls)
  | none => none

/-- Concretize a `SymFrameV2`'s locals into a `FrameState` (callers evaluate
`f.mem` separately via `SymMemV2.eval`). -/
noncomputable abbrev SymFrameV2.concretize (args : List Val)
    (cm : CallerMemory) (f : SymFrameV2) : Option FrameState :=
  f.concretizeFrom args (entryMemoryWithCaller cm)

/-- Build the symbolic entry locals list of `body` mirroring `initLocalsLoop`.
-/
@[expose] noncomputable def initSymLocalsLoopV2 (body : Body) :
    Nat → List MirTy → List SymSlotV2
  | _, [] => []
  | idx, ty :: rest =>
    let slot : SymSlotV2 :=
      if Nat.beq idx 0 then
        .uninit ty
      else if Nat.ble idx body.argumentCount then
        .val (.arg (idx - 1))
      else if hasStorageAnnotation body idx then
        .dead
      else
        .uninit ty
    slot :: initSymLocalsLoopV2 body (idx + 1) rest

/-- Entry symbolic frame for `body` at block `0`, statement `0`, with balanced
`BinTree` locals and `.entry` memory. -/
@[expose] noncomputable def initSymFrameV2 (defId : DefId) (body : Body) :
    SymFrameV2 :=
  ⟨defId, 0, 0, binTreeOfList (initSymLocalsLoopV2 body 0 body.locals), .entry⟩

/-- `(initSymFrameV2 defId body).locals` is structurally well-formed. -/
theorem initSymFrameV2_locals_wf (defId : DefId) (body : Body) :
    BinChunkTree.wf (initSymFrameV2 defId body).locals = true :=
  binTreeOfList_wf (initSymLocalsLoopV2 body 0 body.locals)

/-- Side condition accumulated along a symbolic path in `SymTreeV2`.

`refsValid` takes its memory last and defaults it to `SymMemV2.entry`, so
proofs that predate symbolic memory can keep writing `.refsValid sv ty`. -/
inductive SymObligationV2 where
  | checkVal (sv : SymValV2) (ty : MirTy)
  | refsValid (sv : SymValV2) (ty : MirTy) (mem : SymMemV2 := SymMemV2.entry)
  | reborrowValid (mem : SymMemV2) (reqMut : Mutability) (pt : MirTy)
      (sv : SymValV2)
  | readable (mem : SymMemV2) (ptr : SymValV2) (pt : MirTy)
  | writable (mem : SymMemV2) (ptr : SymValV2) (pt : MirTy) (val : SymValV2)
  | ptrAddInBounds (mem : SymMemV2) (elemTy : MirTy) (ptr count : SymValV2)
  | sliceConstElemValid (mem : SymMemV2) (elemTy : MirTy)
      (slice : SymValV2) (off minLen : Nat) (fromEnd : Bool)
  | sliceDynElemValid (mem : SymMemV2) (elemTy : MirTy)
      (slice idx : SymValV2)
  | nonOverlapping (mem : SymMemV2) (dstPtr : SymValV2) (dstTy : MirTy)
      (srcPtr : SymValV2) (srcTy : MirTy)

/-- Semantics of a single `SymObligationV2` under `(args, base)`. -/
@[expose] def symObligationHoldsV2From (args : List Val)
    (base : MemoryState) : SymObligationV2 → Prop
  | .checkVal sv ty =>
    ∃ v, sv.evalFrom args base = some v ∧ checkValV2 v ty = true
  | .refsValid sv ty m =>
    ∃ memState v,
      m.evalFrom args base = some memState ∧
      sv.evalFrom args base = some v ∧
      refsValidInMem memState ty v = true
  | .reborrowValid m reqMut pt sv =>
    ∃ memState v,
      m.evalFrom args base = some memState ∧
      sv.evalFrom args base = some v ∧
      refValidInMem memState reqMut pt v = .ok ()
  | .readable m ptr pt =>
    ∃ memState pv v,
      m.evalFrom args base = some memState ∧
      ptr.evalFrom args base = some (.ptr pv) ∧
      readMemPtrV2 memState pt pv = .ok v
  | .writable m ptr pt val =>
    ∃ memState pv v memNext,
      m.evalFrom args base = some memState ∧
      ptr.evalFrom args base = some (.ptr pv) ∧
      val.evalFrom args base = some v ∧
      checkValV2 v pt = true ∧
      writeMemPtrV2 memState pt pv v = .ok memNext
  | .ptrAddInBounds m elemTy ptr count =>
    ∃ memState lay pv cSv p',
      m.evalFrom args base = some memState ∧
      layoutOfTyV2 elemTy = some lay ∧
      ptr.evalFrom args base = some (.ptr pv) ∧
      count.evalFrom args base = some (.scalar cSv) ∧
      ptrAddInMem memState lay.size pv cSv.bits.toNat = .ok p'
  | .sliceConstElemValid m elemTy slice off minLen fromEnd =>
    ∃ memState p len aid offOut,
      m.evalFrom args base = some memState ∧
      slice.evalFrom args base = some (.slicePtr p len) ∧
      sliceElemAddrV2 memState elemTy p len.toNat
        [.constantIndex off minLen fromEnd] = .ok (elemTy, aid, offOut) ∧
      Nat.blt offOut (Nat.pow 2 64) = true
  | .sliceDynElemValid m elemTy slice idx =>
    ∃ memState p len iSv aid offOut,
      m.evalFrom args base = some memState ∧
      slice.evalFrom args base = some (.slicePtr p len) ∧
      idx.evalFrom args base = some (.scalar iSv) ∧
      iSv.width = .isize ∧
      iSv.signed = false ∧
      sliceElemAddrV2 memState elemTy p len.toNat
        [.constantIndex iSv.bits.toNat (iSv.bits.toNat + 1) false] =
          .ok (elemTy, aid, offOut) ∧
      Nat.blt offOut (Nat.pow 2 64) = true
  | .nonOverlapping m dstPtr dstTy srcPtr srcTy =>
    ∃ memState dstLay srcLay pDst pSrc aidDst aidSrc,
      m.evalFrom args base = some memState ∧
      layoutOfTyV2 dstTy = some dstLay ∧
      layoutOfTyV2 srcTy = some srcLay ∧
      dstPtr.evalFrom args base = some (.ptr pDst) ∧
      srcPtr.evalFrom args base = some (.ptr pSrc) ∧
      pDst.allocId = some aidDst ∧
      pSrc.allocId = some aidSrc ∧
      copySpansOverlapV2
        (.memRange aidDst pDst.offsetBytes.toNat dstLay.size)
        (.memRange aidSrc pSrc.offsetBytes.toNat srcLay.size) = false

/-- Semantics of a single `SymObligationV2` in `(args, cm)`. -/
abbrev symObligationHoldsV2 (args : List Val) (cm : CallerMemory)
    (o : SymObligationV2) : Prop :=
  symObligationHoldsV2From args (entryMemoryWithCaller cm) o

/-- Conjunction of all side obligations in `obs` under `(args, base)`. -/
@[expose] def symObligationsHoldV2From (args : List Val)
    (base : MemoryState) (obs : List SymObligationV2) : Prop :=
  List.rec (motive := fun _ => Prop) True
    (fun o _ ih => symObligationHoldsV2From args base o ∧ ih)
    obs

/-- Conjunction of all side obligations in `obs` under `(args, cm)`. -/
abbrev symObligationsHoldV2 (args : List Val) (cm : CallerMemory)
    (obs : List SymObligationV2) : Prop :=
  symObligationsHoldV2From args (entryMemoryWithCaller cm) obs

/-- `entryMemoryForArgsV2` is always within `memInCallerScope cm`, even when
raw-pointer parameters advance `nextAllocId`. -/
theorem memInCallerScope_entryForArgs (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val) :
    memInCallerScope cm (entryMemoryForArgsV2 cm paramTys args) := by
  intro a ha
  rw [entryMemoryForArgsV2_allocations_eq] at ha
  exact mem_allocIdsOf ha

private theorem extractCallerAllocations_of_allocations_eq
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations) :
    ∀ allocs : List Allocation,
      extractCallerAllocations m1 allocs = extractCallerAllocations m2 allocs
  | [] => rfl
  | a :: rest => by
    unfold extractCallerAllocations
    rw [hEq, extractCallerAllocations_of_allocations_eq hEq rest]

/-- `extractCallerMemory` depends only on `allocations`, so it returns `cm`
unchanged on `entryMemoryForArgsV2`. -/
theorem extractCallerMemory_entryForArgs (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val)
    (hCM : validCallerMemory cm = true) :
    extractCallerMemory cm (entryMemoryForArgsV2 cm paramTys args) = cm := by
  have hEq :
      extractCallerMemory cm (entryMemoryForArgsV2 cm paramTys args) =
        extractCallerMemory cm (entryMemoryWithCaller cm) := by
    unfold extractCallerMemory
    rw [extractCallerAllocations_of_allocations_eq
      (entryMemoryForArgsV2_allocations_eq cm paramTys args)]
  rw [hEq]
  exact extractCallerMemory_entry cm hCM

/-- Every memory state produced by `SymMemV2.evalFrom` from a caller-scoped
base memory satisfies `memInCallerScope`. -/
theorem symMemEvalFrom_callerScope (args : List Val) (cm : CallerMemory)
    {base : MemoryState} (hBase : memInCallerScope cm base) :
    ∀ {m : SymMemV2} {memState : MemoryState},
      m.evalFrom args base = some memState →
      memInCallerScope cm memState := by
  have hGen : ∀ (m : SymMemV2) (memState : MemoryState),
      m.evalFrom args base = some memState → memInCallerScope cm memState := by
    refine @SymMemV2.rec
      (fun m => ∀ memState, m.evalFrom args base = some memState → memInCallerScope cm memState)
      (fun _ => True)
      (fun _ => True)
      (fun memState hEq => by
        dsimp only [SymMemV2.evalFrom, symTermEvalPack] at hEq
        cases hEq
        exact hBase)
      (fun m ptr pt val ihMem _ _ memState hEq => by
        dsimp only [SymMemV2.evalFrom, symTermEvalPack] at hEq
        change (match m.evalFrom args base with
          | none => none
          | some ms =>
            match ptr.evalFrom args base with
            | none => none
            | some pv =>
              match val.evalFrom args base with
              | none => none
              | some v => valStoreMem? ms pt pv v) = some memState at hEq
        cases hM : m.evalFrom args base with
        | none => rw [hM] at hEq; cases hEq
        | some ms =>
          rw [hM] at hEq
          cases hP : ptr.evalFrom args base with
          | none => rw [hP] at hEq; cases hEq
          | some pVal =>
            rw [hP] at hEq
            cases hV : val.evalFrom args base with
            | none => rw [hV] at hEq; cases hEq
            | some v =>
              rw [hV] at hEq
              dsimp only [valStoreMem?] at hEq
              cases pVal with
              | ptr pv =>
                dsimp only at hEq
                cases hW : writeMemPtrV2 ms pt pv v with
                | error _ => rw [hW] at hEq; cases hEq
                | ok ms' =>
                  rw [hW] at hEq
                  cases hEq
                  exact memInCallerScope_writeMemPtrV2 (ihMem ms hM) hW
              | bool _ | scalar _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
              | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
              | ordering _ | unit | enumVal _ _ | tuple _ | array _
              | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hEq)
      (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) trivial (fun _ _ _ _ => trivial)
  exact fun {m memState} h => hGen m memState h

/-- Every memory state produced by `SymMemV2.eval` satisfies
`memInCallerScope`. -/
theorem symMemEval_callerScope (args : List Val) (cm : CallerMemory) :
    ∀ {m : SymMemV2} {memState : MemoryState},
      m.eval args cm = some memState →
      memInCallerScope cm memState :=
  symMemEvalFrom_callerScope args cm (memInCallerScope_entry cm)

/-! ## 4. Cutpoint Configurations, Errors, and Multi-Branch Trees -/

/-- Modular cutpoint configuration: block entries, mid-block `(block, stmt)`
sites, or callees where `symExecTreeV2` pauses and emits a composable
`.cutBlock` or `.cutCall` leaf. -/
structure SymCutConfigV2 where
  cutBlocks : List BasicBlockId := []
  cutCalls : List DefId := []
  cutSites : List (BasicBlockId × Nat) := []

/-- Empty cutpoint configuration (avoids ambiguous `{}` notation in preflight).
-/
@[expose] def SymCutConfigV2.empty : SymCutConfigV2 := ⟨[], [], []⟩

/-- Error reported fail-closed by `symExecTreeV2`. -/
inductive SymErrV2 where
  | outOfFuel
  | missingBlock (bb : BasicBlockId)
  | unsupportedStmt (stmt : StatementKind)
  | unsupportedTerm (term : TerminatorKind)
  | invalidLocal (lid : LocalId)
  | typeMismatch
  | cleanupReturn

mutual
  /-- Symbolic execution tree emitted by `symExecTreeV2`. -/
  inductive SymTreeV2 where
    /-- Return leaf. `mem` is the final memory; it comes last and defaults to
    `SymMemV2.entry` so that proofs predating symbolic memory can keep
    writing `.ret retTy val obs`. -/
    | ret (retTy : MirTy) (val : SymValV2) (obs : List SymObligationV2)
        (mem : SymMemV2 := SymMemV2.entry)
    | splitBool (cond : SymValV2) (obs : List SymObligationV2)
        (onFalse onTrue : SymTreeV2)
    | splitInt (width : IntWidth) (signed : Bool) (discr : SymValV2)
        (obs : List SymObligationV2) (branches : SymSwitchBranchesV2)
    | assertGuard (cond : SymValV2) (expected : Bool)
        (obs : List SymObligationV2) (next : SymTreeV2)
    | cutBlock (bb : BasicBlockId) (frame : SymFrameV2)
        (obs : List SymObligationV2)
    | cutCall (callee : DefId) (args : List SymValV2) (dst : LocalId)
        (target : BasicBlockId) (frame : SymFrameV2)
        (obs : List SymObligationV2)

  /-- First-order list of integer switch branches terminated by the fallback
  `otherwise` tree (avoids nested `List` recursion inside `SymTreeV2`). -/
  inductive SymSwitchBranchesV2 where
    | nil (otherwise : SymTreeV2)
    | cons (caseBits : BitVec 128) (tree : SymTreeV2)
        (rest : SymSwitchBranchesV2)
end

/-- Verification condition of `SymTreeV2` relative to `(p, q, base, post)` and
`(frame, mem)` cut handlers (`@SymTreeV2.rec`, zero `._unsafe_rec`). -/
@[expose] def SymTreeHoldsV2From (_p : Program) (q : Query)
    (base : MemoryState) (post : TerminalOut → Prop)
    (onCutBlock : BasicBlockId → FrameState → MemoryState → Prop)
    (onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop) :
    SymTreeV2 → Prop :=
  @SymTreeV2.rec
    (fun _ => Prop)
    (fun _ => IntWidth → BitVec 128 → Prop)
    (fun retTy val obs mem =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ (memEnd : MemoryState) (retVal : Val),
        mem.evalFrom q.args base = some memEnd ∧
        val.evalFrom q.args base = some retVal ∧
        refsValidInMem memEnd retTy retVal = true ∧
        spansPairwiseDisjoint (valueAccessSpans memEnd retTy retVal) = true ∧
        post (.returned ⟨retVal, extractCallerMemory q.callerMem memEnd⟩))
    (fun cond obs _ _ ihFalse ihTrue =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ b : Bool,
        cond.evalFrom q.args base = some (.bool b) ∧
        (b = false → ihFalse) ∧
        (b = true → ihTrue))
    (fun width signed discr obs _ ihBranches =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ sv : ScalarVal,
        discr.evalFrom q.args base = some (.scalar sv) ∧
        sv.width = width ∧
        sv.signed = signed ∧
        sv.wf = true ∧
        ihBranches width sv.bits)
    (fun cond expected obs _ ihNext =>
      symObligationsHoldV2From q.args base obs ∧
      cond.evalFrom q.args base = some (.bool expected) ∧
      ihNext)
    (fun bb f obs =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ (memState : MemoryState) (fr : FrameState),
        f.mem.evalFrom q.args base = some memState ∧
        f.concretizeFrom q.args base = some fr ∧
        onCutBlock bb fr memState)
    (fun callee argSvs dst tgt f obs =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ (memState : MemoryState) (argVals : List Val) (fr : FrameState),
        f.mem.evalFrom q.args base = some memState ∧
        evalSymValsV2From q.args base argSvs = some argVals ∧
        f.concretizeFrom q.args base = some fr ∧
        onCutCall callee argVals dst tgt fr memState)
    (fun _ ihOtherwise _ _ => ihOtherwise)
    (fun caseBits _ _ ihTree ihRest w discrBits =>
      if truncateBits w discrBits == truncateBits w caseBits then
        ihTree
      else
        ihRest w discrBits)

/-- Verification condition of `SymTreeV2` starting at
`entryMemoryWithCaller q.callerMem`. -/
abbrev SymTreeHoldsV2 (p : Program) (q : Query)
    (post : TerminalOut → Prop)
    (onCutBlock : BasicBlockId → FrameState → MemoryState → Prop)
    (onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop)
    (tree : SymTreeV2) : Prop :=
  SymTreeHoldsV2From p q (entryMemoryWithCaller q.callerMem) post onCutBlock
    onCutCall tree

/-- Branch-selection predicate corresponding to `SymTreeHoldsV2From` on
`SymSwitchBranchesV2` (`@SymSwitchBranchesV2.rec`, zero `._unsafe_rec`). -/
@[expose] def symSwitchBranchesHoldV2From (_p : Program) (q : Query)
    (base : MemoryState) (post : TerminalOut → Prop)
    (onCutBlock : BasicBlockId → FrameState → MemoryState → Prop)
    (onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop) :
    SymSwitchBranchesV2 → IntWidth → BitVec 128 → Prop :=
  @SymSwitchBranchesV2.rec
    (fun _ => Prop)
    (fun _ => IntWidth → BitVec 128 → Prop)
    (fun retTy val obs mem =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ (memEnd : MemoryState) (retVal : Val),
        mem.evalFrom q.args base = some memEnd ∧
        val.evalFrom q.args base = some retVal ∧
        refsValidInMem memEnd retTy retVal = true ∧
        spansPairwiseDisjoint (valueAccessSpans memEnd retTy retVal) = true ∧
        post (.returned ⟨retVal, extractCallerMemory q.callerMem memEnd⟩))
    (fun cond obs _ _ ihFalse ihTrue =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ b : Bool,
        cond.evalFrom q.args base = some (.bool b) ∧
        (b = false → ihFalse) ∧
        (b = true → ihTrue))
    (fun width signed discr obs _ ihBranches =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ sv : ScalarVal,
        discr.evalFrom q.args base = some (.scalar sv) ∧
        sv.width = width ∧
        sv.signed = signed ∧
        sv.wf = true ∧
        ihBranches width sv.bits)
    (fun cond expected obs _ ihNext =>
      symObligationsHoldV2From q.args base obs ∧
      cond.evalFrom q.args base = some (.bool expected) ∧
      ihNext)
    (fun bb f obs =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ (memState : MemoryState) (fr : FrameState),
        f.mem.evalFrom q.args base = some memState ∧
        f.concretizeFrom q.args base = some fr ∧
        onCutBlock bb fr memState)
    (fun callee argSvs dst tgt f obs =>
      symObligationsHoldV2From q.args base obs ∧
      ∃ (memState : MemoryState) (argVals : List Val) (fr : FrameState),
        f.mem.evalFrom q.args base = some memState ∧
        evalSymValsV2From q.args base argSvs = some argVals ∧
        f.concretizeFrom q.args base = some fr ∧
        onCutCall callee argVals dst tgt fr memState)
    (fun _ ihOtherwise _ _ => ihOtherwise)
    (fun caseBits _ _ ihTree ihRest w discrBits =>
      if truncateBits w discrBits == truncateBits w caseBits then
        ihTree
      else
        ihRest w discrBits)

/-- Branch-selection predicate corresponding to `SymTreeHoldsV2` starting at
`entryMemoryWithCaller q.callerMem`. -/
abbrev symSwitchBranchesHoldV2 (p : Program) (q : Query)
    (post : TerminalOut → Prop)
    (onCutBlock : BasicBlockId → FrameState → MemoryState → Prop)
    (onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop)
    (branches : SymSwitchBranchesV2) (w : IntWidth) (discrBits : BitVec 128) : Prop :=
  symSwitchBranchesHoldV2From p q (entryMemoryWithCaller q.callerMem) post
    onCutBlock onCutCall branches w discrBits

/-- Helper introducing `SymTreeHoldsV2From` at a `.ret ... obs .entry` leaf
when `extractCallerMemory q.callerMem base = q.callerMem`. -/
theorem SymTreeHoldsV2From.ret_entry {p : Program} {q : Query}
    {base : MemoryState} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {retTy : MirTy} {val : SymValV2} {obs : List SymObligationV2}
    {retVal : Val}
    (hObs : symObligationsHoldV2From q.args base obs)
    (hExt : extractCallerMemory q.callerMem base = q.callerMem)
    (hEv : val.evalFrom q.args base = some retVal)
    (hRef : refsValidInMem base retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans base retTy retVal) = true)
    (hPost : post (.returned ⟨retVal, q.callerMem⟩)) :
    SymTreeHoldsV2From p q base post onCutBlock onCutCall
      (.ret retTy val obs .entry) := by
  refine ⟨hObs, base, retVal, rfl, hEv, hRef, hDisj, ?_⟩
  rw [hExt]
  exact hPost

/-- Helper introducing `SymTreeHoldsV2` at a `.ret ... obs .entry` leaf when
`post` expects `q.callerMem` directly (reusing `extractCallerMemory_entry`).
-/
theorem SymTreeHoldsV2.ret_entry {p : Program} {q : Query}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {retTy : MirTy} {val : SymValV2} {obs : List SymObligationV2}
    {retVal : Val}
    (hObs : symObligationsHoldV2 q.args q.callerMem obs)
    (hCM : validCallerMemory q.callerMem = true)
    (hEv : val.evalInMem q.args q.callerMem = some retVal)
    (hRef : refsValidInMem (entryMemoryWithCaller q.callerMem) retTy retVal = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller q.callerMem) retTy retVal) = true)
    (hPost : post (.returned ⟨retVal, q.callerMem⟩)) :
    SymTreeHoldsV2 p q post onCutBlock onCutCall (.ret retTy val obs .entry) :=
  SymTreeHoldsV2From.ret_entry hObs (extractCallerMemory_entry q.callerMem hCM)
    hEv hRef hDisj hPost

/-! ## 5. Ergonomic Evaluation Rewrite Lemmas -/

theorem SymValV2.evalFrom_tuple (args : List Val) (base : MemoryState)
    (svs : List SymValV2) :
    (SymValV2.tuple svs).evalFrom args base =
      match evalSymValsV2From args base svs with
      | some vs => some (.tuple vs)
      | none => none := by
  change (match symValListEvalRaw args base svs with
    | some vs => some (Val.tuple vs)
    | none => none) = _
  rw [listSymVal_evalRaw_eq]
  rfl

theorem SymValV2.evalInMem_tuple (args : List Val) (cm : CallerMemory)
    (svs : List SymValV2) :
    (SymValV2.tuple svs).evalInMem args cm =
      match evalSymValsV2InMem args cm svs with
      | some vs => some (.tuple vs)
      | none => none :=
  SymValV2.evalFrom_tuple args (entryMemoryWithCaller cm) svs

theorem SymValV2.evalFrom_structVal (args : List Val) (base : MemoryState)
    (ty : MirTy) (svs : List SymValV2) :
    (SymValV2.structVal ty svs).evalFrom args base =
      match evalSymValsV2From args base svs with
      | some vs => some (.tuple vs)
      | none => none := by
  change (match symValListEvalRaw args base svs with
    | some vs => some (Val.tuple vs)
    | none => none) = _
  rw [listSymVal_evalRaw_eq]
  rfl

theorem SymValV2.evalInMem_structVal (args : List Val) (cm : CallerMemory)
    (ty : MirTy) (svs : List SymValV2) :
    (SymValV2.structVal ty svs).evalInMem args cm =
      match evalSymValsV2InMem args cm svs with
      | some vs => some (.tuple vs)
      | none => none :=
  SymValV2.evalFrom_structVal args (entryMemoryWithCaller cm) ty svs

theorem SymValV2.evalFrom_array (args : List Val) (base : MemoryState)
    (svs : List SymValV2) :
    (SymValV2.array svs).evalFrom args base =
      match evalSymValsV2From args base svs with
      | some vs => some (.array vs)
      | none => none := by
  change (match symValListEvalRaw args base svs with
    | some vs => some (Val.array vs)
    | none => none) = _
  rw [listSymVal_evalRaw_eq]
  rfl

theorem SymValV2.evalInMem_array (args : List Val) (cm : CallerMemory)
    (svs : List SymValV2) :
    (SymValV2.array svs).evalInMem args cm =
      match evalSymValsV2InMem args cm svs with
      | some vs => some (.array vs)
      | none => none :=
  SymValV2.evalFrom_array args (entryMemoryWithCaller cm) svs

theorem SymValV2.evalFrom_load (args : List Val) (base : MemoryState)
    (m : SymMemV2) (ptr : SymValV2) (pt : MirTy) :
    (SymValV2.load m ptr pt).evalFrom args base =
      match m.evalFrom args base with
      | none => none
      | some ms =>
        match ptr.evalFrom args base with
        | none => none
        | some pv => valLoadMem? ms pt pv := rfl

theorem SymValV2.evalInMem_load (args : List Val) (cm : CallerMemory)
    (m : SymMemV2) (ptr : SymValV2) (pt : MirTy) :
    (SymValV2.load m ptr pt).evalInMem args cm =
      match m.eval args cm with
      | none => none
      | some ms =>
        match ptr.evalInMem args cm with
        | none => none
        | some pv => valLoadMem? ms pt pv := rfl

theorem SymMemV2.evalFrom_store (args : List Val) (base : MemoryState)
    (m : SymMemV2) (ptr : SymValV2) (pt : MirTy) (val : SymValV2) :
    (SymMemV2.store m ptr pt val).evalFrom args base =
      match m.evalFrom args base with
      | none => none
      | some ms =>
        match ptr.evalFrom args base with
        | none => none
        | some pv =>
          match val.evalFrom args base with
          | none => none
          | some v => valStoreMem? ms pt pv v := rfl

theorem SymMemV2.eval_store (args : List Val) (cm : CallerMemory)
    (m : SymMemV2) (ptr : SymValV2) (pt : MirTy) (val : SymValV2) :
    (SymMemV2.store m ptr pt val).eval args cm =
      match m.eval args cm with
      | none => none
      | some ms =>
        match ptr.evalInMem args cm with
        | none => none
        | some pv =>
          match val.evalInMem args cm with
          | none => none
          | some v => valStoreMem? ms pt pv v := rfl

end Anneal.MirSymExec.V2

end
