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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp.Core
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.Reflection
public import Anneal.MirWp.V2Memory.Core

public section

/-!
# Profile v2 `refValidInMem` internal classifiers and case-split equations. (`Anneal.MirWp.V2Memory.RefValidCore`)
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics
open V2Memory.Internal

namespace V2Memory.Internal
@[expose] noncomputable def v2IsIntMirTy : MirTy → Bool
  | .int _ _ => true
  | .bool | .unit | .never | .char | .str | .ordering | .enum _
  | .rawPtr _ _ | .ref _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _
  | .recAdt _ _
  | .recSelf _
  | .adtEnum _ _
  | .nonZero _ _
  | .float _
  | .simd _ _ _ | .dynTrait _
  | .dynMetadata _
  | .unsupported
  | .fmtFormatter
  | .fnDef _
  | .fnPtr _
  | .union_ _ _
  | .unsafeCell _
  | .atomic _ => false

@[expose] noncomputable def isStrTy : MirTy → Bool
  | .str => true
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .rawPtr _ _ | .ref _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _
  | .recAdt _ _
  | .recSelf _
  | .adtEnum _ _
  | .nonZero _ _
  | .float _
  | .simd _ _ _ | .dynTrait _
  | .dynMetadata _
  | .unsupported
  | .fmtFormatter
  | .fnDef _
  | .fnPtr _
  | .union_ _ _
  | .unsafeCell _
  | .atomic _ => false

@[expose] noncomputable def isSharedIntRef : MirTy → Bool
  | .ref .shared pt => v2IsIntMirTy pt
  | .ref .mut _
  | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
  | .enum _ | .rawPtr _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _
  | .recAdt _ _
  | .recSelf _
  | .adtEnum _ _
  | .nonZero _ _
  | .float _
  | .simd _ _ _ | .dynTrait _
  | .dynMetadata _
  | .unsupported
  | .fmtFormatter
  | .fnDef _
  | .fnPtr _
  | .union_ _ _
  | .unsafeCell _
  | .atomic _ => false

@[expose] noncomputable def isSharedStrRef : MirTy → Bool
  | .ref .shared pt => isStrTy pt
  | .ref .mut _
  | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
  | .enum _ | .rawPtr _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _
  | .recAdt _ _
  | .recSelf _
  | .adtEnum _ _
  | .nonZero _ _
  | .float _
  | .simd _ _ _ | .dynTrait _
  | .dynMetadata _
  | .unsupported
  | .fmtFormatter
  | .fnDef _
  | .fnPtr _
  | .union_ _ _
  | .unsafeCell _
  | .atomic _ => false

@[expose] noncomputable def isRefOrStrTy : MirTy → Bool
  | .ref _ _ => true
  | .str => true
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .rawPtr _ _ | .slice _ | .rangeTo _ | .rangeFrom _ | .range _
  | .option _ | .tuple _ | .array _ _ | .vec _ | .box _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .adtEnum _ _
  | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => false

@[expose] noncomputable def isSliceTy : MirTy → Bool
  | .slice _ => true
  | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
  | .enum _ | .rawPtr _ _ | .ref _ _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _
  | .recAdt _ _
  | .recSelf _
  | .adtEnum _ _
  | .nonZero _ _
  | .float _
  | .simd _ _ _ | .dynTrait _
  | .dynMetadata _
  | .unsupported
  | .fmtFormatter
  | .fnDef _
  | .fnPtr _
  | .union_ _ _
  | .unsafeCell _
  | .atomic _ => false

@[expose] noncomputable def isPtrOrSliceVal : Val → Bool
  | .ptr _ => true
  | .slicePtr _ _ => true
  | .scalar _ | .bool _ | .char _ | .ordering _ | .unit | .enumVal _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .tuple _
  | .array _ | .vec _ _ _ | .boxPtr _ _ | .bytes _ | .adtVal _ _
  | .dynPtr _ _ | .dynMeta _ => false

@[expose] noncomputable def isDynPtrVal : Val → Bool
  | .dynPtr _ _ => true
  | .ptr _ | .slicePtr _ _ | .scalar _ | .bool _ | .char _ | .ordering _
  | .unit | .enumVal _ _ | .rangeTo _ | .rangeFrom _ | .range _ _
  | .optionVal _ | .tuple _ | .array _ | .vec _ _ _ | .boxPtr _ _ | .bytes _
  | .adtVal _ _ | .dynMeta _ => false

@[expose] noncomputable def isDynTraitTy : MirTy → Bool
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

@[expose] noncomputable def isDirectCellOrAtomic : MirTy → Bool
  | .unsafeCell _ | .atomic _ => true
  | .bool | .int _ _ | .nonZero _ _ | .float _ | .unit | .never | .char
  | .ordering | .enum _ | .ref _ _ | .rawPtr _ _ | .slice _ | .str
  | .array _ _ | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _
  | .option _ | .tuple _ | .struct_ _ _ | .recAdt _ _ | .recSelf _
  | .adtEnum _ _ | .dynTrait _ | .dynMetadata _ | .unsupported
  | .simd _ _ _ | .fmtFormatter | .union_ _ _ | .fnDef _ | .fnPtr _ => false

theorem bool_false_ne_true : false ≠ true := Bool.noConfusion

theorem eq_dynPtr_of_isDynPtrVal {v : Val} :
    isDynPtrVal v = true → ∃ p vt, v = .dynPtr p vt := by
  cases v with
  | dynPtr p vt => intro _; exact ⟨p, vt, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

theorem eq_dynTrait_of_isDynTraitTy {t : MirTy} :
    isDynTraitTy t = true → ∃ tid, t = .dynTrait tid := by
  cases t with
  | dynTrait tid => intro _; exact ⟨tid, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

theorem eq_ptr_or_slicePtr_of_isPtrOrSliceVal {v : Val} :
    isPtrOrSliceVal v = true →
    (∃ p, v = .ptr p) ∨ (∃ p len, v = .slicePtr p len) := by
  cases v with
  | ptr p => intro _; exact Or.inl ⟨p, rfl⟩
  | slicePtr p len => intro _; exact Or.inr ⟨p, len, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

theorem eq_slice_of_isSliceTy {t : MirTy} :
    isSliceTy t = true → ∃ elem, t = .slice elem := by
  cases t with
  | slice elem => intro _; exact ⟨elem, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

theorem eq_int_of_isIntMirTy {t : MirTy} :
    v2IsIntMirTy t = true → ∃ w s, t = .int w s := by
  cases t with
  | int w s => intro _; exact ⟨w, s, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

theorem eq_ref_or_str_of_isRefOrStrTy {t : MirTy} :
    isRefOrStrTy t = true → t = .str ∨ ∃ rm rpt, t = .ref rm rpt := by
  cases t with
  | str => intro _; exact Or.inl rfl
  | ref rm rpt => intro _; exact Or.inr ⟨rm, rpt, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

theorem eq_fmtFormatter_of_beq {t : MirTy} :
    MirTy.beq t .fmtFormatter = true → t = .fmtFormatter := by
  cases t with
  | fmtFormatter => intro _; rfl
  | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _
  | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _ | union_ _ _ | recAdt _ _
  | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | unsupported =>
    exact Function.comp False.elim bool_false_ne_true

theorem eq_shared_int_ref_of_isSharedIntRef {rm : Mutability}
    {rpt : MirTy} :
    isSharedIntRef (.ref rm rpt) = true →
    rm = .shared ∧ ∃ w s, rpt = .int w s := by
  cases rm with
  | «mut» => exact Function.comp False.elim bool_false_ne_true
  | shared =>
    cases rpt with
    | int w s => intro _; exact ⟨rfl, w, s, rfl⟩
    | _ => exact Function.comp False.elim bool_false_ne_true

theorem eq_str_of_isStrTy {t : MirTy} :
    isStrTy t = true → t = .str := by
  cases t with
  | str => intro _; rfl
  | _ => exact Function.comp False.elim bool_false_ne_true

theorem eq_shared_str_ref_of_isSharedStrRef {rm : Mutability}
    {rpt : MirTy} :
    isSharedStrRef (.ref rm rpt) = true →
    rm = .shared ∧ rpt = .str := by
  cases rm with
  | «mut» => exact Function.comp False.elim bool_false_ne_true
  | shared =>
    cases rpt with
    | str => intro _; exact ⟨rfl, rfl⟩
    | _ => exact Function.comp False.elim bool_false_ne_true

@[expose] noncomputable def sliceNonIntBody (m : MemoryState) (isMut : Bool)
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

@[expose] noncomputable def refPtrBody (m : MemoryState) (reqMut : Mutability)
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

@[expose] noncomputable def refNestedRefBody (m : MemoryState)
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

theorem refValidInMem_slice_int_eq (m : MemoryState)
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

theorem refValidInMem_slice_nonint_eq (m : MemoryState)
    (reqMut : Mutability) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (hNotInt : v2IsIntMirTy elem = false) :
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

theorem refValidInMem_other_val_err (m : MemoryState)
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

theorem refValidInMem_dynPtr_nonDyn_err (m : MemoryState)
    (reqMut : Mutability) (pointee : MirTy) (p : PtrVal) (vt : Nat)
    (hNotDyn : isDynTraitTy pointee = false) :
    refValidInMem m reqMut pointee (.dynPtr p vt) = .error .unsupported := by
  cases pointee with
  | dynTrait _ => cases hNotDyn
  | ref rm rpt => cases rm <;> (cases rpt <;> rfl)
  | _ => rfl

theorem refValidInMem_ptr_eq (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (p : PtrVal) (hNotRS : isRefOrStrTy pointee = false)
    (hNotFmt : MirTy.beq pointee .fmtFormatter = false := by rfl) :
    refValidInMem m reqMut pointee (.ptr p) =
      refPtrBody m reqMut pointee p := by
  cases pointee with
  | ref _ _ => cases hNotRS
  | str => cases hNotRS
  | fmtFormatter => cases hNotFmt
  | _ => rfl

theorem refValidInMem_nestedRef_eq (m : MemoryState)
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
end V2Memory.Internal

end Anneal.MirWp

end
