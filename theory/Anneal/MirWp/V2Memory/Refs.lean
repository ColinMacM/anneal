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
public import Anneal.MirWp.V2Memory.RefValidCore

public section

/-!
# Profile v2 reference validity, caller-memory stay/disjointness, byte read/write bounds, and `checkValV2`/`checkArgsMatchV2`. (`Anneal.MirWp.V2Memory.Refs`)
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics
open V2Memory.Internal

private theorem refValidInMem_mut_ref_or_str_ptr_err (m : MemoryState)
    (pointee : MirTy) (p : PtrVal) (hRS : isRefOrStrTy pointee = true) :
    refValidInMem m .mut pointee (.ptr p) = .error .unsupported := by
  cases pointee with
  | str => rfl
  | ref rm rpt =>
    cases rm with
    | «mut» => cases rpt <;> rfl
    | shared => cases rpt <;> rfl
  | _ => cases hRS

private theorem refValidInMem_mut_nonSlice_nonStr_slicePtr_err (m : MemoryState)
    (pointee : MirTy) (p : PtrVal) (len : UInt64)
    (hNot : isSliceTy pointee = false) (hNotStr : isStrTy pointee = false) :
    refValidInMem m .mut pointee (.slicePtr p len) = .error .unsupported := by
  cases pointee with
  | slice _ => cases hNot
  | str => cases hNotStr
  | ref rm rpt => cases rm <;> (cases rpt <;> rfl)
  | _ => rfl

private theorem refChunksValidWith_mono
    {f1 f2 : List AllocByte → Except FaultKind Unit}
    (hf : ∀ bs, f1 bs = .ok () → f2 bs = .ok ()) (chunkSize : Nat) :
    ∀ (n : Nat) (bs : List AllocByte),
      refChunksValidWith f1 chunkSize n bs = .ok () →
      refChunksValidWith f2 chunkSize n bs = .ok ()
  | 0, _, _ => rfl
  | n + 1, bs, h => by
    unfold refChunksValidWith at h; unfold refChunksValidWith
    cases h1 : f1 (bs.take chunkSize) with
    | error k => rw [h1] at h; cases h
    | ok u =>
      cases u; rw [h1] at h
      rw [hf _ h1]
      exact refChunksValidWith_mono hf chunkSize n _ h

mutual
  private theorem refPointeeBytesValidV2_shared_of_mut {m : MemoryState}
      {vis : List AllocId} :
      ∀ (ty : MirTy) (bs : List AllocByte),
        refPointeeBytesValidV2 m true vis ty bs = .ok () →
        refPointeeBytesValidV2 m false vis ty bs = .ok ()
    | .unsafeCell _, _, _ => rfl
    | .atomic _, _, _ => rfl
    | .struct_ l fs, bs, h => by
      dsimp only [refPointeeBytesValidV2] at h; dsimp only [refPointeeBytesValidV2]
      cases hU : tyContainsUnsafeCellOrAtomic (.struct_ l fs) with
      | false =>
        rw [hU, ite_bool_true (rfl : (!false) = true)] at h
        rw [ite_bool_true (rfl : (!false) = true)]
        cases hD : decodeValV2 profileV2TargetEndian (.struct_ l fs) bs with
        | error k => rw [hD] at h; cases h
        | ok o =>
          rw [hD] at h
          cases o with
          | none => cases h
          | some d => exact recOwnedValidFromV2_shared_of_mut h
      | true =>
        rw [hU, ite_bool_false (rfl : (!true) = false)] at h
        rw [ite_bool_false (rfl : (!true) = false)]
        exact refStructFieldsValidV2_shared_of_mut bs l.fieldOffsets fs h
    | .array elem len, bs, h => by
      dsimp only [refPointeeBytesValidV2] at h; dsimp only [refPointeeBytesValidV2]
      cases hU : tyContainsUnsafeCellOrAtomic elem with
      | false =>
        rw [hU, ite_bool_true (rfl : (!false) = true)] at h
        rw [ite_bool_true (rfl : (!false) = true)]
        cases hD : decodeValV2 profileV2TargetEndian (.array elem len) bs with
        | error k => rw [hD] at h; cases h
        | ok o =>
          rw [hD] at h
          cases o with
          | none => cases h
          | some d => exact recOwnedValidFromV2_shared_of_mut h
      | true =>
        rw [ite_bool_false (rfl : (!true) = false)]
    | .recAdt id defn, bs, h => by
      dsimp only [refPointeeBytesValidV2] at h; dsimp only [refPointeeBytesValidV2]
      cases hU : tyContainsUnsafeCellOrAtomic (.recAdt id defn) with
      | false =>
        rw [hU, ite_bool_true (rfl : (!false) = true)] at h
        rw [ite_bool_true (rfl : (!false) = true)]
        cases hD : decodeValV2 profileV2TargetEndian (.recAdt id defn) bs with
        | error k => rw [hD] at h; cases h
        | ok o =>
          rw [hD] at h
          cases o with
          | none => cases h
          | some d => exact recOwnedValidFromV2_shared_of_mut h
      | true =>
        rw [hU, ite_bool_false (rfl : (!true) = false)] at h
        rw [ite_bool_false (rfl : (!true) = false)]
        exact refPointeeBytesValidV2_shared_of_mut defn bs h
    | .bool, bs, h | .int _ _, bs, h | .unit, bs, h | .never, bs, h
    | .char, bs, h | .ordering, bs, h | .enum _, bs, h | .tuple _, bs, h
    | .ref _ _, bs, h | .rawPtr _ _, bs, h | .slice _, bs, h | .str, bs, h
    | .vec _, bs, h | .box _, bs, h | .rangeTo _, bs, h | .rangeFrom _, bs, h
    | .range _, bs, h | .option _, bs, h | .union_ _ _, bs, h
    | .recSelf _, bs, h | .adtEnum _ _, bs, h | .nonZero _ _, bs, h
    | .float _, bs, h | .dynTrait _, bs, h | .dynMetadata _, bs, h
    | .fmtFormatter, bs, h | .simd _ _ _, bs, h | .fnDef _, bs, h
    | .fnPtr _, bs, h | .unsupported, bs, h => by
      dsimp only [refPointeeBytesValidV2] at h; dsimp only [refPointeeBytesValidV2]
      cases hU : tyContainsUnsafeCellOrAtomic _ with
      | true => rw [ite_bool_true rfl]
      | false =>
        rw [hU, ite_bool_false rfl] at h
        rw [ite_bool_false rfl]
        cases hD : decodeValV2 profileV2TargetEndian _ bs with
        | error k => rw [hD] at h; cases h
        | ok o =>
          rw [hD] at h
          cases o with
          | none => cases h
          | some d => exact recOwnedValidFromV2_shared_of_mut h

  private theorem refStructFieldsValidV2_shared_of_mut {m : MemoryState}
      {vis : List AllocId} (bs : List AllocByte) :
      ∀ (offs : List Nat) (fs : List MirTy),
        refStructFieldsValidV2 m true vis bs offs fs = .ok () →
        refStructFieldsValidV2 m false vis bs offs fs = .ok ()
    | [], [], _ => rfl
    | off :: offs, f :: fs, h => by
      dsimp only [refStructFieldsValidV2] at h; dsimp only [refStructFieldsValidV2]
      cases hL : layoutOfTyV2 f with
      | none => rw [hL] at h; cases h
      | some fLay =>
        rw [hL] at h; dsimp only at h; dsimp only
        cases h1 : refPointeeBytesValidV2 m true vis f
            ((bs.drop off).take fLay.size) with
        | error k => rw [h1] at h; cases h
        | ok u =>
          cases u; rw [h1] at h
          rw [refPointeeBytesValidV2_shared_of_mut f _ h1]
          exact refStructFieldsValidV2_shared_of_mut bs offs fs h
    | [], _ :: _, h => by cases h
    | _ :: _, [], h => by cases h
end

private theorem sliceNonIntBody_shared_of_mut
    {m : MemoryState} {elem : MirTy} {lay : LayoutData} {p : PtrVal}
    {len : UInt64}
    (h2 : sliceNonIntBody m (Mutability.beq .mut .mut) elem lay p len = .ok ()) :
    sliceNonIntBody m (Mutability.beq .shared .mut) elem lay p len = .ok () := by
  unfold sliceNonIntBody at h2; unfold sliceNonIntBody
  let ⟨hInh, hRest⟩ := ite_err_eq_ok h2
  rw [ite_bool_false hInh]
  cases hS : sliceRefRawCheck m (Mutability.beq .mut .mut) lay.size lay.alignLog2 p len with
  | error k => rw [hS] at hRest; cases hRest
  | ok optAlloc =>
    rw [hS] at hRest
    rw [show Mutability.beq .shared .mut = false from rfl,
      sliceRefRawCheck_shared_of_mut hS]
    dsimp only at hRest; dsimp only
    cases hZ : (Nat.beq len.toNat 0 || Nat.beq lay.size 0) with
    | true => rfl
    | false =>
      rw [hZ, ite_bool_false rfl] at hRest; rw [ite_bool_false rfl]
      cases optAlloc with
      | none => cases hRest
      | some a =>
        dsimp only at hRest; dsimp only
        cases hU : tyContainsUnsafeCellOrAtomic elem with
        | true =>
          rw [hU, ite_bool_true rfl] at hRest
          rw [ite_bool_true rfl]
          cases hD : isDirectCellOrAtomic elem with
          | true => rw [ite_bool_true rfl]
          | false =>
            rw [hD, ite_bool_false rfl] at hRest
            rw [ite_bool_false rfl]
            rw [show Mutability.beq .mut .mut = true from rfl] at hRest
            exact refChunksValidWith_mono
              (fun bs hb => refPointeeBytesValidV2_shared_of_mut _ bs hb)
              lay.size len.toNat _ hRest
        | false =>
          rw [hU, ite_bool_false rfl] at hRest
          rw [ite_bool_false rfl]
          cases hV : validateSliceElemsV2 elem a.bytes lay.size
              p.offsetBytes.toNat len.toNat with
          | error k => rw [hV] at hRest; cases hRest
          | ok u =>
            cases u; rw [hV] at hRest; dsimp only at hRest; dsimp only
            cases hH : tyHasHeapHandleV2 elem with
            | false => rfl
            | true =>
              rw [hH, ite_bool_false (rfl : (!true) = false)] at hRest
              rw [ite_bool_false (rfl : (!true) = false)]
              cases hE : decodeElemsV2 elem a.bytes lay.size
                  p.offsetBytes.toNat len.toNat with
              | error k => rw [hE] at hRest; cases hRest
              | ok vs =>
                rw [hE, show Mutability.beq .mut .mut = true from rfl] at hRest
                dsimp only at hRest; dsimp only
                cases hA : recAllValsV2
                    (fun vis v => recOwnedValidAtV2 m true
                      (m.allocations.length + 2) vis elem v)
                    [a.allocId] vs with
                | error k => rw [hA] at hRest; cases hRest
                | ok vis' =>
                  rw [recAllValsV2_mono
                    (fun vis v r hv => recOwnedValidAtV2_shared_of_mut _ vis elem v r hv)
                    [a.allocId] vs vis' hA]

private theorem sharedRefPtrValidInMem_shared_of_mut
    {m : MemoryState} {pointee : MirTy} {p : PtrVal}
    (h : sharedRefPtrValidInMem m .mut pointee p = .ok ()) :
    sharedRefPtrValidInMem m .shared pointee p = .ok () := by
  unfold sharedRefPtrValidInMem at h; unfold sharedRefPtrValidInMem
  cases hLay : layoutOfTyV2 pointee with
  | none => rw [hLay] at h; cases h
  | some lay =>
    cases hAid : p.allocId with
    | none => rw [hLay, hAid] at h; cases h
    | some aid =>
      rw [hLay, hAid] at h; dsimp only at h; dsimp only
      cases hFind : findAllocation aid m.allocations with
      | none => rw [hFind] at h; dsimp only at h; cases h
      | some a =>
        rw [hFind] at h; dsimp only at h; dsimp only
        let ⟨hG, h1⟩ := ite_err_eq_ok h
        let ⟨_, h2⟩ := ite_err_eq_ok h1
        rw [ite_bool_false hG,
          ite_bool_false (rfl : (Mutability.beq .shared .mut && Nat.blt 0 lay.size &&
            !Mutability.beq a.mutability .mut) = false)]
        exact h2

private theorem refPtrBody_shared_of_mut
    {m : MemoryState} {pointee : MirTy} {p : PtrVal}
    (h : refPtrBody m .mut pointee p = .ok ()) :
    refPtrBody m .shared pointee p = .ok () := by
  unfold refPtrBody at h; unfold refPtrBody
  cases hSup : (!isSupportedV2PointeeTy pointee && !isOwnedDataTyV2 pointee)
  case true =>
    rw [hSup, ite_bool_true rfl] at h; rw [ite_bool_true rfl]
    cases hSh : (isSharedRefStructOrEnumTy pointee || isMutRefOnlyStructTyV2 pointee) with
    | false => rw [hSh, ite_bool_false rfl] at h; cases h
    | true =>
      rw [hSh, ite_bool_true rfl] at h; rw [ite_bool_true rfl]
      exact sharedRefPtrValidInMem_shared_of_mut h
  rw [hSup, ite_bool_false rfl] at h; rw [ite_bool_false rfl]
  have h0 := h
  cases hLay : layoutOfTyV2 pointee with
  | none => rw [hLay] at h0; dsimp only at h0; cases h0
  | some lay =>
    rw [hLay] at h0; dsimp only at h0; dsimp only
    cases hAid : p.allocId with
    | none =>
      rw [hAid] at h0; dsimp only at h0; dsimp only
      have ⟨hN1, h01⟩ := ite_err_eq_ok h0
      have ⟨hN2, h02⟩ := ite_err_eq_ok h01
      rw [ite_bool_false hN1, ite_bool_false hN2]
      cases hU : tyContainsUnsafeCellOrAtomic pointee with
      | true =>
        rw [hU, ite_bool_true rfl] at h02
        rw [ite_bool_true rfl]
        exact refPointeeBytesValidV2_shared_of_mut pointee [] h02
      | false =>
        rw [hU, ite_bool_false rfl] at h02
        rw [ite_bool_false rfl]
        cases hD : decodeValV2 profileV2TargetEndian pointee [] with
        | error k => rw [hD] at h02; cases h02
        | ok o =>
          rw [hD] at h02
          cases o with
          | none => cases h02
          | some decVal => exact ownedValidInMem_shared_of_mut pointee decVal h02
    | some aid =>
      rw [hAid] at h0; dsimp only at h0; dsimp only
      cases hFind : findAllocation aid m.allocations with
      | none => rw [hFind] at h0; dsimp only at h0; cases h0
      | some a =>
        rw [hFind] at h0; dsimp only at h0; dsimp only
        let ⟨hG, h3⟩ := ite_err_eq_ok h0
        let ⟨_, h4⟩ := ite_err_eq_ok h3
        rw [ite_bool_false hG,
          ite_bool_false (rfl : (Mutability.beq .shared .mut && Nat.blt 0 lay.size &&
            !Mutability.beq a.mutability .mut) = false)]
        cases hU : tyContainsUnsafeCellOrAtomic pointee with
        | true =>
          rw [hU, ite_bool_true rfl] at h4
          rw [ite_bool_true rfl]
          exact refPointeeBytesValidV2_shared_of_mut pointee
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) h4
        | false =>
          rw [hU, ite_bool_false rfl] at h4
          rw [ite_bool_false rfl]
          cases hD : decodeValV2 profileV2TargetEndian pointee
              ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
          | error k => rw [hD] at h4; cases h4
          | ok o =>
            rw [hD] at h4
            cases o with
            | none => cases h4
            | some decVal => exact recOwnedValidFromV2_shared_of_mut h4

/-- Weaken `&mut T` / `&mut [T]` `refValidInMem` to shared `&T` / `&[T]`. -/
theorem refValid_shared_of_mut {m : MemoryState} {pointee : MirTy} {v : Val}
    (h : refValidInMem m .mut pointee v = .ok ())
    (hNotFmt : MirTy.beq pointee .fmtFormatter = false := by rfl) :
    refValidInMem m .shared pointee v = .ok () := by
  cases hPS : isPtrOrSliceVal v with
  | false =>
    cases hDP : isDynPtrVal v with
    | false =>
      rw [refValidInMem_other_val_err m .mut pointee v hPS hDP] at h; cases h
    | true =>
      let ⟨p, vt, hV⟩ := eq_dynPtr_of_isDynPtrVal hDP
      subst hV
      cases hDT : isDynTraitTy pointee with
      | false =>
        rw [refValidInMem_dynPtr_nonDyn_err m .mut pointee p vt hDT] at h; cases h
      | true =>
        let ⟨tid, hPt⟩ := eq_dynTrait_of_isDynTraitTy hDT
        subst hPt
        exact h
  | true =>
    cases eq_ptr_or_slicePtr_of_isPtrOrSliceVal hPS with
    | inl hPtr =>
      let ⟨p, hp⟩ := hPtr
      subst hp
      cases hRS : isRefOrStrTy pointee with
      | true =>
        rw [refValidInMem_mut_ref_or_str_ptr_err m pointee p hRS] at h; cases h
      | false =>
        rw [refValidInMem_ptr_eq m .mut pointee p hRS hNotFmt] at h
        rw [refValidInMem_ptr_eq m .shared pointee p hRS hNotFmt]
        exact refPtrBody_shared_of_mut h
    | inr hSp =>
      let ⟨p, len, hsp⟩ := hSp
      subst hsp
      cases hSl : isSliceTy pointee with
      | false =>
        cases hSt : isStrTy pointee with
        | true =>
          have hPt := eq_str_of_isStrTy hSt
          subst hPt
          unfold refValidInMem at h
          unfold refValidInMem
          dsimp only [Mutability.beq] at h
          dsimp only [Mutability.beq]
          cases hS : sliceFromRawPartsCheck m true 1 0 p len with
          | error k => rw [hS] at h; cases h
          | ok _ => rw [sliceCheck_shared_of_mut hS]
        | false =>
          rw [refValidInMem_mut_nonSlice_nonStr_slicePtr_err m pointee p len hSl hSt] at h
          cases h
      | true =>
        let ⟨elem, helem⟩ := eq_slice_of_isSliceTy hSl
        subst helem
        cases hInt : v2IsIntMirTy elem with
        | true =>
          let ⟨w, s, hws⟩ := eq_int_of_isIntMirTy hInt
          subst hws
          rw [refValidInMem_slice_int_eq m .mut w s p len] at h
          rw [refValidInMem_slice_int_eq m .shared w s p len]
          let ⟨hSz, h1⟩ := ite_err_eq_ok h
          rw [ite_bool_false hSz]
          cases hLay : layoutOfTyV2 (.int w s) with
          | none => rw [hLay] at h1; cases h1
          | some lay =>
            rw [hLay] at h1; dsimp only at h1; dsimp only
            cases hS : sliceFromRawPartsCheck m (Mutability.beq .mut .mut)
                lay.size lay.alignLog2 p len with
            | error k => rw [hS] at h1; cases h1
            | ok _ =>
              rw [hS] at h1
              have hSm : Mutability.beq .shared .mut = false := rfl
              rw [hSm, sliceCheck_shared_of_mut hS]
        | false =>
          rw [refValidInMem_slice_nonint_eq m .mut elem p len hInt] at h
          rw [refValidInMem_slice_nonint_eq m .shared elem p len hInt]
          have hMutF : (isSharedRefStructOrEnumTy elem && Mutability.beq .mut .shared) = false := by
            simp [Mutability.beq]
          rw [ite_bool_false hMutF] at h
          let ⟨hSz, h1⟩ := ite_err_eq_ok h
          rw [ite_bool_false hSz]
          cases hLay : layoutOfTyV2 elem with
          | none => rw [hLay] at h1; cases h1
          | some lay =>
            rw [hLay] at h1; dsimp only at h1; dsimp only
            exact sliceNonIntBody_shared_of_mut h1

/-- Lift `refValidInMem` into boolean `refsValidInMem`. -/
theorem refsValidInMem_of_refValid {m : MemoryState} {reqMut : Mutability}
    {pt : MirTy} {v : Val}
    (h : refValidInMem m reqMut pt v = .ok ()) :
    refsValidInMem m (.ref reqMut pt) v = true := by
  cases v <;>
    (change (match refValidInMem m reqMut pt _ with
      | .ok () => true
      | .error _ => false) = true
     rw [h])

/-- `sliceElemsValidV2` over the `count * elemSize` bytes at `off` implies
`validateSliceElemsV2` at `off`: both decode the same `count` elements. -/
theorem validateSliceElemsV2_of_sliceElemsValidV2 {elem : MirTy}
    {elemSize : Nat} (bs : List AllocByte) :
    ∀ (count off : Nat),
      sliceElemsValidV2 elem elemSize count
          ((bs.drop off).take (count * elemSize)) = .ok () →
      validateSliceElemsV2 elem bs elemSize off count = .ok ()
  | 0, _, _ => rfl
  | n + 1, off, h => by
    have hMul : (n + 1) * elemSize = n * elemSize + elemSize := by
      rw [Nat.add_mul, Nat.one_mul]
    have hTake : ((bs.drop off).take ((n + 1) * elemSize)).take elemSize =
        (bs.drop off).take elemSize :=
      list_take_take_le _ _ _ (by rw [hMul]; exact Nat.le_add_left _ _)
    have hDrop : ((bs.drop off).take ((n + 1) * elemSize)).drop elemSize =
        (bs.drop (off + elemSize)).take (n * elemSize) := by
      rw [list_take_drop, list_drop_drop, hMul, Nat.add_sub_cancel]
    unfold sliceElemsValidV2 at h
    first | dsimp only at h | refine ?_
    rw [hTake, hDrop] at h
    unfold validateSliceElemsV2
    first | dsimp only | refine ?_
    cases hD : decodeValV2 profileV2TargetEndian elem
        ((bs.drop off).take elemSize) with
    | error k => rw [hD] at h; cases h
    | ok o =>
      rw [hD] at h
      cases o with
      | none => cases h
      | some _ =>
        exact validateSliceElemsV2_of_sliceElemsValidV2 bs n (off + elemSize) h

/-- A pointer valid for a zero-capacity buffer passes `sliceRefRawCheck` for
a slice that spans no bytes. -/
theorem sliceRefRawCheck_of_zeroCap {m : MemoryState} {isMut : Bool}
    {elemSize alignLog2 : Nat} {p : PtrVal} {len : UInt64}
    (hZ : len.toNat * elemSize = 0)
    (h : zeroCapPtrValidInMem m alignLog2 p = .ok ()) :
    ∃ o, sliceRefRawCheck m isMut elemSize alignLog2 p len = .ok o := by
  revert h
  unfold zeroCapPtrValidInMem sliceRefRawCheck
  dsimp only
  rw [hZ]
  cases p.allocId with
  | none =>
    dsimp only
    cases Nat.beq p.offsetBytes.toNat 0 <;>
      cases Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 alignLog2)) 0 <;>
      intro h <;> first | exact ⟨_, rfl⟩ | cases h
  | some aid =>
    dsimp only
    cases findAllocation aid m.allocations with
    | none => intro h; cases h
    | some a =>
      dsimp only
      cases a.live <;> cases isInBounds a p.offsetBytes.toNat 0 <;>
        cases isAligned a p.offsetBytes.toNat alignLog2 <;> cases isMut <;>
        cases Mutability.beq a.mutability .mut <;>
        intro h <;> first | exact ⟨_, rfl⟩ | cases h

/-- A valid heap buffer of `len` elements of a sized, inhabited type `elem`
that is not an integer is a valid slice reference of length `len`, also when
the padding of its elements is uninitialized, provided that the elements' own
heap buffers are valid (and do not alias the slice backing allocation) when
`elem` owns any (`hHeap`). This is what `Vec::deref` (`evalVecDeref`) checks
of a valid `Vec`; see `refValidInMem_slice_of_ownedValidInMem_vec`. -/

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

/-- Any valid reference in `entryMemoryWithCaller cm` stays in `cm`. -/
theorem refsStayInCallerMem_of_refValid {cm : CallerMemory}
    {reqMut : Mutability} {pt : MirTy} {v : Val}
    (h : refValidInMem (entryMemoryWithCaller cm) reqMut pt v = .ok ()) :
    refsStayInCallerMem cm (.ref reqMut pt) v = true := by
  unfold refsStayInCallerMem
  cases hPS : isPtrOrSliceVal v with
  | false =>
    cases hDP : isDynPtrVal v with
    | false =>
      rw [refValidInMem_other_val_err _ reqMut pt v hPS hDP] at h; cases h
    | true =>
      let ⟨p, vt, hV⟩ := eq_dynPtr_of_isDynPtrVal hDP
      subst hV
      cases hDT : isDynTraitTy pt with
      | false =>
        rw [refValidInMem_dynPtr_nonDyn_err _ reqMut pt p vt hDT] at h; cases h
      | true =>
        let ⟨tid, hPt⟩ := eq_dynTrait_of_isDynTraitTy hDT
        subst hPt
        cases p with
        | mk pAid pOff pW =>
          cases pAid with
          | none => rfl
          | some aid =>
            unfold refValidInMem entryMemoryWithCaller at h
            dsimp only at h
            cases hF : findAllocation aid cm.allocations with
            | none => rw [hF] at h; cases h
            | some a =>
              dsimp only [refAllocIds, List.all]
              rw [hF]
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
          have hFind : ∃ a, findAllocation aid cm.allocations = some a := by
            cases hRS : isRefOrStrTy pt with
            | false =>
              cases hFmt : MirTy.beq pt .fmtFormatter with
              | true =>
                have hPt : pt = .fmtFormatter := eq_fmtFormatter_of_beq hFmt
                subst hPt
                cases reqMut with
                | shared => unfold refValidInMem at h; cases h
                | «mut» =>
                  unfold refValidInMem entryMemoryWithCaller at h
                  dsimp only at h
                  cases hF : findAllocation aid cm.allocations with
                  | none => rw [hF] at h; dsimp only at h; cases h
                  | some a => exact ⟨a, rfl⟩
              | false =>
                rw [refValidInMem_ptr_eq _ reqMut pt ⟨some aid, pOff, pW⟩ hRS hFmt] at h
                unfold refPtrBody entryMemoryWithCaller at h
                split at h
                · split at h
                  · unfold sharedRefPtrValidInMem at h
                    cases hLay : layoutOfTyV2 pt with
                    | none => rw [hLay] at h; cases h
                    | some lay =>
                      rw [hLay] at h; dsimp only at h
                      cases hF : findAllocation aid cm.allocations with
                      | none => rw [hF] at h; dsimp only at h; cases h
                      | some a => exact ⟨a, rfl⟩
                  · cases h
                · rename_i _
                  cases hLay : layoutOfTyV2 pt with
                  | none => rw [hLay] at h; dsimp only at h; cases h
                  | some lay =>
                    rw [hLay] at h; dsimp only at h
                    cases hF : findAllocation aid cm.allocations with
                    | none => rw [hF] at h; dsimp only at h; cases h
                    | some a => exact ⟨a, rfl⟩
            | true =>
              cases eq_ref_or_str_of_isRefOrStrTy hRS with
              | inl hStr => subst hStr; unfold refValidInMem at h; cases h
              | inr hRef =>
                let ⟨innerMut, innerPt, hRefEq⟩ := hRef
                subst hRefEq
                cases hSR : isSharedIntRef (.ref innerMut innerPt) with
                | true =>
                  let ⟨hMutEq, w, s, hPtEq⟩ := eq_shared_int_ref_of_isSharedIntRef hSR
                  subst hMutEq; subst hPtEq
                  unfold refValidInMem entryMemoryWithCaller at h
                  dsimp only at h
                  let ⟨_, h0⟩ := ite_err_eq_ok h
                  cases hF : findAllocation aid cm.allocations with
                  | none => rw [hF] at h0; dsimp only at h0; cases h0
                  | some a => exact ⟨a, rfl⟩
                | false =>
                  cases hStr : isStrTy innerPt with
                  | true =>
                    have hPtEq := eq_str_of_isStrTy hStr
                    subst hPtEq
                    cases innerMut <;> (
                      unfold refValidInMem entryMemoryWithCaller at h
                      dsimp only at h
                      let ⟨_, h0⟩ := ite_err_eq_ok h
                      cases hF : findAllocation aid cm.allocations with
                      | none => rw [hF] at h0; dsimp only at h0; cases h0
                      | some a => exact ⟨a, rfl⟩)
                  | false =>
                    cases hSl : isSliceTy innerPt with
                    | true =>
                      let ⟨elem, hPtEq⟩ := eq_slice_of_isSliceTy hSl
                      subst hPtEq
                      cases innerMut <;> (
                        unfold refValidInMem entryMemoryWithCaller at h
                        dsimp only at h
                        let ⟨_, h0⟩ := ite_err_eq_ok h
                        cases hF : findAllocation aid cm.allocations with
                        | none => rw [hF] at h0; dsimp only at h0; cases h0
                        | some a => exact ⟨a, rfl⟩)
                    | false =>
                      rw [refValidInMem_nestedRef_eq _ reqMut innerMut innerPt
                        ⟨some aid, pOff, pW⟩ hSR hStr hSl] at h
                      unfold refNestedRefBody entryMemoryWithCaller at h
                      let ⟨_, h0⟩ := ite_err_eq_ok h
                      dsimp only at h0
                      cases hF : findAllocation aid cm.allocations with
                      | none => rw [hF] at h0; dsimp only at h0; cases h0
                      | some a => exact ⟨a, rfl⟩
          let ⟨_, hF⟩ := hFind
          rw [refAllocIds_ref_ptr]
          dsimp only [List.all]
          rw [hF]; rfl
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
              ∃ a, findAllocation aid cm.allocations = some a := by
            cases hSl : isSliceTy pt with
            | true =>
              refine ⟨Or.inl rfl, ?_⟩
              let ⟨elem, helem⟩ := eq_slice_of_isSliceTy hSl
              subst helem
              cases hInt : v2IsIntMirTy elem with
              | true =>
                let ⟨w, s, hws⟩ := eq_int_of_isIntMirTy hInt
                subst hws
                rw [refValidInMem_slice_int_eq _ reqMut w s
                  ⟨some aid, pOff, pW⟩ len] at h
                let ⟨_, h1⟩ := ite_err_eq_ok h
                cases hLay : layoutOfTyV2 (.int w s) with
                | none => rw [hLay] at h1; cases h1
                | some lay =>
                  rw [hLay] at h1; dsimp only at h1
                  cases hRes : sliceFromRawPartsCheck (entryMemoryWithCaller cm)
                      (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                      ⟨some aid, pOff, pW⟩ len with
                  | error k => rw [hRes] at h1; cases h1
                  | ok _ =>
                    unfold sliceFromRawPartsCheck at hRes
                    cases hRaw : sliceRefRawCheck (entryMemoryWithCaller cm)
                        (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                        ⟨some aid, pOff, pW⟩ len with
                    | error k => rw [hRaw] at hRes; cases hRes
                    | ok _ =>
                      unfold sliceRefRawCheck entryMemoryWithCaller at hRaw
                      let ⟨_, h2⟩ := ite_err_eq_ok hRaw
                      dsimp only at h2
                      cases hF : findAllocation aid cm.allocations with
                      | none => rw [hF] at h2; dsimp only at h2; cases h2
                      | some a => exact ⟨a, rfl⟩
              | false =>
                rw [refValidInMem_slice_nonint_eq _ reqMut elem
                  ⟨some aid, pOff, pW⟩ len hInt] at h
                split at h
                · split at h
                  · unfold sharedRefValValidInMem at h
                    cases hLay : layoutOfTyV2 elem with
                    | none => rw [hLay] at h; cases h
                    | some lay =>
                      rw [hLay] at h; dsimp only at h
                      let ⟨_, h⟩ := ite_err_eq_ok h
                      cases hRes : sliceRefRawCheck (entryMemoryWithCaller cm)
                          false lay.size lay.alignLog2
                          ⟨some aid, pOff, pW⟩ len with
                      | error k => rw [hRes] at h; cases h
                      | ok _ =>
                        unfold sliceRefRawCheck entryMemoryWithCaller at hRes
                        let ⟨_, h2⟩ := ite_err_eq_ok hRes
                        dsimp only at h2
                        cases hF : findAllocation aid cm.allocations with
                        | none => rw [hF] at h2; dsimp only at h2; cases h2
                        | some a => exact ⟨a, rfl⟩
                  · cases h
                · cases hLay : layoutOfTyV2 elem with
                  | none => rw [hLay] at h; cases h
                  | some lay =>
                    rw [hLay] at h; dsimp only at h
                    unfold sliceNonIntBody at h
                    let ⟨_, h1b⟩ := ite_err_eq_ok h
                    cases hRes : sliceRefRawCheck (entryMemoryWithCaller cm)
                        (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                        ⟨some aid, pOff, pW⟩ len with
                    | error k => rw [hRes] at h1b; cases h1b
                    | ok _ =>
                      unfold sliceRefRawCheck entryMemoryWithCaller at hRes
                      let ⟨_, h2⟩ := ite_err_eq_ok hRes
                      dsimp only at h2
                      cases hF : findAllocation aid cm.allocations with
                      | none => rw [hF] at h2; dsimp only at h2; cases h2
                      | some a => exact ⟨a, rfl⟩
            | false =>
              cases pt with
              | str =>
                refine ⟨Or.inr rfl, ?_⟩
                unfold refValidInMem at h
                dsimp only at h
                cases hRes : sliceFromRawPartsCheck (entryMemoryWithCaller cm)
                    (Mutability.beq reqMut .mut) 1 0 ⟨some aid, pOff, pW⟩ len with
                | error k => rw [hRes] at h; cases h
                | ok _ =>
                  unfold sliceFromRawPartsCheck at hRes
                  cases hRaw : sliceRefRawCheck (entryMemoryWithCaller cm)
                      (Mutability.beq reqMut .mut) 1 0 ⟨some aid, pOff, pW⟩ len with
                  | error k => rw [hRaw] at hRes; cases hRes
                  | ok _ =>
                    unfold sliceRefRawCheck entryMemoryWithCaller at hRaw
                    let ⟨_, h1⟩ := ite_err_eq_ok hRaw
                    dsimp only at h1
                    cases hF : findAllocation aid cm.allocations with
                    | none => rw [hF] at h1; dsimp only at h1; cases h1
                    | some a => exact ⟨a, rfl⟩
              | slice _ => cases hSl
              | _ =>
                rw [refValidInMem_nonSlice_nonStr_slicePtr_err _ reqMut _
                  ⟨some aid, pOff, pW⟩ len hSl (fun hc => by cases hc)] at h
                cases h
          let ⟨hOk, _, hF⟩ := hFind
          rw [refAllocIds_ref_slice_or_str_some reqMut pt aid pOff pW len hOk]
          dsimp only [List.all]
          rw [hF]; rfl

/-- A single reference's access spans are trivially pairwise disjoint. -/
theorem spansDisjoint_single {reqMut : Mutability} {pt : MirTy} {v : Val} :
    spansPairwiseDisjoint (refAccessSpans (.ref reqMut pt) v) = true := by
  have hAtMostOne :
      ∀ xs : List (Bool × AllocId × Nat × Nat),
        xs.length ≤ 1 → spansPairwiseDisjoint xs = true := by
    intro xs h
    cases xs with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ _ =>
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
  apply hAtMostOne
  cases pt with
  | slice elem =>
    cases v with
    | slicePtr p len =>
      dsimp only [refAccessSpans]
      cases layoutOfTyV2 elem with
      | none => exact Nat.zero_le 1
      | some _ =>
        cases p with
        | mk pAid _ _ =>
          cases pAid with
          | none => exact Nat.zero_le 1
          | some _ => exact Nat.le_refl 1
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | ptr _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _ | array _
    | optionVal _ | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
      exact Nat.zero_le 1
  | str =>
    cases v with
    | slicePtr p len =>
      cases p with
      | mk pAid _ _ =>
        cases pAid with
        | none => exact Nat.zero_le 1
        | some _ => exact Nat.le_refl 1
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | ptr _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _ | array _
    | optionVal _ | range _ _ | boxPtr _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
      exact Nat.zero_le 1
  | fmtFormatter =>
    cases reqMut with
    | shared =>
      cases v with
      | ptr _ => exact Nat.zero_le 1
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
      | slicePtr _ _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _ | array _
      | optionVal _ | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _
      | dynPtr _ _ | dynMeta _ =>
        exact Nat.zero_le 1
    | «mut» =>
      cases v with
      | ptr p =>
        cases p with
        | mk pAid _ _ =>
          cases pAid with
          | none => exact Nat.zero_le 1
          | some _ => exact Nat.le_refl 1
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
      | slicePtr _ _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _ | array _
      | optionVal _ | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _
      | dynPtr _ _ | dynMeta _ =>
        exact Nat.zero_le 1
  | int _ _ | bool | char | ordering | unit | tuple _ | enum _ | unsupported
  | ref _ _ | rawPtr _ _ | rangeTo _ | rangeFrom _ | array _ _ | never
  | option _ | range _ | vec _ | box _ | struct_ _ _ | recAdt _ _
  | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ =>
    cases v with
    | ptr p =>
      dsimp only [refAccessSpans]
      cases layoutOfTyV2 _ with
      | none => exact Nat.zero_le 1
      | some _ =>
        cases p with
        | mk pAid _ _ =>
          cases pAid with
          | none => exact Nat.zero_le 1
          | some _ => exact Nat.le_refl 1
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _ | array _
    | optionVal _ | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
      exact Nat.zero_le 1

/-- Pairwise disjointness for two `&[u8]`/`&mut [u8]` subslice pointers from
splitting or aliasing. -/
theorem spansPairwiseDisjoint_slice_u8_pair {m1 m2 : Mutability}
    {ptr pR : PtrVal} {lenL lenR : UInt64}
    (hDisj : (m1 = .shared ∧ m2 = .shared) ∨
      match ptr.allocId with
      | none => pR.allocId = none
      | some aid => pR.allocId = some aid ∧
          pR.offsetBytes.toNat = ptr.offsetBytes.toNat + lenL.toNat) :
    spansPairwiseDisjoint
      (refAccessSpansList
        [.ref m1 (.slice (.int .i8 false)), .ref m2 (.slice (.int .i8 false))]
        [.slicePtr ptr lenL, .slicePtr pR lenR]) = true := by
  cases hDisj with
  | inl hSh =>
    let ⟨hm1, hm2⟩ := hSh
    subst hm1; subst hm2
    dsimp only [refAccessSpansList, refAccessSpans]
    cases ptr.allocId <;> cases pR.allocId <;> rfl
  | inr hMut =>
    dsimp only [refAccessSpansList, refAccessSpans]
    cases hAid : ptr.allocId with
    | none =>
      rw [hAid] at hMut
      dsimp only at hMut
      rw [hMut]
      rfl
    | some aid =>
      rw [hAid] at hMut
      rw [hMut.1]
      change spansPairwiseDisjoint
        [(Mutability.beq m1 .mut, aid, ptr.offsetBytes.toNat, lenL.toNat * 1),
         (Mutability.beq m2 .mut, aid, pR.offsetBytes.toNat, lenR.toNat * 1)] =
        true
      dsimp only [spansPairwiseDisjoint, spanDisjointWith, spanDisjoint]
      cases hM : (Mutability.beq m1 .mut || Mutability.beq m2 .mut) with
      | false => rfl
      | true =>
        have hBle :
            Nat.ble (ptr.offsetBytes.toNat + lenL.toNat * 1)
              pR.offsetBytes.toNat = true := by
          rw [Nat.mul_one, hMut.2]
          exact Nat.ble_eq_true_of_le (Nat.le_refl _)
        rw [hBle, Nat.beq_refl]
        cases Nat.beq (lenL.toNat * 1) 0 <;>
          cases Nat.beq (lenR.toNat * 1) 0 <;> rfl

/-- Any offset is aligned for 1-byte alignment (`alignLog2 = 0`). -/
theorem isAligned_zero (a : Allocation) (offset : Nat) :
    isAligned a offset 0 = true := by
  unfold isAligned
  have h0 : Nat.ble 0 a.alignLog2 = true :=
    Nat.ble_eq_true_of_le (Nat.zero_le _)
  have hMod : Nat.mod offset 1 = 0 := Nat.mod_one _
  have hPow : Nat.pow 2 0 = 1 := rfl
  rw [h0, hPow, hMod]
  rfl

/-- Checked `readBytes` on a live, in-bounds, aligned allocation. -/
theorem readBytes_ok_of_alloc {m : MemoryState} {place : MemPlace}
    {size alignLog2 : Nat} {a : Allocation}
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hBounds : isInBounds a place.offset size = true)
    (hAlign : isAligned a place.offset alignLog2 = true) :
    readBytes m place size alignLog2 =
      .ok ((a.bytes.drop place.offset).take size) := by
  unfold readBytes
  rw [hFind]
  dsimp only
  cases hZero : Nat.beq size 0 with
  | true =>
    have hS : size = 0 := Nat.eq_of_beq_eq_true hZero
    subst hS
    rw [ite_bool_true rfl, ite_bool_false (by rw [hAlign]; rfl)]
    rfl
  | false =>
    rw [ite_bool_false rfl,
      ite_bool_false (by rw [hLive, hBounds, hAlign]; rfl)]

/-- Checked `writeBytes` on a live, mutable, in-bounds, aligned allocation. -/
theorem writeBytes_ok_of_alloc {m : MemoryState} {place : MemPlace}
    {alignLog2 : Nat} {bytes : List AllocByte} {a : Allocation}
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hBounds : isInBounds a place.offset bytes.length = true)
    (hAlign : isAligned a place.offset alignLog2 = true) :
    writeBytes m place alignLog2 bytes =
      if Nat.beq bytes.length 0 then
        .ok m
      else
        let bytes' := a.bytes.take place.offset ++ bytes ++
          a.bytes.drop (place.offset + bytes.length)
        .ok { m with
          allocations :=
            replaceAllocation { a with bytes := bytes' } m.allocations } := by
  unfold writeBytes
  rw [hFind]
  dsimp only
  cases hZero : Nat.beq bytes.length 0 with
  | true =>
    rw [ite_bool_true rfl, ite_bool_true rfl,
      ite_bool_false (by rw [hAlign]; rfl)]
  | false =>
    rw [ite_bool_false rfl, ite_bool_false rfl,
      ite_bool_false (by rw [hLive, hBounds, hAlign]; rfl), hMut]

/-- Non-empty `writeBytes` on a live, mutable, in-bounds, aligned allocation. -/
theorem writeBytes_nonempty_ok_of_alloc {m : MemoryState} {place : MemPlace}
    {alignLog2 : Nat} {bytes : List AllocByte} {a : Allocation}
    (hPos : Nat.beq bytes.length 0 = false)
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hBounds : isInBounds a place.offset bytes.length = true)
    (hAlign : isAligned a place.offset alignLog2 = true) :
    writeBytes m place alignLog2 bytes =
      let bytes' := a.bytes.take place.offset ++ bytes ++
        a.bytes.drop (place.offset + bytes.length)
      .ok { m with
        allocations :=
          replaceAllocation { a with bytes := bytes' } m.allocations } := by
  rw [writeBytes_ok_of_alloc hFind hLive hMut hBounds hAlign,
    ite_bool_false hPos]

/-! ## Section 5: `checkValV2`, `checkArgsMatchV2`, and `initStateV2` -/

/-- Invert `checkValV2 v (.ref reqMut (.slice (.int .i8 false))) = true`. -/
theorem checkValV2_slice_u8_inv {reqMut : Mutability} {v : Val}
    (h : checkValV2 v (.ref reqMut (.slice (.int .i8 false))) = true) :
    ∃ ptr len, v = .slicePtr ptr len ∧ ptr.width = .isize := by
  cases v with
  | slicePtr ptr len =>
    change IntWidth.beq ptr.width .isize = true at h
    cases hW : ptr.width with
    | i8 | i16 | i32 | i64 | i128 => rw [hW] at h; cases h
    | isize => exact ⟨ptr, len, rfl, hW⟩
  | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | rangeTo _ | rangeFrom _ | tuple _ | array _ | bytes _ | range _ _
  | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
    cases h
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h

/-- Field-level inversion for unsigned `.isize` `checkValV2 (.scalar s)`. -/
theorem checkValV2_isize_fields {s : ScalarVal}
    (h : checkValV2 (.scalar s) (.int .isize false) = true) :
    s.width = .isize ∧ s.signed = false ∧ ScalarVal.wf s = true := by
  cases s with
  | mk w sg bits =>
    have h' :
        (match (if ScalarVal.wf { width := w, signed := sg, bits := bits } =
            true then some (MirTy.int w sg) else none) with
          | some vTy => vTy.beq (.int .isize false)
          | none => false) = true := h
    cases hWf : ScalarVal.wf { width := w, signed := sg, bits := bits } with
    | false => rw [hWf] at h'; cases h'
    | true =>
      rw [hWf] at h'
      cases w <;> cases sg <;> cases h'
      exact ⟨rfl, rfl, rfl⟩

/-- Scalar inversion for unsigned `.isize` `checkValV2 v`. -/
theorem checkValV2_isize_scalar {v : Val}
    (h : checkValV2 v (.int .isize false) = true) :
    ∃ s : ScalarVal, v = .scalar s ∧ s.width = .isize ∧ s.signed = false ∧
      ScalarVal.wf s = true := by
  cases v with
  | scalar s => exact ⟨s, rfl, checkValV2_isize_fields h⟩
  | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _
  | array _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
  | boxPtr _ o => cases o <;> cases h
  | optionVal optV => cases optV <;> cases h

/-- Bitvector inversion for unsigned `.isize` `checkValV2 v`. -/
theorem checkValV2_isize_inv {v : Val}
    (h : checkValV2 v (.int .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧
      ScalarVal.wf ⟨.isize, false, bits⟩ = true := by
  let ⟨s, hs, hW, hS, hWf⟩ := checkValV2_isize_scalar h
  cases s with
  | mk w sg bits =>
    dsimp only at hW hS hWf
    subst hW hS hs
    exact ⟨bits, rfl, hWf⟩

/-- A `MirTy` that is neither a slice, `str`, nor `dynTrait` has
`isUnsizedTy ty = false`. -/
theorem isUnsizedTy_eq_false_iff {ty : MirTy} :
    isUnsizedTy ty = false ↔
      (∀ elem, ty ≠ .slice elem) ∧ ty ≠ .str ∧ (∀ tid, ty ≠ .dynTrait tid) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro elem hEq
      subst hEq
      cases h
    · intro hEq
      subst hEq
      cases h
    · intro tid hEq
      subst hEq
      cases h
  · intro ⟨hNonSlice, hNonStr, hNonDyn⟩
    cases ty with
    | slice elem => exact absurd rfl (hNonSlice elem)
    | str => exact absurd rfl hNonStr
    | dynTrait tid => exact absurd rfl (hNonDyn tid)
    | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
    | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _ | rangeTo _
    | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _
    | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => rfl

/-- Exact inversion and introduction law for `checkValV2` at integer types. -/
theorem checkValV2_int_iff {v : Val} {w : IntWidth} {s : Bool} :
    checkValV2 v (.int w s) = true ↔
      ∃ bits : BitVec 128,
        v = .scalar ⟨w, s, bits⟩ ∧ truncateBits w bits = bits := by
  constructor
  · intro h
    cases v with
    | scalar sv => exact checkVal_int_iff.mp h
    | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨bits, hv, hTrunc⟩
    subst hv
    exact checkVal_int_iff.mpr ⟨bits, rfl, hTrunc⟩

/-- Exact inversion and introduction law for `checkValV2` at `.bool`. -/
theorem checkValV2_bool_iff {v : Val} :
    checkValV2 v .bool = true ↔ ∃ b : Bool, v = .bool b := by
  constructor
  · intro h
    cases v with
    | bool b => exact ⟨b, rfl⟩
    | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨b, hb⟩
    subst hb
    rfl

/-- Exact characterization of `checkValV2` at reference types `&T` / `&mut T`,
covering thin pointers, fat slice / `&str` / `&mut str` pointers, and
`&dyn Trait`. -/
theorem checkValV2_ref_iff {v : Val} {reqMut : Mutability} {pt : MirTy} :
    checkValV2 v (.ref reqMut pt) = true ↔
      (isUnsizedTy pt = false ∧
        (MirTy.beq pt .fmtFormatter && Mutability.beq reqMut .shared) = false ∧
        ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize) ∨
      (((∃ elem, pt = .slice elem) ∨ pt = .str) ∧
        ∃ p : PtrVal, ∃ len : UInt64,
          v = .slicePtr p len ∧ p.width = .isize) ∨
      ((∃ tid, pt = .dynTrait tid) ∧
        ∃ p : PtrVal, ∃ vtId : Nat,
          v = .dynPtr p vtId ∧ p.width = .isize ∧
            Nat.blt vtId (Nat.pow 2 64) = true) := by
  constructor
  · intro h
    cases v with
    | ptr p =>
      change (!(MirTy.beq pt .fmtFormatter && Mutability.beq reqMut .shared) &&
        !isUnsizedTy pt && IntWidth.beq p.width .isize) = true at h
      cases hFmt : (MirTy.beq pt .fmtFormatter && Mutability.beq reqMut .shared) with
      | true => rw [hFmt] at h; cases h
      | false =>
        rw [hFmt] at h
        cases hU : isUnsizedTy pt with
        | true => rw [hU] at h; cases h
        | false =>
          rw [hU] at h
          exact Or.inl ⟨rfl, rfl, p, rfl, IntWidth.beq_iff.mp h⟩
    | slicePtr p len =>
      cases pt with
      | slice elem =>
        exact Or.inr (Or.inl ⟨Or.inl ⟨elem, rfl⟩, p, len, rfl, IntWidth.beq_iff.mp h⟩)
      | str =>
        exact Or.inr (Or.inl ⟨Or.inr rfl, p, len, rfl, IntWidth.beq_iff.mp h⟩)
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
      | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases h
    | dynPtr p vtId =>
      cases pt with
      | dynTrait tid =>
        change (IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)) = true at h
        exact Or.inr (Or.inr ⟨⟨tid, rfl⟩, p, vtId, rfl,
          IntWidth.beq_iff.mp (bool_and_left h), bool_and_right h⟩)
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
      | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases h
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | rangeTo _ | rangeFrom _ | tuple _ | array _ | bytes _ | range _ _
    | vec _ _ _ | adtVal _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro h
    cases h with
    | inl h1 =>
      let ⟨hSized, hNotFmt, p, hv, hW⟩ := h1
      subst hv
      change (!(MirTy.beq pt .fmtFormatter && Mutability.beq reqMut .shared) &&
        !isUnsizedTy pt && IntWidth.beq p.width .isize) = true
      rw [hNotFmt, hSized, IntWidth.beq_iff.mpr hW]
      rfl
    | inr h2 =>
      cases h2 with
      | inl hSlice =>
        let ⟨hUnsized, p, len, hv, hW⟩ := hSlice
        subst hv
        cases hUnsized with
        | inl hEl =>
          let ⟨elem, he⟩ := hEl
          subst he
          exact IntWidth.beq_iff.mpr hW
        | inr hSt =>
          subst hSt
          exact IntWidth.beq_iff.mpr hW
      | inr hDyn =>
        let ⟨⟨tid, hT⟩, p, vtId, hv, hW, hVt⟩ := hDyn
        subst hT hv
        change (IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)) = true
        rw [IntWidth.beq_iff.mpr hW, hVt]
        rfl

/-- Exact characterization of `checkValV2` at raw pointer types `*const T` /
`*mut T`, covering thin pointers, wide slice pointers, wide `str` pointers, and
`*const/*mut dyn Trait`. -/
theorem checkValV2_rawPtr_iff {v : Val} {reqMut : Mutability} {pt : MirTy} :
    checkValV2 v (.rawPtr reqMut pt) = true ↔
      (isUnsizedTy pt = false ∧
        MirTy.beq pt .fmtFormatter = false ∧
        ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize) ∨
      (((∃ elem, pt = .slice elem) ∨ pt = .str) ∧
        ∃ p : PtrVal, ∃ len : UInt64,
          v = .slicePtr p len ∧ p.width = .isize) ∨
      ((∃ tid, pt = .dynTrait tid) ∧
        ∃ p : PtrVal, ∃ vtId : Nat,
          v = .dynPtr p vtId ∧ p.width = .isize ∧
            Nat.blt vtId (Nat.pow 2 64) = true) := by
  constructor
  · intro h
    cases v with
    | ptr p =>
      change (!MirTy.beq pt .fmtFormatter && !isUnsizedTy pt &&
        IntWidth.beq p.width .isize) = true at h
      cases hFmt : MirTy.beq pt .fmtFormatter with
      | true => rw [hFmt] at h; cases h
      | false =>
        rw [hFmt] at h
        cases hU : isUnsizedTy pt with
        | true => rw [hU] at h; cases h
        | false =>
          rw [hU] at h
          exact Or.inl ⟨rfl, rfl, p, rfl, IntWidth.beq_iff.mp h⟩
    | slicePtr p len =>
      cases pt with
      | slice elem =>
        exact Or.inr (Or.inl ⟨Or.inl ⟨elem, rfl⟩, p, len, rfl, IntWidth.beq_iff.mp h⟩)
      | str =>
        exact Or.inr (Or.inl ⟨Or.inr rfl, p, len, rfl, IntWidth.beq_iff.mp h⟩)
      | bool | int _ _ | unit | never | char | ordering | enum _
      | tuple _ | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _
      | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _
      | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases h
    | dynPtr p vtId =>
      cases pt with
      | dynTrait tid =>
        change (IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)) = true at h
        exact Or.inr (Or.inr ⟨⟨tid, rfl⟩, p, vtId, rfl,
          IntWidth.beq_iff.mp (bool_and_left h), bool_and_right h⟩)
      | str | bool | int _ _ | unit | never | char | ordering | enum _
      | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
      | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases h
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | rangeTo _ | rangeFrom _ | tuple _ | array _ | bytes _ | range _ _
    | vec _ _ _ | adtVal _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro h
    cases h with
    | inl h1 =>
      let ⟨hSized, hNotFmt, p, hv, hW⟩ := h1
      subst hv
      change (!MirTy.beq pt .fmtFormatter && !isUnsizedTy pt &&
        IntWidth.beq p.width .isize) = true
      rw [hNotFmt, hSized, IntWidth.beq_iff.mpr hW]
      rfl
    | inr h2 =>
      cases h2 with
      | inl hWideAll =>
        let ⟨hWide, p, len, hv, hW⟩ := hWideAll
        subst hv
        cases hWide with
        | inl hEl =>
          let ⟨elem, he⟩ := hEl
          subst he
          exact IntWidth.beq_iff.mpr hW
        | inr hStr =>
          subst hStr
          exact IntWidth.beq_iff.mpr hW
      | inr hDyn =>
        let ⟨⟨tid, hT⟩, p, vtId, hv, hW, hVt⟩ := hDyn
        subst hT hv
        change (IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)) = true
        rw [IntWidth.beq_iff.mpr hW, hVt]
        rfl

/-- Exact inversion and introduction law for `checkValV2` at sized references
`&pt` / `&mut pt`, insulating callers from `Val` variants. -/
theorem checkValV2_ref_sized_iff {v : Val} {reqMut : Mutability} {pt : MirTy}
    (hSized : isUnsizedTy pt = false := by rfl)
    (hNotFmt : (MirTy.beq pt .fmtFormatter && Mutability.beq reqMut .shared) = false := by rfl) :
    checkValV2 v (.ref reqMut pt) = true ↔
      ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  rw [checkValV2_ref_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1.2.2
    | inr h2 =>
      cases h2 with
      | inl hSlice =>
        cases hSlice.1 with
        | inl hEl =>
          let ⟨_, hSl⟩ := hEl
          subst hSl; cases hSized
        | inr hSt =>
          subst hSt; cases hSized
      | inr hDyn =>
        let ⟨⟨_, hT⟩, _⟩ := hDyn
        subst hT; cases hSized
  · intro hp
    exact Or.inl ⟨hSized, hNotFmt, hp⟩

/-- Exact inversion and introduction law for `checkValV2` at sized raw pointers
`*const pt` / `*mut pt`. -/
theorem checkValV2_rawPtr_sized_iff {v : Val} {reqMut : Mutability}
    {pt : MirTy}
    (hSized : isUnsizedTy pt = false := by rfl)
    (hNotFmt : MirTy.beq pt .fmtFormatter = false := by rfl) :
    checkValV2 v (.rawPtr reqMut pt) = true ↔
      ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  rw [checkValV2_rawPtr_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1.2.2
    | inr h2 =>
      cases h2 with
      | inl hWideAll =>
        cases hWideAll.1 with
        | inl hEl =>
          let ⟨_, hSl⟩ := hEl
          subst hSl; cases hSized
        | inr hStr =>
          subst hStr; cases hSized
      | inr hDyn =>
        let ⟨⟨_, hT⟩, _⟩ := hDyn
        subst hT; cases hSized
  · intro hp
    exact Or.inl ⟨hSized, hNotFmt, hp⟩

/-- Exact inversion and introduction law for `checkValV2` at slice references
`&[elem]` / `&mut [elem]`. -/
theorem checkValV2_slicePtr_iff {v : Val} {reqMut : Mutability}
    {elem : MirTy} :
    checkValV2 v (.ref reqMut (.slice elem)) = true ↔
      ∃ p : PtrVal, ∃ len : UInt64,
        v = .slicePtr p len ∧ p.width = .isize := by
  rw [checkValV2_ref_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => cases h1.1
    | inr h2 =>
      cases h2 with
      | inl hSlice => exact hSlice.2
      | inr hDyn =>
        let ⟨⟨_, hT⟩, _⟩ := hDyn
        cases hT
  · intro hp
    exact Or.inr (Or.inl ⟨Or.inl ⟨elem, rfl⟩, hp⟩)

/-- Exact inversion and introduction law for `checkValV2` at `Vec<T>`. -/
theorem checkValV2_vec_iff {v : Val} {elem : MirTy} :
    checkValV2 v (.vec elem) = true ↔
      ∃ p : PtrVal, ∃ cap len : UInt64,
        v = .vec p cap len ∧ p.width = .isize ∧ cap.toNat < Nat.pow 2 63 := by
  constructor
  · intro h
    cases v with
    | vec p cap len =>
      change (IntWidth.beq p.width .isize &&
        Nat.blt cap.toNat (Nat.pow 2 63)) = true at h
      exact ⟨p, cap, len, rfl, IntWidth.beq_iff.mp (bool_and_left h),
        lt_of_blt_true (bool_and_right h)⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨p, cap, len, hv, hW, hCap⟩
    subst hv
    change (IntWidth.beq p.width .isize &&
      Nat.blt cap.toNat (Nat.pow 2 63)) = true
    rw [IntWidth.beq_iff.mpr hW, blt_true_of_lt hCap]
    rfl

/-- Exact characterization of `checkValV2` at `Box<pt>`, covering both sized
pointees and boxed slices `Box<[elem]>`. -/
theorem checkValV2_box_iff {v : Val} {pt : MirTy} :
    checkValV2 v (.box pt) = true ↔
      (isUnsizedTy pt = false ∧
        ∃ p : PtrVal, v = .boxPtr p none ∧ p.width = .isize) ∨
      ((∃ elem, pt = .slice elem) ∧
        ∃ p : PtrVal, ∃ len : UInt64,
          v = .boxPtr p (some len) ∧ p.width = .isize) := by
  constructor
  · intro h
    cases v with
    | boxPtr p o =>
      cases o with
      | none =>
        change (!isUnsizedTy pt && IntWidth.beq p.width .isize) = true at h
        cases hU : isUnsizedTy pt with
        | true => rw [hU] at h; cases h
        | false =>
          rw [hU] at h
          exact Or.inl ⟨rfl, p, rfl, IntWidth.beq_iff.mp h⟩
      | some len =>
        cases pt with
        | slice elem =>
          exact Or.inr ⟨⟨elem, rfl⟩, p, len, rfl, IntWidth.beq_iff.mp h⟩
        | str | bool | int _ _ | unit | never | char | ordering | enum _
        | tuple _ | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _
        | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
        | recAdt _ _ | recSelf _ | adtEnum _ _
        | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases h
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | optionVal o => cases o <;> cases h
  · intro h
    cases h with
    | inl h1 =>
      let ⟨hSized, p, hv, hW⟩ := h1
      subst hv
      change (!isUnsizedTy pt && IntWidth.beq p.width .isize) = true
      rw [hSized, IntWidth.beq_iff.mpr hW]
      rfl
    | inr h2 =>
      let ⟨⟨elem, he⟩, p, len, hv, hW⟩ := h2
      subst he hv
      exact IntWidth.beq_iff.mpr hW

/-- Exact inversion and introduction law for `checkValV2` at sized `Box<pt>`,
insulating proofs from `Val.boxPtr`'s nested `Option UInt64` payload. -/
theorem checkValV2_boxPtr_iff {v : Val} {pt : MirTy}
    (hSized : isUnsizedTy pt = false := by rfl) :
    checkValV2 v (.box pt) = true ↔
      ∃ p : PtrVal, v = .boxPtr p none ∧ p.width = .isize := by
  rw [checkValV2_box_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1.2
    | inr h2 =>
      let ⟨_, hSl⟩ := h2.1
      subst hSl; cases hSized
  · intro hp
    exact Or.inl ⟨hSized, hp⟩

/-- Exact inversion and introduction law for `checkValV2` at `Box<[elem]>`. -/
theorem checkValV2_boxSlice_iff {v : Val} {elem : MirTy} :
    checkValV2 v (.box (.slice elem)) = true ↔
      ∃ p : PtrVal, ∃ len : UInt64,
        v = .boxPtr p (some len) ∧ p.width = .isize := by
  rw [checkValV2_box_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => cases h1.1
    | inr h2 => exact h2.2
  · intro hp
    exact Or.inr ⟨⟨elem, rfl⟩, hp⟩

/-- Exact inversion and introduction law for `checkValV2` at `Option<inner>`. -/
theorem checkValV2_option_iff {v : Val} {inner : MirTy} :
    checkValV2 v (.option inner) = true ↔
      v = .optionVal none ∨
        ∃ w : Val, v = .optionVal (some w) ∧ checkValV2 w inner = true := by
  constructor
  · intro h
    cases v with
    | optionVal o =>
      cases o with
      | none => exact Or.inl rfl
      | some w => exact Or.inr ⟨w, rfl, h⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
  · intro h
    cases h with
    | inl hNone => subst hNone; rfl
    | inr hSome =>
      let ⟨w, hv, hw⟩ := hSome
      subst hv
      exact hw

/-- Exact index-lookup characterization for `checkValV2Nth`. -/
theorem checkValV2Nth_iff {p : Val} :
    ∀ {i : Nat} {vs : List MirTy},
      checkValV2Nth p i vs = true ↔
        ∃ ty : MirTy, Trusted.MirSemantics.getElem? vs i = some ty ∧
          checkValV2 p ty = true
  | _, [] => by
    constructor
    · intro h; cases h
    · intro ⟨_, hG, _⟩; cases hG
  | 0, t :: _ => by
    constructor
    · intro h; exact ⟨t, rfl, h⟩
    · intro ⟨ty, hG, hC⟩; cases hG; exact hC
  | i + 1, _ :: ts => by
    change checkValV2Nth p i ts = true ↔
      ∃ ty : MirTy, Trusted.MirSemantics.getElem? ts i = some ty ∧
        checkValV2 p ty = true
    exact checkValV2Nth_iff (p := p) (i := i) (vs := ts)

/-- Exact inversion and introduction law for `checkValV2` at payload enums
`MirTy.adtEnum`. -/
theorem checkValV2_adtEnum_iff {v : Val} {lay : AdtEnumLayout}
    {vs : List MirTy} :
    checkValV2 v (.adtEnum lay vs) = true ↔
      ∃ i : Nat, ∃ p : Val,
        v = .adtVal i p ∧ checkValV2Nth p i vs = true := by
  constructor
  · intro h
    cases v with
    | adtVal i p => exact ⟨i, p, rfl, h⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
    | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨i, p, hv, hNth⟩
    subst hv
    exact hNth

/-- Empty field/element-list equivalence for `checkValV2List`. -/
theorem checkValV2List_nil_iff {vs : List Val} :
    checkValV2List vs [] = true ↔ vs = [] := by
  constructor
  · intro h
    cases vs with
    | nil => rfl
    | cons _ _ => cases h
  · intro h
    subst h
    rfl

/-- Cons-cell equivalence for `checkValV2List`. -/
theorem checkValV2List_cons_iff {vs : List Val} {ty : MirTy}
    {tys : List MirTy} :
    checkValV2List vs (ty :: tys) = true ↔
      ∃ v rest, vs = v :: rest ∧
        checkValV2 v ty = true ∧ checkValV2List rest tys = true := by
  constructor
  · intro h
    cases vs with
    | nil => cases h
    | cons v rest =>
      dsimp only [checkValV2List] at h
      cases hV : checkValV2 v ty with
      | false => rw [hV] at h; cases h
      | true =>
        rw [hV] at h
        exact ⟨v, rest, rfl, hV, h⟩
  · intro ⟨v, rest, hEq, hV, hRest⟩
    subst hEq
    change (checkValV2 v ty && checkValV2List rest tys) = true
    rw [hV, hRest]
    rfl

/-- Exact inversion and introduction law for `checkValV2` at tuples
`MirTy.tuple`. -/
theorem checkValV2_tuple_iff {v : Val} {ts : List MirTy} :
    checkValV2 v (.tuple ts) = true ↔
      ∃ vs : List Val, v = .tuple vs ∧ checkValV2List vs ts = true := by
  constructor
  · intro h
    cases v with
    | tuple vs => exact ⟨vs, rfl, h⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨vs, hv, hL⟩
    subst hv
    exact hL

/-- Exact inversion and introduction law for `checkValV2` at structs
`MirTy.struct_`. -/
theorem checkValV2_struct_iff {v : Val} {lay : StructLayout}
    {fs : List MirTy} :
    checkValV2 v (.struct_ lay fs) = true ↔
      ∃ vs : List Val, v = .tuple vs ∧ checkValV2List vs fs = true := by
  constructor
  · intro h
    cases v with
    | tuple vs => exact ⟨vs, rfl, h⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨vs, hv, hL⟩
    subst hv
    exact hL

/-- Empty parameter-list equivalence for `checkArgsMatchV2`. -/
theorem checkArgsMatchV2_nil_iff {args : List Val} :
    checkArgsMatchV2 args [] = true ↔ args = [] := by
  constructor
  · intro h
    cases args with
    | nil => rfl
    | cons _ _ => cases h
  · intro h
    subst h
    rfl

/-- Cons-cell equivalence for `checkArgsMatchV2`. -/
theorem checkArgsMatchV2_cons_iff {args : List Val} {ty : MirTy}
    {tys : List MirTy} :
    checkArgsMatchV2 args (ty :: tys) = true ↔
      ∃ v rest, args = v :: rest ∧
        checkValV2 v ty = true ∧ checkArgsMatchV2 rest tys = true := by
  constructor
  · intro h
    cases args with
    | nil => cases h
    | cons v rest =>
      dsimp only [checkArgsMatchV2] at h
      cases hV : checkValV2 v ty with
      | false => rw [hV] at h; cases h
      | true =>
        rw [hV] at h
        exact ⟨v, rest, rfl, hV, h⟩
  · intro ⟨v, rest, hEq, hV, hRest⟩
    subst hEq
    change (checkValV2 v ty && checkArgsMatchV2 rest tys) = true
    rw [hV, hRest]
    rfl

/-- Generic singleton inversion for `checkArgsMatchV2 args [t0] = true`. -/
theorem checkArgsMatchV2_singleton_inv {args : List Val} {t0 : MirTy}
    (h : checkArgsMatchV2 args [t0] = true) :
    ∃ v0 : Val, args = [v0] ∧ checkValV2 v0 t0 = true := by
  cases args with
  | nil => cases h
  | cons v0 rest =>
    cases rest with
    | cons _ _ =>
      dsimp only [checkArgsMatchV2] at h
      cases hV0 : checkValV2 v0 t0 <;> rw [hV0] at h <;> cases h
    | nil =>
      dsimp only [checkArgsMatchV2] at h
      cases hV0 : checkValV2 v0 t0 with
      | false => rw [hV0] at h; cases h
      | true => exact ⟨v0, rfl, hV0⟩

/-- Generic pair inversion for `checkArgsMatchV2 args [t0, t1] = true`. -/
theorem checkArgsMatchV2_pair_inv {args : List Val} {t0 t1 : MirTy}
    (h : checkArgsMatchV2 args [t0, t1] = true) :
    ∃ v0 v1 : Val, args = [v0, v1] ∧
      checkValV2 v0 t0 = true ∧ checkValV2 v1 t1 = true := by
  cases args with
  | nil => cases h
  | cons v0 rest1 =>
    cases rest1 with
    | nil =>
      dsimp only [checkArgsMatchV2] at h
      cases hV0 : checkValV2 v0 t0 <;> rw [hV0] at h <;> cases h
    | cons v1 rest2 =>
      cases rest2 with
      | cons _ _ =>
        dsimp only [checkArgsMatchV2] at h
        cases hV0 : checkValV2 v0 t0 with
        | false => rw [hV0] at h; cases h
        | true =>
          rw [hV0] at h
          cases hV1 : checkValV2 v1 t1 <;> rw [hV1] at h <;> cases h
      | nil =>
        dsimp only [checkArgsMatchV2] at h
        cases hV0 : checkValV2 v0 t0 with
        | false => rw [hV0] at h; cases h
        | true =>
          rw [hV0] at h
          cases hV1 : checkValV2 v1 t1 with
          | false => rw [hV1] at h; cases h
          | true => exact ⟨v0, v1, rfl, hV0, hV1⟩

/-- Invert `checkArgsMatchV2 args [.ref reqMut (.slice (.int .i8 false))]`. -/
theorem checkArgsMatchV2_slice_u8_inv {reqMut : Mutability} {args : List Val}
    (h : checkArgsMatchV2 args [.ref reqMut (.slice (.int .i8 false))] = true) :
    ∃ (ptrAid : Option AllocId) (ptrOff : UInt64) (len : UInt64),
      args = [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len] := by
  let ⟨v0, hv0, hMatch⟩ := checkArgsMatchV2_singleton_inv h
  let ⟨ptr, len, hPtr, hW⟩ := checkValV2_slice_u8_inv hMatch
  cases ptr with
  | mk ptrAid ptrOff ptrW =>
    dsimp only at hW
    subst hW hPtr hv0
    exact ⟨ptrAid, ptrOff, len, rfl⟩

/-- Invert `checkArgsMatchV2` for `[&'a [u8] / &'a mut [u8], usize]`. -/
theorem checkArgsMatchV2_slice_u8_isize_inv {reqMut : Mutability}
    {args : List Val}
    (h : checkArgsMatchV2 args
      [.ref reqMut (.slice (.int .i8 false)), .int .isize false] = true) :
    ∃ (ptr : PtrVal) (len : UInt64) (midBits : BitVec 128),
      args = [.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩] ∧
      ptr.width = .isize ∧
      ScalarVal.wf ⟨.isize, false, midBits⟩ = true := by
  let ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv h
  let ⟨ptr, len, hv0, hPtrW⟩ := checkValV2_slice_u8_inv h0
  let ⟨midBits, hv1, hMidWf⟩ := checkValV2_isize_inv h1
  subst hv0 hv1 hArgs
  exact ⟨ptr, len, midBits, rfl, hPtrW, hMidWf⟩

/-- Invert `ValidEntryArgsV2` for one `&[u8]`/`&mut [u8]` slice param. -/
theorem validEntryArgsV2_slice_u8_inv {body : Body} {reqMut : Mutability}
    {q : Query}
    (hParams : (body.locals.drop 1).take body.argumentCount =
      [.ref reqMut (.slice (.int .i8 false))])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ (ptrAid : Option AllocId) (ptrOff : UInt64) (len : UInt64),
      q.args = [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len] ∧
      validCallerMemory q.callerMem = true ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) reqMut
        (.slice (.int .i8 false)) (.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len) =
        .ok () := by
  let ⟨hCM, hMatch, hRefs, _⟩ := hValid
  have hMatch' :
      checkArgsMatchV2 q.args
        [.ref reqMut (.slice (.int .i8 false))] = true := by
    rw [← hParams]; exact hMatch
  let ⟨ptrAid, ptrOff, len, hArgs⟩ := checkArgsMatchV2_slice_u8_inv hMatch'
  refine ⟨ptrAid, ptrOff, len, hArgs, hCM, ?_⟩
  have hRefs' :
      refsValidInMemList (entryMemoryWithCaller q.callerMem)
        [.ref reqMut (.slice (.int .i8 false))]
        [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len] = true := by
    rw [← hParams, ← hArgs]; exact hRefs
  dsimp only [refsValidInMemList, refsValidInMem] at hRefs'
  cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) reqMut
      (.slice (.int .i8 false)) (.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len) with
  | error k => rw [hR] at hRefs'; cases hRefs'
  | ok u => cases u; rfl

end Anneal.MirWp

end
