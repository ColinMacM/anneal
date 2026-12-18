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
public import Anneal.MirWp.V2Memory.Refs
public import Anneal.MirWp.V2Memory.RefValidVec

public section

/-!
# Profile v2 allocation-list frame invariance, `initStateV2_ok_of*`, places/rvalues, slice `CoreCallOp`, and return terminators. (`Anneal.MirWp.V2Memory.InitPlaces`)
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics
open V2Memory.Internal

private theorem heapElemsOfV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (elem : MirTy) (p : PtrVal)
    (n : Nat) : heapElemsOfV2 m1 elem p n = heapElemsOfV2 m2 elem p n := by
  unfold heapElemsOfV2
  rw [hEq]


private theorem ownedHeapBufValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (elem : MirTy)
    (p : PtrVal) (cap len : UInt64) :
    ownedHeapBufValidInMem m1 isMut elem p cap len =
      ownedHeapBufValidInMem m2 isMut elem p cap len := by
  cases m1 with
  | mk n1 a1 _ =>
    cases m2 with
    | mk n2 a2 _ =>
      dsimp only at hEq
      subst hEq
      rfl

private theorem recAllValsV2_congr
    {f g : List AllocId → Val → Except FaultKind (List AllocId)}
    (h : ∀ vis v, f vis v = g vis v) :
    ∀ vis vs, recAllValsV2 f vis vs = recAllValsV2 g vis vs
  | _, [] => rfl
  | vis, v :: vs => by
    unfold recAllValsV2
    rw [h vis v]
    cases g vis v with
    | error k => rfl
    | ok vis' => exact recAllValsV2_congr h vis' vs

private theorem recEnterBufV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    {r1 r2 : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    (hr : ∀ vis t v, r1 vis t v = r2 vis t v) (vis : List AllocId)
    (elem : MirTy) (p : PtrVal) (cap len : UInt64) :
    recEnterBufV2 m1 isMut r1 vis elem p cap len =
      recEnterBufV2 m2 isMut r2 vis elem p cap len := by
  have hBody : ∀ vis' : List AllocId,
      (match ownedHeapBufValidInMem m1 isMut elem p cap len with
       | Except.error k => Except.error k
       | Except.ok () =>
         if !tyHasHeapHandleV2 elem then
           Except.ok vis'
         else
           match heapElemsOfV2 m1 elem p len.toNat with
           | Except.error k => Except.error k
           | Except.ok vs => recAllValsV2 (fun vs' v => r1 vs' elem v) vis' vs) =
      (match ownedHeapBufValidInMem m2 isMut elem p cap len with
       | Except.error k => Except.error k
       | Except.ok () =>
         if !tyHasHeapHandleV2 elem then
           Except.ok vis'
         else
           match heapElemsOfV2 m2 elem p len.toNat with
           | Except.error k => Except.error k
           | Except.ok vs => recAllValsV2 (fun vs' v => r2 vs' elem v) vis' vs) := by
    intro vis'
    rw [ownedHeapBufValidInMem_allocations_eq hEq,
      heapElemsOfV2_allocations_eq hEq]
    cases ownedHeapBufValidInMem m2 isMut elem p cap len with
    | error k => rfl
    | ok u =>
      cases u
      cases tyHasHeapHandleV2 elem with
      | false => rfl
      | true =>
        cases heapElemsOfV2 m2 elem p len.toNat with
        | error k => rfl
        | ok vs =>
          dsimp only
          exact recAllValsV2_congr (fun vs' v => hr vs' elem v) vis' vs
  unfold recEnterBufV2
  dsimp only
  cases p.allocId with
  | none =>
    dsimp only
    exact hBody vis
  | some aid =>
    dsimp only
    cases allocIdListContains aid vis with
    | true => rfl
    | false => exact hBody (aid :: vis)

mutual
  private theorem recOwnedWalkV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (isMut : Bool)
      {r1 r2 : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hr : ∀ vis t v, r1 vis t v = r2 vis t v) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (ty : MirTy)
        (v : Val),
        recOwnedWalkV2 m1 isMut r1 self vis ty v =
          recOwnedWalkV2 m2 isMut r2 self vis ty v
    | _, vis, .recAdt j defn, v => by
      dsimp only [recOwnedWalkV2]
      exact recOwnedWalkV2_allocations_eq hEq isMut hr _ vis defn v
    | self, vis, .struct_ _ fs, v => by
      cases v with
      | tuple vs =>
        dsimp only [recOwnedWalkV2]
        exact recOwnedWalkListV2_allocations_eq hEq isMut hr self vis fs vs
      | _ => rfl
    | self, vis, .tuple fs, v => by
      cases v with
      | tuple vs =>
        dsimp only [recOwnedWalkV2]
        exact recOwnedWalkListV2_allocations_eq hEq isMut hr self vis fs vs
      | _ => rfl
    | self, vis, .option inner, v => by
      cases v with
      | optionVal o =>
        cases o with
        | none => rfl
        | some w =>
          dsimp only [recOwnedWalkV2]
          exact recOwnedWalkV2_allocations_eq hEq isMut hr self vis inner w
      | _ => rfl
    | self, vis, .vec e, v => by
      cases v with
      | vec p cap len =>
        dsimp only [recOwnedWalkV2]
        cases recResolveV2 self e with
        | none => rfl
        | some e' =>
          cases Nat.blt cap.toNat isizeMaxBytes with
          | false => rfl
          | true => exact recEnterBufV2_allocations_eq hEq isMut hr _ _ _ _ _
      | _ => rfl
    | self, vis, .box pt, v => by
      cases v with
      | boxPtr p o =>
        cases o with
        | some len =>
          cases pt with
          | slice e =>
            dsimp only [recOwnedWalkV2]
            cases recResolveV2 self e with
            | none => rfl
            | some e' =>
              exact recEnterBufV2_allocations_eq hEq isMut hr _ _ _ _ _
          | _ => rfl
        | none =>
          -- Case on `pt` to reduce the walk's match, then fold it back so
          -- that one proof names `recResolveV2 self pt` for every `pt`.
          cases hpt : pt <;>
          ( dsimp only [recOwnedWalkV2]
            rw [← hpt]
            cases recResolveV2 self pt with
            | none => rfl
            | some pt' =>
              dsimp only
              rw [recEnterBufV2_allocations_eq hEq isMut hr])
      | _ => cases pt <;> rfl
    | self, vis, .array elem n, v => by
      cases v with
      | array vs =>
        dsimp only [recOwnedWalkV2]
        cases recResolveV2 self elem with
        | none => rfl
        | some _ =>
          dsimp only
          cases Nat.beq vs.length n with
          | false => rfl
          | true =>
            exact recAllValsV2_congr
              (fun vis' x =>
                recOwnedWalkV2_allocations_eq hEq isMut hr self vis' elem x)
              vis vs
      | _ => rfl
    | self, vis, .adtEnum _ ts, v => by
      cases v with
      | adtVal i p =>
        dsimp only [recOwnedWalkV2]
        exact recOwnedWalkNthV2_allocations_eq hEq isMut hr self vis p i ts
      | _ => rfl
    | self, vis, .unsafeCell inner, v => by
      dsimp only [recOwnedWalkV2]
      exact recOwnedWalkV2_allocations_eq hEq isMut hr self vis inner v
    | self, vis, .atomic inner, v => by
      dsimp only [recOwnedWalkV2]
      exact recOwnedWalkV2_allocations_eq hEq isMut hr self vis inner v
    | _, _, .bool, _ | _, _, .int _ _, _ | _, _, .nonZero _ _, _ | _, _, .float _, _ | _, _, .simd _ _ _, _ | _, _, .fnDef _, _ | _, _, .fnPtr _, _ | _, _, .union_ _ _, _ | _, _, .unit, _ | _, _, .never, _
    | _, _, .char, _ | _, _, .ordering, _ | _, _, .enum _, _
    | _, _, .rawPtr _ _, _ | _, _, .slice _, _ | _, _, .rangeTo _, _
    | _, _, .rangeFrom _, _ | _, _, .range _, _ | _, _, .unsupported, _
    | _, _, .ref _ _, _ | _, _, .recSelf _, _
    | _, _, .dynTrait _, _ | _, _, .dynMetadata _, _
    | _, _, .str, _ | _, _, .fmtFormatter, _ => rfl

  private theorem recOwnedWalkListV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (isMut : Bool)
      {r1 r2 : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hr : ∀ vis t v, r1 vis t v = r2 vis t v) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (ts : List MirTy)
        (vs : List Val),
        recOwnedWalkListV2 m1 isMut r1 self vis ts vs =
          recOwnedWalkListV2 m2 isMut r2 self vis ts vs
    | _, _, [], [] => rfl
    | _, _, [], _ :: _ | _, _, _ :: _, [] => rfl
    | self, vis, t :: ts, v :: vs => by
      dsimp only [recOwnedWalkListV2]
      rw [recOwnedWalkV2_allocations_eq hEq isMut hr self vis t v]
      cases recOwnedWalkV2 m2 isMut r2 self vis t v with
      | error k => rfl
      | ok vis' =>
        exact recOwnedWalkListV2_allocations_eq hEq isMut hr self vis' ts vs

  private theorem recOwnedWalkNthV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (isMut : Bool)
      {r1 r2 : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hr : ∀ vis t v, r1 vis t v = r2 vis t v) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (p : Val) (i : Nat)
        (ts : List MirTy),
        recOwnedWalkNthV2 m1 isMut r1 self vis p i ts =
          recOwnedWalkNthV2 m2 isMut r2 self vis p i ts
    | _, _, _, _, [] => rfl
    | self, vis, p, 0, t :: _ => by
      unfold recOwnedWalkNthV2
      exact recOwnedWalkV2_allocations_eq hEq isMut hr self vis t p
    | self, vis, p, i + 1, _ :: ts => by
      unfold recOwnedWalkNthV2
      exact recOwnedWalkNthV2_allocations_eq hEq isMut hr self vis p i ts
end

private theorem recOwnedValidAtV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) :
    ∀ (fuel : Nat) (vis : List AllocId) (ty : MirTy) (v : Val),
      recOwnedValidAtV2 m1 isMut fuel vis ty v =
        recOwnedValidAtV2 m2 isMut fuel vis ty v
  | 0, _, _, _ => rfl
  | fuel + 1, vis, ty, v => by
    unfold recOwnedValidAtV2
    exact recOwnedWalkV2_allocations_eq hEq isMut
      (recOwnedValidAtV2_allocations_eq hEq isMut fuel) none vis ty v

private theorem recOwnedValidFromV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    (vis : List AllocId) (ty : MirTy) (v : Val) :
    recOwnedValidFromV2 m1 isMut vis ty v =
      recOwnedValidFromV2 m2 isMut vis ty v := by
  unfold recOwnedValidFromV2
  rw [hEq, recOwnedValidAtV2_allocations_eq hEq]

private theorem recOwnedValidV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (ty : MirTy)
    (v : Val) :
    recOwnedValidV2 m1 isMut ty v = recOwnedValidV2 m2 isMut ty v := by
  unfold recOwnedValidV2
  rw [hEq, recOwnedValidAtV2_allocations_eq hEq]

/-- `ownedValidInMem` depends only on `m.allocations`. -/
theorem ownedValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (ty : MirTy)
    (v : Val) :
    ownedValidInMem m1 isMut ty v = ownedValidInMem m2 isMut ty v :=
  recOwnedValidV2_allocations_eq hEq isMut ty v


private theorem sliceRefRawCheck_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (sz al : Nat)
    (p : PtrVal) (len : UInt64) :
    sliceRefRawCheck m1 isMut sz al p len =
      sliceRefRawCheck m2 isMut sz al p len := by
  cases m1 with
  | mk n1 a1 _ =>
    cases m2 with
    | mk n2 a2 _ =>
      dsimp only at hEq
      subst hEq
      rfl

private theorem sliceFromRawPartsCheck_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (sz al : Nat)
    (p : PtrVal) (len : UInt64) :
    sliceFromRawPartsCheck m1 isMut sz al p len =
      sliceFromRawPartsCheck m2 isMut sz al p len := by
  cases m1 with
  | mk n1 a1 _ =>
    cases m2 with
    | mk n2 a2 _ =>
      dsimp only at hEq
      subst hEq
      rfl

-- Stated for the partial application so that `rw` can rewrite it under the
-- `.ptr innerP` arm of `refValidInMem`, without splitting that match.
private theorem sharedIntRefValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (w : IntWidth) (sg : Bool) :
    sharedIntRefValidInMem m1 w sg = sharedIntRefValidInMem m2 w sg := by
  cases m1 with
  | mk n1 a1 _ =>
    cases m2 with
    | mk n2 a2 _ =>
      dsimp only at hEq
      subst hEq
      rfl

private theorem refChunksValidWith_congr
    {f1 f2 : List AllocByte → Except FaultKind Unit}
    (hf : ∀ bs, f1 bs = f2 bs) (chunkSize : Nat) :
    ∀ (n : Nat) (bs : List AllocByte),
      refChunksValidWith f1 chunkSize n bs =
        refChunksValidWith f2 chunkSize n bs
  | 0, _ => rfl
  | n + 1, bs => by
    unfold refChunksValidWith
    rw [hf]
    cases f2 (bs.take chunkSize) with
    | error k => rfl
    | ok u => cases u; exact refChunksValidWith_congr hf chunkSize n _

mutual
  private theorem refPointeeBytesValidV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (isMut : Bool)
      (vis : List AllocId) :
      ∀ (ty : MirTy) (bs : List AllocByte),
        refPointeeBytesValidV2 m1 isMut vis ty bs =
          refPointeeBytesValidV2 m2 isMut vis ty bs
    | .unsafeCell _, _ => rfl
    | .atomic _, _ => rfl
    | .struct_ l fs, bs => by
      dsimp only [refPointeeBytesValidV2]
      cases tyContainsUnsafeCellOrAtomic (.struct_ l fs) with
      | false =>
        rw [ite_bool_true (rfl : (!false) = true),
            ite_bool_true (rfl : (!false) = true)]
        cases decodeValV2 profileV2TargetEndian (.struct_ l fs) bs with
        | error k => rfl
        | ok o =>
          cases o with
          | none => rfl
          | some d => exact recOwnedValidFromV2_allocations_eq hEq isMut vis _ d
      | true =>
        rw [ite_bool_false (rfl : (!true) = false),
            ite_bool_false (rfl : (!true) = false)]
        exact refStructFieldsValidV2_allocations_eq hEq isMut vis bs l.fieldOffsets fs
    | .array elem len, bs => by
      dsimp only [refPointeeBytesValidV2]
      cases tyContainsUnsafeCellOrAtomic elem with
      | false =>
        rw [ite_bool_true (rfl : (!false) = true),
            ite_bool_true (rfl : (!false) = true)]
        cases decodeValV2 profileV2TargetEndian (.array elem len) bs with
        | error k => rfl
        | ok o =>
          cases o with
          | none => rfl
          | some d => exact recOwnedValidFromV2_allocations_eq hEq isMut vis _ d
      | true =>
        rw [ite_bool_false (rfl : (!true) = false),
            ite_bool_false (rfl : (!true) = false)]
    | .recAdt id defn, bs => by
      dsimp only [refPointeeBytesValidV2]
      cases tyContainsUnsafeCellOrAtomic (.recAdt id defn) with
      | false =>
        rw [ite_bool_true (rfl : (!false) = true),
            ite_bool_true (rfl : (!false) = true)]
        cases decodeValV2 profileV2TargetEndian (.recAdt id defn) bs with
        | error k => rfl
        | ok o =>
          cases o with
          | none => rfl
          | some d => exact recOwnedValidFromV2_allocations_eq hEq isMut vis _ d
      | true =>
        rw [ite_bool_false (rfl : (!true) = false),
            ite_bool_false (rfl : (!true) = false)]
        exact refPointeeBytesValidV2_allocations_eq hEq isMut vis defn bs
    | .bool, bs | .int _ _, bs | .unit, bs | .never, bs
    | .char, bs | .ordering, bs | .enum _, bs | .tuple _, bs
    | .ref _ _, bs | .rawPtr _ _, bs | .slice _, bs | .str, bs
    | .vec _, bs | .box _, bs | .rangeTo _, bs | .rangeFrom _, bs
    | .range _, bs | .option _, bs | .union_ _ _, bs
    | .recSelf _, bs | .adtEnum _ _, bs | .nonZero _ _, bs
    | .float _, bs | .dynTrait _, bs | .dynMetadata _, bs
    | .fmtFormatter, bs | .simd _ _ _, bs | .fnDef _, bs
    | .fnPtr _, bs | .unsupported, bs => by
      dsimp only [refPointeeBytesValidV2]
      cases tyContainsUnsafeCellOrAtomic _ with
      | true => rw [ite_bool_true rfl, ite_bool_true rfl]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        cases decodeValV2 profileV2TargetEndian _ bs with
        | error k => rfl
        | ok o =>
          cases o with
          | none => rfl
          | some d => exact recOwnedValidFromV2_allocations_eq hEq isMut vis _ d

  private theorem refStructFieldsValidV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (isMut : Bool)
      (vis : List AllocId) (bs : List AllocByte) :
      ∀ (offs : List Nat) (fs : List MirTy),
        refStructFieldsValidV2 m1 isMut vis bs offs fs =
          refStructFieldsValidV2 m2 isMut vis bs offs fs
    | [], [] => rfl
    | off :: offs, f :: fs => by
      dsimp only [refStructFieldsValidV2]
      cases layoutOfTyV2 f with
      | none => rfl
      | some fLay =>
        dsimp only
        rw [refPointeeBytesValidV2_allocations_eq hEq isMut vis f]
        cases refPointeeBytesValidV2 m2 isMut vis f ((bs.drop off).take fLay.size) with
        | error k => rfl
        | ok u => cases u; exact refStructFieldsValidV2_allocations_eq hEq isMut vis bs offs fs
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
end

private theorem ptrValidInMemFromV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    (outerVis : List AllocId) (pointee : MirTy) (p : PtrVal) :
    ptrValidInMemFromV2 m1 isMut outerVis pointee p =
      ptrValidInMemFromV2 m2 isMut outerVis pointee p := by
  -- Case on each discriminant that binds the decoded value, so that the
  -- rewrite meets `recOwnedValidFromV2` outside any binder (no `funext`).
  unfold ptrValidInMemFromV2
  rw [hEq]
  cases layoutOfTyV2 pointee with
  | none => rfl
  | some lay =>
    dsimp only
    cases p.allocId with
    | none =>
      dsimp only
      cases tyContainsUnsafeCellOrAtomic pointee with
      | true =>
        rw [ite_bool_true rfl, ite_bool_true rfl]
        rw [refPointeeBytesValidV2_allocations_eq hEq]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        cases decodeValV2 profileV2TargetEndian pointee [] with
        | error k => rfl
        | ok o =>
          cases o with
          | none => rfl
          | some d => dsimp only; rw [recOwnedValidFromV2_allocations_eq hEq]
    | some aid =>
      dsimp only
      cases findAllocation aid m2.allocations with
      | none => rfl
      | some a =>
        dsimp only
        cases tyContainsUnsafeCellOrAtomic pointee with
        | true =>
          rw [ite_bool_true rfl, ite_bool_true rfl]
          rw [refPointeeBytesValidV2_allocations_eq hEq]
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl]
          cases decodeValV2 profileV2TargetEndian pointee
              ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
          | error k => rfl
          | ok o =>
            cases o with
            | none => rfl
            | some d => dsimp only; rw [recOwnedValidFromV2_allocations_eq hEq]

private theorem sliceNonIntBody_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (elem : MirTy)
    (lay : LayoutData) (p : PtrVal) (len : UInt64) :
    sliceNonIntBody m1 isMut elem lay p len =
      sliceNonIntBody m2 isMut elem lay p len := by
  unfold sliceNonIntBody
  rw [sliceRefRawCheck_allocations_eq hEq]
  cases sliceRefRawCheck m2 isMut lay.size lay.alignLog2 p len with
  | error k => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some a =>
      dsimp only
      cases tyContainsUnsafeCellOrAtomic elem with
      | true =>
        rw [ite_bool_true rfl, ite_bool_true rfl]
        cases isDirectCellOrAtomic elem with
        | true => rw [ite_bool_true rfl, ite_bool_true rfl]
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl]
          rw [refChunksValidWith_congr
            (refPointeeBytesValidV2_allocations_eq hEq isMut [a.allocId] _)]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        cases validateSliceElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
            len.toNat with
        | error k => rfl
        | ok u =>
          cases u
          cases decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
              len.toNat with
          | error k => rfl
          | ok vs =>
            dsimp only
            rw [hEq, recAllValsV2_congr
              (fun vis v => recOwnedValidAtV2_allocations_eq hEq _
                (m2.allocations.length + 2) vis elem v)
              [a.allocId] vs]

private theorem checkAllValsWith_congr {f g : Val → Except FaultKind Unit}
    (hfg : ∀ v, f v = g v) :
    ∀ vs, checkAllValsWith f vs = checkAllValsWith g vs
  | [] => rfl
  | v :: vs => by
    unfold checkAllValsWith
    rw [hfg v]
    cases g v with
    | error _ => rfl
    | ok _ => exact checkAllValsWith_congr hfg vs

private theorem checkAllFieldsWith_congr {f g : MirTy → Val → Except FaultKind Unit}
    (hfg : ∀ t v, f t v = g t v) :
    ∀ ts vs, checkAllFieldsWith f ts vs = checkAllFieldsWith g ts vs
  | [], [] => rfl
  | t :: ts, v :: vs => by
    unfold checkAllFieldsWith
    rw [hfg t v]
    cases g t v with
    | error _ => rfl
    | ok _ => exact checkAllFieldsWith_congr hfg ts vs
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

private theorem sliceValidInMemFromV2_allocations_eq_aux {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    (outerVis : List AllocId) (elem : MirTy) (p : PtrVal) (len : UInt64) :
    sliceValidInMemFromV2 m1 isMut outerVis elem p len =
      sliceValidInMemFromV2 m2 isMut outerVis elem p len := by
  unfold sliceValidInMemFromV2
  split
  · rfl
  · cases layoutOfTyV2 elem with
    | none => rfl
    | some lay =>
      dsimp only
      cases elem with
      | int _ _ => rw [sliceFromRawPartsCheck_allocations_eq hEq]
      | _ =>
        dsimp only
        split
        · rfl
        · rw [sliceRefRawCheck_allocations_eq hEq]
          cases sliceRefRawCheck m2 isMut lay.size lay.alignLog2 p len with
          | error _ => rfl
          | ok optAlloc =>
            dsimp only
            split
            · rfl
            · cases optAlloc with
              | none => rfl
              | some a =>
                dsimp only
                split
                · first
                    | rfl
                    | rw [refChunksValidWith_congr
                        (refPointeeBytesValidV2_allocations_eq hEq isMut (a.allocId :: outerVis) _)]
                · cases validateSliceElemsV2 _ a.bytes lay.size p.offsetBytes.toNat len.toNat with
                  | error _ => rfl
                  | ok u =>
                    cases u
                    dsimp only
                    split
                    · rfl
                    · cases decodeElemsV2 _ a.bytes lay.size p.offsetBytes.toNat len.toNat with
                      | error _ => rfl
                      | ok vs =>
                        dsimp only
                        rw [hEq, recAllValsV2_congr
                          (fun vis v => recOwnedValidAtV2_allocations_eq hEq isMut
                            (m2.allocations.length + 2) vis _ v)
                          (a.allocId :: outerVis) vs]

private theorem sharedRefValValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) :
    ∀ fuel ty v, sharedRefValValidInMem m1 fuel ty v = sharedRefValValidInMem m2 fuel ty v
  | 0, _, _ => rfl
  | fuel + 1, ty, v => by
    cases ty with
    | ref mKind pt =>
      cases mKind with
      | «mut» =>
        cases v with
        | ptr p =>
          cases pt with
          | str | slice _ => rfl
          | _ =>
            change ptrValidInMemFromV2 m1 true [] _ p = ptrValidInMemFromV2 m2 true [] _ p
            exact ptrValidInMemFromV2_allocations_eq hEq true [] _ p
        | slicePtr p len =>
          cases pt with
          | str =>
            unfold sharedRefValValidInMem
            rw [sliceFromRawPartsCheck_allocations_eq hEq]
          | slice elem =>
            unfold sharedRefValValidInMem
            exact sliceValidInMemFromV2_allocations_eq_aux hEq true [] elem p len
          | _ => rfl
        | _ => rfl
      | shared =>
        cases v with
        | slicePtr p len =>
          cases pt with
          | str =>
            unfold sharedRefValValidInMem
            rw [sliceFromRawPartsCheck_allocations_eq hEq]
          | slice elem =>
            unfold sharedRefValValidInMem
            cases layoutOfTyV2 elem with
            | none => rfl
            | some lay =>
              dsimp only
              split
              · rfl
              · rw [sliceRefRawCheck_allocations_eq hEq]
                cases sliceRefRawCheck m2 false lay.size lay.alignLog2 p len with
                | error _ => rfl
                | ok optAlloc =>
                  dsimp only
                  split
                  · rfl
                  · cases optAlloc with
                    | none => rfl
                    | some a =>
                      dsimp only
                      split
                      · cases decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat len.toNat with
                        | error _ => rfl
                        | ok vs => exact checkAllValsWith_congr (fun v => sharedRefValValidInMem_allocations_eq hEq fuel elem v) vs
                      · cases validateSliceElemsV2 elem a.bytes lay.size p.offsetBytes.toNat len.toNat with
                        | error _ => rfl
                        | ok u =>
                          cases u
                          dsimp only
                          split
                          · rfl
                          · cases decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat len.toNat with
                            | error _ => rfl
                            | ok vs =>
                              dsimp only
                              rw [hEq, recAllValsV2_congr
                                (fun vis v => recOwnedValidAtV2_allocations_eq hEq false
                                  (m2.allocations.length + 2) vis elem v)
                                [a.allocId] vs]
          | _ => rfl
        | ptr p =>
          change (if isSharedRefStructOrEnumTy pt then
              match layoutOfTyV2 pt, p.allocId with
              | some lay, some aid =>
                match findAllocation aid m1.allocations with
                | none => .error .undefined
                | some a =>
                  if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
                      !isAligned a p.offsetBytes.toNat lay.alignLog2 then
                    .error .undefined
                  else
                    match decodeValV2 profileV2TargetEndian pt
                        ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
                    | .ok (some dv) => sharedRefValValidInMem m1 fuel pt dv
                    | .ok none => .error .undefined
                    | .error k => .error k
              | _, _ => .error .undefined
            else ptrValidInMemFromV2 m1 false [] pt p) =
            (if isSharedRefStructOrEnumTy pt then
              match layoutOfTyV2 pt, p.allocId with
              | some lay, some aid =>
                match findAllocation aid m2.allocations with
                | none => .error .undefined
                | some a =>
                  if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
                      !isAligned a p.offsetBytes.toNat lay.alignLog2 then
                    .error .undefined
                  else
                    match decodeValV2 profileV2TargetEndian pt
                        ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
                    | .ok (some dv) => sharedRefValValidInMem m2 fuel pt dv
                    | .ok none => .error .undefined
                    | .error k => .error k
              | _, _ => .error .undefined
            else ptrValidInMemFromV2 m2 false [] pt p)
          cases isSharedRefStructOrEnumTy pt with
          | false =>
            rw [ite_bool_false rfl, ite_bool_false rfl]
            exact ptrValidInMemFromV2_allocations_eq hEq false [] pt p
          | true =>
            rw [ite_bool_true rfl, ite_bool_true rfl]
            cases layoutOfTyV2 pt with
            | none => rfl
            | some lay =>
              cases p.allocId with
              | none => rfl
              | some aid =>
                dsimp only
                rw [hEq]
                cases findAllocation aid m2.allocations with
                | none => rfl
                | some a =>
                  dsimp only
                  split
                  · rfl
                  · cases decodeValV2 profileV2TargetEndian pt ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
                    | error _ => rfl
                    | ok o =>
                      cases o with
                      | none => rfl
                      | some dv => exact sharedRefValValidInMem_allocations_eq hEq fuel pt dv
        | _ =>
          cases pt <;> rfl
    | struct_ _ fs =>
      cases v with
      | tuple vs =>
        exact checkAllFieldsWith_congr (fun ft fv => sharedRefValValidInMem_allocations_eq hEq fuel ft fv) fs vs
      | _ => rfl
    | adtEnum _ vs =>
      cases v with
      | adtVal i pv =>
        unfold sharedRefValValidInMem
        cases Trusted.MirSemantics.getElem? vs i with
        | none => rfl
        | some vt => exact sharedRefValValidInMem_allocations_eq hEq fuel vt pv
      | _ => rfl
    | array elem _ =>
      cases v with
      | array vs =>
        exact checkAllValsWith_congr (fun v => sharedRefValValidInMem_allocations_eq hEq fuel elem v) vs
      | _ => rfl
    | _ => rfl

private theorem sharedRefPtrValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (reqMut : Mutability) (pt : MirTy)
    (p : PtrVal) :
    sharedRefPtrValidInMem m1 reqMut pt p =
      sharedRefPtrValidInMem m2 reqMut pt p := by
  unfold sharedRefPtrValidInMem
  cases layoutOfTyV2 pt with
  | none => rfl
  | some lay =>
    cases p.allocId with
    | none => rfl
    | some aid =>
      dsimp only
      rw [hEq]
      cases findAllocation aid m2.allocations with
      | none => rfl
      | some a =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · cases decodeValV2 profileV2TargetEndian pt
                ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
            | error _ => rfl
            | ok o =>
              cases o with
              | none => rfl
              | some dv =>
                exact sharedRefValValidInMem_allocations_eq hEq (m2.allocations.length + 3) pt dv

private theorem refPtrBody_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (reqMut : Mutability) (pt : MirTy)
    (p : PtrVal) :
    refPtrBody m1 reqMut pt p = refPtrBody m2 reqMut pt p := by
  unfold refPtrBody
  split
  · split
    · exact sharedRefPtrValidInMem_allocations_eq hEq reqMut pt p
    · rfl
  rw [hEq]
  cases layoutOfTyV2 pt with
  | none => rfl
  | some lay =>
    cases p.allocId with
    | none =>
      cases tyContainsUnsafeCellOrAtomic pt with
      | true =>
        rw [ite_bool_true rfl, ite_bool_true rfl]
        rw [refPointeeBytesValidV2_allocations_eq hEq]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        cases decodeValV2 profileV2TargetEndian pt [] with
        | error k => rfl
        | ok o =>
          cases o with
          | none => rfl
          | some d => dsimp only; rw [ownedValidInMem_allocations_eq hEq]
    | some aid =>
      dsimp only
      cases findAllocation aid m2.allocations with
      | none => rfl
      | some a =>
        dsimp only
        cases tyContainsUnsafeCellOrAtomic pt with
        | true =>
          rw [ite_bool_true rfl, ite_bool_true rfl]
          rw [refPointeeBytesValidV2_allocations_eq hEq]
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl]
          cases decodeValV2 profileV2TargetEndian pt
              ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
          | error k => rfl
          | ok o =>
            cases o with
            | none => rfl
            | some d => dsimp only; rw [recOwnedValidFromV2_allocations_eq hEq]

private noncomputable def sliceNonIntFromBody (m : MemoryState) (isMut : Bool)
    (outerVis : List AllocId) (elem : MirTy) (lay : LayoutData) (p : PtrVal)
    (len : UInt64) : Except FaultKind Unit :=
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
                (refPointeeBytesValidV2 m isMut (a.allocId :: outerVis) elem)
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
                      (a.allocId :: outerVis) vs with
                  | .ok _ => .ok ()
                  | .error k => .error k

private theorem sliceValidInMemFromV2_nonint_eq (m : MemoryState) (isMut : Bool)
    (outerVis : List AllocId) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (hNotInt : v2IsIntMirTy elem = false) :
    sliceValidInMemFromV2 m isMut outerVis elem p len =
      if !isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem then
        .error .unsupported
      else match layoutOfTyV2 elem with
        | none => .error .unsupported
        | some lay => sliceNonIntFromBody m isMut outerVis elem lay p len := by
  cases elem with
  | int _ _ => cases hNotInt
  | _ => rfl

private theorem sliceNonIntFromBody_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    (outerVis : List AllocId) (elem : MirTy) (lay : LayoutData) (p : PtrVal)
    (len : UInt64) :
    sliceNonIntFromBody m1 isMut outerVis elem lay p len =
      sliceNonIntFromBody m2 isMut outerVis elem lay p len := by
  unfold sliceNonIntFromBody
  rw [sliceRefRawCheck_allocations_eq hEq]
  cases sliceRefRawCheck m2 isMut lay.size lay.alignLog2 p len with
  | error k => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some a =>
      dsimp only
      cases tyContainsUnsafeCellOrAtomic elem with
      | true =>
        rw [ite_bool_true rfl, ite_bool_true rfl]
        cases isDirectCellOrAtomic elem with
        | true => rw [ite_bool_true rfl, ite_bool_true rfl]
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl]
          rw [refChunksValidWith_congr
            (refPointeeBytesValidV2_allocations_eq hEq isMut (a.allocId :: outerVis) _)]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        cases validateSliceElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
            len.toNat with
        | error k => rfl
        | ok u =>
          cases u
          cases decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
              len.toNat with
          | error k => rfl
          | ok vs =>
            dsimp only
            rw [hEq, recAllValsV2_congr
              (fun vis v => recOwnedValidAtV2_allocations_eq hEq _
                (m2.allocations.length + 2) vis elem v)
              (a.allocId :: outerVis) vs]

private theorem sliceValidInMemFromV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    (outerVis : List AllocId) (elem : MirTy) (p : PtrVal) (len : UInt64) :
    sliceValidInMemFromV2 m1 isMut outerVis elem p len =
      sliceValidInMemFromV2 m2 isMut outerVis elem p len := by
  cases hInt : v2IsIntMirTy elem with
  | true =>
    let ⟨w, s, hws⟩ := eq_int_of_isIntMirTy hInt
    subst hws
    unfold sliceValidInMemFromV2
    cases layoutOfTyV2 (.int w s) with
    | none => rfl
    | some lay =>
      dsimp only
      rw [sliceFromRawPartsCheck_allocations_eq hEq]
  | false =>
    rw [sliceValidInMemFromV2_nonint_eq m1 isMut outerVis elem p len hInt,
        sliceValidInMemFromV2_nonint_eq m2 isMut outerVis elem p len hInt]
    cases layoutOfTyV2 elem with
    | none => rfl
    | some lay =>
      dsimp only
      rw [sliceNonIntFromBody_allocations_eq hEq]

private theorem refNestedRefBody_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (reqMut innerMut : Mutability)
    (innerPt : MirTy) (p : PtrVal) :
    refNestedRefBody m1 reqMut innerMut innerPt p =
      refNestedRefBody m2 reqMut innerMut innerPt p := by
  unfold refNestedRefBody
  rw [hEq]
  cases p.allocId with
  | none => rfl
  | some aid =>
    dsimp only
    cases findAllocation aid m2.allocations with
    | none => rfl
    | some a =>
      dsimp only
      cases decodeValV2 profileV2TargetEndian (.ref innerMut innerPt)
          ((a.bytes.drop p.offsetBytes.toNat).take 8) with
      | error k => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some w =>
          cases w with
          | ptr innerP =>
            dsimp only
            rw [ptrValidInMemFromV2_allocations_eq hEq]
          | _ => rfl

private theorem refValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (reqMut : Mutability)
    (pt : MirTy) (v : Val) :
    refValidInMem m1 reqMut pt v = refValidInMem m2 reqMut pt v := by
  cases hPS : isPtrOrSliceVal v with
  | false =>
    cases hDP : isDynPtrVal v with
    | false =>
      rw [refValidInMem_other_val_err m1 reqMut pt v hPS hDP,
          refValidInMem_other_val_err m2 reqMut pt v hPS hDP]
    | true =>
      let ⟨p, vt, hV⟩ := eq_dynPtr_of_isDynPtrVal hDP
      subst hV
      cases hDT : isDynTraitTy pt with
      | false =>
        rw [refValidInMem_dynPtr_nonDyn_err m1 reqMut pt p vt hDT,
            refValidInMem_dynPtr_nonDyn_err m2 reqMut pt p vt hDT]
      | true =>
        let ⟨tid, hPt⟩ := eq_dynTrait_of_isDynTraitTy hDT
        subst hPt
        unfold refValidInMem
        dsimp only
        cases p.allocId with
        | none => rfl
        | some aid => dsimp only; rw [hEq]
  | true =>
    cases eq_ptr_or_slicePtr_of_isPtrOrSliceVal hPS with
    | inl hPtr =>
      let ⟨p, hp⟩ := hPtr
      subst hp
      cases hRS : isRefOrStrTy pt with
      | false =>
        cases hFmt : MirTy.beq pt .fmtFormatter with
        | true =>
          have hPt : pt = .fmtFormatter := eq_fmtFormatter_of_beq hFmt
          subst hPt
          unfold refValidInMem
          rw [hEq]
        | false =>
          rw [refValidInMem_ptr_eq m1 reqMut pt p hRS hFmt,
              refValidInMem_ptr_eq m2 reqMut pt p hRS hFmt]
          exact refPtrBody_allocations_eq hEq reqMut pt p
      | true =>
        cases eq_ref_or_str_of_isRefOrStrTy hRS with
        | inl hStr => subst hStr; rfl
        | inr hRef =>
          let ⟨innerMut, innerPt, hRefEq⟩ := hRef
          subst hRefEq
          cases hSR : isSharedIntRef (.ref innerMut innerPt) with
          | true =>
            let ⟨hMutEq, w, s, hPtEq⟩ := eq_shared_int_ref_of_isSharedIntRef hSR
            subst hMutEq; subst hPtEq
            unfold refValidInMem
            dsimp only
            rw [hEq, sharedIntRefValidInMem_allocations_eq hEq]
          | false =>
            cases hStr : isStrTy innerPt with
            | true =>
              have hPtEq := eq_str_of_isStrTy hStr
              subst hPtEq
              cases innerMut <;> (
                unfold refValidInMem
                dsimp only
                rw [hEq]
                cases p.allocId with
                | none => rfl
                | some aid =>
                  dsimp only
                  cases findAllocation aid m2.allocations with
                  | none => rfl
                  | some a =>
                    dsimp only
                    cases decodeValV2 profileV2TargetEndian (.ref _ .str)
                        ((a.bytes.drop p.offsetBytes.toNat).take 16) with
                    | error k => rfl
                    | ok o =>
                      cases o with
                      | none => rfl
                      | some w =>
                        cases w with
                        | slicePtr innerP len =>
                          dsimp only
                          rw [sliceFromRawPartsCheck_allocations_eq hEq]
                        | _ => rfl)
            | false =>
              cases hSl : isSliceTy innerPt with
              | true =>
                let ⟨elem, hPtEq⟩ := eq_slice_of_isSliceTy hSl
                subst hPtEq
                cases innerMut <;> (
                  unfold refValidInMem
                  dsimp only
                  rw [hEq]
                  cases p.allocId with
                  | none => rfl
                  | some aid =>
                    dsimp only
                    cases findAllocation aid m2.allocations with
                    | none => rfl
                    | some a =>
                      dsimp only
                      cases decodeValV2 profileV2TargetEndian (.ref _ (.slice elem))
                          ((a.bytes.drop p.offsetBytes.toNat).take 16) with
                      | error k => rfl
                      | ok o =>
                        cases o with
                        | none => rfl
                        | some w =>
                          cases w with
                          | slicePtr innerP len =>
                            dsimp only
                            rw [sliceValidInMemFromV2_allocations_eq hEq]
                          | _ => rfl)
              | false =>
                rw [refValidInMem_nestedRef_eq m1 reqMut innerMut innerPt p hSR hStr hSl,
                    refValidInMem_nestedRef_eq m2 reqMut innerMut innerPt p hSR hStr hSl]
                exact refNestedRefBody_allocations_eq hEq reqMut innerMut innerPt p
    | inr hSp =>
      let ⟨p, len, hsp⟩ := hSp
      subst hsp
      cases pt with
      | str =>
        unfold refValidInMem
        dsimp only
        rw [sliceFromRawPartsCheck_allocations_eq hEq]
      | slice elem =>
        cases hInt : v2IsIntMirTy elem with
        | true =>
          let ⟨w, s, hws⟩ := eq_int_of_isIntMirTy hInt
          subst hws
          rw [refValidInMem_slice_int_eq m1 reqMut w s p len,
              refValidInMem_slice_int_eq m2 reqMut w s p len]
          cases layoutOfTyV2 (.int w s) with
          | none => rfl
          | some lay =>
            dsimp only
            rw [sliceFromRawPartsCheck_allocations_eq hEq]
        | false =>
          rw [refValidInMem_slice_nonint_eq m1 reqMut elem p len hInt,
              refValidInMem_slice_nonint_eq m2 reqMut elem p len hInt]
          split
          · split
            · rw [hEq]
              exact sharedRefValValidInMem_allocations_eq hEq _ _ _
            · rfl
          cases layoutOfTyV2 elem with
          | none => rfl
          | some lay =>
            dsimp only
            rw [sliceNonIntBody_allocations_eq hEq (Mutability.beq reqMut .mut)
              elem lay p len]
      | ref rm rpt =>
        unfold refValidInMem
        cases rm <;> cases rpt <;> rfl
      | _ =>
        unfold refValidInMem; rfl

private theorem stripUnsafeCell_not_unsafeCell :
    ∀ (ty inner : MirTy), stripUnsafeCell ty = .unsafeCell inner → False
  | .unsafeCell t, inner, h => stripUnsafeCell_not_unsafeCell t inner h
  | .bool, _, h | .int _ _, _, h | .unit, _, h | .never, _, h
  | .char, _, h | .ordering, _, h | .enum _, _, h | .tuple _, _, h
  | .ref _ _, _, h | .rawPtr _ _, _, h | .slice _, _, h | .str, _, h
  | .array _ _, _, h | .vec _, _, h | .box _, _, h | .rangeTo _, _, h
  | .rangeFrom _, _, h | .range _, _, h | .option _, _, h | .struct_ _ _, _, h
  | .union_ _ _, _, h | .recAdt _ _, _, h | .recSelf _, _, h | .adtEnum _ _, _, h
  | .nonZero _ _, _, h | .float _, _, h | .dynTrait _, _, h
  | .dynMetadata _, _, h | .fmtFormatter, _, h | .simd _ _ _, _, h
  | .fnDef _, _, h | .fnPtr _, _, h | .atomic _, _, h
  | .unsupported, _, h => by cases h

private theorem refsValidInMem_unsafeCell_eq
    (m : MemoryState) :
    ∀ (inner : MirTy) (v : Val),
      refsValidInMem m (.unsafeCell inner) v =
        refsValidInMem m (stripUnsafeCell inner) v
  | .unsafeCell inner', v => by
    have h1 : refsValidInMem m (.unsafeCell (.unsafeCell inner')) v =
        refsValidInMem m (.unsafeCell inner') v := by
      have hBothTrue : ∀ (ty : MirTy),
          (∀ reqMut pt, ty = .ref reqMut pt → False) →
          (∀ elem n, ty = .array elem n → False) →
          (∀ id defn, ty = .recAdt id defn → False) →
          (∀ l vs, ty = .adtEnum l vs → False) →
          (∀ inner'' innerV, ty = .option inner'' → v = .optionVal (some innerV) → False) →
          (∀ elem, ty = .option elem → v = .optionVal none → False) →
          (∀ elem bufPtr cap len, ty = .vec elem → v = .vec bufPtr cap len → False) →
          (∀ pt boxP optLen, ty = .box pt → v = .boxPtr boxP optLen → False) →
          (∀ ts vs, ty = .tuple ts → v = .tuple vs → False) →
          (∀ l ts vs, ty = .struct_ l ts → v = .tuple vs → False) →
          stripUnsafeCell inner' = ty →
          refsValidInMem m (.unsafeCell (.unsafeCell inner')) v =
            refsValidInMem m (.unsafeCell inner') v := by
        intro ty h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hS
        rw [Trusted.MirSemantics.refsValidInMem.eq_25 m (.unsafeCell inner') v
              (fun a b h => h1 a b (hS.symm.trans h))
              (fun a b h => h2 a b (hS.symm.trans h))
              (fun a b h => h3 a b (hS.symm.trans h))
              (fun a b h => h4 a b (hS.symm.trans h))
              (fun a b h => h5 a b (hS.symm.trans h))
              (fun a h => h6 a (hS.symm.trans h))
              (fun a b c d h => h7 a b c d (hS.symm.trans h))
              (fun a b c h => h8 a b c (hS.symm.trans h))
              (fun a b h => h9 a b (hS.symm.trans h))
              (fun a b c h => h10 a b c (hS.symm.trans h)),
            Trusted.MirSemantics.refsValidInMem.eq_25 m inner' v
              (fun a b h => h1 a b (hS.symm.trans h))
              (fun a b h => h2 a b (hS.symm.trans h))
              (fun a b h => h3 a b (hS.symm.trans h))
              (fun a b h => h4 a b (hS.symm.trans h))
              (fun a b h => h5 a b (hS.symm.trans h))
              (fun a h => h6 a (hS.symm.trans h))
              (fun a b c d h => h7 a b c d (hS.symm.trans h))
              (fun a b c h => h8 a b c (hS.symm.trans h))
              (fun a b h => h9 a b (hS.symm.trans h))
              (fun a b c h => h10 a b c (hS.symm.trans h))]
      cases hS : stripUnsafeCell inner' with
      | ref reqMut pt =>
        rw [Trusted.MirSemantics.refsValidInMem.eq_13 m (.unsafeCell inner') v reqMut pt hS,
            Trusted.MirSemantics.refsValidInMem.eq_13 m inner' v reqMut pt hS]
      | option elem =>
        cases v with
        | optionVal o =>
          cases o with
          | some iv =>
            rw [Trusted.MirSemantics.refsValidInMem.eq_14 m (.unsafeCell inner') elem iv hS,
                Trusted.MirSemantics.refsValidInMem.eq_14 m inner' elem iv hS]
          | none =>
            rw [Trusted.MirSemantics.refsValidInMem.eq_15 m (.unsafeCell inner') elem hS,
                Trusted.MirSemantics.refsValidInMem.eq_15 m inner' elem hS]
        | _ =>
          exact hBothTrue (.option elem)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hS
      | vec elem =>
        cases v with
        | vec bp cap len =>
          rw [Trusted.MirSemantics.refsValidInMem.eq_16 m (.unsafeCell inner') elem bp cap len hS,
              Trusted.MirSemantics.refsValidInMem.eq_16 m inner' elem bp cap len hS]
        | _ =>
          exact hBothTrue (.vec elem)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ h => by cases h)
            (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hS
      | box pt =>
        cases v with
        | boxPtr bp ol =>
          rw [Trusted.MirSemantics.refsValidInMem.eq_17 m (.unsafeCell inner') pt bp ol hS,
              Trusted.MirSemantics.refsValidInMem.eq_17 m inner' pt bp ol hS]
        | _ =>
          exact hBothTrue (.box pt)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ h => by cases h)
            (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hS
      | tuple ts =>
        cases v with
        | tuple vs =>
          rw [Trusted.MirSemantics.refsValidInMem.eq_18 m (.unsafeCell inner') ts vs hS,
              Trusted.MirSemantics.refsValidInMem.eq_18 m inner' ts vs hS]
        | _ =>
          exact hBothTrue (.tuple ts)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ h => by cases h)
            (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hS
      | array elem n =>
        cases v with
        | array vs =>
          rw [Trusted.MirSemantics.refsValidInMem.eq_19 m (.unsafeCell inner') elem n vs hS,
              Trusted.MirSemantics.refsValidInMem.eq_19 m inner' elem n vs hS]
        | _ =>
          rw [Trusted.MirSemantics.refsValidInMem.eq_20 m (.unsafeCell inner') _ elem n hS (fun _ h => by cases h),
              Trusted.MirSemantics.refsValidInMem.eq_20 m inner' _ elem n hS (fun _ h => by cases h)]
      | struct_ l ts =>
        cases v with
        | tuple vs =>
          rw [Trusted.MirSemantics.refsValidInMem.eq_21 m (.unsafeCell inner') ts vs l hS,
              Trusted.MirSemantics.refsValidInMem.eq_21 m inner' ts vs l hS]
        | _ =>
          exact hBothTrue (.struct_ l ts)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ h => by cases h)
            (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
            (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hS
      | recAdt id defn =>
        rw [Trusted.MirSemantics.refsValidInMem.eq_22 m (.unsafeCell inner') v id defn hS,
            Trusted.MirSemantics.refsValidInMem.eq_22 m inner' v id defn hS]
      | adtEnum l vs =>
        cases v with
        | adtVal i p =>
          cases p with
          | tuple pvs =>
            rw [Trusted.MirSemantics.refsValidInMem.eq_23 m (.unsafeCell inner') l vs i pvs hS,
                Trusted.MirSemantics.refsValidInMem.eq_23 m inner' l vs i pvs hS]
          | _ =>
            rw [Trusted.MirSemantics.refsValidInMem.eq_24 m (.unsafeCell inner') _ l vs hS (fun _ _ h => by cases h),
                Trusted.MirSemantics.refsValidInMem.eq_24 m inner' _ l vs hS (fun _ _ h => by cases h)]
        | _ =>
          rw [Trusted.MirSemantics.refsValidInMem.eq_24 m (.unsafeCell inner') _ l vs hS (fun _ _ h => by cases h),
              Trusted.MirSemantics.refsValidInMem.eq_24 m inner' _ l vs hS (fun _ _ h => by cases h)]
      | bool | int _ _ | unit | never | char | ordering
      | enum _ | rawPtr _ _ | slice _ | str | rangeTo _
      | rangeFrom _ | range _ | union_ _ _ | recSelf _ | nonZero _ _ | float _
      | dynTrait _ | dynMetadata _ | fmtFormatter | simd _ _ _
      | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | unsupported =>
        exact hBothTrue _
          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ h => by cases h)
          (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hS
    exact h1.trans (refsValidInMem_unsafeCell_eq m inner' v)
  | .option _, v => by
    cases v with
    | optionVal o => cases o <;> rfl
    | _ => rfl
  | .adtEnum _ _, v => by
    cases v with
    | adtVal _ p => cases p <;> rfl
    | _ => rfl
  | .bool, v | .int _ _, v | .unit, v | .never, v | .char, v | .ordering, v
  | .enum _, v | .tuple _, v | .ref _ _, v | .rawPtr _ _, v | .slice _, v
  | .str, v | .array _ _, v | .vec _, v | .box _, v | .rangeTo _, v
  | .rangeFrom _, v | .range _, v | .struct_ _ _, v | .union_ _ _, v
  | .recAdt _ _, v | .recSelf _, v | .nonZero _ _, v | .float _, v
  | .dynTrait _, v | .dynMetadata _, v | .fmtFormatter, v | .simd _ _ _, v
  | .fnDef _, v | .fnPtr _, v | .atomic _, v | .unsupported, v => by
    cases v <;> rfl

mutual
  /-- `refsValidInMem` depends only on `m.allocations`, not `m.nextAllocId`. -/
  theorem refsValidInMem_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) :
      ∀ (ty : MirTy) (v : Val),
        refsValidInMem m1 ty v = refsValidInMem m2 ty v
    | .ref reqMut pt, v => by
      rw [Trusted.MirSemantics.refsValidInMem.eq_1, Trusted.MirSemantics.refsValidInMem.eq_1,
        refValidInMem_allocations_eq hEq reqMut pt v]
    | .tuple fs, .tuple vs => refsValidInMemList_allocations_eq hEq fs vs
    | .tuple _, .scalar _ | .tuple _, .bool _ | .tuple _, .char _
    | .tuple _, .ordering _ | .tuple _, .unit | .tuple _, .enumVal _ _
    | .tuple _, .ptr _ | .tuple _, .slicePtr _ _
    | .tuple _, .dynPtr _ _ | .tuple _, .dynMeta _ | .tuple _, .rangeTo _
    | .tuple _, .rangeFrom _ | .tuple _, .range _ _ | .tuple _, .optionVal _
    | .tuple _, .array _ | .tuple _, .vec _ _ _ | .tuple _, .boxPtr _ _
    | .tuple _, .bytes _ | .tuple _, .adtVal _ _ => rfl
    | .array elem n, .array vs => by
      dsimp only [refsValidInMem]
      rw [ownedValidInMem_allocations_eq hEq,
        refsValidInMemArray_allocations_eq hEq elem vs]
    | .array elem n, .scalar _ | .array elem n, .bool _ | .array elem n, .char _
    | .array elem n, .ordering _ | .array elem n, .unit | .array elem n, .enumVal _ _
    | .array elem n, .ptr _ | .array elem n, .slicePtr _ _
    | .array elem n, .dynPtr _ _ | .array elem n, .dynMeta _ | .array elem n, .rangeTo _
    | .array elem n, .rangeFrom _ | .array elem n, .range _ _
    | .array elem n, .optionVal _ | .array elem n, .tuple _
    | .array elem n, .vec _ _ _ | .array elem n, .boxPtr _ _
    | .array elem n, .bytes _ | .array elem n, .adtVal _ _ => by
      dsimp only [refsValidInMem]
      rw [ownedValidInMem_allocations_eq hEq]
    | .option inner, .optionVal (some innerV) =>
      refsValidInMem_allocations_eq hEq inner innerV
    | .option _, .optionVal none => rfl
    | .option _, .scalar _ | .option _, .bool _ | .option _, .char _
    | .option _, .ordering _ | .option _, .unit | .option _, .enumVal _ _
    | .option _, .ptr _ | .option _, .slicePtr _ _
    | .option _, .dynPtr _ _ | .option _, .dynMeta _ | .option _, .rangeTo _
    | .option _, .rangeFrom _ | .option _, .range _ _ | .option _, .tuple _
    | .option _, .array _ | .option _, .vec _ _ _ | .option _, .boxPtr _ _
    | .option _, .bytes _ | .option _, .adtVal _ _ => rfl
    | .struct_ _ fs, .tuple vs => refsValidInMemList_allocations_eq hEq fs vs
    | .struct_ _ _, .scalar _ | .struct_ _ _, .ptr _
    | .struct_ _ _, .slicePtr _ _ | .struct_ _ _, .dynPtr _ _
    | .struct_ _ _, .dynMeta _ | .struct_ _ _, .vec _ _ _
    | .struct_ _ _, .boxPtr _ _ | .struct_ _ _, .rangeTo _
    | .struct_ _ _, .rangeFrom _ | .struct_ _ _, .range _ _
    | .struct_ _ _, .optionVal _ | .struct_ _ _, .bool _
    | .struct_ _ _, .char _ | .struct_ _ _, .ordering _
    | .struct_ _ _, .unit | .struct_ _ _, .enumVal _ _
    | .struct_ _ _, .array _ | .struct_ _ _, .bytes _
    | .struct_ _ _, .adtVal _ _ => rfl
    | .vec elem, v => by
      cases v with
      | vec bufPtr cap len =>
        dsimp only [refsValidInMem]
        rw [ownedValidInMem_allocations_eq hEq]
      | _ => rfl
    | .box pt, v => by
      cases v with
      | boxPtr boxP optLen =>
        dsimp only [refsValidInMem]
        rw [ownedValidInMem_allocations_eq hEq]
      | _ => rfl
    | .recAdt id defn, v => by
      cases v <;> (dsimp only [refsValidInMem]; rw [ownedValidInMem_allocations_eq hEq])
    | .bool, v | .int _ _, v | .nonZero _ _, v | .float _, v | .simd _ _ _, v | .unit, v | .never, v | .char, v | .str, v | .fnDef _, v | .fnPtr _, v | .union_ _ _, v
    | .ordering, v | .enum _, v | .rawPtr _ _, v | .slice _, v
    | .rangeTo _, v | .rangeFrom _, v | .range _, v | .recSelf _, v
    | .dynTrait _, v | .dynMetadata _, v | .fmtFormatter, v
    | .atomic _, v | .unsupported, v => by
      cases v <;> rfl
    | .unsafeCell inner, .tuple vs => by
      rw [refsValidInMem_unsafeCell_eq, refsValidInMem_unsafeCell_eq]
      cases hS : stripUnsafeCell inner with
      | unsafeCell t => exact False.elim (stripUnsafeCell_not_unsafeCell inner t hS)
      | ref reqMut pt =>
        rw [Trusted.MirSemantics.refsValidInMem.eq_1, Trusted.MirSemantics.refsValidInMem.eq_1,
          refValidInMem_allocations_eq hEq reqMut pt (.tuple vs)]
      | tuple fs => exact refsValidInMemList_allocations_eq hEq fs vs
      | struct_ _ fs => exact refsValidInMemList_allocations_eq hEq fs vs
      | array _ _ | recAdt _ _ | adtEnum _ _ =>
        dsimp only [refsValidInMem]; rw [ownedValidInMem_allocations_eq hEq]
      | _ => rfl
    | .unsafeCell inner, .array vs => by
      rw [refsValidInMem_unsafeCell_eq, refsValidInMem_unsafeCell_eq]
      cases hS : stripUnsafeCell inner with
      | unsafeCell t => exact False.elim (stripUnsafeCell_not_unsafeCell inner t hS)
      | ref reqMut pt =>
        rw [Trusted.MirSemantics.refsValidInMem.eq_1, Trusted.MirSemantics.refsValidInMem.eq_1,
          refValidInMem_allocations_eq hEq reqMut pt (.array vs)]
      | array elem _ =>
        dsimp only [refsValidInMem]
        rw [ownedValidInMem_allocations_eq hEq, refsValidInMemArray_allocations_eq hEq elem vs]
      | recAdt _ _ | adtEnum _ _ =>
        dsimp only [refsValidInMem]; rw [ownedValidInMem_allocations_eq hEq]
      | _ => rfl
    | .unsafeCell inner, .optionVal (some innerV) => by
      rw [refsValidInMem_unsafeCell_eq, refsValidInMem_unsafeCell_eq]
      cases hS : stripUnsafeCell inner with
      | unsafeCell t => exact False.elim (stripUnsafeCell_not_unsafeCell inner t hS)
      | ref reqMut pt =>
        rw [Trusted.MirSemantics.refsValidInMem.eq_1, Trusted.MirSemantics.refsValidInMem.eq_1,
          refValidInMem_allocations_eq hEq reqMut pt (.optionVal (some innerV))]
      | option inner' => exact refsValidInMem_allocations_eq hEq inner' innerV
      | array _ _ | recAdt _ _ | adtEnum _ _ =>
        dsimp only [refsValidInMem]; rw [ownedValidInMem_allocations_eq hEq]
      | _ => rfl
    | .unsafeCell inner, .adtVal i (.tuple pvs) => by
      rw [refsValidInMem_unsafeCell_eq, refsValidInMem_unsafeCell_eq]
      cases hS : stripUnsafeCell inner with
      | unsafeCell t => exact False.elim (stripUnsafeCell_not_unsafeCell inner t hS)
      | ref reqMut pt =>
        rw [Trusted.MirSemantics.refsValidInMem.eq_1, Trusted.MirSemantics.refsValidInMem.eq_1,
          refValidInMem_allocations_eq hEq reqMut pt (.adtVal i (.tuple pvs))]
      | array _ _ | recAdt _ _ =>
        dsimp only [refsValidInMem]; rw [ownedValidInMem_allocations_eq hEq]
      | adtEnum l ts =>
        dsimp only [refsValidInMem]
        rw [ownedValidInMem_allocations_eq hEq]
        cases Trusted.MirSemantics.getElem? ts i with
        | none => rfl
        | some t =>
          cases t with
          | struct_ _ fs => dsimp only; rw [refsValidInMemList_allocations_eq hEq fs pvs]
          | _ => rfl
      | _ => rfl
    | .unsafeCell inner, .optionVal none
    | .unsafeCell inner, .adtVal _ (.scalar _) | .unsafeCell inner, .adtVal _ (.ptr _)
    | .unsafeCell inner, .adtVal _ (.slicePtr _ _)
    | .unsafeCell inner, .adtVal _ (.dynPtr _ _)
    | .unsafeCell inner, .adtVal _ (.dynMeta _)
    | .unsafeCell inner, .adtVal _ (.vec _ _ _)
    | .unsafeCell inner, .adtVal _ (.boxPtr _ _)
    | .unsafeCell inner, .adtVal _ (.rangeTo _)
    | .unsafeCell inner, .adtVal _ (.rangeFrom _)
    | .unsafeCell inner, .adtVal _ (.range _ _)
    | .unsafeCell inner, .adtVal _ (.optionVal _)
    | .unsafeCell inner, .adtVal _ (.bool _) | .unsafeCell inner, .adtVal _ (.char _)
    | .unsafeCell inner, .adtVal _ (.ordering _) | .unsafeCell inner, .adtVal _ .unit
    | .unsafeCell inner, .adtVal _ (.enumVal _ _)
    | .unsafeCell inner, .adtVal _ (.adtVal _ _)
    | .unsafeCell inner, .adtVal _ (.array _) | .unsafeCell inner, .adtVal _ (.bytes _)
    | .unsafeCell inner, .scalar _ | .unsafeCell inner, .ptr _
    | .unsafeCell inner, .slicePtr _ _ | .unsafeCell inner, .dynPtr _ _
    | .unsafeCell inner, .dynMeta _ | .unsafeCell inner, .vec _ _ _
    | .unsafeCell inner, .boxPtr _ _ | .unsafeCell inner, .rangeTo _
    | .unsafeCell inner, .rangeFrom _ | .unsafeCell inner, .range _ _
    | .unsafeCell inner, .bool _ | .unsafeCell inner, .char _
    | .unsafeCell inner, .ordering _ | .unsafeCell inner, .unit
    | .unsafeCell inner, .enumVal _ _ | .unsafeCell inner, .bytes _ => by
      rw [refsValidInMem_unsafeCell_eq, refsValidInMem_unsafeCell_eq]
      cases hS : stripUnsafeCell inner with
      | unsafeCell t => exact False.elim (stripUnsafeCell_not_unsafeCell inner t hS)
      | ref reqMut pt =>
        rw [Trusted.MirSemantics.refsValidInMem.eq_1, Trusted.MirSemantics.refsValidInMem.eq_1,
          refValidInMem_allocations_eq hEq reqMut pt _]
      | vec _ | box _ =>
        first | rfl | (dsimp only [refsValidInMem]; rw [ownedValidInMem_allocations_eq hEq])
      | array _ _ | recAdt _ _ | adtEnum _ _ =>
        dsimp only [refsValidInMem]; rw [ownedValidInMem_allocations_eq hEq]
      | _ => rfl
    -- A payload enum recurses into the payload fields, so its value is
    -- matched here to keep the recursion structural.
    | .adtEnum l ts, .adtVal i (.tuple pvs) => by
      dsimp only [refsValidInMem]
      rw [ownedValidInMem_allocations_eq hEq]
      cases Trusted.MirSemantics.getElem? ts i with
      | none => rfl
      | some t =>
        cases t with
        | struct_ _ fs =>
          dsimp only
          rw [refsValidInMemList_allocations_eq hEq fs pvs]
        | _ => rfl
    | .adtEnum l ts, .adtVal _ (.scalar _) | .adtEnum l ts, .adtVal _ (.ptr _)
    | .adtEnum l ts, .adtVal _ (.slicePtr _ _)
    | .adtEnum l ts, .adtVal _ (.dynPtr _ _)
    | .adtEnum l ts, .adtVal _ (.dynMeta _)
    | .adtEnum l ts, .adtVal _ (.vec _ _ _)
    | .adtEnum l ts, .adtVal _ (.boxPtr _ _)
    | .adtEnum l ts, .adtVal _ (.rangeTo _)
    | .adtEnum l ts, .adtVal _ (.rangeFrom _)
    | .adtEnum l ts, .adtVal _ (.range _ _)
    | .adtEnum l ts, .adtVal _ (.optionVal _)
    | .adtEnum l ts, .adtVal _ (.bool _) | .adtEnum l ts, .adtVal _ (.char _)
    | .adtEnum l ts, .adtVal _ (.ordering _) | .adtEnum l ts, .adtVal _ .unit
    | .adtEnum l ts, .adtVal _ (.enumVal _ _)
    | .adtEnum l ts, .adtVal _ (.adtVal _ _)
    | .adtEnum l ts, .adtVal _ (.array _) | .adtEnum l ts, .adtVal _ (.bytes _)
    | .adtEnum l ts, .scalar _ | .adtEnum l ts, .ptr _
    | .adtEnum l ts, .slicePtr _ _ | .adtEnum l ts, .dynPtr _ _
    | .adtEnum l ts, .dynMeta _ | .adtEnum l ts, .vec _ _ _
    | .adtEnum l ts, .boxPtr _ _ | .adtEnum l ts, .rangeTo _
    | .adtEnum l ts, .rangeFrom _ | .adtEnum l ts, .range _ _
    | .adtEnum l ts, .optionVal _ | .adtEnum l ts, .bool _
    | .adtEnum l ts, .char _ | .adtEnum l ts, .ordering _
    | .adtEnum l ts, .unit | .adtEnum l ts, .enumVal _ _
    | .adtEnum l ts, .tuple _ | .adtEnum l ts, .array _
    | .adtEnum l ts, .bytes _ => by
      dsimp only [refsValidInMem]
      rw [ownedValidInMem_allocations_eq hEq]

  /-- `refsValidInMemList` depends only on `m.allocations`. -/
  theorem refsValidInMemList_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) :
      ∀ (tys : List MirTy) (vs : List Val),
        refsValidInMemList m1 tys vs = refsValidInMemList m2 tys vs
    | [], [] => rfl
    | t :: ts, v :: vs => by
      unfold refsValidInMemList
      rw [refsValidInMem_allocations_eq hEq t v,
        refsValidInMemList_allocations_eq hEq ts vs]
    | [], _ :: _ | _ :: _, [] => rfl

  /-- `refsValidInMemArray` depends only on `m.allocations`. -/
  theorem refsValidInMemArray_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (elem : MirTy) :
      ∀ (vs : List Val),
        refsValidInMemArray m1 elem vs = refsValidInMemArray m2 elem vs
    | [] => rfl
    | v :: vs => by
      unfold refsValidInMemArray
      rw [refsValidInMem_allocations_eq hEq elem v,
        refsValidInMemArray_allocations_eq hEq elem vs]
end

/-- `entryMemoryForArgsV2` preserves `entryMemoryWithCaller`'s allocations. -/
theorem entryMemoryForArgsV2_allocations_eq (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val) :
    (entryMemoryForArgsV2 cm paramTys args).allocations =
      (entryMemoryWithCaller cm).allocations := by
  unfold entryMemoryForArgsV2
  cases tyListHasRawPtrV2 paramTys <;> rfl

private theorem collectValSpansV2_congr
    {f g : Val → List (Bool × AllocId × Nat × Nat)}
    (h : ∀ v, f v = g v) :
    ∀ vs : List Val, collectValSpansV2 f vs = collectValSpansV2 g vs
  | [] => rfl
  | v :: vs => by
    unfold collectValSpansV2
    rw [h v, collectValSpansV2_congr h vs]

private theorem nestedOwnedEnterBufSpansV2_allocations_eq
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
    {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
    (hr : ∀ b t v, r1 b t v = r2 b t v) (inHeap isMut : Bool) (elem : MirTy)
    (p : PtrVal) (cap len : UInt64) :
    nestedOwnedEnterBufSpansV2 m1 r1 inHeap isMut elem p cap len =
      nestedOwnedEnterBufSpansV2 m2 r2 inHeap isMut elem p cap len := by
  unfold nestedOwnedEnterBufSpansV2
  rw [heapElemsOfV2_allocations_eq hEq]
  cases tyHasHeapHandleV2 elem with
  | false => rfl
  | true =>
    cases heapElemsOfV2 m2 elem p len.toNat with
    | error _ => rfl
    | ok vs =>
      dsimp only
      rw [collectValSpansV2_congr (fun v => hr isMut elem v) vs]

private theorem nestedOwnedRefSpansV2_allocations_eq
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
    {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
    (hr : ∀ b t v, r1 b t v = r2 b t v) (isMut : Bool) (reqMut : Mutability)
    (pt : MirTy) (v : Val) :
    nestedOwnedRefSpansV2 m1 r1 isMut reqMut pt v =
      nestedOwnedRefSpansV2 m2 r2 isMut reqMut pt v := by
  cases v with
  | slicePtr p len =>
    cases pt with
    | slice elem =>
      unfold nestedOwnedRefSpansV2
      dsimp only
      rw [hEq]
      cases layoutOfTyV2 elem with
      | none => rfl
      | some lay =>
        cases p.allocId with
        | none => rfl
        | some aid =>
          dsimp only
          cases findAllocation aid m2.allocations with
          | none => rfl
          | some a =>
            dsimp only
            cases decodeElemsV2 elem a.bytes lay.size
                p.offsetBytes.toNat len.toNat with
            | error _ => rfl
            | ok vs =>
              dsimp only
              rw [collectValSpansV2_congr
                (fun w => hr (isMut && Mutability.beq reqMut .mut) elem w) vs]
    | _ => rfl
  | ptr p =>
    cases hpt : pt <;>
    ( unfold nestedOwnedRefSpansV2
      dsimp only
      rw [← hpt, hEq]
      cases layoutOfTyV2 pt with
      | none => rfl
      | some lay =>
        cases p.allocId with
        | none => rfl
        | some aid =>
          dsimp only
          cases findAllocation aid m2.allocations with
          | none => rfl
          | some a =>
            dsimp only
            cases decodeValV2 profileV2TargetEndian pt
                ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
            | error _ => rfl
            | ok o =>
              cases o with
              | none => rfl
              | some decVal =>
                dsimp only
                rw [hr (isMut && Mutability.beq reqMut .mut) pt decVal])
  | _ => cases pt <;> rfl

mutual
  private theorem nestedOwnedWalkSpansV2_allocations_eq
      {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
      {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
      (hr : ∀ b t v, r1 b t v = r2 b t v) :
      ∀ (inHeap isMut : Bool) (self : Option (Nat × MirTy)) (ty : MirTy)
        (v : Val),
        nestedOwnedWalkSpansV2 m1 r1 inHeap isMut self ty v =
          nestedOwnedWalkSpansV2 m2 r2 inHeap isMut self ty v
    | inHeap, isMut, _, .recAdt j defn, v => by
      dsimp only [nestedOwnedWalkSpansV2]
      exact nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut _ defn v
    | inHeap, isMut, self, .struct_ _ fs, v => by
      cases v with
      | tuple vs =>
        dsimp only [nestedOwnedWalkSpansV2]
        exact nestedOwnedWalkSpansListV2_allocations_eq hEq hr inHeap isMut
          self fs vs
      | _ => rfl
    | inHeap, isMut, self, .tuple fs, v => by
      cases v with
      | tuple vs =>
        dsimp only [nestedOwnedWalkSpansV2]
        exact nestedOwnedWalkSpansListV2_allocations_eq hEq hr inHeap isMut
          self fs vs
      | _ => rfl
    | inHeap, isMut, self, .option inner, v => by
      cases v with
      | optionVal o =>
        cases o with
        | none => rfl
        | some w =>
          dsimp only [nestedOwnedWalkSpansV2]
          exact nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut self
            inner w
      | _ => rfl
    | inHeap, isMut, self, .array elem _, v => by
      cases v with
      | array vs =>
        dsimp only [nestedOwnedWalkSpansV2]
        exact collectValSpansV2_congr
          (fun x =>
            nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut self
              elem x)
          vs
      | _ => rfl
    | inHeap, isMut, self, .vec e, v => by
      cases v with
      | vec p cap len =>
        dsimp only [nestedOwnedWalkSpansV2]
        cases recResolveV2 self e with
        | none => rfl
        | some e' =>
          exact nestedOwnedEnterBufSpansV2_allocations_eq hEq hr inHeap isMut
            e' p cap len
      | _ => rfl
    | inHeap, isMut, self, .box pt, v => by
      cases v with
      | boxPtr p o =>
        cases o with
        | some len =>
          cases pt with
          | slice e =>
            dsimp only [nestedOwnedWalkSpansV2]
            cases recResolveV2 self e with
            | none => rfl
            | some e' =>
              exact nestedOwnedEnterBufSpansV2_allocations_eq hEq hr inHeap
                isMut e' p len len
          | _ => rfl
        | none =>
          cases hpt : pt <;>
          ( dsimp only [nestedOwnedWalkSpansV2]
            rw [← hpt]
            cases recResolveV2 self pt with
            | none => rfl
            | some pt' =>
              dsimp only
              rw [nestedOwnedEnterBufSpansV2_allocations_eq hEq hr])
      | _ => cases pt <;> rfl
    | _, isMut, _, .ref reqMut pt, v => by
      dsimp only [nestedOwnedWalkSpansV2]
      exact nestedOwnedRefSpansV2_allocations_eq hEq hr isMut reqMut pt v
    | inHeap, isMut, self, .adtEnum _ ts, v => by
      cases v with
      | adtVal i p =>
        dsimp only [nestedOwnedWalkSpansV2]
        exact nestedOwnedWalkSpansNthV2_allocations_eq hEq hr inHeap isMut
          self p i ts
      | _ => rfl
    | _, _, _, .bool, _ | _, _, _, .int _ _, _ | _, _, _, .nonZero _ _, _ | _, _, _, .float _, _ | _, _, _, .simd _ _ _, _ | _, _, _, .fnDef _, _ | _, _, _, .fnPtr _, _ | _, _, _, .union_ _ _, _ | _, _, _, .unsafeCell _, _ | _, _, _, .atomic _, _ | _, _, _, .unit, _
    | _, _, _, .never, _ | _, _, _, .char, _ | _, _, _, .ordering, _
    | _, _, _, .enum _, _ | _, _, _, .rawPtr _ _, _ | _, _, _, .slice _, _
    | _, _, _, .rangeTo _, _ | _, _, _, .rangeFrom _, _ | _, _, _, .range _, _
    | _, _, _, .unsupported, _ | _, _, _, .recSelf _, _
    | _, _, _, .dynTrait _, _ | _, _, _, .dynMetadata _, _
    | _, _, _, .str, _ | _, _, _, .fmtFormatter, _ => rfl

  private theorem nestedOwnedWalkSpansListV2_allocations_eq
      {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
      {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
      (hr : ∀ b t v, r1 b t v = r2 b t v) :
      ∀ (inHeap isMut : Bool) (self : Option (Nat × MirTy)) (ts : List MirTy)
        (vs : List Val),
        nestedOwnedWalkSpansListV2 m1 r1 inHeap isMut self ts vs =
          nestedOwnedWalkSpansListV2 m2 r2 inHeap isMut self ts vs
    | _, _, _, [], [] => rfl
    | _, _, _, [], _ :: _ | _, _, _, _ :: _, [] => rfl
    | inHeap, isMut, self, t :: ts, v :: vs => by
      unfold nestedOwnedWalkSpansListV2
      rw [nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut self t v,
        nestedOwnedWalkSpansListV2_allocations_eq hEq hr inHeap isMut self ts vs]

  private theorem nestedOwnedWalkSpansNthV2_allocations_eq
      {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
      {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
      (hr : ∀ b t v, r1 b t v = r2 b t v) :
      ∀ (inHeap isMut : Bool) (self : Option (Nat × MirTy)) (p : Val)
        (i : Nat) (ts : List MirTy),
        nestedOwnedWalkSpansNthV2 m1 r1 inHeap isMut self p i ts =
          nestedOwnedWalkSpansNthV2 m2 r2 inHeap isMut self p i ts
    | _, _, _, _, _, [] => rfl
    | inHeap, isMut, self, p, 0, t :: _ => by
      unfold nestedOwnedWalkSpansNthV2
      exact nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut self t p
    | inHeap, isMut, self, p, i + 1, _ :: ts => by
      unfold nestedOwnedWalkSpansNthV2
      exact nestedOwnedWalkSpansNthV2_allocations_eq hEq hr inHeap isMut self
        p i ts
end

private theorem nestedOwnedSpansAtV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) :
    ∀ (fuel : Nat) (inHeap isMut : Bool) (ty : MirTy) (v : Val),
      nestedOwnedSpansAtV2 m1 fuel inHeap isMut ty v =
        nestedOwnedSpansAtV2 m2 fuel inHeap isMut ty v
  | 0, _, _, _, _ => rfl
  | fuel + 1, inHeap, isMut, ty, v => by
    unfold nestedOwnedSpansAtV2
    exact nestedOwnedWalkSpansV2_allocations_eq hEq
      (nestedOwnedSpansAtV2_allocations_eq hEq fuel true) inHeap isMut none ty v

theorem nestedOwnedAccessSpans_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (ty : MirTy) (v : Val) :
    nestedOwnedAccessSpans m1 ty v = nestedOwnedAccessSpans m2 ty v := by
  unfold nestedOwnedAccessSpans
  rw [hEq, nestedOwnedSpansAtV2_allocations_eq hEq]

theorem nestedOwnedAccessSpansList_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) :
    ∀ (tys : List MirTy) (vs : List Val),
      nestedOwnedAccessSpansList m1 tys vs =
        nestedOwnedAccessSpansList m2 tys vs
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl
  | t :: ts, v :: vs => by
    unfold nestedOwnedAccessSpansList
    rw [nestedOwnedAccessSpans_allocations_eq hEq t v,
      nestedOwnedAccessSpansList_allocations_eq hEq ts vs]

/-- `valueAccessSpans` depends only on `m.allocations`. -/
theorem valueAccessSpans_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (ty : MirTy) (v : Val) :
    valueAccessSpans m1 ty v = valueAccessSpans m2 ty v := by
  unfold valueAccessSpans
  rw [nestedOwnedAccessSpans_allocations_eq hEq]

/-- `valueAccessSpansList` depends only on `m.allocations`. -/
theorem valueAccessSpansList_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (tys : List MirTy)
    (vs : List Val) :
    valueAccessSpansList m1 tys vs = valueAccessSpansList m2 tys vs := by
  unfold valueAccessSpansList
  rw [nestedOwnedAccessSpansList_allocations_eq hEq]

private theorem refValidInMemWithVTables_dyn_allocations_eq
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
    (vtables : List VTableDesc) (reqMut : Mutability) (traitId : Nat)
    (p : PtrVal) (vtId : Nat) :
    refValidInMemWithVTables vtables m1 reqMut (.dynTrait traitId)
        (.dynPtr p vtId) =
      refValidInMemWithVTables vtables m2 reqMut (.dynTrait traitId)
        (.dynPtr p vtId) := by
  dsimp only [refValidInMemWithVTables]
  cases Trusted.MirSemantics.getElem? vtables vtId with
  | none => rfl
  | some vt =>
    dsimp only
    cases (!Nat.beq vt.traitId traitId ||
        !isDynV2ConcreteTyCore vt.concreteTy) with
    | true => rw [ite_bool_true rfl, ite_bool_true rfl]
    | false =>
      rw [ite_bool_false rfl, ite_bool_false rfl]
      cases layoutOfTyV2 vt.concreteTy with
      | none => rfl
      | some lay =>
        dsimp only
        cases (!Nat.beq lay.size vt.size ||
            !Nat.beq lay.alignLog2 vt.alignLog2) with
        | true => rw [ite_bool_true rfl, ite_bool_true rfl]
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl]
          exact refValidInMem_allocations_eq hEq reqMut vt.concreteTy (.ptr p)

/-- `refValidInMemWithVTables` depends only on `m.allocations`. -/
theorem refValidInMemWithVTables_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
    (reqMut : Mutability) (pt : MirTy) (v : Val) :
    refValidInMemWithVTables vtables m1 reqMut pt v =
      refValidInMemWithVTables vtables m2 reqMut pt v := by
  cases pt <;> first
    | exact refValidInMem_allocations_eq hEq reqMut _ v
    | (cases v <;> first
        | rfl
        | exact refValidInMemWithVTables_dyn_allocations_eq hEq vtables reqMut
            _ _ _)

private theorem refsValidInMemWithVTables_array_nonRec {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
    (elem : MirTy) (n : Nat) (v : Val)
    (hNotArr : ∀ vs, v = .array vs → False) :
    refsValidInMemWithVTables vtables m1 (.array elem n) v =
      refsValidInMemWithVTables vtables m2 (.array elem n) v := by
  cases v <;> first
    | exact False.elim (hNotArr _ rfl)
    | (dsimp only [refsValidInMemWithVTables]
       cases tyHasHeapHandleV2 elem with
       | true =>
         rw [ite_bool_true rfl, ite_bool_true rfl, ownedValidInMem_allocations_eq hEq]
       | false =>
         rw [ite_bool_false rfl, ite_bool_false rfl])

private theorem refsValidInMemWithVTables_adtVal_nonTuple
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
    (vtables : List VTableDesc) (l : AdtEnumLayout)
    (vs : List MirTy) (i : Nat) (pv : Val)
    (hNotTuple : ∀ pvs, pv = .tuple pvs → False) :
    refsValidInMemWithVTables vtables m1 (.adtEnum l vs) (.adtVal i pv) =
      refsValidInMemWithVTables vtables m2 (.adtEnum l vs) (.adtVal i pv) := by
  cases pv <;> first
    | exact False.elim (hNotTuple _ rfl)
    | (dsimp only [refsValidInMemWithVTables]
       cases isRefEnumTyV2 (.adtEnum l vs) with
       | true => rw [ite_bool_true rfl, ite_bool_true rfl]
       | false =>
         rw [ite_bool_false rfl, ite_bool_false rfl,
           ownedValidInMem_allocations_eq hEq])

private theorem refsValidInMemWithVTables_adtEnum_nonRec {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
    (l : AdtEnumLayout) (vs : List MirTy) (v : Val)
    (hNotAdt : ∀ i pvs, v = .adtVal i (.tuple pvs) → False) :
    refsValidInMemWithVTables vtables m1 (.adtEnum l vs) v =
      refsValidInMemWithVTables vtables m2 (.adtEnum l vs) v := by
  cases v <;> first
    | exact refsValidInMemWithVTables_adtVal_nonTuple hEq vtables l vs _ _
        (fun pvs hP => hNotAdt _ pvs (by rw [hP]))
    | (dsimp only [refsValidInMemWithVTables]
       cases isRefEnumTyV2 (.adtEnum l vs) with
       | true => rw [ite_bool_true rfl, ite_bool_true rfl]
       | false =>
         rw [ite_bool_false rfl, ite_bool_false rfl,
           ownedValidInMem_allocations_eq hEq])

private theorem refsValidInMemWithVTables_optVal_nonRec
    (vtables : List VTableDesc) (m1 m2 : MemoryState) (inner : MirTy)
    (o : Option Val)
    (hNotOpt : ∀ innerV, Val.optionVal o = .optionVal (some innerV) → False) :
    refsValidInMemWithVTables vtables m1 (.option inner) (.optionVal o) =
      refsValidInMemWithVTables vtables m2 (.option inner) (.optionVal o) := by
  cases o with
  | none => rfl
  | some innerV => exact False.elim (hNotOpt innerV rfl)

private theorem refsValidInMemWithVTables_opt_nonRec (vtables : List VTableDesc)
    (m1 m2 : MemoryState) (inner : MirTy) (v : Val)
    (hNotOpt : ∀ innerV, v = .optionVal (some innerV) → False) :
    refsValidInMemWithVTables vtables m1 (.option inner) v =
      refsValidInMemWithVTables vtables m2 (.option inner) v := by
  cases v <;> first
    | rfl
    | exact refsValidInMemWithVTables_optVal_nonRec vtables m1 m2 inner _ hNotOpt

private theorem refsValidInMemWithVTables_rawPtr_eq (vtables : List VTableDesc)
    (m1 m2 : MemoryState) (rm : Mutability) (pt : MirTy) (v : Val) :
    refsValidInMemWithVTables vtables m1 (.rawPtr rm pt) v =
      refsValidInMemWithVTables vtables m2 (.rawPtr rm pt) v := by
  cases pt <;> cases v <;> rfl

private theorem refsValidInMemWithVTables_tuple_nonRec
    (vtables : List VTableDesc) (m1 m2 : MemoryState) (ts : List MirTy)
    (v : Val) (hNotTuple : ∀ vs, v = .tuple vs → False) :
    refsValidInMemWithVTables vtables m1 (.tuple ts) v =
      refsValidInMemWithVTables vtables m2 (.tuple ts) v := by
  cases v <;> first | rfl | exact False.elim (hNotTuple _ rfl)

private theorem refsValidInMemWithVTables_struct_nonRec
    (vtables : List VTableDesc) (m1 m2 : MemoryState) (l : StructLayout)
    (ts : List MirTy) (v : Val) (hNotTuple : ∀ vs, v = .tuple vs → False) :
    refsValidInMemWithVTables vtables m1 (.struct_ l ts) v =
      refsValidInMemWithVTables vtables m2 (.struct_ l ts) v := by
  cases v <;> first | rfl | exact False.elim (hNotTuple _ rfl)

private theorem refsValidInMemWithVTables_unsafeCell_eq
    (vtables : List VTableDesc) (m : MemoryState) :
    ∀ (inner : MirTy) (v : Val),
      refsValidInMemWithVTables vtables m (.unsafeCell inner) v =
        refsValidInMemWithVTables vtables m (stripUnsafeCell inner) v
  | .unsafeCell inner', v => by
    have h1 : refsValidInMemWithVTables vtables m (.unsafeCell (.unsafeCell inner')) v =
        refsValidInMemWithVTables vtables m (.unsafeCell inner') v := by
      rw [Trusted.MirSemantics.refsValidInMemWithVTables.eq_def,
          Trusted.MirSemantics.refsValidInMemWithVTables.eq_def]
      dsimp only [stripUnsafeCell]
    exact h1.trans (refsValidInMemWithVTables_unsafeCell_eq vtables m inner' v)
  | .rawPtr _ pt, v => by cases pt <;> cases v <;> rfl
  | .option _, v => by
    cases v with
    | optionVal o => cases o <;> rfl
    | _ => rfl
  | .adtEnum _ _, v => by
    cases v with
    | adtVal _ p => cases p <;> rfl
    | _ => rfl
  | .bool, v | .int _ _, v | .unit, v | .never, v | .char, v | .ordering, v
  | .enum _, v | .tuple _, v | .ref _ _, v | .slice _, v | .str, v
  | .array _ _, v | .vec _, v | .box _, v | .rangeTo _, v | .rangeFrom _, v
  | .range _, v | .struct_ _ _, v | .union_ _ _, v | .recAdt _ _, v
  | .recSelf _, v | .nonZero _ _, v | .float _, v | .dynTrait _, v
  | .dynMetadata _, v | .fmtFormatter, v | .simd _ _ _, v | .fnDef _, v
  | .fnPtr _, v | .atomic _, v | .unsupported, v => by
    cases v <;> rfl

private theorem refsValidInMemWithVTables_nonRec_core {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations)
    (vtables : List VTableDesc) (ty : MirTy) (v : Val)
    (hNotUnsafeCell : ∀ inner, ty = .unsafeCell inner → False)
    (hNotTuple : ∀ ts vs, ty = .tuple ts → v = .tuple vs → False)
    (hNotStruct : ∀ l ts vs, ty = .struct_ l ts → v = .tuple vs → False)
    (hNotOpt : ∀ inner innerV, ty = .option inner → v = .optionVal (some innerV) → False)
    (hNotArr : ∀ elem n vs, ty = .array elem n → v = .array vs → False)
    (hNotAdt : ∀ l ts i pvs, ty = .adtEnum l ts → v = .adtVal i (.tuple pvs) → False) :
    refsValidInMemWithVTables vtables m1 ty v =
      refsValidInMemWithVTables vtables m2 ty v := by
  cases ty <;> first
    | exact False.elim (hNotUnsafeCell _ rfl)
    | exact refsValidInMemWithVTables_array_nonRec hEq vtables _ _ v
        (fun vs hV => hNotArr _ _ vs rfl hV)
    | exact refsValidInMemWithVTables_adtEnum_nonRec hEq vtables _ _ v
        (fun i pvs hV => hNotAdt _ _ i pvs rfl hV)
    | exact refsValidInMemWithVTables_opt_nonRec vtables m1 m2 _ v
        (fun innerV hV => hNotOpt _ innerV rfl hV)
    | exact refsValidInMemWithVTables_tuple_nonRec vtables m1 m2 _ v
        (fun vs hV => hNotTuple _ vs rfl hV)
    | exact refsValidInMemWithVTables_struct_nonRec vtables m1 m2 _ _ v
        (fun vs hV => hNotStruct _ _ vs rfl hV)
    | exact refsValidInMemWithVTables_rawPtr_eq vtables m1 m2 _ _ v
    | (cases v <;> first
        | rfl
        | (dsimp only [refsValidInMemWithVTables]; rw [refValidInMemWithVTables_allocations_eq hEq])
        | (dsimp only [refsValidInMemWithVTables]; rw [ownedValidInMem_allocations_eq hEq]))

private theorem refsValidInMemWithVTables_nonRec_allocations_eq
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
    (vtables : List VTableDesc) (ty : MirTy) (v : Val)
    (hNotTuple : ∀ ts vs, stripUnsafeCell ty = .tuple ts → v = .tuple vs → False)
    (hNotStruct : ∀ l ts vs, stripUnsafeCell ty = .struct_ l ts → v = .tuple vs → False)
    (hNotOpt : ∀ inner innerV, stripUnsafeCell ty = .option inner → v = .optionVal (some innerV) → False)
    (hNotArr : ∀ elem n vs, stripUnsafeCell ty = .array elem n → v = .array vs → False)
    (hNotAdt : ∀ l ts i pvs, stripUnsafeCell ty = .adtEnum l ts → v = .adtVal i (.tuple pvs) → False) :
    refsValidInMemWithVTables vtables m1 ty v =
      refsValidInMemWithVTables vtables m2 ty v := by
  cases ty with
  | unsafeCell inner =>
    rw [refsValidInMemWithVTables_unsafeCell_eq, refsValidInMemWithVTables_unsafeCell_eq]
    exact refsValidInMemWithVTables_nonRec_core hEq vtables (stripUnsafeCell inner) v
      (fun t h => stripUnsafeCell_not_unsafeCell inner t h)
      (fun ts vs h1 h2 => hNotTuple ts vs h1 h2)
      (fun l ts vs h1 h2 => hNotStruct l ts vs h1 h2)
      (fun i iv h1 h2 => hNotOpt i iv h1 h2)
      (fun e n vs h1 h2 => hNotArr e n vs h1 h2)
      (fun l ts i pvs h1 h2 => hNotAdt l ts i pvs h1 h2)
  | _ =>
    exact refsValidInMemWithVTables_nonRec_core hEq vtables _ v
      (fun _ h => by cases h)
      (fun ts vs h1 h2 => hNotTuple ts vs h1 h2)
      (fun l ts vs h1 h2 => hNotStruct l ts vs h1 h2)
      (fun i iv h1 h2 => hNotOpt i iv h1 h2)
      (fun e n vs h1 h2 => hNotArr e n vs h1 h2)
      (fun l ts i pvs h1 h2 => hNotAdt l ts i pvs h1 h2)

private theorem refsValidInMemWithVTables_array_step {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
    (elem : MirTy) (n : Nat) (vs : List Val)
    (hRec : refsValidInMemArrayWithVTables vtables m1 elem vs =
      refsValidInMemArrayWithVTables vtables m2 elem vs) :
    refsValidInMemWithVTables vtables m1 (.array elem n) (.array vs) =
      refsValidInMemWithVTables vtables m2 (.array elem n) (.array vs) := by
  dsimp only [refsValidInMemWithVTables]
  cases tyHasHeapHandleV2 elem with
  | true =>
    rw [ite_bool_true rfl, ite_bool_true rfl, ownedValidInMem_allocations_eq hEq]
  | false =>
    rw [ite_bool_false rfl, ite_bool_false rfl]
    exact hRec

private theorem refsValidInMemWithVTables_adtEnum_tuple_step
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
    (vtables : List VTableDesc) (l : AdtEnumLayout) (vs : List MirTy)
    (i : Nat) (pvs : List Val)
    (hRec : ∀ fs,
      refsValidInMemListWithVTables vtables m1 fs pvs =
        refsValidInMemListWithVTables vtables m2 fs pvs) :
    refsValidInMemWithVTables vtables m1 (.adtEnum l vs)
        (.adtVal i (.tuple pvs)) =
      refsValidInMemWithVTables vtables m2 (.adtEnum l vs)
        (.adtVal i (.tuple pvs)) := by
  dsimp only [refsValidInMemWithVTables]
  cases isRefEnumTyV2 (.adtEnum l vs) with
  | false =>
    rw [ite_bool_false rfl, ite_bool_false rfl, ownedValidInMem_allocations_eq hEq]
  | true =>
    rw [ite_bool_true rfl, ite_bool_true rfl]
    cases Trusted.MirSemantics.getElem? vs i with
    | none => rfl
    | some t =>
      cases t <;> first
        | rfl
        | (dsimp only; exact hRec _)

private theorem val_tuple_id {P : Val → Prop} {pvs : List Val}
    (h : P (.tuple pvs)) : P (.tuple pvs) := h

mutual
  /-- `refsValidInMemWithVTables` depends only on `m.allocations`. -/
  theorem refsValidInMemWithVTables_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc) :
      ∀ (ty : MirTy) (v : Val),
        refsValidInMemWithVTables vtables m1 ty v =
          refsValidInMemWithVTables vtables m2 ty v
    | ty, .tuple vs => by
      cases ty with
      | unsafeCell inner =>
        rw [refsValidInMemWithVTables_unsafeCell_eq, refsValidInMemWithVTables_unsafeCell_eq]
        cases hS : stripUnsafeCell inner <;> first
          | exact refsValidInMemListWithVTables_allocations_eq hEq vtables _ vs
          | exact refsValidInMemWithVTables_nonRec_core hEq vtables _ (.tuple vs)
              (fun t h => stripUnsafeCell_not_unsafeCell inner t (hS.trans h))
              (by intro _ _ h1 _; cases h1) (by intro _ _ _ h1 _; cases h1)
              (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
              (by intro _ _ _ _ _ h2; cases h2)
      | _ =>
        first
          | exact refsValidInMemListWithVTables_allocations_eq hEq vtables _ vs
          | exact refsValidInMemWithVTables_nonRec_core hEq vtables _ (.tuple vs)
              (by intro _ h1; cases h1)
              (by intro _ _ h1 _; cases h1) (by intro _ _ _ h1 _; cases h1)
              (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
              (by intro _ _ _ _ _ h2; cases h2)
    | ty, .array vs => by
      cases ty with
      | unsafeCell inner =>
        rw [refsValidInMemWithVTables_unsafeCell_eq, refsValidInMemWithVTables_unsafeCell_eq]
        cases hS : stripUnsafeCell inner <;> first
          | (apply refsValidInMemWithVTables_array_step hEq vtables _ _ vs
             exact refsValidInMemArrayWithVTables_allocations_eq hEq vtables _ vs)
          | exact refsValidInMemWithVTables_nonRec_core hEq vtables _ (.array vs)
              (fun t h => stripUnsafeCell_not_unsafeCell inner t (hS.trans h))
              (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
              (by intro _ _ _ h2; cases h2) (by intro _ _ _ h1 _; cases h1)
              (by intro _ _ _ _ _ h2; cases h2)
      | _ =>
        first
          | (apply refsValidInMemWithVTables_array_step hEq vtables _ _ vs
             exact refsValidInMemArrayWithVTables_allocations_eq hEq vtables _ vs)
          | exact refsValidInMemWithVTables_nonRec_core hEq vtables _ (.array vs)
              (by intro _ h1; cases h1)
              (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
              (by intro _ _ _ h2; cases h2) (by intro _ _ _ h1 _; cases h1)
              (by intro _ _ _ _ _ h2; cases h2)
    | ty, .optionVal none =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.optionVal none)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .optionVal (some innerV) => by
      cases ty with
      | unsafeCell inner =>
        rw [refsValidInMemWithVTables_unsafeCell_eq, refsValidInMemWithVTables_unsafeCell_eq]
        cases hS : stripUnsafeCell inner <;> first
          | exact refsValidInMemWithVTables_allocations_eq hEq vtables _ innerV
          | exact refsValidInMemWithVTables_nonRec_core hEq vtables _
              (.optionVal (some innerV))
              (fun t h => stripUnsafeCell_not_unsafeCell inner t (hS.trans h))
              (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
              (by intro _ _ h1 _; cases h1) (by intro _ _ _ _ h2; cases h2)
              (by intro _ _ _ _ _ h2; cases h2)
      | _ =>
        first
          | exact refsValidInMemWithVTables_allocations_eq hEq vtables _ innerV
          | exact refsValidInMemWithVTables_nonRec_core hEq vtables _
              (.optionVal (some innerV))
              (by intro _ h1; cases h1)
              (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
              (by intro _ _ h1 _; cases h1) (by intro _ _ _ _ h2; cases h2)
              (by intro _ _ _ _ _ h2; cases h2)
    | ty, .adtVal i p => by
      cases p <;> first
        | (apply val_tuple_id (P := fun v =>
             refsValidInMemWithVTables vtables m1 ty (.adtVal i v) =
               refsValidInMemWithVTables vtables m2 ty (.adtVal i v))
           cases ty with
           | unsafeCell inner =>
             rw [refsValidInMemWithVTables_unsafeCell_eq, refsValidInMemWithVTables_unsafeCell_eq]
             cases hS : stripUnsafeCell inner <;> first
               | (apply refsValidInMemWithVTables_adtEnum_tuple_step hEq vtables _ _ i _
                  intro fs
                  exact refsValidInMemListWithVTables_allocations_eq hEq vtables fs _)
               | exact refsValidInMemWithVTables_nonRec_core hEq vtables _
                   (.adtVal i (.tuple _))
                   (fun t h => stripUnsafeCell_not_unsafeCell inner t (hS.trans h))
                   (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
                   (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
                   (by intro _ _ _ _ h1 _; cases h1)
           | _ =>
             first
               | (apply refsValidInMemWithVTables_adtEnum_tuple_step hEq vtables _ _ i _
                  intro fs
                  exact refsValidInMemListWithVTables_allocations_eq hEq vtables fs _)
               | exact refsValidInMemWithVTables_nonRec_core hEq vtables _
                   (.adtVal i (.tuple _))
                   (by intro _ h1; cases h1)
                   (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
                   (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
                   (by intro _ _ _ _ h1 _; cases h1))
        | exact refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.adtVal i _)
            (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
            (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
            (by intro _ _ _ _ _ h2; cases h2)
    | ty, .scalar v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.scalar v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .bool v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.bool v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .char v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.char v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .ordering v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.ordering v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .unit =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty .unit
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .enumVal v1 v2 =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.enumVal v1 v2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .ptr v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.ptr v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .slicePtr v1 v2 =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.slicePtr v1 v2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .dynPtr v1 v2 =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.dynPtr v1 v2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .dynMeta v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.dynMeta v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .rangeTo v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.rangeTo v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .rangeFrom v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.rangeFrom v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .range v1 v2 =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.range v1 v2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .vec v1 v2 v3 =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.vec v1 v2 v3)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .boxPtr v1 v2 =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.boxPtr v1 v2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)
    | ty, .bytes v =>
      refsValidInMemWithVTables_nonRec_allocations_eq hEq vtables ty (.bytes v)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ h2; cases h2) (by intro _ _ _ _ h2; cases h2)
        (by intro _ _ _ _ _ h2; cases h2)

  /-- `refsValidInMemListWithVTables` depends only on `m.allocations`. -/
  theorem refsValidInMemListWithVTables_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc) :
      ∀ (tys : List MirTy) (vs : List Val),
        refsValidInMemListWithVTables vtables m1 tys vs =
          refsValidInMemListWithVTables vtables m2 tys vs
    | [], [] => rfl
    | t :: ts, v :: vs => by
      dsimp only [refsValidInMemListWithVTables]
      rw [refsValidInMemWithVTables_allocations_eq hEq vtables t v,
        refsValidInMemListWithVTables_allocations_eq hEq vtables ts vs]
    | [], _ :: _ | _ :: _, [] => rfl

  /-- `refsValidInMemArrayWithVTables` depends only on `m.allocations`. -/
  theorem refsValidInMemArrayWithVTables_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
      (elem : MirTy) :
      ∀ (vs : List Val),
        refsValidInMemArrayWithVTables vtables m1 elem vs =
          refsValidInMemArrayWithVTables vtables m2 elem vs
    | [] => rfl
    | v :: vs => by
      dsimp only [refsValidInMemArrayWithVTables]
      rw [refsValidInMemWithVTables_allocations_eq hEq vtables elem v,
        refsValidInMemArrayWithVTables_allocations_eq hEq vtables elem vs]
end

private theorem nestedOwnedRefDynSpansV2_dyn_step {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
    (reqMut : Mutability) (traitId : Nat) (p : PtrVal) (vtId : Nat) :
    nestedOwnedRefDynSpansV2 vtables m1 (.ref reqMut (.dynTrait traitId))
        (.dynPtr p vtId) =
      nestedOwnedRefDynSpansV2 vtables m2 (.ref reqMut (.dynTrait traitId))
        (.dynPtr p vtId) := by
  dsimp only [nestedOwnedRefDynSpansV2]
  cases Trusted.MirSemantics.getElem? vtables vtId with
  | none => rfl
  | some vt =>
    cases p.allocId with
    | none => rfl
    | some aid =>
      dsimp only
      cases (Nat.beq vt.traitId traitId &&
          tyHasHeapHandleV2 vt.concreteTy) with
      | false => rw [ite_bool_false rfl, ite_bool_false rfl]
      | true =>
        rw [ite_bool_true rfl, ite_bool_true rfl, hEq]
        cases findAllocation aid m2.allocations with
        | none => rfl
        | some a =>
          dsimp only
          cases decodeValV2 profileV2TargetEndian vt.concreteTy
              ((a.bytes.drop p.offsetBytes.toNat).take vt.size) with
          | error _ => rfl
          | ok optV =>
            cases optV with
            | none => rfl
            | some decVal =>
              dsimp only
              exact nestedOwnedSpansAtV2_allocations_eq hEq _ _ _ _ _

private theorem nestedOwnedRefDynSpansV2_ref_dynPtr {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
    (reqMut : Mutability) (pt : MirTy) (p : PtrVal) (vtId : Nat) :
    nestedOwnedRefDynSpansV2 vtables m1 (.ref reqMut pt) (.dynPtr p vtId) =
      nestedOwnedRefDynSpansV2 vtables m2 (.ref reqMut pt) (.dynPtr p vtId) := by
  cases pt <;> first
    | rfl
    | exact nestedOwnedRefDynSpansV2_dyn_step hEq vtables reqMut _ p vtId

private theorem nestedOwnedRefDynSpansV2_ref_nonDynPtr
    (vtables : List VTableDesc) (m1 m2 : MemoryState) (reqMut : Mutability)
    (pt : MirTy) (v : Val) (hNotDyn : ∀ p vtId, v = .dynPtr p vtId → False) :
    nestedOwnedRefDynSpansV2 vtables m1 (.ref reqMut pt) v =
      nestedOwnedRefDynSpansV2 vtables m2 (.ref reqMut pt) v := by
  cases pt <;> cases v <;> first | rfl | exact False.elim (hNotDyn _ _ rfl)

private theorem nestedOwnedRefDynSpansV2_adtEnum_step
    (vtables : List VTableDesc) (m1 m2 : MemoryState) (l : AdtEnumLayout)
    (vs : List MirTy) (i : Nat) (p : Val)
    (hRec : ∀ t,
      nestedOwnedRefDynSpansV2 vtables m1 t p =
        nestedOwnedRefDynSpansV2 vtables m2 t p) :
    nestedOwnedRefDynSpansV2 vtables m1 (.adtEnum l vs) (.adtVal i p) =
      nestedOwnedRefDynSpansV2 vtables m2 (.adtEnum l vs) (.adtVal i p) := by
  change (match Trusted.MirSemantics.getElem? vs i with
    | some t => nestedOwnedRefDynSpansV2 vtables m1 t p
    | none => []) =
    (match Trusted.MirSemantics.getElem? vs i with
    | some t => nestedOwnedRefDynSpansV2 vtables m2 t p
    | none => [])
  cases Trusted.MirSemantics.getElem? vs i with
  | none => rfl
  | some t => exact hRec t

mutual
  /-- `nestedOwnedRefDynSpansV2` depends only on `m.allocations`. -/
  private theorem nestedOwnedRefDynSpansV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc) :
      ∀ (ty : MirTy) (v : Val),
        nestedOwnedRefDynSpansV2 vtables m1 ty v =
          nestedOwnedRefDynSpansV2 vtables m2 ty v
    | ty, .dynPtr p vtId => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_dynPtr hEq vtables _ _ p vtId
    | ty, .optionVal none => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .optionVal (some innerV) => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_allocations_eq hEq vtables _ innerV
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .tuple vs => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansListV2_allocations_eq hEq vtables _ vs
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .array vs => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansArrayV2_allocations_eq hEq vtables _ vs
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .adtVal i p => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_adtEnum_step vtables m1 m2 _ _ i p
            (fun t => nestedOwnedRefDynSpansV2_allocations_eq hEq vtables t p)
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .scalar _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .bool _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .char _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .ordering _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .unit => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .enumVal _ _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .ptr _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .slicePtr _ _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .dynMeta _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .rangeTo _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .rangeFrom _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .range _ _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .vec _ _ _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .boxPtr _ _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)
    | ty, .bytes _ => by
      cases ty <;> first
        | rfl
        | exact nestedOwnedRefDynSpansV2_ref_nonDynPtr vtables m1 m2 _ _ _
            (by intro _ _ h; cases h)

  private theorem nestedOwnedRefDynSpansListV2_allocations_eq
      {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
      (vtables : List VTableDesc) :
      ∀ (tys : List MirTy) (vs : List Val),
        nestedOwnedRefDynSpansListV2 vtables m1 tys vs =
          nestedOwnedRefDynSpansListV2 vtables m2 tys vs
    | [], [] => rfl
    | t :: ts, v :: vs => by
      change nestedOwnedRefDynSpansV2 vtables m1 t v ++
          nestedOwnedRefDynSpansListV2 vtables m1 ts vs =
        nestedOwnedRefDynSpansV2 vtables m2 t v ++
          nestedOwnedRefDynSpansListV2 vtables m2 ts vs
      rw [nestedOwnedRefDynSpansV2_allocations_eq hEq vtables t v,
        nestedOwnedRefDynSpansListV2_allocations_eq hEq vtables ts vs]
    | [], _ :: _ | _ :: _, [] => rfl

  private theorem nestedOwnedRefDynSpansArrayV2_allocations_eq
      {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
      (vtables : List VTableDesc) (elem : MirTy) :
      ∀ (vs : List Val),
        nestedOwnedRefDynSpansArrayV2 vtables m1 elem vs =
          nestedOwnedRefDynSpansArrayV2 vtables m2 elem vs
    | [] => rfl
    | v :: vs => by
      change nestedOwnedRefDynSpansV2 vtables m1 elem v ++
          nestedOwnedRefDynSpansArrayV2 vtables m1 elem vs =
        nestedOwnedRefDynSpansV2 vtables m2 elem v ++
          nestedOwnedRefDynSpansArrayV2 vtables m2 elem vs
      rw [nestedOwnedRefDynSpansV2_allocations_eq hEq vtables elem v,
        nestedOwnedRefDynSpansArrayV2_allocations_eq hEq vtables elem vs]
end

/-- `valueAccessSpansWithVTables` depends only on `m.allocations`. -/
theorem valueAccessSpansWithVTables_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
    (ty : MirTy) (v : Val) :
    valueAccessSpansWithVTables vtables m1 ty v =
      valueAccessSpansWithVTables vtables m2 ty v := by
  unfold valueAccessSpansWithVTables
  rw [valueAccessSpans_allocations_eq hEq,
    nestedOwnedAccessSpans_allocations_eq hEq,
    nestedOwnedRefDynSpansV2_allocations_eq hEq]

/-- `valueAccessSpansListWithVTables` depends only on `m.allocations`. -/
theorem valueAccessSpansListWithVTables_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (vtables : List VTableDesc)
    (tys : List MirTy) (vs : List Val) :
    valueAccessSpansListWithVTables vtables m1 tys vs =
      valueAccessSpansListWithVTables vtables m2 tys vs := by
  unfold valueAccessSpansListWithVTables
  rw [valueAccessSpansList_allocations_eq hEq,
    nestedOwnedAccessSpansList_allocations_eq hEq,
    nestedOwnedRefDynSpansListV2_allocations_eq hEq]

/-- Reduce `initStateV2 p q` directly to `.ok` from its component checks. -/
theorem initStateV2_ok_of {p : Program} {q : Query} {body : Body}
    (hPW : Nat.beq p.pointerWidthBits 64 = true)
    (hPV : Nat.beq p.mirProfileVersion 2 = true)
    (hCM : validCallerMemory q.callerMem = true)
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hNonEmpty : body.basicBlocks.isEmpty = false)
    (hArgLt : Nat.blt body.argumentCount body.locals.length = true)
    (hSto : storageAnnotationsInBounds body = true)
    (hDiscr : discriminantTypesValidV2 body = true)
    (hCast : castTypesValid body = true)
    (hAct : assertConditionTypesValid body = true)
    (hLocs : body.locals.all isSupportedV2LocalTy = true)
    (hArgs : checkArgsMatchV2 q.args
      ((body.locals.drop 1).take body.argumentCount) = true)
    (hRefs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args) = true)
    (hNotExt : body.isExternal = false := by rfl)
    (hNoDyn : tyListHasDynV2 ((body.locals.drop 1).take body.argumentCount) = false := by rfl)
    (hVt : ((p.vtables.isEmpty && body.vtables.isEmpty) ||
      vtableDescListBeq body.vtables p.vtables) = true := by rfl) :
    initStateV2 p q = .ok ⟨[⟨p.entryDefId, 0, 0,
      initLocalsLoop body q.args 0 body.locals, none, none, none⟩],
      q.callerMem,
      entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args⟩ := by
  have hAllocEq := entryMemoryForArgsV2_allocations_eq q.callerMem
    ((body.locals.drop 1).take body.argumentCount) q.args
  have hRefsForArgs :
      refsValidInMemList
        (entryMemoryForArgsV2 q.callerMem
          ((body.locals.drop 1).take body.argumentCount) q.args)
        ((body.locals.drop 1).take body.argumentCount) q.args = true := by
    rw [refsValidInMemList_allocations_eq hAllocEq]
    exact hRefs
  have hSpansForArgs :
      valueAccessSpansList
        (entryMemoryForArgsV2 q.callerMem
          ((body.locals.drop 1).take body.argumentCount) q.args)
        ((body.locals.drop 1).take body.argumentCount) q.args =
      valueAccessSpansList (entryMemoryWithCaller q.callerMem)
        ((body.locals.drop 1).take body.argumentCount) q.args :=
    valueAccessSpansList_allocations_eq hAllocEq _ _
  unfold initStateV2
  rw [ite_bool_false (by rw [hPW, hPV]; rfl)]
  rw [ite_bool_false (by rw [hCM]; rfl)]
  rw [hEntry]
  dsimp only
  rw [ite_bool_false (by rw [hNotExt, hNonEmpty]; rfl)]
  rw [ite_bool_false (by rw [hArgLt]; rfl)]
  rw [ite_bool_false (by rw [hSto]; rfl)]
  rw [ite_bool_false (by rw [hDiscr]; rfl)]
  rw [ite_bool_false (by rw [hCast]; rfl)]
  rw [ite_bool_false (by rw [hAct]; rfl)]
  rw [ite_bool_false (by rw [hLocs]; rfl)]
  rw [ite_bool_false (by rw [hVt]; rfl)]
  rw [ite_bool_false (by rw [hArgs]; rfl)]
  rw [hNoDyn, ite_bool_true (rfl : (!false) = true),
    ite_bool_true (rfl : (!false) = true)]
  rw [ite_bool_false (by rw [hRefsForArgs, hSpansForArgs, hDisj]; rfl)]

/-- Program-parameterized entry initialization from `BodyStaticAdmittedV2` and
`ValidEntryArgsV2` alone (shielding proofs from individual `Program` header
checks and future `Program` configuration fields). -/
theorem initStateV2_ok_of_admitted {p : Program} {q : Query} {body : Body}
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q) :
    initStateV2 p q = .ok ⟨[⟨p.entryDefId, 0, 0,
      initLocalsLoop body q.args 0 body.locals, none, none, none⟩],
      q.callerMem,
      entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args⟩ := by
  unfold BodyStaticAdmittedV2 at hAdm
  let ⟨hCM, hArgs, hRefs, hDisj, hRest⟩ := hValid
  -- `&&` is left-associative in `BodyStaticAdmittedV2`.
  have hRecVt := bool_and_right hAdm
  unfold programRecTysAndVTablesAdmittedV2 at hRecVt
  have hProgVt := bool_and_right hRecVt
  unfold programVTablesAdmittedV2 at hProgVt
  have hVt := bool_and_left (bool_and_left (bool_and_left (bool_and_left hProgVt)))
  have r11 := bool_and_left hAdm
  have hLocs := bool_and_right r11
  have r10 := bool_and_left r11
  have r9 := bool_and_left r10
  have r8 := bool_and_left (bool_and_left r9)
  have hAct := bool_and_right r8
  have r7 := bool_and_left r8
  have hCast := bool_and_right r7
  have r6 := bool_and_left r7
  have hDiscr := bool_and_right r6
  have r5 := bool_and_left r6
  have hSto := bool_and_right r5
  have r4 := bool_and_left r5
  have hArgLt := bool_and_right r4
  have r3 := bool_and_left r4
  have hNotExtOrEmpty := eq_false_of_not_eq_true (bool_and_right r3)
  have hNotExt : body.isExternal = false := by
    cases h : body.isExternal
    · rfl
    · rw [h] at hNotExtOrEmpty; cases hNotExtOrEmpty
  have hEmpty : body.basicBlocks.isEmpty = false := by
    rw [hNotExt] at hNotExtOrEmpty
    exact hNotExtOrEmpty
  have r2 := bool_and_left r3
  have r1 := bool_and_left r2
  have hPV := bool_and_right r1
  have hPW := bool_and_left r1
  cases hDyn : tyListHasDynV2 ((body.locals.drop 1).take body.argumentCount) with
  | false =>
    exact initStateV2_ok_of hPW hPV hCM hEntry hEmpty hArgLt hSto
      hDiscr hCast hAct hLocs hArgs hRefs hDisj hNotExt hDyn hVt
  | true =>
    rw [hDyn] at hRest
    change refsValidInMemListWithVTables body.vtables
        (entryMemoryWithCaller q.callerMem)
        ((body.locals.drop 1).take body.argumentCount) q.args = true ∧
      spansPairwiseDisjoint (valueAccessSpansListWithVTables body.vtables
        (entryMemoryWithCaller q.callerMem)
        ((body.locals.drop 1).take body.argumentCount) q.args) = true ∧
      ownedTreeOkWithVTablesV2 body.vtables
        (entryMemoryWithCaller q.callerMem)
        ((body.locals.drop 1).take body.argumentCount) q.args = true at hRest
    let ⟨hRefsVt, hDisjVt, _⟩ := hRest
    have hAllocEq := entryMemoryForArgsV2_allocations_eq q.callerMem
      ((body.locals.drop 1).take body.argumentCount) q.args
    have hRefsForArgs :
        refsValidInMemListWithVTables body.vtables
          (entryMemoryForArgsV2 q.callerMem
            ((body.locals.drop 1).take body.argumentCount) q.args)
          ((body.locals.drop 1).take body.argumentCount) q.args = true := by
      rw [refsValidInMemListWithVTables_allocations_eq hAllocEq]
      exact hRefsVt
    have hSpansForArgs :
        valueAccessSpansListWithVTables body.vtables
          (entryMemoryForArgsV2 q.callerMem
            ((body.locals.drop 1).take body.argumentCount) q.args)
          ((body.locals.drop 1).take body.argumentCount) q.args =
        valueAccessSpansListWithVTables body.vtables
          (entryMemoryWithCaller q.callerMem)
          ((body.locals.drop 1).take body.argumentCount) q.args :=
      valueAccessSpansListWithVTables_allocations_eq hAllocEq _ _ _
    unfold initStateV2
    rw [ite_bool_false (by rw [hPW, hPV]; rfl)]
    rw [ite_bool_false (by rw [hCM]; rfl)]
    rw [hEntry]
    dsimp only
    rw [ite_bool_false (by rw [hNotExt, hEmpty]; rfl)]
    rw [ite_bool_false (by rw [hArgLt]; rfl)]
    rw [ite_bool_false (by rw [hSto]; rfl)]
    rw [ite_bool_false (by rw [hDiscr]; rfl)]
    rw [ite_bool_false (by rw [hCast]; rfl)]
    rw [ite_bool_false (by rw [hAct]; rfl)]
    rw [ite_bool_false (by rw [hLocs]; rfl)]
    rw [ite_bool_false (by rw [hVt]; rfl)]
    rw [ite_bool_false (by rw [hArgs]; rfl)]
    rw [hDyn, ite_bool_false (rfl : (!true) = false),
      ite_bool_false (rfl : (!true) = false)]
    rw [ite_bool_false (by rw [hRefsForArgs, hSpansForArgs, hDisjVt]; rfl)]

/-- Entry initialization equation specialized to `ctx.entryProg`. -/
theorem BodyCtx.initStateV2_ok_of (ctx : BodyCtx) (h_body : ctx.HasBody)
    {q : Query}
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (hValid : ValidEntryArgsV2 ctx.body q) :
    initStateV2 ctx.entryProg q = .ok ⟨[⟨ctx.defId, 0, 0,
      initLocalsLoop ctx.body q.args 0 ctx.body.locals, none, none, none⟩],
      q.callerMem,
      entryMemoryForArgsV2 q.callerMem
        ((ctx.body.locals.drop 1).take ctx.body.argumentCount) q.args⟩ :=
  Anneal.MirWp.initStateV2_ok_of_admitted
    (p := ctx.entryProg) h_body hAdm hValid

/-- Convert an exact-outcome Profile v2 execution into the slice-identity
`WellFormedV2`, `BehaviorV2`, and `SatisfiesPostV2` postcondition. -/
theorem stable_slice_of_exec {p : Program} {defId : DefId} {q : Query}
    {fuel : Nat} {ptr : PtrVal} {len : UInt64}
    (hArgs : q.args = [.slicePtr ptr len])
    (hExec : execProgV2 (entryProgForBody p defId) fuel q
      (fun o => o = .returned ⟨.slicePtr ptr len, q.callerMem⟩)) :
    WellFormedV2 (entryProgForBody p defId) q ∧
    match q.args with
    | [.slicePtr ptr len] =>
      let out := TerminalOut.returned ⟨.slicePtr ptr len, q.callerMem⟩
      BehaviorV2 (entryProgForBody p defId) q out ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)
    | _ => False := by
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  rw [hArgs]
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 _ rfl⟩

/-! ## Section 6: Profile v2 Place, Rvalue, CoreCallOp, and Terminators -/

/-- Copy an unprojected immediate local in Profile v2. -/
theorem readPlaceV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true) :
    readPlaceV2 bodyLocals locals mem false ⟨lid, []⟩ =
      .ok (ty, optVal, locals, mem) := by
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [hSup]
  change (if false = true then Except.error FaultKind.unsupported else _) = _
  rw [ite_bool_false rfl]
  rfl

/-- Move an unprojected immediate local in Profile v2. -/
theorem readPlaceV2_move_local {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (liveUninitSlot ty) =
      some locals') :
    readPlaceV2 bodyLocals locals mem true ⟨lid, []⟩ =
      .ok (ty, optVal, locals', mem) := by
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [hSup]
  change (if false = true then Except.error FaultKind.unsupported else _) = _
  rw [ite_bool_false rfl]
  change (if true = true then match setElem? locals lid (liveUninitSlot ty) with
    | some locals1 => Except.ok (ty, optVal, locals1, mem)
    | none => Except.error FaultKind.unsupported else _) = _
  rw [hSet]
  rfl

/-- Evaluate `Rvalue.use (.copy ⟨lid, []⟩)` on an immediate local. -/
theorem evalRvalueV2_use_copy_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {dstTy : MirTy}
    {lid : LocalId} {v : Val} {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some dstTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy dstTy = true) :
    evalRvalueV2 bodyLocals locals mem dstTy (.use (.copy ⟨lid, []⟩)) vtables =
      .ok (v, locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_copy_local hTy hSlot hSup]
  dsimp only
  rw [mirTy_beq_refl dstTy]
  rfl

/-- Evaluate `Rvalue.useRetag (.copy ⟨lid, []⟩)` on a reference-valid local. -/
theorem evalRvalueV2_useRetag_copy_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {ty : MirTy}
    {lid : LocalId} {v : Val} {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true)
    (hRV : refsValidInMem mem ty v = true)
    (hNoDyn : tyHasDynV2 ty = false := by rfl) :
    evalRvalueV2 bodyLocals locals mem ty (.useRetag (.copy ⟨lid, []⟩)) vtables =
      .ok (v, locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_copy_local hTy hSlot hSup]
  dsimp only
  rw [ite_bool_false (by rw [mirTy_beq_refl ty]; rfl)]
  rw [hNoDyn, ite_bool_true (rfl : (!false) = true)]
  rw [ite_bool_false (by rw [hRV]; rfl)]

/-- Resolve an unprojected local destination `⟨lid, []⟩` in Profile v2. -/
theorem resolvePlaceDestV2_local_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {dstTy : MirTy} :
    resolvePlaceDestV2 bodyLocals locals mem ⟨lid, []⟩ dstTy =
      .ok (.local lid) := rfl

/-- Write a validated value into a resolved local destination `.local lid` in
Profile v2. -/
theorem writePlaceDestV2_immediate_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val}
    {oldOpt : Option Val}
    (hCheck : checkValV2 val ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate (some val)) =
      some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) := by
  unfold writePlaceDestV2
  rw [ite_bool_false (by rw [hCheck]; rfl)]
  dsimp only
  rw [hSlot]
  dsimp only
  rw [hSet]

/-- Write a validated value into a resolved dereference destination
`.deref pt lay pv` backed by a live mutable allocation in Profile v2. -/
theorem writePlaceDestV2_deref_ok {locals : List LocalSlot}
    {mem mem' : MemoryState} {pt : MirTy} {pv : PtrVal} {aid : AllocId}
    {a : Allocation} {lay : LayoutData} {val : Val}
    (hCheck : checkValV2 val pt = true)
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hStore : storeIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ val =
      .ok mem') :
    writePlaceDestV2 locals mem (.deref pt lay pv) pt val =
      .ok (locals, mem') := by
  unfold writePlaceDestV2
  rw [ite_bool_false (by rw [hCheck]; rfl)]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hFind]
  dsimp only
  rw [ite_bool_false (by
    rw [hLive, Mutability.beq_iff.mpr hMut]
    cases Nat.blt 0 lay.size <;> rfl)]
  rw [hStore]

/-- Write a validated value into an immediate local in Profile v2. -/
theorem writePlaceV2_immediate_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hCheck : checkValV2 val ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate (some val)) =
      some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val =
      .ok (locals', mem) := by
  unfold writePlaceV2
  rw [resolvePlaceDestV2_local_ok]
  exact writePlaceDestV2_immediate_ok hCheck hSlot hSet

/-- Writing a value to an unprojected local in `writePlaceV2` witnesses that
the destination local slot exists and is live (`.dead` would fault). -/
theorem writePlaceV2_local_live {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem mem' : MemoryState}
    {dst : Place} {ty : MirTy} {val : Val}
    (hEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 bodyLocals locals mem dst ty val = .ok (locals', mem')) :
    ∃ slot, Trusted.MirSemantics.getElem? locals dst.localId = some slot ∧
      slot ≠ .dead := by
  cases hP : dst.projection with
  | cons _ _ => rw [hP] at hEmp; cases hEmp
  | nil =>
    have hRes : resolvePlaceDestV2 bodyLocals locals mem dst ty =
        .ok (.local dst.localId) := by
      unfold resolvePlaceDestV2
      rw [hP]
    unfold writePlaceV2 at hWr
    rw [hRes] at hWr
    dsimp only at hWr
    unfold writePlaceDestV2 at hWr
    cases hChk : checkValV2 val ty with
    | false => rw [ite_bool_true (by rw [hChk]; rfl)] at hWr; cases hWr
    | true =>
      rw [ite_bool_false (by rw [hChk]; rfl)] at hWr
      dsimp only at hWr
      cases hSlot : Trusted.MirSemantics.getElem? locals dst.localId with
      | none => rw [hSlot] at hWr; cases hWr
      | some slot =>
        cases slot with
        | dead => rw [hSlot] at hWr; cases hWr
        | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
          exact ⟨_, rfl, by intro h; cases h⟩

/-- Evaluate `CoreCallOp.sliceGetUncheckedRangeTo` on a `[u8]` slice. -/
theorem execCoreCallOp_sliceGetUncheckedRangeTo_ok {m : MemoryState}
    {inMut outMut : Mutability} {p pOut : PtrVal} {len lenOut endOff : UInt64}
    (hMut : (Mutability.beq inMut .shared &&
      Mutability.beq outMut .mut) = false)
    (hRef : refValidInMem m inMut (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ())
    (hGet : sliceGetUncheckedCheck m p len.toNat 0 endOff.toNat =
      .ok (.slicePtr pOut lenOut)) :
    execCoreCallOp m .sliceGetUncheckedRangeTo
      [(.ref inMut (.slice (.int .i8 false)), .slicePtr p len),
       (.rangeTo (.int .isize false), .rangeTo endOff)]
      (.ref outMut (.slice (.int .i8 false))) =
      .ok (.slicePtr pOut lenOut) := by
  unfold execCoreCallOp
  dsimp only
  have hW : (!IntWidth.beq .i8 .i8 || !(false == false)) = false := rfl
  rw [ite_bool_false hW]
  rw [ite_bool_false hMut]
  rw [hRef]
  exact hGet

/-- Specialize `execCoreCallOp_sliceGetUncheckedRangeTo_ok` to `&[u8]`. -/
theorem execCoreCallOp_sliceGetUncheckedRangeTo_shared_ok {m : MemoryState}
    {p pOut : PtrVal} {len lenOut endOff : UInt64}
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ())
    (hGet : sliceGetUncheckedCheck m p len.toNat 0 endOff.toNat =
      .ok (.slicePtr pOut lenOut)) :
    execCoreCallOp m .sliceGetUncheckedRangeTo
      [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len),
       (.rangeTo (.int .isize false), .rangeTo endOff)]
      (.ref .shared (.slice (.int .i8 false))) = .ok (.slicePtr pOut lenOut) :=
  execCoreCallOp_sliceGetUncheckedRangeTo_ok rfl hRef hGet

/-- Evaluate `CoreCallOp.sliceGetUncheckedRangeFrom` on a `[u8]` slice. -/
theorem execCoreCallOp_sliceGetUncheckedRangeFrom_ok {m : MemoryState}
    {inMut outMut : Mutability} {p pOut : PtrVal} {len lenOut startOff : UInt64}
    (hMut : (Mutability.beq inMut .shared &&
      Mutability.beq outMut .mut) = false)
    (hRef : refValidInMem m inMut (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ())
    (hGet : sliceGetUncheckedCheck m p len.toNat startOff.toNat len.toNat =
      .ok (.slicePtr pOut lenOut)) :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
      [(.ref inMut (.slice (.int .i8 false)), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref outMut (.slice (.int .i8 false))) =
      .ok (.slicePtr pOut lenOut) := by
  unfold execCoreCallOp
  dsimp only
  have hW : (!IntWidth.beq .i8 .i8 || !(false == false)) = false := rfl
  rw [ite_bool_false hW]
  rw [ite_bool_false hMut]
  rw [hRef]
  exact hGet

/-- Specialize `execCoreCallOp_sliceGetUncheckedRangeFrom_ok` to `&[u8]`. -/
theorem execCoreCallOp_sliceGetUncheckedRangeFrom_shared_ok {m : MemoryState}
    {p pOut : PtrVal} {len lenOut startOff : UInt64}
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ())
    (hGet : sliceGetUncheckedCheck m p len.toNat startOff.toNat len.toNat =
      .ok (.slicePtr pOut lenOut)) :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
      [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref .shared (.slice (.int .i8 false))) = .ok (.slicePtr pOut lenOut) :=
  execCoreCallOp_sliceGetUncheckedRangeFrom_ok rfl hRef hGet

/-- Evaluate `Rvalue.ref` / `&(*local)` reborrow when `refValidInMem` holds. -/
theorem evalRefRvalueV2_deref_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {srcMut reqMut : Mutability} {pt : MirTy} {v : Val}
    {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.ref srcMut pt))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hMut : (Mutability.beq srcMut .shared &&
      Mutability.beq reqMut .mut) = false)
    (hRef : refValidInMem mem reqMut pt v = .ok ())
    (hNoDyn : tyHasDynV2 pt = false := by rfl) :
    evalRefRvalueV2 bodyLocals locals mem (.ref reqMut pt) reqMut
      ⟨lid, [.deref]⟩ vtables = .ok (v, locals, mem) := by
  have hRefVT : refValidInMemWithVTables vtables mem reqMut pt v = .ok () := by
    cases pt with
    | dynTrait _ => cases hNoDyn
    | _ => exact hRef
  unfold evalRefRvalueV2
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false hMut]
  rw [ite_bool_false (by rw [mirTy_beq_refl (.ref reqMut pt)]; rfl)]
  rw [hRefVT]

/-- If every allocation id in `ids` belongs to `cm`, none is a callee
`.rodata` allocation. -/
theorem anyRodataAllocId_false_of_all_in_caller {cm : CallerMemory}
    {mem : MemoryState} :
    ∀ (ids : List AllocId),
      ids.all (fun aid => (findAllocation aid cm.allocations).isSome) = true →
      anyRodataAllocId cm mem ids = false
  | [], _ => rfl
  | aid :: rest, hAll => by
    change ((findAllocation aid cm.allocations).isSome &&
      rest.all (fun a => (findAllocation a cm.allocations).isSome)) = true
      at hAll
    cases hFind : findAllocation aid cm.allocations with
    | none => rw [hFind] at hAll; cases hAll
    | some _ =>
      rw [hFind] at hAll
      have hRest :
          rest.all (fun a => (findAllocation a cm.allocations).isSome) =
            true := hAll
      unfold anyRodataAllocId isRodataAllocId
      rw [hFind]
      exact anyRodataAllocId_false_of_all_in_caller rest hRest

/-- A payload enum's variant has no raw pointer when the enum has none. -/
theorem tyHasRawPtrV2_of_getElem :
    ∀ {vs : List MirTy} {i : Nat} {t : MirTy},
      tyListHasRawPtrV2 vs = false →
      Trusted.MirSemantics.getElem? vs i = some t → tyHasRawPtrV2 t = false
  | [], _, _, _, h => by cases h
  | v :: vs, 0, _, hNo, h => by
    cases h
    have hNo' : (tyHasRawPtrV2 v || tyListHasRawPtrV2 vs) = false := hNo
    cases hv : tyHasRawPtrV2 v with
    | false => rfl
    | true => rw [hv] at hNo'; cases hNo'
  | v :: vs, _ + 1, _, hNo, h => by
    have hNo' : (tyHasRawPtrV2 v || tyListHasRawPtrV2 vs) = false := hNo
    cases hv : tyHasRawPtrV2 v with
    | true => rw [hv] at hNo'; cases hNo'
    | false =>
      rw [hv] at hNo'
      exact tyHasRawPtrV2_of_getElem hNo' h

mutual
  /-- On types containing no raw pointers, `ptrOrRefAllocIds` agrees with
  `refAllocIds`. -/
  theorem ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr :
      ∀ (ty : MirTy) (v : Val),
        tyHasRawPtrV2 ty = false →
        ptrOrRefAllocIds ty v = refAllocIds ty v
    | .rawPtr _ _, _, hNoRaw => by cases hNoRaw
    | .tuple ts, v, hNoRaw => by
      cases v with
      | tuple vs => exact ptrOrRefAllocIdsList_eq_refAllocIdsList ts vs hNoRaw
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
      | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
      | array _ | bytes _
      | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ => rfl
      | optionVal optV => cases optV <;> rfl
    | .array elem _, v, hNoRaw => by
      cases v with
      | array vs =>
        exact ptrOrRefAllocIdsArray_eq_refAllocIdsArray elem vs hNoRaw
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
      | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
      | tuple _ | bytes _
      | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ => rfl
      | optionVal optV => cases optV <;> rfl
    | .option inner, v, hNoRaw => by
      cases v with
      | optionVal optV =>
        cases optV with
        | none => rfl
        | some iv =>
          exact ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr inner iv hNoRaw
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
      | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
      | tuple _ | array _ | bytes _
      | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ => rfl
    | .struct_ _ ts, v, hNoRaw => by
      cases v with
      | tuple vs => exact ptrOrRefAllocIdsList_eq_refAllocIdsList ts vs hNoRaw
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
      | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
      | array _ | bytes _
      | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ => rfl
      | optionVal optV => cases optV <;> rfl
    | .ref _ pt, v, _ => by cases pt <;> cases v <;> rfl
    | .int _ _, v, _ | .nonZero _ _, v, _ | .float _, v, _ | .simd _ _ _, v, _ | .bool, v, _ | .char, v, _ | .ordering, v, _ | .fnDef _, v, _ | .fnPtr _, v, _ | .union_ _ _, v, _ | .unsafeCell _, v, _ | .atomic _, v, _
    | .unit, v, _ | .slice _, v, _ | .str, v, _ | .enum _, v, _ | .rangeTo _, v, _
    | .rangeFrom _, v, _ | .unsupported, v, _ | .never, v, _
    | .range _, v, _ | .vec _, v, _ | .box _, v, _ | .recAdt _ _, v, _
    | .recSelf _, v, _ | .dynTrait _, v, _ | .dynMetadata _, v, _ | .fmtFormatter, v, _ => by
      cases v <;> rfl
    | .adtEnum _ vs, v, hNoRaw => by
      cases v with
      | adtVal i p =>
        dsimp only [ptrOrRefAllocIds, refAllocIds]
        cases hG : Trusted.MirSemantics.getElem? vs i with
        | none => rfl
        | some t =>
          exact ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr t p
            (tyHasRawPtrV2_of_getElem hNoRaw hG)
      | _ => rfl

  theorem ptrOrRefAllocIdsList_eq_refAllocIdsList :
      ∀ (ts : List MirTy) (vs : List Val),
        tyListHasRawPtrV2 ts = false →
        ptrOrRefAllocIdsList ts vs = refAllocIdsList ts vs
    | [], [], _ => rfl
    | [], _ :: _, _ => rfl
    | _ :: _, [], _ => rfl
    | t :: ts, v :: vs, hNoRaw => by
      change (tyHasRawPtrV2 t || tyListHasRawPtrV2 ts) = false at hNoRaw
      cases ht : tyHasRawPtrV2 t with
      | true => rw [ht] at hNoRaw; cases hNoRaw
      | false =>
        rw [ht] at hNoRaw
        unfold ptrOrRefAllocIdsList refAllocIdsList
        rw [ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr t v ht,
          ptrOrRefAllocIdsList_eq_refAllocIdsList ts vs hNoRaw]

  theorem ptrOrRefAllocIdsArray_eq_refAllocIdsArray (elem : MirTy) :
      ∀ (vs : List Val),
        tyHasRawPtrV2 elem = false →
        ptrOrRefAllocIdsArray elem vs = refAllocIdsArray elem vs
    | [], _ => rfl
    | v :: vs, hNoRaw => by
      unfold ptrOrRefAllocIdsArray refAllocIdsArray
      rw [ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr elem v hNoRaw,
        ptrOrRefAllocIdsArray_eq_refAllocIdsArray elem vs hNoRaw]
end

/-- A raw-pointer-free return value whose references stay in `cm` cannot carry
an escaping callee `.rodata` pointer. -/
theorem hasEscapingRodataPtr_false_of_refsStay {cm : CallerMemory}
    {mem : MemoryState} {ty : MirTy} {v : Val}
    (hStay : refsStayInCallerMem cm ty v = true)
    (hNoRaw : tyHasRawPtrV2 ty = false) :
    hasEscapingRodataPtr cm mem ty v = false := by
  unfold hasEscapingRodataPtr
  rw [ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr ty v hNoRaw]
  exact anyRodataAllocId_false_of_all_in_caller _ hStay

/-- When `mem.allocations = cm.allocations`, no allocation id can identify a
callee `.rodata` allocation. -/
theorem isRodataAllocId_false_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations)
    (aid : AllocId) :
    isRodataAllocId cm mem aid = false := by
  unfold isRodataAllocId
  rw [hEq]
  cases findAllocation aid cm.allocations <;> rfl

/-- When `mem.allocations = cm.allocations`, no list of allocation ids contains
a callee `.rodata` pointer. -/
theorem anyRodataAllocId_false_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations) :
    ∀ ids : List AllocId, anyRodataAllocId cm mem ids = false
  | [] => rfl
  | aid :: rest => by
    unfold anyRodataAllocId
    rw [isRodataAllocId_false_of_allocations_eq hEq aid,
      anyRodataAllocId_false_of_allocations_eq hEq rest]
    rfl

/-- When `mem.allocations = cm.allocations`, no return value (including raw
pointers) can carry an escaping callee `.rodata` pointer. -/
theorem hasEscapingRodataPtr_false_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations)
    (ty : MirTy) (v : Val) :
    hasEscapingRodataPtr cm mem ty v = false :=
  anyRodataAllocId_false_of_allocations_eq hEq _

/-- Evaluate `TerminatorKind.return_` on an initialized immediate `_0` given an
explicit non-escaping `.rodata` witness. -/
theorem evalTerminatorV2_return_ok_of_noRodata {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    {ps : PanicStrategy} {hLocal : Bool} {oc : Bool}
    {retTy : MirTy} {retVal : Val}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr callerMem mem retTy retVal = false)
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned
        ⟨retVal, extractReturnMemoryV2 callerMem mem frame.locals⟩) := by
  unfold evalTerminatorV2
  rw [hTerm, hCleanup, ite_bool_false rfl, hRetTy, hRetSlot]
  dsimp only
  rw [hNoRodata, ite_bool_false rfl, hNoDyn,
    ite_bool_true (rfl : (!false) = true),
    ite_bool_true (rfl : (!false) = true),
    ite_bool_false (by rw [hStay, hValid, hDisj]; rfl)]

/-- Evaluate `TerminatorKind.return_` on an initialized immediate `_0` whose
return type contains no raw pointers (`tyHasRawPtrV2 retTy = false`, discharged
by `rfl` for concrete types). -/
theorem evalTerminatorV2_return_ok {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    {ps : PanicStrategy} {hLocal : Bool} {oc : Bool}
    {retTy : MirTy} {retVal : Val}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoRaw : tyHasRawPtrV2 retTy = false := by rfl)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned
        ⟨retVal, extractReturnMemoryV2 callerMem mem frame.locals⟩) :=
  evalTerminatorV2_return_ok_of_noRodata hTerm hCleanup hRetTy hRetSlot
    (hasEscapingRodataPtr_false_of_refsStay hStay hNoRaw) hStay hValid hDisj hNoDyn

end Anneal.MirWp

end
