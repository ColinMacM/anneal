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
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2ReturnMem

public section

/-!
# Byte-Level Memory Load/Store Laws (`Anneal.MirSymExec.V2.MemLawsBytes`)

Pass-1 (`0` `._unsafe_rec`, `0` `sorry`, `{propext}`-only) byte-level read/write
algebraic laws (`readBytes_writeBytes_*` and
`loadIndirectV2_storeIndirectV2_*`).
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-! ## 1. Elementary `Nat` & `List` Splice Helpers (`{propext}` Only) -/

private theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) :
    b ≤ c - a := by
  have hSub := Nat.sub_le_sub_right h a
  rw [Nat.add_comm a b, Nat.add_sub_cancel] at hSub
  exact hSub

private theorem list_len_take_of_le {α : Type} :
    ∀ (xs : List α) (n : Nat), n ≤ xs.length → (xs.take n).length = n
  | _, 0, _ => rfl
  | [], _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs, k + 1, h =>
    congrArg Nat.succ (list_len_take_of_le xs k (Nat.le_of_succ_le_succ h))

private theorem list_len_drop {α : Type} :
    ∀ (xs : List α) (n : Nat), (xs.drop n).length = xs.length - n
  | [], 0 => rfl
  | [], k + 1 => (Nat.zero_sub (k + 1)).symm
  | _ :: xs, 0 => rfl
  | _ :: xs, k + 1 => by
    change (xs.drop k).length = (xs.length + 1) - (k + 1)
    rw [list_len_drop xs k, Nat.succ_sub_succ]

private theorem list_drop_append_of_len {α : Type} :
    ∀ (xs ys : List α) (n : Nat), xs.length = n → (xs ++ ys).drop n = ys
  | [], _, 0, _ => rfl
  | [], _, _ + 1, h => by cases h
  | _ :: _, _, 0, h => by cases h
  | _ :: xs, ys, k + 1, h => by
    injection h with hk
    exact list_drop_append_of_len xs ys k hk

private theorem list_drop_append_of_le {α : Type} :
    ∀ (xs ys : List α) (n : Nat), n ≤ xs.length →
      (xs ++ ys).drop n = xs.drop n ++ ys
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs, ys, k + 1, h =>
    list_drop_append_of_le xs ys k (Nat.le_of_succ_le_succ h)

private theorem list_drop_append_of_ge {α : Type} :
    ∀ (xs ys : List α) (n : Nat), xs.length ≤ n →
      (xs ++ ys).drop n = ys.drop (n - xs.length)
  | [], ys, n, _ => by
    change ys.drop n = ys.drop (n - 0)
    rw [Nat.sub_zero]
  | _ :: _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs, ys, k + 1, h => by
    change (xs ++ ys).drop k = ys.drop ((k + 1) - (xs.length + 1))
    rw [Nat.succ_sub_succ]
    exact list_drop_append_of_ge xs ys k (Nat.le_of_succ_le_succ h)

private theorem list_take_append_of_len {α : Type} :
    ∀ (xs ys : List α) (n : Nat), xs.length = n → (xs ++ ys).take n = xs
  | [], _, 0, _ => rfl
  | [], _, _ + 1, h => by cases h
  | _ :: _, _, 0, h => by cases h
  | x :: xs, ys, k + 1, h => by
    injection h with hk
    exact congrArg (x :: ·) (list_take_append_of_len xs ys k hk)

private theorem list_take_append_of_le {α : Type} :
    ∀ (xs ys : List α) (n : Nat), n ≤ xs.length →
      (xs ++ ys).take n = xs.take n
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | x :: xs, ys, k + 1, h =>
    congrArg (x :: ·) (list_take_append_of_le xs ys k (Nat.le_of_succ_le_succ h))

private theorem list_drop_nil {α : Type} : ∀ k : Nat, ([] : List α).drop k = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_take_nil {α : Type} : ∀ k : Nat, ([] : List α).take k = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_drop_drop {α : Type} :
    ∀ (m k : Nat) (xs : List α), (xs.drop m).drop k = xs.drop (m + k)
  | 0, k, xs => by
    rw [Nat.zero_add]; rfl
  | m + 1, k, [] => by
    rw [list_drop_nil, list_drop_nil, list_drop_nil]
  | m + 1, k, _ :: xs => by
    rw [Nat.succ_add m k]
    exact list_drop_drop m k xs

private theorem list_drop_take {α : Type} :
    ∀ (m k : Nat) (xs : List α),
      (xs.take (m + k)).drop m = (xs.drop m).take k
  | 0, k, xs => by
    rw [Nat.zero_add]; rfl
  | m + 1, k, [] => by
    rw [list_take_nil, list_drop_nil, list_take_nil]
  | m + 1, k, _ :: xs => by
    rw [Nat.succ_add m k]
    exact list_drop_take m k xs

private theorem list_take_take_of_le {α : Type} :
    ∀ {a b : Nat} (xs : List α), a ≤ b → (xs.take b).take a = xs.take a
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, [], _ => rfl
  | _ + 1, _ + 1, x :: xs, h =>
    congrArg (x :: ·) (list_take_take_of_le xs (Nat.le_of_succ_le_succ h))

/-- Total byte length is preserved by in-bounds range splicing. -/
theorem listSplice_length {α : Type} {xs bs : List α} {off : Nat}
    (h : off + bs.length ≤ xs.length) :
    (xs.take off ++ bs ++ xs.drop (off + bs.length)).length = xs.length := by
  have hOff : off ≤ xs.length := Nat.le_trans (Nat.le_add_right off bs.length) h
  rw [List.length_append, List.length_append, list_len_take_of_le xs off hOff,
    list_len_drop, Nat.add_sub_of_le h]

/-- Reading the spliced range back returns `bs`. -/
theorem listSplice_read_same {α : Type} {xs bs : List α} {off : Nat}
    (hOff : off ≤ xs.length) :
    ((xs.take off ++ bs ++ xs.drop (off + bs.length)).drop off).take
        bs.length = bs := by
  rw [List.append_assoc,
    list_drop_append_of_len _ _ off (list_len_take_of_le xs off hOff),
    list_take_append_of_len _ _ bs.length rfl]

/-- Reading `[off1, off1 + sz1)` when `off1 + sz1 ≤ off2` is unaffected by a
splice at `off2`. -/
theorem listSplice_read_disjoint_left {α : Type} {xs bs : List α}
    {off1 sz1 off2 : Nat}
    (hDisj : off1 + sz1 ≤ off2)
    (hIn : off2 + bs.length ≤ xs.length) :
    ((xs.take off2 ++ bs ++ xs.drop (off2 + bs.length)).drop off1).take sz1 =
      (xs.drop off1).take sz1 := by
  have hOff2 : off2 ≤ xs.length := Nat.le_trans (Nat.le_add_right _ _) hIn
  have hTake2Len : (xs.take off2).length = off2 :=
    list_len_take_of_le xs off2 hOff2
  have hOff1Le : off1 ≤ (xs.take off2).length := by
    rw [hTake2Len]
    exact Nat.le_trans (Nat.le_add_right off1 sz1) hDisj
  have hSzLe : sz1 ≤ ((xs.take off2).drop off1).length := by
    rw [list_len_drop, hTake2Len]
    exact nat_le_sub_of_add_le hDisj
  rw [List.append_assoc,
    list_drop_append_of_le (xs.take off2) _ off1 hOff1Le,
    list_take_append_of_le ((xs.take off2).drop off1) _ sz1 hSzLe]
  have hSum : off1 + (off2 - off1) = off2 :=
    Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right off1 sz1) hDisj)
  have hSzLeSub : sz1 ≤ off2 - off1 := nat_le_sub_of_add_le hDisj
  rw [← hSum, list_drop_take, list_take_take_of_le _ hSzLeSub]

/-- Reading `[off1, off1 + sz1)` when `off2 + bs.length ≤ off1` is unaffected by
a splice at `off2`. -/
theorem listSplice_read_disjoint_right {α : Type} {xs bs : List α}
    {off1 sz1 off2 : Nat}
    (hDisj : off2 + bs.length ≤ off1)
    (hIn : off2 + bs.length ≤ xs.length) :
    ((xs.take off2 ++ bs ++ xs.drop (off2 + bs.length)).drop off1).take sz1 =
      (xs.drop off1).take sz1 := by
  have hOff2 : off2 ≤ xs.length := Nat.le_trans (Nat.le_add_right _ _) hIn
  have hPrefLen : (xs.take off2 ++ bs).length = off2 + bs.length := by
    rw [List.length_append, list_len_take_of_le xs off2 hOff2]
  have hGe : (xs.take off2 ++ bs).length ≤ off1 := by
    rw [hPrefLen]; exact hDisj
  rw [list_drop_append_of_ge (xs.take off2 ++ bs) _ off1 hGe, hPrefLen,
    list_drop_drop, Nat.add_sub_of_le hDisj]

/-! ## 2. `findAllocation` / `replaceAllocation` & `writeBytes` Inversion -/

/-- Updating the matching allocation preserves lookup at `a'.allocId`. -/
theorem findAllocation_replaceAllocation_same :
    ∀ (allocs : List Allocation) (a a' : Allocation),
      findAllocation a'.allocId allocs = some a →
      findAllocation a'.allocId (replaceAllocation a' allocs) = some a'
  | [], _, _, h => by cases h
  | x :: rest, a, a', h => by
    unfold findAllocation at h
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [ite_bool_true rfl]
      unfold findAllocation
      rw [Nat.beq_refl]
      rfl
    | false =>
      rw [ite_bool_false rfl]
      rw [ite_bool_false hEq] at h
      unfold findAllocation
      rw [ite_bool_false hEq]
      exact findAllocation_replaceAllocation_same rest a a' h

/-- Replacing an allocation with a different id preserves `findAllocation` at
`readId`. -/
theorem findAllocation_replaceAllocation_ne (readId : AllocId) (a' : Allocation)
    (hNe : a'.allocId ≠ readId) :
    ∀ allocs : List Allocation,
      findAllocation readId (replaceAllocation a' allocs) =
        findAllocation readId allocs
  | [] => rfl
  | x :: rest => by
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [ite_bool_true rfl]
      have hXEq : x.allocId = a'.allocId := Nat.eq_of_beq_eq_true hEq
      have hXNe : Nat.beq x.allocId readId = false := by
        cases hR : Nat.beq x.allocId readId with
        | false => rfl
        | true =>
          exact False.elim (hNe (by rw [← hXEq]; exact Nat.eq_of_beq_eq_true hR))
      have hANe : Nat.beq a'.allocId readId = false := by
        cases hR : Nat.beq a'.allocId readId with
        | false => rfl
        | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hR))
      change (if Nat.beq a'.allocId readId then some a'
          else findAllocation readId rest) =
        (if Nat.beq x.allocId readId then some x
          else findAllocation readId rest)
      rw [hANe, hXNe]
      rfl
    | false =>
      rw [ite_bool_false rfl]
      unfold findAllocation
      cases Nat.beq x.allocId readId
      · exact findAllocation_replaceAllocation_ne readId a' hNe rest
      · rfl

/-- Exact inversion of `writeBytes m place al bs = .ok m'`. -/
theorem writeBytes_inv {m m' : MemoryState} {place : MemPlace} {al : Nat}
    {bs : List AllocByte} (hW : writeBytes m place al bs = .ok m') :
    ∃ a : Allocation,
      findAllocation place.allocId m.allocations = some a ∧
      isAligned a place.offset al = true ∧
      ((Nat.beq bs.length 0 = true ∧ m' = m) ∨
        (Nat.beq bs.length 0 = false ∧
         a.live = true ∧
         isInBounds a place.offset bs.length = true ∧
         a.mutability = .mut ∧
         m' = { m with
           allocations :=
             replaceAllocation
               { a with
                 bytes := a.bytes.take place.offset ++ bs ++
                   a.bytes.drop (place.offset + bs.length) }
               m.allocations })) := by
  unfold writeBytes at hW
  cases hF : findAllocation place.allocId m.allocations with
  | none => rw [hF] at hW; cases hW
  | some a =>
    rw [hF] at hW
    dsimp only at hW
    cases hZ : Nat.beq bs.length 0 with
    | true =>
      rw [ite_bool_true hZ] at hW
      cases hAl : isAligned a place.offset al with
      | false => rw [hAl] at hW; cases hW
      | true =>
        rw [hAl, Bool.not_true, ite_bool_false rfl] at hW
        injection hW with hM
        exact ⟨a, rfl, hAl, Or.inl ⟨rfl, hM.symm⟩⟩
    | false =>
      rw [ite_bool_false hZ] at hW
      cases hGuard : (!a.live || !isInBounds a place.offset bs.length ||
          !isAligned a place.offset al) with
      | true => rw [ite_bool_true hGuard] at hW; cases hW
      | false =>
        rw [ite_bool_false hGuard] at hW
        have hG1 := bool_or_eq_false hGuard
        have hG2 := bool_or_eq_false hG1.1
        have hAl : isAligned a place.offset al = true :=
          bool_not_false_eq_true hG1.2
        have hLv : a.live = true := bool_not_false_eq_true hG2.1
        have hIb : isInBounds a place.offset bs.length = true :=
          bool_not_false_eq_true hG2.2
        cases hMut : a.mutability with
        | shared => rw [hMut] at hW; cases hW
        | «mut» =>
          rw [hMut] at hW
          dsimp only at hW
          injection hW with hM
          refine ⟨a, rfl, hAl, Or.inr ⟨rfl, hLv, hIb, hMut, ?_⟩⟩
          rw [hMut]
          exact hM.symm

/-! ## 3. Allocation Metadata & `ptrAddInMem` Preservation -/

/-- Every allocation looked up in `m'` after `writeBytes` corresponds to an
allocation in `m` with identical `allocId`, `alignLog2`, `mutability`, `live`,
and byte length. -/
theorem writeBytes_alloc_meta {m m' : MemoryState} {wp : MemPlace} {wal : Nat}
    {wbs : List AllocByte} {aid : AllocId} {a' : Allocation}
    (hW : writeBytes m wp wal wbs = .ok m')
    (hF' : findAllocation aid m'.allocations = some a') :
    ∃ a : Allocation,
      findAllocation aid m.allocations = some a ∧
      a'.allocId = a.allocId ∧
      a'.alignLog2 = a.alignLog2 ∧
      a'.mutability = a.mutability ∧
      a'.live = a.live ∧
      a'.bytes.length = a.bytes.length := by
  let ⟨aw, hFw, _, hCase⟩ := writeBytes_inv hW
  cases hCase with
  | inl hZero =>
    rw [hZero.2] at hF'
    exact ⟨a', hF', rfl, rfl, rfl, rfl, rfl⟩
  | inr hNonZ =>
    let ⟨_, _, hIb, _, hM'⟩ := hNonZ
    have hAwId : aw.allocId = wp.allocId :=
      findAllocation_allocId_eq hFw
    let aw' : Allocation :=
      { aw with
        bytes := aw.bytes.take wp.offset ++ wbs ++
          aw.bytes.drop (wp.offset + wbs.length) }
    have hAw'Len : aw'.bytes.length = aw.bytes.length :=
      listSplice_length (Nat.le_of_ble_eq_true hIb)
    cases hEq : Nat.beq wp.allocId aid with
    | true =>
      have hIdEq : wp.allocId = aid := Nat.eq_of_beq_eq_true hEq
      subst hIdEq
      have hFind' : findAllocation aw.allocId m'.allocations = some aw' := by
        rw [hM']; dsimp only
        exact findAllocation_replaceAllocation_same m.allocations aw aw'
          (by rw [hAwId]; exact hFw)
      rw [← hAwId] at hF'
      rw [hFind'] at hF'
      injection hF' with hEqA
      subst hEqA
      exact ⟨aw, hFw, rfl, rfl, rfl, rfl, hAw'Len⟩
    | false =>
      have hNe : wp.allocId ≠ aid := fun h => by
        subst h; rw [Nat.beq_refl] at hEq; cases hEq
      have hAwNe : aw'.allocId ≠ aid := by
        change aw.allocId ≠ aid
        rw [hAwId]; exact hNe
      rw [hM'] at hF'
      dsimp only at hF'
      rw [findAllocation_replaceAllocation_ne aid aw' hAwNe m.allocations] at hF'
      exact ⟨a', hF', rfl, rfl, rfl, rfl, rfl⟩

/-- `writeBytes` preserves `findAllocation aid ... = none`. -/
theorem writeBytes_find_none {m m' : MemoryState} {wp : MemPlace} {wal : Nat}
    {wbs : List AllocByte} {aid : AllocId}
    (hW : writeBytes m wp wal wbs = .ok m') :
    findAllocation aid m.allocations = none →
    findAllocation aid m'.allocations = none := by
  intro hNone
  cases hF' : findAllocation aid m'.allocations with
  | none => rfl
  | some a' =>
    let ⟨a, hF, _⟩ := writeBytes_alloc_meta hW hF'
    rw [hNone] at hF; cases hF

/-- `ptrAddInMem` is invariant across any successful `writeBytes`. -/
theorem ptrAddInMem_writeBytes {m m' : MemoryState} {wp : MemPlace} {wal : Nat}
    {wbs : List AllocByte} {elemSize : Nat} {p : PtrVal} {count : Nat}
    (hW : writeBytes m wp wal wbs = .ok m') :
    ptrAddInMem m' elemSize p count = ptrAddInMem m elemSize p count := by
  let ⟨aw, hFw, _, hCase⟩ := writeBytes_inv hW
  cases hCase with
  | inl hZero => rw [hZero.2]
  | inr hNonZ =>
    let ⟨_, _, hIb, _, hM'⟩ := hNonZ
    have hAwId : aw.allocId = wp.allocId := findAllocation_allocId_eq hFw
    have hIn : wp.offset + wbs.length ≤ aw.bytes.length := Nat.le_of_ble_eq_true hIb
    let aw' : Allocation :=
      { aw with
        bytes := aw.bytes.take wp.offset ++ wbs ++
          aw.bytes.drop (wp.offset + wbs.length) }
    have hAw'Len : aw'.bytes.length = aw.bytes.length := listSplice_length hIn
    unfold ptrAddInMem
    change (if (!Nat.blt (count * elemSize) isizeMaxBytes) = true then
          Except.error FaultKind.undefined
        else
          match p.allocId with
          | none =>
            if Nat.beq (count * elemSize) 0 then Except.ok p
            else Except.error FaultKind.undefined
          | some aid =>
            match findAllocation aid m'.allocations with
            | none => Except.error FaultKind.undefined
            | some a =>
              if !a.live || !Nat.ble (p.offsetBytes.toNat + count * elemSize) a.bytes.length then
                Except.error FaultKind.undefined
              else
                Except.ok { p with offsetBytes := UInt64.ofNat (p.offsetBytes.toNat + count * elemSize) }) =
      (if (!Nat.blt (count * elemSize) isizeMaxBytes) = true then
          Except.error FaultKind.undefined
        else
          match p.allocId with
          | none =>
            if Nat.beq (count * elemSize) 0 then Except.ok p
            else Except.error FaultKind.undefined
          | some aid =>
            match findAllocation aid m.allocations with
            | none => Except.error FaultKind.undefined
            | some a =>
              if !a.live || !Nat.ble (p.offsetBytes.toNat + count * elemSize) a.bytes.length then
                Except.error FaultKind.undefined
              else
                Except.ok { p with offsetBytes := UInt64.ofNat (p.offsetBytes.toNat + count * elemSize) })
    cases Nat.blt (count * elemSize) isizeMaxBytes with
    | false => rfl
    | true =>
      rw [Bool.not_true, ite_bool_false rfl, ite_bool_false rfl]
      cases p.allocId with
      | none => rfl
      | some aid =>
        dsimp only
        cases hEq : Nat.beq wp.allocId aid with
        | true =>
          have hIdEq : wp.allocId = aid := Nat.eq_of_beq_eq_true hEq
          subst hIdEq
          have hFw' : findAllocation aw.allocId m.allocations = some aw := by
            rw [hAwId]; exact hFw
          have hFindM' : findAllocation aw.allocId m'.allocations = some aw' := by
            rw [hM']; dsimp only
            exact findAllocation_replaceAllocation_same m.allocations aw aw' hFw'
          rw [← hAwId]
          rw [hFw', hFindM']
          dsimp only
          rw [hAw'Len]
        | false =>
          have hNe : wp.allocId ≠ aid := fun h => by
            subst h; rw [Nat.beq_refl] at hEq; cases hEq
          have hAwNe : aw'.allocId ≠ aid := by
            change aw.allocId ≠ aid; rw [hAwId]; exact hNe
          rw [hM']; dsimp only
          rw [findAllocation_replaceAllocation_ne aid aw' hAwNe m.allocations]

/-- `ptrAddInMem` is invariant across any successful `storeIndirectV2`. -/
theorem ptrAddInMem_storeIndirectV2 {m m' : MemoryState} {ty : MirTy}
    {wp : MemPlace} {wv : Val} {elemSize : Nat} {p : PtrVal} {count : Nat}
    (hS : storeIndirectV2 m ty wp wv = .ok m') :
    ptrAddInMem m' elemSize p count = ptrAddInMem m elemSize p count := by
  unfold storeIndirectV2 at hS
  cases hLay : layoutOfTyV2 ty with
  | none => rw [hLay] at hS; cases hS
  | some lay =>
    rw [hLay] at hS
    dsimp only at hS
    cases hEnc : encodeValV2 profileV2TargetEndian ty wv with
    | error _ => rw [hEnc] at hS; cases hS
    | ok bs =>
      rw [hEnc] at hS
      dsimp only at hS
      exact ptrAddInMem_writeBytes hS

/-! ## 4. `readBytes` / `writeBytes` Read-After-Write & Disjointness Laws -/

/-- Reading back the exact bytes written by `writeBytes` returns `bs`. -/
theorem readBytes_writeBytes_same {m m' : MemoryState} {place : MemPlace}
    {al : Nat} {bs : List AllocByte} (hW : writeBytes m place al bs = .ok m') :
    readBytes m' place bs.length al = .ok bs := by
  let ⟨a, hF, hAl, hCase⟩ := writeBytes_inv hW
  cases hCase with
  | inl hZero =>
    let ⟨hLenZ, hM'⟩ := hZero
    have hBsNil : bs = [] := by
      cases bs with
      | nil => rfl
      | cons _ _ => cases hLenZ
    subst hBsNil
    subst hM'
    unfold readBytes
    rw [hF]
    dsimp only [List.length, Nat.beq]
    rw [ite_bool_true rfl, hAl, Bool.not_true, ite_bool_false rfl]
  | inr hNonZ =>
    let ⟨hPos, hLv, hIb, _, hM'⟩ := hNonZ
    have hAwId : a.allocId = place.allocId := findAllocation_allocId_eq hF
    let a' : Allocation :=
      { a with
        bytes := a.bytes.take place.offset ++ bs ++
          a.bytes.drop (place.offset + bs.length) }
    have hFind' : findAllocation place.allocId m'.allocations = some a' := by
      rw [hM']; dsimp only; rw [← hAwId]
      exact findAllocation_replaceAllocation_same m.allocations a a'
        (by rw [hAwId]; exact hF)
    have hLe : place.offset + bs.length ≤ a.bytes.length :=
      Nat.le_of_ble_eq_true hIb
    have hOff : place.offset ≤ a.bytes.length :=
      Nat.le_trans (Nat.le_add_right _ _) hLe
    have hIb' : isInBounds a' place.offset bs.length = true := by
      change Nat.ble (place.offset + bs.length) a'.bytes.length = true
      change Nat.ble (place.offset + bs.length) a.bytes.length = true at hIb
      rw [show a'.bytes.length = a.bytes.length from listSplice_length hLe]
      exact hIb
    have hAl' : isAligned a' place.offset al = true := hAl
    unfold readBytes
    rw [hFind']
    dsimp only
    rw [ite_bool_false hPos, hLv, hIb', hAl', Bool.not_true,
      Bool.false_or, Bool.false_or, ite_bool_false rfl]
    exact congrArg Except.ok (listSplice_read_same hOff)

/-- Writing to allocation `wPlace.allocId` leaves `readBytes` on any distinct
allocation `rPlace.allocId` unchanged. -/
theorem readBytes_writeBytes_disjoint_alloc {m m' : MemoryState}
    {wPlace rPlace : MemPlace} {wAl rSz rAl : Nat} {wBs : List AllocByte}
    (hNe : wPlace.allocId ≠ rPlace.allocId)
    (hW : writeBytes m wPlace wAl wBs = .ok m') :
    readBytes m' rPlace rSz rAl = readBytes m rPlace rSz rAl := by
  let ⟨a, hF, _, hCase⟩ := writeBytes_inv hW
  cases hCase with
  | inl hZero => rw [hZero.2]
  | inr hNonZ =>
    let ⟨_, _, _, _, hM'⟩ := hNonZ
    have hAwId : a.allocId = wPlace.allocId := findAllocation_allocId_eq hF
    let a' : Allocation :=
      { a with
        bytes := a.bytes.take wPlace.offset ++ wBs ++
          a.bytes.drop (wPlace.offset + wBs.length) }
    have hAwNe : a'.allocId ≠ rPlace.allocId := by
      change a.allocId ≠ rPlace.allocId; rw [hAwId]; exact hNe
    unfold readBytes
    rw [hM']
    dsimp only
    rw [findAllocation_replaceAllocation_ne rPlace.allocId a' hAwNe m.allocations]

/-- Writing `[wPlace.offset, wPlace.offset + wBs.length)` leaves any disjoint
`readBytes` `[rPlace.offset, rPlace.offset + rSz)` unchanged (same or distinct
allocations). -/
theorem readBytes_writeBytes_disjoint {m m' : MemoryState}
    {wPlace rPlace : MemPlace} {wAl rSz rAl : Nat} {wBs : List AllocByte}
    (hDisj :
      wPlace.allocId ≠ rPlace.allocId ∨
      wPlace.offset + wBs.length ≤ rPlace.offset ∨
      rPlace.offset + rSz ≤ wPlace.offset)
    (hW : writeBytes m wPlace wAl wBs = .ok m') :
    readBytes m' rPlace rSz rAl = readBytes m rPlace rSz rAl := by
  cases hDisj with
  | inl hNe => exact readBytes_writeBytes_disjoint_alloc hNe hW
  | inr hRange =>
    let ⟨a, hF, _, hCase⟩ := writeBytes_inv hW
    cases hCase with
    | inl hZero => rw [hZero.2]
    | inr hNonZ =>
      let ⟨_, _, hIb, _, hM'⟩ := hNonZ
      have hIn : wPlace.offset + wBs.length ≤ a.bytes.length :=
        Nat.le_of_ble_eq_true hIb
      have hAwId : a.allocId = wPlace.allocId := findAllocation_allocId_eq hF
      cases hIdEq : Nat.beq wPlace.allocId rPlace.allocId with
      | false =>
        have hNe : wPlace.allocId ≠ rPlace.allocId := fun h => by
          rw [h, Nat.beq_refl] at hIdEq; cases hIdEq
        exact readBytes_writeBytes_disjoint_alloc hNe hW
      | true =>
        have hSameId : wPlace.allocId = rPlace.allocId :=
          Nat.eq_of_beq_eq_true hIdEq
        let a' : Allocation :=
          { a with
            bytes := a.bytes.take wPlace.offset ++ wBs ++
              a.bytes.drop (wPlace.offset + wBs.length) }
        have hFind' : findAllocation rPlace.allocId m'.allocations = some a' := by
          rw [← hSameId, hM']; dsimp only; rw [← hAwId]
          exact findAllocation_replaceAllocation_same m.allocations a a'
            (by rw [hAwId]; exact hF)
        have hFindOrig : findAllocation rPlace.allocId m.allocations = some a := by
          rw [← hSameId]; exact hF
        have hLenEq : a'.bytes.length = a.bytes.length := listSplice_length hIn
        unfold readBytes
        rw [hFind', hFindOrig]
        dsimp only
        cases hSzZ : Nat.beq rSz 0 with
        | true =>
          rw [ite_bool_true rfl]
          rfl
        | false =>
          rw [ite_bool_false rfl]
          have hIbEq : isInBounds a' rPlace.offset rSz = isInBounds a rPlace.offset rSz := by
            change Nat.ble (rPlace.offset + rSz) a'.bytes.length =
              Nat.ble (rPlace.offset + rSz) a.bytes.length
            rw [hLenEq]
          change (if !a'.live || !isInBounds a' rPlace.offset rSz ||
              !isAligned a' rPlace.offset rAl then Except.error FaultKind.undefined
            else Except.ok ((a'.bytes.drop rPlace.offset).take rSz)) =
            (if !a.live || !isInBounds a rPlace.offset rSz ||
              !isAligned a rPlace.offset rAl then Except.error FaultKind.undefined
            else Except.ok ((a.bytes.drop rPlace.offset).take rSz))
          have hLvEq : a'.live = a.live := rfl
          have hAlEq : isAligned a' rPlace.offset rAl = isAligned a rPlace.offset rAl := rfl
          rw [hLvEq, hIbEq, hAlEq]
          cases (!a.live || !isInBounds a rPlace.offset rSz ||
              !isAligned a rPlace.offset rAl) with
          | true => rfl
          | false =>
            cases hRange with
            | inl hRight =>
              rw [listSplice_read_disjoint_right hRight hIn]
            | inr hLeft =>
              rw [listSplice_read_disjoint_left hLeft hIn]

/-! ## 5. `loadIndirectV2` / `storeIndirectV2` & Pointer Memory Access -/

/-- Recognizer for reference types (`&T` / `&mut T`) without wildcard matchers
so kernel-physics avoids `_sparseCasesOn`. -/
@[expose] def isRefTy : MirTy → Bool
  | .ref _ _ => true
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .tuple _ | .rawPtr _ _ | .slice _ | .str | .array _ _ | .vec _ | .box _
  | .rangeTo _ | .rangeFrom _ | .range _ | .option _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ | .nonNull _ => false

/-- Exact `[.deref]` read operation matching the `.deref` arm of
`Trusted.MirSemantics.readPlaceV2`:
zero-sized non-provenance reads check non-null alignment, provenance reads call
`loadIndirectV2`, and inner `.ref` pointees additionally check `refsValidInMem`.
-/
@[expose] noncomputable def readMemPtrV2 (mem : MemoryState) (pt : MirTy)
    (pv : PtrVal) : Except FaultKind Val :=
  if isUnsizedTy pt then
    .error .unsupported
  else
    match layoutOfTyV2 pt with
    | none => .error .unsupported
    | some lay =>
      match pv.allocId with
      | none =>
        if Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then
          .error .undefined
        else
          match decodeValV2 profileV2TargetEndian pt [] with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some v) => .ok v
      | some aid =>
        match loadIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ with
        | .error k => .error k
        | .ok none => .error .undefined
        | .ok (some v) =>
          if isRefTy pt then
            if !refsValidInMem mem pt v then .error .undefined else .ok v
          else
            .ok v

/-- Exact `[.deref]` write operation matching the `.deref` arm of
`Trusted.MirSemantics.writePlaceDestV2`: requires `checkValV2 val pt`, non-null
aligned ZST when no
provenance, and live mutable storage via `storeIndirectV2` when provenance is
present. -/
@[expose] noncomputable def writeMemPtrV2 (mem : MemoryState) (pt : MirTy)
    (pv : PtrVal) (val : Val) : Except FaultKind MemoryState :=
  if isUnsizedTy pt || !checkValV2 val pt then
    .error .unsupported
  else
    match layoutOfTyV2 pt with
    | none => .error .unsupported
    | some lay =>
      match pv.allocId with
      | none =>
        if Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then
          .error .undefined
        else
          match encodeValV2 profileV2TargetEndian pt val with
          | .error k => .error k
          | .ok [] => .ok mem
          | .ok (_ :: _) => .error .unsupported
      | some aid =>
        match findAllocation aid mem.allocations with
        | none => .error .undefined
        | some a =>
          if Nat.blt 0 lay.size &&
              (!a.live || !Mutability.beq a.mutability .mut) then
            .error .undefined
          else
            storeIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ val

/-- Reading back after `storeIndirectV2` yields `decodeValV2` on the encoded
bytes whenever encoding produces `lay.size` bytes. -/
theorem loadIndirectV2_storeIndirectV2_same {m m' : MemoryState} {ty : MirTy}
    {place : MemPlace} {val : Val} {lay : LayoutData} {bs : List AllocByte}
    (hLay : layoutOfTyV2 ty = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian ty val = .ok bs)
    (hLen : bs.length = lay.size)
    (hStore : storeIndirectV2 m ty place val = .ok m') :
    loadIndirectV2 m' ty place = decodeValV2 profileV2TargetEndian ty bs := by
  unfold storeIndirectV2 at hStore
  rw [hLay] at hStore
  dsimp only at hStore
  rw [hEnc] at hStore
  dsimp only at hStore
  unfold loadIndirectV2
  rw [hLay]
  dsimp only
  rw [← hLen, readBytes_writeBytes_same hStore]

/-- Disjointness for `loadIndirectV2` across `storeIndirectV2` given encoded
byte length `wBs.length`. -/
theorem loadIndirectV2_storeIndirectV2_disjoint {m m' : MemoryState}
    {wTy rTy : MirTy} {wPlace rPlace : MemPlace} {wVal : Val}
    {wBs : List AllocByte} {rLay : LayoutData}
    (hRLay : layoutOfTyV2 rTy = some rLay)
    (hWEnc : encodeValV2 profileV2TargetEndian wTy wVal = .ok wBs)
    (hDisj :
      wPlace.allocId ≠ rPlace.allocId ∨
      wPlace.offset + wBs.length ≤ rPlace.offset ∨
      rPlace.offset + rLay.size ≤ wPlace.offset)
    (hStore : storeIndirectV2 m wTy wPlace wVal = .ok m') :
    loadIndirectV2 m' rTy rPlace = loadIndirectV2 m rTy rPlace := by
  unfold storeIndirectV2 at hStore
  cases hWLay : layoutOfTyV2 wTy with
  | none => rw [hWLay] at hStore; cases hStore
  | some wLay =>
    rw [hWLay] at hStore
    dsimp only at hStore
    rw [hWEnc] at hStore
    dsimp only at hStore
    unfold loadIndirectV2
    rw [hRLay]
    dsimp only
    rw [readBytes_writeBytes_disjoint hDisj hStore]

end Anneal.MirSymExec.V2

end
