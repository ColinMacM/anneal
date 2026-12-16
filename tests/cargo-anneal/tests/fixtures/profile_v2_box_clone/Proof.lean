-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp
import Anneal.MirWp.V2Memory

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Types -/

local notation "u32T" => MirTy.int IntWidth.i32 false

/-- `W(pub u32)`: 4 bytes, alignment `2^2`, its field at offset 0. -/
local notation "wT" => MirTy.struct_ (StructLayout.mk 974879746 4 2 [0]) [u32T]

local notation "boxWT" => MirTy.box wT

private theorem lay_w : layoutOfTyV2 wT = some ⟨4, 2⟩ := rfl
private theorem lay_u32 : layoutOfTyV2 u32T = some ⟨4, 2⟩ := rfl
private theorem lay_boxW : layoutOfTyV2 boxWT = some ⟨8, 3⟩ := rfl

/-! ## Boolean and List Helpers -/

private theorem ib_false {α : Type} (c : Bool) {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

private theorem ib_true {α : Type} (c : Bool) {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

private theorem tk_tk : ∀ (l : List AllocByte) (a b : Nat), a ≤ b →
    (l.take b).take a = l.take a
  | [], a, b, _ => by cases a <;> cases b <;> rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, a + 1, b + 1, h => by
    show x :: (xs.take b).take a = x :: xs.take a
    rw [tk_tk xs a b (Nat.le_of_succ_le_succ h)]

/-! ## Bytes -/

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    have hNat : (BitVec.ofNat 8 bv.toNat).toNat = bv.toNat :=
      Nat.mod_eq_of_lt bv.isLt
    exact congrArg UInt8.ofBitVec (bitVec_eq_of_toNat_eq hNat)

/-- Little-endian encoding inverts little-endian decoding. -/
private theorem leBytes_natOfLe : ∀ bs : List UInt8,
    leBytesOfNat bs.length (natOfLeBytes bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hm : Nat.mod (b.toNat + 256 * natOfLeBytes bs) 256 = b.toNat := by
      show (b.toNat + 256 * natOfLeBytes bs) % 256 = b.toNat
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hd : Nat.div (b.toNat + 256 * natOfLeBytes bs) 256 =
        natOfLeBytes bs := by
      show (b.toNat + 256 * natOfLeBytes bs) / 256 = natOfLeBytes bs
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hb,
        Nat.zero_add]
    show UInt8.ofNat (Nat.mod (b.toNat + 256 * natOfLeBytes bs) 256) ::
        leBytesOfNat bs.length
          (Nat.div (b.toNat + 256 * natOfLeBytes bs) 256) = b :: bs
    rw [hm, hd, leBytes_natOfLe bs, uint8_ofNat_toNat]

/-- Four initialized bytes. -/
private theorem initBytes4_inv : ∀ {bs : List AllocByte} {raw : List UInt8},
    initBytes? bs = some raw → bs.length = 4 →
    ∃ (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
      bs = [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3]
  | [a0, a1, a2, a3], _, h, _ => by
    cases a0 with
    | uninit => cases h
    | init x0 p0 =>
      cases a1 with
      | uninit => cases h
      | init x1 p1 =>
        cases a2 with
        | uninit => cases h
        | init x2 p2 =>
          cases a3 with
          | uninit => cases h
          | init x3 p3 => exact ⟨x0, x1, x2, x3, p0, p1, p2, p3, rfl⟩
  | [], _, _, hl => by cases hl
  | [_], _, _, hl => by cases hl
  | [_, _], _, _, hl => by cases hl
  | [_, _, _], _, _, hl => by cases hl
  | _ :: _ :: _ :: _ :: _ :: _, _, _, hl => by cases hl

/-- The `u32` whose little-endian bytes are `x0..x3`. -/
private noncomputable def xBits (x0 x1 x2 x3 : UInt8) : BitVec 128 :=
  BitVec.ofNat 128 (decodeUInt profileV2TargetEndian [x0, x1, x2, x3])

private noncomputable def xVal (x0 x1 x2 x3 : UInt8) : Val :=
  .scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩

private theorem xBits_trunc (x0 x1 x2 x3 : UInt8) :
    truncateBits .i32 (xBits x0 x1 x2 x3) = xBits x0 x1 x2 x3 :=
  truncateBits_i32_of_lt (decodeUInt_little_four_lt x0 x1 x2 x3)

private theorem xBits_toNat (x0 x1 x2 x3 : UInt8) :
    (xBits x0 x1 x2 x3).toNat = natOfLeBytes [x0, x1, x2, x3] :=
  toNat_bvOfNat_128 (Nat.lt_trans (decodeUInt_little_four_lt x0 x1 x2 x3)
    (by decide))

private theorem decU32 (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId) :
    decodeValV2 profileV2TargetEndian u32T
      [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] =
      .ok (some (xVal x0 x1 x2 x3)) := by
  show (match (if truncateBits .i32 (xBits x0 x1 x2 x3) != xBits x0 x1 x2 x3
      then Except.error FaultKind.unsupported
      else Except.ok (Val.scalar
        ⟨.i32, false, truncateBits .i32 (xBits x0 x1 x2 x3)⟩)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  rw [xBits_trunc, bne_self_eq_false]
  rfl

private theorem decW (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId) :
    decodeValV2 profileV2TargetEndian wT
      [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] =
      .ok (some (.tuple [xVal x0 x1 x2 x3])) := by
  have h := decU32 x0 x1 x2 x3 p0 p1 p2 p3
  show (match decodeStructFieldsV2 profileV2TargetEndian
      [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] [0] [u32T] with
    | .error k => Except.error k
    | .ok none => Except.ok none
    | .ok (some vs) => Except.ok (some (Val.tuple vs))) = _
  show (match (match decodeValV2 profileV2TargetEndian u32T
        [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3],
        decodeStructFieldsV2 profileV2TargetEndian
          [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] [] [] with
      | .error k, _ => Except.error k
      | _, .error k => Except.error k
      | .ok none, _ => Except.ok none
      | _, .ok none => Except.ok none
      | .ok (some v), .ok (some vs) => Except.ok (some (v :: vs))) with
    | .error k => Except.error k
    | .ok none => Except.ok none
    | .ok (some vs) => Except.ok (some (Val.tuple vs))) = _
  rw [h]
  rfl

private theorem chkX (x0 x1 x2 x3 : UInt8) :
    checkValV2 (xVal x0 x1 x2 x3) u32T = true := by
  show checkVal (.scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩) u32T = true
  unfold checkVal Val.ty? ScalarVal.wf
  dsimp only
  rw [xBits_trunc, beq_self_eq_true]
  rfl

private theorem encU32 (x0 x1 x2 x3 : UInt8) :
    encodeValV2 profileV2TargetEndian u32T (xVal x0 x1 x2 x3) =
      .ok [.init x0 none, .init x1 none, .init x2 none, .init x3 none] := by
  have hChk : checkVal (xVal x0 x1 x2 x3) u32T = true := chkX x0 x1 x2 x3
  show (if !checkValV2 (xVal x0 x1 x2 x3) u32T then
      Except.error FaultKind.unsupported
    else
      (if !checkVal (xVal x0 x1 x2 x3) u32T then
        Except.error FaultKind.unsupported
      else
        Except.ok ((encodeUInt profileV2TargetEndian 4
          (xBits x0 x1 x2 x3).toNat).map
          (fun b => AllocByte.init b none)))) = _
  rw [chkX, hChk, xBits_toNat]
  show Except.ok ((leBytesOfNat [x0, x1, x2, x3].length
    (natOfLeBytes [x0, x1, x2, x3])).map (fun b => AllocByte.init b none)) = _
  rw [leBytes_natOfLe]
  rfl

private theorem encW (x0 x1 x2 x3 : UInt8) :
    encodeValV2 profileV2TargetEndian wT (.tuple [xVal x0 x1 x2 x3]) =
      .ok [.init x0 none, .init x1 none, .init x2 none, .init x3 none] := by
  have hChk : checkValV2 (.tuple [xVal x0 x1 x2 x3]) wT = true := by
    show (checkValV2 (xVal x0 x1 x2 x3) u32T && true) = true
    rw [chkX]; rfl
  show (if !checkValV2 (.tuple [xVal x0 x1 x2 x3]) wT then
      Except.error FaultKind.unsupported
    else
      (match encodeValV2 profileV2TargetEndian u32T (xVal x0 x1 x2 x3) with
      | .error k => Except.error k
      | .ok bs =>
        match overwriteBytesAt (List.replicate 4 .uninit) 0 bs with
        | none => Except.error FaultKind.unsupported
        | some buf' =>
          encodeStructFieldsV2 profileV2TargetEndian buf' [] [] [])) = _
  rw [hChk, encU32]
  rfl

/-! ## Caller Memory -/

private theorem natNotElem_forall_ne {x : AllocId} :
    ∀ {l : List AllocId}, natNotElem x l = true → ∀ s ∈ l, x ≠ s
  | [], _, _, hs => by cases hs
  | l0 :: ls, hn, s, hs => by
    dsimp only [natNotElem] at hn
    cases hEq : Nat.beq x l0 with
    | true => rw [hEq] at hn; cases hn
    | false =>
      rw [hEq] at hn
      cases hs with
      | head _ => exact fun h => by rw [h, Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_forall_ne hn s hIn

private theorem findAllocation_in_valid_prefix {ext : List Allocation} :
    ∀ (seen : List AllocId) (pref : List Allocation),
      (∀ s ∈ seen, ∀ a ∈ pref, s ≠ a.allocId) →
      allocIdsValid seen pref = true →
      ∀ a ∈ pref, findAllocation a.allocId (pref ++ ext) = some a := by
  intro seen pref hSeen hVal a ha
  induction pref generalizing seen with
  | nil => cases ha
  | cons x xs ih =>
    dsimp only [allocIdsValid] at hVal
    cases h0 : Nat.beq x.allocId 0 with
    | true => rw [h0] at hVal; cases hVal
    | false =>
      rw [h0] at hVal
      cases hN : natNotElem x.allocId seen with
      | false => rw [hN] at hVal; cases hVal
      | true =>
        rw [hN] at hVal
        cases hB : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hB] at hVal; cases hVal
        | true =>
          rw [hB] at hVal
          cases hA : Nat.ble x.alignLog2 29 with
          | false => rw [hA] at hVal; cases hVal
          | true =>
            rw [hA] at hVal
            have hValidNotTail : ∀ y ∈ xs, x.allocId ≠ y.allocId := by
              have hAux : ∀ (sL : List AllocId) (ys : List Allocation),
                  x.allocId ∈ sL → allocIdsValid sL ys = true →
                  ∀ y ∈ ys, x.allocId ≠ y.allocId := by
                intro sL ys hInSL hV y hy hXY
                induction ys generalizing sL with
                | nil => cases hy
                | cons z zs ihZ =>
                  dsimp only [allocIdsValid] at hV
                  cases hz0 : Nat.beq z.allocId 0 with
                  | true => rw [hz0] at hV; cases hV
                  | false =>
                    rw [hz0] at hV
                    cases hzn : natNotElem z.allocId sL with
                    | false => rw [hzn] at hV; cases hV
                    | true =>
                      rw [hzn] at hV
                      cases hy with
                      | head _ =>
                        exact natNotElem_forall_ne hzn x.allocId hInSL hXY.symm
                      | tail _ hInZs =>
                        cases hzb : Nat.blt z.bytes.length isizeMaxBytes with
                        | false => rw [hzb] at hV; cases hV
                        | true =>
                          rw [hzb] at hV
                          cases hza : Nat.ble z.alignLog2 29 with
                          | false => rw [hza] at hV; cases hV
                          | true =>
                            rw [hza] at hV
                            exact ihZ (z.allocId :: sL)
                              (.tail z.allocId hInSL) hV hInZs
              exact hAux (x.allocId :: seen) xs (.head _) hVal
            cases ha with
            | head _ =>
              change (if Nat.beq a.allocId a.allocId then some a
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [Nat.beq_refl]
              rfl
            | tail _ hInXs =>
              have hXNeA : Nat.beq x.allocId a.allocId = false := by
                cases hEq : Nat.beq x.allocId a.allocId with
                | false => rfl
                | true =>
                  exact absurd (Nat.eq_of_beq_eq_true hEq)
                    (hValidNotTail a hInXs)
              change (if Nat.beq x.allocId a.allocId then some x
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [hXNeA]
              exact ih (x.allocId :: seen)
                (fun s hs y hy => by
                  cases hs with
                  | head _ => exact hValidNotTail y hy
                  | tail _ hInS => exact hSeen s hInS y (.tail x hy))
                hVal hInXs

private theorem extractCallerMemory_append_eq {cm : CallerMemory}
    {nid' : Nat} {ext : List Allocation}
    (hCM : validCallerMemory cm = true) :
    extractCallerMemory cm ⟨nid', cm.allocations ++ ext, []⟩ = cm := by
  cases cm with
  | mk allocs =>
    have hFind := findAllocation_in_valid_prefix (ext := ext) [] allocs
      (fun _ hs => by cases hs) hCM
    have hLoop : ∀ xs : List Allocation,
        (∀ a ∈ xs, findAllocation a.allocId (allocs ++ ext) = some a) →
        extractCallerAllocations ⟨nid', allocs ++ ext, []⟩ xs = xs := by
      intro xs hF
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        dsimp only [extractCallerAllocations]
        rw [hF y (.head ys)]
        exact congrArg (y :: ·) (ih (fun a ha => hF a (.tail y ha)))
    dsimp only [extractCallerMemory]
    rw [hLoop allocs hFind]

private theorem natNotElem_false_of_mem {x : AllocId} :
    ∀ {l : List AllocId}, x ∈ l → natNotElem x l = false
  | [], h => by cases h
  | l0 :: ls, h => by
    dsimp only [natNotElem]
    cases hEq : Nat.beq x l0 with
    | true => rfl
    | false =>
      cases h with
      | head _ => rw [Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_false_of_mem hIn

private theorem natNotElem_true_of_forall {x : AllocId} :
    ∀ {l : List AllocId}, (∀ s ∈ l, s < x) → natNotElem x l = true
  | [], _ => rfl
  | l0 :: ls, h => by
    dsimp only [natNotElem]
    have hNe : Nat.beq x l0 = false := by
      cases hEq : Nat.beq x l0 with
      | false => rfl
      | true =>
        have h1 := Nat.eq_of_beq_eq_true hEq
        exact absurd (h1 ▸ h l0 (.head ls)) (Nat.lt_irrefl _)
    rw [hNe]
    exact natNotElem_true_of_forall (fun s hs => h s (.tail l0 hs))

private theorem mem_allocIdsOf {s : AllocId} :
    ∀ {l : List Allocation}, s ∈ allocIdsOf l → ∃ a ∈ l, a.allocId = s
  | [], h => by cases h
  | a :: rest, h => by
    cases h with
    | head _ => exact ⟨a, .head rest, rfl⟩
    | tail _ hIn =>
      let ⟨b, hb, hEq⟩ := mem_allocIdsOf hIn
      exact ⟨b, .tail a hb, hEq⟩

private theorem allocId_mem_allocIdsOf {a : Allocation} :
    ∀ {l : List Allocation}, a ∈ l → a.allocId ∈ allocIdsOf l
  | [], h => by cases h
  | _ :: _, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hIn => exact .tail _ (allocId_mem_allocIdsOf hIn)

private theorem calleeLive_append (cIds fIds : List AllocId) :
    ∀ l1 l2 : List Allocation,
      calleeLiveAllocations cIds fIds (l1 ++ l2) =
        calleeLiveAllocations cIds fIds l1 ++
          calleeLiveAllocations cIds fIds l2
  | [], _ => rfl
  | a :: rest, l2 => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds (rest ++ l2)
      else calleeLiveAllocations cIds fIds (rest ++ l2)) =
      (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds rest
      else calleeLiveAllocations cIds fIds rest) ++
        calleeLiveAllocations cIds fIds l2
    cases (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
        natNotElem a.allocId fIds) with
    | true =>
      exact congrArg (a :: ·) (calleeLive_append cIds fIds rest l2)
    | false =>
      exact calleeLive_append cIds fIds rest l2

private theorem calleeLive_caller (fIds : List AllocId)
    (cm : List Allocation) :
    ∀ l : List Allocation, (∀ a ∈ l, a ∈ cm) →
      calleeLiveAllocations (allocIdsOf cm) fIds l = []
  | [], _ => rfl
  | a :: rest, h => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId (allocIdsOf cm) &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations (allocIdsOf cm) fIds rest
      else calleeLiveAllocations (allocIdsOf cm) fIds rest) = []
    rw [natNotElem_false_of_mem (allocId_mem_allocIdsOf (h a (.head rest)))]
    rw [Bool.and_false, Bool.false_and]
    exact calleeLive_caller fIds cm rest (fun b hb => h b (.tail a hb))

/-- A body that allocates nothing returns exactly the caller's memory. -/
private theorem returnMem_entry {cm : CallerMemory} (locals : List LocalSlot)
    (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals = cm := by
  unfold extractReturnMemoryV2
  have hE : extractCallerMemory cm (entryMemoryWithCaller cm) = cm := by
    have h := extractCallerMemory_append_eq (cm := cm)
      (nid' := (entryMemoryWithCaller cm).nextAllocId) (ext := []) hCM
    rw [List.append_nil] at h
    exact h
  have hC : calleeLiveAllocations (allocIdsOf cm.allocations)
      (frameLocalAllocIds locals) (entryMemoryWithCaller cm).allocations = [] :=
    calleeLive_caller _ cm.allocations cm.allocations (fun _ h => h)
  rw [hE, hC, List.append_nil]

/-- On return from memory `cm ++ ext`, the caller-visible memory is `cm`
followed by the live callee allocations in `ext`. -/
private theorem extractReturnMemoryV2_append {cm : CallerMemory}
    {nid' : Nat} {ext : List Allocation} {locals : List LocalSlot}
    (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm ⟨nid', cm.allocations ++ ext, []⟩ locals =
      ⟨cm.allocations ++ calleeLiveAllocations (allocIdsOf cm.allocations)
        (frameLocalAllocIds locals) ext⟩ := by
  unfold extractReturnMemoryV2
  rw [extractCallerMemory_append_eq hCM]
  rw [calleeLive_append, calleeLive_caller _ cm.allocations cm.allocations
    (fun _ h => h)]
  rfl

private theorem maxAllocId_ge (a : Allocation) :
    ∀ allocs : List Allocation,
      a ∈ allocs → a.allocId ≤ maxAllocId allocs
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | head _ =>
      dsimp only [maxAllocId]
      exact Nat.le_max_left _ _
    | tail _ hIn =>
      dsimp only [maxAllocId]
      exact Nat.le_trans (maxAllocId_ge a xs hIn) (Nat.le_max_right _ _)

private theorem mem_lt_entryNextAllocId (cm : CallerMemory) :
    ∀ a ∈ cm.allocations,
      a.allocId < (entryMemoryWithCaller cm).nextAllocId := by
  intro a ha
  have h1 : a.allocId < maxAllocId cm.allocations + 1 :=
    Nat.lt_succ_of_le (maxAllocId_ge a cm.allocations ha)
  have h2 : maxAllocId cm.allocations + 1 ≤
      (entryMemoryWithCaller cm).nextAllocId := by
    dsimp only [entryMemoryWithCaller, maxAllocAndProvId]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  exact Nat.lt_of_lt_of_le h1 h2

private theorem findAllocation_append_of_lt {id : AllocId}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < id) :
    findAllocation id (pref ++ ext) = findAllocation id ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId id then some x
        else findAllocation id (xs ++ ext)) =
      findAllocation id ext
    have hNe : Nat.beq x.allocId id = false := by
      cases hEq : Nat.beq x.allocId id with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq)
          (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact ih (fun a ha => hLt a (.tail x ha))

private theorem replaceAllocation_append_of_lt {a' : Allocation}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < a'.allocId) :
    replaceAllocation a' (pref ++ ext) =
      pref ++ replaceAllocation a' ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId a'.allocId then a' :: (xs ++ ext)
        else x :: replaceAllocation a' (xs ++ ext)) =
      x :: (xs ++ replaceAllocation a' ext)
    have hNe : Nat.beq x.allocId a'.allocId = false := by
      cases hEq : Nat.beq x.allocId a'.allocId with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq)
          (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact congrArg (x :: ·) (ih (fun a ha => hLt a (.tail x ha)))

private theorem findAllocation_mem' {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a ∈ allocs
  | [], _, h => by cases h
  | x :: xs, a, h => by
    change (if Nat.beq x.allocId aid then some x else findAllocation aid xs) =
      some a at h
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at h; cases h; exact .head _
    | false => rw [hEq] at h; exact .tail _ (findAllocation_mem' h)

private theorem findAllocation_id {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a.allocId = aid
  | [], _, h => by cases h
  | x :: xs, a, h => by
    change (if Nat.beq x.allocId aid then some x else findAllocation aid xs) =
      some a at h
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h; cases h
      exact Nat.eq_of_beq_eq_true hEq
    | false =>
      rw [hEq] at h
      exact findAllocation_id h

private theorem allocIdsValid_bytes_lt' :
    ∀ (seen : List AllocId) (allocs : List Allocation),
      allocIdsValid seen allocs = true →
      ∀ a, a ∈ allocs → a.bytes.length < isizeMaxBytes
  | _, [], _, _, ha => by cases ha
  | seen, x :: xs, hValid, a, ha => by
    unfold allocIdsValid at hValid
    cases hNz : !Nat.beq x.allocId 0 with
    | false => rw [hNz] at hValid; cases hValid
    | true =>
      rw [hNz] at hValid
      cases hNotElem : natNotElem x.allocId seen with
      | false => rw [hNotElem] at hValid; cases hValid
      | true =>
        rw [hNotElem] at hValid
        cases hLen : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hLen] at hValid; cases hValid
        | true =>
          rw [hLen] at hValid
          cases hAl : Nat.ble x.alignLog2 29 with
          | false => rw [hAl] at hValid; cases hValid
          | true =>
            rw [hAl] at hValid
            cases ha with
            | head _ => exact Nat.le_of_ble_eq_true hLen
            | tail _ hIn =>
              exact allocIdsValid_bytes_lt' (x.allocId :: seen) xs hValid a hIn

/-- An offset inside an entry allocation stays below `2^64`. -/
private theorem entry_offset_blt_pow64 {cm : CallerMemory} {aid : AllocId}
    {a : Allocation} {n : Nat} (hValid : validCallerMemory cm = true)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLe : n ≤ a.bytes.length) : Nat.blt n (Nat.pow 2 64) = true := by
  have hLt : a.bytes.length < isizeMaxBytes :=
    allocIdsValid_bytes_lt' [] cm.allocations hValid a (findAllocation_mem' hFind)
  exact Nat.blt_eq.mpr (Nat.lt_trans (Nat.lt_of_le_of_lt hLe hLt) (by decide))

/-! ## Execution Chains -/

private inductive ChainStepV2 (p : Program) :
    State → StepResult State TerminalOut → Prop where
  | base {s : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = r) : ChainStepV2 p s r
  | step {s s' : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = .step s')
      (rest : ChainStepV2 p s' r) : ChainStepV2 p s r

private theorem local_validChoiceV2_zero (p : Program) (s : State) :
    ValidChoiceV2 p s 0 := by
  unfold ValidChoiceV2
  cases isFmtWriteStrStepV2 p s with
  | true => exact Or.inl rfl
  | false =>
    cases isFnPtrChoiceStepV2 p s with
    | true => exact Or.inl rfl
    | false => rfl

private theorem local_evalStepV2Choice_eq_of_ne_unsup {p : Program} {s : State}
    (c : Choice) (hNe : evalStepV2 p s ≠ .fault .unsupported) :
    evalStepV2Choice p c s = evalStepV2 p s := by
  unfold evalStepV2Choice
  cases hEv : evalStepV2 p s with
  | step _ => rfl
  | done _ => rfl
  | fault k =>
    cases k with
    | undefined => rfl
    | unsupported => exact False.elim (hNe hEv)

private theorem reachesV2_chainStepV2 {p : Program} {s₀ s : State}
    {out : TerminalOut}
    (hChain : ChainStepV2 p s₀ (.done out)) (hReach : ReachesV2 p s₀ s) :
    ChainStepV2 p s (.done out) := by
  induction hReach with
  | refl => exact hChain
  | @tail sMid _ _ hStep ih =>
    let ⟨c, _, hEval⟩ := hStep
    cases ih with
    | base hEnd =>
      have hNe : evalStepV2 p sMid ≠ .fault .unsupported := by rw [hEnd]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hEnd] at hEval
      cases hEval
    | step hNext rest =>
      have hNe : evalStepV2 p sMid ≠ .fault .unsupported := by rw [hNext]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hNext] at hEval
      injection hEval with hEq
      subst hEq
      exact rest

private theorem chainStepV2_reachesResultV2_aux {p : Program} {s : State}
    {r : StepResult State TerminalOut}
    (hChain : ChainStepV2 p s r) :
    ∀ {out : TerminalOut}, r = .done out →
    ∃ sEnd, ReachesV2 p s sEnd ∧ StepV2 p sEnd (.done out) := by
  induction hChain with
  | @base sEnd _ h =>
    intro out hEq; subst hEq
    have hNe : evalStepV2 p sEnd ≠ .fault .unsupported := by rw [h]; intro hx; cases hx
    exact ⟨sEnd, .refl sEnd, ⟨0, local_validChoiceV2_zero p sEnd, by
      rw [local_evalStepV2Choice_eq_of_ne_unsup 0 hNe, h]⟩⟩
  | @step s s' _ h _ ih =>
    intro out hEq
    have hNe : evalStepV2 p s ≠ .fault .unsupported := by rw [h]; intro hx; cases hx
    let ⟨sEnd, hRest, hEnd⟩ := ih hEq
    exact ⟨sEnd, ReachesV2.head ⟨0, local_validChoiceV2_zero p s, by
      rw [local_evalStepV2Choice_eq_of_ne_unsup 0 hNe, h]⟩ hRest, hEnd⟩

private theorem chainStepV2_reachesResultV2 {p : Program} {s : State}
    {out : TerminalOut}
    (hChain : ChainStepV2 p s (.done out)) :
    ∃ sEnd, ReachesV2 p s sEnd ∧ StepV2 p sEnd (.done out) :=
  chainStepV2_reachesResultV2_aux hChain rfl

private theorem spec_and_behaviorV2_of_chainStep {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 p q = .ok s₀)
    (hChain : ChainStepV2 p s₀ (.done out)) :
    WellFormedV2 p q ∧ BehaviorV2 p q out := by
  refine ⟨⟨⟨s₀, hInit, fun s _ => ⟨0, local_validChoiceV2_zero p s⟩⟩, ?_⟩, ?_⟩
  · intro k hFault
    unfold ReachesResultV2 at hFault
    rw [hInit] at hFault
    let ⟨s, hReach, c, _, hEval⟩ := hFault
    cases reachesV2_chainStepV2 hChain hReach with
    | base hDone =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by rw [hDone]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hDone] at hEval; cases hEval
    | step hStep _ =>
      have hNe : evalStepV2 p s ≠ .fault .unsupported := by rw [hStep]; intro h; cases h
      rw [local_evalStepV2Choice_eq_of_ne_unsup c hNe, hStep] at hEval; cases hEval
  · unfold BehaviorV2 ReachesResultV2
    rw [hInit]
    exact chainStepV2_reachesResultV2 hChain

private inductive ChainTo (p : Program) : State → State → Prop where
  | refl (s : State) : ChainTo p s s
  | step {s s' s'' : State}
      (h : evalStepV2 p s = .step s')
      (rest : ChainTo p s' s'') : ChainTo p s s''

private theorem chainTo_chainStepV2 {p : Program} {s1 s2 : State}
    {r : StepResult State TerminalOut}
    (h1 : ChainTo p s1 s2) (h2 : ChainStepV2 p s2 r) :
    ChainStepV2 p s1 r := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact .step h (ih h2)

private theorem chainTo_trans {p : Program} {s1 s2 s3 : State}
    (h1 : ChainTo p s1 s2) (h2 : ChainTo p s2 s3) : ChainTo p s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact .step h (ih h2)

/-! ## Small-Step Helpers -/

private theorem getElem_statements_length_none {α : Type} :
    ∀ xs : List α, Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: rest => getElem_statements_length_none rest

/-- A statement step of the active frame, with any caller frames below it. -/
private theorem step_stmt {p : Program} {frame frame' : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {mem mem' : MemoryState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = some stmt)
    (hE : evalStatementV2 body frame mem cm stmt = .step ⟨[frame'], cm, mem'⟩) :
    evalStepV2 p ⟨frame :: callers, cm, mem⟩ =
      .step ⟨frame' :: callers, cm, mem'⟩ := by
  unfold evalStepV2; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hSt]; dsimp only; rw [hE]
  cases callers <;> rfl

private theorem stmt_assign {body : Body} {frame : FrameState}
    {mem mem1 : MemoryState} {cm : CallerMemory} {dst : LocalId} {rv : Rvalue}
    {dstTy : MirTy} {val : Val} {locals1 locals2 : List LocalSlot}
    (hTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some dstTy)
    (hRv : evalRvalueV2 body.locals frame.locals mem dstTy rv body.vtables =
      .ok (val, locals1, mem1))
    (hW : writePlaceDestV2 locals1 mem1 (.local dst) dstTy val =
      .ok (locals2, mem1))
    (hHaz : checkAssignCopyHazardV2 body.locals frame.locals mem (.local dst)
      dstTy rv = .ok () := by rfl) :
    evalStatementV2 body frame mem cm (.assign ⟨dst, []⟩ rv) =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem1⟩ := by
  unfold evalStatementV2; dsimp only; rw [hTy]; dsimp only
  rw [resolvePlaceDestV2_local_ok]; dsimp only; rw [hRv]; dsimp only; rw [hW]
  dsimp only; rw [hHaz]

/-- The active frame reaches a non-call terminator. -/
private theorem step_term {p : Program} {frame : FrameState} {cm : CallerMemory}
    {mem : MemoryState} {body : Body} {bb : BasicBlock}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hNC : (match bb.terminator with
      | .call _ _ _ _ _ | .callNe _ _ _ _ _ | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
      | .callIndirect _ _ _ _ _ _ => false
      | _ => true) = true) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      evalTerminatorV2 body bb frame mem cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem_statements_length_none]
  simp only [Nat.beq_refl]
  cases hT : bb.terminator <;> rw [hT] at hNC <;>
    first | rfl | (simp at hNC)

/-- The active frame reaches a `call` terminator. -/
private theorem step_call {p : Program} {frame : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {mem : MemoryState}
    {body : Body} {bb : BasicBlock} {callee : DefId} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {uw : UnwindAction}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .call callee args dst target uw) :
    evalStepV2 p ⟨frame :: callers, cm, mem⟩ =
      evalCallV2 p body frame callers mem cm callee args dst target uw := by
  unfold evalStepV2; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem_statements_length_none]
  simp only [Nat.beq_refl]
  rw [hTerm]; rfl

/-- A callee frame reaches its `return` terminator. -/
private theorem step_ret_caller {p : Program} {frame caller : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {mem : MemoryState}
    {body : Body} {bb : BasicBlock}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .return_) :
    evalStepV2 p ⟨frame :: caller :: rest, cm, mem⟩ =
      evalReturnToCallerV2 p body bb frame caller rest mem cm := by
  unfold evalStepV2; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem_statements_length_none]
  simp only [Nat.beq_refl]
  rw [hTerm]; rfl

private theorem evalStepV2_return_imm {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body} {bb : BasicBlock}
    {retTy : MirTy} {retVal : Val}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .return_)
    (hNoClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hRefs : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoRodata : hasEscapingRodataPtr cm mem retTy retVal = false := by rfl)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .done (.returned
        ⟨retVal, extractReturnMemoryV2 cm mem frame.locals⟩) := by
  rw [step_term hB hBB hEnd (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ib_false bb.cleanup hNoClean]
  rw [hRetTy, hRetSlot]; dsimp only
  rw [ib_false _ hNoRodata]
  rw [ib_false _ (by
    rw [hNoDyn]
    change (!refsStayInCallerMem cm retTy retVal ||
        !refsValidInMem mem retTy retVal ||
        !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal)) = false
    rw [hStay, hRefs, hDisj]; rfl)]

/-! ## Entry Arguments -/

private theorem checkValV2_ref_ptr_inv {pt : MirTy}
    (hNonSlice : ∀ elem, pt ≠ .slice elem) {v : Val}
    (h : checkValV2 v (.ref .shared pt) = true)
    (hNonStr : pt ≠ .str := by intro h; cases h)
    (hNonDyn : ∀ tid, pt ≠ .dynTrait tid := by intro _ h; cases h) :
    ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  cases pt with
  | slice elem => exact absurd rfl (hNonSlice elem)
  | str => exact absurd rfl hNonStr
  | dynTrait tid => exact absurd rfl (hNonDyn tid)
  | _ =>
    cases v with
    | ptr p =>
      cases p with
      | mk aid off pw =>
        unfold checkValV2 at h
        try dsimp only at h
        cases hW : IntWidth.beq pw .isize with
        | false =>
          rw [hW, Bool.and_false] at h
          cases h
        | true =>
          have hEqW : pw = .isize := by cases pw <;> first | rfl | cases hW
          exact ⟨⟨aid, off, pw⟩, rfl, hEqW⟩
    | bool _ | scalar _ | unit | char _ | ordering _ | tuple _ | enumVal _ _
    | vec _ _ _ | range _ _ | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _
    | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | optionVal o => cases o <;> cases h
    | boxPtr _ o => cases o <;> cases h

/-- The single `&pt` entry argument and its validity. -/
private theorem entry_ref_inv {body : Body} {q : Query} {pt : MirTy}
    (hNonSlice : ∀ elem, pt ≠ .slice elem)
    (hParams : (body.locals.drop 1).take body.argumentCount = [.ref .shared pt])
    (hValid : ValidEntryArgsV2 body q)
    (hNonStr : pt ≠ .str := by intro h; cases h)
    (hPtNoDyn : tyHasDynV2 pt = false := by rfl) :
    ∃ pv : PtrVal, q.args = [.ptr pv] ∧ pv.width = .isize ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared pt (.ptr pv) =
        .ok () := by
  rcases hValid with ⟨_, hArgs, hRefs, _, _⟩
  have hArgs' : checkArgsMatchV2 q.args [.ref .shared pt] = true := by
    rw [← hParams]; exact hArgs
  have hRefs' : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [.ref .shared pt] q.args = true := by
    rw [← hParams]; exact hRefs
  have hNonDyn : ∀ tid, pt ≠ .dynTrait tid := by
    intro tid hEq; subst hEq; cases hPtNoDyn
  cases hQ : q.args with
  | nil => rw [hQ] at hArgs'; cases hArgs'
  | cons a rest =>
    rw [hQ] at hArgs' hRefs'
    cases rest with
    | cons b rest' =>
      have h0 : (checkValV2 a (.ref .shared pt) &&
          checkArgsMatchV2 (b :: rest') []) = true := hArgs'
      have h1 : checkArgsMatchV2 (b :: rest') [] = false := rfl
      rw [h1, Bool.and_false] at h0
      cases h0
    | nil =>
      have h0 : (checkValV2 a (.ref .shared pt) && checkArgsMatchV2 [] []) =
          true := hArgs'
      have h1 : checkArgsMatchV2 [] [] = true := rfl
      rw [h1, Bool.and_true] at h0
      let ⟨pv, hv, hW⟩ := checkValV2_ref_ptr_inv hNonSlice h0 hNonStr hNonDyn
      subst hv
      unfold refsValidInMemList refsValidInMem at hRefs'
      cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) .shared pt
          (.ptr pv) with
      | error _ => rw [hR] at hRefs'; cases hRefs'
      | ok u => cases u; exact ⟨pv, rfl, hW, hR⟩

/-! ## Decoding Inversions -/

private theorem dv2_struct (e : TargetEndian) (l : StructLayout)
    (fs : List MirTy) (bs : List AllocByte) :
    decodeValV2 e (.struct_ l fs) bs =
      (match layoutOfTyV2 (.struct_ l fs) with
       | none => .error .unsupported
       | some lay =>
         if !Nat.beq bs.length lay.size then
           .error .unsupported
         else
           match decodeStructFieldsV2 e bs l.fieldOffsets fs with
           | .error k => .error k
           | .ok none => .ok none
           | .ok (some vs) => .ok (some (.tuple vs))) := rfl

private theorem dsf_cons (e : TargetEndian) (bs : List AllocByte) (off : Nat)
    (offs : List Nat) (ty : MirTy) (tys : List MirTy) :
    decodeStructFieldsV2 e bs (off :: offs) (ty :: tys) =
      (match layoutOfTyV2 ty with
       | none => .error .unsupported
       | some fl =>
         match decodeValV2 e ty ((bs.drop off).take fl.size),
             decodeStructFieldsV2 e bs offs tys with
         | .error k, _ => .error k
         | _, .error k => .error k
         | .ok none, _ => .ok none
         | _, .ok none => .ok none
         | .ok (some v), .ok (some vs) => .ok (some (v :: vs))) := rfl

private theorem dv2_struct_inv {e : TargetEndian} {l : StructLayout}
    {fs : List MirTy} {bs : List AllocByte} {w : Val}
    (h : decodeValV2 e (.struct_ l fs) bs = .ok (some w)) :
    ∃ vs, w = .tuple vs ∧
      decodeStructFieldsV2 e bs l.fieldOffsets fs = .ok (some vs) := by
  rw [dv2_struct] at h
  cases hL : layoutOfTyV2 (.struct_ l fs) with
  | none => rw [hL] at h; cases h
  | some lay =>
    rw [hL] at h
    try dsimp only at h
    cases hN : !Nat.beq bs.length lay.size with
    | true => rw [hN] at h; cases h
    | false =>
      rw [hN] at h
      rw [ib_false false rfl] at h
      cases hD : decodeStructFieldsV2 e bs l.fieldOffsets fs with
      | error k => rw [hD] at h; cases h
      | ok o =>
        cases o with
        | none => rw [hD] at h; cases h
        | some vs =>
          rw [hD] at h
          injection h with h
          injection h with h
          exact ⟨vs, h.symm, rfl⟩

private theorem dsf_cons_inv {e : TargetEndian} {bs : List AllocByte}
    {off : Nat} {offs : List Nat} {ty : MirTy} {tys : List MirTy}
    {fl : LayoutData} {r : List Val}
    (hL : layoutOfTyV2 ty = some fl)
    (h : decodeStructFieldsV2 e bs (off :: offs) (ty :: tys) = .ok (some r)) :
    ∃ v vs, r = v :: vs ∧
      decodeValV2 e ty ((bs.drop off).take fl.size) = .ok (some v) ∧
      decodeStructFieldsV2 e bs offs tys = .ok (some vs) := by
  rw [dsf_cons, hL] at h
  try dsimp only at h
  cases h1 : decodeValV2 e ty ((bs.drop off).take fl.size) with
  | error k => rw [h1] at h; cases h
  | ok o1 =>
    cases h2 : decodeStructFieldsV2 e bs offs tys with
    | error k => rw [h1, h2] at h; cases o1 <;> cases h
    | ok o2 =>
      rw [h1, h2] at h
      cases o1 with
      | none => cases h
      | some v =>
        cases o2 with
        | none => cases h
        | some vs =>
          injection h with h
          injection h with h
          exact ⟨v, vs, h.symm, rfl, rfl⟩

/-- A decoded `u32` comes from four initialized bytes. -/
private theorem decU32_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian u32T bs = .ok (some v)) :
    ∃ (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
      bs = [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] := by
  have h' : decodeVal profileV2TargetEndian u32T bs = .ok (some v) := h
  have hL : layoutOfTy u32T = some ⟨4, 2⟩ := rfl
  unfold decodeVal at h'
  try dsimp only at h'
  rw [hL] at h'
  try dsimp only at h'
  cases hN : Nat.beq bs.length 4 with
  | false => rw [hN] at h'; cases h'
  | true =>
    rw [hN, ib_false (!true) rfl, ib_false (Nat.beq 4 0) rfl] at h'
    cases hI : initBytes? bs with
    | none => rw [hI] at h'; cases h'
    | some raw => exact initBytes4_inv hI (Nat.eq_of_beq_eq_true hN)

/-- A decoded `W` comes from four initialized bytes. -/
private theorem decW_inv {bs : List AllocByte} {w : Val}
    (h : decodeValV2 profileV2TargetEndian wT bs = .ok (some w)) :
    ∃ (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
      (bs.drop 0).take 4 =
        [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] := by
  let ⟨_, _, hF⟩ := dv2_struct_inv h
  let ⟨_, _, _, hV, _⟩ := dsf_cons_inv (fl := ⟨4, 2⟩) rfl hF
  exact decU32_inv hV

/-! ## Reference Inversions -/

private theorem chk_parts {a : Allocation} {off size al : Nat}
    (h : (!a.live || !isInBounds a off size || !isAligned a off al) = false) :
    a.live = true ∧ isInBounds a off size = true ∧ isAligned a off al = true := by
  cases hL : a.live <;> cases hI : isInBounds a off size <;>
    cases hA : isAligned a off al <;> rw [hL, hI, hA] at h <;>
    first | exact ⟨rfl, rfl, rfl⟩ | cases h

/-- A valid shared reference to a `W`: the pointee window holds four
initialized bytes. -/
private theorem refValid_w_inv {m : MemoryState} {pv : PtrVal}
    (hRef : refValidInMem m .shared wT (.ptr pv) = .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (x0 x1 x2 x3 : UInt8)
      (p0 p1 p2 p3 : Option AllocId),
      pv.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      (!a.live || !isInBounds a pv.offsetBytes.toNat 4 ||
        !isAligned a pv.offsetBytes.toNat 2) = false ∧
      (a.bytes.drop pv.offsetBytes.toNat).take 4 =
        [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] := by
  unfold refValidInMem at hRef
  try dsimp only at hRef
  rw [ib_false _ (by decide)] at hRef
  rw [lay_w] at hRef
  try dsimp only at hRef
  cases hAid : pv.allocId with
  | none =>
    rw [hAid] at hRef
    try dsimp only at hRef
    rw [ib_true _ (by rw [show Nat.blt 0 4 = true from rfl, Bool.or_true])] at hRef
    cases hRef
  | some aid =>
    rw [hAid] at hRef
    try dsimp only at hRef
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef
      try dsimp only at hRef
      cases hChk : (!a.live || !isInBounds a pv.offsetBytes.toNat 4 ||
          !isAligned a pv.offsetBytes.toNat 2) with
      | true => rw [hChk] at hRef; cases hRef
      | false =>
        rw [hChk, ib_false false rfl] at hRef
        rw [ib_false (Mutability.beq .shared .mut && Nat.blt 0 4 &&
          !Mutability.beq a.mutability .mut) rfl] at hRef
        try dsimp only at hRef
        cases hDec : decodeValV2 profileV2TargetEndian wT
            ((a.bytes.drop pv.offsetBytes.toNat).take 4) with
        | error k => rw [hDec] at hRef; cases hRef
        | ok o =>
          cases o with
          | none => rw [hDec] at hRef; cases hRef
          | some w =>
            let ⟨x0, x1, x2, x3, p0, p1, p2, p3, hW⟩ := decW_inv hDec
            refine ⟨aid, a, x0, x1, x2, x3, p0, p1, p2, p3, rfl, hFind, hChk, ?_⟩
            rw [← hW]
            show _ = ((a.bytes.drop pv.offsetBytes.toNat).take 4).take 4
            rw [tk_tk _ 4 4 (Nat.le_refl 4)]

/-! ## Body 0: `<W as Clone>::clone` -/

private theorem rv_copy_deref_proj {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {ptrLid : LocalId}
    {pt leafTy : MirTy} {projs : List ProjectionElem} {pv : PtrVal}
    {aid : AllocId} {a : Allocation} {ptLay leafLay : LayoutData}
    {subOff : Nat} {resVal : Val}
    (hNe : projs.isEmpty = false)
    (hRes : resolveIndexProjsV2 bodyLocals locals mem projs = .ok projs)
    (hPtrTy : Trusted.MirSemantics.getElem? bodyLocals ptrLid =
      some (.ref .shared pt))
    (hUnsized : isUnsizedTy pt = false)
    (hPtLay : layoutOfTyV2 pt = some ptLay)
    (hSlot : Trusted.MirSemantics.getElem? locals ptrLid =
      some (.immediate (some (.ptr pv))))
    (hProj : projectMemoryLayoutV2 pt projs = .ok (leafTy, subOff))
    (hLeafLay : layoutOfTyV2 leafTy = some leafLay)
    (hLeafBeq : leafTy.beq leafTy = true)
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hChk : (!isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
      (true && (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
      (!true && Nat.blt 0 leafLay.size && !a.live) ||
      !Nat.blt (pv.offsetBytes.toNat + subOff) (Nat.pow 2 64)) = false)
    (hLoad : loadIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ =
      .ok (some resVal))
    (hNoUnder : underAlignedPlaceAlignV2 (.rawPtr .shared pt)
      (.deref :: projs) = none := by rfl) :
    evalRvalueV2 bodyLocals locals mem leafTy
      (.use (.copy ⟨ptrLid, .deref :: projs⟩)) = .ok (resVal, locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2; dsimp only
  rw [hPtrTy, hSlot]; dsimp only
  rw [ib_false false rfl, ib_true (!projs.isEmpty) (by rw [hNe]; rfl), hRes]
  try dsimp only
  unfold readDerefProjectedV2
  rw [ib_false _ hUnsized, hPtLay]; dsimp only
  rw [hProj]; dsimp only
  rw [hLeafLay]; dsimp only
  rw [hAid]; dsimp only
  rw [hFind]; dsimp only
  rw [ib_false _ hChk]
  unfold loadPlaceLeafAtV2; rw [hNoUnder]; dsimp only
  rw [hLoad]; dsimp only
  rw [ib_false (!leafTy.beq leafTy) (by rw [hLeafBeq]; rfl)]

private theorem rv_agg (x0 x1 x2 x3 : UInt8) (pv : PtrVal) (mem : MemoryState) :
    evalRvalueV2 Captured.body_0.locals
      [.immediate none, .immediate (some (.ptr pv)),
        .immediate (some (xVal x0 x1 x2 x3))]
      mem wT (.aggregateStruct wT [.move ⟨2, []⟩]) =
      .ok (.tuple [xVal x0 x1 x2 x3],
        [.immediate none, .immediate (some (.ptr pv)), .immediate none], mem) := by
  have hL : checkValV2List [xVal x0 x1 x2 x3] [u32T] = true := by
    show (checkValV2 (xVal x0 x1 x2 x3) u32T && true) = true
    rw [chkX]; rfl
  show (if !typedArgsMatchV2 [(u32T, xVal x0 x1 x2 x3)] [u32T] ||
      !checkValV2List [xVal x0 x1 x2 x3] [u32T] then
      Except.error FaultKind.unsupported
    else Except.ok (Val.tuple [xVal x0 x1 x2 x3],
      [LocalSlot.immediate none, .immediate (some (.ptr pv)), .immediate none],
      mem)) = _
  rw [hL]; rfl

private theorem chkW (x0 x1 x2 x3 : UInt8) :
    checkValV2 (.tuple [xVal x0 x1 x2 x3]) wT = true := by
  show (checkValV2 (xVal x0 x1 x2 x3) u32T && true) = true
  rw [chkX]; rfl

/-- `<W as Clone>::clone` runs from its first statement to its `return`, on
top of any caller frames. -/
private theorem body0_run (k : Nat) {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {pv : PtrVal} {aid : AllocId}
    {a : Allocation} {rd : Option Place} {rt : Option BasicBlockId}
    {x0 x1 x2 x3 : UInt8} {p0 p1 p2 p3 : Option AllocId}
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hChk : (!a.live || !isInBounds a pv.offsetBytes.toNat 4 ||
      !isAligned a pv.offsetBytes.toNat 2) = false)
    (hBlt : Nat.blt (pv.offsetBytes.toNat + 0) (Nat.pow 2 64) = true)
    (hWin : (a.bytes.drop pv.offsetBytes.toNat).take 4 =
      [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3]) :
    ChainTo (entryProgForBody Captured.program k)
      ⟨⟨0, 0, 0, [.immediate none, .immediate (some (.ptr pv)), .dead],
        none, rd, rt⟩ :: callers, cm, m⟩
      ⟨⟨0, 0, 4, [.immediate (some (.tuple [xVal x0 x1 x2 x3])),
        .immediate (some (.ptr pv)), .dead], none, rd, rt⟩ :: callers, cm, m⟩ := by
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  have hLoad : loadIndirectV2 m u32T ⟨aid, pv.offsetBytes.toNat + 0⟩ =
      .ok (some (xVal x0 x1 x2 x3)) := by
    unfold loadIndirectV2
    rw [lay_u32]; dsimp only
    rw [readBytes_ok_of_alloc hFind hLive hIn hAl]; dsimp only
    rw [Nat.add_zero, hWin, decU32]
  have s1 : evalStepV2 (entryProgForBody Captured.program k)
      ⟨⟨0, 0, 0, [.immediate none, .immediate (some (.ptr pv)), .dead],
        none, rd, rt⟩ :: callers, cm, m⟩ =
      .step ⟨⟨0, 0, 1, [.immediate none, .immediate (some (.ptr pv)),
        .immediate none], none, rd, rt⟩ :: callers, cm, m⟩ :=
    step_stmt rfl rfl rfl rfl
  have s2 : evalStepV2 (entryProgForBody Captured.program k)
      ⟨⟨0, 0, 1, [.immediate none, .immediate (some (.ptr pv)),
        .immediate none], none, rd, rt⟩ :: callers, cm, m⟩ =
      .step ⟨⟨0, 0, 2, [.immediate none, .immediate (some (.ptr pv)),
        .immediate (some (xVal x0 x1 x2 x3))], none, rd, rt⟩ :: callers,
        cm, m⟩ :=
    step_stmt rfl rfl rfl
      (stmt_assign rfl
        (rv_copy_deref_proj (pt := wT) (ptLay := ⟨4, 2⟩) (leafLay := ⟨4, 2⟩)
          (subOff := 0) rfl rfl rfl rfl lay_w rfl rfl lay_u32 rfl hAid hFind
          (by rw [hBlt, hLive, hIn, hAl]; rfl) hLoad)
        (writePlaceDestV2_immediate_ok (chkX x0 x1 x2 x3) rfl rfl))
  have s3 : evalStepV2 (entryProgForBody Captured.program k)
      ⟨⟨0, 0, 2, [.immediate none, .immediate (some (.ptr pv)),
        .immediate (some (xVal x0 x1 x2 x3))], none, rd, rt⟩ :: callers,
        cm, m⟩ =
      .step ⟨⟨0, 0, 3, [.immediate (some (.tuple [xVal x0 x1 x2 x3])),
        .immediate (some (.ptr pv)), .immediate none], none, rd, rt⟩ ::
        callers, cm, m⟩ :=
    step_stmt rfl rfl rfl
      (stmt_assign rfl (rv_agg x0 x1 x2 x3 pv m)
        (writePlaceDestV2_immediate_ok (chkW x0 x1 x2 x3) rfl rfl))
  have s4 : evalStepV2 (entryProgForBody Captured.program k)
      ⟨⟨0, 0, 3, [.immediate (some (.tuple [xVal x0 x1 x2 x3])),
        .immediate (some (.ptr pv)), .immediate none], none, rd, rt⟩ ::
        callers, cm, m⟩ =
      .step ⟨⟨0, 0, 4, [.immediate (some (.tuple [xVal x0 x1 x2 x3])),
        .immediate (some (.ptr pv)), .dead], none, rd, rt⟩ :: callers, cm, m⟩ :=
    step_stmt rfl rfl rfl rfl
  exact .step s1 (.step s2 (.step s3 (.step s4 (.refl _))))

private theorem wClone_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.ptr self] =>
      ∃ (aid : AllocId) (x : Val),
        self.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32T
          ⟨aid, self.offsetBytes.toNat⟩ = .ok (some x) ∧
        BehaviorV2 (entryProgForBody Captured.program 0) q
          (TerminalOut.returned ⟨.tuple [x], q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨pv, hQ, _, hRef⟩ := entry_ref_inv (pt := wT)
    (fun _ h => by cases h) rfl hValid
  let ⟨aid, a, x0, x1, x2, x3, p0, p1, p2, p3, hAid, hFind, hChk, hWin⟩ :=
    refValid_w_inv hRef
  let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
  have hLe : pv.offsetBytes.toNat + 0 ≤ a.bytes.length :=
    Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_of_ble_eq_true hIn)
  have hBlt := entry_offset_blt_pow64 hCM hFind hLe
  have hLoad : loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32T
      ⟨aid, pv.offsetBytes.toNat⟩ = .ok (some (xVal x0 x1 x2 x3)) := by
    unfold loadIndirectV2
    rw [lay_u32]; dsimp only
    rw [readBytes_ok_of_alloc hFind hLive hIn hAl]; dsimp only
    rw [hWin, decU32]
  have hInit := initStateV2_ok_of_admitted
    (p := entryProgForBody Captured.program 0) (body := Captured.body_0)
    rfl (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hQ] at hInit
  have hRun := body0_run 0 (callers := []) (cm := q.callerMem)
    (rd := none) (rt := none) hAid hFind hChk hBlt hWin
  have hRet : evalStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 4, [.immediate (some (.tuple [xVal x0 x1 x2 x3])),
        .immediate (some (.ptr pv)), .dead], none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩ =
      .done (.returned ⟨.tuple [xVal x0 x1 x2 x3], q.callerMem⟩) := by
    rw [evalStepV2_return_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    rw [returnMem_entry _ hCM]
  have hChain : ChainStepV2 (entryProgForBody Captured.program 0)
      ⟨[⟨0, 0, 0, [.immediate none, .immediate (some (.ptr pv)), .dead],
        none, none, none⟩], q.callerMem, entryMemoryWithCaller q.callerMem⟩
      (.done (.returned ⟨.tuple [xVal x0 x1 x2 x3], q.callerMem⟩)) :=
    chainTo_chainStepV2 hRun (.base hRet)
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact ⟨aid, xVal x0 x1 x2 x3, hAid, hLoad, hRes.2⟩

/-! ## `Box<W>` Buffers -/

private theorem findAllocation_append_of_found {id : AllocId}
    {a : Allocation} {ys : List Allocation} :
    ∀ {xs : List Allocation}, findAllocation id xs = some a →
      findAllocation id (xs ++ ys) = some a
  | [], h => by cases h
  | x :: xs, h => by
    change (if Nat.beq x.allocId id then some x else findAllocation id xs) =
      some a at h
    change (if Nat.beq x.allocId id then some x
      else findAllocation id (xs ++ ys)) = some a
    cases hEq : Nat.beq x.allocId id with
    | true => rw [hEq] at h; rw [ib_true _ (by rfl)]; exact h
    | false => rw [hEq] at h; rw [ib_false _ (by rfl)]; exact findAllocation_append_of_found h

/-- A 4-byte, `2^2`-aligned, live allocation holding a `W` is a valid owned
`Box<W>` buffer. -/
private theorem ownedHeap_w_ok {m : MemoryState} {isMut : Bool}
    {bAid : AllocId} {mB : Mutability}
    {x0 x1 x2 x3 : UInt8} {p0 p1 p2 p3 : Option AllocId}
    (hF : findAllocation bAid m.allocations =
      some ⟨bAid, 2, mB, [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3],
        true⟩)
    (hMut : (isMut && !Mutability.beq mB .mut) = false) :
    ownedHeapBufValidInMem m isMut wT ⟨some bAid, 0, .isize⟩ 1 1 = .ok () := by
  have hHeap : heapBufValidInMem m isMut wT ⟨some bAid, 0, .isize⟩ 1 1 =
      .ok () := by
    unfold heapBufValidInMem
    rw [ib_false _ (by rfl), lay_w]; try dsimp only
    rw [ib_false _ (by rfl), ib_false _ (by rfl), ib_false _ (by rfl), ib_false _ (by rfl)]
    try dsimp only
    rw [hF]; try dsimp only
    rw [ib_false _ (by rfl), ib_false _ hMut, ib_false _ (by rfl)]
    show (match decodeValV2 profileV2TargetEndian wT
        [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] with
      | .ok (some _) => sliceElemsValidV2 wT 4 0
          (([.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] :
            List AllocByte).drop 4)
      | .ok none => Except.error FaultKind.undefined
      | .error k => Except.error k) = _
    rw [decW]
    rfl
  unfold ownedHeapBufValidInMem
  rw [hHeap]; try dsimp only
  rw [lay_w]; try dsimp only
  rw [ib_false _ (by rfl)]; try dsimp only
  rw [hF]; try dsimp only
  rw [ib_false _ (by rfl)]

/-- A shared reference to a `W` in such a buffer is valid. -/
private theorem refValid_w_ok {m : MemoryState} {bAid : AllocId}
    {mB : Mutability} {x0 x1 x2 x3 : UInt8} {p0 p1 p2 p3 : Option AllocId}
    (hF : findAllocation bAid m.allocations =
      some ⟨bAid, 2, mB, [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3],
        true⟩) :
    refValidInMem m .shared wT (.ptr ⟨some bAid, 0, .isize⟩) = .ok () := by
  unfold refValidInMem
  try dsimp only
  rw [ib_false _ (by decide), lay_w]
  try dsimp only
  rw [hF]
  try dsimp only
  rw [ib_false _ (by rfl), ib_false _ (by rfl)]
  show (match decodeValV2 profileV2TargetEndian wT
      [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] with
    | .ok (some decVal) =>
      recOwnedValidFromV2 m (Mutability.beq .shared .mut) [bAid] wT decVal
    | .ok none => Except.error FaultKind.undefined
    | .error k => Except.error k) = _
  rw [decW]
  rfl

private theorem owned_boxW {m : MemoryState} {isMut : Bool} {p : PtrVal} :
    ownedValidInMem m isMut boxWT (.boxPtr p none) =
      ownedHeapBufValidInMem m isMut wT p 1 1 := by
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2 recOwnedWalkV2
  rw [show recResolveV2 none wT = some wT from rfl]
  dsimp only
  rw [ib_false (isUnsizedTy wT) rfl]
  unfold recEnterBufV2
  dsimp only
  cases p with
  | mk aid off pw =>
    cases aid with
    | none =>
      dsimp only
      cases ownedHeapBufValidInMem m isMut wT ⟨none, off, pw⟩ 1 1 with
      | error k => rfl
      | ok u => cases u; rfl
    | some a =>
      dsimp only [allocIdListContains]
      cases ownedHeapBufValidInMem m isMut wT ⟨some a, off, pw⟩ 1 1 with
      | error k => rfl
      | ok u => cases u; rfl

private theorem ownedHeap_of_recOwnedValidFromV2_boxW {m : MemoryState}
    {isMut : Bool} {vis : List AllocId} {p : PtrVal}
    (h : recOwnedValidFromV2 m isMut vis boxWT (.boxPtr p none) = .ok ()) :
    ownedHeapBufValidInMem m isMut wT p 1 1 = .ok () := by
  unfold recOwnedValidFromV2 recOwnedValidAtV2 recOwnedWalkV2 at h
  rw [show recResolveV2 none wT = some wT from rfl] at h
  try dsimp only at h
  rw [ib_false (isUnsizedTy wT) rfl] at h
  unfold recEnterBufV2 at h
  try dsimp only at h
  cases p with
  | mk aid off pw =>
    cases aid with
    | none =>
      try dsimp only at h
      cases hO : ownedHeapBufValidInMem m isMut wT ⟨none, off, pw⟩ 1 1 with
      | error k => rw [hO] at h; cases h
      | ok u => rfl
    | some a =>
      try dsimp only at h
      cases hC : allocIdListContains a vis with
      | true => rw [hC] at h; cases h
      | false =>
        rw [hC] at h; try dsimp only at h
        cases hO : ownedHeapBufValidInMem m isMut wT ⟨some a, off, pw⟩ 1 1 with
        | error k => rw [hO] at h; cases h
        | ok u => rfl

/-- Inversion of a valid owned `Box<W>` buffer. -/
private theorem ownedHeap_w_inv {m : MemoryState} {isMut : Bool} {p : PtrVal}
    (h : ownedHeapBufValidInMem m isMut wT p 1 1 = .ok ()) :
    ∃ (bAid : AllocId) (mB : Mutability) (x0 x1 x2 x3 : UInt8)
      (p0 p1 p2 p3 : Option AllocId),
      p = ⟨some bAid, 0, .isize⟩ ∧
      findAllocation bAid m.allocations =
        some ⟨bAid, 2, mB,
          [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩ := by
  unfold ownedHeapBufValidInMem at h
  cases hH : heapBufValidInMem m isMut wT p 1 1 with
  | error k => rw [hH] at h; cases h
  | ok u =>
    cases u
    rw [hH] at h; try dsimp only at h
    rw [lay_w] at h; try dsimp only at h
    rw [ib_false _ (by rfl)] at h
    cases hA : p.allocId with
    | none => rw [hA] at h; cases h
    | some bAid =>
      rw [hA] at h; try dsimp only at h
      cases hF : findAllocation bAid m.allocations with
      | none => rw [hF] at h; cases h
      | some B =>
        rw [hF] at h; try dsimp only at h
        cases hO : Nat.beq p.offsetBytes.toNat 0 with
        | false => rw [hO] at h; cases h
        | true =>
        cases hL : Nat.beq B.bytes.length (UInt64.toNat 1 * 4) with
        | false => rw [hO, hL] at h; cases h
        | true =>
        cases hG : Nat.beq B.alignLog2 2 with
        | false => rw [hO, hL, hG] at h; cases h
        | true =>
        have hOff : p.offsetBytes.toNat = 0 := Nat.eq_of_beq_eq_true hO
        have hLen : B.bytes.length = 4 := Nat.eq_of_beq_eq_true hL
        have hAl : B.alignLog2 = 2 := Nat.eq_of_beq_eq_true hG
        unfold heapBufValidInMem at hH
        cases hWd : IntWidth.beq p.width .isize with
        | false => rw [hWd] at hH; cases hH
        | true =>
        rw [hWd] at hH
        rw [ib_false _ (by rfl), lay_w] at hH; try dsimp only at hH
        rw [ib_false _ (by rfl), ib_false _ (by rfl), ib_false _ (by rfl), ib_false _ (by rfl)]
          at hH
        try dsimp only at hH
        rw [hA] at hH; try dsimp only at hH
        rw [hF] at hH; try dsimp only at hH
        cases hLive : B.live with
        | false =>
          rw [hLive] at hH; cases hH
        | true =>
        rw [hLive] at hH
        cases hC : (!isInBounds B p.offsetBytes.toNat (UInt64.toNat 1 * 4) ||
            !isAligned B p.offsetBytes.toNat 2) with
        | true =>
          rw [show (!true || !isInBounds B p.offsetBytes.toNat
              (UInt64.toNat 1 * 4) || !isAligned B p.offsetBytes.toNat 2) =
              (!isInBounds B p.offsetBytes.toNat (UInt64.toNat 1 * 4) ||
                !isAligned B p.offsetBytes.toNat 2) from
              by cases isInBounds B p.offsetBytes.toNat (UInt64.toNat 1 * 4) <;>
                rfl, hC] at hH
          cases hH
        | false =>
        rw [show (!true || !isInBounds B p.offsetBytes.toNat
            (UInt64.toNat 1 * 4) || !isAligned B p.offsetBytes.toNat 2) =
            (!isInBounds B p.offsetBytes.toNat (UInt64.toNat 1 * 4) ||
              !isAligned B p.offsetBytes.toNat 2) from
            by cases isInBounds B p.offsetBytes.toNat (UInt64.toNat 1 * 4) <;>
              rfl, hC, ib_false _ (by rfl)] at hH
        cases hM : (isMut && !Mutability.beq B.mutability .mut) with
        | true => rw [hM] at hH; cases hH
        | false =>
        rw [hM, ib_false _ (by rfl), ib_false _ (by rfl)] at hH
        have hH2 : (match decodeValV2 profileV2TargetEndian wT
            (((B.bytes.drop p.offsetBytes.toNat).take 4).take 4) with
          | .ok (some _) => sliceElemsValidV2 wT 4 0
              (((B.bytes.drop p.offsetBytes.toNat).take 4).drop 4)
          | .ok none => Except.error FaultKind.undefined
          | .error k => Except.error k) = .ok () := hH
        cases hD : decodeValV2 profileV2TargetEndian wT
            (((B.bytes.drop p.offsetBytes.toNat).take 4).take 4) with
        | error k => rw [hD] at hH2; cases hH2
        | ok o =>
        cases o with
        | none => rw [hD] at hH2; cases hH2
        | some w =>
        let ⟨x0, x1, x2, x3, p0, p1, p2, p3, hW⟩ := decW_inv hD
        have hTk : B.bytes.take 4 = B.bytes :=
          List.take_of_length_le (by rw [hLen]; exact Nat.le_refl 4)
        rw [hOff] at hW
        have hBytes : B.bytes =
            [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] := by
          rw [← hW]
          show B.bytes = (((B.bytes.take 4).take 4).take 4)
          rw [tk_tk _ 4 4 (Nat.le_refl 4), tk_tk _ 4 4 (Nat.le_refl 4), hTk]
        have hId : B.allocId = bAid := findAllocation_id hF
        have hWidth : p.width = .isize := by
          cases hp : p.width <;> rw [hp] at hWd <;> first | rfl | cases hWd
        have hOffEq : p.offsetBytes = 0 := by
          rw [← uint64_ofNat_toNat p.offsetBytes, hOff]; rfl
        refine ⟨bAid, B.mutability, x0, x1, x2, x3, p0, p1, p2, p3, ?_, ?_⟩
        · cases p with
          | mk pa po pw =>
            try dsimp only at hA hOffEq hWidth
            rw [hA, hOffEq, hWidth]
        · rw [hF]
          cases B with
          | mk bi ba bm bb bl =>
            try dsimp only at hId hAl hBytes hLive ⊢
            rw [hId, hAl, hBytes, hLive]

/-! ## Body 1: `dup` -/

private theorem decBox_inv {bs : List AllocByte} {hv : Val}
    (h : decodeValV2 profileV2TargetEndian boxWT bs = .ok (some hv)) :
    ∃ (prov : Option AllocId) (off : UInt64), hv = .boxPtr ⟨prov, off, .isize⟩ none := by
  have h' : (if !Nat.beq bs.length 8 then Except.error FaultKind.unsupported
      else
        match initBytes? bs with
        | none => Except.ok none
        | some pRaw =>
          match readPtrProv? bs with
          | none => Except.ok none
          | some prov =>
            Except.ok (some (Val.boxPtr
              ⟨prov, UInt64.ofNat (decodeUInt profileV2TargetEndian pRaw), .isize⟩
              none))) = .ok (some hv) := h
  cases hN : Nat.beq bs.length 8 with
  | false => rw [hN] at h'; cases h'
  | true =>
    rw [hN, ib_false (!true) rfl] at h'
    cases hI : initBytes? bs with
    | none => rw [hI] at h'; cases h'
    | some pRaw =>
      cases hP : readPtrProv? bs with
      | none => rw [hI, hP] at h'; cases h'
      | some prov =>
        rw [hI, hP] at h'
        injection h' with h'
        injection h' with h'
        exact ⟨prov, _, h'.symm⟩

/-- Everything `dup` needs from a valid `&Box<W>` argument. -/
private theorem dup_entry {q : Query}
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    ∃ (r : PtrVal) (aid bAid : AllocId) (mB : Mutability)
      (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
      q.args = [.ptr r] ∧ r.width = .isize ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared boxWT (.ptr r) =
        .ok () ∧
      r.allocId = some aid ∧
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) boxWT
        ⟨aid, r.offsetBytes.toNat⟩ =
        .ok (some (.boxPtr ⟨some bAid, 0, .isize⟩ none)) ∧
      findAllocation bAid q.callerMem.allocations =
        some ⟨bAid, 2, mB,
          [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩ := by
  let ⟨r, hQ, hW, hRef⟩ := entry_ref_inv (pt := boxWT)
    (fun _ h => by cases h) rfl hValid
  have hRef0 := hRef
  unfold refValidInMem at hRef
  try dsimp only at hRef
  rw [ib_false _ (by decide), lay_boxW] at hRef
  try dsimp only at hRef
  cases hAid : r.allocId with
  | none =>
    rw [hAid] at hRef
    try dsimp only at hRef
    rw [ib_true _ (by rw [show Nat.blt 0 8 = true from rfl, Bool.or_true])]
      at hRef
    cases hRef
  | some aid =>
    rw [hAid] at hRef
    try dsimp only at hRef
    cases hFind : findAllocation aid
        (entryMemoryWithCaller q.callerMem).allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef
      try dsimp only at hRef
      cases hChk : (!a.live || !isInBounds a r.offsetBytes.toNat 8 ||
          !isAligned a r.offsetBytes.toNat 3) with
      | true => rw [hChk] at hRef; cases hRef
      | false =>
        rw [hChk, ib_false false rfl] at hRef
        rw [ib_false (Mutability.beq .shared .mut && Nat.blt 0 8 &&
          !Mutability.beq a.mutability .mut) rfl] at hRef
        try dsimp only at hRef
        cases hDec : decodeValV2 profileV2TargetEndian boxWT
            ((a.bytes.drop r.offsetBytes.toNat).take 8) with
        | error k => rw [hDec] at hRef; cases hRef
        | ok o =>
          cases o with
          | none => rw [hDec] at hRef; cases hRef
          | some hv =>
            rw [hDec] at hRef
            try dsimp only at hRef
            let ⟨prov, off, hHv⟩ := decBox_inv hDec
            rw [hHv] at hRef hDec
            have hOwn : ownedHeapBufValidInMem
                (entryMemoryWithCaller q.callerMem) false wT
                ⟨prov, off, .isize⟩ 1 1 = .ok () :=
              ownedHeap_of_recOwnedValidFromV2_boxW hRef
            let ⟨bAid, mB, x0, x1, x2, x3, p0, p1, p2, p3, hP, hFB⟩ :=
              ownedHeap_w_inv hOwn
            rw [hP] at hDec
            let ⟨hLive, hIn, hAl⟩ := chk_parts hChk
            refine ⟨r, aid, bAid, mB, x0, x1, x2, x3, p0, p1, p2, p3, hQ, hW,
              hRef0, hAid, ?_, hFB⟩
            unfold loadIndirectV2
            rw [lay_boxW]; try dsimp only
            rw [readBytes_ok_of_alloc hFind hLive hIn hAl]; try dsimp only
            exact hDec

private theorem readBox_ok {m : MemoryState} {r : PtrVal} {aid bAid : AllocId}
    {mB : Mutability} {x0 x1 x2 x3 : UInt8} {p0 p1 p2 p3 : Option AllocId}
    (hRef : refValidInMem m .shared boxWT (.ptr r) = .ok ())
    (hAid : r.allocId = some aid)
    (hLoad : loadIndirectV2 m boxWT ⟨aid, r.offsetBytes.toNat⟩ =
      .ok (some (.boxPtr ⟨some bAid, 0, .isize⟩ none)))
    (hF : findAllocation bAid m.allocations =
      some ⟨bAid, 2, mB, [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3],
        true⟩) :
    readBoxFromRef m false wT r = .ok ⟨wT, ⟨some bAid, 0, .isize⟩, none⟩ := by
  have hBV : boxValidInMem m false ⟨wT, ⟨some bAid, 0, .isize⟩, none⟩ =
      .ok () := ownedHeap_w_ok hF rfl
  unfold readBoxFromRef
  rw [ib_false false rfl]; try dsimp only
  rw [hRef]; try dsimp only
  rw [hAid]; try dsimp only
  rw [hLoad]; try dsimp only
  rw [hBV]

private theorem rv_reborrow {m : MemoryState} {r : PtrVal}
    (hRef : refValidInMem m .shared boxWT (.ptr r) = .ok ()) :
    evalRvalueV2 Captured.body_1.locals
      [.immediate none, .immediate (some (.ptr r)), .immediate none] m
      (.ref .shared boxWT) (.ref .shared ⟨1, [.deref]⟩) =
      .ok (.ptr r,
        [.immediate none, .immediate (some (.ptr r)), .immediate none], m) := by
  show (match refValidInMem m .shared boxWT (.ptr r) with
    | .error k => Except.error k
    | .ok () => Except.ok (Val.ptr r,
        [LocalSlot.immediate none, .immediate (some (.ptr r)), .immediate none],
        m)) = _
  rw [hRef]

private theorem step_callVia {p : Program} {frame : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {mem : MemoryState}
    {body : Body} {bb : BasicBlock} {via : CallVia} {callee : DefId}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {uw : UnwindAction}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hTerm : bb.terminator = .callVia via callee args dst target uw) :
    evalStepV2 p ⟨frame :: callers, cm, mem⟩ =
      evalCallViaV2 p body frame callers mem cm via callee args dst target
        uw := by
  unfold evalStepV2; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem_statements_length_none]
  simp only [Nat.beq_refl]
  rw [hTerm]; rfl

/-- The `.boxClone` call: allocate the box into `dst`, then enter the
callee with `&**self`. -/
private theorem evalCallVia_boxClone_ok {p : Program} {body calleeBody : Body}
    {frame : FrameState} {callers : List FrameState}
    {mem mem1 mem2 mem3 : MemoryState} {cm : CallerMemory} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId} {u : UnwindAction}
    {pointee dstTy retTy : MirTy} {lay : LayoutData} {selfPtr newPtr : PtrVal}
    {b : BoxModel} {locals1 locals2 : List LocalSlot} {v : Option Val}
    (hU : (match u with | .cleanup _ => false | _ => true) = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hTys : (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
        isUnsizedTy pointee || !isOwnedDataTyV2 pointee) = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok ([(.ref .shared (.box pointee), .ptr selfPtr)], locals1, mem1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some (.immediate v))
    (hRefs : refsValidInMemList mem1 [.ref .shared (.box pointee)]
      [.ptr selfPtr] = true)
    (hDisj : spansPairwiseDisjoint (refAccessSpansList
      [.ref .shared (.box pointee)] [.ptr selfPtr]) = true)
    (hBeqP : MirTy.beq pointee pointee = true)
    (hRead : readBoxFromRef mem1 false pointee selfPtr = .ok b)
    (hLen : b.len = none)
    (hSz : Nat.beq lay.size 0 = false)
    (hAlloc : allocHeapBuffer mem1 lay.size lay.alignLog2 = (mem2, newPtr))
    (hWp : writePlaceV2 body.locals locals1 mem2 dst (.box pointee)
      (.boxPtr newPtr none) = .ok (locals2, mem3))
    (hTyped : typedArgsMatchV2 [(.ref .shared pointee, .ptr b.ptr)]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 [.ptr b.ptr]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs2 : refsValidInMemList mem3
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr] = true)
    (hDisj2 : spansPairwiseDisjoint (refAccessSpansList
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr]) = true)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalCallViaV2 p body frame callers mem cm (.boxClone pointee) callee args
      dst (some t) u =
      .step {
        frames := { defId := callee, blockIdx := 0, stmtIdx := 0,
                    locals := initLocalsLoop calleeBody [.ptr b.ptr] 0
                      calleeBody.locals,
                    retDst? := some dst, retTarget? := some t } ::
          { frame with locals := locals2 } :: callers
        callerMem := cm
        mem := mem3 } := by
  unfold evalCallViaV2
  cases u
  case cleanup b => exact absurd hU Bool.false_ne_true
  all_goals
    try dsimp only
    rw [ib_false _ (by rw [hMv]; rfl)]
    rw [ib_false _ hInPlace, ib_false _ hIndDst]
    rw [hDst, hCallee]; try dsimp only
    rw [ib_false _ (by unfold bodyCallAdmittedWithProgramV2; rw [hAdm, hVt]; rfl), hRet]; try dsimp only
    rw [ib_false _ hTys]
    rw [hLay, hEval]; try dsimp only
    rw [hLive]; try dsimp only
    rw [ib_false _ (by
      show (!refsValidInMemList mem1 [.ref .shared (.box pointee)]
          [.ptr selfPtr] ||
        !spansPairwiseDisjoint (refAccessSpansList
          [.ref .shared (.box pointee)] [.ptr selfPtr])) = false
      rw [hRefs, hDisj]; rfl)]
    rw [ib_false _ (by rw [hBeqP]; rfl)]
    rw [hRead]; try dsimp only
    rw [hLen]; try dsimp only
    rw [ib_false _ hSz, hAlloc]; try dsimp only
    rw [hWp]; try dsimp only
    unfold enterCalleeV2; try dsimp only
    rw [ib_false _ (by
      show (!typedArgsMatchV2 [(.ref .shared pointee, .ptr b.ptr)]
          ((calleeBody.locals.drop 1).take calleeBody.argumentCount) ||
        !checkArgsMatchV2 [.ptr b.ptr]
          ((calleeBody.locals.drop 1).take calleeBody.argumentCount)) = false
      rw [hTyped, hChk]; rfl)]
    rw [ib_false _ (by
      show (!refsValidInMemList mem3
          ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
          [.ptr b.ptr] ||
        !spansPairwiseDisjoint (refAccessSpansList
          ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
          [.ptr b.ptr])) = false
      rw [hRefs2, hDisj2]; rfl)]
    rfl

/-- Returning from the callee of a `.boxClone` call writes the result into
the box held in `dst`. -/
private theorem retToCaller_boxClone {p : Program} {body callerBody : Body}
    {bb callerBb : BasicBlock} {frame caller : FrameState}
    {rest : List FrameState} {mem mem2 : MemoryState} {cm : CallerMemory}
    {retTy pointee : MirTy} {retVal : Val} {dst : Place} {t : BasicBlockId}
    {lay : LayoutData} {pB : PtrVal} {aid : AllocId} {bytes : List AllocByte}
    {c : DefId} {as : List Operand} {d : Place} {tt : Option BasicBlockId}
    {uu : UnwindAction}
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 mem frame.locals = .ok mem)
    (hRefs : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hDst : frame.retDst? = some dst) (hT : frame.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callVia (.boxClone pointee) c as d tt uu)
    (hIdx : (!Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty || !checkValV2 retVal pointee) = false)
    (hSlot : Trusted.MirSemantics.getElem? caller.locals dst.localId =
      some (.immediate (some (.boxPtr pB none))))
    (hLay : layoutOfTyV2 pointee = some lay)
    (hSz : Nat.beq lay.size 0 = false)
    (hAid : pB.allocId = some aid)
    (hEnc : encodeValV2 profileV2TargetEndian pointee retVal = .ok bytes)
    (hWr : writeBytes mem ⟨aid, pB.offsetBytes.toNat⟩ lay.alignLog2 bytes =
      .ok mem2)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalReturnToCallerV2 p body bb frame caller rest mem cm =
      .step ⟨{ caller with blockIdx := t, stmtIdx := 0 } :: rest, cm, mem2⟩ := by
  unfold evalReturnToCallerV2
  rw [ib_false _ hClean, hRetTy]; try dsimp only
  rw [hRetSlot]; try dsimp only
  rw [hDealloc]; try dsimp only
  rw [ib_false _ (by
    rw [hNoDyn]
    change (!refsValidInMem mem retTy retVal ||
        !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal)) = false
    rw [hRefs, hDisj]; rfl)]
  rw [hDst, hT]; try dsimp only
  rw [hCB]; try dsimp only
  rw [hCBB]; try dsimp only
  rw [hTerm]; try dsimp only
  unfold storeBoxCloneResultV2
  rw [ib_false _ hIdx]; try dsimp only
  rw [hSlot]; try dsimp only
  rw [hLay]; try dsimp only
  rw [ib_false _ hSz, hAid, hEnc]; try dsimp only
  rw [hWr]

private theorem calleeLive_cons_keep {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation}
    (hLive : a.live = true) (hC : natNotElem a.allocId cIds = true)
    (hF : natNotElem a.allocId fIds = true)
    (hMut : a.mutability = .mut) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      a :: calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds &&
      natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hLive, hMut, hC, hF]; rfl

private theorem chkPtrBox {r : PtrVal} (hW : r.width = .isize) :
    checkValV2 (.ptr r) (.ref .shared boxWT) = true := by
  show (!isUnsizedTy boxWT && IntWidth.beq r.width .isize) = true
  rw [hW]; rfl

/-- The fresh allocation at `nid` appended to the caller's memory. -/
private theorem find_fresh {cm : CallerMemory} {a : Allocation}
    (hId : a.allocId = (entryMemoryWithCaller cm).nextAllocId) :
    findAllocation (entryMemoryWithCaller cm).nextAllocId
      (cm.allocations ++ [a]) = some a := by
  rw [findAllocation_append_of_lt (mem_lt_entryNextAllocId cm)]
  change (if Nat.beq a.allocId (entryMemoryWithCaller cm).nextAllocId = true
    then some a else none) = some a
  rw [hId, Nat.beq_refl]; rfl

private theorem dup_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [.ptr b] =>
      ∃ (src : PtrVal) (srcId bId : AllocId) (srcAlloc : Allocation)
        (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
        readBoxFromRef (entryMemoryWithCaller q.callerMem) false Spec.wTy b =
          .ok ⟨Spec.wTy, src, none⟩ ∧
        src.allocId = some srcId ∧
        findAllocation srcId q.callerMem.allocations = some srcAlloc ∧
        srcAlloc.bytes =
          [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] ∧
        (∀ a : Allocation, a ∈ q.callerMem.allocations → a.allocId < bId) ∧
        BehaviorV2 (entryProgForBody Captured.program 1) q
          (TerminalOut.returned
            ⟨.boxPtr ⟨some bId, 0, .isize⟩ none,
              ⟨q.callerMem.allocations ++
                [ ⟨bId, 2, .mut,
                    [ .init x0 none, .init x1 none, .init x2 none
                    , .init x3 none ], true⟩ ]⟩⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  let ⟨r, aid, bAid, mB, x0, x1, x2, x3, p0, p1, p2, p3, hQ, hW, hRef, hAid,
    hLoad, hFB⟩ := dup_entry hValid
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let nid := m0.nextAllocId
  let bp : PtrVal := ⟨some bAid, 0, .isize⟩
  let nb : PtrVal := ⟨some nid, 0, .isize⟩
  let A0 : Allocation := ⟨nid, 2, .mut, List.replicate 4 .uninit, true⟩
  let A1 : Allocation := ⟨nid, 2, .mut,
    [.init x0 none, .init x1 none, .init x2 none, .init x3 none], true⟩
  let m2 : MemoryState := ⟨nid + 1, cm.allocations ++ [A0], []⟩
  let m3 : MemoryState := ⟨nid + 1, cm.allocations ++ [A1], []⟩
  let pr := entryProgForBody Captured.program 1
  let L1 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr r)), .immediate none]
  let L2 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr r)), .immediate (some (.ptr r))]
  let L3 : List LocalSlot :=
    [.immediate (some (.boxPtr nb none)), .immediate (some (.ptr r)),
      .immediate none]
  let L4 : List LocalSlot :=
    [.immediate (some (.boxPtr nb none)), .immediate (some (.ptr r)), .dead]
  have hFB2 : findAllocation bAid m2.allocations =
      some ⟨bAid, 2, mB, [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3],
        true⟩ :=
    findAllocation_append_of_found hFB
  have hRead : readBoxFromRef m0 false wT r = .ok ⟨wT, bp, none⟩ :=
    readBox_ok hRef hAid hLoad hFB
  have hInit := initStateV2_ok_of_admitted (p := pr) (body := Captured.body_1)
    rfl (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hQ] at hInit
  -- bb0[0]: `StorageLive(_2)`.
  have s1 : evalStepV2 pr
      ⟨[⟨1, 0, 0, [.immediate none, .immediate (some (.ptr r)), .dead],
        none, none, none⟩], cm, m0⟩ =
      .step ⟨[⟨1, 0, 1, L1, none, none, none⟩], cm, m0⟩ :=
    step_stmt rfl rfl rfl rfl
  -- bb0[1]: `_2 = &(*_1)`.
  have s2 : evalStepV2 pr ⟨[⟨1, 0, 1, L1, none, none, none⟩], cm, m0⟩ =
      .step ⟨[⟨1, 0, 2, L2, none, none, none⟩], cm, m0⟩ :=
    step_stmt rfl rfl rfl
      (stmt_assign rfl (rv_reborrow hRef)
        (writePlaceDestV2_immediate_ok (chkPtrBox hW) rfl rfl))
  -- bb0 terminator: `_0 = <Box<W> as Clone>::clone(move _2)`.
  have s3 : evalStepV2 pr ⟨[⟨1, 0, 2, L2, none, none, none⟩], cm, m0⟩ =
      .step ⟨[⟨0, 0, 0, [.immediate none, .immediate (some (.ptr bp)), .dead],
          none, some ⟨0, []⟩, some 1⟩,
        ⟨1, 0, 2, L3, none, none, none⟩], cm, m2⟩ := by
    rw [step_callVia rfl rfl rfl rfl]
    have hRefs : refsValidInMemList m0 [.ref .shared boxWT] [.ptr r] = true := by
      show (refsValidInMem m0 (.ref .shared boxWT) (.ptr r) && true) = true
      rw [refsValidInMem_of_refValid hRef]; rfl
    have hDisj : spansPairwiseDisjoint (refAccessSpansList [.ref .shared boxWT]
        [.ptr r]) = true := by
      show spansPairwiseDisjoint
        (refAccessSpans (.ref .shared boxWT) (.ptr r) ++ []) = true
      rw [List.append_nil]; exact spansDisjoint_single
    have hRefs2 : refsValidInMemList m2 [.ref .shared wT] [.ptr bp] = true := by
      show (refsValidInMem m2 (.ref .shared wT) (.ptr bp) && true) = true
      rw [refsValidInMem_of_refValid (refValid_w_ok hFB2)]; rfl
    exact evalCallVia_boxClone_ok (body := Captured.body_1)
      (calleeBody := Captured.body_0) (dstTy := boxWT) (retTy := wT)
      (pointee := wT) (lay := ⟨4, 2⟩)
      (mem1 := m0) (mem2 := m2) (newPtr := nb) (b := ⟨wT, bp, none⟩)
      rfl rfl rfl rfl (by decide) rfl (by decide) lay_w rfl rfl hRefs hDisj
      rfl hRead rfl rfl rfl (writePlaceV2_immediate_ok rfl rfl rfl) rfl rfl
      hRefs2 rfl
  -- `<W as Clone>::clone` on `&**_2`.
  have hRun := body0_run 1 (callers := [⟨1, 0, 2, L3, none, none, none⟩])
    (cm := cm) (m := m2) (pv := bp) (rd := some ⟨0, []⟩) (rt := some 1)
    rfl hFB2 rfl rfl rfl
  -- The callee's `return` writes `W(x)` into the box.
  have hFA0 : findAllocation nid m2.allocations = some A0 := find_fresh rfl
  have hWr : writeBytes m2 ⟨nid, (0 : UInt64).toNat⟩ 2
      [.init x0 none, .init x1 none, .init x2 none, .init x3 none] =
      .ok m3 := by
    rw [writeBytes_ok_of_alloc hFA0 rfl rfl rfl rfl]
    rw [ib_false _ (by rfl)]
    show (Except.ok (⟨nid + 1, replaceAllocation
      ⟨nid, 2, .mut,
        [.init x0 none, .init x1 none, .init x2 none, .init x3 none], true⟩
      (cm.allocations ++ [A0]), []⟩ : MemoryState) : Except FaultKind MemoryState) =
      _
    rw [replaceAllocation_append_of_lt (fun a ha => mem_lt_entryNextAllocId cm a ha)]
    change (Except.ok (⟨nid + 1, cm.allocations ++
      (if Nat.beq nid nid = true then [A1] else A0 :: []), []⟩ : MemoryState) :
      Except FaultKind MemoryState) = _
    rw [Nat.beq_refl]; rfl
  have s8 : evalStepV2 pr
      ⟨[⟨0, 0, 4, [.immediate (some (.tuple [xVal x0 x1 x2 x3])),
          .immediate (some (.ptr bp)), .dead], none, some ⟨0, []⟩, some 1⟩,
        ⟨1, 0, 2, L3, none, none, none⟩], cm, m2⟩ =
      .step ⟨[⟨1, 1, 0, L3, none, none, none⟩], cm, m3⟩ := by
    rw [step_ret_caller rfl rfl rfl rfl]
    exact retToCaller_boxClone (pointee := wT) (lay := ⟨4, 2⟩) (pB := nb)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [chkW]; rfl) rfl lay_w rfl rfl (encW x0 x1 x2 x3) hWr
  -- bb1[0]: `StorageDead(_2)`.
  have s9 : evalStepV2 pr ⟨[⟨1, 1, 0, L3, none, none, none⟩], cm, m3⟩ =
      .step ⟨[⟨1, 1, 1, L4, none, none, none⟩], cm, m3⟩ :=
    step_stmt rfl rfl rfl rfl
  -- bb1 terminator: `return`.
  have hFA1 : findAllocation nid m3.allocations = some A1 := find_fresh rfl
  have hRefs3 : refsValidInMem m3 boxWT (.boxPtr nb none) = true := by
    show (match ownedValidInMem m3 true boxWT (.boxPtr nb none) with
      | .ok () => true
      | .error _ => false) = true
    rw [owned_boxW, ownedHeap_w_ok hFA1 rfl]
  have hNN : natNotElem nid (allocIdsOf cm.allocations) = true :=
    natNotElem_true_of_forall (fun _ hs =>
      let ⟨a, ha, hEq⟩ := mem_allocIdsOf hs
      hEq ▸ mem_lt_entryNextAllocId cm a ha)
  have hMem : extractReturnMemoryV2 cm m3 L4 = ⟨cm.allocations ++ [A1]⟩ := by
    rw [extractReturnMemoryV2_append hCM]
    rw [calleeLive_cons_keep (a := A1) (fIds := frameLocalAllocIds L4) rfl hNN
      rfl rfl]
    rfl
  have s10 : evalStepV2 pr ⟨[⟨1, 1, 1, L4, none, none, none⟩], cm, m3⟩ =
      .done (.returned ⟨.boxPtr nb none, ⟨cm.allocations ++ [A1]⟩⟩) := by
    rw [evalStepV2_return_imm rfl rfl rfl rfl rfl rfl rfl rfl hRefs3 rfl]
    rw [hMem]
  have hChain : ChainStepV2 pr
      ⟨[⟨1, 0, 0, [.immediate none, .immediate (some (.ptr r)), .dead],
        none, none, none⟩], cm, m0⟩
      (.done (.returned ⟨.boxPtr nb none, ⟨cm.allocations ++ [A1]⟩⟩)) :=
    .step s1 (.step s2 (.step s3
      (chainTo_chainStepV2 hRun (.step s8 (.step s9 (.base s10))))))
  have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
  refine ⟨hRes.1, ?_⟩
  rw [hQ]
  exact ⟨bp, bAid, nid, ⟨bAid, 2, mB,
      [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩,
    x0, x1, x2, x3, p0, p1, p2, p3, hRead, rfl, hFB, rfl,
    mem_lt_entryNextAllocId cm, hRes.2⟩

/-! ## Top-Level Crate Verification Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
      intro q hValid _
      exact (wClone_correct q hValid).1
    | succ d =>
      cases d with
      | zero =>
        change some Captured.body_1 = some body at hBody
        cases hBody
        refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, ?_⟩
        intro q hValid _
        exact (dup_correct q hValid).1
      | succ _ =>
        change none = some body at hBody
        cases hBody
  · refine ⟨?_, ?_⟩
    · intro q hValid
      exact (wClone_correct q hValid).2
    · intro q hValid
      exact (dup_correct q hValid).2

end Proof
