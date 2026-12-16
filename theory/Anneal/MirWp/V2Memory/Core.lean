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

public section

/-!
# Profile v2 scalar/bitvec helpers, `BodyCtx`, `CallerMemory`, byte slices, and owned heap-buffer monotonicity. (`Anneal.MirWp.V2Memory.Core`)
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## Section 1: `Nat`, `UInt64`, `BitVec`, and `ScalarVal` Helpers -/

namespace V2Memory.Internal
theorem bool_and_left {a b : Bool} (h : (a && b) = true) :
    a = true := by
  cases a <;> cases b <;> first | rfl | cases h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) :
    b = true := by
  cases a <;> cases b <;> first | rfl | cases h

theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) :
    b = false := by
  cases b with
  | false => rfl
  | true => cases h

theorem ite_err_eq_ok {α : Type} {c : Bool} {k : FaultKind}
    {rest : Except FaultKind α} {v : α}
    (h : (if c = true then Except.error k else rest) = Except.ok v) :
    c = false ∧ rest = Except.ok v := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩
end V2Memory.Internal
open V2Memory.Internal


/-- Convert `Nat.blt a b = true` into `a < b`. -/
theorem lt_of_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

/-- Convert `a < b` into `Nat.blt a b = true`. -/
theorem blt_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

/-- Round-trip identity `UInt64.ofNat x.toNat = x`. -/
theorem uint64_ofNat_toNat (x : UInt64) : UInt64.ofNat x.toNat = x := by
  cases x with
  | ofBitVec bv =>
    have hNat : (BitVec.ofNat 64 bv.toNat).toNat = bv.toNat :=
      Nat.mod_eq_of_lt bv.isLt
    exact congrArg UInt64.ofBitVec (bitVec_eq_of_toNat_eq hNat)

/-- `.toNat` of `UInt64.ofNat n` when `n < 2^64`. -/
theorem toNat_uint64_ofNat_lt {n : Nat} (h : n < Nat.pow 2 64) :
    (UInt64.ofNat n).toNat = n :=
  Nat.mod_eq_of_lt h

/-- `.toNat` of `BitVec.ofNat 128 n` when `n < 2^128`. -/
theorem toNat_bvOfNat_128 {n : Nat} (h : n < Nat.pow 2 128) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt h

/-- Every `IntWidth` modulus fits in `2^128`. -/
theorem intWidthModulus_le_2_128 (w : IntWidth) :
    intWidthModulus w ≤ Nat.pow 2 128 := by
  cases w <;> decide

/-- `truncateBits w` preserves `BitVec.ofNat 128 n` when
`n < intWidthModulus w`. -/
theorem truncateBits_ofNat_of_lt (w : IntWidth) {n : Nat}
    (h : n < intWidthModulus w) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt
  rw [toNat_bvOfNat_128 (Nat.lt_of_lt_of_le h (intWidthModulus_le_2_128 w))]
  exact h

/-- `.i32` specialization of `truncateBits_ofNat_of_lt`. -/
theorem truncateBits_i32_of_lt {n : Nat} (h : n < Nat.pow 2 32) :
    truncateBits .i32 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_ofNat_of_lt .i32 h

/-! ## Section 2: Profile v2 Execution and `BodyCtx` -/

/-- Single-body verification context pairing a captured `program : Program`,
body index `defId`, and the indexed `body : Body`. -/
structure BodyCtx where
  program : Program
  defId : DefId
  body : Body

/-- Entry program specialized to execute `ctx.defId` inside `ctx.program`.
Defined via `{ ... with ... }` record update so it inherits all other `Program`
fields automatically. -/
@[expose] def BodyCtx.entryProg (ctx : BodyCtx) : Program :=
  { ctx.program with entryDefId := ctx.defId }

/-- Proposition that `ctx.program.bodies` maps `ctx.defId` to `ctx.body`. -/
@[expose] def BodyCtx.HasBody (ctx : BodyCtx) : Prop :=
  Trusted.MirSemantics.getElem? ctx.program.bodies ctx.defId = some ctx.body

/-- Advance one Profile v2 `evalStepV2` step in `execOutcomeStateV2`. -/
theorem execOutcomeStateV2_step {p : Program} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {fuel : Nat} {s s' : State}
    (hStep : evalStepV2 p s = .step s')
    (hNext : execOutcomeStateV2 p onDone onFault fuel s') :
    execOutcomeStateV2 p onDone onFault (fuel + 1) s := by
  change (match evalStepV2 p s with
    | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
    | .done out => onDone out
    | .fault k => onFault k)
  rw [hStep]
  exact hNext

/-- Discharge `execOutcomeStateV2` directly on a terminal `.done` step. -/
theorem execOutcomeStateV2_done {p : Program} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {fuel : Nat} {s : State} {out : TerminalOut}
    (hStep : evalStepV2 p s = .done out)
    (hDone : onDone out) :
    execOutcomeStateV2 p onDone onFault (fuel + 1) s := by
  change (match evalStepV2 p s with
    | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
    | .done out => onDone out
    | .fault k => onFault k)
  rw [hStep]
  exact hDone

/-! ## Section 3: `CallerMemory`, `findAllocation`, and Entry Memory -/

/-- Split `natNotElem x (y :: ys) = true` into `x ≠ y` and tail validity. -/
theorem natNotElem_cons_ne {x y : Nat} {ys : List Nat} :
    natNotElem x (y :: ys) = true → x ≠ y ∧ natNotElem x ys = true := by
  intro h
  unfold natNotElem at h
  cases hEq : Nat.beq x y with
  | true => rw [hEq] at h; cases h
  | false =>
    rw [hEq] at h
    exact ⟨(fun hxy => by subst hxy; rw [Nat.beq_refl] at hEq; cases hEq), h⟩

/-- Equivalence between `natNotElem x xs = true` and `∀ y ∈ xs, x ≠ y`. -/
theorem natNotElem_iff_not_mem (x : Nat) :
    ∀ xs : List Nat, natNotElem x xs = true ↔ ∀ y, y ∈ xs → x ≠ y
  | [] =>
    ⟨(fun _ _ h => by cases h), (fun _ => rfl)⟩
  | y :: ys => by
    constructor
    · intro h z hz
      have hC := natNotElem_cons_ne h
      cases hz with
      | head _ => exact hC.1
      | tail _ hMem => exact (natNotElem_iff_not_mem x ys).mp hC.2 z hMem
    · intro h
      have hNe : x ≠ y := h y (.head _)
      have hBeq : Nat.beq x y = false := by
        cases hEq : Nat.beq x y with
        | false => rfl
        | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hEq))
      have hTail :=
        (natNotElem_iff_not_mem x ys).mpr (fun z hz => h z (.tail _ hz))
      unfold natNotElem
      rw [hBeq]
      exact hTail

/-- Construct `natNotElem x xs = true` from pointwise disequality. -/
theorem natNotElem_of_forall_ne {x : Nat} :
    ∀ {xs : List Nat}, (∀ y, y ∈ xs → x ≠ y) → natNotElem x xs = true :=
  fun h => (natNotElem_iff_not_mem x _).mpr h

/-- Membership lift on `List.map Allocation.allocId` along list append. -/
theorem mem_map_append_left {pref : List Allocation} {x : Allocation}
    {w : AllocId}
    (hw : w ∈ pref.map Allocation.allocId) :
    w ∈ (pref ++ [x]).map Allocation.allocId := by
  induction pref with
  | nil => cases hw
  | cons p ps ih =>
    cases hw with
    | head _ => exact .head _
    | tail _ hp => exact .tail _ (ih hp)

/-- Membership decomposition on `(pref ++ [x]).map Allocation.allocId`. -/
theorem mem_map_reverse_append {x : Allocation} {pref : List Allocation}
    {y : AllocId}
    (h : y ∈ (pref ++ [x]).map Allocation.allocId) :
    y = x.allocId ∨ y ∈ pref.map Allocation.allocId := by
  induction pref with
  | nil =>
    cases h with
    | head _ => exact .inl rfl
    | tail _ ht => cases ht
  | cons p ps ih =>
    cases h with
    | head _ => exact .inr (.head _)
    | tail _ ht =>
      cases ih ht with
      | inl hx => exact .inl hx
      | inr hp => exact .inr (.tail _ hp)

/-- `x.allocId` is always in `(pref ++ [x]).map Allocation.allocId`. -/
theorem mem_map_self_append (pref : List Allocation) (x : Allocation) :
    x.allocId ∈ (pref ++ [x]).map Allocation.allocId := by
  induction pref with
  | nil => exact .head _
  | cons _ _ ih => exact .tail _ ih

/-- `findAllocation` skips `pref` when `x.allocId` is not in `pref`. -/
theorem findAllocation_append_of_not_in_prefix :
    ∀ (pref : List Allocation) (x : Allocation) (xs : List Allocation),
      natNotElem x.allocId (pref.map Allocation.allocId) = true →
      findAllocation x.allocId (pref ++ x :: xs) = some x
  | [], x, _, _ => by
    unfold findAllocation
    dsimp only [List.nil_append]
    rw [Nat.beq_refl]
    rfl
  | p :: ps, x, xs, hNot => by
    have hC := natNotElem_cons_ne hNot
    have hBeq : Nat.beq p.allocId x.allocId = false := by
      cases hEq : Nat.beq p.allocId x.allocId with
      | false => rfl
      | true => exact False.elim (hC.1 (Nat.eq_of_beq_eq_true hEq).symm)
    unfold findAllocation
    dsimp only [List.cons_append]
    rw [hBeq]
    exact findAllocation_append_of_not_in_prefix ps x xs hC.2

/-- Every allocation in `pref ++ xs` satisfying `allocIdsValid seen xs` is found
by `findAllocation a.allocId`. -/
theorem findAllocation_in_allocIdsValid (pref : List Allocation) :
    ∀ (xs : List Allocation) (seen : List AllocId),
      (∀ z, z ∈ seen →
        natNotElem z (pref.map Allocation.allocId) = true → False) →
      (∀ z, z ∈ pref.map Allocation.allocId → z ∈ seen) →
      allocIdsValid seen xs = true →
      ∀ a, a ∈ xs → findAllocation a.allocId (pref ++ xs) = some a
  | [], _, _, _, _, _, ha => by cases ha
  | x :: xs, seen, hSeenSub, hPrefSub, hValid, a, ha => by
    unfold allocIdsValid at hValid
    -- `&&` is left-associative: `(((!beq && notElem) && blt) && ble) && tail`
    have hHead := bool_and_left hValid
    have hValidTail := bool_and_right hValid
    have hRest2 := bool_and_left hHead
    have hRest1 := bool_and_left hRest2
    have hNotElem : natNotElem x.allocId seen = true := bool_and_right hRest1
    have hForallX := (natNotElem_iff_not_mem x.allocId seen).mp hNotElem
    cases ha with
    | head _ =>
      have hNotPref :
          natNotElem x.allocId (pref.map Allocation.allocId) = true :=
        natNotElem_of_forall_ne (fun y hy => hForallX y (hPrefSub y hy))
      exact findAllocation_append_of_not_in_prefix pref x xs hNotPref
    | tail _ hIn =>
      have hEq : pref ++ x :: xs = (pref ++ [x]) ++ xs := by
        rw [List.append_assoc]; rfl
      rw [hEq]
      exact findAllocation_in_allocIdsValid (pref ++ [x]) xs
        (x.allocId :: seen)
        (fun z hz hNot => by
          cases hz with
          | head _ =>
            exact (natNotElem_iff_not_mem x.allocId _).mp hNot x.allocId
              (mem_map_self_append pref x) rfl
          | tail _ hZ =>
            exact hSeenSub z hZ (natNotElem_of_forall_ne (fun w hw =>
              (natNotElem_iff_not_mem z _).mp hNot w
                (mem_map_append_left hw))))
        (fun z hz => by
          cases mem_map_reverse_append hz with
          | inl hEqZ => subst hEqZ; exact .head _
          | inr hInP => exact .tail _ (hPrefSub z hInP))
        hValidTail a hIn

/-- Suffix preservation for `extractCallerAllocations` when every suffix
allocation resolves to itself in `m.allocations`. -/
theorem extractCallerAllocations_suffix (m : MemoryState) :
    ∀ (pref suff : List Allocation),
      m.allocations = pref ++ suff →
      (∀ a, a ∈ suff → findAllocation a.allocId m.allocations = some a) →
      extractCallerAllocations m suff = suff
  | _, [], _, _ => rfl
  | pref, a :: rest, hEq, hFind => by
    have hFoundA : findAllocation a.allocId m.allocations = some a :=
      hFind a (.head _)
    have hTail : extractCallerAllocations m rest = rest :=
      extractCallerAllocations_suffix m (pref ++ [a]) rest
        (by rw [hEq, List.append_assoc]; rfl)
        (fun b hb => hFind b (.tail _ hb))
    change (findAllocation a.allocId m.allocations).getD a ::
      extractCallerAllocations m rest = a :: rest
    rw [hFoundA, hTail]
    rfl

/-- Any allocation returned by `findAllocation aid allocs` is in `allocs`. -/
theorem findAllocation_mem {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a ∈ allocs
  | [], _, h => by cases h
  | x :: xs, a, h => by
    unfold findAllocation at h
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h
      cases h
      exact .head _
    | false =>
      rw [hEq] at h
      exact .tail _ (findAllocation_mem h)

/-- `extractCallerMemory cm (entryMemoryWithCaller cm) = cm` for every valid
caller memory. -/
theorem extractCallerMemory_entry (cm : CallerMemory)
    (hValid : validCallerMemory cm = true) :
    extractCallerMemory cm (entryMemoryWithCaller cm) = cm := by
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    have hEq := extractCallerAllocations_suffix
      (entryMemoryWithCaller ⟨allocs⟩) [] allocs rfl
      (findAllocation_in_allocIdsValid [] allocs []
        (fun _ hz => by cases hz) (fun _ hz => by cases hz) hValid)
    rw [hEq]

/-- Every allocation in an `allocIdsValid seen allocs` list has
`bytes.length < isizeMaxBytes` (and hence `< 2^64`). -/
theorem allocIdsValid_bytes_lt_isize :
    ∀ (seen : List AllocId) (allocs : List Allocation),
      allocIdsValid seen allocs = true →
      ∀ a, a ∈ allocs → a.bytes.length < isizeMaxBytes
  | _, [], _, _, ha => by cases ha
  | seen, x :: xs, hValid, a, ha => by
    unfold allocIdsValid at hValid
    have hHead := bool_and_left hValid
    have hValidTail := bool_and_right hValid
    have hRest2 := bool_and_left hHead
    have hLen : Nat.blt x.bytes.length isizeMaxBytes = true :=
      bool_and_right hRest2
    cases ha with
    | head _ => exact lt_of_blt_true hLen
    | tail _ hIn => exact allocIdsValid_bytes_lt_isize _ xs hValidTail a hIn

/-- Compatibility corollary bounding allocation byte lengths below `2^64`. -/
theorem allocIdsValid_bytes_lt {seen : List AllocId} {allocs : List Allocation}
    (hValid : allocIdsValid seen allocs = true) {a : Allocation}
    (ha : a ∈ allocs) :
    a.bytes.length < Nat.pow 2 64 :=
  Nat.lt_trans
    (allocIdsValid_bytes_lt_isize seen allocs hValid a ha) (by decide)

/-- Every resolved `entryMemoryWithCaller cm` allocation has
`bytes.length < 2^64`. -/
theorem entryMemoryWithCaller_bytes_lt (cm : CallerMemory)
    (hValid : validCallerMemory cm = true) {aid : AllocId} {a : Allocation}
    (hFind :
      findAllocation aid (entryMemoryWithCaller cm).allocations = some a) :
    a.bytes.length < Nat.pow 2 64 :=
  allocIdsValid_bytes_lt hValid (findAllocation_mem hFind)

/-! ## Section 4: Byte Slices, Subslices, References, and Byte Bounds -/

/-- `isSliceAllInit` is preserved under taking a prefix of any length. -/
theorem isSliceAllInit_take :
    ∀ (n : Nat) (bs : List AllocByte),
      isSliceAllInit bs = true → isSliceAllInit (bs.take n) = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => by cases h
  | n + 1, .init _ _ :: rest, h => isSliceAllInit_take n rest h

/-- `isSliceAllInit` is preserved under dropping any prefix. -/
theorem isSliceAllInit_drop :
    ∀ (off : Nat) (bs : List AllocByte),
      isSliceAllInit bs = true → isSliceAllInit (bs.drop off) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => by cases h
  | off + 1, .init _ _ :: rest, h => isSliceAllInit_drop off rest h

namespace V2Memory.Internal
theorem list_drop_nil {α : Type} :
    ∀ (n : Nat), ([].drop n : List α) = []
  | 0 => rfl
  | _ + 1 => rfl

theorem list_take_nil {α : Type} :
    ∀ (n : Nat), ([].take n : List α) = []
  | 0 => rfl
  | _ + 1 => rfl

theorem list_take_take_le {α : Type} :
    ∀ (a b : Nat) (xs : List α), a ≤ b → (xs.take b).take a = xs.take a
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, [], _ => rfl
  | a + 1, b + 1, x :: xs, h => by
    dsimp only [List.take]
    exact congrArg (x :: ·)
      (list_take_take_le a b xs (Nat.le_of_succ_le_succ h))

theorem list_take_drop {α : Type} :
    ∀ (o l : Nat) (xs : List α), (xs.take l).drop o = (xs.drop o).take (l - o)
  | 0, _, xs => by dsimp only [List.drop]; rw [Nat.sub_zero]
  | _ + 1, 0, xs => by
    rw [Nat.zero_sub]
    change ([].drop _ : List α) = [].take 0
    exact list_drop_nil _
  | _ + 1, _ + 1, [] => by
    change ([].drop _ : List α) = [].take _
    rw [list_drop_nil, list_take_nil]
  | o + 1, l + 1, _ :: xs => by
    dsimp only [List.take, List.drop]
    have hSub : l + 1 - (o + 1) = l - o := by rw [Nat.succ_sub_succ_eq_sub]
    rw [hSub]
    exact list_take_drop o l xs

theorem list_drop_drop {α : Type} :
    ∀ (a b : Nat) (xs : List α), (xs.drop a).drop b = xs.drop (a + b)
  | 0, b, xs => by dsimp only [List.drop]; rw [Nat.zero_add]
  | a + 1, b, [] => by rw [list_drop_nil, list_drop_nil, list_drop_nil]
  | a + 1, b, _ :: xs => by
    dsimp only [List.drop]
    rw [Nat.succ_add]
    exact list_drop_drop a b xs
end V2Memory.Internal
open V2Memory.Internal


/-- Drop-take subslice initialization from initialization of a larger slice. -/
theorem isSliceAllInit_drop_take (base len off subLen : Nat)
    (bs : List AllocByte)
    (hSub : off + subLen ≤ len)
    (hInit : isSliceAllInit ((bs.drop base).take len) = true) :
    isSliceAllInit ((bs.drop (base + off)).take subLen) = true := by
  have hSubLe : subLen ≤ len - off :=
    Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hSub)
  have hTake :
      (((bs.drop base).take len).drop off).take subLen =
        (bs.drop (base + off)).take subLen := by
    rw [list_take_drop, list_drop_drop, list_take_take_le _ _ _ hSubLe]
  rw [← hTake]
  exact isSliceAllInit_take subLen (((bs.drop base).take len).drop off)
    (isSliceAllInit_drop off ((bs.drop base).take len) hInit)

/-- Length of `(bs.drop off).take n` when `off + n ≤ bs.length`. -/
theorem list_drop_take_len {α : Type} :
    ∀ (off n : Nat) (bs : List α),
      off + n ≤ bs.length → ((bs.drop off).take n).length = n := by
  intro off n bs hLe
  induction off generalizing bs with
  | zero =>
    dsimp only [List.drop]
    induction n generalizing bs with
    | zero => rfl
    | succ k ih =>
      cases bs with
      | nil => cases hLe
      | cons _ rest =>
        dsimp only [List.take, List.length]
        exact congrArg Nat.succ (ih rest (Nat.le_of_succ_le_succ hLe))
  | succ k ih =>
    cases bs with
    | nil =>
      rw [Nat.succ_add] at hLe
      exact False.elim (Nat.not_succ_le_zero _ hLe)
    | cons _ rest =>
      dsimp only [List.drop, List.length] at hLe
      dsimp only [List.drop, List.length]
      apply ih rest
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe

/-- Four-byte specialization of `list_drop_take_len`. -/
theorem list_drop_take_four_len (off : Nat) (bs : List AllocByte)
    (hLe : off + 4 ≤ bs.length) :
    ((bs.drop off).take 4).length = 4 :=
  list_drop_take_len off 4 bs hLe

/-- Destructure a 4-byte all-initialized `List AllocByte`. -/
theorem isSliceAllInit_take_four (bs : List AllocByte)
    (hLen : bs.length = 4) (hInit : isSliceAllInit bs = true) :
    ∃ b0 b1 b2 b3 p0 p1 p2 p3,
      bs = [.init b0 p0, .init b1 p1, .init b2 p2, .init b3 p3] := by
  cases bs with
  | nil => cases hLen
  | cons x0 r0 =>
    cases x0 with
    | uninit => exact Bool.noConfusion hInit
    | init b0 p0 =>
      cases r0 with
      | nil => cases hLen
      | cons x1 r1 =>
        cases x1 with
        | uninit => exact Bool.noConfusion hInit
        | init b1 p1 =>
          cases r1 with
          | nil => cases hLen
          | cons x2 r2 =>
            cases x2 with
            | uninit => exact Bool.noConfusion hInit
            | init b2 p2 =>
              cases r2 with
              | nil => cases hLen
              | cons x3 r3 =>
                cases x3 with
                | uninit => exact Bool.noConfusion hInit
                | init b3 p3 =>
                  cases r3 with
                  | nil => exact ⟨b0, b1, b2, b3, p0, p1, p2, p3, rfl⟩
                  | cons _ _ => cases hLen

/-- Strict upper bound `natOfLeBytes bs < 256 ^ bs.length` without
`Init.Data.Nat.Lemmas`. -/
theorem natOfLeBytes_lt : ∀ (bs : List UInt8),
    natOfLeBytes bs < Nat.pow 256 bs.length
  | [] => by unfold natOfLeBytes; decide
  | b :: rest => by
    unfold natOfLeBytes
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hr : natOfLeBytes rest + 1 ≤ Nat.pow 256 rest.length :=
      natOfLeBytes_lt rest
    have hStep :
        b.toNat + 256 * natOfLeBytes rest < 256 + 256 * natOfLeBytes rest :=
      Nat.add_lt_add_right hb (256 * natOfLeBytes rest)
    have hMul :
        256 + 256 * natOfLeBytes rest = 256 * (natOfLeBytes rest + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hBound :
        256 * (natOfLeBytes rest + 1) ≤ 256 * Nat.pow 256 rest.length :=
      Nat.mul_le_mul_left 256 hr
    have hPow : 256 * Nat.pow 256 rest.length = Nat.pow 256 (rest.length + 1) :=
      Nat.mul_comm 256 (Nat.pow 256 rest.length)
    rw [hMul] at hStep
    dsimp only [List.length]
    rw [← hPow]
    exact Nat.lt_of_lt_of_le hStep hBound

/-- Four-byte little-endian decode fits strictly below `2^32`. -/
theorem decodeUInt_little_four_lt (b0 b1 b2 b3 : UInt8) :
    decodeUInt TargetEndian.little [b0, b1, b2, b3] < Nat.pow 2 32 := by
  unfold decodeUInt
  have hLt := natOfLeBytes_lt [b0, b1, b2, b3]
  have hEq : Nat.pow 256 [b0, b1, b2, b3].length = Nat.pow 2 32 := by
    change Nat.pow 256 4 = Nat.pow 2 32
    decide
  rw [hEq] at hLt
  exact hLt

/-- Exact value returned by `sliceFromRawPartsCheck` on `.ok`. -/
theorem sliceFromRawPartsCheck_ok_val {m : MemoryState} {isMut : Bool}
    {elemSize alignLog2 : Nat} {ptr : PtrVal} {len : UInt64} {val : Val}
    (h : sliceFromRawPartsCheck m isMut elemSize alignLog2 ptr len = .ok val) :
    val = .slicePtr ptr len := by
  unfold sliceFromRawPartsCheck at h
  cases hRaw : sliceRefRawCheck m isMut elemSize alignLog2 ptr len with
  | error k => rw [hRaw] at h; cases h
  | ok optAlloc =>
    rw [hRaw] at h
    cases optAlloc with
    | none => cases h; rfl
    | some a =>
      have ⟨_, hOk⟩ := ite_err_eq_ok h
      cases hOk
      rfl

/-- Weaken mutable `sliceRefRawCheck` to shared mode. -/
theorem sliceRefRawCheck_shared_of_mut {m : MemoryState}
    {elemSize alignLog2 : Nat} {ptr : PtrVal} {len : UInt64}
    {optAlloc : Option Allocation}
    (h : sliceRefRawCheck m true elemSize alignLog2 ptr len = .ok optAlloc) :
    sliceRefRawCheck m false elemSize alignLog2 ptr len = .ok optAlloc := by
  unfold sliceRefRawCheck at h
  unfold sliceRefRawCheck
  have ⟨hNotTot, h1⟩ := ite_err_eq_ok h
  rw [ite_bool_false hNotTot]
  cases hAid : ptr.allocId with
  | none => rw [hAid] at h1; exact h1
  | some aid =>
    rw [hAid] at h1
    dsimp only at h1
    dsimp only
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at h1; dsimp only at h1; cases h1
    | some a =>
      rw [hFind] at h1
      dsimp only at h1
      dsimp only
      have ⟨hG1, h3⟩ := ite_err_eq_ok h1
      have ⟨_, h4⟩ := ite_err_eq_ok h3
      rw [ite_bool_false hG1,
        ite_bool_false
          (rfl : (false && Nat.blt 0 (len.toNat * elemSize) &&
            !Mutability.beq a.mutability .mut) = false)]
      exact h4

/-- Weaken mutable `sliceFromRawPartsCheck` to shared mode. -/
theorem sliceCheck_shared_of_mut {m : MemoryState} {elemSize alignLog2 : Nat}
    {ptr : PtrVal} {len : UInt64} {v : Val}
    (h : sliceFromRawPartsCheck m true elemSize alignLog2 ptr len = .ok v) :
    sliceFromRawPartsCheck m false elemSize alignLog2 ptr len = .ok v := by
  unfold sliceFromRawPartsCheck at h
  unfold sliceFromRawPartsCheck
  cases hRaw : sliceRefRawCheck m true elemSize alignLog2 ptr len with
  | error k => rw [hRaw] at h; cases h
  | ok optAlloc =>
    rw [hRaw] at h
    rw [sliceRefRawCheck_shared_of_mut hRaw]
    exact h

/-- Invert byte-slice `sliceFromRawPartsCheck m isMut 1 0 ptr len = .ok v`. -/
theorem sliceFromRawPartsCheck_u8_inv {m : MemoryState} {isMut : Bool}
    {ptr : PtrVal} {len : UInt64} {v : Val}
    (h : sliceFromRawPartsCheck m isMut 1 0 ptr len = .ok v) :
    v = .slicePtr ptr len ∧
    len.toNat < isizeMaxBytes ∧
    (ptr.allocId = none → ptr.offsetBytes.toNat ≠ 0 ∧ len.toNat = 0) ∧
    (∀ aid, ptr.allocId = some aid →
      ∃ a, findAllocation aid m.allocations = some a ∧
        a.live = true ∧
        ptr.offsetBytes.toNat + len.toNat ≤ a.bytes.length ∧
        (isMut = true → 0 < len.toNat → a.mutability = .mut) ∧
        isSliceAllInit
          ((a.bytes.drop ptr.offsetBytes.toNat).take len.toNat) = true) := by
  have hVal := sliceFromRawPartsCheck_ok_val h
  unfold sliceFromRawPartsCheck at h
  cases hRaw : sliceRefRawCheck m isMut 1 0 ptr len with
  | error k => rw [hRaw] at h; cases h
  | ok optAlloc =>
    rw [hRaw] at h
    unfold sliceRefRawCheck at hRaw
    have ⟨hNotTot, h1⟩ := ite_err_eq_ok hRaw
    have hTot : Nat.blt (len.toNat * 1) isizeMaxBytes = true := by
      cases hB : Nat.blt (len.toNat * 1) isizeMaxBytes with
      | true => rfl
      | false => rw [hB] at hNotTot; cases hNotTot
    have hLenLt : len.toNat < isizeMaxBytes := by
      rw [Nat.mul_one] at hTot
      exact lt_of_blt_true hTot
    refine ⟨hVal, hLenLt, ?_, ?_⟩
    · intro hNone
      rw [hNone] at h1
      dsimp only at h1
      have ⟨hOr, _⟩ := ite_err_eq_ok h1
      cases hNz : Nat.beq ptr.offsetBytes.toNat 0 with
      | true => rw [hNz] at hOr; cases hOr
      | false =>
        rw [hNz] at hOr
        refine ⟨(fun h0 => by rw [h0] at hNz; cases hNz), ?_⟩
        rw [Nat.mul_one] at hOr
        cases hZ : len.toNat with
        | zero => rfl
        | succ k =>
          have hPos : Nat.blt 0 (k + 1) = true :=
            blt_true_of_lt (Nat.succ_pos k)
          rw [hZ, hPos] at hOr
          cases hOr
    · intro aid hSome
      rw [hSome] at h1
      dsimp only at h1
      cases hFind : findAllocation aid m.allocations with
      | none => rw [hFind] at h1; dsimp only at h1; cases h1
      | some a =>
        rw [hFind] at h1
        dsimp only at h1
        have ⟨hG1, h3⟩ := ite_err_eq_ok h1
        have ⟨hG2, h4⟩ := ite_err_eq_ok h3
        cases h4
        have ⟨hG3, _⟩ := ite_err_eq_ok h
        have hLive : a.live = true := by
          cases hL : a.live with
          | true => rfl
          | false => rw [hL] at hG1; cases hG1
        have hBnd :
            isInBounds a ptr.offsetBytes.toNat (len.toNat * 1) = true := by
          cases hB : isInBounds a ptr.offsetBytes.toNat (len.toNat * 1) with
          | true => rfl
          | false => rw [hLive, hB] at hG1; cases hG1
        rw [Nat.mul_one] at hBnd
        have hMut' : isMut = true → 0 < len.toNat → a.mutability = .mut := by
          intro hm hPos
          subst hm
          have hPosBlt : Nat.blt 0 (len.toNat * 1) = true := by
            rw [Nat.mul_one]
            exact blt_true_of_lt hPos
          rw [hPosBlt] at hG2
          cases hM : Mutability.beq a.mutability .mut with
          | true => exact Mutability.beq_iff.mp hM
          | false => rw [hM] at hG2; cases hG2
        have hInit :
            isSliceAllInit
              ((a.bytes.drop ptr.offsetBytes.toNat).take len.toNat) = true := by
          rw [← Nat.mul_one len.toNat]
          cases hI : isSliceAllInit
              ((a.bytes.drop ptr.offsetBytes.toNat).take (len.toNat * 1)) with
          | true => rfl
          | false => rw [hI] at hG3; cases hG3
        exact ⟨a, rfl, hLive, Nat.le_of_ble_eq_true hBnd, hMut', hInit⟩

/-- Subslice preservation for `sliceFromRawPartsCheck m _ 1 0`: any subrange
`[off .. off + subLen]` of a valid byte slice `(ptr, len)` whose offset
fits in `UInt64` yields a valid byte slice. -/
theorem sliceFromRawPartsCheck_u8_to_subslice {m : MemoryState}
    {inMut outMut : Bool} {ptr : PtrVal} {len : UInt64} {v : Val}
    (off subLen : Nat)
    (hMut : outMut = true → inMut = true)
    (hSlice : sliceFromRawPartsCheck m inMut 1 0 ptr len = .ok v)
    (hSub : off + subLen ≤ len.toNat)
    (hOffLt : ptr.offsetBytes.toNat + off < Nat.pow 2 64) :
    sliceFromRawPartsCheck m outMut 1 0
      ⟨ptr.allocId, UInt64.ofNat (ptr.offsetBytes.toNat + off), ptr.width⟩
      (UInt64.ofNat subLen) =
    .ok (.slicePtr
      ⟨ptr.allocId, UInt64.ofNat (ptr.offsetBytes.toNat + off), ptr.width⟩
      (UInt64.ofNat subLen)) := by
  let ⟨_, hLenLt, hNoneInv, hSomeInv⟩ := sliceFromRawPartsCheck_u8_inv hSlice
  have hSubLeLen : subLen ≤ len.toNat :=
    Nat.le_trans (Nat.le_add_left subLen off) hSub
  have hSubLt64 : subLen < Nat.pow 2 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hSubLeLen hLenLt) (by decide)
  have hSubLenNat : (UInt64.ofNat subLen).toNat = subLen :=
    toNat_uint64_ofNat_lt hSubLt64
  have hSubIsize : subLen < isizeMaxBytes := Nat.lt_of_le_of_lt hSubLeLen hLenLt
  have hTotBlt :
      Nat.blt ((UInt64.ofNat subLen).toNat * 1) isizeMaxBytes = true := by
    rw [hSubLenNat, Nat.mul_one]
    exact blt_true_of_lt hSubIsize
  have hOffNat : (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat =
      ptr.offsetBytes.toNat + off :=
    toNat_uint64_ofNat_lt hOffLt
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  dsimp only
  rw [hTotBlt]
  cases hAid : ptr.allocId with
  | none =>
    let ⟨hNz, hLen0⟩ := hNoneInv hAid
    rw [hLen0] at hSub
    have hOff0 : off = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right off subLen) hSub)
    have hSub0 : subLen = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left subLen off) hSub)
    have hNzSub :
        Nat.beq (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 0 =
          false := by
      rw [hOffNat, hOff0, Nat.add_zero]
      cases hEq : Nat.beq ptr.offsetBytes.toNat 0 with
      | false => rfl
      | true => exact False.elim (hNz (Nat.eq_of_beq_eq_true hEq))
    have hPos0 : Nat.blt 0 ((UInt64.ofNat subLen).toNat * 1) = false := by
      rw [hSubLenNat, hSub0, Nat.mul_one]
      rfl
    have hMod1 :
        Nat.beq (Nat.mod (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat
          (Nat.pow 2 0)) 0 = true := by
      have hM :
          Nat.mod (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 1 = 0 :=
        Nat.mod_one _
      change Nat.beq (Nat.mod _ 1) 0 = true
      rw [hM]
      rfl
    dsimp only
    rw [hNzSub, hPos0, hMod1]
    rfl
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, hMutIn, hInit⟩ := hSomeInv aid hAid
    dsimp only
    rw [hFind]
    dsimp only
    have hNotLive : (!a.live) = false := by rw [hLive]; rfl
    have hInBnd :
        isInBounds a (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat
          ((UInt64.ofNat subLen).toNat * 1) = true := by
      unfold isInBounds
      rw [hOffNat, hSubLenNat, Nat.mul_one, Nat.add_assoc]
      exact Nat.ble_eq_true_of_le
        (Nat.le_trans (Nat.add_le_add_left hSub ptr.offsetBytes.toNat) hBnd)
    have hAligned0 :
        isAligned a (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 0 =
          true := by
      unfold isAligned
      have hMod :
          Nat.beq (Nat.mod (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat
            (Nat.pow 2 0)) 0 = true := by
        have hM :
            Nat.mod (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 1 = 0 :=
          Nat.mod_one _
        change Nat.beq (Nat.mod _ 1) 0 = true
        rw [hM]
        rfl
      rw [Nat.ble_eq_true_of_le (Nat.zero_le _), hMod]
      rfl
    have hGuard1 :
        (!a.live ||
          !isInBounds a (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat
            ((UInt64.ofNat subLen).toNat * 1) ||
          !isAligned a (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 0) =
          false := by
      rw [hNotLive, hInBnd, hAligned0]
      rfl
    have hGuard2 :
        (outMut && Nat.blt 0 ((UInt64.ofNat subLen).toNat * 1) &&
          !Mutability.beq a.mutability .mut) = false := by
      cases outMut with
      | false => rfl
      | true =>
        cases hSubZ : subLen with
        | zero => rfl
        | succ k =>
          have hSubLe : k + 1 ≤ len.toNat := by
            rw [← hSubZ]; exact hSubLeLen
          have hLenPos : 0 < len.toNat :=
            Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hSubLe
          rw [Mutability.beq_iff.mpr (hMutIn (hMut rfl) hLenPos)]
          cases Nat.blt 0 ((UInt64.ofNat (k + 1)).toNat * 1) <;> rfl
    have hInitSub : isSliceAllInit
        ((a.bytes.drop (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat).take
          ((UInt64.ofNat subLen).toNat * 1)) = true := by
      rw [hOffNat, hSubLenNat, Nat.mul_one]
      exact isSliceAllInit_drop_take
        ptr.offsetBytes.toNat len.toNat off subLen a.bytes hSub hInit
    have hNotInit : (!isSliceAllInit
        ((a.bytes.drop (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat).take
          ((UInt64.ofNat subLen).toNat * 1))) = false := by
      rw [hInitSub]; rfl
    rw [ite_bool_false (rfl : (!true) = false),
      ite_bool_false hGuard1, ite_bool_false hGuard2]
    dsimp only
    rw [ite_bool_false hNotInit]

/-- `ptrAddInMem m 1 ptr off` succeeds at any subslice offset `off ≤ len.toNat`
of a valid `sliceFromRawPartsCheck m isMut 1 0 ptr len`. -/
theorem ptrAddInMem_u8_of_sliceCheck {m : MemoryState} {isMut : Bool}
    {ptr : PtrVal} {len : UInt64} {v : Val} (off : Nat)
    (hSlice : sliceFromRawPartsCheck m isMut 1 0 ptr len = .ok v)
    (hOffLe : off ≤ len.toNat) :
    ptrAddInMem m 1 ptr off =
      .ok ⟨ptr.allocId,
        UInt64.ofNat (ptr.offsetBytes.toNat + off), ptr.width⟩ := by
  let ⟨_, hLenLt, hNoneInv, hSomeInv⟩ := sliceFromRawPartsCheck_u8_inv hSlice
  have hDeltaLt : Nat.blt (off * 1) isizeMaxBytes = true := by
    rw [Nat.mul_one]
    exact blt_true_of_lt (Nat.lt_of_le_of_lt hOffLe hLenLt)
  unfold ptrAddInMem
  dsimp only
  rw [ite_bool_false (by rw [hDeltaLt]; rfl)]
  cases hPtr : ptr with
  | mk pAid pOff pW =>
    cases pAid with
    | none =>
      let ⟨_, hLen0⟩ := hNoneInv (by rw [hPtr])
      rw [hLen0] at hOffLe
      have hOff0 : off = 0 := Nat.eq_zero_of_le_zero hOffLe
      subst hOff0
      have hB0 : Nat.beq (0 * 1) 0 = true := rfl
      dsimp only
      rw [ite_bool_true hB0, Nat.add_zero, uint64_ofNat_toNat]
    | some aid =>
      let ⟨a, hFind, hLive, hBnd, _, _⟩ := hSomeInv aid (by rw [hPtr])
      dsimp only
      rw [hFind]
      dsimp only
      have hNotLive : (!a.live) = false := by rw [hLive]; rfl
      have hBle : Nat.ble (pOff.toNat + off * 1) a.bytes.length = true := by
        rw [Nat.mul_one]
        exact Nat.ble_eq_true_of_le
          (Nat.le_trans (Nat.add_le_add_left hOffLe _)
            (by rw [hPtr] at hBnd; exact hBnd))
      have hGuard :
          (!a.live || !Nat.ble (pOff.toNat + off * 1) a.bytes.length) =
            false := by
        rw [hNotLive, hBle]; rfl
      rw [ite_bool_false hGuard]
      rw [Nat.mul_one]

/-- `sliceFromRawPartsCheck` for `.i8` proves
`refValidInMem m reqMut (.slice (.int .i8 false))`. -/
theorem refValidInMem_of_sliceCheck {m : MemoryState} {reqMut : Mutability}
    {ptr : PtrVal} {len : UInt64} {v : Val}
    (h : sliceFromRawPartsCheck m (Mutability.beq reqMut .mut) 1 0 ptr len =
      .ok v) :
    refValidInMem m reqMut (.slice (.int .i8 false)) (.slicePtr ptr len) =
      .ok () := by
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false
      (rfl : (!isSizedNoRefV2Ty (.int .i8 false) &&
        !isOwnedDataTyV2 (.int .i8 false)) = false),
    show layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [h]

/-- Invert `refValidInMem m reqMut (.slice (.int .i8 false))`
back to `sliceFromRawPartsCheck`. -/
theorem sliceCheck_of_refValidInMem {m : MemoryState} {reqMut : Mutability}
    {ptr : PtrVal} {len : UInt64}
    (h : refValidInMem m reqMut (.slice (.int .i8 false)) (.slicePtr ptr len) =
      .ok ()) :
    sliceFromRawPartsCheck m (Mutability.beq reqMut .mut) 1 0 ptr len =
      .ok (.slicePtr ptr len) := by
  unfold refValidInMem at h
  dsimp only at h
  rw [ite_bool_false
      (rfl : (!isSizedNoRefV2Ty (.int .i8 false) &&
        !isOwnedDataTyV2 (.int .i8 false)) = false),
    show layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ from rfl] at h
  dsimp only at h
  cases hS : sliceFromRawPartsCheck m
      (Mutability.beq reqMut .mut) 1 0 ptr len with
  | error k => rw [hS] at h; cases h
  | ok v =>
    rw [sliceFromRawPartsCheck_ok_val hS]

/-- Weaken mutable `heapBufValidInMem` to shared mode. -/
theorem heapBufValidInMem_shared_of_mut {m : MemoryState} {elem : MirTy}
    {p : PtrVal} {cap len : UInt64}
    (h : heapBufValidInMem m true elem p cap len = .ok ()) :
    heapBufValidInMem m false elem p cap len = .ok () := by
  unfold heapBufValidInMem at h
  unfold heapBufValidInMem
  have ⟨hW, h1⟩ := ite_err_eq_ok h
  rw [ite_bool_false hW]
  cases hLay : layoutOfTyV2 elem with
  | none => rw [hLay] at h1; cases h1
  | some lay =>
    rw [hLay] at h1
    dsimp only at h1
    dsimp only
    have ⟨hLe, h2⟩ := ite_err_eq_ok h1
    have ⟨hCap, h3⟩ := ite_err_eq_ok h2
    rw [ite_bool_false hLe, ite_bool_false hCap]
    cases hZ : Nat.beq lay.size 0 with
    | true =>
      rw [hZ, ite_bool_true rfl] at h3
      rw [ite_bool_true rfl]
      exact h3
    | false =>
      rw [hZ, ite_bool_false rfl] at h3
      rw [ite_bool_false rfl]
      cases hC : Nat.beq cap.toNat 0 with
      | true =>
        rw [hC, ite_bool_true rfl] at h3
        rw [ite_bool_true rfl]
        exact h3
      | false =>
        rw [hC, ite_bool_false rfl] at h3
        rw [ite_bool_false rfl]
        cases hAid : p.allocId with
        | none => rw [hAid] at h3; cases h3
        | some aid =>
          rw [hAid] at h3
          dsimp only at h3
          dsimp only
          cases hFind : findAllocation aid m.allocations with
          | none => rw [hFind] at h3; dsimp only at h3; cases h3
          | some a =>
            rw [hFind] at h3
            dsimp only at h3
            dsimp only
            have ⟨hG, h4⟩ := ite_err_eq_ok h3
            have ⟨_, h5⟩ := ite_err_eq_ok h4
            rw [ite_bool_false hG,
              ite_bool_false
                (rfl : (false && !Mutability.beq a.mutability .mut) = false)]
            exact h5

/-- Weaken mutable `ownedHeapBufValidInMem` to shared mode. -/
theorem ownedHeapBufValidInMem_shared_of_mut {m : MemoryState} {elem : MirTy}
    {p : PtrVal} {cap len : UInt64}
    (h : ownedHeapBufValidInMem m true elem p cap len = .ok ()) :
    ownedHeapBufValidInMem m false elem p cap len = .ok () := by
  unfold ownedHeapBufValidInMem at h
  unfold ownedHeapBufValidInMem
  cases hB : heapBufValidInMem m true elem p cap len with
  | error k => rw [hB] at h; cases h
  | ok u =>
    rw [hB] at h
    rw [heapBufValidInMem_shared_of_mut hB]
    exact h

/-- Weaken mutable `boxPointeeValidInMem` to shared mode. -/
theorem boxPointeeValidInMem_shared_of_mut {m : MemoryState} {pt : MirTy}
    {p : PtrVal} {optLen : Option UInt64}
    (h : boxPointeeValidInMem m true pt p optLen = .ok ()) :
    boxPointeeValidInMem m false pt p optLen = .ok () := by
  unfold boxPointeeValidInMem at h
  unfold boxPointeeValidInMem
  cases pt with
  | slice elem =>
    cases optLen with
    | none =>
      dsimp only at h
      have ⟨hU, _⟩ := ite_err_eq_ok h
      cases hU
    | some len =>
      dsimp only at h
      dsimp only
      exact ownedHeapBufValidInMem_shared_of_mut h
  | int _ _ | bool | char | ordering | unit | tuple _ | enum _
  | unsupported | ref _ _ | rawPtr _ _ | rangeTo _ | rangeFrom _
  | array _ _ | never | option _ | range _ | vec _ | box _
  | struct_ _ _ | str | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
    cases optLen with
    | none =>
      dsimp only at h
      dsimp only
      have ⟨hU, h1⟩ := ite_err_eq_ok h
      rw [ite_bool_false hU]
      exact ownedHeapBufValidInMem_shared_of_mut h1
    | some len => cases h

/-- `recAllValsV2` is monotone in its check. -/
theorem recAllValsV2_mono
    {f g : List AllocId → Val → Except FaultKind (List AllocId)}
    (hfg : ∀ vis v r, f vis v = .ok r → g vis v = .ok r) :
    ∀ vis vs r, recAllValsV2 f vis vs = .ok r → recAllValsV2 g vis vs = .ok r
  | _, [], _, h => h
  | vis, v :: vs, r, h => by
    dsimp only [recAllValsV2] at h
    dsimp only [recAllValsV2]
    cases hf : f vis v with
    | error k => rw [hf] at h; cases h
    | ok vis' =>
      rw [hf] at h
      rw [hfg vis v vis' hf]
      exact recAllValsV2_mono hfg vis' vs r h

/-- Weaken a mutable `recEnterBufV2` to shared mode, given the same
weakening for the walk it hands the buffer's elements to. -/
theorem recEnterBufV2_shared_of_mut {m : MemoryState}
    {hT hF : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    (hRec : ∀ vis t v r, hT vis t v = .ok r → hF vis t v = .ok r)
    {vis : List AllocId} {elem : MirTy} {p : PtrVal} {cap len : UInt64}
    {r : List AllocId}
    (h : recEnterBufV2 m true hT vis elem p cap len = .ok r) :
    recEnterBufV2 m false hF vis elem p cap len = .ok r := by
  have hBody : ∀ vis' : List AllocId,
      (match ownedHeapBufValidInMem m true elem p cap len with
       | Except.error k => Except.error k
       | Except.ok () =>
         if !tyHasHeapHandleV2 elem then
           Except.ok vis'
         else
           match heapElemsOfV2 m elem p len.toNat with
           | Except.error k => Except.error k
           | Except.ok vs => recAllValsV2 (fun vs' v => hT vs' elem v) vis' vs) =
        Except.ok r →
      (match ownedHeapBufValidInMem m false elem p cap len with
       | Except.error k => Except.error k
       | Except.ok () =>
         if !tyHasHeapHandleV2 elem then
           Except.ok vis'
         else
           match heapElemsOfV2 m elem p len.toNat with
           | Except.error k => Except.error k
           | Except.ok vs => recAllValsV2 (fun vs' v => hF vs' elem v) vis' vs) =
        Except.ok r := by
    intro vis' hIn
    cases hB : ownedHeapBufValidInMem m true elem p cap len with
    | error k => rw [hB] at hIn; cases hIn
    | ok u =>
      cases u
      rw [hB] at hIn
      rw [ownedHeapBufValidInMem_shared_of_mut hB]
      dsimp only at hIn
      dsimp only
      cases hH : tyHasHeapHandleV2 elem with
      | false =>
        rw [hH, ite_bool_true (rfl : (!false) = true)] at hIn
        rw [ite_bool_true (rfl : (!false) = true)]
        exact hIn
      | true =>
        rw [hH, ite_bool_false (rfl : (!true) = false)] at hIn
        rw [ite_bool_false (rfl : (!true) = false)]
        cases hE : heapElemsOfV2 m elem p len.toNat with
        | error k => rw [hE] at hIn; cases hIn
        | ok vs =>
          rw [hE] at hIn
          exact recAllValsV2_mono (fun vis v r hv => hRec vis elem v r hv)
            vis' vs r hIn
  unfold recEnterBufV2 at h
  unfold recEnterBufV2
  dsimp only at h
  dsimp only
  cases hPid : p.allocId with
  | none =>
    rw [hPid] at h
    dsimp only at h
    dsimp only
    exact hBody vis h
  | some aid =>
    rw [hPid] at h
    dsimp only at h
    dsimp only
    cases hC : allocIdListContains aid vis with
    | true =>
      rw [hC] at h
      cases h
    | false =>
      rw [hC] at h
      exact hBody (aid :: vis) h

mutual
  /-- Weaken a mutable `recOwnedWalkV2` to shared mode, given the same
  weakening for the walk it hands heap buffers to. -/
  theorem recOwnedWalkV2_shared_of_mut {m : MemoryState}
      {hT hF : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hRec : ∀ vis t v r, hT vis t v = .ok r → hF vis t v = .ok r) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (ty : MirTy)
        (v : Val) (r : List AllocId),
        recOwnedWalkV2 m true hT self vis ty v = .ok r →
        recOwnedWalkV2 m false hF self vis ty v = .ok r
    | _, vis, .recAdt j defn, v, r, h =>
      recOwnedWalkV2_shared_of_mut hRec (some (j, defn)) vis defn v r h
    | self, vis, .vec e, v, r, h => by
      cases v with
      | vec p cap len =>
        dsimp only [recOwnedWalkV2] at h
        dsimp only [recOwnedWalkV2]
        cases hR : recResolveV2 self e with
        | none => rw [hR] at h; cases h
        | some e' =>
          rw [hR] at h
          cases hCap : Nat.blt cap.toNat isizeMaxBytes with
          | false => rw [hCap] at h; cases h
          | true =>
            rw [hCap] at h
            exact recEnterBufV2_shared_of_mut hRec h
      | _ => cases h
    | self, vis, .box (.slice e), .boxPtr p (some len), r, h => by
      dsimp only [recOwnedWalkV2] at h
      dsimp only [recOwnedWalkV2]
      cases hR : recResolveV2 self e with
      | none => rw [hR] at h; cases h
      | some e' =>
        rw [hR] at h
        exact recEnterBufV2_shared_of_mut hRec h
    | _, _, .box (.int _ _), .boxPtr _ (some _), _, h
    | _, _, .box .bool, .boxPtr _ (some _), _, h
    | _, _, .box .char, .boxPtr _ (some _), _, h
    | _, _, .box .ordering, .boxPtr _ (some _), _, h
    | _, _, .box .unit, .boxPtr _ (some _), _, h
    | _, _, .box .never, .boxPtr _ (some _), _, h
    | _, _, .box (.enum _), .boxPtr _ (some _), _, h
    | _, _, .box (.tuple _), .boxPtr _ (some _), _, h
    | _, _, .box (.ref _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.rawPtr _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.array _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.vec _), .boxPtr _ (some _), _, h
    | _, _, .box (.box _), .boxPtr _ (some _), _, h
    | _, _, .box (.rangeTo _), .boxPtr _ (some _), _, h
    | _, _, .box (.rangeFrom _), .boxPtr _ (some _), _, h
    | _, _, .box (.range _), .boxPtr _ (some _), _, h
    | _, _, .box (.option _), .boxPtr _ (some _), _, h
    | _, _, .box (.struct_ _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.recAdt _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.recSelf _), .boxPtr _ (some _), _, h
    | _, _, .box (.adtEnum _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.nonZero _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.float _), .boxPtr _ (some _), _, h
    | _, _, .box (.dynTrait _), .boxPtr _ (some _), _, h
    | _, _, .box (.dynMetadata _), .boxPtr _ (some _), _, h
    | _, _, .box .fmtFormatter, .boxPtr _ (some _), _, h
    | _, _, .box (.fnDef _), .boxPtr _ (some _), _, h
    | _, _, .box (.fnPtr _), .boxPtr _ (some _), _, h
    | _, _, .box (.union_ _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.unsafeCell _), .boxPtr _ (some _), _, h
    | _, _, .box (.atomic _), .boxPtr _ (some _), _, h
    | _, _, .box .unsupported, .boxPtr _ (some _), _, h => by
      cases h
    | self, vis, .box pt, .boxPtr p none, r, h => by
      cases pt <;>
      (dsimp only [recOwnedWalkV2] at h
       dsimp only [recOwnedWalkV2]
       cases hR : recResolveV2 self _ with
       | none => rw [hR] at h; cases h
       | some pt' =>
         rw [hR] at h
         dsimp only at h
         dsimp only
         have ⟨hU, h⟩ := ite_err_eq_ok h
         rw [ite_bool_false hU]
         exact recEnterBufV2_shared_of_mut hRec h)
    | _, _, .box pt, .scalar _, _, h
    | _, _, .box pt, .bool _, _, h
    | _, _, .box pt, .char _, _, h
    | _, _, .box pt, .ordering _, _, h
    | _, _, .box pt, .unit, _, h
    | _, _, .box pt, .enumVal _ _, _, h
    | _, _, .box pt, .ptr _, _, h
    | _, _, .box pt, .slicePtr _ _, _, h
    | _, _, .box pt, .dynPtr _ _, _, h
    | _, _, .box pt, .dynMeta _, _, h
    | _, _, .box pt, .rangeTo _, _, h
    | _, _, .box pt, .rangeFrom _, _, h
    | _, _, .box pt, .range _ _, _, h
    | _, _, .box pt, .tuple _, _, h
    | _, _, .box pt, .array _, _, h
    | _, _, .box pt, .bytes _, _, h
    | _, _, .box pt, .optionVal _, _, h
    | _, _, .box pt, .vec _ _ _, _, h
    | _, _, .box pt, .adtVal _ _, _, h => by
      cases pt <;> cases h
    | self, vis, .struct_ _ fs, v, r, h => by
      cases v with
      | tuple vs =>
        exact recOwnedWalkListV2_shared_of_mut hRec self vis fs vs r h
      | _ => cases h
    | self, vis, .tuple fs, v, r, h => by
      cases v with
      | tuple vs =>
        exact recOwnedWalkListV2_shared_of_mut hRec self vis fs vs r h
      | _ => cases h
    | self, vis, .option inner, v, r, h => by
      cases v with
      | optionVal o =>
        cases o with
        | none => exact h
        | some iv =>
          exact recOwnedWalkV2_shared_of_mut hRec self vis inner iv r h
      | _ => cases h
    | self, vis, .array elem n, v, r, h => by
      cases v with
      | array vs =>
        dsimp only [recOwnedWalkV2] at h
        dsimp only [recOwnedWalkV2]
        cases hR : recResolveV2 self elem with
        | none => rw [hR] at h; cases h
        | some _ =>
          rw [hR] at h
          dsimp only at h
          dsimp only
          cases hL : Nat.beq vs.length n with
          | false =>
            rw [hL, ite_bool_true (rfl : (!false) = true)] at h
            cases h
          | true =>
            rw [hL, ite_bool_false (rfl : (!true) = false)] at h
            rw [ite_bool_false (rfl : (!true) = false)]
            exact recAllValsV2_mono
              (fun vis' v r hv =>
                recOwnedWalkV2_shared_of_mut hRec self vis' elem v r hv)
              vis vs r h
      | _ => cases h
    | self, vis, .adtEnum _ ts, v, r, h => by
      cases v with
      | adtVal i p =>
        exact recOwnedWalkNthV2_shared_of_mut hRec self vis p i ts r h
      | _ => cases h
    | self, vis, .unsafeCell inner, v, r, h =>
      recOwnedWalkV2_shared_of_mut hRec self vis inner v r h
    | self, vis, .atomic inner, v, r, h =>
      recOwnedWalkV2_shared_of_mut hRec self vis inner v r h
    | _, _, .recSelf _, _, _, h => by cases h
    | _, _, .int _ _, v, _, h | _, _, .nonZero _ _, v, _, h | _, _, .float _, v, _, h | _, _, .simd _ _ _, v, _, h | _, _, .fnDef _, v, _, h | _, _, .fnPtr _, v, _, h | _, _, .union_ _ _, v, _, h | _, _, .bool, v, _, h | _, _, .char, v, _, h
    | _, _, .ordering, v, _, h | _, _, .unit, v, _, h
    | _, _, .never, v, _, h | _, _, .enum _, v, _, h
    | _, _, .ref _ _, v, _, h | _, _, .rawPtr _ _, v, _, h
    | _, _, .nonNull _, v, _, h
    | _, _, .slice _, v, _, h
    | _, _, .rangeTo _, v, _, h | _, _, .rangeFrom _, v, _, h
    | _, _, .range _, v, _, h | _, _, .unsupported, v, _, h
    | _, _, .dynTrait _, v, _, h | _, _, .dynMetadata _, v, _, h
    | _, _, .fmtFormatter, v, _, h
    | _, _, .str, v, _, h => by
      cases v <;> exact h

  /-- List form of `recOwnedWalkV2_shared_of_mut`. -/
  theorem recOwnedWalkListV2_shared_of_mut {m : MemoryState}
      {hT hF : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hRec : ∀ vis t v r, hT vis t v = .ok r → hF vis t v = .ok r) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (ts : List MirTy)
        (vs : List Val) (r : List AllocId),
        recOwnedWalkListV2 m true hT self vis ts vs = .ok r →
        recOwnedWalkListV2 m false hF self vis ts vs = .ok r
    | _, _, [], [], _, h => h
    | _, _, [], _ :: _, _, h => by cases h
    | _, _, _ :: _, [], _, h => by cases h
    | self, vis, t :: ts, v :: vs, r, h => by
      dsimp only [recOwnedWalkListV2] at h
      dsimp only [recOwnedWalkListV2]
      cases hW : recOwnedWalkV2 m true hT self vis t v with
      | error k => rw [hW] at h; cases h
      | ok vis' =>
        rw [hW] at h
        rw [recOwnedWalkV2_shared_of_mut hRec self vis t v vis' hW]
        exact recOwnedWalkListV2_shared_of_mut hRec self vis' ts vs r h

  /-- Variant form of `recOwnedWalkV2_shared_of_mut`. -/
  theorem recOwnedWalkNthV2_shared_of_mut {m : MemoryState}
      {hT hF : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hRec : ∀ vis t v r, hT vis t v = .ok r → hF vis t v = .ok r) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (p : Val)
        (i : Nat) (ts : List MirTy) (r : List AllocId),
        recOwnedWalkNthV2 m true hT self vis p i ts = .ok r →
        recOwnedWalkNthV2 m false hF self vis p i ts = .ok r
    | _, _, _, _, [], _, h => by cases h
    | self, vis, p, 0, t :: _, r, h =>
      recOwnedWalkV2_shared_of_mut hRec self vis t p r h
    | self, vis, p, i + 1, _ :: ts, r, h =>
      recOwnedWalkNthV2_shared_of_mut hRec self vis p i ts r h
end

/-- Weaken a mutable fuelled `recOwnedValidAtV2` to shared mode. -/
theorem recOwnedValidAtV2_shared_of_mut {m : MemoryState} :
    ∀ (fuel : Nat) (vis : List AllocId) (ty : MirTy) (v : Val)
      (r : List AllocId),
      recOwnedValidAtV2 m true fuel vis ty v = .ok r →
      recOwnedValidAtV2 m false fuel vis ty v = .ok r
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, vis, ty, v, r, h =>
    recOwnedWalkV2_shared_of_mut
      (fun vis' t' v' r' hv =>
        recOwnedValidAtV2_shared_of_mut fuel vis' t' v' r' hv)
      none vis ty v r h

/-- Weaken mutable `recOwnedValidFromV2` to shared mode. -/
theorem recOwnedValidFromV2_shared_of_mut {m : MemoryState}
    {vis : List AllocId} {ty : MirTy} {v : Val}
    (h : recOwnedValidFromV2 m true vis ty v = .ok ()) :
    recOwnedValidFromV2 m false vis ty v = .ok () := by
  unfold recOwnedValidFromV2 at h
  unfold recOwnedValidFromV2
  cases hA : recOwnedValidAtV2 m true (m.allocations.length + 2) vis ty v with
  | error k => rw [hA] at h; cases h
  | ok r =>
    rw [recOwnedValidAtV2_shared_of_mut _ _ _ _ _ hA]

/-- Weaken mutable `recOwnedValidV2` to shared mode. -/
theorem recOwnedValidV2_shared_of_mut {m : MemoryState} {ty : MirTy}
    {v : Val} (h : recOwnedValidV2 m true ty v = .ok ()) :
    recOwnedValidV2 m false ty v = .ok () := by
  unfold recOwnedValidV2 at h
  unfold recOwnedValidV2
  cases hA : recOwnedValidAtV2 m true (m.allocations.length + 2) [] ty v with
  | error k => rw [hA] at h; cases h
  | ok r =>
    rw [recOwnedValidAtV2_shared_of_mut _ _ _ _ _ hA]

/-- Weaken mutable `ownedValidInMem` to shared mode. -/
theorem ownedValidInMem_shared_of_mut {m : MemoryState} (ty : MirTy)
    (v : Val) (h : ownedValidInMem m true ty v = .ok ()) :
    ownedValidInMem m false ty v = .ok () :=
  recOwnedValidV2_shared_of_mut h

end Anneal.MirWp

end
