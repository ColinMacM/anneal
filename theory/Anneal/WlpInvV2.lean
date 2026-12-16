-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.WlpStepV2

public section

namespace Anneal.WlpInvV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.WlpStepV2

/-!
# Inversion Lemmas for Profile v2 Evaluation (`Anneal.WlpInvV2`)

The partial-correctness step rules of `Anneal.WlpStepV2` hand their
continuations hypotheses of the form `evalRvalueV2 … = .ok (v, l1, m1)` and
`writePlaceDestV2 … = .ok (l2, m2)`. Most lemmas below invert one such
hypothesis: given that an evaluation succeeded, they state the resulting
locals and memory, and the value where the inputs determine it. None of them
proves that an evaluation succeeds; a failing evaluation is a fault, which
partial correctness accepts. The file also provides `WlpV2` step rules for
the `storageLive`, `storageDead` and `placeMention` statements and the
`drop` terminator.
-/

/-! ## List Updates -/

/-- An update at index `k` keeps every slot that satisfies `P` satisfying
`P`, provided the new element does. -/
theorem getElem?_setElem?_pres {α : Type} {P : α → Prop} {a b : α}
    (hb : P b) :
    ∀ {l l1 : List α} {j k : Nat},
      Trusted.MirSemantics.getElem? l j = some a → P a →
      Trusted.MirSemantics.setElem? l k b = some l1 →
      ∃ c, Trusted.MirSemantics.getElem? l1 j = some c ∧ P c
  | [], _, _, _, hG, _, _ => by cases hG
  | _ :: _, _, 0, 0, hG, ha, hS => by
    cases hS
    exact ⟨b, rfl, hb⟩
  | _ :: xs, _, j + 1, 0, hG, ha, hS => by
    cases hS
    exact ⟨a, hG, ha⟩
  | x :: xs, l1, j, k + 1, hG, ha, hS => by
    unfold Trusted.MirSemantics.setElem? at hS
    cases hR : Trusted.MirSemantics.setElem? xs k b with
    | none =>
      rw [hR] at hS
      cases hS
    | some xs' =>
      rw [hR] at hS
      cases hS
      cases j with
      | zero =>
        cases hG
        exact ⟨a, rfl, ha⟩
      | succ j =>
        exact getElem?_setElem?_pres hb (l := xs) (l1 := xs') (j := j)
          (k := k) hG ha hR

/-- An update at index `k` leaves every other index unchanged. -/
theorem getElem?_setElem?_ne {α : Type} {a b : α} :
    ∀ {l l1 : List α} {k j : Nat}, Nat.beq k j = false →
      Trusted.MirSemantics.setElem? l k b = some l1 →
      Trusted.MirSemantics.getElem? l j = some a →
      Trusted.MirSemantics.getElem? l1 j = some a
  | [], _, _, _, _, hS, _ => by cases hS
  | _ :: _, _, 0, 0, hNe, _, _ => by cases hNe
  | _ :: xs, _, 0, j + 1, _, hS, hG => by
    cases hS
    exact hG
  | x :: xs, l1, k + 1, j, hNe, hS, hG => by
    unfold Trusted.MirSemantics.setElem? at hS
    cases hR : Trusted.MirSemantics.setElem? xs k b with
    | none =>
      rw [hR] at hS
      cases hS
    | some xs' =>
      rw [hR] at hS
      cases hS
      cases j with
      | zero => exact hG
      | succ j =>
        exact getElem?_setElem?_ne (l := xs) (l1 := xs') (k := k) (j := j)
          hNe hR hG

/-! ## Operands -/

/-- A copy of an unprojected immediate local reads the slot's value and
changes nothing. -/
theorem evalOperandToSlotV2_copy_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {x : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate x))
    (h : evalOperandToSlotV2 bl l m (.copy ⟨k, []⟩) = .ok (t, o, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧ o = x ∧ l1 = l ∧
      m1 = m := by
  unfold evalOperandToSlotV2 readPlaceV2 at h
  dsimp only at h
  rw [hSlot] at h
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none =>
    rw [hTy] at h
    cases h
  | some tyk =>
    rw [hTy] at h
    dsimp only at h
    cases hS : isSupportedV2LocalTy tyk with
    | false =>
      rw [hS] at h
      cases h
    | true =>
      rw [hS] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- A move out of an unprojected immediate local reads the slot's value and
resets the slot to `liveUninitSlot`. -/
theorem evalOperandToSlotV2_move_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {x : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate x))
    (h : evalOperandToSlotV2 bl l m (.move ⟨k, []⟩) = .ok (t, o, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧ o = x ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot t) = some l1 ∧
      m1 = m := by
  unfold evalOperandToSlotV2 readPlaceV2 at h
  dsimp only at h
  rw [hSlot] at h
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none =>
    rw [hTy] at h
    cases h
  | some tyk =>
    rw [hTy] at h
    dsimp only at h
    cases hS : isSupportedV2LocalTy tyk with
    | false =>
      rw [hS] at h
      cases h
    | true =>
      rw [hS] at h
      cases hSet : Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk)
        with
      | none =>
        rw [hSet] at h
        cases h
      | some l' =>
        rw [hSet] at h
        cases h
        exact ⟨rfl, rfl, hSet, rfl⟩

/-- A scalar constant evaluates with `evalConstLitV2` and changes nothing. -/
theorem evalOperandToSlotV2_const_scalar {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {c : ConstOperand}
    {bits : BitVec 128} {t : MirTy} {o : Option Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (hLit : c.lit = .scalar bits)
    (h : evalOperandToSlotV2 bl l m (.constant c) = .ok (t, o, l1, m1)) :
    ∃ v, evalConstLitV2 c.ty c.lit = .ok v ∧ t = c.ty ∧ o = some v ∧
      l1 = l ∧ m1 = m := by
  cases c with
  | mk cty clit =>
    dsimp only at hLit
    dsimp only
    subst hLit
    cases cty with
    | nonZero w s =>
      unfold evalOperandToSlotV2 at h
      dsimp only at h
      cases hC : evalConstLitV2 (.nonZero w s) (.scalar bits) with
      | error e =>
        rw [hC] at h
        cases h
      | ok v =>
        rw [hC] at h
        cases h
        exact ⟨v, rfl, rfl, rfl, rfl, rfl⟩
    | float w =>
      unfold evalOperandToSlotV2 at h
      dsimp only at h
      cases hC : evalConstLitV2 (.float w) (.scalar bits) with
      | error e =>
        rw [hC] at h
        cases h
      | ok v =>
        rw [hC] at h
        cases h
        exact ⟨v, rfl, rfl, rfl, rfl, rfl⟩
    | fnPtr id =>
      unfold evalOperandToSlotV2 at h
      dsimp only at h
      cases hC : evalConstLitV2 (.fnPtr id) (.scalar bits) with
      | error e =>
        rw [hC] at h
        cases h
      | ok v =>
        rw [hC] at h
        cases h
        exact ⟨v, rfl, rfl, rfl, rfl, rfl⟩
    | _ =>
      unfold evalOperandToSlotV2 at h
      dsimp only at h
      cases hC : evalConstLit _ (.scalar bits) with
      | error e =>
        rw [hC] at h
        cases h
      | ok v =>
        rw [hC] at h
        cases h
        exact ⟨v, by unfold evalConstLitV2; dsimp only; exact hC, rfl, rfl, rfl, rfl⟩

/-- The unit constant `()` evaluates to `.unit` and changes nothing. -/
theorem evalOperandToSlotV2_const_unit {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {c : ConstOperand} {t : MirTy}
    {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : c.ty = .unit) (hLit : c.lit = .zeroSized)
    (h : evalOperandToSlotV2 bl l m (.constant c) = .ok (t, o, l1, m1)) :
    t = .unit ∧ o = some .unit ∧ l1 = l ∧ m1 = m := by
  unfold evalOperandToSlotV2 at h
  dsimp only at h
  rw [hLit, hTy] at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A successful primitive operand evaluation is a successful slot read of an
initialized value. -/
theorem evalPrimitiveOperandV2_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {op : Operand} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (h : evalPrimitiveOperandV2 bl l m op = .ok (v, l1, m1)) :
    ∃ t, evalOperandToSlotV2 bl l m op = .ok (t, some v, l1, m1) := by
  unfold evalPrimitiveOperandV2 at h
  cases hO : evalOperandToSlotV2 bl l m op with
  | error e =>
    rw [hO] at h
    cases h
  | ok r =>
    rw [hO] at h
    cases r with
    | mk t r2 =>
      cases r2 with
      | mk o r3 =>
        cases r3 with
        | mk la ma =>
          dsimp only at h
          cases hP : isPrimitiveReadableTy t with
          | false =>
            rw [hP] at h
            cases h
          | true =>
            rw [hP] at h
            cases o with
            | none => cases h
            | some w =>
              cases h
              exact ⟨t, rfl⟩

/-- A primitive copy of an unprojected immediate local. -/
theorem evalPrimitiveOperandV2_copy_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {x : Val}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalPrimitiveOperandV2 bl l m (.copy ⟨k, []⟩) = .ok (v, l1, m1)) :
    v = x ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalPrimitiveOperandV2_inv h
  let ⟨_, hv, hl, hm⟩ := evalOperandToSlotV2_copy_imm hSlot hO
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-- A primitive move out of an unprojected immediate local. -/
theorem evalPrimitiveOperandV2_move_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {tyk : MirTy}
    {x : Val} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some tyk)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalPrimitiveOperandV2 bl l m (.move ⟨k, []⟩) = .ok (v, l1, m1)) :
    v = x ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      m1 = m := by
  let ⟨_, hO⟩ := evalPrimitiveOperandV2_inv h
  let ⟨hT, hv, hl, hm⟩ := evalOperandToSlotV2_move_imm hSlot hO
  rw [hTy] at hT
  injection hT with hT
  subst hT
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-- A primitive scalar constant. -/
theorem evalPrimitiveOperandV2_const_scalar {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {c : ConstOperand}
    {bits : BitVec 128} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hLit : c.lit = .scalar bits)
    (h : evalPrimitiveOperandV2 bl l m (.constant c) = .ok (v, l1, m1)) :
    evalConstLitV2 c.ty c.lit = .ok v ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalPrimitiveOperandV2_inv h
  let ⟨w, hC, _, hv, hl, hm⟩ := evalOperandToSlotV2_const_scalar hLit hO
  injection hv with hv
  subst hv
  exact ⟨hC, hl, hm⟩

/-! ## `use` -/

/-- A successful `use` is a successful slot read of an initialized value. -/
theorem evalRvalueV2_use_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {op : Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.use op) = .ok (v, l1, m1)) :
    ∃ t, evalOperandToSlotV2 bl l m op = .ok (t, some v, l1, m1) := by
  unfold evalRvalueV2 at h
  dsimp only at h
  cases hO : evalOperandToSlotV2 bl l m op with
  | error e =>
    rw [hO] at h
    cases h
  | ok r =>
    rw [hO] at h
    cases r with
    | mk t r2 =>
      cases r2 with
      | mk o r3 =>
        cases r3 with
        | mk la ma =>
          dsimp only at h
          cases hB : MirTy.beq t ty with
          | false =>
            rw [hB] at h
            cases h
          | true =>
            rw [hB] at h
            cases o with
            | none => cases h
            | some w =>
              cases h
              exact ⟨t, rfl⟩

/-- `use (copy _k)` of an immediate local: the slot's value, nothing
changed. -/
theorem evalRvalueV2_use_copy_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {k : LocalId} {x : Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty (.use (.copy ⟨k, []⟩)) = .ok (v, l1, m1)) :
    v = x ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  let ⟨_, hv, hl, hm⟩ := evalOperandToSlotV2_copy_imm hSlot hO
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-- `use (move _k)` of an immediate local: the slot's value, and the slot
reset to `liveUninitSlot`. -/
theorem evalRvalueV2_use_move_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {k : LocalId} {tyk : MirTy} {x : Val}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some tyk)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty (.use (.move ⟨k, []⟩)) = .ok (v, l1, m1)) :
    v = x ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      m1 = m := by
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  let ⟨hT, hv, hl, hm⟩ := evalOperandToSlotV2_move_imm hSlot hO
  rw [hTy] at hT
  injection hT with hT
  subst hT
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-- `use` of a scalar constant. -/
theorem evalRvalueV2_use_const_scalar {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {c : ConstOperand}
    {bits : BitVec 128} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hLit : c.lit = .scalar bits)
    (h : evalRvalueV2 bl l m ty (.use (.constant c)) = .ok (v, l1, m1)) :
    evalConstLitV2 c.ty c.lit = .ok v ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  let ⟨w, hC, _, hv, hl, hm⟩ := evalOperandToSlotV2_const_scalar hLit hO
  injection hv with hv
  subst hv
  exact ⟨hC, hl, hm⟩

/-- `use` of the unit constant `()`. -/
theorem evalRvalueV2_use_const_unit {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {c : ConstOperand}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : c.ty = .unit) (hLit : c.lit = .zeroSized)
    (h : evalRvalueV2 bl l m ty (.use (.constant c)) = .ok (v, l1, m1)) :
    v = .unit ∧ l1 = l ∧ m1 = m := by
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  let ⟨_, hv, hl, hm⟩ := evalOperandToSlotV2_const_unit hTy hLit hO
  injection hv with hv
  exact ⟨hv, hl, hm⟩

/-! ## Destination Writes -/

/-- A write to an unprojected immediate local replaces the slot. -/
theorem writePlaceDestV2_local_imm {l : List LocalSlot} {m : MemoryState}
    {k : LocalId} {ty : MirTy} {v : Val} {x : Option Val}
    {l2 : List LocalSlot} {m2 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate x))
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    m2 = m ∧
      Trusted.MirSemantics.setElem? l k (.immediate (some v)) = some l2 ∧
      checkValV2 v ty = true := by
  unfold writePlaceDestV2 at h
  cases hC : checkValV2 v ty with
  | false =>
    rw [hC] at h
    cases h
  | true =>
    rw [hC] at h
    dsimp only at h
    rw [hSlot] at h
    dsimp only at h
    cases hSet : Trusted.MirSemantics.setElem? l k (.immediate (some v)) with
    | none =>
      rw [hSet] at h
      cases h
    | some l' =>
      rw [hSet] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- A write to an unprojected partially moved tuple local replaces the
slot. -/
theorem writePlaceDestV2_local_partial {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {ty : MirTy} {v : Val}
    {fs : List (Option Val)} {l2 : List LocalSlot} {m2 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    m2 = m ∧
      Trusted.MirSemantics.setElem? l k (.immediate (some v)) = some l2 ∧
      checkValV2 v ty = true := by
  unfold writePlaceDestV2 at h
  cases hC : checkValV2 v ty with
  | false =>
    rw [hC] at h
    cases h
  | true =>
    rw [hC] at h
    dsimp only at h
    rw [hSlot] at h
    dsimp only at h
    cases hSet : Trusted.MirSemantics.setElem? l k (.immediate (some v)) with
    | none =>
      rw [hSet] at h
      cases h
    | some l' =>
      rw [hSet] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- A write to an unprojected moved-enum-discriminant local replaces the
slot. -/
theorem writePlaceDestV2_local_moved {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {ty : MirTy} {v : Val}
    {vi : Nat} {l2 : List LocalSlot} {m2 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.movedEnumDiscr vi))
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    m2 = m ∧
      Trusted.MirSemantics.setElem? l k (.immediate (some v)) = some l2 ∧
      checkValV2 v ty = true := by
  unfold writePlaceDestV2 at h
  cases hC : checkValV2 v ty with
  | false =>
    rw [hC] at h
    cases h
  | true =>
    rw [hC] at h
    dsimp only at h
    rw [hSlot] at h
    dsimp only at h
    cases hSet : Trusted.MirSemantics.setElem? l k (.immediate (some v)) with
    | none =>
      rw [hSet] at h
      cases h
    | some l' =>
      rw [hSet] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- A write to an unprojected in-memory local stores to its place. -/
theorem writePlaceDestV2_local_indirect {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {ty : MirTy} {v : Val} {mp : MemPlace}
    {l2 : List LocalSlot} {m2 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    l2 = l ∧ storeIndirectV2 m ty mp v = .ok m2 := by
  unfold writePlaceDestV2 at h
  cases hC : checkValV2 v ty with
  | false =>
    rw [hC] at h
    cases h
  | true =>
    rw [hC] at h
    dsimp only at h
    rw [hSlot] at h
    dsimp only at h
    cases hSt : storeIndirectV2 m ty mp v with
    | error e =>
      rw [hSt] at h
      cases h
    | ok m' =>
      rw [hSt] at h
      cases h
      exact ⟨rfl, rfl⟩

/-! ## Binary Operations -/

/-- A successful float binary comparison evaluates both operands as
initialized slots left to right with a float LHS type. -/
theorem evalFloatBinOpRvalueV2_slot_inv {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {a b : Operand} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalFloatBinOpRvalueV2 bl l m ty op a b = .ok (v, l1, m1)) :
    ∃ ta lw va la ma tb vb,
      floatWidthOfTy? ta = some lw ∧
      evalOperandToSlotV2 bl l m a = .ok (ta, some va, la, ma) ∧
      evalOperandToSlotV2 bl la ma b = .ok (tb, some vb, l1, m1) := by
  unfold evalFloatBinOpRvalueV2 at h
  cases hOp : isFloatCmpBinOp op with
  | false =>
    rw [hOp] at h
    cases h
  | true =>
    rw [hOp] at h
    cases hDst : MirTy.beq ty .bool with
    | false =>
      rw [hDst] at h
      cases h
    | true =>
      rw [hDst] at h
      rw [ite_bool_false (b := !true || !true) rfl] at h
      cases hA : evalOperandToSlotV2 bl l m a with
      | error e =>
        rw [hA] at h
        cases h
      | ok ra =>
        rw [hA] at h
        cases ra with
        | mk ta r2 =>
          cases r2 with
          | mk oa r3 =>
            cases r3 with
            | mk la ma =>
              dsimp only at h
              cases hFL : floatWidthOfTy? ta with
              | none =>
                rw [hFL] at h
                cases h
              | some lw =>
                rw [hFL] at h
                dsimp only at h
                cases oa with
                | none => cases h
                | some va =>
                  dsimp only at h
                  cases hB : evalOperandToSlotV2 bl la ma b with
                  | error e =>
                    rw [hB] at h
                    cases h
                  | ok rb =>
                    rw [hB] at h
                    cases rb with
                    | mk tb r4 =>
                      cases r4 with
                      | mk ob r5 =>
                        cases r5 with
                        | mk lb mb =>
                          dsimp only at h
                          cases hFR : floatWidthOfTy? tb with
                          | none =>
                            rw [hFR] at h
                            cases h
                          | some rw_ =>
                            rw [hFR] at h
                            dsimp only at h
                            cases hW : FloatWidth.beq lw rw_ with
                            | false =>
                              rw [hW] at h
                              cases h
                            | true =>
                              rw [hW] at h
                              rw [ite_bool_false (b := !true) rfl] at h
                              cases ob with
                              | none => cases h
                              | some vb =>
                                dsimp only at h
                                cases hC : evalFloatBinOp op lw va vb with
                                | error e =>
                                  rw [hC] at h
                                  cases h
                                | ok r =>
                                  rw [hC] at h
                                  cases h
                                  exact ⟨ta, lw, va, la, ma, tb, vb, hFL, rfl, hB⟩

/-- A successful provenance-free function-pointer comparison
(`evalFnPtrScalarCmpV2`) agrees with `evalBinOp`. -/
theorem evalFnPtrScalarCmpV2_ok_evalBinOp {op : BinOp} {va vb v : Val}
    (h : evalFnPtrScalarCmpV2 op va vb = .ok v) : evalBinOp op va vb = .ok v := by
  cases va <;> cases vb <;> first | exact h | cases h

/-- A successful function-pointer comparison evaluates both operands as
initialized `MirTy.fnPtr` slots left to right and applies `evalBinOp`. -/
theorem evalFnPtrCmpRvalueV2_inv {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {a b : Operand} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalFnPtrCmpRvalueV2 bl l m ty op a b = .ok (v, l1, m1)) :
    ∃ lid va la ma rid vb,
      evalOperandToSlotV2 bl l m a = .ok (.fnPtr lid, some va, la, ma) ∧
      evalOperandToSlotV2 bl la ma b = .ok (.fnPtr rid, some vb, l1, m1) ∧
      evalBinOp op va vb = .ok v := by
  unfold evalFnPtrCmpRvalueV2 at h
  cases hChk : (!isFnPtrCmpOpV2 op || !MirTy.beq ty .bool) with
  | true => rw [hChk, ite_bool_true rfl] at h; cases h
  | false =>
    rw [hChk, ite_bool_false rfl] at h
    cases hA' : evalOperandToSlotV2 bl l m a with
    | error e => rw [hA'] at h; cases h
    | ok ra =>
      rw [hA'] at h
      cases ra with
      | mk tya r1 =>
        cases r1 with
        | mk optL r2 =>
          cases r2 with
          | mk la ma =>
            cases tya with
            | fnPtr lid =>
              cases optL with
              | none => cases h
              | some va =>
                dsimp only at h
                cases hB' : evalOperandToSlotV2 bl la ma b with
                | error e => rw [hB'] at h; cases h
                | ok rb =>
                  rw [hB'] at h
                  cases rb with
                  | mk tyb r3 =>
                    cases r3 with
                    | mk optR r4 =>
                      cases r4 with
                      | mk lb mb =>
                        cases tyb with
                        | fnPtr rid =>
                          cases optR with
                          | none => cases h
                          | some vb =>
                            dsimp only at h
                            cases hId : !Nat.beq lid rid with
                            | true => rw [hId, ite_bool_true rfl] at h; cases h
                            | false =>
                              rw [hId, ite_bool_false rfl] at h
                              cases hC : evalFnPtrScalarCmpV2 op va vb with
                              | error e => rw [hC] at h; cases h
                              | ok r =>
                                rw [hC] at h
                                cases h
                                exact ⟨lid, va, la, ma, rid, vb, rfl, hB',
                                  evalFnPtrScalarCmpV2_ok_evalBinOp hC⟩
                        | _ => cases h
            | _ => cases h

/-- `evalRvalueV2` on a non-`offset` binary operation is
`evalBinaryOpNonOffsetV2`. -/
theorem evalRvalueV2_binaryOp_eq {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {op : BinOp} {a b : Operand}
    (hop : op ≠ .offset) :
    evalRvalueV2 bl l m ty (.binaryOp op a b) =
      evalBinaryOpNonOffsetV2 bl l m ty op a b := by
  cases op <;> first
    | exact absurd rfl hop
    | rfl

/-- A successful non-`offset` binary operation (primitive, float comparison, or
function-pointer comparison) evaluates both operands as initialized slots left
to right. -/
theorem evalRvalueV2_binaryOp_slot_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {op : BinOp} {a b : Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .offset)
    (h : evalRvalueV2 bl l m ty (.binaryOp op a b) = .ok (v, l1, m1)) :
    ∃ ta va la ma tb vb,
      evalOperandToSlotV2 bl l m a = .ok (ta, some va, la, ma) ∧
      evalOperandToSlotV2 bl la ma b = .ok (tb, some vb, l1, m1) := by
  rw [evalRvalueV2_binaryOp_eq hop] at h
  unfold evalBinaryOpNonOffsetV2 at h
  cases hA : evalPrimitiveOperandV2 bl l m a with
  | error k =>
    cases k with
    | undefined =>
      rw [hA] at h
      cases h
    | unsupported =>
      rw [hA] at h
      dsimp only at h
      cases hF : evalFloatBinOpRvalueV2 bl l m ty op a b with
      | ok r =>
        rw [hF] at h
        dsimp only at h
        cases h
        let ⟨ta, _, va, la, ma, tb, vb, _, hSA, hSB⟩ :=
          evalFloatBinOpRvalueV2_slot_inv hF
        exact ⟨ta, va, la, ma, tb, vb, hSA, hSB⟩
      | error k' =>
        cases k' with
        | undefined =>
          rw [hF] at h
          cases h
        | unsupported =>
          rw [hF] at h
          dsimp only at h
          let ⟨lid, va, la, ma, rid, vb, hSA, hSB, _⟩ :=
            evalFnPtrCmpRvalueV2_inv h
          exact ⟨.fnPtr lid, va, la, ma, .fnPtr rid, vb, hSA, hSB⟩
  | ok ra =>
    rw [hA] at h
    cases ra with
    | mk va r2 =>
      cases r2 with
      | mk la ma =>
        dsimp only at h
        cases hB : evalPrimitiveOperandV2 bl la ma b with
        | error e =>
          rw [hB] at h
          cases h
        | ok rb =>
          rw [hB] at h
          cases rb with
          | mk vb r3 =>
            cases r3 with
            | mk lb mb =>
              dsimp only at h
              cases hC : evalBinOp op va vb with
              | error e =>
                rw [hC] at h
                cases h
              | ok r =>
                rw [hC] at h
                cases h
                let ⟨ta, hSA⟩ := evalPrimitiveOperandV2_inv hA
                let ⟨tb, hSB⟩ := evalPrimitiveOperandV2_inv hB
                exact ⟨ta, va, la, ma, tb, vb, hSA, hSB⟩

/-- A successful non-`offset` non-float binary operation evaluates both
operands as initialized slots, left to right, and applies `evalBinOp` (on
primitive or function-pointer operands). -/
theorem evalRvalueV2_binaryOp_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {op : BinOp} {a b : Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .offset)
    (hNonFloat : ∀ ta ov la ma,
      evalOperandToSlotV2 bl l m a = .ok (ta, ov, la, ma) →
      floatWidthOfTy? ta = none)
    (h : evalRvalueV2 bl l m ty (.binaryOp op a b) = .ok (v, l1, m1)) :
    ∃ tya va la ma tyb vb,
      evalOperandToSlotV2 bl l m a = .ok (tya, some va, la, ma) ∧
      evalOperandToSlotV2 bl la ma b = .ok (tyb, some vb, l1, m1) ∧
      evalBinOp op va vb = .ok v := by
  rw [evalRvalueV2_binaryOp_eq hop] at h
  unfold evalBinaryOpNonOffsetV2 at h
  cases hA : evalPrimitiveOperandV2 bl l m a with
  | error k =>
    cases k with
    | undefined =>
      rw [hA] at h
      cases h
    | unsupported =>
      rw [hA] at h
      dsimp only at h
      cases hF : evalFloatBinOpRvalueV2 bl l m ty op a b with
      | ok r =>
        let ⟨ta, _, va, la, ma, _, _, hFL, hSA, _⟩ :=
          evalFloatBinOpRvalueV2_slot_inv hF
        rw [hNonFloat ta (some va) la ma hSA] at hFL
        cases hFL
      | error k' =>
        cases k' with
        | undefined =>
          rw [hF] at h
          cases h
        | unsupported =>
          rw [hF] at h
          dsimp only at h
          let ⟨lid, va, la, ma, rid, vb, hSA, hSB, hC⟩ :=
            evalFnPtrCmpRvalueV2_inv h
          exact ⟨.fnPtr lid, va, la, ma, .fnPtr rid, vb, hSA, hSB, hC⟩
  | ok ra =>
    rw [hA] at h
    cases ra with
    | mk va r2 =>
      cases r2 with
      | mk la ma =>
        dsimp only at h
        cases hB : evalPrimitiveOperandV2 bl la ma b with
        | error e =>
          rw [hB] at h
          cases h
        | ok rb =>
          rw [hB] at h
          cases rb with
          | mk vb r3 =>
            cases r3 with
            | mk lb mb =>
              dsimp only at h
              cases hC : evalBinOp op va vb with
              | error e =>
                rw [hC] at h
                cases h
              | ok r =>
                rw [hC] at h
                cases h
                let ⟨tya, hA'⟩ := evalPrimitiveOperandV2_inv hA
                let ⟨tyb, hB'⟩ := evalPrimitiveOperandV2_inv hB
                exact ⟨tya, va, la, ma, tyb, vb, hA', hB', hC⟩

/-- `binaryOp op (move _a) (move _b)` on non-float immediate locals
`_a ≠ _b`. -/
theorem evalRvalueV2_binaryOp_move_move {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {ka kb : LocalId} {tya tyb : MirTy} {xa xb : Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .offset)
    (hTyA : Trusted.MirSemantics.getElem? bl ka = some tya)
    (hTyB : Trusted.MirSemantics.getElem? bl kb = some tyb)
    (hA : Trusted.MirSemantics.getElem? l ka = some (.immediate (some xa)))
    (hB : Trusted.MirSemantics.getElem? l kb = some (.immediate (some xb)))
    (hNe : Nat.beq ka kb = false)
    (hNotFloat : floatWidthOfTy? tya = none := by rfl)
    (h : evalRvalueV2 bl l m ty (.binaryOp op (.move ⟨ka, []⟩)
      (.move ⟨kb, []⟩)) = .ok (v, l1, m1)) :
    evalBinOp op xa xb = .ok v ∧ m1 = m ∧
      ∃ la, Trusted.MirSemantics.setElem? l ka (liveUninitSlot tya) =
          some la ∧
        Trusted.MirSemantics.setElem? la kb (liveUninitSlot tyb) =
          some l1 := by
  have hNF : ∀ ta ov la ma,
      evalOperandToSlotV2 bl l m (.move ⟨ka, []⟩) = .ok (ta, ov, la, ma) →
      floatWidthOfTy? ta = none := by
    intro ta ov la ma hSA
    let ⟨hT, _, _, _⟩ := evalOperandToSlotV2_move_imm hA hSA
    rw [hTyA] at hT
    cases hT
    exact hNotFloat
  let ⟨ta, va, la, ma, tb, vb, hEA, hEB, hC⟩ :=
    evalRvalueV2_binaryOp_inv hop hNF h
  let ⟨hTa, hOa, hla, hma⟩ := evalOperandToSlotV2_move_imm hA hEA
  rw [hTyA] at hTa; cases hTa; cases hOa; subst hma
  have hB' : Trusted.MirSemantics.getElem? la kb =
      some (.immediate (some xb)) :=
    getElem?_setElem?_ne hNe hla hB
  let ⟨hTb, hOb, hlb, hmb⟩ := evalOperandToSlotV2_move_imm hB' hEB
  rw [hTyB] at hTb; cases hTb; cases hOb; subst hmb
  exact ⟨hC, rfl, la, hla, hlb⟩

/-- `binaryOp op (copy _a) (const c)` on a non-float immediate local and a
scalar constant. -/
theorem evalRvalueV2_binaryOp_copy_const {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {ka : LocalId} {tya : MirTy} {xa : Val} {c : ConstOperand}
    {bits : BitVec 128} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hop : op ≠ .offset)
    (hTyA : Trusted.MirSemantics.getElem? bl ka = some tya)
    (hA : Trusted.MirSemantics.getElem? l ka = some (.immediate (some xa)))
    (hLit : c.lit = .scalar bits)
    (hNotFloat : floatWidthOfTy? tya = none := by rfl)
    (h : evalRvalueV2 bl l m ty (.binaryOp op (.copy ⟨ka, []⟩)
      (.constant c)) = .ok (v, l1, m1)) :
    ∃ vb, evalConstLitV2 c.ty c.lit = .ok vb ∧ evalBinOp op xa vb = .ok v ∧
      l1 = l ∧ m1 = m := by
  have hNF : ∀ ta ov la ma,
      evalOperandToSlotV2 bl l m (.copy ⟨ka, []⟩) = .ok (ta, ov, la, ma) →
      floatWidthOfTy? ta = none := by
    intro ta ov la ma hSA
    let ⟨hT, _, _, _⟩ := evalOperandToSlotV2_copy_imm hA hSA
    rw [hTyA] at hT
    cases hT
    exact hNotFloat
  let ⟨_, va, la, ma, _, vb, hEA, hEB, hC⟩ :=
    evalRvalueV2_binaryOp_inv hop hNF h
  let ⟨_, hOa, hla, hma⟩ := evalOperandToSlotV2_copy_imm hA hEA
  cases hOa; subst hla hma
  let ⟨vb', hK, _, hOb, hlb, hmb⟩ := evalOperandToSlotV2_const_scalar hLit hEB
  cases hOb
  exact ⟨vb, hK, hC, hlb, hmb⟩

/-- `binaryOp op (move _a) (const c)` on a non-float immediate local and a
scalar constant. -/
theorem evalRvalueV2_binaryOp_move_const {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {ka : LocalId} {tya : MirTy} {xa : Val} {c : ConstOperand}
    {bits : BitVec 128} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hop : op ≠ .offset)
    (hTyA : Trusted.MirSemantics.getElem? bl ka = some tya)
    (hA : Trusted.MirSemantics.getElem? l ka = some (.immediate (some xa)))
    (hLit : c.lit = .scalar bits)
    (hNotFloat : floatWidthOfTy? tya = none := by rfl)
    (h : evalRvalueV2 bl l m ty (.binaryOp op (.move ⟨ka, []⟩)
      (.constant c)) = .ok (v, l1, m1)) :
    ∃ vb, evalConstLitV2 c.ty c.lit = .ok vb ∧ evalBinOp op xa vb = .ok v ∧
      Trusted.MirSemantics.setElem? l ka (liveUninitSlot tya) = some l1 ∧
      m1 = m := by
  have hNF : ∀ ta ov la ma,
      evalOperandToSlotV2 bl l m (.move ⟨ka, []⟩) = .ok (ta, ov, la, ma) →
      floatWidthOfTy? ta = none := by
    intro ta ov la ma hSA
    let ⟨hT, _, _, _⟩ := evalOperandToSlotV2_move_imm hA hSA
    rw [hTyA] at hT
    cases hT
    exact hNotFloat
  let ⟨_, va, la, ma, _, vb, hEA, hEB, hC⟩ :=
    evalRvalueV2_binaryOp_inv hop hNF h
  let ⟨hTa, hOa, hla, hma⟩ := evalOperandToSlotV2_move_imm hA hEA
  rw [hTyA] at hTa; cases hTa; cases hOa; subst hma
  let ⟨vb', hK, _, hOb, hlb, hmb⟩ := evalOperandToSlotV2_const_scalar hLit hEB
  cases hOb; subst hlb hmb
  exact ⟨vb, hK, hC, hla, rfl⟩

/-- `binaryOp op (copy _a) (move _b)` on non-float immediate locals. -/
theorem evalRvalueV2_binaryOp_copy_move {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {op : BinOp}
    {ka kb : LocalId} {tya tyb : MirTy} {xa xb : Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .offset)
    (hTyA : Trusted.MirSemantics.getElem? bl ka = some tya)
    (hTyB : Trusted.MirSemantics.getElem? bl kb = some tyb)
    (hA : Trusted.MirSemantics.getElem? l ka = some (.immediate (some xa)))
    (hB : Trusted.MirSemantics.getElem? l kb = some (.immediate (some xb)))
    (hNotFloat : floatWidthOfTy? tya = none := by rfl)
    (h : evalRvalueV2 bl l m ty (.binaryOp op (.copy ⟨ka, []⟩)
      (.move ⟨kb, []⟩)) = .ok (v, l1, m1)) :
    evalBinOp op xa xb = .ok v ∧
      Trusted.MirSemantics.setElem? l kb (liveUninitSlot tyb) = some l1 ∧
      m1 = m := by
  have hNF : ∀ ta ov la ma,
      evalOperandToSlotV2 bl l m (.copy ⟨ka, []⟩) = .ok (ta, ov, la, ma) →
      floatWidthOfTy? ta = none := by
    intro ta ov la ma hSA
    let ⟨hT, _, _, _⟩ := evalOperandToSlotV2_copy_imm hA hSA
    rw [hTyA] at hT
    cases hT
    exact hNotFloat
  let ⟨_, va, la, ma, _, vb, hEA, hEB, hC⟩ :=
    evalRvalueV2_binaryOp_inv hop hNF h
  let ⟨_, hOa, hla, hma⟩ := evalOperandToSlotV2_copy_imm hA hEA
  cases hOa; subst hla hma
  let ⟨hTb, hOb, hlb, hmb⟩ := evalOperandToSlotV2_move_imm hB hEB
  rw [hTyB] at hTb; cases hTb; cases hOb; subst hmb
  exact ⟨hC, hlb, rfl⟩

/-! ## Argument Lists -/

/-- Every slot `liveUninitSlot` produces is immediate. -/
theorem liveUninitSlot_imm (t : MirTy) :
    ∃ x, liveUninitSlot t = .immediate x := by
  unfold liveUninitSlot
  cases t with
  | enum ety =>
    dsimp only
    cases isZstEnumTy ety with
    | true => exact ⟨_, rfl⟩
    | false => exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- Every operand of `ops` is a copy or move of an unprojected local whose
slot in `l` is immediate. -/
@[expose] noncomputable def ImmArgsV2 (l : List LocalSlot) : List Operand → Prop
  | [] => True
  | op :: ops =>
    (∃ k x, (op = .copy ⟨k, []⟩ ∨ op = .move ⟨k, []⟩) ∧
      Trusted.MirSemantics.getElem? l k = some (.immediate x)) ∧
    ImmArgsV2 l ops

/-- Replacing a slot with an immediate one keeps `ImmArgsV2`. -/
theorem ImmArgsV2.setElem? {l l1 : List LocalSlot} {k : LocalId}
    {z : Option Val}
    (hS : Trusted.MirSemantics.setElem? l k (.immediate z) = some l1) :
    ∀ {ops : List Operand}, ImmArgsV2 l ops → ImmArgsV2 l1 ops
  | [], _ => True.intro
  | _ :: ops, hI => by
    unfold ImmArgsV2 at hI
    let ⟨⟨j, x, hop, hG⟩, hI'⟩ := hI
    let ⟨c, hc, y, hy⟩ := getElem?_setElem?_pres
      (P := fun s => ∃ y, s = LocalSlot.immediate y) ⟨z, rfl⟩ hG ⟨x, rfl⟩ hS
    subst hy
    unfold ImmArgsV2
    exact ⟨⟨j, y, hop, hc⟩, ImmArgsV2.setElem? hS (ops := ops) hI'⟩

/-- The typed arguments `ta` and the final locals `l1` that reading the
operands `ops` left to right from `l` produces, when each operand is a copy
or move of an unprojected immediate local. -/
@[expose] noncomputable def ArgsReadV2 (bl : List MirTy) :
    List LocalSlot → List Operand → List (MirTy × Val) → List LocalSlot →
      Prop
  | l, [], ta, l1 => ta = [] ∧ l1 = l
  | l, .copy ⟨k, []⟩ :: ops, ta, l2 =>
    ∃ tyk x ta', Trusted.MirSemantics.getElem? bl k = some tyk ∧
      Trusted.MirSemantics.getElem? l k = some (.immediate (some x)) ∧
      ta = (tyk, x) :: ta' ∧ ArgsReadV2 bl l ops ta' l2
  | l, .move ⟨k, []⟩ :: ops, ta, l2 =>
    ∃ tyk x ta' l1, Trusted.MirSemantics.getElem? bl k = some tyk ∧
      Trusted.MirSemantics.getElem? l k = some (.immediate (some x)) ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      ta = (tyk, x) :: ta' ∧ ArgsReadV2 bl l1 ops ta' l2
  | _, _, _, _ => False

/-- Reading copies and moves of unprojected immediate locals leaves memory
unchanged and produces the arguments and locals of `ArgsReadV2`. -/
theorem evalArgOperandsV2_imm {bl : List MirTy} :
    ∀ {ops : List Operand} {l : List LocalSlot} {m : MemoryState}
      {ta : List (MirTy × Val)} {l1 : List LocalSlot} {m1 : MemoryState},
      ImmArgsV2 l ops →
      evalArgOperandsV2 bl l m ops = .ok (ta, l1, m1) →
      m1 = m ∧ ArgsReadV2 bl l ops ta l1
  | [], l, m, ta, l1, m1, _, h => by
    unfold evalArgOperandsV2 at h
    cases h
    refine ⟨rfl, ?_⟩
    unfold ArgsReadV2
    exact ⟨rfl, rfl⟩
  | op :: ops, l, m, ta, l2, m2, hI, h => by
    unfold ImmArgsV2 at hI
    let ⟨⟨k, x, hop, hG⟩, hI'⟩ := hI
    unfold evalArgOperandsV2 at h
    cases hO : evalOperandToSlotV2 bl l m op with
    | error e =>
      rw [hO] at h
      cases h
    | ok r =>
      rw [hO] at h
      cases r with
      | mk t r2 =>
        cases r2 with
        | mk o r3 =>
          cases r3 with
          | mk la ma =>
            cases o with
            | none => cases h
            | some xv =>
              dsimp only at h
              cases hR : evalArgOperandsV2 bl la ma ops with
              | error e =>
                rw [hR] at h
                cases h
              | ok rr =>
                rw [hR] at h
                cases rr with
                | mk ta' r4 =>
                  cases r4 with
                  | mk lb mb =>
                    cases h
                    cases hop with
                    | inl hc =>
                      subst hc
                      let ⟨hT, ho, hl, hm⟩ :=
                        evalOperandToSlotV2_copy_imm hG hO
                      subst hl hm ho
                      let ⟨hmb, hArgs⟩ := evalArgOperandsV2_imm hI' hR
                      refine ⟨hmb, ?_⟩
                      unfold ArgsReadV2
                      exact ⟨t, xv, ta', hT, hG, rfl, hArgs⟩
                    | inr hc =>
                      subst hc
                      let ⟨hT, ho, hl, hm⟩ :=
                        evalOperandToSlotV2_move_imm hG hO
                      subst hm ho
                      let ⟨y, hy⟩ := liveUninitSlot_imm t
                      have hl' := hl
                      rw [hy] at hl'
                      let ⟨hmb, hArgs⟩ :=
                        evalArgOperandsV2_imm (ImmArgsV2.setElem? hl' hI') hR
                      refine ⟨hmb, ?_⟩
                      unfold ArgsReadV2
                      exact ⟨t, xv, ta', la, hT, hG, hl, rfl, hArgs⟩

/-- A single moved argument. -/
theorem evalArgOperandsV2_move1 {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {tyk : MirTy} {x : Val}
    {ta : List (MirTy × Val)} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some tyk)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalArgOperandsV2 bl l m [.move ⟨k, []⟩] = .ok (ta, l1, m1)) :
    ta = [(tyk, x)] ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      m1 = m := by
  have hI : ImmArgsV2 l [.move ⟨k, []⟩] := by
    unfold ImmArgsV2
    exact ⟨⟨k, some x, Or.inr rfl, hSlot⟩, True.intro⟩
  let ⟨hm, hA⟩ := evalArgOperandsV2_imm hI h
  unfold ArgsReadV2 at hA
  let ⟨tyk', x', ta', l', hT, hG, hS, hta, hRest⟩ := hA
  unfold ArgsReadV2 at hRest
  let ⟨hta', hl'⟩ := hRest
  rw [hTy] at hT
  injection hT with hT
  rw [hSlot] at hG
  injection hG with hG
  injection hG with hG
  injection hG with hG
  subst hT hG hta' hl' hta
  exact ⟨rfl, hS, hm⟩

/-! ## Storage Statements -/

/-- `deallocateLocal` of a slot that is not in memory changes nothing. -/
theorem deallocateLocal_ok_of_not_indirect {m m1 : MemoryState}
    {old : LocalSlot} (hNI : ∀ mp, old ≠ .indirect mp)
    (h : deallocateLocal m old = .ok m1) : m1 = m := by
  revert h hNI
  cases old with
  | indirect mp => intro hNI; exact absurd rfl (hNI mp)
  | _ =>
    intro _ h
    unfold deallocateLocal at h
    cases h
    rfl

/-- `deallocateLocal` of a slot in memory is `deallocateStack`. -/
theorem deallocateLocal_ok_indirect {m m1 : MemoryState} {mp : MemPlace}
    (h : deallocateLocal m (.indirect mp) = .ok m1) :
    deallocateStack m mp = .ok m1 := h

/-- `StorageLive`: for every reset of the slot and every successful
release of its old storage, the continuation at the next statement. -/
theorem WlpV2.storageLive {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : LocalId} {ty : MirTy} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageLive k))
    (hTy : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hK : ∀ old l1 m1,
      Trusted.MirSemantics.getElem? frame.locals k = some old →
      Trusted.MirSemantics.setElem? frame.locals k (liveUninitSlot ty) =
        some l1 →
      deallocateLocal m old = .ok m1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_stmt_frame hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  cases hOld : Trusted.MirSemantics.getElem? frame.locals k with
  | none =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | some old =>
    dsimp only
    cases hSet : Trusted.MirSemantics.setElem? frame.locals k
        (liveUninitSlot ty) with
    | none =>
      dsimp only
      rw [attachCallers_fault]
      exact True.intro
    | some l1 =>
      dsimp only
      cases hD : deallocateLocal m old with
      | error e =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok m1 =>
        dsimp only
        rw [attachCallers_step]
        exact hK old l1 m1 hOld hSet hD

/-- `StorageDead` of a local other than `_0`: for every kill of the slot and
every successful release of its old storage, the continuation at the next
statement. -/
theorem WlpV2.storageDead {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : LocalId} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageDead k))
    (hNz : Nat.beq k 0 = false)
    (hK : ∀ old l1 m1,
      Trusted.MirSemantics.getElem? frame.locals k = some old →
      Trusted.MirSemantics.setElem? frame.locals k .dead = some l1 →
      deallocateLocal m old = .ok m1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_stmt_frame hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  rw [ite_bool_false hNz]
  cases hOld : Trusted.MirSemantics.getElem? frame.locals k with
  | none =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | some old =>
    dsimp only
    cases hSet : Trusted.MirSemantics.setElem? frame.locals k .dead with
    | none =>
      dsimp only
      rw [attachCallers_fault]
      exact True.intro
    | some l1 =>
      dsimp only
      cases hD : deallocateLocal m old with
      | error e =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok m1 =>
        dsimp only
        rw [attachCallers_step]
        exact hK old l1 m1 hOld hSet hD

/-- `StorageLive` of a local whose old slot is not in memory: memory is
unchanged. -/
theorem WlpV2.storageLive_local {p : Program} {body : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {k : LocalId} {ty : MirTy}
    {old : LocalSlot} {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageLive k))
    (hTy : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hOld : Trusted.MirSemantics.getElem? frame.locals k = some old)
    (hNI : ∀ mp, old ≠ .indirect mp)
    (hK : ∀ l1,
      Trusted.MirSemantics.setElem? frame.locals k (liveUninitSlot ty) =
        some l1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) :=
  WlpV2.storageLive hBody hBB hStmt hTy (fun old' l1 m1 hO hS hD => by
    rw [hOld] at hO
    injection hO with hO
    subst hO
    have hm := deallocateLocal_ok_of_not_indirect hNI hD
    subst hm
    exact hK l1 hS)

/-- `StorageDead` of a local other than `_0` whose old slot is not in
memory: memory is unchanged. -/
theorem WlpV2.storageDead_local {p : Program} {body : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {k : LocalId} {old : LocalSlot}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageDead k))
    (hNz : Nat.beq k 0 = false)
    (hOld : Trusted.MirSemantics.getElem? frame.locals k = some old)
    (hNI : ∀ mp, old ≠ .indirect mp)
    (hK : ∀ l1,
      Trusted.MirSemantics.setElem? frame.locals k .dead = some l1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) :=
  WlpV2.storageDead hBody hBB hStmt hNz (fun old' l1 m1 hO hS hD => by
    rw [hOld] at hO
    injection hO with hO
    subst hO
    have hm := deallocateLocal_ok_of_not_indirect hNI hD
    subst hm
    exact hK l1 hS)

/-- `StorageDead` of an in-memory local other than `_0`: its allocation is
released with `deallocateStack`. -/
theorem WlpV2.storageDead_indirect {p : Program} {body : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {k : LocalId} {mp : MemPlace}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.storageDead k))
    (hNz : Nat.beq k 0 = false)
    (hOld : Trusted.MirSemantics.getElem? frame.locals k =
      some (.indirect mp))
    (hK : ∀ l1 m1,
      Trusted.MirSemantics.setElem? frame.locals k .dead = some l1 →
      deallocateStack m mp = .ok m1 →
      WlpV2 p stop post (mkStateV2 (nextStmtV2 frame l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) :=
  WlpV2.storageDead hBody hBB hStmt hNz (fun old' l1 m1 hO hS hD => by
    rw [hOld] at hO
    injection hO with hO
    subst hO
    exact hK l1 m1 hS hD)

/-! ## Borrows -/

/-- One of the two branches of a boolean `if` produced the result. -/
theorem ite_ok_cases {α : Type} {b : Bool} {x y r : α}
    (h : (if b = true then x else y) = r) : x = r ∨ y = r := by
  revert h
  cases b with
  | false => exact Or.inr
  | true => exact Or.inl

/-- An `if` whose `then` branch faults succeeded through its `else`
branch. -/
theorem ite_err_ok {α : Type} {b : Bool} {e : FaultKind}
    {x : Except FaultKind α} {r : α}
    (h : (if b = true then Except.error e else x) = .ok r) : x = .ok r := by
  revert h
  cases b with
  | false => exact id
  | true => intro h; cases h

/-- A `Bool` branch whose `false` arm guards `x` with an `if ... then .error`
succeeded through `x`. -/
private theorem bool_match_ite_err_ok {α : Type} {isRef b : Bool}
    {e : FaultKind} {x : Except FaultKind α} {r : α}
    (h : (match isRef with
      | true => x
      | false => if b = true then Except.error e else x) = .ok r) :
    x = .ok r := by
  revert h
  cases isRef with
  | true => exact id
  | false => exact ite_err_ok

private theorem eq_error_not_ok {α : Type} {k : FaultKind} {r : α} :
    (Except.error k : Except FaultKind α) ≠ .ok r := fun h => by cases h

private theorem fault_not_ok {k : FaultKind} {v : Val} {m' : MemoryState} :
    CoreCallOutcome.fault k ≠ .ok v m' := fun h => by cases h

private theorem ok_pair_frame {t1 t2 : MirTy} {o1 o2 : Option Val}
    {l l1 : List LocalSlot} {m m1 : MemoryState}
    (h : (Except.ok (t1, o1, l, m) :
      Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)) =
      .ok (t2, o2, l1, m1)) :
    l1 = l ∧ m1 = m := by cases h; exact ⟨rfl, rfl⟩

/-- Promoting a local already in memory changes nothing. -/
theorem promoteLocalToMemory_indirect {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {mp : MemPlace}
    {t : MirTy} {mp1 : MemPlace} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : promoteLocalToMemory bl l m k = .ok (t, mp1, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧ mp1 = mp ∧ l1 = l ∧
      m1 = m := by
  revert h
  unfold promoteLocalToMemory
  rw [hSlot]
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some tyk =>
    dsimp only
    cases isUnsizedTy tyk with
    | true => intro h; cases h
    | false => intro h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Promoting an uninitialized immediate local allocates fresh stack memory
for it. -/
theorem promoteLocalToMemory_imm_none {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {t : MirTy}
    {mp1 : MemPlace} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate none))
    (h : promoteLocalToMemory bl l m k = .ok (t, mp1, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧
      ∃ lay, layoutOfTyV2 t = some lay ∧ allocateStack m lay = (m1, mp1) ∧
        Trusted.MirSemantics.setElem? l k (.indirect mp1) = some l1 := by
  revert h
  unfold promoteLocalToMemory
  rw [hSlot]
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some tyk =>
    dsimp only
    cases hL : layoutOfTyV2 tyk with
    | none => intro h; cases h
    | some lay =>
      dsimp only
      cases hA : allocateStack m lay with
      | mk ma mpa =>
        dsimp only
        cases hS : Trusted.MirSemantics.setElem? l k (.indirect mpa) with
        | none => intro h; cases h
        | some l' =>
          intro h
          cases h
          exact ⟨rfl, lay, hL, hA, hS⟩

/-- Promoting an initialized immediate local allocates fresh stack memory
for it and stores its value there. -/
theorem promoteLocalToMemory_imm_some {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {x : Val}
    {t : MirTy} {mp1 : MemPlace} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : promoteLocalToMemory bl l m k = .ok (t, mp1, l1, m1)) :
    Trusted.MirSemantics.getElem? bl k = some t ∧
      ∃ lay ma, layoutOfTyV2 t = some lay ∧ allocateStack m lay = (ma, mp1) ∧
        storeIndirectV2 ma t mp1 x = .ok m1 ∧
        Trusted.MirSemantics.setElem? l k (.indirect mp1) = some l1 := by
  revert h
  unfold promoteLocalToMemory
  rw [hSlot]
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some tyk =>
    dsimp only
    cases hL : layoutOfTyV2 tyk with
    | none => intro h; cases h
    | some lay =>
      dsimp only
      cases hA : allocateStack m lay with
      | mk ma mpa =>
        dsimp only
        cases hSt : storeIndirectV2 ma tyk mpa x with
        | error e => intro h; cases h
        | ok mb =>
          dsimp only
          cases hS : Trusted.MirSemantics.setElem? l k (.indirect mpa) with
          | none => intro h; cases h
          | some l' =>
            intro h
            cases h
            exact ⟨rfl, lay, ma, hL, hA, hSt, hS⟩

/-- `ref rm _k` of an unprojected local: the local is promoted to memory and
the result points at its place. -/
theorem evalRvalueV2_ref_local {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rm : Mutability} {k : LocalId} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, []⟩) = .ok (v, l1, m1)) :
    ∃ tyk mp, promoteLocalToMemory bl l m k = .ok (tyk, mp, l1, m1) ∧
      v = .ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩ := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  cases hP : promoteLocalToMemory bl l m k with
  | error e => intro h; cases h
  | ok r =>
    cases r with
    | mk tyk r2 =>
      cases r2 with
      | mk mp r3 =>
        cases r3 with
        | mk la ma =>
          dsimp only
          intro h
          have h2 := ite_err_ok h
          revert h2
          cases refValidInMem ma rm tyk
              (.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩) with
          | error e => intro h2; cases h2
          | ok u => intro h2; cases h2; exact ⟨tyk, mp, rfl, rfl⟩

/-- `ref rm (*_k)` of an initialized immediate local: the pointer it holds,
nothing changed. -/
theorem evalRvalueV2_ref_deref_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rm : Mutability} {k : LocalId} {x : Val}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, [.deref]⟩) = .ok (v, l1, m1)) :
    v = x ∧ l1 = l ∧ m1 = m := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [hSlot]
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    dsimp only
    cases bt with
    | ref srcMut pt =>
      dsimp only
      intro h
      have h2 := ite_err_ok (ite_err_ok h)
      revert h2
      cases refValidInMemWithVTables [] m rm pt x with
      | error e => intro h2; cases h2
      | ok u => intro h2; cases h2; exact ⟨rfl, rfl, rfl⟩
    | _ => exact Function.comp False.elim eq_error_not_ok

private theorem placeAddrV2_sliceElem_frame {l : List LocalSlot}
    {m : MemoryState} {elem : MirTy} {srcMut : Mutability} {p : PtrVal}
    {len : UInt64} {rest : List ProjectionElem} {t : MirTy} {mu : Mutability}
    {q : PtrVal} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : ((match sliceElemAddrV2 m elem p len.toNat rest with
      | .error k => .error k
      | .ok (leafTy, aid, off) =>
        .ok (leafTy, srcMut, ⟨some aid, UInt64.ofNat off, .isize⟩, l, m)) :
      Except FaultKind (MirTy × Mutability × PtrVal × List LocalSlot × MemoryState)) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases sliceElemAddrV2 m elem p len.toNat rest with
  | error _ => intro h; cases h
  | ok r =>
    cases r with
    | mk _ r2 => cases r2 with | mk _ _ => dsimp only; intro h; cases h; exact ⟨rfl, rfl⟩

private theorem placeAddrV2_ptr_err_frame {l : List LocalSlot}
    {m : MemoryState} {pt : MirTy} {ptLay : LayoutData} {srcMut : Mutability}
    {p : PtrVal} {rest : List ProjectionElem} {k : FaultKind}
    {t : MirTy} {mu : Mutability} {q : PtrVal} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (h : ((match p.allocId with
      | none => .error k
      | some aid =>
        match projectMemoryPlaceV2 m aid p.offsetBytes.toNat pt [] rest with
        | .error k' => .error k'
        | .ok (leafTy, off) =>
          match findAllocation aid m.allocations with
          | none => .error .undefined
          | some a =>
            if !a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                !isAligned a p.offsetBytes.toNat ptLay.alignLog2 then
              .error .undefined
            else
              .ok (leafTy, srcMut, ⟨some aid, UInt64.ofNat off, .isize⟩,
                l, m)) :
      Except FaultKind (MirTy × Mutability × PtrVal × List LocalSlot × MemoryState)) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases p.allocId with
  | none => intro h; cases h
  | some aid =>
    dsimp only
    cases projectMemoryPlaceV2 m aid p.offsetBytes.toNat pt [] rest with
    | error _ => intro h; cases h
    | ok r =>
      cases r with
      | mk _ _ =>
        dsimp only
        cases findAllocation aid m.allocations with
        | none => intro h; cases h
        | some _ => dsimp only; intro h; cases ite_err_ok h; exact ⟨rfl, rfl⟩

private theorem placeAddrV2_ptr_ok_frame {l : List LocalSlot}
    {m : MemoryState} {ptLay : LayoutData} {srcMut : Mutability}
    {p : PtrVal} {leafTy : MirTy} {subOff : Nat}
    {t : MirTy} {mu : Mutability} {q : PtrVal} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (h : ((match p.allocId with
      | none => .error .unsupported
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
              !isAligned a p.offsetBytes.toNat ptLay.alignLog2 then
            .error .undefined
          else
            .ok (leafTy, srcMut,
              ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + subOff), .isize⟩,
              l, m)) :
      Except FaultKind (MirTy × Mutability × PtrVal × List LocalSlot × MemoryState)) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases p.allocId with
  | none => intro h; cases h
  | some aid =>
    dsimp only
    cases findAllocation aid m.allocations with
    | none => intro h; cases h
    | some _ => dsimp only; intro h; cases ite_err_ok h; exact ⟨rfl, rfl⟩

private theorem placeAddrV2_deref_slot_ref {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {srcMut : Mutability}
    {pt : MirTy} {rest : List ProjectionElem} {t : MirTy} {mu : Mutability}
    {q : PtrVal} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref srcMut pt))
    (h : placeAddrV2 bl l m true k (.deref :: rest) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold placeAddrV2
  rw [hTy]
  cases Trusted.MirSemantics.getElem? l k with
  | none => exact Function.comp False.elim eq_error_not_ok
  | some slot =>
    cases slot with
    | dead => exact Function.comp False.elim eq_error_not_ok
    | partialTuple _ | movedEnumDiscr _ => exact Function.comp False.elim eq_error_not_ok
    | immediate o =>
      dsimp only
      cases o with
      | none => exact Function.comp False.elim eq_error_not_ok
      | some w =>
        cases w with
        | slicePtr p len =>
          dsimp only
          cases pt with
          | slice elem => dsimp only; exact placeAddrV2_sliceElem_frame
          | _ => exact Function.comp False.elim eq_error_not_ok
        | ptr p =>
          dsimp only
          intro h
          have h := ite_err_ok h
          revert h
          cases layoutOfTyV2 pt with
          | none => exact Function.comp False.elim eq_error_not_ok
          | some ptLay =>
            cases projectMemoryLayoutV2 pt rest with
            | error _ => dsimp only; exact placeAddrV2_ptr_err_frame (ptLay := ptLay)
            | ok r =>
              cases r with
              | mk _ _ => dsimp only; exact placeAddrV2_ptr_ok_frame (ptLay := ptLay)
        | _ => exact Function.comp False.elim eq_error_not_ok
    | indirect mp =>
      dsimp only
      cases loadIndirectV2 m (.ref srcMut pt) mp with
      | error _ => exact Function.comp False.elim eq_error_not_ok
      | ok o =>
        cases o with
        | none => exact Function.comp False.elim eq_error_not_ok
        | some w =>
          cases w with
          | slicePtr p len =>
            dsimp only
            cases pt with
            | slice elem => dsimp only; exact placeAddrV2_sliceElem_frame
            | _ => exact Function.comp False.elim eq_error_not_ok
          | ptr p =>
            dsimp only
            intro h
            have h := ite_err_ok h
            revert h
            cases layoutOfTyV2 pt with
            | none => exact Function.comp False.elim eq_error_not_ok
            | some ptLay =>
              cases projectMemoryLayoutV2 pt rest with
              | error _ => dsimp only; exact placeAddrV2_ptr_err_frame (ptLay := ptLay)
              | ok r =>
                cases r with
                | mk _ _ => dsimp only; exact placeAddrV2_ptr_ok_frame (ptLay := ptLay)
          | _ => exact Function.comp False.elim eq_error_not_ok

private theorem placeAddrV2_deref_slot_raw {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {srcMut : Mutability}
    {pt : MirTy} {rest : List ProjectionElem} {t : MirTy} {mu : Mutability}
    {q : PtrVal} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.rawPtr srcMut pt))
    (h : placeAddrV2 bl l m false k (.deref :: rest) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold placeAddrV2
  rw [hTy]
  cases Trusted.MirSemantics.getElem? l k with
  | none => exact Function.comp False.elim eq_error_not_ok
  | some slot =>
    cases slot with
    | dead => exact Function.comp False.elim eq_error_not_ok
    | partialTuple _ | movedEnumDiscr _ =>
      dsimp only
      cases tyHasPtrOrRefLeafV2 pt || tyHasHeapHandleV2 pt with
      | true => exact Function.comp False.elim eq_error_not_ok
      | false => exact Function.comp False.elim eq_error_not_ok
    | immediate o =>
      dsimp only
      cases tyHasPtrOrRefLeafV2 pt || tyHasHeapHandleV2 pt with
      | true => exact Function.comp False.elim eq_error_not_ok
      | false =>
      cases o with
      | none => exact Function.comp False.elim eq_error_not_ok
      | some w =>
        cases w with
        | slicePtr p len =>
          dsimp only
          cases pt with
          | slice elem => exact placeAddrV2_sliceElem_frame
          | _ => exact Function.comp False.elim eq_error_not_ok
        | ptr p =>
          dsimp only
          intro h
          have h := ite_err_ok h
          revert h
          cases layoutOfTyV2 pt with
          | none => exact Function.comp False.elim eq_error_not_ok
          | some ptLay =>
            cases projectMemoryLayoutV2 pt rest with
            | error _ => dsimp only; exact placeAddrV2_ptr_err_frame (ptLay := ptLay)
            | ok r =>
              cases r with
              | mk _ _ => dsimp only; exact placeAddrV2_ptr_ok_frame (ptLay := ptLay)
        | _ => exact Function.comp False.elim eq_error_not_ok
    | indirect mp =>
      dsimp only
      cases tyHasPtrOrRefLeafV2 pt || tyHasHeapHandleV2 pt with
      | true => exact Function.comp False.elim eq_error_not_ok
      | false =>
      cases loadIndirectV2 m (.rawPtr srcMut pt) mp with
      | error _ => exact Function.comp False.elim eq_error_not_ok
      | ok o =>
        cases o with
        | none => exact Function.comp False.elim eq_error_not_ok
        | some w =>
          cases w with
          | slicePtr p len =>
            dsimp only
            cases pt with
            | slice elem => exact placeAddrV2_sliceElem_frame
            | _ => exact Function.comp False.elim eq_error_not_ok
          | ptr p =>
            dsimp only
            intro h
            have h := ite_err_ok h
            revert h
            cases layoutOfTyV2 pt with
            | none => exact Function.comp False.elim eq_error_not_ok
            | some ptLay =>
              cases projectMemoryLayoutV2 pt rest with
              | error _ => dsimp only; exact placeAddrV2_ptr_err_frame (ptLay := ptLay)
              | ok r =>
                cases r with
                | mk _ _ => dsimp only; exact placeAddrV2_ptr_ok_frame (ptLay := ptLay)
          | _ => exact Function.comp False.elim eq_error_not_ok

private theorem placeAddrV2_deref_not_ref {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {bt : MirTy}
    {rest : List ProjectionElem} {t : MirTy} {mu : Mutability}
    {q : PtrVal} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some bt)
    (hNot : ∀ m0 pt, bt ≠ .ref m0 pt)
    (h : placeAddrV2 bl l m true k (.deref :: rest) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold placeAddrV2
  rw [hTy]
  cases Trusted.MirSemantics.getElem? l k with
  | none => intro h; cases h
  | some slot =>
    cases slot with
    | dead => intro h; cases h
    | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
      cases bt with
      | ref m0 pt => exact absurd rfl (hNot m0 pt)
      | _ => exact Function.comp False.elim eq_error_not_ok

private theorem placeAddrV2_deref_not_raw {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {bt : MirTy}
    {rest : List ProjectionElem} {t : MirTy} {mu : Mutability}
    {q : PtrVal} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some bt)
    (hNot : ∀ m0 pt, bt ≠ .rawPtr m0 pt)
    (h : placeAddrV2 bl l m false k (.deref :: rest) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold placeAddrV2
  rw [hTy]
  cases Trusted.MirSemantics.getElem? l k with
  | none => intro h; cases h
  | some slot =>
    cases slot with
    | dead => intro h; cases h
    | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
      cases bt with
      | rawPtr m0 pt => exact absurd rfl (hNot m0 pt)
      | _ => exact Function.comp False.elim eq_error_not_ok

/-- The address of a place through a dereference never promotes a local:
every successful `placeAddrV2` of a `.deref`-headed projection returns the
locals and memory it was given. -/
theorem placeAddrV2_deref_frame {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {vr : Bool} {k : LocalId}
    {rest : List ProjectionElem} {t : MirTy} {mu : Mutability}
    {q : PtrVal} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : placeAddrV2 bl l m vr k (.deref :: rest) =
      .ok (t, mu, q, l1, m1)) :
    l1 = l ∧ m1 = m := by
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none =>
    revert h; unfold placeAddrV2; rw [hTy]
    cases Trusted.MirSemantics.getElem? l k <;> (intro h; cases h)
  | some bt =>
    cases vr with
    | true =>
      cases bt with
      | ref _ _ => exact placeAddrV2_deref_slot_ref hTy h
      | _ => exact placeAddrV2_deref_not_ref hTy (fun _ _ hc => by cases hc) h
    | false =>
      cases bt with
      | rawPtr _ _ => exact placeAddrV2_deref_slot_raw hTy h
      | _ => exact placeAddrV2_deref_not_raw hTy (fun _ _ hc => by cases hc) h


/-- Resolving the index projections of a `.deref`-headed projection keeps the
leading `.deref`. -/
theorem resolveIndexProjsV2_deref {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {rest ps : List ProjectionElem}
    (h : resolveIndexProjsV2 bl l m (.deref :: rest) = .ok ps) :
    ∃ ps', ps = .deref :: ps' := by
  revert h
  unfold resolveIndexProjsV2
  cases resolveIndexProjsV2 bl l m rest with
  | error e => intro h; cases h
  | ok ps' => intro h; cases h; exact ⟨ps', rfl⟩

private theorem ite_bool_cases {α : Type} {b : Bool} {t e r : α}
    (h : (if b = true then t else e) = r) :
    (b = true ∧ t = r) ∨ (b = false ∧ e = r) := by
  cases b with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, h⟩

/-- `evalSliceSubsliceBorrowV2` for a reference borrow (`viaRef = true`) never
modifies `locals` or `mem` and returns a wide `.slicePtr`. -/
theorem evalSliceSubsliceBorrowV2_ref_frame {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy}
    {rm : Mutability} {k : LocalId} {subProjs : List ProjectionElem} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalSliceSubsliceBorrowV2 bl l m true ty rm k (.deref :: subProjs) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ q n, v = .slicePtr q n := by
  revert h
  unfold evalSliceSubsliceBorrowV2
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    cases Trusted.MirSemantics.getElem? l k <;> (intro h; cases h)
  | some baseTy =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ =>
        cases baseTy with
        | ref srcMut pt =>
          cases pt with
          | slice elem =>
            dsimp only
            intro h
            have h2 := ite_err_ok (ite_err_ok h)
            cases h2
          | _ => intro h; cases h
        | _ => intro h; cases h
      | immediate optVal =>
        cases baseTy with
        | ref srcMut pt =>
          cases pt with
          | slice elem =>
            dsimp only
            intro h
            have h2 := ite_err_ok (ite_err_ok h)
            revert h2
            cases optVal with
            | none => intro h2; cases h2
            | some val =>
              cases val with
              | slicePtr p len =>
                dsimp only
                cases sliceSubslicePtrV2 m elem p len.toNat subProjs with
                | error e => intro h2; cases h2
                | ok pair =>
                  cases pair with
                  | mk p' subLen =>
                    dsimp only
                    cases refValidInMem m rm (.slice elem) (.slicePtr p' subLen) with
                    | error e => intro h2; cases h2
                    | ok u => intro h2; cases h2; exact ⟨rfl, rfl, p', subLen, rfl⟩
              | _ => intro h2; cases h2
          | _ => intro h; cases h
        | _ => intro h; cases h
      | indirect mplace =>
        cases baseTy with
        | ref srcMut pt =>
          cases pt with
          | slice elem =>
            dsimp only
            intro h
            have h2 := ite_err_ok (ite_err_ok h)
            revert h2
            cases loadIndirectV2 m (.ref srcMut (.slice elem)) mplace with
            | error e => intro h2; cases h2
            | ok optVal =>
              cases optVal with
              | none => intro h2; cases h2
              | some val =>
                cases val with
                | slicePtr p len =>
                  dsimp only
                  cases sliceSubslicePtrV2 m elem p len.toNat subProjs with
                  | error e => intro h2; cases h2
                  | ok pair =>
                    cases pair with
                    | mk p' subLen =>
                      dsimp only
                      cases refValidInMem m rm (.slice elem) (.slicePtr p' subLen) with
                      | error e => intro h2; cases h2
                      | ok u => intro h2; cases h2; exact ⟨rfl, rfl, p', subLen, rfl⟩
                | _ => intro h2; cases h2
          | _ => intro h; cases h
        | _ => intro h; cases h

/-- `ref rm (*_k).p.rest`, a borrow through a dereference followed by at
least one more projection: a pointer (thin `.ptr` or wide `.slicePtr` for
slice subslices), with the locals and memory unchanged (no promotion; see
`placeAddrV2_deref_frame`). -/
theorem evalRvalueV2_ref_deref_proj {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rm : Mutability} {k : LocalId}
    {p : ProjectionElem} {rest : List ProjectionElem} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, .deref :: p :: rest⟩) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ((∃ q, v = .ptr q) ∨ (∃ q n, v = .slicePtr q n)) := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  cases hR : resolveIndexProjsV2 bl l m (.deref :: p :: rest) with
  | error e => intro h; cases h
  | ok ps =>
    let ⟨ps', hps⟩ := resolveIndexProjsV2_deref hR
    subst hps
    dsimp only
    intro h
    have h1 := ite_err_ok h
    cases ite_bool_cases h1 with
    | inl hSub =>
      let ⟨hla, hma, q, n, hv⟩ := evalSliceSubsliceBorrowV2_ref_frame hSub.2
      exact ⟨hla, hma, Or.inr ⟨q, n, hv⟩⟩
    | inr hNotSub =>
      have h2 := ite_err_ok hNotSub.2
      revert h2
      cases hA : placeAddrV2 bl l m true k (.deref :: ps') with
      | error e => intro h2; cases h2
      | ok r =>
        cases r with
        | mk lt r2 =>
          cases r2 with
          | mk sm r3 =>
            cases r3 with
            | mk q r4 =>
              cases r4 with
              | mk la ma =>
                let ⟨hla, hma⟩ := placeAddrV2_deref_frame hA
                dsimp only
                intro h2
                have h3 := ite_err_ok (ite_err_ok h2)
                revert h3
                cases refValidInMem ma rm lt (.ptr q) with
                | error e => intro h3; cases h3
                | ok u => intro h3; cases h3; exact ⟨hla, hma, Or.inl ⟨q, rfl⟩⟩

/-- The address of `(*_k).rest` for an immediate pointer local `_k : &pt`
whose projections `rest` have a static layout: the pointer's allocation at
its offset plus the layout offset of `rest`, with the locals and memory
unchanged. -/
theorem placeAddrV2_deref_imm_ptr {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {mu : Mutability} {pt : MirTy}
    {x : PtrVal} {rest : List ProjectionElem} {lt : MirTy} {off : Nat}
    {t : MirTy} {mu1 : Mutability} {q : PtrVal} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.ptr x))))
    (hLay : projectMemoryLayoutV2 pt rest = .ok (lt, off))
    (h : placeAddrV2 bl l m true k (.deref :: rest) =
      .ok (t, mu1, q, l1, m1)) :
    ∃ aid, x.allocId = some aid ∧
      q = ⟨some aid, UInt64.ofNat (x.offsetBytes.toNat + off), .isize⟩ ∧
      l1 = l ∧ m1 = m := by
  revert h
  unfold placeAddrV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  cases isUnsizedTy pt with
  | true => intro h; cases h
  | false =>
    rw [hLay]
    cases layoutOfTyV2 pt with
    | none => intro h; cases h
    | some ptLay =>
      dsimp only
      cases hA : x.allocId with
      | none => intro h; cases h
      | some aid =>
        dsimp only
        cases findAllocation aid m.allocations with
        | none => intro h; cases h
        | some a =>
          dsimp only
          intro h
          have h2 := ite_err_ok (ite_err_ok h)
          cases h2
          exact ⟨aid, rfl, rfl, rfl, rfl⟩

/-- `ref rm (*_k).p.rest` for an immediate pointer local `_k : &pt` whose
resolved projections `rs` have a static layout: the exact pointer the
semantics computes, with the locals and memory unchanged. -/
theorem evalRvalueV2_ref_deref_layout {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {rm : Mutability}
    {k : LocalId} {mu : Mutability} {pt : MirTy} {x : PtrVal}
    {p : ProjectionElem} {rest rs : List ProjectionElem} {lt : MirTy}
    {off : Nat} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.ptr x))))
    (hRes : resolveIndexProjsV2 bl l m (.deref :: p :: rest) =
      .ok (.deref :: rs))
    (hLay : projectMemoryLayoutV2 pt rs = .ok (lt, off))
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, .deref :: p :: rest⟩) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ aid, x.allocId = some aid ∧
      v = .ptr ⟨some aid, UInt64.ofNat (x.offsetBytes.toNat + off),
        .isize⟩ := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [hRes]
  dsimp only
  intro h
  have h1 := ite_err_ok h
  cases ite_bool_cases h1 with
  | inl hSub =>
    have hS := hSub.2
    revert hS
    unfold evalSliceSubsliceBorrowV2
    dsimp only
    rw [hTy, hSlot]
    dsimp only
    cases pt with
    | slice elem =>
      dsimp only
      intro hS
      have h2 := ite_err_ok (ite_err_ok hS)
      cases h2
    | _ =>
      intro hS
      cases hS
  | inr hNotSub =>
    have h2 := ite_err_ok hNotSub.2
    revert h2
    cases hA : placeAddrV2 bl l m true k (.deref :: rs) with
    | error e => intro h2; cases h2
    | ok r =>
      cases r with
      | mk lt' r2 =>
        cases r2 with
        | mk sm r3 =>
          cases r3 with
          | mk q r4 =>
            cases r4 with
            | mk la ma =>
              let ⟨aid, hAid, hq, hla, hma⟩ :=
                placeAddrV2_deref_imm_ptr hTy hSlot hLay hA
              dsimp only
              intro h2
              have h3 := ite_err_ok (ite_err_ok h2)
              revert h3
              cases refValidInMem ma rm lt' (.ptr q) with
              | error e => intro h3; cases h3
              | ok u =>
                intro h3
                cases h3
                rw [hq]
                exact ⟨hla, hma, aid, hAid, rfl⟩

/-- `ref rm &(*_k).f_i` for an immediate pointer local `_k : &pt`, where
`projectMemoryLayoutV2` places field `i` at offset `off`. -/
theorem evalRvalueV2_ref_deref_field {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {rm : Mutability}
    {k : LocalId} {mu : Mutability} {pt : MirTy} {x : PtrVal} {i : Nat}
    {fTy lt : MirTy} {off : Nat} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.ptr x))))
    (hLay : projectMemoryLayoutV2 pt [.field i fTy] = .ok (lt, off))
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, [.deref, .field i fTy]⟩) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ aid, x.allocId = some aid ∧
      v = .ptr ⟨some aid, UInt64.ofNat (x.offsetBytes.toNat + off),
        .isize⟩ :=
  evalRvalueV2_ref_deref_layout hTy hSlot rfl hLay h

/-- `ref rm &(*_k).f_i` at offset `0`: the same allocation and offset as the
pointer in `_k`. -/
theorem evalRvalueV2_ref_deref_field0 {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {rm : Mutability}
    {k : LocalId} {mu : Mutability} {pt : MirTy} {x : PtrVal} {i : Nat}
    {fTy lt : MirTy} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.ptr x))))
    (hLay : projectMemoryLayoutV2 pt [.field i fTy] = .ok (lt, 0))
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, [.deref, .field i fTy]⟩) =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ q, v = .ptr q ∧ q.allocId = x.allocId ∧
      q.offsetBytes = x.offsetBytes := by
  let ⟨hl, hm, aid, hAid, hv⟩ := evalRvalueV2_ref_deref_field hTy hSlot hLay h
  refine ⟨hl, hm, _, hv, hAid.symm, ?_⟩
  exact uint64_ofNat_toNat x.offsetBytes

/-! ## Place Reads -/

/-- A literal `if true` took its `then` branch. -/
theorem iteT_ok {α : Type} {x y r : α}
    (h : (if true = true then x else y) = r) : x = r := h

/-- A literal `if false` took its `else` branch. -/
theorem iteF_ok {α : Type} {x y r : α}
    (h : (if false = true then x else y) = r) : y = r := h

private theorem readDerefSliceV2_slicePtr_frame {l : List LocalSlot}
    {m : MemoryState} {elem : MirTy} {p : PtrVal} {len : UInt64}
    {rest : List ProjectionElem} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readDerefSliceV2 l m (.slice elem) (.immediate (some (.slicePtr p len))) rest =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readDerefSliceV2
  dsimp only
  cases sliceElemAddrV2 m elem p len.toNat rest with
  | error _ => intro h; cases h
  | ok r =>
    cases r with
    | mk lt r2 =>
      cases r2 with
      | mk aid off =>
        dsimp only
        cases rest with
        | nil =>
          dsimp only
          cases loadPlaceLeafAtV2 m (.rawPtr .shared (.slice elem))
              [.deref] lt ⟨aid, off⟩ with
          | error _ => intro h; cases h
          | ok _ => intro h; cases h; exact ⟨rfl, rfl⟩
        | cons e tail =>
          cases tail with
          | nil =>
            dsimp only
            cases loadIndirectV2 m lt ⟨aid, off⟩ with
            | error _ => intro h; cases h
            | ok _ => intro h; cases h; exact ⟨rfl, rfl⟩
          | cons e2 tail2 =>
            dsimp only
            cases loadPlaceLeafAtV2 m (.rawPtr .shared (.slice elem))
                (.deref :: e :: e2 :: tail2) lt ⟨aid, off⟩ with
            | error _ => intro h; cases h
            | ok _ => intro h; cases h; exact ⟨rfl, rfl⟩

/-- A successful slice-element read through a pointer leaves the locals and
memory unchanged. -/
theorem readDerefSliceV2_frame {l : List LocalSlot} {m : MemoryState}
    {pt : MirTy} {slot : LocalSlot} {rest : List ProjectionElem}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readDerefSliceV2 l m pt slot rest = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readDerefSliceV2
  cases pt with
  | slice elem =>
    dsimp only
    cases slot with
    | dead => intro h; cases h
    | partialTuple _ | movedEnumDiscr _ => intro h; cases h
    | immediate o' =>
      dsimp only
      cases o' with
      | none => intro h; cases h
      | some w =>
        cases w with
        | slicePtr p len => dsimp only; exact readDerefSliceV2_slicePtr_frame
        | _ => exact Function.comp False.elim eq_error_not_ok
    | indirect mp =>
      dsimp only
      cases loadIndirectV2 m (.rawPtr .shared (.slice elem)) mp with
      | error _ => intro h; cases h
      | ok o' =>
        cases o' with
        | none => intro h; cases h
        | some w =>
          cases w with
          | slicePtr p len => dsimp only; exact readDerefSliceV2_slicePtr_frame
          | _ => exact Function.comp False.elim eq_error_not_ok
  | _ => exact Function.comp False.elim eq_error_not_ok

private theorem readDerefProjectedV2_load_frame {l : List LocalSlot}
    {m : MemoryState} {leafTy : MirTy} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : ((match loadIndirectV2 m leafTy mp with
      | .error k => .error k
      | .ok optVal => .ok (leafTy, optVal, l, m)) :
      Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)) =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases loadIndirectV2 m leafTy mp with
  | error _ => intro h; cases h
  | ok _ => intro h; cases h; exact ⟨rfl, rfl⟩

private theorem readDerefProjectedV2_loadPlace_frame {l : List LocalSlot}
    {m : MemoryState} {baseTy : MirTy} {projs : List ProjectionElem}
    {leafTy : MirTy} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : ((match loadPlaceLeafAtV2 m baseTy projs leafTy mp with
      | .error k => .error k
      | .ok optVal => .ok (leafTy, optVal, l, m)) :
      Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)) =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases loadPlaceLeafAtV2 m baseTy projs leafTy mp with
  | error _ => intro h; cases h
  | ok _ => intro h; cases h; exact ⟨rfl, rfl⟩

private theorem readDerefProjectedV2_decode_frame {l : List LocalSlot}
    {m : MemoryState} {leafTy : MirTy} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : ((match decodeValV2 profileV2TargetEndian leafTy [] with
      | .error k => .error k
      | .ok optVal => .ok (leafTy, optVal, l, m)) :
      Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)) =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases decodeValV2 profileV2TargetEndian leafTy [] with
  | error _ => intro h; cases h
  | ok _ => intro h; cases h; exact ⟨rfl, rfl⟩

private theorem readDerefProjectedV2_ok_frame {l : List LocalSlot}
    {m : MemoryState} {isRef : Bool} {pt : MirTy} {ptLay : LayoutData}
    {pv : PtrVal} {rest : List ProjectionElem}
    {leafTy : MirTy} {subOff : Nat} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : ((match layoutOfTyV2 leafTy with
      | none => .error .unsupported
      | some leafLay =>
        match pv.allocId with
        | none =>
          let addr := pv.offsetBytes.toNat + subOff
          let badBaseAlign :=
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 ptLay.alignLog2)) 0
          let badRefBase :=
            isRef && (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 ptLay.size)
          let badProjOffset := Nat.blt 0 subOff
          let badLeaf :=
            !Nat.blt addr (Nat.pow 2 64) || Nat.beq addr 0 || Nat.blt 0 leafLay.size
          if badBaseAlign || badRefBase || badProjOffset || badLeaf then
            .error .undefined
          else
            match decodeValV2 profileV2TargetEndian leafTy [] with
            | .error k => .error k
            | .ok optVal => .ok (leafTy, optVal, l, m)
        | some aid =>
          match findAllocation aid m.allocations with
          | none => .error .undefined
          | some a =>
            if !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                (isRef && (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                (!isRef && Nat.blt 0 leafLay.size && !a.live) ||
                !Nat.blt (pv.offsetBytes.toNat + subOff) (Nat.pow 2 64) then
              .error .undefined
            else
              match isRef with
              | true =>
                match loadPlaceLeafAtV2 m (.rawPtr .shared pt) (.deref :: rest)
                    leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                | .error k => .error k
                | .ok optVal => .ok (leafTy, optVal, l, m)
              | false =>
                if (Nat.blt 0 subOff && !a.live) ||
                    (Nat.blt 0 subOff &&
                      !isInBounds a pv.offsetBytes.toNat (subOff + leafLay.size)) then
                  .error .undefined
                else
                  match loadPlaceLeafAtV2 m (.rawPtr .shared pt) (.deref :: rest)
                      leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                  | .error k => .error k
                  | .ok optVal => .ok (leafTy, optVal, l, m)) :
      Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)) =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases layoutOfTyV2 leafTy with
  | none => intro h; cases h
  | some leafLay =>
    dsimp only
    cases pv.allocId with
    | none =>
      dsimp only
      intro h
      exact readDerefProjectedV2_decode_frame (ite_err_ok h)
    | some aid =>
      dsimp only
      cases findAllocation aid m.allocations with
      | none => intro h; cases h
      | some _ =>
        dsimp only
        intro h
        exact readDerefProjectedV2_loadPlace_frame
          (bool_match_ite_err_ok (ite_err_ok h))

/-- A successful read through a dereferenced projected place leaves the
locals and memory unchanged. -/
theorem readDerefProjectedV2_frame {l : List LocalSlot} {m : MemoryState}
    {isRef : Bool} {pt : MirTy} {slot : LocalSlot}
    {rest : List ProjectionElem} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readDerefProjectedV2 l m isRef pt slot rest = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readDerefProjectedV2
  cases isUnsizedTy pt with
  | true => intro h; exact readDerefSliceV2_frame (iteT_ok h)
  | false =>
    intro h
    have h := iteF_ok h
    revert h
    cases layoutOfTyV2 pt with
    | none => exact Function.comp False.elim eq_error_not_ok
    | some ptLay =>
      dsimp only
      cases slot with
      | dead => exact Function.comp False.elim eq_error_not_ok
      | partialTuple _ | movedEnumDiscr _ => exact Function.comp False.elim eq_error_not_ok
      | immediate o' =>
        dsimp only
        cases o' with
        | none => exact Function.comp False.elim eq_error_not_ok
        | some w =>
          cases w with
          | ptr pv =>
            dsimp only
            cases projectMemoryLayoutV2 pt rest with
            | error _ =>
              dsimp only
              cases pv.allocId with
              | none => exact Function.comp False.elim eq_error_not_ok
              | some aid =>
                dsimp only
                cases projectMemoryPlaceV2 m aid pv.offsetBytes.toNat pt [] rest with
                | error _ => exact Function.comp False.elim eq_error_not_ok
                | ok r =>
                  cases r with
                  | mk lt off =>
                    dsimp only
                    cases layoutOfTyV2 lt with
                    | none => exact Function.comp False.elim eq_error_not_ok
                    | some _ =>
                      cases findAllocation aid m.allocations with
                      | none => exact Function.comp False.elim eq_error_not_ok
                      | some _ =>
                        dsimp only
                        intro h
                        exact readDerefProjectedV2_loadPlace_frame
                          (bool_match_ite_err_ok (ite_err_ok h))
            | ok r =>
              cases r with
              | mk _ _ => dsimp only; exact readDerefProjectedV2_ok_frame (pt := pt) (ptLay := ptLay) (rest := rest)
          | _ => exact Function.comp False.elim eq_error_not_ok
      | indirect mp =>
        dsimp only
        cases loadIndirectV2 m (.rawPtr .shared pt) mp with
        | error _ => exact Function.comp False.elim eq_error_not_ok
        | ok o' =>
          cases o' with
          | none => exact Function.comp False.elim eq_error_not_ok
          | some w =>
            cases w with
            | ptr pv =>
              dsimp only
              cases projectMemoryLayoutV2 pt rest with
              | error _ =>
                dsimp only
                cases pv.allocId with
                | none => exact Function.comp False.elim eq_error_not_ok
                | some aid =>
                  dsimp only
                  cases projectMemoryPlaceV2 m aid pv.offsetBytes.toNat pt [] rest with
                  | error _ => exact Function.comp False.elim eq_error_not_ok
                  | ok r =>
                    cases r with
                    | mk lt off =>
                      dsimp only
                      cases layoutOfTyV2 lt with
                      | none => exact Function.comp False.elim eq_error_not_ok
                      | some _ =>
                        cases findAllocation aid m.allocations with
                        | none => exact Function.comp False.elim eq_error_not_ok
                        | some _ =>
                          dsimp only
                          intro h
                          exact readDerefProjectedV2_loadPlace_frame
                            (bool_match_ite_err_ok (ite_err_ok h))
              | ok r =>
                cases r with
                | mk _ _ => dsimp only; exact readDerefProjectedV2_ok_frame (pt := pt) (ptLay := ptLay) (rest := rest)
            | _ => exact Function.comp False.elim eq_error_not_ok

private theorem readPlaceV2_copy_nil_any {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {k : LocalId} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false ⟨k, []⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ => dsimp only; intro h; cases ite_err_ok h
      | immediate _ =>
        dsimp only; intro h; cases iteF_ok (ite_err_ok h); exact ⟨rfl, rfl⟩
      | indirect mp =>
        dsimp only
        intro h
        have h := ite_err_ok h
        revert h
        cases loadIndirectV2 m bt mp with
        | error _ => intro h; cases h
        | ok _ => dsimp only; intro h; cases iteF_ok h; exact ⟨rfl, rfl⟩

private theorem readPlaceV2_deref1_ref_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {mu : Mutability}
    {pt : MirTy} {o' : Option Val} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  intro h
  have h := ite_err_ok (iteF_ok (iteF_ok h))
  revert h
  cases layoutOfTyV2 pt with
  | none => exact Function.comp False.elim eq_error_not_ok
  | some lay =>
    dsimp only
    cases o' with
    | none => exact Function.comp False.elim eq_error_not_ok
    | some w =>
      cases w with
      | ptr pv =>
        dsimp only
        cases pv.allocId with
        | none =>
          dsimp only; intro h; exact readDerefProjectedV2_decode_frame (ite_err_ok h)
        | some aid =>
          dsimp only
          cases loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ with
          | error _ => exact Function.comp False.elim eq_error_not_ok
          | ok optVal =>
            dsimp only
            cases pt with
            | ref _ _ =>
              cases optVal with
              | none => exact ok_pair_frame
              | some _ => dsimp only; intro h; exact ok_pair_frame (ite_err_ok h)
            | _ => exact ok_pair_frame
      | _ => exact Function.comp False.elim eq_error_not_ok

private theorem readPlaceV2_deref1_ref_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {mu : Mutability}
    {pt : MirTy} {mp : MemPlace} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.ref mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  intro h
  have h := ite_err_ok (iteF_ok (iteF_ok h))
  revert h
  cases layoutOfTyV2 pt with
  | none => exact Function.comp False.elim eq_error_not_ok
  | some lay =>
    dsimp only
    cases loadIndirectV2 m (.ref mu pt) mp with
    | error _ => exact Function.comp False.elim eq_error_not_ok
    | ok o' =>
      cases o' with
      | none => exact Function.comp False.elim eq_error_not_ok
      | some w =>
        cases w with
        | ptr pv =>
          dsimp only
          cases pv.allocId with
          | none =>
            dsimp only; intro h; exact readDerefProjectedV2_decode_frame (ite_err_ok h)
          | some aid =>
            dsimp only
            cases loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ with
            | error _ => exact Function.comp False.elim eq_error_not_ok
            | ok optVal =>
              dsimp only
              cases pt with
              | ref _ _ =>
                cases optVal with
                | none => exact ok_pair_frame
                | some _ => dsimp only; intro h; exact ok_pair_frame (ite_err_ok h)
              | _ => exact ok_pair_frame
        | _ => exact Function.comp False.elim eq_error_not_ok

private theorem readPlaceV2_deref1_raw_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {mu : Mutability}
    {pt : MirTy} {o' : Option Val} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.rawPtr mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  intro h
  have h := ite_err_ok (iteF_ok (iteF_ok h))
  revert h
  cases layoutOfTyV2 pt with
  | none => exact Function.comp False.elim eq_error_not_ok
  | some lay =>
    dsimp only
    cases o' with
    | none => exact Function.comp False.elim eq_error_not_ok
    | some w =>
      cases w with
      | ptr pv =>
        dsimp only
        cases pv.allocId with
        | none =>
          dsimp only; intro h; exact readDerefProjectedV2_decode_frame (ite_err_ok h)
        | some aid =>
          dsimp only
          cases loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ with
          | error _ => exact Function.comp False.elim eq_error_not_ok
          | ok optVal =>
            dsimp only
            cases pt with
            | ref _ _ =>
              cases optVal with
              | none => exact ok_pair_frame
              | some _ => dsimp only; intro h; exact ok_pair_frame (ite_err_ok h)
            | _ => exact ok_pair_frame
      | _ => exact Function.comp False.elim eq_error_not_ok

private theorem readPlaceV2_deref1_raw_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {mu : Mutability}
    {pt : MirTy} {mp : MemPlace} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.rawPtr mu pt))
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  intro h
  have h := ite_err_ok (iteF_ok (iteF_ok h))
  revert h
  cases layoutOfTyV2 pt with
  | none => exact Function.comp False.elim eq_error_not_ok
  | some lay =>
    dsimp only
    cases loadIndirectV2 m (.rawPtr mu pt) mp with
    | error _ => exact Function.comp False.elim eq_error_not_ok
    | ok o' =>
      cases o' with
      | none => exact Function.comp False.elim eq_error_not_ok
      | some w =>
        cases w with
        | ptr pv =>
          dsimp only
          cases pv.allocId with
          | none =>
            dsimp only; intro h; exact readDerefProjectedV2_decode_frame (ite_err_ok h)
          | some aid =>
            dsimp only
            cases loadIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ with
            | error _ => exact Function.comp False.elim eq_error_not_ok
            | ok optVal =>
              dsimp only
              cases pt with
              | ref _ _ =>
                cases optVal with
                | none => exact ok_pair_frame
                | some _ => dsimp only; intro h; exact ok_pair_frame (ite_err_ok h)
              | _ => exact ok_pair_frame
        | _ => exact Function.comp False.elim eq_error_not_ok

private theorem readPlaceV2_deref1_bad_ty {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {bt : MirTy}
    {slot : LocalSlot} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some bt)
    (hSlot : Trusted.MirSemantics.getElem? l k = some slot)
    (hNotRef : ∀ mu pt, bt ≠ .ref mu pt)
    (hNotRaw : ∀ mu pt, bt ≠ .rawPtr mu pt)
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  cases slot with
  | dead => exact Function.comp False.elim eq_error_not_ok
  | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
    dsimp only; intro h; have h := iteF_ok (iteF_ok h); revert h
    cases bt with
    | ref mu pt => exact absurd rfl (hNotRef mu pt)
    | rawPtr mu pt => exact absurd rfl (hNotRaw mu pt)
    | _ => exact Function.comp False.elim eq_error_not_ok

private theorem readPlaceV2_copy_deref1_any {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId} {t : MirTy}
    {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  cases hTy : Trusted.MirSemantics.getElem? bl k with
  | none =>
    revert h; unfold readPlaceV2; dsimp only; rw [hTy]
    cases Trusted.MirSemantics.getElem? l k <;> exact Function.comp False.elim eq_error_not_ok
  | some bt =>
    cases hSlot : Trusted.MirSemantics.getElem? l k with
    | none => revert h; unfold readPlaceV2; dsimp only; rw [hTy, hSlot]; exact Function.comp False.elim eq_error_not_ok
    | some slot =>
      cases slot with
      | dead => revert h; unfold readPlaceV2; dsimp only; rw [hTy, hSlot]; exact Function.comp False.elim eq_error_not_ok
      | partialTuple _ | movedEnumDiscr _ =>
        revert h; unfold readPlaceV2; dsimp only; rw [hTy, hSlot]; dsimp only
        intro h; have h := iteF_ok (iteF_ok h); revert h
        cases bt with
        | ref _ pt | rawPtr _ pt =>
          dsimp only; intro h; have h := ite_err_ok h; revert h
          cases layoutOfTyV2 pt <;> exact Function.comp False.elim eq_error_not_ok
        | _ => exact Function.comp False.elim eq_error_not_ok
      | immediate _ =>
        cases bt with
        | ref _ _ => exact readPlaceV2_deref1_ref_imm hTy hSlot h
        | rawPtr _ _ => exact readPlaceV2_deref1_raw_imm hTy hSlot h
        | _ =>
          exact readPlaceV2_deref1_bad_ty hTy hSlot
            (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc) h
      | indirect _ =>
        cases bt with
        | ref _ _ => exact readPlaceV2_deref1_ref_ind hTy hSlot h
        | rawPtr _ _ => exact readPlaceV2_deref1_raw_ind hTy hSlot h
        | _ =>
          exact readPlaceV2_deref1_bad_ty hTy hSlot
            (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc) h

private theorem readPlaceV2_copy_derefN_any {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {p2 : ProjectionElem} {rest2 : List ProjectionElem} {t : MirTy}
    {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false ⟨k, .deref :: p2 :: rest2⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
        dsimp only
        intro h
        have h := iteT_ok (iteF_ok h)
        revert h
        cases resolveIndexProjsV2 bl l m (p2 :: rest2) with
        | error _ => intro h; cases h
        | ok _ =>
          dsimp only
          cases bt with
          | ref _ _ => exact readDerefProjectedV2_frame
          | rawPtr _ _ => exact readDerefProjectedV2_frame
          | _ => exact Function.comp False.elim eq_error_not_ok

private theorem readPlaceV2_copy_ind_mp_frame {l : List LocalSlot}
    {m : MemoryState} {bt : MirTy} {mp : MemPlace}
    {ps : List ProjectionElem} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : ((match projectMemoryPlaceV2 m mp.allocId mp.offset bt [] ps with
      | .error k => .error k
      | .ok (leafTy, off) =>
        match loadPlaceLeafAtV2 m bt ps leafTy ⟨mp.allocId, off⟩ with
        | .error k => .error k
        | .ok optVal => .ok (leafTy, optVal, l, m)) :
      Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)) =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases projectMemoryPlaceV2 m mp.allocId mp.offset bt [] ps with
  | error _ => intro h; cases h
  | ok r =>
    cases r with
    | mk lt off =>
      dsimp only
      exact readDerefProjectedV2_loadPlace_frame

private theorem readPlaceV2_copy_field_any {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {idx : Nat} {fTy : MirTy} {rest : List ProjectionElem}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false ⟨k, .field idx fTy :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | immediate o' =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.field idx fTy :: rest) with
        | error _ => intro h; cases h
        | ok ps =>
          dsimp only
          cases o' with
          | none => intro h; cases h
          | some v =>
            dsimp only
            cases projectValFieldV2 bt v ps with
            | error _ => intro h; cases h
            | ok r => cases r with | mk _ _ => dsimp only; intro h; cases h; exact ⟨rfl, rfl⟩
      | indirect mp =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.field idx fTy :: rest) with
        | error _ => intro h; cases h
        | ok ps => dsimp only; exact readPlaceV2_copy_ind_mp_frame
      | partialTuple fs =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.field idx fTy :: rest) with
        | error _ => exact Function.comp False.elim eq_error_not_ok
        | ok _ =>
          dsimp only
          intro h
          have h := ite_err_ok h
          revert h
          cases bt with
          | tuple ts =>
            dsimp only
            cases Trusted.MirSemantics.getElem? ts idx with
            | none => exact Function.comp False.elim eq_error_not_ok
            | some _ =>
              cases Trusted.MirSemantics.getElem? fs idx with
              | none => exact Function.comp False.elim eq_error_not_ok
              | some oe =>
                cases oe with
                | none => exact Function.comp False.elim eq_error_not_ok
                | some _ => dsimp only; intro h; exact ok_pair_frame (ite_err_ok h)
          | _ => exact Function.comp False.elim eq_error_not_ok
      | movedEnumDiscr _ =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.field idx fTy :: rest) <;>
          (intro h; cases h)

private theorem readPlaceV2_copy_constantIndex_any {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {a b : Nat} {c : Bool} {rest : List ProjectionElem}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false ⟨k, .constantIndex a b c :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.constantIndex a b c :: rest) <;>
          (intro h; cases h)
      | immediate o' =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.constantIndex a b c :: rest) with
        | error _ => intro h; cases h
        | ok ps =>
          dsimp only
          cases o' with
          | none => intro h; cases h
          | some v =>
            dsimp only
            cases projectValFieldV2 bt v ps with
            | error _ => intro h; cases h
            | ok r => cases r with | mk _ _ => dsimp only; intro h; cases iteF_ok h; exact ⟨rfl, rfl⟩
      | indirect mp =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.constantIndex a b c :: rest) with
        | error _ => intro h; cases h
        | ok ps => dsimp only; exact readPlaceV2_copy_ind_mp_frame

private theorem readPlaceV2_copy_subslice_any {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {a b : Nat} {c : Bool} {rest : List ProjectionElem}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false ⟨k, .subslice a b c :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.subslice a b c :: rest) <;>
          (intro h; cases h)
      | immediate o' =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.subslice a b c :: rest) with
        | error _ => intro h; cases h
        | ok ps =>
          dsimp only
          cases o' with
          | none => intro h; cases h
          | some v =>
            dsimp only
            cases projectValFieldV2 bt v ps with
            | error _ => intro h; cases h
            | ok r =>
              cases r with
              | mk _ _ =>
                dsimp only; intro h; cases iteF_ok h; exact ⟨rfl, rfl⟩
      | indirect mp =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.subslice a b c :: rest) with
        | error _ => intro h; cases h
        | ok ps => dsimp only; exact readPlaceV2_copy_ind_mp_frame

private theorem readPlaceV2_copy_downcast_any {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : Nat} {rest : List ProjectionElem}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false ⟨k, .downcast d :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.downcast d :: rest) <;>
          (intro h; cases h)
      | immediate o' =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.downcast d :: rest) with
        | error _ => intro h; cases h
        | ok ps =>
          dsimp only
          cases o' with
          | none => intro h; cases h
          | some v =>
            dsimp only
            cases projectValFieldV2 bt v ps with
            | error _ => intro h; cases h
            | ok r => cases r with | mk _ _ => dsimp only; intro h; cases iteF_ok h; exact ⟨rfl, rfl⟩
      | indirect mp =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.downcast d :: rest) with
        | error _ => intro h; cases h
        | ok ps => dsimp only; exact readPlaceV2_copy_ind_mp_frame

private theorem readPlaceV2_copy_index_any {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : LocalId} {rest : List ProjectionElem}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false ⟨k, .index d :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold readPlaceV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.index d :: rest) <;>
          (intro h; cases h)
      | immediate o' =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.index d :: rest) with
        | error _ => intro h; cases h
        | ok ps =>
          dsimp only
          cases o' with
          | none => intro h; cases h
          | some v =>
            dsimp only
            cases projectValFieldV2 bt v ps with
            | error _ => intro h; cases h
            | ok r => cases r with | mk _ _ => dsimp only; intro h; cases iteF_ok h; exact ⟨rfl, rfl⟩
      | indirect mp =>
        dsimp only
        intro h
        have h := iteF_ok h
        revert h
        cases resolveIndexProjsV2 bl l m (.index d :: rest) with
        | error _ => intro h; cases h
        | ok ps => dsimp only; exact readPlaceV2_copy_ind_mp_frame

/-- `readPlaceV2_copy_frame` for the projection `[]` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_nil_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, []⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_nil_any h

/-- `readPlaceV2_copy_frame` for the projection `[]` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_nil_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, []⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_nil_any h

/-- `readPlaceV2_copy_frame` for the projection `[]` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_nil_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, []⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_nil_any h

/-- `readPlaceV2_copy_frame` for the projection `[.deref]` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_deref1_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_deref1_any h

/-- `readPlaceV2_copy_frame` for the projection `[.deref]` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_deref1_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_deref1_any h

/-- `readPlaceV2_copy_frame` for the projection `[.deref]` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_deref1_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, [.deref]⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_deref1_any h

/-- `readPlaceV2_copy_frame` for the projection `.deref :: p2 :: rest2` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_derefN_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {p2 : ProjectionElem} {rest2 : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .deref :: p2 :: rest2⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_derefN_any h

/-- `readPlaceV2_copy_frame` for the projection `.deref :: p2 :: rest2` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_derefN_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {p2 : ProjectionElem} {rest2 : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .deref :: p2 :: rest2⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_derefN_any h

/-- `readPlaceV2_copy_frame` for the projection `.deref :: p2 :: rest2` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_derefN_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {p2 : ProjectionElem} {rest2 : List ProjectionElem} {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .deref :: p2 :: rest2⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_derefN_any h

/-- `readPlaceV2_copy_frame` for the projection `.field idx fTy :: rest` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_field_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {idx : Nat} {fTy : MirTy} {rest : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .field idx fTy :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_field_any h

/-- `readPlaceV2_copy_frame` for the projection `.field idx fTy :: rest` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_field_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {idx : Nat} {fTy : MirTy} {rest : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .field idx fTy :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_field_any h

/-- `readPlaceV2_copy_frame` for the projection `.field idx fTy :: rest` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_field_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {idx : Nat} {fTy : MirTy} {rest : List ProjectionElem}
    {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .field idx fTy :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_field_any h

/-- `readPlaceV2_copy_frame` for the projection
`.constantIndex a b c :: rest` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_constantIndex_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {a b : Nat} {c : Bool} {rest : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .constantIndex a b c :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_constantIndex_any h

/-- `readPlaceV2_copy_frame` for the projection
`.constantIndex a b c :: rest` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_constantIndex_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {a b : Nat} {c : Bool} {rest : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .constantIndex a b c :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_constantIndex_any h

/-- `readPlaceV2_copy_frame` for the projection
`.constantIndex a b c :: rest` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_constantIndex_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {a b : Nat} {c : Bool} {rest : List ProjectionElem} {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .constantIndex a b c :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_constantIndex_any h

/-- `readPlaceV2_copy_frame` for the projection `.downcast d :: rest` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_downcast_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : Nat} {rest : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .downcast d :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_downcast_any h

/-- `readPlaceV2_copy_frame` for the projection `.downcast d :: rest` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_downcast_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : Nat} {rest : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .downcast d :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_downcast_any h

/-- `readPlaceV2_copy_frame` for the projection `.downcast d :: rest` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_downcast_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : Nat} {rest : List ProjectionElem} {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .downcast d :: rest⟩ =
      .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_downcast_any h

/-- `readPlaceV2_copy_frame` for the projection `.index d :: rest` of an
`immediate` slot. -/
theorem readPlaceV2_copy_frame_index_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : LocalId} {rest : List ProjectionElem} {o' : Option Val}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o'))
    (h : readPlaceV2 bl l m false ⟨k, .index d :: rest⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_index_any h

/-- `readPlaceV2_copy_frame` for the projection `.index d :: rest` of an
`indirect` slot. -/
theorem readPlaceV2_copy_frame_index_ind {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : LocalId} {rest : List ProjectionElem} {mp : MemPlace}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : readPlaceV2 bl l m false ⟨k, .index d :: rest⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_index_any h

/-- `readPlaceV2_copy_frame` for the projection `.index d :: rest` of a
`partialTuple` slot. -/
theorem readPlaceV2_copy_frame_index_pt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {d : LocalId} {rest : List ProjectionElem} {fs : List (Option Val)}
    {t : MirTy} {o : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.partialTuple fs))
    (h : readPlaceV2 bl l m false ⟨k, .index d :: rest⟩ = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  have _ := hSlot; exact readPlaceV2_copy_index_any h

/-- A successful non-moving read of any place leaves the locals and memory
unchanged. -/
theorem readPlaceV2_copy_frame {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {place : Place} {t : MirTy} {o : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m false place = .ok (t, o, l1, m1)) :
    l1 = l ∧ m1 = m := by
  cases place with
  | mk k projs =>
    cases projs with
    | nil => exact readPlaceV2_copy_nil_any h
    | cons p rest =>
      cases p with
      | deref =>
        cases rest with
        | nil => exact readPlaceV2_copy_deref1_any h
        | cons _ _ => exact readPlaceV2_copy_derefN_any h
      | field _ _ => exact readPlaceV2_copy_field_any h
      | constantIndex _ _ _ => exact readPlaceV2_copy_constantIndex_any h
      | subslice _ _ _ => exact readPlaceV2_copy_subslice_any h
      | downcast _ => exact readPlaceV2_copy_downcast_any h
      | index _ => exact readPlaceV2_copy_index_any h
      | unsupported =>
        revert h
        unfold readPlaceV2
        dsimp only
        cases Trusted.MirSemantics.getElem? bl k with
        | none => intro h; cases h
        | some _ =>
          cases Trusted.MirSemantics.getElem? l k with
          | none => intro h; cases h
          | some slot => cases slot <;> (intro h; cases h)

/-! ## Discriminants -/


/-- The discriminant of a fieldless enum value leaves the locals and memory
unchanged. -/
theorem evalDiscriminantOfVal_frame {ety : EnumTy} {o : Option Val}
    {l : List LocalSlot} {m : MemoryState} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (h : evalDiscriminantOfVal ety o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalDiscriminantOfVal
  cases ety.tagRepr with
  | zeroSized =>
    cases o with
    | none =>
      cases Trusted.MirSemantics.getElem? ety.discriminants 0 with
      | none =>
        intro h
        repeat (have h := ite_err_ok h)
        cases h
      | some d =>
        intro h
        repeat (have h := ite_err_ok h)
        cases h
        exact ⟨rfl, rfl⟩
    | some w =>
      cases w with
      | enumVal e' n =>
        cases Trusted.MirSemantics.getElem? ety.discriminants 0 with
        | none =>
          intro h
          have h := ite_err_ok h
          cases ite_ok_cases h with
          | inl h => cases h
          | inr h => cases h
        | some d =>
          intro h
          have h := ite_err_ok h
          cases ite_ok_cases h with
          | inl h => cases h; exact ⟨rfl, rfl⟩
          | inr h => cases h
      | _ =>
        intro h
        repeat (have h := ite_err_ok h)
        cases h
  | scalar a b =>
    cases o with
    | none =>
      intro h
      repeat (have h := ite_err_ok h)
      cases h
    | some w =>
      cases w with
      | enumVal e' n =>
        dsimp only
        cases Trusted.MirSemantics.getElem? ety.discriminants n with
        | none =>
          intro h
          have h := ite_err_ok h
          cases ite_ok_cases h with
          | inl h => cases h
          | inr h => cases h
        | some d =>
          intro h
          have h := ite_err_ok h
          cases ite_ok_cases h with
          | inl h => cases h; exact ⟨rfl, rfl⟩
          | inr h => cases h
      | _ =>
        intro h
        repeat (have h := ite_err_ok h)
        cases h

/-- The discriminant of an `Ordering` value leaves the locals and memory
unchanged. -/
theorem evalOrderingDiscriminantOfVal_frame {o : Option Val}
    {l : List LocalSlot} {m : MemoryState} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (h : evalOrderingDiscriminantOfVal o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalOrderingDiscriminantOfVal
  cases o with
  | none => intro h; cases h
  | some w =>
    cases w with
    | ordering ord => intro h; cases h; exact ⟨rfl, rfl⟩
    | _ => exact Function.comp False.elim eq_error_not_ok

/-- The discriminant of a payload enum value: the declared discriminant of
the held variant, with the locals and memory unchanged. -/
theorem evalAdtDiscriminantOfVal_inv {lay : AdtEnumLayout} {ty : MirTy}
    {o : Option Val} {l : List LocalSlot} {m : MemoryState} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalAdtDiscriminantOfVal lay ty o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ i p d, o = some (.adtVal i p) ∧
      Trusted.MirSemantics.getElem? lay.discriminants i = some d ∧
      v = .scalar ⟨lay.discrWidth, lay.discrSigned,
        truncateBits lay.discrWidth (BitVec.ofNat 128 d)⟩ := by
  revert h
  unfold evalAdtDiscriminantOfVal
  intro h
  have h := ite_err_ok h
  revert h
  cases o with
  | none => intro h; cases h
  | some w =>
    cases w with
    | adtVal i p =>
      dsimp only
      cases hD : Trusted.MirSemantics.getElem? lay.discriminants i with
      | none => intro h; cases h
      | some d => intro h; cases h; exact ⟨rfl, rfl, i, p, d, rfl, hD, rfl⟩
    | _ => exact Function.comp False.elim eq_error_not_ok

/-- The discriminant of a payload enum value leaves the locals and memory
unchanged. -/
theorem evalAdtDiscriminantOfVal_frame {lay : AdtEnumLayout} {ty : MirTy}
    {o : Option Val} {l : List LocalSlot} {m : MemoryState} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalAdtDiscriminantOfVal lay ty o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m :=
  let ⟨hl, hm, _⟩ := evalAdtDiscriminantOfVal_inv h
  ⟨hl, hm⟩

/-- The discriminant of an `Option<T>` value leaves the locals and memory
unchanged. -/
theorem evalOptionDiscriminantOfVal_frame {o : Option Val}
    {l : List LocalSlot} {m : MemoryState} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalOptionDiscriminantOfVal o l m = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalOptionDiscriminantOfVal
  cases o with
  | none => intro h; cases h
  | some w =>
    cases w with
    | optionVal ov => cases ov <;> (intro h; cases h; exact ⟨rfl, rfl⟩)
    | _ => exact Function.comp False.elim eq_error_not_ok

/-- `discriminant _k` of an unprojected immediate local leaves the locals
and memory unchanged. -/
theorem evalRvalueV2_discriminant_imm {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {k : LocalId} {o : Option Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate o))
    (h : evalRvalueV2 bl l m ty (.discriminant ⟨k, []⟩) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hSlot]
  intro h
  have h := iteF_ok h
  revert h
  cases Trusted.MirSemantics.getElem? bl k with
  | none => intro h; cases h
  | some st =>
    cases st with
    | enum _ => intro h; exact evalDiscriminantOfVal_frame (ite_err_ok h)
    | ordering => intro h; exact evalOrderingDiscriminantOfVal_frame (ite_err_ok h)
    | option _ => intro h; exact evalOptionDiscriminantOfVal_frame (ite_err_ok h)
    | adtEnum _ _ => intro h; exact evalAdtDiscriminantOfVal_frame h
    | recAdt _ d =>
      cases d with
      | adtEnum _ _ => intro h; exact evalAdtDiscriminantOfVal_frame h
      | _ => exact Function.comp False.elim eq_error_not_ok
    | _ => exact Function.comp False.elim eq_error_not_ok

/-- `discriminant _k` of an immediate payload enum local holding variant `i`:
the declared discriminant of variant `i`, with the locals and memory
unchanged. -/
theorem evalRvalueV2_discriminant_imm_adt {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {k : LocalId}
    {lay : AdtEnumLayout} {vs : List MirTy} {i : Nat} {p : Val} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hTy : Trusted.MirSemantics.getElem? bl k = some (.adtEnum lay vs))
    (hSlot : Trusted.MirSemantics.getElem? l k =
      some (.immediate (some (.adtVal i p))))
    (h : evalRvalueV2 bl l m ty (.discriminant ⟨k, []⟩) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧ ∃ d,
      Trusted.MirSemantics.getElem? lay.discriminants i = some d ∧
      v = .scalar ⟨lay.discrWidth, lay.discrSigned,
        truncateBits lay.discrWidth (BitVec.ofNat 128 d)⟩ := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hSlot, hTy]
  intro h
  let ⟨hl, hm, i', p', d, ho, hd, hv⟩ :=
      evalAdtDiscriminantOfVal_inv (iteF_ok h)
  injection ho with ho
  injection ho with hi _
  subst hi
  exact ⟨hl, hm, d, hd, hv⟩

/-- `discriminant _k` of an unprojected in-memory local leaves the locals
and memory unchanged. -/
theorem evalRvalueV2_discriminant_indirect {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {k : LocalId}
    {mp : MemPlace} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.indirect mp))
    (h : evalRvalueV2 bl l m ty (.discriminant ⟨k, []⟩) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hSlot]
  intro h
  have h := iteF_ok h
  revert h
  cases Trusted.MirSemantics.getElem? bl k with
  | none => exact Function.comp False.elim eq_error_not_ok
  | some st =>
    dsimp only
    cases layoutOfTyV2 st with
    | none => exact Function.comp False.elim eq_error_not_ok
    | some lay =>
      dsimp only
      cases readMemDiscriminantV2 m mp.allocId mp.offset lay.alignLog2 st ty with
      | error _ => exact Function.comp False.elim eq_error_not_ok
      | ok _ => intro h; cases h; exact ⟨rfl, rfl⟩

/-- `discriminant place` of a projected place, such as `(*_2).f3`, leaves
the locals and memory unchanged. -/
theorem evalRvalueV2_discriminant_proj {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {place : Place}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hNe : place.projection.isEmpty = false)
    (h : evalRvalueV2 bl l m ty (.discriminant place) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hNe]
  intro h
  have h := iteT_ok h
  revert h
  cases hR : readPlaceV2 bl l m false place with
  | error _ =>
    cases readProjMemDiscriminantV2 bl l m ty place with
    | error _ => intro h; cases h
    | ok opt =>
      cases opt with
      | none => intro h; cases h
      | some _ => intro h; cases h; exact ⟨rfl, rfl⟩
  | ok r =>
    cases r with
    | mk st r2 =>
      cases r2 with
      | mk o r3 =>
        cases r3 with
        | mk la ma =>
          let ⟨hla, hma⟩ := readPlaceV2_copy_frame hR
          subst hla hma
          cases o with
          | some _ =>
            dsimp only
            cases st with
            | enum _ => intro h; exact evalDiscriminantOfVal_frame (ite_err_ok h)
            | ordering => intro h; exact evalOrderingDiscriminantOfVal_frame (ite_err_ok h)
            | option _ => intro h; exact evalOptionDiscriminantOfVal_frame (ite_err_ok h)
            | adtEnum _ _ => intro h; exact evalAdtDiscriminantOfVal_frame h
            | recAdt _ d =>
              cases d with
              | adtEnum _ _ => intro h; exact evalAdtDiscriminantOfVal_frame h
              | bool | int _ _ | unit | never | char | str | ordering | enum _ | tuple _
              | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
              | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _
              | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _
              | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
                exact Function.comp False.elim eq_error_not_ok
            | bool | int _ _ | unit | never | char | str | tuple _ | ref _ _
            | rawPtr _ _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
            | rangeFrom _ | range _ | struct_ _ _ | recSelf _ | nonZero _ _ | float _
            | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _
            | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
              exact Function.comp False.elim eq_error_not_ok
          | none =>
            dsimp only
            cases readProjMemDiscriminantV2 bl la ma ty place with
            | error _ => intro h; cases h
            | ok opt =>
              cases opt with
              | some _ => intro h; cases h; exact ⟨rfl, rfl⟩
              | none =>
                dsimp only
                cases st with
                | enum _ => intro h; exact evalDiscriminantOfVal_frame (ite_err_ok h)
                | ordering => intro h; exact evalOrderingDiscriminantOfVal_frame (ite_err_ok h)
                | option _ => intro h; exact evalOptionDiscriminantOfVal_frame (ite_err_ok h)
                | adtEnum _ _ => intro h; exact evalAdtDiscriminantOfVal_frame h
                | recAdt _ d =>
                  cases d with
                  | adtEnum _ _ => intro h; exact evalAdtDiscriminantOfVal_frame h
                  | bool | int _ _ | unit | never | char | str | ordering | enum _ | tuple _
                  | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
                  | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _
                  | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _
                  | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
                    exact Function.comp False.elim eq_error_not_ok
                | bool | int _ _ | unit | never | char | str | tuple _ | ref _ _
                | rawPtr _ _ | slice _ | array _ _ | vec _ | box _ | rangeTo _
                | rangeFrom _ | range _ | struct_ _ _ | recSelf _ | nonZero _ _ | float _
                | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _
                | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
                  exact Function.comp False.elim eq_error_not_ok

/-! ## Projected Copies -/

/-- `use (copy place)` of any place, such as `*_k`, `(*_k).f3.as1.f0`, or
`(_k as 1).f0`: nothing changed. -/
theorem evalRvalueV2_use_copy_frame {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {place : Place} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.use (.copy place)) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m :=
  let ⟨_, hO⟩ := evalRvalueV2_use_inv h
  readPlaceV2_copy_frame hO

/-! ## Enum Aggregates -/

/-- A payload enum aggregate evaluates its fields as arguments and holds
their values as the `.tuple` of variant `vi`. -/
theorem evalRvalueV2_aggregateAdtEnum_inv {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {fields : List Operand} {vs : List MirTy}
    {lay : LayoutData} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay)
    (h : evalRvalueV2 bl l m ty (.aggregateAdtEnum enumTy vi fields) =
      .ok (v, l1, m1)) :
    ∃ ta, evalArgOperandsV2 bl l m fields = .ok (ta, l1, m1) ∧
      v = .adtVal vi (.tuple (argValues ta)) := by
  revert h
  unfold evalRvalueV2
  dsimp only
  rw [hV, hL]
  dsimp only
  cases Trusted.MirSemantics.getElem? vs vi with
  | none => intro h; cases h
  | some vt =>
    cases vt with
    | struct_ sl fieldTys =>
      dsimp only
      intro h
      have h2 := ite_err_ok h
      revert h2
      cases hA : evalArgOperandsV2 bl l m fields with
      | error e => intro h2; cases h2
      | ok r =>
        cases r with
        | mk ta r2 =>
          cases r2 with
          | mk la ma =>
            dsimp only
            intro h2
            have h3 := ite_err_ok h2
            cases h3
            exact ⟨ta, rfl, rfl⟩
    | _ => exact Function.comp False.elim eq_error_not_ok

/-- A payload enum aggregate whose fields are copies and moves of
unprojected immediate locals. -/
theorem evalRvalueV2_aggregateAdtEnum_imm {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {fields : List Operand} {vs : List MirTy}
    {lay : LayoutData} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay) (hI : ImmArgsV2 l fields)
    (h : evalRvalueV2 bl l m ty (.aggregateAdtEnum enumTy vi fields) =
      .ok (v, l1, m1)) :
    ∃ ta, m1 = m ∧ ArgsReadV2 bl l fields ta l1 ∧
      v = .adtVal vi (.tuple (argValues ta)) :=
  let ⟨ta, hA, hv⟩ := evalRvalueV2_aggregateAdtEnum_inv hV hL h
  let ⟨hm, hR⟩ := evalArgOperandsV2_imm hI hA
  ⟨ta, hm, hR, hv⟩

/-- A payload enum aggregate of one moved immediate local, such as
`Ok(move _99)`. -/
theorem evalRvalueV2_aggregateAdtEnum_move1 {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {vs : List MirTy} {lay : LayoutData} {k : LocalId}
    {tyk : MirTy} {x : Val} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay)
    (hTy : Trusted.MirSemantics.getElem? bl k = some tyk)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty
      (.aggregateAdtEnum enumTy vi [.move ⟨k, []⟩]) = .ok (v, l1, m1)) :
    v = .adtVal vi (.tuple [x]) ∧
      Trusted.MirSemantics.setElem? l k (liveUninitSlot tyk) = some l1 ∧
      m1 = m := by
  let ⟨ta, hA, hv⟩ := evalRvalueV2_aggregateAdtEnum_inv hV hL h
  let ⟨hta, hl, hm⟩ := evalArgOperandsV2_move1 hTy hSlot hA
  subst hta
  exact ⟨hv, hl, hm⟩

/-- A payload enum aggregate of one copied immediate local. -/
theorem evalRvalueV2_aggregateAdtEnum_copy1 {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {vs : List MirTy} {lay : LayoutData} {k : LocalId}
    {x : Val} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay)
    (hSlot : Trusted.MirSemantics.getElem? l k = some (.immediate (some x)))
    (h : evalRvalueV2 bl l m ty
      (.aggregateAdtEnum enumTy vi [.copy ⟨k, []⟩]) = .ok (v, l1, m1)) :
    v = .adtVal vi (.tuple [x]) ∧ l1 = l ∧ m1 = m := by
  have hI : ImmArgsV2 l [.copy ⟨k, []⟩] := by
    unfold ImmArgsV2
    exact ⟨⟨k, some x, Or.inl rfl, hSlot⟩, True.intro⟩
  let ⟨ta, hm, hR, hv⟩ := evalRvalueV2_aggregateAdtEnum_imm hV hL hI h
  unfold ArgsReadV2 at hR
  let ⟨tyk, x', ta', _, hG, hta, hRest⟩ := hR
  unfold ArgsReadV2 at hRest
  let ⟨hta', hl⟩ := hRest
  rw [hSlot] at hG
  injection hG with hG
  injection hG with hG
  injection hG with hG
  subst hG hta' hta
  exact ⟨hv, hl, hm⟩

/-- A payload enum aggregate with no fields. -/
theorem evalRvalueV2_aggregateAdtEnum_nil {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty enumTy : MirTy}
    {vi : Nat} {vs : List MirTy} {lay : LayoutData} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (hV : adtVariantsV2 enumTy = some vs)
    (hL : layoutOfTyV2 enumTy = some lay)
    (h : evalRvalueV2 bl l m ty (.aggregateAdtEnum enumTy vi []) =
      .ok (v, l1, m1)) :
    v = .adtVal vi (.tuple []) ∧ l1 = l ∧ m1 = m := by
  let ⟨ta, hA, hv⟩ := evalRvalueV2_aggregateAdtEnum_inv hV hL h
  unfold evalArgOperandsV2 at hA
  cases hA
  exact ⟨hv, rfl, rfl⟩

/-! ## Core Calls -/

/-- `Vec::len` returns a `usize`. -/
theorem evalVecLen_inv {m : MemoryState} {elem : MirTy} {p : PtrVal}
    {v : Val} (h : evalVecLen m elem p = .ok v) :
    ∃ n, v = usizeScalarVal n := by
  revert h
  unfold evalVecLen
  cases readVecFromRef m false elem p with
  | error e => intro h; cases h
  | ok w => intro h; cases h; exact ⟨_, rfl⟩

/-- Unwrap `CoreCallOutcome.ofExcept` from a `.ok` outcome. -/
theorem ofExcept_ok {e : Except FaultKind (Val × MemoryState)} {v : Val}
    {m : MemoryState} (h : CoreCallOutcome.ofExcept e = .ok v m) :
    e = .ok (v, m) := by
  cases e with
  | error _ => cases h
  | ok p =>
    cases p with
    | mk v' m' => cases h; rfl

/-- `Vec::index` returns a thin pointer, memory unchanged. -/
theorem evalVecIndex_inv {m m' : MemoryState} {rm : Mutability} {elem : MirTy}
    {p : PtrVal} {i : UInt64} {v : Val}
    (h : evalVecIndexOutcome m rm elem p i = .ok v m') :
    m' = m ∧ ∃ q, v = .ptr q := by
  revert h
  unfold evalVecIndexOutcome
  dsimp only
  cases readVecFromRef m (Mutability.beq rm .mut) elem p with
  | error e => intro h; cases h
  | ok w =>
    cases layoutOfTyV2 elem with
    | none => intro h; cases h
    | some lay =>
      dsimp only
      cases !Nat.blt i.toNat w.len.toNat with
      | true => intro h; cases h
      | false =>
        cases ptrAdvanceElem m lay.size w.ptr i.toNat with
        | error e => intro h; cases h
        | ok q =>
          dsimp only
          cases refValidInMem m rm elem (.ptr q) with
          | error e => intro h; cases h
          | ok u => intro h; cases h; exact ⟨rfl, q, rfl⟩

/-- `Vec::deref` returns a slice pointer. -/
theorem evalVecDeref_inv {m : MemoryState} {rm : Mutability} {elem : MirTy}
    {p : PtrVal} {v : Val} (h : evalVecDeref m rm elem p = .ok v) :
    ∃ q n, v = .slicePtr q n := by
  revert h
  unfold evalVecDeref
  dsimp only
  cases readVecFromRef m (Mutability.beq rm .mut) elem p with
  | error e => intro h; cases h
  | ok w =>
    dsimp only
    cases refValidInMem m rm (.slice elem) (.slicePtr w.ptr w.len) with
    | error e => intro h; cases h
    | ok u => intro h; cases h; exact ⟨_, _, rfl⟩

/-- `vecLen` leaves memory unchanged and returns a `usize`. -/
theorem execCoreCallOpWithMem_vecLen {m : MemoryState}
    {ta : List (MirTy × Val)} {ty : MirTy} {v : Val} {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m .vecLen ta ty = .ok v m') :
    m' = m ∧ ∃ n, v = usizeScalarVal n := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible
  dsimp only
  cases ta with
  | nil => exact Function.comp False.elim fault_not_ok
  | cons a rest =>
    cases a with
    | mk aty av =>
      cases aty with
      | ref _ pt =>
        cases pt with
        | vec elem =>
          cases av with
          | ptr p =>
            cases rest with
            | cons _ _ => exact Function.comp False.elim fault_not_ok
            | nil =>
              dsimp only
              cases MirTy.beq ty (.int .isize false) with
              | false => exact Function.comp False.elim fault_not_ok
              | true =>
                cases hV : evalVecLen m elem p with
                | error _ => exact Function.comp False.elim fault_not_ok
                | ok _ => intro h; cases h; exact ⟨rfl, evalVecLen_inv hV⟩
          | _ => exact Function.comp False.elim fault_not_ok
        | _ => exact Function.comp False.elim fault_not_ok
      | _ => exact Function.comp False.elim fault_not_ok

/-- `vecDeref` leaves memory unchanged and returns a slice pointer. -/
theorem execCoreCallOpWithMem_vecDeref {m : MemoryState}
    {ta : List (MirTy × Val)} {ty : MirTy} {v : Val} {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m .vecDeref ta ty = .ok v m') :
    m' = m ∧ ∃ q n, v = .slicePtr q n := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible
  dsimp only
  cases ta with
  | nil => exact Function.comp False.elim fault_not_ok
  | cons a rest =>
    cases a with
    | mk aty av =>
      cases aty with
      | ref _ pt =>
        cases pt with
        | vec elem =>
          cases av with
          | ptr p =>
            cases rest with
            | cons _ _ => exact Function.comp False.elim fault_not_ok
            | nil =>
              dsimp only
              cases MirTy.beq ty (.ref .shared (.slice elem)) with
              | false => exact Function.comp False.elim fault_not_ok
              | true =>
                cases hV : evalVecDeref m .shared elem p with
                | error _ => exact Function.comp False.elim fault_not_ok
                | ok _ => intro h; cases h; exact ⟨rfl, evalVecDeref_inv hV⟩
          | _ => exact Function.comp False.elim fault_not_ok
        | _ => exact Function.comp False.elim fault_not_ok
      | _ => exact Function.comp False.elim fault_not_ok

/-- `vecIndex` leaves memory unchanged and returns a thin pointer. -/
theorem execCoreCallOpWithMem_vecIndex {m : MemoryState}
    {ta : List (MirTy × Val)} {ty : MirTy} {v : Val} {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m .vecIndex ta ty = .ok v m') :
    m' = m ∧ ∃ q, v = .ptr q := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
  dsimp only
  cases ta with
  | nil => exact Function.comp False.elim fault_not_ok
  | cons a rest =>
    cases a with
    | mk aty av =>
      cases aty with
      | ref _ pt =>
        cases pt with
        | vec elem =>
          cases av with
          | ptr _ =>
            cases rest with
            | nil => exact Function.comp False.elim fault_not_ok
            | cons b rest2 =>
              cases b with
              | mk bty bv =>
                cases bty with
                | int w s =>
                  cases w with
                  | isize =>
                    cases s with
                    | true => exact Function.comp False.elim fault_not_ok
                    | false =>
                      cases bv with
                      | scalar _ =>
                        cases rest2 with
                        | cons _ _ => exact Function.comp False.elim fault_not_ok
                        | nil =>
                          dsimp only
                          cases MirTy.beq ty (.ref .shared elem) with
                          | false => exact Function.comp False.elim fault_not_ok
                          | true => exact evalVecIndex_inv
                      | _ => exact Function.comp False.elim fault_not_ok
                  | _ => exact Function.comp False.elim fault_not_ok
                | _ => exact Function.comp False.elim fault_not_ok
          | _ => exact Function.comp False.elim fault_not_ok
        | _ => exact Function.comp False.elim fault_not_ok
      | _ => exact Function.comp False.elim fault_not_ok

/-- `optionIsNone` leaves memory unchanged and returns a `bool`. -/
theorem execCoreCallOpWithMem_optionIsNone {m : MemoryState}
    {inner : MirTy} {ta : List (MirTy × Val)} {ty : MirTy} {v : Val}
    {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m (.optionIsNone inner) ta ty = .ok v m') :
    m' = m ∧ ∃ b, v = .bool b := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible execCoreCallWithMemOutcome
    execCoreContractOpOutcome
  dsimp only
  intro h
  have h := ofExcept_ok h
  revert h
  unfold execCoreContractOpInfallible
  dsimp only
  cases ta with
  | nil => exact Function.comp False.elim eq_error_not_ok
  | cons a rest =>
    cases a with
    | mk aty av =>
      cases aty with
      | ref mu pt =>
        cases pt with
        | option _ =>
          cases av with
          | ptr p =>
            cases rest with
            | cons _ _ => exact Function.comp False.elim eq_error_not_ok
            | nil =>
              dsimp only
              intro h
              have h := ite_err_ok h
              revert h
              cases loadOptionRefV2 m mu inner p with
              | error _ => exact Function.comp False.elim eq_error_not_ok
              | ok _ => intro h; cases h; exact ⟨rfl, _, rfl⟩
          | _ => exact Function.comp False.elim eq_error_not_ok
        | adtEnum lay vs =>
          cases av with
          | ptr p =>
            cases rest with
            | cons _ _ => exact Function.comp False.elim eq_error_not_ok
            | nil =>
              dsimp only
              intro h
              have h := ite_err_ok h
              revert h
              cases loadAdtRefVariantV2 m mu (.adtEnum lay vs) p with
              | error _ => exact Function.comp False.elim eq_error_not_ok
              | ok _ => intro h; cases h; exact ⟨rfl, _, rfl⟩
          | _ => exact Function.comp False.elim eq_error_not_ok
        | _ => exact Function.comp False.elim eq_error_not_ok
      | _ => exact Function.comp False.elim eq_error_not_ok

/-! ## Drops and Place Mentions -/

/-- The drop glue of an immediate local of type `ty` holding `o` released
memory `m` as `m1`. -/
@[expose] def DropGlueImmV2 (m : MemoryState) (ty : MirTy) (o : Option Val)
    (m1 : MemoryState) : Prop :=
  (tyNeedsDropV2 ty = false ∧ m1 = m) ∨
    (tyNeedsDropV2 ty = true ∧ ∃ x, o = some x ∧ dropGlueV2 m ty x = .ok m1)

/-- The drop glue of an in-memory local of type `ty` at `mp` released memory
`m` as `m1`. -/
@[expose] def DropGlueIndV2 (m : MemoryState) (ty : MirTy) (mp : MemPlace)
    (m1 : MemoryState) : Prop :=
  (tyNeedsDropV2 ty = false ∧ m1 = m) ∨
    (tyNeedsDropV2 ty = true ∧ ∃ x, loadIndirectV2 m ty mp = .ok (some x) ∧
      dropGlueV2 m ty x = .ok m1)

/-- `drop _k` of an unprojected immediate local: for every successful drop
glue and reset of the slot, the continuation at the target block. -/
theorem WlpV2.drop_imm {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : LocalId} {t : BasicBlockId}
    {unwind : UnwindAction} {ty : MirTy} {o : Option Val}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .drop ⟨k, []⟩ t unwind)
    (hTy : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals k =
      some (.immediate o))
    (hK : ∀ m1 l1, DropGlueImmV2 m ty o m1 →
      Trusted.MirSemantics.setElem? frame.locals k (liveUninitSlot ty) =
        some l1 →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 frame t l1 :: callers) cm m1)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_term_frame hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  cases isSupportedV2LocalTy ty with
  | false =>
    rw [ite_bool_true (b := !false) rfl, attachCallers_fault]
    exact True.intro
  | true =>
    rw [ite_bool_false (b := !true) rfl]
    cases hN : tyNeedsDropV2 ty with
    | false =>
      rw [ite_bool_true (b := !false) rfl]
      dsimp only
      cases hS : Trusted.MirSemantics.setElem? frame.locals k
          (liveUninitSlot ty) with
      | none =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | some l1 =>
        dsimp only
        rw [attachCallers_jump]
        exact hK m l1 (Or.inl ⟨hN, rfl⟩) hS
    | true =>
      rw [ite_bool_false (b := !true) rfl]
      cases o with
      | none =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | some x =>
        dsimp only
        cases hD : dropGlueV2 m ty x with
        | error e =>
          dsimp only
          rw [attachCallers_fault]
          exact True.intro
        | ok m1 =>
          dsimp only
          cases hS : Trusted.MirSemantics.setElem? frame.locals k
              (liveUninitSlot ty) with
          | none =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro
          | some l1 =>
            dsimp only
            rw [attachCallers_jump]
            exact hK m1 l1 (Or.inr ⟨hN, x, rfl, hD⟩) hS

/-- `drop _k` of an unprojected in-memory local: for every successful drop
glue and deinitialization of the local's place, the continuation at the
target block. The locals are unchanged. -/
theorem WlpV2.drop_indirect {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : LocalId} {t : BasicBlockId}
    {unwind : UnwindAction} {ty : MirTy} {mp : MemPlace}
    {stop : State → Prop} {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .drop ⟨k, []⟩ t unwind)
    (hTy : Trusted.MirSemantics.getElem? body.locals k = some ty)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals k =
      some (.indirect mp))
    (hK : ∀ m1 m2, DropGlueIndV2 m ty mp m1 →
      deinitIndirectV2 m1 ty mp = .ok m2 →
      WlpV2 p stop post
        (mkStateV2 (frameAtHeadV2 frame t frame.locals :: callers) cm m2)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_term_frame hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  cases isSupportedV2LocalTy ty with
  | false =>
    rw [ite_bool_true (b := !false) rfl, attachCallers_fault]
    exact True.intro
  | true =>
    rw [ite_bool_false (b := !true) rfl]
    cases hN : tyNeedsDropV2 ty with
    | false =>
      rw [ite_bool_true (b := !false) rfl]
      dsimp only
      cases hI : deinitIndirectV2 m ty mp with
      | error e =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok m2 =>
        dsimp only
        rw [attachCallers_jump]
        exact hK m m2 (Or.inl ⟨hN, rfl⟩) hI
    | true =>
      rw [ite_bool_false (b := !true) rfl]
      cases hL : loadIndirectV2 m ty mp with
      | error e =>
        dsimp only
        rw [attachCallers_fault]
        exact True.intro
      | ok o =>
        cases o with
        | none =>
          dsimp only
          rw [attachCallers_fault]
          exact True.intro
        | some x =>
          dsimp only
          cases hD : dropGlueV2 m ty x with
          | error e =>
            dsimp only
            rw [attachCallers_fault]
            exact True.intro
          | ok m1 =>
            dsimp only
            cases hI : deinitIndirectV2 m1 ty mp with
            | error e =>
              dsimp only
              rw [attachCallers_fault]
              exact True.intro
            | ok m2 =>
              dsimp only
              rw [attachCallers_jump]
              exact hK m1 m2 (Or.inr ⟨hN, x, hL, hD⟩) hI

/-- `PlaceMention`: whenever the place reads successfully, the continuation
at the next statement, with the locals and memory unchanged. -/
theorem WlpV2.placeMention {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {place : Place} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.placeMention place))
    (hK : WlpV2 p stop post
      (mkStateV2 (nextStmtV2 frame frame.locals :: callers) cm m)) :
    WlpV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  refine WlpV2.of_step ?_
  rw [evalStepV2_stmt_frame hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  cases readPlaceV2 body.locals frame.locals m false place with
  | error e =>
    dsimp only
    rw [attachCallers_fault]
    exact True.intro
  | ok r =>
    dsimp only
    cases placeMentionZstDerefV2 place r.1 with
    | true =>
      rw [ite_bool_true (b := true) rfl, attachCallers_fault]
      exact True.intro
    | false =>
      rw [ite_bool_false (b := false) rfl, attachCallers_step]
      exact hK

end Anneal.WlpInvV2

end
