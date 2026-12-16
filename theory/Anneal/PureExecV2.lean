-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.WlpInvV2
public import Anneal.VecFrameV2
public import Anneal.InitLemmas

public section

namespace Anneal.PureExecV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2 Anneal.WlpStepV2 Anneal.WlpInvV2 Anneal.VecFrameV2

/-!
# Memory-Pure Calls in Profile v2 (`Anneal.PureExecV2`)

A body is *pure* (`PureBodyV2`) when every statement and terminator it can
execute is drawn from a syntactic fragment that never writes memory and never
moves a local into memory: copies, unprojected moves and scalar, zero-sized
and rodata-bytes constants as operands; scalar, cast, discriminant, aggregate
and dereference-headed borrow rvalues; writes only to unprojected locals; and
calls only to other pure bodies. `pureCall_summary` shows that a call to such
a body returns with memory exactly unchanged, and that its only terminal
outcome is an abort. The proof runs one loop (`wlpLoopV2`) over the callee
frame and any chain of pure frames it pushes, carrying the invariant that no
frame on the chain holds a local in memory (`NoIndV2`).
-/

/-! ## Part I: Locals Held Outside Memory -/

/-- No local is held in memory (`.indirect`). -/
@[expose] def NoIndV2 (l : List LocalSlot) : Prop :=
  ∀ k mp, Trusted.MirSemantics.getElem? l k ≠ some (.indirect mp)

/-- A slot that is not held in memory. -/
@[expose] def NotIndV2 (s : LocalSlot) : Prop :=
  ∀ mp, s ≠ .indirect mp

theorem noInd_setElem {s : LocalSlot} (hs : NotIndV2 s) :
    ∀ {l l1 : List LocalSlot} {k : LocalId}, NoIndV2 l →
      Trusted.MirSemantics.setElem? l k s = some l1 → NoIndV2 l1
  | [], _, _, _, h => by cases h
  | x :: xs, l1, 0, hN, h => by
    injection h with h
    subst h
    intro j mp hj
    cases j with
    | zero =>
      injection hj with hj
      exact hs mp hj
    | succ j => exact hN (j + 1) mp hj
  | x :: xs, l1, k + 1, hN, h => by
    unfold Trusted.MirSemantics.setElem? at h
    cases hX : Trusted.MirSemantics.setElem? xs k s with
    | none => rw [hX] at h; cases h
    | some xs' =>
      rw [hX] at h
      injection h with h
      subst h
      have hT : NoIndV2 xs' :=
        noInd_setElem hs (fun j mp hj => hN (j + 1) mp hj) hX
      intro j mp hj
      cases j with
      | zero =>
        have h0 := hN 0 mp
        exact h0 hj
      | succ j => exact hT j mp hj

theorem notInd_imm (ov : Option Val) : NotIndV2 (.immediate ov) :=
  fun _ h => by cases h

theorem notInd_dead : NotIndV2 .dead := fun _ h => by cases h

theorem notInd_liveUninit (ty : MirTy) : NotIndV2 (liveUninitSlot ty) := by
  intro mp h
  unfold liveUninitSlot at h
  cases ty with
  | unit => cases h
  | enum ety =>
    cases hz : isZstEnumTy ety with
    | true => dsimp only at h; rw [hz] at h; cases h
    | false => dsimp only at h; rw [hz] at h; cases h
  | _ => cases h

theorem noInd_initLocals (body : Body) (args : List Val) :
    ∀ (idx : Nat) (tys : List MirTy),
      NoIndV2 (initLocalsLoop body args idx tys)
  | _, [] => fun k mp h => by cases k <;> cases h
  | idx, ty :: rest => by
    have hT := noInd_initLocals body args (idx + 1) rest
    have hS : NotIndV2 (if Nat.beq idx 0 then liveUninitSlot ty
        else if Nat.ble idx body.argumentCount then
          match Trusted.MirSemantics.getElem? args (idx - 1) with
          | some v => .immediate (some v)
          | none => .dead
        else if hasStorageAnnotation body idx then .dead
        else liveUninitSlot ty) := by
      cases Nat.beq idx 0 with
      | true => exact notInd_liveUninit ty
      | false =>
        cases Nat.ble idx body.argumentCount with
        | true =>
          cases Trusted.MirSemantics.getElem? args (idx - 1) with
          | some v => exact notInd_imm _
          | none => exact notInd_dead
        | false =>
          cases hasStorageAnnotation body idx with
          | true => exact notInd_dead
          | false => exact notInd_liveUninit ty
    intro k mp h
    cases k with
    | zero =>
      injection h with h
      exact hS mp h
    | succ k => exact hT k mp h

/-! ## Part II: Reading Places Leaves Memory Unchanged -/

theorem ok4_inv {a a' : MirTy} {b b' : Option Val} {l l' : List LocalSlot}
    {m m' : MemoryState}
    (h : (Except.ok (a, b, l, m) :
      Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)) =
      .ok (a', b', l', m')) :
    l' = l ∧ m' = m := by
  injection h with h
  injection h with _ h
  injection h with _ h
  injection h with hl hm
  exact ⟨hl.symm, hm.symm⟩

theorem fin_pres {l l1 : List LocalSlot} {m m1 : MemoryState}
    (h : l1 = l ∧ m1 = m) (hN : NoIndV2 l) : m1 = m ∧ NoIndV2 l1 := by
  rw [h.1]
  exact ⟨h.2, hN⟩

/-- A read of an unprojected local: an immediate local, reset by a move, or
a local in memory, de-initialized by a move. -/
theorem readNil_cases {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {mv : Bool} {j : LocalId} {t : MirTy}
    {ov : Option Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : readPlaceV2 bl l m mv ⟨j, []⟩ = .ok (t, ov, l1, m1)) :
    (∃ o, Trusted.MirSemantics.getElem? l j = some (.immediate o) ∧
      ov = o ∧ m1 = m ∧
      (mv = false → l1 = l) ∧
      (mv = true → Trusted.MirSemantics.setElem? l j (liveUninitSlot t) =
        some l1)) ∨
    (∃ mp, Trusted.MirSemantics.getElem? l j = some (.indirect mp) ∧
      l1 = l ∧ (mv = false → m1 = m) ∧
      (mv = true → deinitIndirectV2 m t mp = .ok m1)) := by
  revert h
  unfold readPlaceV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl j with
  | none =>
    cases Trusted.MirSemantics.getElem? l j <;> (intro h; cases h)
  | some bt =>
    cases hz : Trusted.MirSemantics.getElem? l j with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ =>
        dsimp only
        cases isSupportedV2LocalTy bt <;> (intro h; cases h)
      | immediate o =>
        dsimp only
        cases isSupportedV2LocalTy bt with
        | false => intro h; cases h
        | true =>
          cases mv with
          | false =>
            intro h
            cases h
            exact Or.inl ⟨_, rfl, rfl, rfl, fun _ => rfl,
              (fun hc => by cases hc)⟩
          | true =>
            cases hS : Trusted.MirSemantics.setElem? l j (liveUninitSlot bt)
              with
            | none => intro h; cases h
            | some l' =>
              intro h
              cases h
              exact Or.inl ⟨_, rfl, rfl, rfl, (fun hc => by cases hc),
                fun _ => hS⟩
      | indirect mp =>
        dsimp only
        cases isSupportedV2LocalTy bt with
        | false => intro h; cases h
        | true =>
          cases loadIndirectV2 m bt mp with
          | error e => intro h; cases h
          | ok o =>
            dsimp only
            cases mv with
            | false =>
              intro h
              cases h
              exact Or.inr ⟨mp, rfl, rfl, fun _ => rfl,
                (fun hc => by cases hc)⟩
            | true =>
              cases hD : deinitIndirectV2 m bt mp with
              | error e => intro h; cases h
              | ok m' =>
                intro h
                cases h
                exact Or.inr ⟨mp, rfl, rfl, (fun hc => by cases hc),
                  fun _ => hD⟩

/-- Reading a place never changes memory, and never moves a local into
memory. -/
theorem readPlaceV2_pure {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {mv : Bool} {pl : Place} {t : MirTy} {ov : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hN : NoIndV2 l)
    (hMv : mv = true → pl.projection = [])
    (h : readPlaceV2 bl l m mv pl = .ok (t, ov, l1, m1)) :
    m1 = m ∧ NoIndV2 l1 := by
  cases mv with
  | false => exact fin_pres (readPlaceV2_copy_frame h) hN
  | true =>
    cases pl with
    | mk k projs =>
      have hP : projs = [] := hMv rfl
      subst hP
      cases readNil_cases h with
      | inl hI =>
        let ⟨_, _, _, hm, _, hS⟩ := hI
        exact ⟨hm, noInd_setElem (notInd_liveUninit _) hN (hS rfl)⟩
      | inr hI =>
        let ⟨mp, hz, _⟩ := hI
        exact absurd hz (hN k mp)

/-! ## Part III: Operands -/

/-- Operands whose evaluation never changes memory: copies, moves of
unprojected locals, and scalar, zero-sized and rodata-bytes constants. -/
@[expose] def OpOkV2 : Operand → Bool
  | .copy _ => true
  | .move pl => pl.projection.isEmpty
  | .constant c =>
    match c.lit with
    | .scalar _ | .zeroSized | .rodataBytes _ => true
    | _ => false

theorem list_eq_nil_of_isEmpty {α : Type} :
    ∀ {l : List α}, l.isEmpty = true → l = []
  | [], _ => rfl
  | _ :: _, h => by cases h

private theorem except_ok4 {ty' t : MirTy} {e : Except FaultKind Val}
    {l l1 : List LocalSlot} {m m1 : MemoryState} {ov : Option Val}
    (h : ((match e with
      | .ok v => .ok (ty', some v, l, m)
      | .error k => .error k) :
      Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState)) =
      .ok (t, ov, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  cases e with
  | error _ => intro h; cases h
  | ok _ => intro h; exact ok4_inv h

/-- A scalar, zero-sized or rodata-bytes constant keeps the locals and
memory. -/
theorem constKeep {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {c : ConstOperand} {t : MirTy} {ov : Option Val} {l1 : List LocalSlot}
    {m1 : MemoryState} (hOk : OpOkV2 (.constant c) = true)
    (h : evalOperandToSlotV2 bl l m (.constant c) = .ok (t, ov, l1, m1)) :
    l1 = l ∧ m1 = m := by
  unfold evalOperandToSlotV2 at h
  dsimp only at h
  cases hL : c.lit with
  | scalar bits =>
    rw [hL] at h
    dsimp only at h
    exact except_ok4 h
  | zeroSized =>
    rw [hL] at h
    dsimp only at h
    cases hT : c.ty with
    | struct_ sl fs =>
      rw [hT] at h
      dsimp only at h
      cases hD : decodeValV2 profileV2TargetEndian (.struct_ sl fs) [] with
      | error _ => rw [hD] at h; nomatch h
      | ok od =>
        rw [hD] at h
        cases od with
        | none => nomatch h
        | some _ => exact ok4_inv h
    | union_ sl fs =>
      rw [hT] at h
      dsimp only at h
      cases hD : decodeValV2 profileV2TargetEndian (.union_ sl fs) [] with
      | error _ => rw [hD] at h; nomatch h
      | ok od =>
        rw [hD] at h
        cases od with
        | none => nomatch h
        | some _ => exact ok4_inv h
    | adtEnum al vs =>
      rw [hT] at h
      dsimp only at h
      cases hD : decodeValV2 profileV2TargetEndian (.adtEnum al vs) [] with
      | error _ => rw [hD] at h; nomatch h
      | ok od =>
        rw [hD] at h
        cases od with
        | none => nomatch h
        | some _ => exact ok4_inv h
    | fnDef id =>
      rw [hT] at h
      dsimp only at h
      cases hE : evalConstLitV2 (.fnDef id) ConstLit.zeroSized with
      | error _ => rw [hE] at h; nomatch h
      | ok _ => rw [hE] at h; exact ok4_inv h
    | _ =>
      rw [hT] at h
      dsimp only at h
      cases hE : evalConstLit _ ConstLit.zeroSized with
      | error _ => rw [hE] at h; nomatch h
      | ok _ => rw [hE] at h; exact ok4_inv h
  | rodataBytes bytes =>
    rw [hL] at h
    dsimp only at h
    have h2 := ite_err_ok h
    cases hD : decodeValV2 profileV2TargetEndian c.ty
        (bytes.map rodataByteToAllocByte) with
    | error _ => rw [hD] at h2; nomatch h2
    | ok od =>
      rw [hD] at h2
      cases od with
      | none => nomatch h2
      | some _ => exact ok4_inv h2
  | _ =>
    unfold OpOkV2 at hOk
    dsimp only at hOk
    rw [hL] at hOk
    nomatch hOk

theorem evalOperandToSlotV2_pure {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {op : Operand} {t : MirTy} {ov : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hN : NoIndV2 l)
    (hOk : OpOkV2 op = true)
    (h : evalOperandToSlotV2 bl l m op = .ok (t, ov, l1, m1)) :
    m1 = m ∧ NoIndV2 l1 := by
  cases op with
  | copy pl =>
    have h' : readPlaceV2 bl l m false pl = .ok (t, ov, l1, m1) := h
    exact readPlaceV2_pure hN (fun hc => by cases hc) h'
  | move pl =>
    have h' : readPlaceV2 bl l m true pl = .ok (t, ov, l1, m1) := h
    exact readPlaceV2_pure hN (fun _ => list_eq_nil_of_isEmpty hOk) h'
  | constant c => exact fin_pres (constKeep hOk h) hN

theorem evalPrimitiveOperandV2_pure {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {op : Operand} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState} (hN : NoIndV2 l) (hOk : OpOkV2 op = true)
    (h : evalPrimitiveOperandV2 bl l m op = .ok (v, l1, m1)) :
    m1 = m ∧ NoIndV2 l1 := by
  unfold evalPrimitiveOperandV2 at h
  cases hE : evalOperandToSlotV2 bl l m op with
  | error k => rw [hE] at h; nomatch h
  | ok r =>
    rw [hE] at h
    dsimp only at h
    have h2 := ite_err_ok h
    have hP := evalOperandToSlotV2_pure hN hOk hE
    cases hO : r.2.1 with
    | none => rw [hO] at h2; nomatch h2
    | some w =>
      rw [hO] at h2
      injection h2 with h2
      injection h2 with _ h2
      injection h2 with hl hm
      rw [← hl, ← hm]
      exact hP

theorem evalArgOperandsV2_pure {bl : List MirTy} :
    ∀ {ops : List Operand} {l : List LocalSlot} {m : MemoryState}
      {ta : List (MirTy × Val)} {l1 : List LocalSlot} {m1 : MemoryState},
      NoIndV2 l → ops.all OpOkV2 = true →
      evalArgOperandsV2 bl l m ops = .ok (ta, l1, m1) →
      m1 = m ∧ NoIndV2 l1
  | [], l, m, ta, l1, m1, hN, _, h => by
    injection h with h
    injection h with _ h
    injection h with hl hm
    rw [← hl, ← hm]
    exact ⟨rfl, hN⟩
  | op :: rest, l, m, ta, l1, m1, hN, hAll, h => by
    have hOk : OpOkV2 op = true := Anneal.InitLemmas.bool_and_left hAll
    have hRest : rest.all OpOkV2 = true :=
      Anneal.InitLemmas.bool_and_right hAll
    unfold evalArgOperandsV2 at h
    cases hE : evalOperandToSlotV2 bl l m op with
    | error k => rw [hE] at h; nomatch h
    | ok r =>
      rw [hE] at h
      cases r with
      | mk t' r2 =>
        cases r2 with
        | mk ov' r3 =>
          cases r3 with
          | mk l' m' =>
            have hP := evalOperandToSlotV2_pure hN hOk hE
            cases ov' with
            | none => nomatch h
            | some w =>
              dsimp only at h
              cases hR : evalArgOperandsV2 bl l' m' rest with
              | error k => rw [hR] at h; nomatch h
              | ok q =>
                rw [hR] at h
                injection h with h
                injection h with _ h
                injection h with hl hm
                have hQ := evalArgOperandsV2_pure hP.2 hRest hR
                rw [← hl, ← hm, hQ.1, hP.1]
                exact ⟨rfl, hQ.2⟩

/-! ## Discriminants and Dereference Borrows -/

private theorem ite_then_ok {α : Type} {b : Bool} {e : FaultKind}
    {t : Except FaultKind α} {x : α}
    (h : (if b = true then t else .error e) = .ok x) : t = .ok x := by
  cases b with
  | false => cases h
  | true => exact h

/-- `discriminant place` of any place leaves the locals and memory
unchanged. -/
theorem evalRvalueV2_discriminant_frame {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {pl : Place}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.discriminant pl) = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  cases pl with
  | mk k projs =>
    cases projs with
    | cons p rest => exact evalRvalueV2_discriminant_proj rfl h
    | nil =>
      cases hS : Trusted.MirSemantics.getElem? l k with
      | none =>
        revert h
        unfold evalRvalueV2
        dsimp only
        rw [hS]
        cases Trusted.MirSemantics.getElem? bl k <;> (intro h; cases h)
      | some slot =>
        cases slot with
        | immediate o => exact evalRvalueV2_discriminant_imm hS h
        | indirect mp => exact evalRvalueV2_discriminant_indirect hS h
        | dead =>
          revert h
          unfold evalRvalueV2
          dsimp only
          rw [hS]
          cases Trusted.MirSemantics.getElem? bl k <;> (intro h; cases h)
        | partialTuple _ =>
          revert h
          unfold evalRvalueV2
          dsimp only
          rw [hS]
          cases Trusted.MirSemantics.getElem? bl k <;> (intro h; cases h)
        | movedEnumDiscr variantIdx =>
          revert h
          unfold evalRvalueV2
          dsimp only
          rw [hS]
          cases Trusted.MirSemantics.getElem? bl k with
          | none => intro h; cases h
          | some bt =>
            cases bt with
            | option _ =>
              intro h; cases ite_err_ok h; exact ⟨rfl, rfl⟩
            | adtEnum lay _ =>
              intro h
              have hOk := ite_then_ok h
              cases hD : Trusted.MirSemantics.getElem? lay.discriminants
                  variantIdx with
              | none => rw [hD] at hOk; cases hOk
              | some _ => rw [hD] at hOk; cases hOk; exact ⟨rfl, rfl⟩
            | recAdt _ d =>
              cases d with
              | adtEnum lay _ =>
                intro h
                have hOk := ite_then_ok h
                cases hD : Trusted.MirSemantics.getElem? lay.discriminants
                    variantIdx with
                | none => rw [hD] at hOk; cases hOk
                | some _ => rw [hD] at hOk; cases hOk; exact ⟨rfl, rfl⟩
              | _ => intro h; cases h
            | _ => intro h; cases h

/-- A successful `ref` returns `x` with the locals and memory unchanged. -/
theorem refOk_inv {e : Except FaultKind Unit} {x v : Val}
    {l l1 : List LocalSlot} {m m1 : MemoryState}
    (h : (match e with
      | .error k => .error k
      | .ok () => .ok (x, l, m) :
        Except FaultKind (Val × List LocalSlot × MemoryState)) =
      .ok (v, l1, m1)) :
    v = x ∧ l1 = l ∧ m1 = m := by
  cases e with
  | error k => cases h
  | ok u => cases h; exact ⟨rfl, rfl, rfl⟩

/-- `ref rm (*_k)` keeps the locals and memory, and `_k` is either an
immediate local holding the result or a local in memory. -/
theorem evalRvalueV2_ref_deref1 {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rm : Mutability} {k : LocalId}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    {vtables : List VTableDesc}
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, [.deref]⟩) vtables = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m ∧
      ((∃ x, Trusted.MirSemantics.getElem? l k = some (.immediate (some x)) ∧
        v = x) ∨
      (∃ mp, Trusted.MirSemantics.getElem? l k = some (.indirect mp))) := by
  revert h
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  cases Trusted.MirSemantics.getElem? bl k with
  | none =>
    cases Trusted.MirSemantics.getElem? l k <;> (intro h; cases h)
  | some bt =>
    cases Trusted.MirSemantics.getElem? l k with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ =>
        cases bt with
        | ref _ _ => dsimp only; intro h; cases ite_err_ok (ite_err_ok h)
        | _ => intro h; cases h
      | immediate ov =>
        cases bt with
        | ref _ _ =>
          dsimp only
          intro h
          have h := ite_err_ok (ite_err_ok h)
          cases ov with
          | none => cases h
          | some x =>
            let ⟨a, b, c⟩ := refOk_inv h
            exact ⟨b, c, Or.inl ⟨x, rfl, a⟩⟩
        | _ => intro h; cases h
      | indirect mp =>
        cases bt with
        | ref srcMut pt =>
          dsimp only
          intro h
          have h := ite_err_ok (ite_err_ok h)
          revert h
          cases loadIndirectV2 m (.ref srcMut pt) mp with
          | error _ => intro h; cases h
          | ok o =>
            cases o with
            | none => intro h; cases h
            | some _ =>
              intro h
              let ⟨_, b, c⟩ := refOk_inv h
              exact ⟨b, c, Or.inr ⟨mp, rfl⟩⟩
        | _ => intro h; cases h

/-- `ref rm (*_k).rest` keeps the locals and memory. -/
theorem evalRvalueV2_ref_deref_keep {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rm : Mutability} {k : LocalId}
    {rest : List ProjectionElem} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState} {vtables : List VTableDesc}
    (h : evalRvalueV2 bl l m ty (.ref rm ⟨k, .deref :: rest⟩) vtables =
      .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  cases rest with
  | cons p rest =>
    let ⟨a, b, _⟩ := evalRvalueV2_ref_deref_proj h
    exact ⟨a, b⟩
  | nil =>
    let ⟨a, b, _⟩ := evalRvalueV2_ref_deref1 h
    exact ⟨a, b⟩

/-! ## Rvalue Inversions -/

/-- A unary operation other than `ptrMetadata` changes the locals and memory
exactly as evaluating its operand does. -/
theorem evalRvalueV2_unaryOp_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {op : UnOp} {o : Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hop : op ≠ .ptrMetadata)
    (h : evalRvalueV2 bl l m ty (.unaryOp op o) = .ok (v, l1, m1)) :
    ∃ t ov, evalOperandToSlotV2 bl l m o = .ok (t, ov, l1, m1) := by
  have hEq : evalRvalueV2 bl l m ty (.unaryOp op o) =
      (match evalPrimitiveOperandV2 bl l m o with
       | .ok (v, locals1, mem1) =>
         match evalUnOp op v with
         | .error k => .error k
         | .ok res => .ok (res, locals1, mem1)
       | .error .unsupported =>
         evalFloatUnOpRvalueV2 bl l m ty op o
       | .error k => .error k) := by
    cases op <;> first
      | exact absurd rfl hop
      | rfl
  rw [hEq] at h
  cases hP : evalPrimitiveOperandV2 bl l m o with
  | ok r =>
    rw [hP] at h
    cases r with
    | mk w r2 =>
      cases r2 with
      | mk la ma =>
        dsimp only at h
        cases hU : evalUnOp op w with
        | error e =>
          rw [hU] at h
          cases h
        | ok res =>
          rw [hU] at h
          cases h
          let ⟨t, hS⟩ := evalPrimitiveOperandV2_inv hP
          exact ⟨t, some w, hS⟩
  | error k =>
    cases k with
    | undefined =>
      rw [hP] at h
      cases h
    | unsupported =>
      rw [hP] at h
      unfold evalFloatUnOpRvalueV2 at h
      cases op with
      | not | ptrMetadata => cases h
      | neg =>
        dsimp only at h
        cases hS : evalOperandToSlotV2 bl l m o with
        | error e =>
          rw [hS] at h
          cases h
        | ok r =>
          rw [hS] at h
          cases r with
          | mk t r2 =>
            cases r2 with
            | mk ov r3 =>
              cases r3 with
              | mk la ma =>
                dsimp only at h
                cases hF : floatWidthOfTy? t with
                | none =>
                  rw [hF] at h
                  cases h
                | some fw =>
                  rw [hF] at h
                  dsimp only at h
                  cases hD : MirTy.beq ty (.float fw) with
                  | false =>
                    rw [hD] at h
                    cases h
                  | true =>
                    rw [hD] at h
                    rw [Anneal.MirWp.ite_bool_false (b := !true) rfl] at h
                    cases ov with
                    | none => cases h
                    | some w =>
                      dsimp only at h
                      cases hU : evalFloatUnOp .neg fw w with
                      | error e =>
                        rw [hU] at h
                        cases h
                      | ok res =>
                        rw [hU] at h
                        cases h
                        exact ⟨t, some w, rfl⟩

/-- An `intToInt` or `boxAsRef` cast changes the locals and memory exactly
as evaluating its operand does. -/
theorem evalRvalueV2_cast_inv {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {ck : CastKind} {o : Operand}
    {cty : MirTy} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (hck : ck = .intToInt ∨ ck = .boxAsRef)
    (h : evalRvalueV2 bl l m ty (.cast ck o cty) = .ok (v, l1, m1)) :
    ∃ t ov, evalOperandToSlotV2 bl l m o = .ok (t, ov, l1, m1) := by
  revert h
  cases hck with
  | inl e =>
    subst e
    unfold evalRvalueV2
    dsimp only
    cases evalOperandToSlotV2 bl l m o with
    | error _ => intro h; cases h
    | ok r =>
      cases r with
      | mk t r2 =>
        cases r2 with
        | mk ov r3 =>
          cases r3 with
          | mk la ma =>
            dsimp only
            intro h
            have h := ite_err_ok h
            revert h
            cases ov with
            | none => intro h; cases h
            | some w =>
              dsimp only
              cases evalIntToIntCast w cty with
              | error _ => intro h; cases h
              | ok _ => intro h; cases h; exact ⟨_, _, rfl⟩
  | inr e =>
    subst e
    unfold evalRvalueV2
    dsimp only
    cases evalOperandToSlotV2 bl l m o with
    | error _ => intro h; cases h
    | ok r =>
      cases r with
      | mk t r2 =>
        cases r2 with
        | mk ov r3 =>
          cases r3 with
          | mk la ma =>
            cases ov with
            | none => intro h; cases h
            | some w =>
              dsimp only
              cases evalCastKindV2 ma ty t w cty with
              | error _ => intro h; cases h
              | ok _ => intro h; cases h; exact ⟨_, _, rfl⟩

/-- The field evaluation of a struct aggregate whose layout is resolved. -/
theorem structArgs_tail {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {fs : List Operand} {ftys : List MirTy} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : (match evalArgOperandsV2 bl l m fs with
      | .error k => .error k
      | .ok (typedVals, locals1, mem1) =>
        let vs := argValues typedVals
        if !typedArgsMatchV2 typedVals ftys ||
            !checkValV2List vs ftys then
          .error .unsupported
        else
          .ok (.tuple vs, locals1, mem1) :
        Except FaultKind (Val × List LocalSlot × MemoryState)) =
      .ok (v, l1, m1)) :
    ∃ ta, evalArgOperandsV2 bl l m fs = .ok (ta, l1, m1) := by
  revert h
  cases evalArgOperandsV2 bl l m fs with
  | error e => intro h; cases h
  | ok r =>
    cases r with
    | mk ta r2 =>
      cases r2 with
      | mk la ma =>
        dsimp only
        cases typedArgsMatchV2 ta ftys <;>
          cases checkValV2List (argValues ta) ftys <;>
          (intro h; (cases h) <;> exact ⟨ta, rfl⟩)

/-- A struct aggregate changes the locals and memory exactly as evaluating
its field operands does. -/
theorem evalRvalueV2_aggregateStruct_inv {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty sty : MirTy}
    {fs : List Operand} {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.aggregateStruct sty fs) =
      .ok (v, l1, m1)) :
    ∃ ta, evalArgOperandsV2 bl l m fs = .ok (ta, l1, m1) := by
  revert h
  unfold evalRvalueV2
  dsimp only
  cases sty with
  | struct_ lay ftys =>
    dsimp only
    intro h
    exact structArgs_tail (ite_err_ok h)
  | recAdt id d =>
    dsimp only
    cases unfoldRecV2 id d with
    | struct_ lay ftys =>
      dsimp only
      intro h
      exact structArgs_tail (ite_err_ok h)
    | _ => intro h; cases h
  | _ => intro h; cases h

/-- A tuple aggregate either is the unit value, with the locals and memory
unchanged, or changes them exactly as evaluating its field operands does. -/
theorem evalRvalueV2_aggregateTuple_inv {bl : List MirTy}
    {l : List LocalSlot} {m : MemoryState} {ty : MirTy} {fs : List Operand}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalRvalueV2 bl l m ty (.aggregateTuple fs) = .ok (v, l1, m1)) :
    (l1 = l ∧ m1 = m) ∨
      ∃ ta, evalArgOperandsV2 bl l m fs = .ok (ta, l1, m1) := by
  revert h
  unfold evalRvalueV2
  dsimp only
  cases ty with
  | unit =>
    cases fs.isEmpty <;> (intro h; (cases h) <;> exact Or.inl ⟨rfl, rfl⟩)
  | tuple ftys =>
    dsimp only
    cases evalArgOperandsV2 bl l m fs with
    | error e => intro h; cases h
    | ok r =>
      cases r with
      | mk ta r2 =>
        cases r2 with
        | mk la ma =>
          dsimp only
          cases checkValV2List (argValues ta) ftys <;>
            (intro h; (cases h) <;> exact Or.inr ⟨ta, rfl⟩)
  | _ => intro h; cases h

private theorem eq_error_not_ok {α : Type} {k : FaultKind} {r : α} :
    (Except.error k : Except FaultKind α) ≠ .ok r := fun h => by cases h

private theorem ok_val_frame {v1 v2 : Val} {l l1 : List LocalSlot}
    {m m1 : MemoryState}
    (h : (Except.ok (v1, l, m) :
      Except FaultKind (Val × List LocalSlot × MemoryState)) =
      .ok (v2, l1, m1)) :
    l1 = l ∧ m1 = m := by cases h; exact ⟨rfl, rfl⟩

/-- `ptrMetadata o` changes the locals and memory exactly as evaluating
`o` does. -/
theorem ptrMeta_keep {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {o : Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} {vtables : List VTableDesc}
    (h : evalRvalueV2 bl l m ty (.unaryOp .ptrMetadata o) vtables =
      .ok (v, l1, m1)) :
    ∃ t ov, evalOperandToSlotV2 bl l m o = .ok (t, ov, l1, m1) := by
  revert h
  unfold evalRvalueV2
  dsimp only
  cases hE : evalOperandToSlotV2 bl l m o with
  | error _ => exact Function.comp False.elim eq_error_not_ok
  | ok r =>
    cases r with
    | mk t r2 =>
      cases r2 with
      | mk ov r3 =>
        cases r3 with
        | mk la ma =>
          cases ov with
          | none => exact Function.comp False.elim eq_error_not_ok
          | some w =>
            dsimp only
            intro h
            have hKeep : l1 = la ∧ m1 = ma := by
              revert h
              cases t with
              | ref mu pt =>
                cases pt with
                | slice _ | str =>
                  cases w with
                  | slicePtr _ _ =>
                    dsimp only; intro h
                    let ⟨_, a, b⟩ := refOk_inv (ite_err_ok h); exact ⟨a, b⟩
                  | ptr _ => intro h; exact False.elim (eq_error_not_ok (ite_err_ok h))
                  | _ => exact Function.comp False.elim eq_error_not_ok
                | dynTrait _ =>
                  cases w with
                  | dynPtr _ _ =>
                    dsimp only; intro h
                    let ⟨_, a, b⟩ := refOk_inv (ite_err_ok h); exact ⟨a, b⟩
                  | ptr _ => intro h; exact False.elim (eq_error_not_ok (ite_err_ok h))
                  | _ => exact Function.comp False.elim eq_error_not_ok
                | _ =>
                  cases w with
                  | ptr p =>
                    dsimp only; intro h
                    have h := ite_err_ok h
                    revert h
                    cases refValidInMem ma mu _ (.ptr p) with
                    | error _ => exact Function.comp False.elim eq_error_not_ok
                    | ok u => cases u; exact ok_val_frame
                  | _ => exact Function.comp False.elim eq_error_not_ok
              | rawPtr _ pt =>
                cases pt with
                | slice _ | str =>
                  cases w with
                  | slicePtr _ _ => dsimp only; intro h; exact ok_val_frame (ite_err_ok h)
                  | ptr _ => dsimp only; intro h; exact ok_val_frame (ite_err_ok h)
                  | _ => exact Function.comp False.elim eq_error_not_ok
                | dynTrait _ =>
                  cases w with
                  | dynPtr _ vtId =>
                    dsimp only; intro h
                    have h := ite_err_ok h
                    revert h
                    cases Trusted.MirSemantics.getElem? vtables vtId with
                    | none => exact Function.comp False.elim eq_error_not_ok
                    | some _ => dsimp only; intro h; exact ok_val_frame (ite_err_ok h)
                  | ptr _ => dsimp only; intro h; exact ok_val_frame (ite_err_ok h)
                  | _ => exact Function.comp False.elim eq_error_not_ok
                | _ =>
                  cases w with
                  | ptr _ => dsimp only; intro h; exact ok_val_frame (ite_err_ok h)
                  | _ => exact Function.comp False.elim eq_error_not_ok
              | _ => exact Function.comp False.elim eq_error_not_ok
            rw [hKeep.1, hKeep.2]
            exact ⟨_, _, rfl⟩

/-! ## Rvalues -/

/-- The rvalues a pure body may evaluate: every arm keeps memory and
never moves a local into memory. -/
@[expose] def RvOkV2 : Rvalue → Bool
  | .use o => OpOkV2 o
  | .binaryOp .offset _ _ => false
  | .binaryOp _ a b => OpOkV2 a && OpOkV2 b
  | .unaryOp _ o => OpOkV2 o
  | .cast .intToInt o _ => OpOkV2 o
  | .cast .boxAsRef o _ => OpOkV2 o
  | .discriminant _ => true
  | .ref _ ⟨_, .deref :: _⟩ => true
  | .aggregateTuple fs => fs.all OpOkV2
  | .aggregateStruct _ fs => fs.all OpOkV2
  | .aggregateOption _ _ none => true
  | .aggregateOption _ _ (some o) => OpOkV2 o
  | _ => false

theorem optSome_tail {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ity : MirTy} {o : Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hN : NoIndV2 l)
    (hOk : OpOkV2 o = true)
    (h : (match evalOperandToSlotV2 bl l m o with
      | .error k => .error k
      | .ok (pTy, some pVal, locals1, mem1) =>
        if !MirTy.beq pTy ity || !checkValV2 pVal ity then
          .error .unsupported
        else
          .ok (.optionVal (some pVal), locals1, mem1)
      | .ok (_, none, _, _) => .error .undefined :
        Except FaultKind (Val × List LocalSlot × MemoryState)) =
      .ok (v, l1, m1)) :
    m1 = m ∧ NoIndV2 l1 := by
  revert h
  cases hE : evalOperandToSlotV2 bl l m o with
  | error e => intro h; cases h
  | ok r =>
    cases r with
    | mk t r2 =>
      cases r2 with
      | mk ov r3 =>
        cases r3 with
        | mk la ma =>
          have hP := evalOperandToSlotV2_pure hN hOk hE
          cases ov with
          | none => intro h; cases h
          | some w =>
            dsimp only
            cases MirTy.beq t ity <;> cases checkValV2 w ity <;>
              (intro h; (cases h) <;> exact hP)

theorem rv_option_pure {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty ity : MirTy} {vi : Nat} {pay : Option Operand}
    {v : Val} {l1 : List LocalSlot} {m1 : MemoryState} (hN : NoIndV2 l)
    (hOk : RvOkV2 (.aggregateOption vi ity pay) = true)
    (h : evalRvalueV2 bl l m ty (.aggregateOption vi ity pay) =
      .ok (v, l1, m1)) :
    m1 = m ∧ NoIndV2 l1 := by
  revert h
  unfold evalRvalueV2
  dsimp only
  cases MirTy.beq ty (.option ity) with
  | false => intro h; cases h
  | true =>
    cases pay with
    | none =>
      cases vi with
      | zero => intro h; cases h; exact ⟨rfl, hN⟩
      | succ n => cases n <;> (intro h; cases h)
    | some o =>
      cases vi with
      | zero => intro h; cases h
      | succ n =>
        cases n with
        | succ n => intro h; cases h
        | zero => intro h; exact optSome_tail hN hOk h

theorem evalRvalueV2_binaryOp_vtables (bl : List MirTy) (l : List LocalSlot)
    (m : MemoryState) (ty : MirTy) (op : BinOp) (a b : Operand) (vtables : List VTableDesc) :
    evalRvalueV2 bl l m ty (.binaryOp op a b) vtables =
      evalRvalueV2 bl l m ty (.binaryOp op a b) [] := by
  cases op <;> rfl

theorem evalRvalueV2_unaryOp_vtables (bl : List MirTy) (l : List LocalSlot)
    (m : MemoryState) (ty : MirTy) (op : UnOp) (o : Operand) (vtables : List VTableDesc)
    (hNe : op ≠ .ptrMetadata) :
    evalRvalueV2 bl l m ty (.unaryOp op o) vtables =
      evalRvalueV2 bl l m ty (.unaryOp op o) [] := by
  cases op with
  | ptrMetadata => exact False.elim (hNe rfl)
  | _ => rfl

theorem evalRvalueV2_pure {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {ty : MirTy} {rv : Rvalue} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} {vtables : List VTableDesc}
    (hN : NoIndV2 l)
    (hOk : RvOkV2 rv = true)
    (h : evalRvalueV2 bl l m ty rv vtables = .ok (v, l1, m1)) :
    m1 = m ∧ NoIndV2 l1 := by
  cases rv with
  | use o =>
    let ⟨_, hO⟩ := evalRvalueV2_use_inv (h : evalRvalueV2 bl l m ty (.use o) [] = .ok (v, l1, m1))
    exact evalOperandToSlotV2_pure hN hOk hO
  | binaryOp op a b =>
    rw [evalRvalueV2_binaryOp_vtables] at h
    cases op with
    | offset => cases hOk
    | _ =>
      let ⟨_, _, _, _, _, _, hA, hB⟩ :=
        evalRvalueV2_binaryOp_slot_inv (fun hc => by cases hc) h
      have hPA := evalOperandToSlotV2_pure hN
        (Anneal.InitLemmas.bool_and_left hOk) hA
      have hPB := evalOperandToSlotV2_pure hPA.2
        (Anneal.InitLemmas.bool_and_right hOk) hB
      rw [hPB.1, hPA.1]
      exact ⟨rfl, hPB.2⟩
  | unaryOp op o =>
    cases op with
    | ptrMetadata =>
      let ⟨_, _, hE⟩ := ptrMeta_keep h
      exact evalOperandToSlotV2_pure hN hOk hE
    | _ =>
      rw [evalRvalueV2_unaryOp_vtables _ _ _ _ _ _ _ (fun hc => by cases hc)] at h
      let ⟨_, _, hA⟩ := evalRvalueV2_unaryOp_inv (fun hc => by cases hc) h
      exact evalOperandToSlotV2_pure hN hOk hA
  | cast ck o cty =>
    cases ck with
    | intToInt =>
      let ⟨_, _, hE⟩ := evalRvalueV2_cast_inv (Or.inl rfl)
        (h : evalRvalueV2 bl l m ty (.cast .intToInt o cty) [] = .ok (v, l1, m1))
      exact evalOperandToSlotV2_pure hN hOk hE
    | boxAsRef =>
      let ⟨_, _, hE⟩ := evalRvalueV2_cast_inv (Or.inr rfl)
        (h : evalRvalueV2 bl l m ty (.cast .boxAsRef o cty) [] = .ok (v, l1, m1))
      exact evalOperandToSlotV2_pure hN hOk hE
    | _ => cases hOk
  | discriminant pl =>
    exact fin_pres (evalRvalueV2_discriminant_frame
      (h : evalRvalueV2 bl l m ty (.discriminant pl) [] = .ok (v, l1, m1))) hN
  | ref rm pl =>
    cases pl with
    | mk k projs =>
      cases projs with
      | nil => cases hOk
      | cons p rest =>
        cases p with
        | deref => exact fin_pres (evalRvalueV2_ref_deref_keep h) hN
        | _ => cases hOk
  | aggregateTuple fs =>
    cases evalRvalueV2_aggregateTuple_inv
      (h : evalRvalueV2 bl l m ty (.aggregateTuple fs) [] = .ok (v, l1, m1)) with
    | inl e => exact fin_pres e hN
    | inr hI =>
      let ⟨_, hE⟩ := hI
      exact evalArgOperandsV2_pure hN hOk hE
  | aggregateStruct sty fs =>
    let ⟨_, hE⟩ := evalRvalueV2_aggregateStruct_inv
      (h : evalRvalueV2 bl l m ty (.aggregateStruct sty fs) [] = .ok (v, l1, m1))
    exact evalArgOperandsV2_pure hN hOk hE
  | aggregateOption vi ity pay =>
    exact rv_option_pure hN hOk
      (h : evalRvalueV2 bl l m ty (.aggregateOption vi ity pay) [] = .ok (v, l1, m1))
  | _ => cases hOk

/-! ## Statements -/

/-- The statements a pure body may execute. -/
@[expose] def StmtOkV2 : StatementKind → Bool
  | .nop => true
  | .storageLive _ => true
  | .storageDead _ => true
  | .assign ⟨_, []⟩ rv => RvOkV2 rv
  | .placeMention _ => true
  | _ => false

/-- `f'` continues `f`: same body, same return continuation. -/
@[expose] def SameFrV2 (f f' : FrameState) : Prop :=
  f'.defId = f.defId ∧ f'.sysrootOp? = f.sysrootOp? ∧
    f'.retDst? = f.retDst? ∧ f'.retTarget? = f.retTarget?

theorem SameFrV2.refl (f : FrameState) : SameFrV2 f f :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem SameFrV2.trans {f g h : FrameState} (a : SameFrV2 f g)
    (b : SameFrV2 g h) : SameFrV2 f h :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    b.2.2.2.trans a.2.2.2⟩

/-- A step of the active frame alone keeps memory and the frame's body and
continuation, and keeps every local out of memory; a terminal outcome is an
abort. -/
@[expose] def LocalNextV2 (f : FrameState) (cm : CallerMemory)
    (m : MemoryState) : StepResult State TerminalOut → Prop
  | .step s' => s'.mem = m ∧ s'.callerMem = cm ∧
      ∃ f', s'.frames = [f'] ∧ SameFrV2 f f' ∧ NoIndV2 f'.locals
  | .done out => ∃ c, out = .aborted c
  | .fault _ => True

theorem writeLocal_pure {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {ty : MirTy} {v : Val} {l2 : List LocalSlot} {m2 : MemoryState}
    (hN : NoIndV2 l)
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    m2 = m ∧ NoIndV2 l2 := by
  cases hk : Trusted.MirSemantics.getElem? l k with
  | none =>
    revert h
    unfold writePlaceDestV2
    dsimp only
    rw [hk]
    cases checkValV2 v ty <;> (intro h; cases h)
  | some slot =>
    cases slot with
    | dead =>
      revert h
      unfold writePlaceDestV2
      dsimp only
      rw [hk]
      cases checkValV2 v ty <;> (intro h; cases h)
    | indirect mp => exact absurd hk (hN k mp)
    | immediate o =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_imm hk h
      exact ⟨a, noInd_setElem (notInd_imm _) hN b⟩
    | partialTuple fs =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_partial hk h
      exact ⟨a, noInd_setElem (notInd_imm _) hN b⟩
    | movedEnumDiscr vi =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_moved hk h
      exact ⟨a, noInd_setElem (notInd_imm _) hN b⟩

theorem notInd_of_get {l : List LocalSlot} {k : LocalId} {old : LocalSlot}
    (hN : NoIndV2 l) (h : Trusted.MirSemantics.getElem? l k = some old) :
    ∀ mp, old ≠ .indirect mp := by
  intro mp hc
  rw [hc] at h
  exact hN k mp h

private theorem stmt_local_storageLive {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {k : LocalId}
    (hN : NoIndV2 f.locals) :
    LocalNextV2 f cm m (evalStatementV2 body f m cm (.storageLive k)) := by
  unfold evalStatementV2
  dsimp only
  cases Trusted.MirSemantics.getElem? body.locals k with
  | none =>
    cases Trusted.MirSemantics.getElem? f.locals k <;> exact True.intro
  | some ty =>
    cases hO : Trusted.MirSemantics.getElem? f.locals k with
    | none => exact True.intro
    | some old =>
      dsimp only
      cases hSet : Trusted.MirSemantics.setElem? f.locals k
          (liveUninitSlot ty) with
      | none => exact True.intro
      | some l1 =>
        dsimp only
        cases hD : deallocateLocal m old with
        | error _ => exact True.intro
        | ok m1 =>
          exact ⟨Anneal.WlpInvV2.deallocateLocal_ok_of_not_indirect
              (notInd_of_get hN hO) hD, rfl, _, rfl, SameFrV2.refl f,
            noInd_setElem (notInd_liveUninit ty) hN hSet⟩

private theorem stmt_local_storageDead {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {k : LocalId}
    (hN : NoIndV2 f.locals) :
    LocalNextV2 f cm m (evalStatementV2 body f m cm (.storageDead k)) := by
  unfold evalStatementV2
  dsimp only
  cases Nat.beq k 0 with
  | true => exact True.intro
  | false =>
    cases hO : Trusted.MirSemantics.getElem? f.locals k with
    | none => exact True.intro
    | some old =>
      dsimp only
      cases hSet : Trusted.MirSemantics.setElem? f.locals k .dead with
      | none => exact True.intro
      | some l1 =>
        dsimp only
        cases hD : deallocateLocal m old with
        | error _ => exact True.intro
        | ok m1 =>
          exact ⟨Anneal.WlpInvV2.deallocateLocal_ok_of_not_indirect
              (notInd_of_get hN hO) hD, rfl, _, rfl, SameFrV2.refl f,
            noInd_setElem notInd_dead hN hSet⟩

private theorem stmt_local_assign {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {k : LocalId} {rv : Rvalue}
    (hN : NoIndV2 f.locals) (hOk : RvOkV2 rv = true) :
    LocalNextV2 f cm m (evalStatementV2 body f m cm (.assign ⟨k, []⟩ rv)) := by
  unfold evalStatementV2
  dsimp only
  cases placeStaticTyV2 body.locals ⟨k, []⟩ with
  | none => exact True.intro
  | some ty =>
    dsimp only
    rw [show resolvePlaceDestV2 body.locals f.locals m ⟨k, []⟩ ty =
      .ok (.local k) from rfl]
    dsimp only
    cases hR : evalRvalueV2 body.locals f.locals m ty rv body.vtables with
    | error _ => exact True.intro
    | ok r =>
      cases r with
      | mk v r2 =>
        cases r2 with
        | mk l1 m1 =>
          have hP := evalRvalueV2_pure hN hOk hR
          dsimp only
          cases hW : writePlaceDestV2 l1 m1 (.local k) ty v with
          | error _ => exact True.intro
          | ok r3 =>
            cases r3 with
            | mk l2 m2 =>
              dsimp only
              cases checkAssignCopyHazardV2 body.locals f.locals m
                  (.local k) ty rv with
              | error _ => exact True.intro
              | ok _ =>
                have hQ := writeLocal_pure hP.2 hW
                exact ⟨hQ.1.trans hP.1, rfl, _, rfl, SameFrV2.refl f, hQ.2⟩

private theorem stmt_local_placeMention {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {pl : Place}
    (hN : NoIndV2 f.locals) :
    LocalNextV2 f cm m (evalStatementV2 body f m cm (.placeMention pl)) := by
  unfold evalStatementV2
  dsimp only
  cases placeMentionCheckV2 body.locals f.locals m pl with
  | error _ => exact True.intro
  | ok _ => exact ⟨rfl, rfl, _, rfl, SameFrV2.refl f, hN⟩

theorem stmt_local {body : Body} {f : FrameState} {m : MemoryState}
    {cm : CallerMemory} {stmt : StatementKind} (hN : NoIndV2 f.locals)
    (hOk : StmtOkV2 stmt = true) :
    LocalNextV2 f cm m (evalStatementV2 body f m cm stmt) := by
  cases stmt with
  | nop => exact ⟨rfl, rfl, _, rfl, SameFrV2.refl f, hN⟩
  | storageLive k => exact stmt_local_storageLive hN
  | storageDead k => exact stmt_local_storageDead hN
  | assign dst rv =>
    cases dst with
    | mk k projs =>
      cases projs with
      | cons _ _ => cases hOk
      | nil => exact stmt_local_assign hN hOk
  | placeMention pl => exact stmt_local_placeMention hN
  | _ => cases hOk

/-! ## Frame-Local Terminators -/

/-- The terminators a pure body may execute. -/
@[expose] noncomputable def TermOkV2 (S : List Nat) : TerminatorKind → Bool
  | .goto _ => true
  | .switchInt o _ => OpOkV2 o
  | .assert o _ _ _ _ => OpOkV2 o
  | .return_ => true
  | .unreachable => true
  | .call k args _ _ _ => natListContains k S && args.all OpOkV2
  | .callNe k args _ _ _ => natListContains k S && args.all OpOkV2
  | .coreCall .sliceLen args ⟨_, []⟩ (some _) _ => args.all OpOkV2
  | .coreCall .panicAbort _ _ none _ => true
  | _ => false

theorem corePanic_cases (ps : PanicStrategy) (u : UnwindAction)
    (c : CallerMemory) (h : Bool) :
    evalCorePanicAbort ps u c h = .done (.aborted c) ∨
      ∃ k, evalCorePanicAbort ps u c h = .fault k := by
  unfold evalCorePanicAbort
  cases h with
  | true => exact Or.inr ⟨_, rfl⟩
  | false =>
    cases ps <;> cases u <;> first
      | exact Or.inl rfl
      | exact Or.inr ⟨_, rfl⟩

theorem sliceLen_mem {m : MemoryState} {ta : List (MirTy × Val)}
    {ty : MirTy} {v : Val} {m' : MemoryState}
    (h : execCoreCallOpWithMemOutcome m .sliceLen ta ty = .ok v m') :
    m' = m := by
  revert h
  unfold execCoreCallOpWithMemOutcome
  rw [show execAllocCoreCallOutcome m .sliceLen ta ty = none from rfl]
  dsimp only
  unfold execCoreCallWithMemOutcome
  dsimp only
  cases execCoreCallOp m .sliceLen ta ty <;> (intro h; (cases h) <;> rfl)

theorem jump_local {f f' : FrameState} {cm : CallerMemory}
    {m m' : MemoryState} {t : BasicBlockId} (hm : m' = m)
    (hs : SameFrV2 f f') (hN : NoIndV2 f'.locals) :
    LocalNextV2 f cm m (jumpToBlock f' m' cm t) :=
  ⟨hm, rfl, _, rfl, hs, hN⟩

theorem targ_local {f : FrameState} {cm : CallerMemory} {m : MemoryState}
    {e : Except FaultKind BasicBlockId}
    {K : BasicBlockId → StepResult State TerminalOut}
    (hK : ∀ t, LocalNextV2 f cm m (K t)) :
    LocalNextV2 f cm m (match e with
      | .error k => .fault k
      | .ok t => K t) := by
  cases e with
  | error k => exact True.intro
  | ok t => exact hK t

private theorem term_local_switchInt {body : Body} {bb : BasicBlock}
    {f : FrameState} {m : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hp oc : Bool} {o : Operand} {tg : SwitchTargets}
    (hTerm : bb.terminator = .switchInt o tg) (hN : NoIndV2 f.locals)
    (hOk : OpOkV2 o = true) :
    LocalNextV2 f cm m (evalTerminatorV2 body bb f m cm ps hp oc) := by
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  cases hE : evalPrimitiveOperandV2 body.locals f.locals m o with
  | error _ => exact True.intro
  | ok r =>
    cases r with
    | mk v r2 =>
      cases r2 with
      | mk la ma =>
        have hP := evalPrimitiveOperandV2_pure hN hOk hE
        exact targ_local (fun _ => jump_local hP.1 (SameFrV2.refl f) hP.2)

private theorem term_local_assert {body : Body} {bb : BasicBlock}
    {f : FrameState} {m : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hp oc : Bool} {o : Operand} {ex : Bool}
    {msg : AssertKind} {t : BasicBlockId} {u : UnwindAction}
    (hTerm : bb.terminator = .assert o ex msg t u) (hPs : ps = .abort)
    (hN : NoIndV2 f.locals) (hOk : OpOkV2 o = true) :
    LocalNextV2 f cm m (evalTerminatorV2 body bb f m cm ps hp oc) := by
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  cases hE : evalPrimitiveOperandV2 body.locals f.locals m o with
  | error _ => exact True.intro
  | ok r =>
    cases r with
    | mk v r2 =>
      cases r2 with
      | mk la ma =>
        have hP := evalPrimitiveOperandV2_pure hN hOk hE
        cases v with
        | bool b =>
          dsimp only
          cases b == ex with
          | true => exact jump_local hP.1 (SameFrV2.refl f) hP.2
          | false =>
            cases assertMsgMayPanicV2 msg oc with
            | false => exact True.intro
            | true =>
              cases evalSingleFrameUnwindPanicV2_abort_cases body
                  { f with locals := la } ma cm u hp with
              | inl hA => rw [hPs, hA]; exact ⟨_, rfl⟩
              | inr hF =>
                let ⟨_, hk⟩ := hF
                rw [hPs, hk]
                exact True.intro
        | _ => exact True.intro

private theorem term_local_coreCall_sliceLen {body : Body} {bb : BasicBlock}
    {f : FrameState} {m : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hp oc : Bool} {args : List Operand}
    {k : LocalId} {t : BasicBlockId} {u : UnwindAction}
    (hTerm : bb.terminator = .coreCall .sliceLen args ⟨k, []⟩ (some t) u)
    (hPs : ps = .abort)
    (hN : NoIndV2 f.locals) (hOk : args.all OpOkV2 = true) :
    LocalNextV2 f cm m (evalTerminatorV2 body bb f m cm ps hp oc) := by
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  cases coreCallOperandsAdmittedV2 f.locals .sliceLen args ⟨k, []⟩ with
  | false => exact True.intro
  | true =>
    cases Trusted.MirSemantics.getElem? body.locals k with
    | none => exact True.intro
    | some ty =>
      dsimp only
      cases hE : evalArgOperandsV2 body.locals f.locals m args with
      | error _ => exact True.intro
      | ok r =>
        cases r with
        | mk ta r2 =>
          cases r2 with
          | mk la ma =>
            have hP := evalArgOperandsV2_pure hN hOk hE
            dsimp only
            cases Trusted.MirSemantics.getElem? la k with
            | none => exact True.intro
            | some slot =>
              cases slot with
              | dead => exact True.intro
              | _ =>
                dsimp only
                cases hC : execCoreCallOpWithMemOutcome ma .sliceLen ta ty with
                | fault _ => exact True.intro
                | panicked =>
                  cases evalSingleFrameUnwindPanicV2_abort_cases body
                      { f with locals := la } ma cm u hp with
                  | inl hA => rw [hPs, hA]; exact ⟨_, rfl⟩
                  | inr hF =>
                    let ⟨_, hfk⟩ := hF
                    rw [hPs, hfk]
                    exact True.intro
                | ok v mb =>
                  have hmb := sliceLen_mem hC
                  dsimp only
                  cases hW : writePlaceV2 body.locals la mb ⟨k, []⟩ ty v with
                  | error _ => exact True.intro
                  | ok r4 =>
                    cases r4 with
                    | mk lc mc =>
                      have hQ := writeLocal_pure hP.2 hW
                      exact jump_local
                        (hQ.1.trans (hmb.trans hP.1))
                        (SameFrV2.refl f) hQ.2

private theorem term_local_panicAbort_args {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {ps : PanicStrategy} {hp : Bool}
    {args : List Operand} {u : UnwindAction} (hPs : ps = .abort) :
    LocalNextV2 f cm m
      (match evalArgOperandsV2 body.locals f.locals m args with
        | .error k => .fault k
        | .ok (typedArgs, locals1, mem1) =>
          match validatePanicAbortArgs mem1 typedArgs with
          | .error k => .fault k
          | .ok () =>
            evalSingleFrameUnwindPanicV2 body { f with locals := locals1 }
              mem1 cm ps u hp) := by
  cases evalArgOperandsV2 body.locals f.locals m args with
  | error _ => exact True.intro
  | ok r =>
    cases r with
    | mk ta r2 =>
      cases r2 with
      | mk la ma =>
        dsimp only
        cases validatePanicAbortArgs ma ta with
        | error _ => exact True.intro
        | ok _ =>
          cases evalSingleFrameUnwindPanicV2_abort_cases body
              { f with locals := la } ma cm u hp with
          | inl hA => rw [hPs, hA]; exact ⟨_, rfl⟩
          | inr hF =>
            let ⟨_, hk⟩ := hF
            rw [hPs, hk]
            exact True.intro

private theorem term_local_coreCall_panicAbort {body : Body} {bb : BasicBlock}
    {f : FrameState} {m : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hp oc : Bool} {args : List Operand}
    {dst : Place} {u : UnwindAction}
    (hTerm : bb.terminator = .coreCall .panicAbort args dst none u)
    (hPs : ps = .abort) :
    LocalNextV2 f cm m (evalTerminatorV2 body bb f m cm ps hp oc) := by
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  cases !dst.projection.isEmpty with
  | true => exact True.intro
  | false =>
    cases Trusted.MirSemantics.getElem? body.locals dst.localId with
    | none => exact True.intro
    | some ty =>
      cases ty with
      | never =>
        cases Trusted.MirSemantics.getElem? f.locals dst.localId with
        | none => exact True.intro
        | some slot =>
          cases slot with
          | immediate _ => exact term_local_panicAbort_args hPs
          | indirect _ => exact term_local_panicAbort_args hPs
          | _ => exact True.intro
      | _ => exact True.intro

private theorem term_local_coreCall {S : List Nat} {body : Body}
    {bb : BasicBlock} {f : FrameState} {m : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hp oc : Bool} {op : CoreCallOp}
    {args : List Operand} {dst : Place} {tgt : Option BasicBlockId}
    {u : UnwindAction}
    (hTerm : bb.terminator = .coreCall op args dst tgt u)
    (hPs : ps = .abort)
    (hN : NoIndV2 f.locals)
    (hOk : TermOkV2 S (.coreCall op args dst tgt u) = true) :
    LocalNextV2 f cm m (evalTerminatorV2 body bb f m cm ps hp oc) := by
  cases op with
  | panicAbort =>
    cases tgt with
    | none => exact term_local_coreCall_panicAbort hTerm hPs
    | some _ => cases dst with | mk _ projs => cases projs <;> cases hOk
  | sliceLen =>
    cases tgt with
    | none => cases dst with | mk _ projs => cases projs <;> cases hOk
    | some _ =>
      cases dst with
      | mk _ projs =>
        cases projs with
        | nil => exact term_local_coreCall_sliceLen hTerm hPs hN hOk
        | cons _ _ => cases hOk
  | _ => exact False.elim (Bool.noConfusion hOk)

theorem term_local {S : List Nat} {body : Body} {bb : BasicBlock}
    {f : FrameState} {m : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hp oc : Bool} (hPs : ps = .abort)
    (hN : NoIndV2 f.locals)
    (hOk : TermOkV2 S bb.terminator = true)
    (hLoc : isFrameLocalTerminatorV2 ps bb.terminator = true) :
    LocalNextV2 f cm m (evalTerminatorV2 body bb f m cm ps hp oc) := by
  cases hT : bb.terminator with
  | goto t =>
    unfold evalTerminatorV2
    rw [hT]
    exact jump_local rfl (SameFrV2.refl f) hN
  | switchInt o tg =>
    rw [hT] at hOk
    exact term_local_switchInt hT hN hOk
  | assert o ex msg t u =>
    rw [hT] at hOk
    exact term_local_assert hT hPs hN hOk
  | unreachable =>
    unfold evalTerminatorV2
    rw [hT]
    exact True.intro
  | coreCall op args dst tgt u =>
    rw [hT] at hOk
    exact term_local_coreCall hT hPs hN hOk
  | call _ _ _ _ _ => rw [hT] at hLoc; cases hLoc
  | callNe _ _ _ _ _ => rw [hT] at hLoc; cases hLoc
  | return_ => rw [hT] at hLoc; cases hLoc
  | _ => rw [hT] at hOk; cases hOk

/-! ## Frames and Calls -/

/-- Every block of `b` runs only pure statements and terminators. -/
@[expose] noncomputable def PureBodyV2 (S : List Nat) (b : Body) : Bool :=
  b.basicBlocks.all (fun bb =>
    bb.statements.all StmtOkV2 && TermOkV2 S bb.terminator)

/-- Every body named in `S` is pure, and the program runs under `.abort`. -/
@[expose] def PureProgV2 (p : Program) (S : List Nat) : Prop :=
  p.panicStrategy = .abort ∧
    ∀ k, natListContains k S = true → ∀ body,
      Trusted.MirSemantics.getElem? p.bodies k = some body →
      PureBodyV2 S body = true

/-- Executable check of `PureProgV2`: `.abort` strategy and each body named in
`S` is pure. -/
@[expose] noncomputable def PureProgB (p : Program) (S : List Nat) : Bool :=
  (match p.panicStrategy with | .abort => true | .unwind => false) &&
    S.all (fun k => match Trusted.MirSemantics.getElem? p.bodies k with
      | some b => PureBodyV2 S b
      | none => true)

theorem natListContains_all {P : Nat → Bool} :
    ∀ {S : List Nat} {k : Nat}, S.all P = true →
      natListContains k S = true → P k = true
  | [], _, _, h => by cases h
  | y :: ys, k, hA, h => by
    unfold natListContains at h
    cases hk : Nat.beq k y with
    | true =>
      rw [Nat.eq_of_beq_eq_true hk]
      exact Anneal.InitLemmas.bool_and_left hA
    | false =>
      rw [hk] at h
      exact natListContains_all (Anneal.InitLemmas.bool_and_right hA) h

theorem pureProg_of_check {p : Program} {S : List Nat}
    (h : PureProgB p S = true) : PureProgV2 p S := by
  have hPsBool := Anneal.InitLemmas.bool_and_left h
  have hBodies := Anneal.InitLemmas.bool_and_right h
  refine ⟨?_, ?_⟩
  · cases hPs : p.panicStrategy with
    | abort => rfl
    | unwind => rw [hPs] at hPsBool; cases hPsBool
  · intro k hk body hb
    have hc : (match Trusted.MirSemantics.getElem? p.bodies k with
        | some b => PureBodyV2 S b
        | none => true) = true := natListContains_all hBodies hk
    rw [hb] at hc
    exact hc

/-- A frame running a pure body with no local in memory. -/
@[expose] def FrOkV2 (p : Program) (S : List Nat) (f : FrameState) : Prop :=
  (∀ body, activeFrameBody p f = some body → PureBodyV2 S body = true) ∧
    NoIndV2 f.locals

/-- One step of active frame `f` above `callers`: memory is unchanged, and
either `f` continues, or a pure callee frame is pushed on top of `f`'s
continuation. -/
@[expose] def PureNextV2 (p : Program) (S : List Nat) (f : FrameState)
    (callers : List FrameState) (cm : CallerMemory) (m : MemoryState) :
    StepResult State TerminalOut → Prop
  | .step s' => s'.mem = m ∧ s'.callerMem = cm ∧
      ((∃ f', s'.frames = f' :: callers ∧ SameFrV2 f f' ∧
          NoIndV2 f'.locals) ∨
        (∃ g f', s'.frames = g :: f' :: callers ∧ FrOkV2 p S g ∧
          SameFrV2 f f' ∧ NoIndV2 f'.locals))
  | .done out => ∃ c, out = .aborted c
  | .fault _ => True

theorem all_get {α : Type} {P : α → Bool} :
    ∀ {l : List α} {i : Nat} {x : α}, l.all P = true →
      Trusted.MirSemantics.getElem? l i = some x → P x = true
  | [], _, _, _, h => by cases h
  | y :: ys, 0, x, hA, h => by
    injection h with h
    subst h
    exact Anneal.InitLemmas.bool_and_left hA
  | y :: ys, i + 1, x, hA, h =>
    all_get (Anneal.InitLemmas.bool_and_right hA) h

theorem frOk_same {p : Program} {S : List Nat} {f f' : FrameState}
    (hF : FrOkV2 p S f) (hs : SameFrV2 f f') (hN : NoIndV2 f'.locals) :
    FrOkV2 p S f' := by
  refine ⟨?_, hN⟩
  intro body hb
  apply hF.1 body
  revert hb
  unfold activeFrameBody
  rw [hs.1, hs.2.1]
  exact id

theorem attach_local {p : Program} {S : List Nat} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {res : StepResult State TerminalOut} (h : LocalNextV2 f cm m res) :
    PureNextV2 p S f callers cm m (attachCallers callers res) := by
  cases res with
  | step s' =>
    let ⟨hm, hc, f', hfr, hs, hN⟩ := h
    cases callers with
    | nil =>
      refine ⟨hm, hc, Or.inl ⟨f', ?_, hs, hN⟩⟩
      exact hfr
    | cons c cs =>
      refine ⟨hm, hc, Or.inl ⟨f', ?_, hs, hN⟩⟩
      change s'.frames ++ c :: cs = f' :: c :: cs
      rw [hfr]
      rfl
  | done out =>
    rw [attachCallers_done]
    exact h
  | fault k =>
    rw [attachCallers_fault]
    exact True.intro

theorem call_next {p : Program} {S : List Nat} {body : Body}
    {f : FrameState} {callers : List FrameState} {m : MemoryState}
    {cm : CallerMemory} {callee : DefId} {args : List Operand}
    {dst : Place} {tgt : Option BasicBlockId} {u : UnwindAction}
    (hProg : PureProgV2 p S) (hN : NoIndV2 f.locals)
    (hOk : (natListContains callee S && args.all OpOkV2) = true) :
    PureNextV2 p S f callers cm m
      (evalCallV2 p body f callers m cm callee args dst tgt u) := by
  have hIn := Anneal.InitLemmas.bool_and_left hOk
  have hA := Anneal.InitLemmas.bool_and_right hOk
  unfold evalCallV2
  cases tgt with
  | none => exact True.intro
  | some t =>
    rw [hProg.1]
    cases u with
    | cleanup b => exact True.intro
    | _ =>
      dsimp only
      cases moveDefinitelyDisjoint args dst with
      | false => exact True.intro
      | true =>
        cases callInPlaceArgsV2 f.locals args with
        | true => exact True.intro
        | false =>
          cases localIsIndirectV2 f.locals dst.localId with
          | true => exact True.intro
          | false =>
            cases Trusted.MirSemantics.getElem? body.locals dst.localId with
            | none =>
              cases Trusted.MirSemantics.getElem? p.bodies callee <;>
                exact True.intro
            | some dstTy =>
              cases hCB : Trusted.MirSemantics.getElem? p.bodies callee with
              | none => exact True.intro
              | some cb =>
                dsimp only
                cases bodyCallAdmittedWithProgramV2 p cb with
                | false => exact True.intro
                | true =>
                  cases Trusted.MirSemantics.getElem? cb.locals 0 with
                  | none => exact True.intro
                  | some retTy =>
                    dsimp only
                    cases MirTy.beq retTy dstTy with
                    | false => exact True.intro
                    | true =>
                      cases hE : evalArgOperandsV2 body.locals f.locals m args
                        with
                      | error e => exact True.intro
                      | ok r =>
                        cases r with
                        | mk ta r2 =>
                          cases r2 with
                          | mk la ma =>
                            have hP := evalArgOperandsV2_pure hN hA hE
                            have hG : FrOkV2 p S
                                (calleeFrameV2 callee
                                  (initLocalsLoop cb (argValues ta) 0 cb.locals)
                                  dst t) :=
                              ⟨fun b hb => hProg.2 callee hIn b
                                (hCB.symm.trans hb ▸ hCB),
                                noInd_initLocals cb _ 0 cb.locals⟩
                            dsimp only
                            cases Trusted.MirSemantics.getElem? la dst.localId
                              with
                            | none => exact True.intro
                            | some slot =>
                              cases slot with
                              | dead => exact True.intro
                              | _ =>
                                dsimp only
                                cases typedArgsMatchV2 ta
                                    ((cb.locals.drop 1).take cb.argumentCount) with
                                | false => exact True.intro
                                | true =>
                                  cases checkArgsMatchV2 (argValues ta)
                                      ((cb.locals.drop 1).take cb.argumentCount) with
                                  | false => exact True.intro
                                  | true =>
                                    cases (if !tyListHasDynV2
                                        ((cb.locals.drop 1).take cb.argumentCount) then
                                        refsValidInMemList ma
                                          ((cb.locals.drop 1).take cb.argumentCount)
                                          (argValues ta)
                                      else
                                        refsValidInMemListWithVTables p.vtables ma
                                          ((cb.locals.drop 1).take cb.argumentCount)
                                          (argValues ta)) with
                                    | false => exact True.intro
                                    | true =>
                                      cases spansPairwiseDisjoint
                                          (if !tyListHasDynV2
                                              ((cb.locals.drop 1).take cb.argumentCount) then
                                            valueAccessSpansList ma
                                              ((cb.locals.drop 1).take cb.argumentCount)
                                              (argValues ta)
                                           else
                                            valueAccessSpansListWithVTables p.vtables ma
                                              ((cb.locals.drop 1).take cb.argumentCount)
                                              (argValues ta)) with
                                      | false => exact True.intro
                                      | true =>
                                        exact ⟨hP.1, rfl, Or.inr ⟨_, _, rfl, hG,
                                          SameFrV2.refl f, hP.2⟩⟩

/-! ## Returns and Single Steps -/

theorem dealloc_frame_ok (m : MemoryState) :
    ∀ {l : List LocalSlot}, NoIndV2 l → deallocateFrameLocalsV2 m l = .ok m
  | [], _ => rfl
  | x :: xs, hN => by
    have hxs : NoIndV2 xs := fun k mp hc => hN (k + 1) mp hc
    unfold deallocateFrameLocalsV2
    cases x with
    | indirect mp => exact absurd rfl (hN 0 mp)
    | _ => exact dealloc_frame_ok m hxs

/-- The return of a callee frame above `caller :: rest`: memory unchanged,
`caller` resumes. -/
@[expose] def RetNextV2 (caller : FrameState) (rest : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    StepResult State TerminalOut → Prop
  | .step s' => s'.mem = m ∧ s'.callerMem = cm ∧
      ∃ c', s'.frames = c' :: rest ∧ SameFrV2 caller c' ∧ NoIndV2 c'.locals
  | .done _ => False
  | .fault _ => True

theorem resRes_tail {caller : FrameState} {rest : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {e : Except FaultKind Val}
    {o : Option MirTy} {K : Val → MirTy → StepResult State TerminalOut}
    (hK : ∀ v ty, RetNextV2 caller rest cm m (K v ty)) :
    RetNextV2 caller rest cm m (match e, o with
      | .error k, _ => .fault k
      | .ok _, none => .fault .unsupported
      | .ok v, some ty => K v ty) := by
  cases e <;> cases o <;> first
    | exact True.intro
    | exact hK _ _

theorem ret_write {cb : Body} {cbb : BasicBlock} {caller : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {dst : Place} {t : BasicBlockId} {ty : MirTy} {v : Val}
    (hNoInd : NoIndV2 caller.locals) :
    RetNextV2 caller rest cm m
      (if !Nat.beq caller.stmtIdx cbb.statements.length ||
          !dst.projection.isEmpty then
        .fault .unsupported
      else
        match writePlaceV2 cb.locals caller.locals m dst ty v with
        | .error k => .fault k
        | .ok (locals2, mem2) =>
          .step {
            frames := {
              caller with
              blockIdx := t
              stmtIdx := 0
              locals := locals2
            } :: rest
            callerMem := cm
            mem := mem2
          }) := by
  cases Nat.beq caller.stmtIdx cbb.statements.length with
  | false => exact True.intro
  | true =>
    cases dst with
    | mk k projs =>
      cases projs with
      | cons _ _ => exact True.intro
      | nil =>
        cases hW : writePlaceV2 cb.locals caller.locals m ⟨k, []⟩ ty v with
        | error e => exact True.intro
        | ok r2 =>
          cases r2 with
          | mk l2 m2 =>
            have hQ := writeLocal_pure hNoInd hW
            exact ⟨hQ.1, rfl, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, hQ.2⟩

theorem ret_next {p : Program} {S : List Nat} {body : Body}
    {bb : BasicBlock} {frame caller : FrameState} {rest : List FrameState}
    {m : MemoryState} {cm : CallerMemory} (hN : NoIndV2 frame.locals)
    (hFc : FrOkV2 p S caller) :
    RetNextV2 caller rest cm m
      (evalReturnToCallerV2 p body bb frame caller rest m cm) := by
  unfold evalReturnToCallerV2
  cases bb.cleanup with
  | true => exact True.intro
  | false =>
    dsimp only
    cases Trusted.MirSemantics.getElem? body.locals 0 with
    | none => exact True.intro
    | some retTy =>
      dsimp only
      cases hz : Trusted.MirSemantics.getElem? frame.locals 0 with
      | none => exact True.intro
      | some slot =>
        cases slot with
        | indirect mp => exact absurd hz (hN 0 mp)
        | dead => exact True.intro
        | partialTuple _ | movedEnumDiscr _ => exact True.intro
        | immediate o =>
          cases o with
          | none => exact True.intro
          | some r =>
            dsimp only
            rw [dealloc_frame_ok m hN]
            dsimp only
            cases (if !tyHasDynV2 retTy then refsValidInMem m retTy r
              else refsValidInMemWithVTables body.vtables m retTy r) with
            | false => exact True.intro
            | true =>
              cases spansPairwiseDisjoint
                (if !tyHasDynV2 retTy then valueAccessSpans m retTy r
                 else valueAccessSpansWithVTables body.vtables m retTy r) with
              | false => exact True.intro
              | true =>
                cases frame.retDst? with
                | none => exact True.intro
                | some dst =>
                  cases frame.retTarget? with
                  | none => exact True.intro
                  | some t =>
                    dsimp only
                    cases hCb : activeFrameBody p caller with
                    | none => exact True.intro
                    | some cb =>
                      dsimp only
                      cases hCbb : Trusted.MirSemantics.getElem? cb.basicBlocks
                          caller.blockIdx with
                      | none => exact True.intro
                      | some cbb =>
                        dsimp only
                        have hCB := hFc.1 cb hCb
                        have hbb := all_get hCB hCbb
                        have hCT := Anneal.InitLemmas.bool_and_right hbb
                        cases hTm : cbb.terminator with
                        | call _ _ _ _ _ =>
                          cases Trusted.MirSemantics.getElem? cb.locals
                              dst.localId with
                          | none => exact True.intro
                          | some ty =>
                            exact ret_write (cb := cb) (cbb := cbb)
                              (rest := rest) (cm := cm) (m := m) (dst := dst)
                              (t := t) (ty := ty) (v := r) hFc.2
                        | callNe _ _ _ _ _ =>
                          cases r with
                          | bool b =>
                            cases Trusted.MirSemantics.getElem? cb.locals
                                dst.localId with
                            | none => exact True.intro
                            | some ty =>
                              exact ret_write (cb := cb) (cbb := cbb)
                                (rest := rest) (cm := cm) (m := m) (dst := dst)
                                (t := t) (ty := ty) (v := .bool !b) hFc.2
                          | _ => exact True.intro
                        | callVia _ _ _ _ _ _ =>
                          rw [hTm] at hCT
                          cases hCT
                        | vtableCall _ _ _ _ _ _ =>
                          rw [hTm] at hCT
                          cases hCT
                        | callIndirect _ _ _ _ _ _ =>
                          rw [hTm] at hCT
                          cases hCT
                        | _ => exact True.intro

/-- The active frame sits at a `return` terminator. -/
@[expose] def AtRetV2 (p : Program) (f : FrameState) (body : Body)
    (bb : BasicBlock) : Prop :=
  activeFrameBody p f = some body ∧
    Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb ∧
    Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none ∧
    Nat.beq f.stmtIdx bb.statements.length = true ∧
    bb.terminator = .return_

theorem evalStepV2_ret {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} (hAt : AtRetV2 p f body bb) :
    evalStepV2 p (mkStateV2 (f :: callers) cm m) =
      match callers with
      | [] => evalTerminatorV2 body bb f m cm p.panicStrategy
          p.hasLocalPanicHandler p.overflowChecks
      | caller :: rest =>
        evalReturnToCallerV2 p body bb f caller rest m cm := by
  let ⟨hBody, hBB, hStmt, hEnd, hT⟩ := hAt
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd]
  rw [hT]
  rfl

theorem evalStepV2_callAt {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {k : DefId} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {u : UnwindAction}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hEnd : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .call k args dst tgt u ∨
      bb.terminator = .callNe k args dst tgt u) :
    evalStepV2 p (mkStateV2 (f :: callers) cm m) =
      evalCallV2 p body f callers m cm k args dst tgt u := by
  unfold evalStepV2
  dsimp only
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd]
  cases hT with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

theorem pure_step {p : Program} {S : List Nat} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    (hProg : PureProgV2 p S) (hF : FrOkV2 p S f) :
    (∃ body bb, AtRetV2 p f body bb) ∨
      PureNextV2 p S f callers cm m
        (evalStepV2 p (mkStateV2 (f :: callers) cm m)) := by
  cases hB : activeFrameBody p f with
  | none =>
    refine Or.inr ?_
    unfold evalStepV2
    dsimp only
    rw [hB]
    exact True.intro
  | some body =>
    have hPB := hF.1 body hB
    cases hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx
      with
    | none =>
      refine Or.inr ?_
      unfold evalStepV2
      dsimp only
      rw [hB]
      dsimp only
      rw [hBB]
      exact True.intro
    | some bb =>
      have hbb := all_get hPB hBB
      cases hS : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
      | some stmt =>
        refine Or.inr ?_
        unfold evalStepV2
        dsimp only
        rw [hB]
        dsimp only
        rw [hBB]
        dsimp only
        rw [hS]
        exact attach_local (stmt_local hF.2
          (all_get (Anneal.InitLemmas.bool_and_left hbb) hS))
      | none =>
        cases hE : Nat.beq f.stmtIdx bb.statements.length with
        | false =>
          refine Or.inr ?_
          unfold evalStepV2
          dsimp only
          rw [hB]
          dsimp only
          rw [hBB]
          dsimp only
          rw [hS]
          dsimp only
          rw [hE]
          exact True.intro
        | true =>
          have hT := Anneal.InitLemmas.bool_and_right hbb
          revert hT
          cases hTm : bb.terminator with
          | return_ =>
            intro _
            exact Or.inl ⟨body, bb, hB, hBB, hS, hE, hTm⟩
          | call k args dst tgt u =>
            intro hT
            refine Or.inr ?_
            rw [evalStepV2_callAt hB hBB hS hE (Or.inl hTm)]
            exact call_next hProg hF.2 hT
          | callNe k args dst tgt u =>
            intro hT
            refine Or.inr ?_
            rw [evalStepV2_callAt hB hBB hS hE (Or.inr hTm)]
            exact call_next hProg hF.2 hT
          | _ =>
            intro hT
            first
            | refine Or.inr ?_
              have hLoc : isFrameLocalTerminatorV2 p.panicStrategy bb.terminator = true := by
                rw [hTm, hProg.1]
                rfl
              rw [evalStepV2_term_frame hB hBB hS hE hLoc]
              exact attach_local
                (term_local hProg.1 hF.2 (by rw [hTm]; exact hT) hLoc)
            | cases hT

/-! ## Checkpoints -/

/-- The checks a `return` makes of the returning frame all pass. -/
@[expose] def RetGoodV2 (body : Body) (bb : BasicBlock) (f : FrameState)
    (m : MemoryState) : Prop :=
  bb.cleanup = false ∧ ∃ retTy r,
    Trusted.MirSemantics.getElem? body.locals 0 = some retTy ∧
    Trusted.MirSemantics.getElem? f.locals 0 = some (.immediate (some r)) ∧
    (if !tyHasDynV2 retTy then refsValidInMem m retTy r
     else refsValidInMemWithVTables body.vtables m retTy r) = true ∧
    spansPairwiseDisjoint
      (if !tyHasDynV2 retTy then valueAccessSpans m retTy r
       else valueAccessSpansWithVTables body.vtables m retTy r) = true

theorem root_ret {body : Body} {bb : BasicBlock} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {ps : PanicStrategy} {hp oc : Bool}
    (hN : NoIndV2 f.locals) (hT : bb.terminator = .return_) :
    (∃ k, evalTerminatorV2 body bb f m cm ps hp oc = .fault k) ∨
      RetGoodV2 body bb f m := by
  unfold evalTerminatorV2
  rw [hT]
  dsimp only
  cases hc : bb.cleanup with
  | true => exact Or.inl ⟨_, rfl⟩
  | false =>
    cases hR : Trusted.MirSemantics.getElem? body.locals 0 with
    | none => exact Or.inl ⟨_, rfl⟩
    | some retTy =>
      dsimp only
      cases hz : Trusted.MirSemantics.getElem? f.locals 0 with
      | none => exact Or.inl ⟨_, rfl⟩
      | some slot =>
        cases slot with
        | indirect mp => exact absurd hz (hN 0 mp)
        | dead => exact Or.inl ⟨_, rfl⟩
        | partialTuple _ | movedEnumDiscr _ => exact Or.inl ⟨_, rfl⟩
        | immediate o =>
          cases o with
          | none => exact Or.inl ⟨_, rfl⟩
          | some r =>
            dsimp only
            cases hasEscapingRodataPtr cm m retTy r <;>
              cases refsStayInCallerMem cm retTy r <;>
              cases hV : (if !tyHasDynV2 retTy then refsValidInMem m retTy r
                else refsValidInMemWithVTables body.vtables m retTy r) <;>
              cases hS : spansPairwiseDisjoint
                (if !tyHasDynV2 retTy then valueAccessSpans m retTy r
                 else valueAccessSpansWithVTables body.vtables m retTy r) <;>
              first
                | exact Or.inl ⟨_, rfl⟩
                | exact Or.inr ⟨hc, retTy, r, hR, hz, hV, hS⟩

theorem nonroot_ret {p : Program} {body : Body} {bb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState} {m : MemoryState}
    {cm : CallerMemory} (hN : NoIndV2 f.locals) :
    (∃ k, evalReturnToCallerV2 p body bb f caller rest m cm = .fault k) ∨
      RetGoodV2 body bb f m := by
  unfold evalReturnToCallerV2
  cases hc : bb.cleanup with
  | true => exact Or.inl ⟨_, rfl⟩
  | false =>
    dsimp only
    cases hR : Trusted.MirSemantics.getElem? body.locals 0 with
    | none => exact Or.inl ⟨_, rfl⟩
    | some retTy =>
      dsimp only
      cases hz : Trusted.MirSemantics.getElem? f.locals 0 with
      | none => exact Or.inl ⟨_, rfl⟩
      | some slot =>
        cases slot with
        | indirect mp => exact absurd hz (hN 0 mp)
        | dead => exact Or.inl ⟨_, rfl⟩
        | partialTuple _ | movedEnumDiscr _ => exact Or.inl ⟨_, rfl⟩
        | immediate o =>
          cases o with
          | none => exact Or.inl ⟨_, rfl⟩
          | some r =>
            dsimp only
            rw [dealloc_frame_ok m hN]
            dsimp only
            cases hV : (if !tyHasDynV2 retTy then refsValidInMem m retTy r
              else refsValidInMemWithVTables body.vtables m retTy r) with
            | false => exact Or.inl ⟨_, rfl⟩
            | true =>
              cases hS : spansPairwiseDisjoint
                (if !tyHasDynV2 retTy then valueAccessSpans m retTy r
                 else valueAccessSpansWithVTables body.vtables m retTy r) with
              | false => exact Or.inl ⟨_, rfl⟩
              | true => exact Or.inr ⟨hc, retTy, r, hR, hz, hV, hS⟩

/-- Partial-correctness outcome of one step with no successor state. -/
@[expose] def NoStepV2 (post : TerminalOut → Prop) :
    StepResult State TerminalOut → Prop
  | .step _ => False
  | .done out => post out
  | .fault _ => True

theorem top_ret {p : Program} {callee : DefId} {dst : Place}
    {t : BasicBlockId} {stack : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {f : FrameState} {body : Body} {bb : BasicBlock}
    {post : TerminalOut → Prop}
    (hN : NoIndV2 f.locals) (hAt : AtRetV2 p f body bb)
    (hCal : Trusted.MirSemantics.getElem? p.bodies callee = some body)
    (hd : f.retDst? = some dst) (ht : f.retTarget? = some t) :
    CalleeReturnsV2 p callee dst t stack cm (fun _ memD => memD = m)
        (mkStateV2 (f :: stack) cm m) ∨
      NoStepV2 post (evalStepV2 p (mkStateV2 (f :: stack) cm m)) := by
  have hGood : (∃ k, evalStepV2 p (mkStateV2 (f :: stack) cm m) =
      .fault k) ∨ RetGoodV2 body bb f m := by
    rw [evalStepV2_ret hAt]
    cases stack with
    | nil => exact root_ret hN hAt.2.2.2.2
    | cons c rest => exact nonroot_ret hN
  cases hGood with
  | inl hF =>
    let ⟨k, hk⟩ := hF
    refine Or.inr ?_
    rw [hk]
    exact True.intro
  | inr hG =>
    let ⟨hc, retTy, r, hR, hz, hV, hS⟩ := hG
    let ⟨hB, hBB, hSt, hE, hT⟩ := hAt
    exact Or.inl ⟨f, body, bb, retTy, r, m, rfl, rfl, hd, ht, hB, hCal,
      hBB, hSt, hE, hT, hc, hR, hz, dealloc_frame_ok m hN, hV, hS, rfl⟩

/-- Loop invariant of a pure call: memory unchanged, and the callee frame
`f0` (with its continuation) under a chain `c` of pure frames. -/
@[expose] def PureInvV2 (p : Program) (S : List Nat) (callee : DefId)
    (dst : Place) (t : BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m0 : MemoryState) (s : State) : Prop :=
  s.mem = m0 ∧ s.callerMem = cm ∧ ∃ c f0,
    s.frames = c ++ f0 :: stack ∧ (∀ g, g ∈ c → FrOkV2 p S g) ∧
    FrOkV2 p S f0 ∧ f0.defId = callee ∧ f0.sysrootOp? = none ∧
    f0.retDst? = some dst ∧ f0.retTarget? = some t

@[expose] def AbortOnlyV2 (out : TerminalOut) : Prop := ∃ c, out = .aborted c

theorem mem_cons_frOk {p : Program} {S : List Nat} {g : FrameState}
    {c : List FrameState} (hg : FrOkV2 p S g)
    (hc : ∀ x, x ∈ c → FrOkV2 p S x) :
    ∀ x, x ∈ g :: c → FrOkV2 p S x := by
  intro x hx
  cases hx with
  | head => exact hg
  | tail _ h => exact hc x h

theorem nil_frOk {p : Program} {S : List Nat} :
    ∀ x, x ∈ ([] : List FrameState) → FrOkV2 p S x := by
  intro x hx
  cases hx

/-! ## The Call Loop -/

theorem next_ok {p : Program} {S : List Nat} {g : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m0 : MemoryState}
    {Inv Exit : State → Prop} {res : StepResult State TerminalOut}
    (h : PureNextV2 p S g callers cm m0 res)
    (hb : ∀ s', s'.mem = m0 → s'.callerMem = cm →
      ((∃ f', s'.frames = f' :: callers ∧ SameFrV2 g f' ∧
          NoIndV2 f'.locals) ∨
        (∃ g2 f', s'.frames = g2 :: f' :: callers ∧ FrOkV2 p S g2 ∧
          SameFrV2 g f' ∧ NoIndV2 f'.locals)) → Inv s') :
    (match res with
      | .step s' => Inv s' ∨ Exit s'
      | .done out => AbortOnlyV2 out
      | .fault _ => True) := by
  cases res with
  | step s' => exact Or.inl (hb s' h.1 h.2.1 h.2.2)
  | done out => exact h
  | fault k => exact True.intro

theorem ret_ok {caller : FrameState} {rest : List FrameState}
    {cm : CallerMemory} {m0 : MemoryState} {Inv Exit : State → Prop}
    {res : StepResult State TerminalOut}
    (h : RetNextV2 caller rest cm m0 res)
    (hb : ∀ s', s'.mem = m0 → s'.callerMem = cm →
      (∃ c', s'.frames = c' :: rest ∧ SameFrV2 caller c' ∧
        NoIndV2 c'.locals) → Inv s') :
    (match res with
      | .step s' => Inv s' ∨ Exit s'
      | .done out => AbortOnlyV2 out
      | .fault _ => True) := by
  cases res with
  | step s' => exact Or.inl (hb s' h.1 h.2.1 h.2.2)
  | done out => cases h
  | fault k => exact True.intro

theorem inv_step_top {p : Program} {S : List Nat} {callee : DefId}
    {dst : Place} {t : BasicBlockId} {stack : List FrameState}
    {cm : CallerMemory} {m0 : MemoryState} {f0 : FrameState}
    (hProg : PureProgV2 p S) (hF0 : FrOkV2 p S f0)
    (hdef : f0.defId = callee) (hsys : f0.sysrootOp? = none)
    (hd : f0.retDst? = some dst) (ht : f0.retTarget? = some t) :
    CalleeReturnsV2 p callee dst t stack cm (fun _ memD => memD = m0)
        (mkStateV2 (f0 :: stack) cm m0) ∨
      (match evalStepV2 p (mkStateV2 (f0 :: stack) cm m0) with
        | .step s' => PureInvV2 p S callee dst t stack cm m0 s' ∨
            CalleeReturnsV2 p callee dst t stack cm
              (fun _ memD => memD = m0) s'
        | .done out => AbortOnlyV2 out
        | .fault _ => True) := by
  cases pure_step (callers := stack) (cm := cm) (m := m0) hProg hF0 with
  | inl hR =>
    let ⟨body, bb, hAt⟩ := hR
    have hCal : Trusted.MirSemantics.getElem? p.bodies callee =
        some body := by
      have hB := hAt.1
      unfold activeFrameBody at hB
      rw [hsys, hdef] at hB
      exact hB
    cases top_ret (post := AbortOnlyV2) hF0.2 hAt hCal hd ht with
    | inl hX => exact Or.inl hX
    | inr hNS =>
      refine Or.inr ?_
      revert hNS
      cases evalStepV2 p (mkStateV2 (f0 :: stack) cm m0) with
      | step s' => intro h; cases h
      | done out => exact id
      | fault k => intro _; exact True.intro
  | inr hP =>
    refine Or.inr (next_ok hP ?_)
    intro s' hm hcm hfr
    cases hfr with
    | inl hA =>
      let ⟨f', hf, hs, hN'⟩ := hA
      exact ⟨hm, hcm, [], f', hf, nil_frOk, frOk_same hF0 hs hN',
        hs.1.trans hdef, hs.2.1.trans hsys, hs.2.2.1.trans hd,
        hs.2.2.2.trans ht⟩
    | inr hB =>
      let ⟨g2, f', hf, hG2, hs, hN'⟩ := hB
      exact ⟨hm, hcm, [g2], f', hf, mem_cons_frOk hG2 nil_frOk,
        frOk_same hF0 hs hN', hs.1.trans hdef, hs.2.1.trans hsys,
        hs.2.2.1.trans hd, hs.2.2.2.trans ht⟩

theorem inv_step_chain {p : Program} {S : List Nat} {callee : DefId}
    {dst : Place} {t : BasicBlockId} {stack : List FrameState}
    {cm : CallerMemory} {m0 : MemoryState} {f0 g : FrameState}
    {c : List FrameState}
    (hProg : PureProgV2 p S) (hg : FrOkV2 p S g)
    (hc : ∀ x, x ∈ c → FrOkV2 p S x) (hF0 : FrOkV2 p S f0)
    (hdef : f0.defId = callee) (hsys : f0.sysrootOp? = none)
    (hd : f0.retDst? = some dst) (ht : f0.retTarget? = some t) :
    (match evalStepV2 p (mkStateV2 (g :: (c ++ f0 :: stack)) cm m0) with
      | .step s' => PureInvV2 p S callee dst t stack cm m0 s' ∨
          CalleeReturnsV2 p callee dst t stack cm
            (fun _ memD => memD = m0) s'
      | .done out => AbortOnlyV2 out
      | .fault _ => True) := by
  cases pure_step (callers := c ++ f0 :: stack) (cm := cm) (m := m0)
      hProg hg with
  | inl hR =>
    let ⟨body, bb, hAt⟩ := hR
    cases c with
    | nil =>
      have hRN : RetNextV2 f0 stack cm m0
          (evalStepV2 p (mkStateV2 (g :: ([] ++ f0 :: stack)) cm m0)) := by
        rw [evalStepV2_ret hAt]
        exact ret_next hg.2 hF0
      refine ret_ok hRN ?_
      intro s' hm hcm hA
      let ⟨f', hf, hs, hN'⟩ := hA
      exact ⟨hm, hcm, [], f', hf, nil_frOk, frOk_same hF0 hs hN',
        hs.1.trans hdef, hs.2.1.trans hsys, hs.2.2.1.trans hd,
        hs.2.2.2.trans ht⟩
    | cons h c' =>
      have hh : FrOkV2 p S h := hc h (List.Mem.head _)
      have hc' : ∀ x, x ∈ c' → FrOkV2 p S x :=
        fun x hx => hc x (List.Mem.tail _ hx)
      have hRN : RetNextV2 h (c' ++ f0 :: stack) cm m0
          (evalStepV2 p
            (mkStateV2 (g :: ((h :: c') ++ f0 :: stack)) cm m0)) := by
        rw [evalStepV2_ret hAt]
        exact ret_next hg.2 hh
      refine ret_ok hRN ?_
      intro s' hm hcm hA
      let ⟨h', hf, hs, hN'⟩ := hA
      exact ⟨hm, hcm, h' :: c', f0, hf,
        mem_cons_frOk (frOk_same hh hs hN') hc', hF0, hdef, hsys, hd, ht⟩
  | inr hP =>
    refine next_ok hP ?_
    intro s' hm hcm hfr
    cases hfr with
    | inl hA =>
      let ⟨g', hf, hs, hN'⟩ := hA
      exact ⟨hm, hcm, g' :: c, f0, hf,
        mem_cons_frOk (frOk_same hg hs hN') hc, hF0, hdef, hsys, hd, ht⟩
    | inr hB =>
      let ⟨g2, g', hf, hG2, hs, hN'⟩ := hB
      exact ⟨hm, hcm, g2 :: g' :: c, f0, hf,
        mem_cons_frOk hG2 (mem_cons_frOk (frOk_same hg hs hN') hc), hF0,
        hdef, hsys, hd, ht⟩

theorem step_to_until {p : Program} {Inv Exit : State → Prop}
    {post : TerminalOut → Prop} {s : State}
    (h : match evalStepV2 p s with
      | .step s' => Inv s' ∨ Exit s'
      | .done out => post out
      | .fault _ => True) :
    ∀ fuel, match evalStepV2 p s with
      | .step s' => wlpUntilV2 p (fun s'' => Inv s'' ∨ Exit s'') post fuel s'
      | .done out => post out
      | .fault _ => True := by
  intro fuel
  revert h
  cases evalStepV2 p s with
  | step s' =>
    intro h
    cases fuel with
    | zero => exact True.intro
    | succ n => exact Or.inl h
  | done out => exact id
  | fault k => intro _; exact True.intro

/-- **Pure calls.** If every body named in `S` is pure (`PureProgV2`), then
a call to any `callee ∈ S` leaves memory exactly unchanged when it returns,
and its only terminal outcome is an abort. -/
theorem pureCall_summary {p : Program} {S : List Nat} {callee : DefId}
    {P : List Val → MemoryState → Prop} (hProg : PureProgV2 p S)
    (hIn : natListContains callee S = true) :
    CallSummaryWlpV2 p callee P (fun _ m _ m' => m' = m) AbortOnlyV2 := by
  intro cb args m dst t stack cm hCB _
  refine wlpLoopV2 (Inv := PureInvV2 p S callee dst t stack cm m) ?_ ?_
  · intro s hI
    cases s with
    | mk frames cm' m' =>
      let ⟨hm, hcm, c, f0, hfr, hc, hF0, hdef, hsys, hd, ht⟩ := hI
      have hm2 : m' = m := hm
      have hcm2 : cm' = cm := hcm
      have hfr2 : frames = c ++ f0 :: stack := hfr
      subst hm2
      subst hcm2
      subst hfr2
      cases c with
      | nil =>
        cases inv_step_top hProg hF0 hdef hsys hd ht with
        | inl hX => exact Or.inl hX
        | inr hS => exact Or.inr (step_to_until hS)
      | cons g c' =>
        exact Or.inr (step_to_until (inv_step_chain hProg
          (hc g (List.Mem.head _)) (fun x hx => hc x (List.Mem.tail _ hx))
          hF0 hdef hsys hd ht))
  · exact ⟨rfl, rfl, [], _, rfl, nil_frOk,
      ⟨fun b hb => hProg.2 callee hIn b (hCB.symm.trans hb ▸ hCB),
        noInd_initLocals cb args 0 cb.locals⟩, rfl, rfl, rfl, rfl⟩

/-- `CalleeAtReturnV2` weakens in its result relation. -/
theorem calleeAtReturn_mono {p : Program} {callee : DefId} {dst : Place}
    {t : BasicBlockId} {stack : List FrameState} {cm : CallerMemory}
    {R R' : Val → MemoryState → Prop} {s : State}
    (hR : ∀ r m, R r m → R' r m)
    (h : CalleeAtReturnV2 p callee dst t stack cm R s) :
    CalleeAtReturnV2 p callee dst t stack cm R' s :=
  h.elim fun frame h => h.elim fun body h => h.elim fun bb h =>
    h.elim fun retTy h => h.elim fun r h =>
      ⟨frame, body, bb, retTy, r, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun memD a b c => hR r memD (h.2.2.2.2.2.2.2.2.2.2.2.2.2 memD a b c)⟩

/-- `CalleeReturnsV2` implies the dealloc-universal checkpoint
`CalleeAtReturnV2`. -/
theorem calleeReturns_at {p : Program} {callee : DefId} {dst : Place}
    {t : BasicBlockId} {stack : List FrameState} {cm : CallerMemory}
    {R : Val → MemoryState → Prop} {s : State}
    (h : CalleeReturnsV2 p callee dst t stack cm R s) :
    CalleeAtReturnV2 p callee dst t stack cm R s :=
  h.elim fun frame h => h.elim fun body h => h.elim fun bb h =>
    h.elim fun retTy h => h.elim fun r h => h.elim fun memD h =>
      ⟨frame, body, bb, retTy, r, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun memD' hD' _ _ => by
          rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hD'
          injection hD' with hE
          subst hE
          exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `pureCall_summary` at the checkpoint `CalleeAtReturnV2`. -/
theorem pureCall_summaryAt {p : Program} {S : List Nat} {callee : DefId}
    {P : List Val → MemoryState → Prop} (hProg : PureProgV2 p S)
    (hIn : natListContains callee S = true) :
    CallSummaryAtV2 p callee P (fun _ m _ m' => m' = m) AbortOnlyV2 :=
  fun cb args m dst t stack cm hC hP =>
    WlpV2.mono (fun _ hs => calleeReturns_at hs) (fun _ h => h)
      (pureCall_summary hProg hIn cb args m dst t stack cm hC hP)

end Anneal.PureExecV2

end
