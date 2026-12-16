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
public import Anneal.SccSharding.BinChunkTree
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec

public section

/-!
# Soundness Helpers: Operands (`Anneal.MirSymExec.V2.SoundnessOperand`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) soundness lemmas connecting Stage A symbolic operand,
projection, and dereference evaluation to
`Trusted.MirSemantics.evalOperandToSlotV2` and `evalArgOperandsV2`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.SccSharding

/-! ## 1. Elementary Boolean, Equality, and Obligation Helpers -/

theorem symBoolAndLeft {a b : Bool} (h : (a && b) = true) : a = true :=
  bool_and_left h

theorem symBoolAndRight {a b : Bool} (h : (a && b) = true) : b = true :=
  bool_and_right h

theorem symMirTyEq_mirTyBeq {a b : MirTy} (h : symMirTyEq a b = true) :
    MirTy.beq a b = true :=
  h

theorem symMirTyEq_sound {a b : MirTy} (h : symMirTyEq a b = true) : a = b :=
  mirTy_beq_sound a b h

theorem ite_some_eq_some {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c then a else none) = some x) :
    c = true ∧ a = some x := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem symIntWidth_beq_self : ∀ w : IntWidth, IntWidth.beq w w = true
  | .i8 => rfl
  | .i16 => rfl
  | .i32 => rfl
  | .i64 => rfl
  | .i128 => rfl
  | .isize => rfl

theorem symIntWidth_beq_sound :
    ∀ {a b : IntWidth}, IntWidth.beq a b = true → a = b
  | .i8, .i8, _ => rfl
  | .i16, .i16, _ => rfl
  | .i32, .i32, _ => rfl
  | .i64, .i64, _ => rfl
  | .i128, .i128, _ => rfl
  | .isize, .isize, _ => rfl

theorem symBool_beq_self : ∀ b : Bool, (b == b) = true
  | false => rfl
  | true => rfl

theorem symBool_beq_sound : ∀ {a b : Bool}, (a == b) = true → a = b
  | false, false, _ => rfl
  | true, true, _ => rfl

theorem symMut_beq_sound : ∀ {a b : Mutability}, Mutability.beq a b = true → a = b
  | .shared, .shared, _ => rfl
  | .mut, .mut, _ => rfl

theorem symEnumTagRepr_beq_self :
    ∀ t : EnumTagRepr, EnumTagRepr.beq t t = true
  | .zeroSized => rfl
  | .scalar w s => by
    change (IntWidth.beq w w && (s == s)) = true
    rw [symIntWidth_beq_self, symBool_beq_self]; rfl

theorem symNatListBeq_self :
    ∀ xs : List Nat, Trusted.MirAst.natListBeq xs xs = true
  | [] => rfl
  | _ :: xs => by
    change (Nat.beq _ _ && Trusted.MirAst.natListBeq xs xs) = true
    rw [Nat.beq_refl, symNatListBeq_self xs]; rfl

theorem symEnumTy_beq_self (e : EnumTy) : EnumTy.beq e e = true := by
  cases e with
  | mk _ _ _ _ dsL =>
    unfold EnumTy.beq
    rw [Nat.beq_refl, symIntWidth_beq_self, symBool_beq_self,
      symEnumTagRepr_beq_self]
    have hD := symNatListBeq_self dsL
    change (true && true && true && true && Trusted.MirAst.natListBeq dsL dsL) = true
    rw [hD]; rfl

theorem symGetElem?_eq {α : Type} :
    ∀ (xs : List α) (n : Nat), symGetElem? xs n = Trusted.MirSemantics.getElem? xs n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => symGetElem?_eq xs n

theorem symSetElem?_eq {α : Type} :
    ∀ (xs : List α) (n : Nat) (v : α),
      symSetElem? xs n v = Trusted.MirSemantics.setElem? xs n v
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: xs, n + 1, v => by
    dsimp only [symSetElem?, Trusted.MirSemantics.setElem?]
    rw [symSetElem?_eq xs n v]
    cases Trusted.MirSemantics.setElem? xs n v <;> rfl

theorem symU64_ofNat_toNat_of_blt {n : Nat}
    (h : Nat.blt n (Nat.pow 2 64) = true) :
    (UInt64.ofNat n).toNat = n :=
  u64_toNat_ofNat_of_lt (Nat.le_of_ble_eq_true h)

theorem symObligationsHoldV2_append {args : List Val} {base : MemoryState} :
    ∀ {xs ys : List SymObligationV2},
      symObligationsHoldV2From args base (xs ++ ys) ↔
        (symObligationsHoldV2From args base xs ∧ symObligationsHoldV2From args base ys)
  | [], _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | ob :: rest, ys => by
    have ih :=
      symObligationsHoldV2_append (args := args) (base := base) (xs := rest) (ys := ys)
    cases ob with
    | checkVal _ _ | refsValid _ _ _ | reborrowValid _ _ _ _ | readable _ _ _
    | writable _ _ _ _ | ptrAddInBounds _ _ _ _
    | sliceConstElemValid _ _ _ _ _ _ | sliceDynElemValid _ _ _ _
    | nonOverlapping _ _ _ _ _ =>
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (ih.mp h2).1⟩, (ih.mp h2).2⟩,
             fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ih.mpr ⟨h2, h3⟩⟩⟩

theorem symObligationsHoldV2_appendObs {args : List Val} {base : MemoryState}
    {xs ys : List SymObligationV2} :
    symObligationsHoldV2From args base (appendObs xs ys) ↔
      (symObligationsHoldV2From args base xs ∧ symObligationsHoldV2From args base ys) := by
  cases ys with
  | nil => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | cons _ _ => exact symObligationsHoldV2_append

/-! ## 2. `SymValV2.evalInMem` Rewrites & Partial-Tuple Concretization -/

theorem SymValV2.evalFrom_arg (args : List Val) (base : MemoryState) (idx : Nat) :
    (SymValV2.arg idx).evalFrom args base = Trusted.MirSemantics.getElem? args idx := rfl

theorem SymValV2.evalFrom_conc (args : List Val) (base : MemoryState) (v : Val) :
    (SymValV2.conc v).evalFrom args base = some v := rfl

theorem SymValV2.evalFrom_boolNot (args : List Val) (base : MemoryState)
    (x : SymValV2) :
    (SymValV2.boolNot x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valBoolNot? v
      | none => none := rfl

theorem SymValV2.evalFrom_unOp (args : List Val) (base : MemoryState)
    (op : UnOp) (x : SymValV2) :
    (SymValV2.unOp op x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valUnOp? op v
      | none => none := rfl

theorem SymValV2.evalFrom_binOp (args : List Val) (base : MemoryState)
    (op : BinOp) (l r : SymValV2) :
    (SymValV2.binOp op l r).evalFrom args base =
      match l.evalFrom args base with
      | none => none
      | some lv =>
        match r.evalFrom args base with
        | none => none
        | some rv => valBinOp? op lv rv := rfl

theorem SymValV2.evalFrom_intCast (args : List Val) (base : MemoryState)
    (castTy : MirTy) (x : SymValV2) :
    (SymValV2.intCast castTy x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valIntCast? castTy v
      | none => none := rfl

theorem SymValV2.evalFrom_projField (args : List Val) (base : MemoryState)
    (idx : Nat) (x : SymValV2) :
    (SymValV2.projField idx x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valProjField? idx v
      | none => none := rfl

theorem SymValV2.evalFrom_projIndex (args : List Val) (base : MemoryState)
    (len idx : Nat) (x : SymValV2) :
    (SymValV2.projIndex len idx x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valProjIndex? len idx v
      | none => none := rfl

theorem SymValV2.evalFrom_intToBytes (args : List Val) (base : MemoryState)
    (endian : TargetEndian) (w : IntWidth) (s : Bool) (x : SymValV2) :
    (SymValV2.intToBytes endian w s x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valIntToBytes? endian w s v
      | none => none := rfl

theorem SymValV2.evalFrom_intFromBytes (args : List Val) (base : MemoryState)
    (endian : TargetEndian) (w : IntWidth) (s : Bool) (x : SymValV2) :
    (SymValV2.intFromBytes endian w s x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valIntFromBytes? endian w s v
      | none => none := rfl

theorem SymValV2.evalFrom_ptrAdd (args : List Val) (base : MemoryState)
    (m : SymMemV2) (elemTy : MirTy) (p c : SymValV2) :
    (SymValV2.ptrAdd m elemTy p c).evalFrom args base =
      match m.evalFrom args base with
      | none => none
      | some ms =>
        match p.evalFrom args base with
        | none => none
        | some pv =>
          match c.evalFrom args base with
          | none => none
          | some cv => valPtrAddMem? ms elemTy pv cv := rfl

theorem SymValV2.evalFrom_ptrToPtr (args : List Val) (base : MemoryState)
    (srcTy castTy : MirTy) (x : SymValV2) :
    (SymValV2.ptrToPtr srcTy castTy x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valPtrToPtr? srcTy castTy v
      | none => none := rfl

theorem SymValV2.evalFrom_sliceLen (args : List Val) (base : MemoryState)
    (x : SymValV2) :
    (SymValV2.sliceLen x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valSliceLen? v
      | none => none := rfl

theorem SymValV2.evalFrom_sliceConstElemPtr (args : List Val)
    (base : MemoryState) (m : SymMemV2) (elemTy : MirTy) (s : SymValV2)
    (off minLen : Nat) (fromEnd : Bool) :
    (SymValV2.sliceConstElemPtr m elemTy s off minLen fromEnd).evalFrom
        args base =
      match m.evalFrom args base with
      | none => none
      | some ms =>
        match s.evalFrom args base with
        | none => none
        | some sv => valSliceConstElemPtr? ms elemTy sv off minLen fromEnd := rfl

theorem SymValV2.evalFrom_sliceDynElemPtr (args : List Val)
    (base : MemoryState) (m : SymMemV2) (elemTy : MirTy) (s idx : SymValV2) :
    (SymValV2.sliceDynElemPtr m elemTy s idx).evalFrom args base =
      match m.evalFrom args base with
      | none => none
      | some ms =>
        match s.evalFrom args base with
        | none => none
        | some sv =>
          match idx.evalFrom args base with
          | none => none
          | some iv => valSliceDynElemPtr? ms elemTy sv iv := rfl

theorem SymValV2.evalFrom_discriminant (args : List Val) (base : MemoryState)
    (srcTy dstTy : MirTy) (x : SymValV2) :
    (SymValV2.discriminant srcTy dstTy x).evalFrom args base =
      match x.evalFrom args base with
      | some v => valDiscriminant? srcTy dstTy v
      | none => none := rfl

theorem SymValV2.evalInMem_arg (args : List Val) (cm : CallerMemory) (idx : Nat) :
    (SymValV2.arg idx).evalInMem args cm = Trusted.MirSemantics.getElem? args idx := rfl

theorem SymValV2.evalInMem_conc (args : List Val) (cm : CallerMemory) (v : Val) :
    (SymValV2.conc v).evalInMem args cm = some v := rfl

theorem SymValV2.evalInMem_boolNot (args : List Val) (cm : CallerMemory)
    (x : SymValV2) :
    (SymValV2.boolNot x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valBoolNot? v
      | none => none := rfl

theorem SymValV2.evalInMem_unOp (args : List Val) (cm : CallerMemory)
    (op : UnOp) (x : SymValV2) :
    (SymValV2.unOp op x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valUnOp? op v
      | none => none := rfl

theorem SymValV2.evalInMem_binOp (args : List Val) (cm : CallerMemory)
    (op : BinOp) (l r : SymValV2) :
    (SymValV2.binOp op l r).evalInMem args cm =
      match l.evalInMem args cm with
      | none => none
      | some lv =>
        match r.evalInMem args cm with
        | none => none
        | some rv => valBinOp? op lv rv := rfl

theorem SymValV2.evalInMem_intCast (args : List Val) (cm : CallerMemory)
    (castTy : MirTy) (x : SymValV2) :
    (SymValV2.intCast castTy x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valIntCast? castTy v
      | none => none := rfl

theorem SymValV2.evalInMem_projField (args : List Val) (cm : CallerMemory)
    (idx : Nat) (x : SymValV2) :
    (SymValV2.projField idx x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valProjField? idx v
      | none => none := rfl

theorem SymValV2.evalInMem_projIndex (args : List Val) (cm : CallerMemory)
    (len idx : Nat) (x : SymValV2) :
    (SymValV2.projIndex len idx x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valProjIndex? len idx v
      | none => none := rfl

theorem SymValV2.evalInMem_intToBytes (args : List Val) (cm : CallerMemory)
    (endian : TargetEndian) (w : IntWidth) (s : Bool) (x : SymValV2) :
    (SymValV2.intToBytes endian w s x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valIntToBytes? endian w s v
      | none => none := rfl

theorem SymValV2.evalInMem_intFromBytes (args : List Val) (cm : CallerMemory)
    (endian : TargetEndian) (w : IntWidth) (s : Bool) (x : SymValV2) :
    (SymValV2.intFromBytes endian w s x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valIntFromBytes? endian w s v
      | none => none := rfl

theorem SymValV2.evalInMem_ptrAdd (args : List Val) (cm : CallerMemory)
    (m : SymMemV2) (elemTy : MirTy) (p c : SymValV2) :
    (SymValV2.ptrAdd m elemTy p c).evalInMem args cm =
      match m.eval args cm with
      | none => none
      | some ms =>
        match p.evalInMem args cm with
        | none => none
        | some pv =>
          match c.evalInMem args cm with
          | none => none
          | some cv => valPtrAddMem? ms elemTy pv cv := rfl

theorem SymValV2.evalInMem_ptrToPtr (args : List Val) (cm : CallerMemory)
    (srcTy castTy : MirTy) (x : SymValV2) :
    (SymValV2.ptrToPtr srcTy castTy x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valPtrToPtr? srcTy castTy v
      | none => none := rfl

theorem SymValV2.evalInMem_sliceLen (args : List Val) (cm : CallerMemory)
    (x : SymValV2) :
    (SymValV2.sliceLen x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valSliceLen? v
      | none => none := rfl

theorem SymValV2.evalInMem_sliceConstElemPtr (args : List Val)
    (cm : CallerMemory) (m : SymMemV2) (elemTy : MirTy) (s : SymValV2)
    (off minLen : Nat) (fromEnd : Bool) :
    (SymValV2.sliceConstElemPtr m elemTy s off minLen fromEnd).evalInMem
        args cm =
      match m.eval args cm with
      | none => none
      | some ms =>
        match s.evalInMem args cm with
        | none => none
        | some sv => valSliceConstElemPtr? ms elemTy sv off minLen fromEnd := rfl

theorem SymValV2.evalInMem_sliceDynElemPtr (args : List Val)
    (cm : CallerMemory) (m : SymMemV2) (elemTy : MirTy) (s idx : SymValV2) :
    (SymValV2.sliceDynElemPtr m elemTy s idx).evalInMem args cm =
      match m.eval args cm with
      | none => none
      | some ms =>
        match s.evalInMem args cm with
        | none => none
        | some sv =>
          match idx.evalInMem args cm with
          | none => none
          | some iv => valSliceDynElemPtr? ms elemTy sv iv := rfl

theorem SymValV2.evalInMem_discriminant (args : List Val) (cm : CallerMemory)
    (srcTy dstTy : MirTy) (x : SymValV2) :
    (SymValV2.discriminant srcTy dstTy x).evalInMem args cm =
      match x.evalInMem args cm with
      | some v => valDiscriminant? srcTy dstTy v
      | none => none := rfl

theorem immediateOrPartial_of_concretize {args : List Val} {base : MemoryState}
    {sl : SymSlotV2} {c : LocalSlot}
    (hImm : isImmediateSlot sl = true)
    (hC : SymSlotV2.concretizeFrom args base sl = some c) :
    (∃ optV, c = .immediate optV) ∨ (∃ fs, c = .partialTuple fs) := by
  cases sl with
  | dead => cases hImm
  | uninit ty =>
    cases hC
    cases ty with
    | enum ety =>
      dsimp only [liveUninitSlot]
      cases isZstEnumTy ety with
      | true => exact .inl ⟨some (.enumVal ety 0), rfl⟩
      | false => exact .inl ⟨none, rfl⟩
    | unit => exact .inl ⟨some .unit, rfl⟩
    | bool | int _ _ | char | ordering | never | tuple _ | ref _ _
    | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
    | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
    | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => exact .inl ⟨none, rfl⟩
  | val sv =>
    dsimp only [SymSlotV2.concretizeFrom] at hC
    cases hE : sv.evalFrom args base with
    | none => rw [hE] at hC; cases hC
    | some _ => rw [hE] at hC; cases hC; exact .inl ⟨some _, rfl⟩
  | partialTuple fs =>
    dsimp only [SymSlotV2.concretizeFrom] at hC
    cases hF : concretizeOptSymValsV2From args base fs with
    | none => rw [hF] at hC; cases hC
    | some cfs => rw [hF] at hC; cases hC; exact .inr ⟨cfs, rfl⟩

theorem deallocateLocal_of_concretize {args : List Val} {base : MemoryState}
    {m : MemoryState} {sl : SymSlotV2} {c : LocalSlot}
    (h : SymSlotV2.concretizeFrom args base sl = some c) :
    deallocateLocal m c = .ok m := by
  cases sl with
  | dead => cases h; rfl
  | uninit ty =>
    cases h
    cases ty with
    | enum ety =>
      dsimp only [liveUninitSlot]
      cases isZstEnumTy ety <;> rfl
    | bool | int _ _ | char | ordering | unit | never | tuple _ | ref _ _
    | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
    | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
    | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => rfl
  | val sv =>
    dsimp only [SymSlotV2.concretizeFrom] at h
    cases hE : sv.evalFrom args base with
    | none => rw [hE] at h; cases h
    | some _ => rw [hE] at h; cases h; rfl
  | partialTuple fs =>
    dsimp only [SymSlotV2.concretizeFrom] at h
    cases hF : concretizeOptSymValsV2From args base fs with
    | none => rw [hF] at h; cases h
    | some _ => rw [hF] at h; cases h; rfl

theorem evalSymValsV2From_length {args : List Val} {base : MemoryState} :
    ∀ {svs : List SymValV2} {vs : List Val},
      evalSymValsV2From args base svs = some vs → vs.length = svs.length
  | [], vs, h => by cases h; rfl
  | sv :: rest, vs, h => by
    change (match sv.evalFrom args base with
      | none => none
      | some vh =>
        match evalSymValsV2From args base rest with
        | none => none
        | some vt => some (vh :: vt)) = some vs at h
    cases h1 : sv.evalFrom args base with
    | none => rw [h1] at h; cases h
    | some vh =>
      rw [h1] at h
      cases h2 : evalSymValsV2From args base rest with
      | none => rw [h2] at h; cases h
      | some vt =>
        rw [h2] at h; cases h
        exact congrArg Nat.succ (evalSymValsV2From_length h2)

theorem evalSymValsV2From_getElem? {args : List Val} {base : MemoryState} :
    ∀ {svs : List SymValV2} {vs : List Val} {i : Nat} {sv : SymValV2},
      evalSymValsV2From args base svs = some vs →
      symGetElem? svs i = some sv →
      ∃ v, sv.evalFrom args base = some v ∧
        Trusted.MirSemantics.getElem? vs i = some v
  | [], _, _, _, _, hGet => by cases hGet
  | x :: xs, vs, 0, sv, hEv, hGet => by
    cases hGet
    change (match x.evalFrom args base with
      | none => none
      | some vh =>
        match evalSymValsV2From args base xs with
        | none => none
        | some vt => some (vh :: vt)) = some vs at hEv
    cases h1 : x.evalFrom args base with
    | none => rw [h1] at hEv; cases hEv
    | some vh =>
      rw [h1] at hEv
      cases h2 : evalSymValsV2From args base xs with
      | none => rw [h2] at hEv; cases hEv
      | some _ => rw [h2] at hEv; cases hEv; exact ⟨vh, rfl, rfl⟩
  | x :: xs, vs, i + 1, sv, hEv, hGet => by
    change (match x.evalFrom args base with
      | none => none
      | some vh =>
        match evalSymValsV2From args base xs with
        | none => none
        | some vt => some (vh :: vt)) = some vs at hEv
    cases h1 : x.evalFrom args base with
    | none => rw [h1] at hEv; cases hEv
    | some _ =>
      rw [h1] at hEv
      cases h2 : evalSymValsV2From args base xs with
      | none => rw [h2] at hEv; cases hEv
      | some vt =>
        rw [h2] at hEv; cases hEv
        exact @evalSymValsV2From_getElem? args base xs vt i sv h2 hGet

theorem concretizeOptSymValsV2From_map_some {args : List Val} {base : MemoryState} :
    ∀ {svs : List SymValV2} {vs : List Val},
      evalSymValsV2From args base svs = some vs →
      concretizeOptSymValsV2From args base (svs.map some) = some (vs.map some)
  | [], vs, h => by cases h; rfl
  | sv :: rest, vs, h => by
    change (match sv.evalFrom args base with
      | none => none
      | some vh =>
        match evalSymValsV2From args base rest with
        | none => none
        | some vt => some (vh :: vt)) = some vs at h
    cases h1 : sv.evalFrom args base with
    | none => rw [h1] at h; cases h
    | some vh =>
      rw [h1] at h
      cases h2 : evalSymValsV2From args base rest with
      | none => rw [h2] at h; cases h
      | some vt =>
        rw [h2] at h; cases h
        change (match sv.evalFrom args base with
          | none => none
          | some v =>
            match concretizeOptSymValsV2From args base (rest.map some) with
            | none => none
            | some r => some (some v :: r)) = some (some vh :: vt.map some)
        rw [h1, concretizeOptSymValsV2From_map_some h2]

private theorem list_drop_eq_cons {α : Type} :
    ∀ {xs : List α} {k : Nat} {x : α},
      Trusted.MirSemantics.getElem? xs k = some x →
      xs.drop k = x :: xs.drop (k + 1)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: ys, k + 1, _, h => list_drop_eq_cons (xs := ys) (k := k) h

private theorem list_drop_eq_nil_of_length {α : Type} :
    ∀ (xs : List α), xs.drop xs.length = []
  | [] => rfl
  | _ :: ys => list_drop_eq_nil_of_length ys

private theorem getElem?_some_of_lt {α : Type} :
    ∀ {xs : List α} {k : Nat},
      k < xs.length → ∃ x, Trusted.MirSemantics.getElem? xs k = some x
  | [], k, h => False.elim (Nat.not_lt_zero k h)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: ys, k + 1, h => @getElem?_some_of_lt α ys k (Nat.lt_of_succ_lt_succ h)

theorem concretizeOptSymValsV2From_mkProjFieldSlots {args : List Val}
    {base : MemoryState} {sv : SymValV2} {vs : List Val}
    (hEv : sv.evalFrom args base = some (.tuple vs)) :
    ∀ (start n : Nat),
      start + n = vs.length →
      concretizeOptSymValsV2From args base (mkProjFieldSlots sv start n) =
        some ((vs.drop start).map some)
  | start, 0, hLen => by
    rw [Nat.add_zero] at hLen
    subst hLen
    rw [list_drop_eq_nil_of_length]
    rfl
  | start, n + 1, hLen => by
    have hLt : start < vs.length := by
      rw [← hLen]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self start)
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) start)
    let ⟨x, hGet⟩ := getElem?_some_of_lt hLt
    have hNext : (start + 1) + n = vs.length := by
      rw [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]; exact hLen
    have ih := concretizeOptSymValsV2From_mkProjFieldSlots hEv (start + 1) n hNext
    have hPf : (SymValV2.projField start sv).evalFrom args base = some x := by
      change (match sv.evalFrom args base with
        | some v => valProjField? start v
        | none => none) = some x
      rw [hEv]; exact hGet
    rw [list_drop_eq_cons hGet]
    change (match (SymValV2.projField start sv).evalFrom args base with
      | none => none
      | some v =>
        match concretizeOptSymValsV2From args base (mkProjFieldSlots sv (start + 1) n) with
        | none => none
        | some rest => some (some v :: rest)) =
      some (some x :: (vs.drop (start + 1)).map some)
    rw [hPf, ih]

theorem concretizeOptSymValsV2From_getElem? {args : List Val} {base : MemoryState} :
    ∀ {fs : List (Option SymValV2)} {cfs : List (Option Val)} {i : Nat}
      {sv : SymValV2},
      concretizeOptSymValsV2From args base fs = some cfs →
      symGetElem? fs i = some (some sv) →
      ∃ v, sv.evalFrom args base = some v ∧
        Trusted.MirSemantics.getElem? cfs i = some (some v)
  | [], _, _, _, _, hGet => by cases hGet
  | _ :: rest, cfs, 0, sv, hConc, hGet => by
    cases hGet
    change (match sv.evalFrom args base with
      | none => none
      | some v =>
        match concretizeOptSymValsV2From args base rest with
        | none => none
        | some r => some (some v :: r)) = some cfs at hConc
    cases h1 : sv.evalFrom args base with
    | none => rw [h1] at hConc; cases hConc
    | some v =>
      rw [h1] at hConc
      cases h2 : concretizeOptSymValsV2From args base rest with
      | none => rw [h2] at hConc; cases hConc
      | some _ => rw [h2] at hConc; cases hConc; exact ⟨v, rfl, rfl⟩
  | o :: rest, cfs, i + 1, sv, hConc, hGet => by
    cases o with
    | none =>
      change (match concretizeOptSymValsV2From args base rest with
        | none => none
        | some r => some (none :: r)) = some cfs at hConc
      cases h2 : concretizeOptSymValsV2From args base rest with
      | none => rw [h2] at hConc; cases hConc
      | some r =>
        rw [h2] at hConc; cases hConc
        exact @concretizeOptSymValsV2From_getElem? args base rest r i sv h2 hGet
    | some sv0 =>
      change (match sv0.evalFrom args base with
        | none => none
        | some v =>
          match concretizeOptSymValsV2From args base rest with
          | none => none
          | some r => some (some v :: r)) = some cfs at hConc
      cases h1 : sv0.evalFrom args base with
      | none => rw [h1] at hConc; cases hConc
      | some _ =>
        rw [h1] at hConc
        cases h2 : concretizeOptSymValsV2From args base rest with
        | none => rw [h2] at hConc; cases hConc
        | some r =>
          rw [h2] at hConc; cases hConc
          exact @concretizeOptSymValsV2From_getElem? args base rest r i sv h2 hGet

theorem concretizeOptSymValsV2From_setElem? {args : List Val} {base : MemoryState} :
    ∀ {fs fs' : List (Option SymValV2)} {cfs : List (Option Val)} {i : Nat}
      {o : Option SymValV2} {co : Option Val},
      concretizeOptSymValsV2From args base fs = some cfs →
      symSetElem? fs i o = some fs' →
      (match o with
        | none => co = none
        | some sv => ∃ v, sv.evalFrom args base = some v ∧ co = some v) →
      ∃ cfs', Trusted.MirSemantics.setElem? cfs i co = some cfs' ∧
        concretizeOptSymValsV2From args base fs' = some cfs'
  | [], _, _, _, _, _, _, hSet, _ => by cases hSet
  | x :: xs, fs', cfs, 0, o, co, hConc, hSet, hO => by
    cases hSet
    have hTail : ∃ cx r, cfs = cx :: r ∧
        concretizeOptSymValsV2From args base xs = some r := by
      cases x with
      | none =>
        change (match concretizeOptSymValsV2From args base xs with
          | none => none
          | some r => some (none :: r)) = some cfs at hConc
        cases hR : concretizeOptSymValsV2From args base xs with
        | none => rw [hR] at hConc; cases hConc
        | some r => rw [hR] at hConc; cases hConc; exact ⟨none, r, rfl, rfl⟩
      | some svx =>
        change (match svx.evalFrom args base with
          | none => none
          | some vx =>
            match concretizeOptSymValsV2From args base xs with
            | none => none
            | some r => some (some vx :: r)) = some cfs at hConc
        cases hX : svx.evalFrom args base with
        | none => rw [hX] at hConc; cases hConc
        | some vx =>
          rw [hX] at hConc
          cases hR : concretizeOptSymValsV2From args base xs with
          | none => rw [hR] at hConc; cases hConc
          | some r => rw [hR] at hConc; cases hConc; exact ⟨some vx, r, rfl, rfl⟩
    let ⟨cx, r, hCfsEq, hR⟩ := hTail
    subst hCfsEq
    refine ⟨co :: r, rfl, ?_⟩
    cases o with
    | none =>
      subst hO
      change (match concretizeOptSymValsV2From args base xs with
        | none => none
        | some r0 => some (none :: r0)) = some (none :: r)
      rw [hR]
    | some svo =>
      let ⟨v, hEv, hCoEq⟩ := hO
      subst hCoEq
      change (match svo.evalFrom args base with
        | none => none
        | some v0 =>
          match concretizeOptSymValsV2From args base xs with
          | none => none
          | some r0 => some (some v0 :: r0)) = some (some v :: r)
      rw [hEv, hR]
  | x :: xs, fs', cfs, i + 1, o, co, hConc, hSet, hO => by
    unfold symSetElem? at hSet
    cases hS : symSetElem? xs i o with
    | none => rw [hS] at hSet; cases hSet
    | some xs' =>
      rw [hS] at hSet; cases hSet
      cases x with
      | none =>
        change (match concretizeOptSymValsV2From args base xs with
          | none => none
          | some r => some (none :: r)) = some cfs at hConc
        cases hR : concretizeOptSymValsV2From args base xs with
        | none => rw [hR] at hConc; cases hConc
        | some r =>
          rw [hR] at hConc; cases hConc
          let ⟨r', hSetR, hConcR⟩ :=
            concretizeOptSymValsV2From_setElem? hR hS hO
          refine ⟨none :: r', ?_, ?_⟩
          · dsimp only [Trusted.MirSemantics.setElem?]; rw [hSetR]
          · change (match concretizeOptSymValsV2From args base xs' with
              | none => none
              | some r0 => some (none :: r0)) = some (none :: r')
            rw [hConcR]
      | some svx =>
        change (match svx.evalFrom args base with
          | none => none
          | some vx =>
            match concretizeOptSymValsV2From args base xs with
            | none => none
            | some r => some (some vx :: r)) = some cfs at hConc
        cases hX : svx.evalFrom args base with
        | none => rw [hX] at hConc; cases hConc
        | some vx =>
          rw [hX] at hConc
          cases hR : concretizeOptSymValsV2From args base xs with
          | none => rw [hR] at hConc; cases hConc
          | some r =>
            rw [hR] at hConc; cases hConc
            let ⟨r', hSetR, hConcR⟩ :=
              concretizeOptSymValsV2From_setElem? hR hS hO
            refine ⟨some vx :: r', ?_, ?_⟩
            · dsimp only [Trusted.MirSemantics.setElem?]; rw [hSetR]
            · change (match svx.evalFrom args base with
                | none => none
                | some v0 =>
                  match concretizeOptSymValsV2From args base xs' with
                  | none => none
                  | some r0 => some (some v0 :: r0)) = some (some vx :: r')
              rw [hX, hConcR]

theorem concretizeOptSymValsV2From_all_isNone {args : List Val} {base : MemoryState} :
    ∀ {fs : List (Option SymValV2)} {cfs : List (Option Val)},
      concretizeOptSymValsV2From args base fs = some cfs →
      cfs.all Option.isNone = fs.all Option.isNone
  | [], cfs, h => by cases h; rfl
  | none :: rest, cfs, h => by
    change (match concretizeOptSymValsV2From args base rest with
      | none => none
      | some r => some (none :: r)) = some cfs at h
    cases hR : concretizeOptSymValsV2From args base rest with
    | none => rw [hR] at h; cases h
    | some r =>
      rw [hR] at h; cases h
      exact @concretizeOptSymValsV2From_all_isNone args base rest r hR
  | some sv :: rest, cfs, h => by
    change (match sv.evalFrom args base with
      | none => none
      | some v =>
        match concretizeOptSymValsV2From args base rest with
        | none => none
        | some r => some (some v :: r)) = some cfs at h
    cases hX : sv.evalFrom args base with
    | none => rw [hX] at h; cases h
    | some _ =>
      rw [hX] at h
      cases hR : concretizeOptSymValsV2From args base rest with
      | none => rw [hR] at h; cases h
      | some _ => rw [hR] at h; cases h; rfl

theorem movedFieldSym?_concretize (args : List Val) (base : MemoryState)
    (elemTy : MirTy) :
    match movedFieldSym? elemTy with
    | none =>
      (match liveUninitSlot elemTy with
        | .immediate v => v
        | .dead => none
        | .indirect _ => none
        | .partialTuple _ => none
        | .movedEnumDiscr _ => none) = none
    | some sv =>
      ∃ v, sv.evalFrom args base = some v ∧
        (match liveUninitSlot elemTy with
          | .immediate v => v
          | .dead => none
          | .indirect _ => none
          | .partialTuple _ => none
          | .movedEnumDiscr _ => none) = some v := by
  unfold movedFieldSym?
  cases liveUninitSlot elemTy with
  | immediate optV =>
    cases optV with
    | none => rfl
    | some v => exact ⟨v, rfl, rfl⟩
  | dead => rfl
  | indirect _ => rfl
  | partialTuple _ => rfl
  | movedEnumDiscr _ => rfl

/-! ## 3. Type & Aggregate Projection Soundness -/

theorem checkValV2List_length :
    ∀ {vs : List Val} {ts : List MirTy},
      checkValV2List vs ts = true → vs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: vr, _ :: tr, h =>
    congrArg Nat.succ (checkValV2List_length (symBoolAndRight h))

theorem checkValV2_tuple_inv {v : Val} {ts : List MirTy}
    (h : checkValV2 v (.tuple ts) = true) :
    ∃ vs, v = .tuple vs ∧ vs.length = ts.length := by
  cases v with
  | tuple vs => exact ⟨vs, rfl, checkValV2List_length h⟩
  | optionVal o => cases o <;> cases h
  | boxPtr _ o => cases o <;> cases h
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | range _ _ | vec _ _ _
  | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases h

theorem resolveIndexProjsV2_static {bodyLocals : List MirTy}
    {ls : List LocalSlot} {m : MemoryState} :
    ∀ {projs : List ProjectionElem},
      projs.all isStaticFieldOrIndexProj = true →
      resolveIndexProjsV2 bodyLocals ls m projs = .ok projs
  | [], _ => rfl
  | p :: rest, h => by
    have hHead := symBoolAndLeft h
    have hTail := symBoolAndRight h
    cases p with
    | field _ _ =>
      dsimp only [resolveIndexProjsV2]
      rw [resolveIndexProjsV2_static hTail]; rfl
    | constantIndex _ _ _ =>
      dsimp only [resolveIndexProjsV2]
      rw [resolveIndexProjsV2_static hTail]; rfl
    | deref | subslice _ _ _ | downcast _ | index _ | unsupported => cases hHead

private theorem isNotAggSymVal_projField (idx : Nat) (sv : SymValV2) :
    (∀ svs, SymValV2.projField idx sv ≠ .tuple svs) ∧
    (∀ st svs, SymValV2.projField idx sv ≠ .structVal st svs) ∧
    (∀ svs, SymValV2.projField idx sv ≠ .array svs) :=
  And.intro (fun _ h => nomatch h)
    (And.intro (fun _ _ h => nomatch h) (fun _ h => nomatch h))

private theorem isNotAggSymVal_projIndex (len idx : Nat) (sv : SymValV2) :
    (∀ svs, SymValV2.projIndex len idx sv ≠ .tuple svs) ∧
    (∀ st svs, SymValV2.projIndex len idx sv ≠ .structVal st svs) ∧
    (∀ svs, SymValV2.projIndex len idx sv ≠ .array svs) :=
  And.intro (fun _ h => nomatch h)
    (And.intro (fun _ _ h => nomatch h) (fun _ h => nomatch h))

private theorem mkProjField_nonAgg {idx : Nat} {sv : SymValV2}
    (hNT : ∀ svs, sv ≠ .tuple svs)
    (hNS : ∀ st svs, sv ≠ .structVal st svs) :
    mkProjField idx sv = some (.projField idx sv) := by
  cases sv with
  | tuple svs => exact False.elim (hNT svs rfl)
  | structVal st svs => exact False.elim (hNS st svs rfl)
  | arg _ | conc _ | boolNot _ | unOp _ _ | binOp _ _ _ | intCast _ _
  | projField _ _ | projIndex _ _ _
  | intToBytes _ _ _ _ | intFromBytes _ _ _ _
  | array _ | ptrAdd _ _ _ _ | load _ _ _ | ptrToPtr _ _ _ | sliceLen _
  | sliceConstElemPtr _ _ _ _ _ _ | sliceDynElemPtr _ _ _ _
  | discriminant _ _ _ => rfl

private theorem mkProjIndex_nonArray {len idx : Nat} {sv : SymValV2}
    (hNA : ∀ svs, sv ≠ .array svs) :
    mkProjIndex len idx sv = some (.projIndex len idx sv) := by
  cases sv with
  | array svs => exact False.elim (hNA svs rfl)
  | arg _ | conc _ | boolNot _ | unOp _ _ | binOp _ _ _ | intCast _ _
  | projField _ _ | projIndex _ _ _
  | intToBytes _ _ _ _ | intFromBytes _ _ _ _
  | tuple _ | structVal _ _ | ptrAdd _ _ _ _ | load _ _ _ | ptrToPtr _ _ _
  | sliceLen _ | sliceConstElemPtr _ _ _ _ _ _ | sliceDynElemPtr _ _ _ _
  | discriminant _ _ _ => rfl

private theorem symProjectValV2_eval_nonAgg (args : List Val) (base : MemoryState) :
    ∀ {ty leafTy : MirTy} {sv leafSv : SymValV2} {leafV : Val}
      {projs : List ProjectionElem},
      (∀ svs, sv ≠ .tuple svs) →
      (∀ st svs, sv ≠ .structVal st svs) →
      (∀ svs, sv ≠ .array svs) →
      symProjectValV2 ty sv projs = some (leafTy, leafSv) →
      leafSv.evalFrom args base = some leafV →
      ∃ v, sv.evalFrom args base = some v
  | _, _, _, _, leafV, [], _, _, _, hP, hEv => by
    cases hP; exact ⟨leafV, hEv⟩
  | ty, leafTy, sv, leafSv, leafV, proj :: rest, hNT, hNS, hNA, hP, hEv => by
    cases proj with
    | field idx fTy =>
      dsimp only [symProjectValV2] at hP
      cases hFs : asTupleOrStructFields? ty with
      | none => rw [hFs] at hP; cases hP
      | some fs =>
        rw [hFs] at hP
        dsimp only at hP
        cases hG : symGetElem? fs idx with
        | none => rw [hG] at hP; cases hP
        | some elemTy =>
          rw [hG] at hP
          dsimp only at hP
          cases hEq : symMirTyEq elemTy fTy with
          | false => rw [hEq] at hP; cases hP
          | true =>
            rw [hEq, ite_bool_true rfl, mkProjField_nonAgg hNT hNS] at hP
            dsimp only at hP
            let ⟨nt, ns, na⟩ := isNotAggSymVal_projField idx sv
            let ⟨w, hW⟩ :=
              symProjectValV2_eval_nonAgg args base nt ns na hP hEv
            change (match sv.evalFrom args base with
              | some v => valProjField? idx v
              | none => none) = some w at hW
            cases hS : sv.evalFrom args base with
            | none => rw [hS] at hW; cases hW
            | some v => exact ⟨v, rfl⟩
    | constantIndex off minLen fromEnd =>
      dsimp only [symProjectValV2] at hP
      cases hArr : asArrayTy? ty with
      | none => rw [hArr] at hP; cases hP
      | some r =>
        let (elemTy, len) := r
        rw [hArr] at hP
        dsimp only at hP
        cases hOff : constantIndexOffset len off minLen fromEnd with
        | error _ => rw [hOff] at hP; cases hP
        | ok idx =>
          rw [hOff] at hP
          dsimp only at hP
          rw [mkProjIndex_nonArray hNA] at hP
          dsimp only at hP
          let ⟨nt, ns, na⟩ := isNotAggSymVal_projIndex len idx sv
          let ⟨w, hW⟩ := symProjectValV2_eval_nonAgg args base nt ns na hP hEv
          change (match sv.evalFrom args base with
            | some v => valProjIndex? len idx v
            | none => none) = some w at hW
          cases hS : sv.evalFrom args base with
          | none => rw [hS] at hW; cases hW
          | some v => exact ⟨v, rfl⟩
    | deref | subslice _ _ _ | downcast _ | index _ | unsupported => cases hP

theorem valProjField?_inv {idx : Nat} {v elemV : Val}
    (h : valProjField? idx v = some elemV) :
    ∃ vs, v = .tuple vs ∧ Trusted.MirSemantics.getElem? vs idx = some elemV := by
  cases v with
  | tuple vs => exact ⟨vs, rfl, h⟩
  | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
  | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _ | ordering _
  | unit | enumVal _ _ | array _ | adtVal _ _ | dynPtr _ _ | dynMeta _
  | bytes _ => cases h

theorem valProjIndex?_inv {len idx : Nat} {v elemV : Val}
    (h : valProjIndex? len idx v = some elemV) :
    ∃ vs, v = .array vs ∧ Nat.beq vs.length len = true ∧
      Trusted.MirSemantics.getElem? vs idx = some elemV := by
  cases v with
  | array vs =>
    dsimp only [valProjIndex?] at h
    cases hLen : Nat.beq vs.length len with
    | false => rw [hLen] at h; cases h
    | true => rw [hLen] at h; exact ⟨vs, rfl, hLen, h⟩
  | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
  | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _ | ordering _
  | unit | enumVal _ _ | tuple _ | adtVal _ _ | dynPtr _ _ | dynMeta _
  | bytes _ => cases h

theorem projectOneElemV2_field_ok {ty elemTy fTy : MirTy}
    {fs : List MirTy} {idx : Nat} {vs : List Val} {elemV : Val}
    (hFs : asTupleOrStructFields? ty = some fs)
    (hTy : Trusted.MirSemantics.getElem? fs idx = some elemTy)
    (hVal : Trusted.MirSemantics.getElem? vs idx = some elemV)
    (hEq : MirTy.beq elemTy fTy = true) :
    projectOneElemV2 ty (.tuple vs) (.field idx fTy) = .ok (elemTy, elemV) := by
  cases ty with
  | tuple _ =>
    cases hFs
    dsimp only [projectOneElemV2]
    rw [hTy, hVal]
    dsimp only
    rw [ite_bool_false (by rw [hEq]; rfl)]
  | struct_ _ _ =>
    cases hFs
    dsimp only [projectOneElemV2]
    rw [hTy, hVal]
    dsimp only
    rw [ite_bool_false (by rw [hEq]; rfl)]
  | recAdt id defn =>
    dsimp only [asTupleOrStructFields?] at hFs
    dsimp only [projectOneElemV2]
    cases hUnf : unfoldRecV2 id defn with
    | struct_ _ _ =>
      rw [hUnf] at hFs
      cases hFs
      dsimp only
      rw [hTy, hVal]
      dsimp only
      rw [ite_bool_false (by rw [hEq]; rfl)]
    | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
    | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _
    | rangeTo _ | rangeFrom _ | range _ | option _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
    | adtEnum _ _ | unsupported => rw [hUnf] at hFs; cases hFs
  | bool | int _ _ | unit | never | char | ordering | enum _ | ref _ _
  | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
  | rangeFrom _ | range _ | option _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
  | unsupported => cases hFs

theorem symProjectValV2_sound (args : List Val) (base : MemoryState) :
    ∀ {ty leafTy : MirTy} {sv leafSv : SymValV2} {v leafV : Val}
      {projs : List ProjectionElem},
      sv.evalFrom args base = some v →
      symProjectValV2 ty sv projs = some (leafTy, leafSv) →
      leafSv.evalFrom args base = some leafV →
      projs.all isStaticFieldOrIndexProj = true ∧
      projectValFieldV2 ty v projs = .ok (leafTy, leafV)
  | _, _, _, _, v, leafV, [], hEv0, hP, hEvL => by
    cases hP
    rw [hEv0] at hEvL; cases hEvL
    exact ⟨rfl, rfl⟩
  | ty, leafTy, sv, leafSv, v, leafV, proj :: rest, hEv0, hP, hEvL => by
    cases proj with
    | field idx fTy =>
      dsimp only [symProjectValV2] at hP
      cases hFs : asTupleOrStructFields? ty with
      | none => rw [hFs] at hP; cases hP
      | some fs =>
        rw [hFs] at hP
        dsimp only at hP
        cases hG : symGetElem? fs idx with
        | none => rw [hG] at hP; cases hP
        | some elemTy =>
          rw [hG] at hP
          dsimp only at hP
          cases hEq : symMirTyEq elemTy fTy with
          | false => rw [hEq] at hP; cases hP
          | true =>
            rw [hEq, ite_bool_true rfl] at hP
            cases hMk : mkProjField idx sv with
            | none => rw [hMk] at hP; cases hP
            | some elemSv =>
              rw [hMk] at hP
              dsimp only at hP
              have hStep : ∃ elemV, elemSv.evalFrom args base = some elemV ∧
                  projectOneElemV2 ty v (.field idx fTy) =
                    .ok (elemTy, elemV) := by
                cases hSv : sv with
                | tuple svs =>
                  rw [hSv] at hMk hEv0
                  dsimp only [mkProjField] at hMk
                  rw [SymValV2.evalFrom_tuple] at hEv0
                  cases hEvs : evalSymValsV2From args base svs with
                  | none => rw [hEvs] at hEv0; cases hEv0
                  | some vs =>
                    rw [hEvs] at hEv0; cases hEv0
                    let ⟨elemV, hEvElem, hGetV⟩ :=
                      evalSymValsV2From_getElem? hEvs hMk
                    rw [symGetElem?_eq] at hG
                    exact ⟨elemV, hEvElem,
                      projectOneElemV2_field_ok hFs hG hGetV
                        (symMirTyEq_mirTyBeq hEq)⟩
                | structVal st svs =>
                  rw [hSv] at hMk hEv0
                  dsimp only [mkProjField] at hMk
                  rw [SymValV2.evalFrom_structVal] at hEv0
                  cases hEvs : evalSymValsV2From args base svs with
                  | none => rw [hEvs] at hEv0; cases hEv0
                  | some vs =>
                    rw [hEvs] at hEv0; cases hEv0
                    let ⟨elemV, hEvElem, hGetV⟩ :=
                      evalSymValsV2From_getElem? hEvs hMk
                    rw [symGetElem?_eq] at hG
                    exact ⟨elemV, hEvElem,
                      projectOneElemV2_field_ok hFs hG hGetV
                        (symMirTyEq_mirTyBeq hEq)⟩
                | arg _ | conc _ | boolNot _ | unOp _ _ | binOp _ _ _
                | intCast _ _ | projField _ _ | projIndex _ _ _
                | intToBytes _ _ _ _ | intFromBytes _ _ _ _ | array _
                | ptrAdd _ _ _ _ | load _ _ _ | ptrToPtr _ _ _ | sliceLen _
                | sliceConstElemPtr _ _ _ _ _ _ | sliceDynElemPtr _ _ _ _
                | discriminant _ _ _ =>
                  rw [hSv] at hMk
                  cases hMk
                  let ⟨nt, ns, na⟩ := isNotAggSymVal_projField idx sv
                  have hP' : symProjectValV2 elemTy (.projField idx sv) rest =
                      some (leafTy, leafSv) := by
                    rw [hSv]; exact hP
                  let ⟨elemV, hEvElem⟩ :=
                    symProjectValV2_eval_nonAgg args base nt ns na hP' hEvL
                  have hPf : valProjField? idx v = some elemV := by
                    change (match sv.evalFrom args base with
                      | some w => valProjField? idx w
                      | none => none) = some elemV at hEvElem
                    rw [hEv0] at hEvElem; exact hEvElem
                  let ⟨vs, hVEq, hGetV⟩ := valProjField?_inv hPf
                  subst hVEq
                  rw [symGetElem?_eq] at hG
                  exact ⟨elemV, by rw [← hSv]; exact hEvElem,
                    projectOneElemV2_field_ok hFs hG hGetV
                      (symMirTyEq_mirTyBeq hEq)⟩
              let ⟨elemV, hEvElem, hOne⟩ := hStep
              let ⟨hAllRest, hProjRest⟩ :=
                symProjectValV2_sound args base hEvElem hP hEvL
              refine ⟨hAllRest, ?_⟩
              dsimp only [projectValFieldV2]
              rw [hOne]
              exact hProjRest
    | constantIndex off minLen fromEnd =>
      dsimp only [symProjectValV2] at hP
      cases hArr : asArrayTy? ty with
      | none => rw [hArr] at hP; cases hP
      | some _ =>
        cases ty with
        | array e0 n0 =>
          cases hArr
          dsimp only [asArrayTy?] at hP
          cases hOff : constantIndexOffset n0 off minLen fromEnd with
          | error _ => rw [hOff] at hP; cases hP
          | ok idx =>
            rw [hOff] at hP
            dsimp only at hP
            cases hMk : mkProjIndex n0 idx sv with
            | none => rw [hMk] at hP; cases hP
            | some elemSv =>
              rw [hMk] at hP
              dsimp only at hP
              have hStep : ∃ elemV, elemSv.evalFrom args base = some elemV ∧
                  projectOneElemV2 (.array e0 n0) v
                    (.constantIndex off minLen fromEnd) = .ok (e0, elemV) := by
                cases hSv : sv with
                | array svs =>
                  rw [hSv] at hMk hEv0
                  dsimp only [mkProjIndex] at hMk
                  cases hLen : Nat.beq svs.length n0 with
                  | false => rw [hLen] at hMk; cases hMk
                  | true =>
                    rw [hLen, ite_bool_true rfl] at hMk
                    rw [SymValV2.evalFrom_array] at hEv0
                    cases hEvs : evalSymValsV2From args base svs with
                    | none => rw [hEvs] at hEv0; cases hEv0
                    | some vs =>
                      rw [hEvs] at hEv0; cases hEv0
                      let ⟨elemV, hEvElem, hGetV⟩ :=
                        evalSymValsV2From_getElem? hEvs hMk
                      have hVsLen : Nat.beq vs.length n0 = true := by
                        rw [evalSymValsV2From_length hEvs]; exact hLen
                      refine ⟨elemV, hEvElem, ?_⟩
                      dsimp only [projectOneElemV2]
                      rw [ite_bool_false (by rw [hVsLen]; rfl), hOff]
                      dsimp only
                      rw [hGetV]
                | arg _ | conc _ | boolNot _ | unOp _ _ | binOp _ _ _
                | intCast _ _ | projField _ _ | projIndex _ _ _
                | intToBytes _ _ _ _ | intFromBytes _ _ _ _ | tuple _
                | structVal _ _ | ptrAdd _ _ _ _ | load _ _ _ | ptrToPtr _ _ _
                | sliceLen _ | sliceConstElemPtr _ _ _ _ _ _
                | sliceDynElemPtr _ _ _ _ | discriminant _ _ _ =>
                  rw [hSv] at hMk
                  cases hMk
                  let ⟨nt, ns, na⟩ := isNotAggSymVal_projIndex n0 idx sv
                  have hP' : symProjectValV2 e0 (.projIndex n0 idx sv) rest =
                      some (leafTy, leafSv) := by
                    rw [hSv]; exact hP
                  let ⟨elemV, hEvElem⟩ :=
                    symProjectValV2_eval_nonAgg args base nt ns na hP' hEvL
                  have hPi : valProjIndex? n0 idx v = some elemV := by
                    change (match sv.evalFrom args base with
                      | some w => valProjIndex? n0 idx w
                      | none => none) = some elemV at hEvElem
                    rw [hEv0] at hEvElem; exact hEvElem
                  let ⟨vs, hVEq, hVsLen, hGetV⟩ := valProjIndex?_inv hPi
                  subst hVEq
                  refine ⟨elemV, by rw [← hSv]; exact hEvElem, ?_⟩
                  dsimp only [projectOneElemV2]
                  rw [ite_bool_false (by rw [hVsLen]; rfl), hOff]
                  dsimp only
                  rw [hGetV]
              let ⟨elemV, hEvElem, hOne⟩ := hStep
              let ⟨hAllRest, hProjRest⟩ :=
                symProjectValV2_sound args base hEvElem hP hEvL
              refine ⟨hAllRest, ?_⟩
              dsimp only [projectValFieldV2]
              rw [hOne]
              exact hProjRest
        | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
        | ref _ _ | rawPtr _ _ | slice _ | str | vec _ | box _ | rangeTo _
        | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
        | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hArr
    | deref | subslice _ _ _ | downcast _ | index _ | unsupported => cases hP

/-! ## 4. Dereference Resolution & Memory Read Helpers -/

theorem readMemPtrV2_to_readPlaceV2_deref {bodyLocals : List MirTy}
    {ls : List LocalSlot} {memState : MemoryState} {lid : LocalId}
    {isRef : Bool} {reqMut : Mutability} {pt : MirTy}
    {pv : PtrVal} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (if isRef then MirTy.ref reqMut pt else MirTy.rawPtr reqMut pt))
    (hSlot : Trusted.MirSemantics.getElem? ls lid =
      some (.immediate (some (.ptr pv))))
    (hRead : readMemPtrV2 memState pt pv = .ok v) :
    readPlaceV2 bodyLocals ls memState false ⟨lid, [.deref]⟩ =
      .ok (pt, some v, ls, memState) := by
  have hMeta : isUnsizedTy pt = false ∧ ∃ lay, layoutOfTyV2 pt = some lay := by
    have hR := hRead
    unfold readMemPtrV2 at hR
    cases hU : isUnsizedTy pt with
    | true => rw [ite_bool_true hU] at hR; cases hR
    | false =>
      rw [ite_bool_false hU] at hR
      cases hL : layoutOfTyV2 pt with
      | none => rw [hL] at hR; cases hR
      | some lay => exact ⟨rfl, lay, rfl⟩
  let ⟨hUns, lay, hLay⟩ := hMeta
  have hEmptyFalse : (!([] : List ProjectionElem).isEmpty) = false := rfl
  cases isRef <;> (
    first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
    dsimp only [readPlaceV2]
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_false rfl, ite_bool_false hEmptyFalse, ite_bool_false hUns, hLay]
    dsimp only
    have hR := hRead
    unfold readMemPtrV2 at hR
    rw [ite_bool_false hUns, hLay] at hR
    dsimp only at hR
    cases pv with
    | mk pAid pOff pW =>
      cases pAid with
      | none =>
        dsimp only at hR; dsimp only
        cases hBad : (Nat.beq pOff.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pOff.toNat (Nat.pow 2 lay.alignLog2)) 0) with
        | true => rw [ite_bool_true hBad] at hR; cases hR
        | false =>
          rw [ite_bool_false hBad] at hR
          cases hDec : decodeValV2 profileV2TargetEndian pt [] with
          | error _ => rw [hDec] at hR; cases hR
          | ok optVal =>
            rw [hDec] at hR
            cases optVal with
            | none => cases hR
            | some rv => cases hR; rfl
      | some aid =>
        dsimp only at hR; dsimp only
        cases hLd : loadIndirectV2 memState pt ⟨aid, pOff.toNat⟩ with
        | error _ => rw [hLd] at hR; cases hR
        | ok optVal =>
          rw [hLd] at hR
          cases optVal with
          | none => cases hR
          | some rv =>
            dsimp only at hR; dsimp only
            cases pt with
            | ref rm rp =>
              rw [ite_bool_true (show isRefTy (.ref rm rp) = true from rfl)] at hR
              cases hRef : refsValidInMem memState (.ref rm rp) rv with
              | false =>
                rw [hRef, Bool.not_false, ite_bool_true rfl] at hR; cases hR
              | true =>
                rw [hRef, Bool.not_true, ite_bool_false rfl] at hR
                cases hR
                dsimp only
                rw [hRef, Bool.not_true, ite_bool_false rfl]
            | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
            | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
            | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
            | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
              rw [ite_bool_false (show isRefTy _ = false from rfl)] at hR
              cases hR
              rfl)

theorem readMemPtrV2_of_nonRef_slice {memState : MemoryState}
    {elemTy : MirTy} {aid off : Nat} {v : Val}
    (hUns : isUnsizedTy elemTy = false)
    (hNotRef : isRefTy elemTy = false)
    (hLay : (layoutOfTyV2 elemTy).isSome = true)
    (hLt64 : Nat.blt off (Nat.pow 2 64) = true)
    (hRead : readMemPtrV2 memState elemTy ⟨some aid, UInt64.ofNat off, .isize⟩ = .ok v) :
    loadIndirectV2 memState elemTy ⟨aid, off⟩ = .ok (some v) := by
  unfold readMemPtrV2 at hRead
  rw [hUns, ite_bool_false rfl] at hRead
  cases hL : layoutOfTyV2 elemTy with
  | none => rw [hL] at hLay; cases hLay
  | some lay =>
    rw [hL] at hRead
    dsimp only at hRead
    rw [symU64_ofNat_toNat_of_blt hLt64] at hRead
    cases hLd : loadIndirectV2 memState elemTy ⟨aid, off⟩ with
    | error _ => rw [hLd] at hRead; cases hRead
    | ok optV =>
      rw [hLd] at hRead
      cases optV with
      | none => cases hRead
      | some w =>
        dsimp only at hRead
        rw [ite_bool_false hNotRef] at hRead
        cases hRead; rfl

private theorem symResolveDerefPlaceV2_ptrOrRef_aux {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState} {slots : BinTree SymSlotV2}
    {ls : List LocalSlot} {m : SymMemV2} {memState : MemoryState}
    {lid : LocalId} {rest : List ProjectionElem} {baseTy : MirTy}
    {isRef : Bool} {baseMut : Mutability} {pt : MirTy} {ptrSym ptrSv : SymValV2}
    {elemTy : MirTy} {isSliceElem : Bool} {obs : List SymObligationV2}
    (hMem : m.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some baseTy)
    (hSl : binTreeGet? slots lid = some (.val ptrSym))
    (hBase : baseTy =
      if isRef then MirTy.ref baseMut pt else MirTy.rawPtr baseMut pt)
    (hRes :
      (match rest with
       | [] =>
         if !isUnsizedTy pt && (layoutOfTyV2 pt).isSome then
           some (ptrSym, pt, false, [])
         else none
       | elemProj :: tail =>
         match tail with
         | _ :: _ => none
         | [] =>
           match asSliceTy? pt with
           | none => none
           | some sliceElem =>
             if isUnsizedTy sliceElem || isRefTy sliceElem ||
                 (layoutOfTyV2 sliceElem).isNone then
               none
             else
               match elemProj with
               | .constantIndex off minLen fromEnd =>
                 let elemPtr :=
                   SymValV2.sliceConstElemPtr m sliceElem ptrSym off minLen
                     fromEnd
                 some (elemPtr, sliceElem, true,
                   [.sliceConstElemValid m sliceElem ptrSym off minLen fromEnd])
               | .index idxLid =>
                 match binTreeGet? (binTreeOfList bodyLocals) idxLid with
                 | none => none
                 | some idxTy =>
                   match idxTy with
                   | .int iw is =>
                     match iw with
                     | .isize =>
                       match is with
                       | true => none
                       | false =>
                         match binTreeGet? slots idxLid with
                         | some (.val idxSv) =>
                           let elemPtr := SymValV2.sliceDynElemPtr m sliceElem ptrSym idxSv
                           some (elemPtr, sliceElem, true,
                             [.sliceDynElemValid m sliceElem ptrSym idxSv])
                         | none | some .dead | some (.uninit _)
                         | some (.partialTuple _) => none
                     | .i8 | .i16 | .i32 | .i64 | .i128 => none
                   | .bool | .unit | .never | .char | .str | .ordering
                   | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .slice _
                   | .array _ _ | .vec _ | .box _ | .rangeTo _ | .rangeFrom _
                   | .range _ | .option _ | .struct_ _ _ | .recAdt _ _
                   | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
               | .deref => none
               | .field _ _ => none
               | .subslice _ _ _ => none
               | .downcast _ => none
               | .unsupported => none) =
        some (ptrSv, elemTy, isSliceElem, obs))
    (hObs : symObligationsHoldV2From args base obs)
    (hPtr : isSliceElem = false → ∃ pv, ptrSv.evalFrom args base = some (.ptr pv)) :
    (isSliceElem = false →
      ∃ lid' isRef' baseMut' pv,
        (⟨lid, .deref :: rest⟩ : Place) = ⟨lid', [.deref]⟩ ∧
        Trusted.MirSemantics.getElem? bodyLocals lid' =
          some (if (isRef' : Bool) then MirTy.ref baseMut' elemTy
                else MirTy.rawPtr baseMut' elemTy) ∧
        Trusted.MirSemantics.getElem? ls lid' = some (.immediate (some (.ptr pv))) ∧
        obs = [] ∧
        isUnsizedTy elemTy = false ∧
        (layoutOfTyV2 elemTy).isSome = true ∧
        ptrSv.evalFrom args base = some (.ptr pv)) ∧
    (isSliceElem = true →
      ∃ lid' isRef' baseMut' sp slen aid offOut resolvedRest,
        (∃ tail, (⟨lid, .deref :: rest⟩ : Place) = ⟨lid', .deref :: tail⟩ ∧
          resolveIndexProjsV2 bodyLocals ls memState tail = .ok resolvedRest) ∧
        Trusted.MirSemantics.getElem? bodyLocals lid' =
          some (if (isRef' : Bool) then MirTy.ref baseMut' (.slice elemTy)
                else MirTy.rawPtr baseMut' (.slice elemTy)) ∧
        Trusted.MirSemantics.getElem? ls lid' =
          some (.immediate (some (.slicePtr sp slen))) ∧
        sliceElemAddrV2 memState elemTy sp slen.toNat resolvedRest =
          .ok (elemTy, aid, offOut) ∧
        isUnsizedTy elemTy = false ∧
        isRefTy elemTy = false ∧
        (layoutOfTyV2 elemTy).isSome = true ∧
        Nat.blt offOut (Nat.pow 2 64) = true ∧
        ptrSv.evalFrom args base =
          some (.ptr ⟨some aid, UInt64.ofNat offOut, .isize⟩)) := by
  let ⟨c, hSlC, hLsGet⟩ := binTreeToListMapOpt_get? hWf hConc hSl
  dsimp only [SymSlotV2.concretizeFrom] at hSlC
  cases rest with
  | nil =>
    cases hCond : (!isUnsizedTy pt && (layoutOfTyV2 pt).isSome) with
    | false => rw [hCond] at hRes; cases hRes
    | true =>
      rw [hCond, ite_bool_true rfl] at hRes; cases hRes
      have hUns : isUnsizedTy pt = false :=
        bool_not_true_eq_false (symBoolAndLeft hCond)
      have hLay : (layoutOfTyV2 pt).isSome = true := symBoolAndRight hCond
      refine ⟨(fun _ => ?_), fun hT => by cases hT⟩
      let ⟨pv, hEvPtr⟩ := hPtr rfl
      rw [hEvPtr] at hSlC; cases hSlC
      subst hBase
      exact ⟨lid, isRef, baseMut, pv, rfl, hTy, hLsGet, rfl, hUns, hLay, hEvPtr⟩
  | cons elemProj tail =>
    cases tail with
    | cons _ _ => cases hRes
    | nil =>
      cases hPt : pt with
      | slice sElem =>
        subst hPt
        dsimp only [asSliceTy?] at hRes
        cases hBad : (isUnsizedTy sElem || isRefTy sElem ||
            (layoutOfTyV2 sElem).isNone) with
        | true => rw [hBad] at hRes; cases hRes
        | false =>
          rw [hBad, ite_bool_false rfl] at hRes
          have hG1 := bool_or_eq_false hBad
          have hG2 := bool_or_eq_false hG1.1
          have hUns : isUnsizedTy sElem = false := hG2.1
          have hNotRef : isRefTy sElem = false := hG2.2
          have hLaySome : (layoutOfTyV2 sElem).isSome = true := by
            cases hL : layoutOfTyV2 sElem with
            | none => rw [hL] at hG1; cases hG1.2
            | some _ => rfl
          cases elemProj with
          | constantIndex off minLen fromEnd =>
            dsimp only at hRes; cases hRes
            refine ⟨(fun hF => by cases hF), fun _ => ?_⟩
            let ⟨⟨ms1, sp, slen, aid, offOut, hM1, hEvSp, hAddr, hLt64⟩, _⟩ :=
              hObs
            rw [hMem] at hM1; cases hM1
            rw [hEvSp] at hSlC; cases hSlC
            subst hBase
            have hPtrEv : (SymValV2.sliceConstElemPtr m elemTy ptrSym off
                minLen fromEnd).evalFrom args base =
                some (.ptr ⟨some aid, UInt64.ofNat offOut, .isize⟩) := by
              rw [SymValV2.evalFrom_sliceConstElemPtr, hMem, hEvSp]
              dsimp only [valSliceConstElemPtr?]
              rw [hAddr]
              dsimp only
              rw [ite_bool_true hLt64]
            exact ⟨lid, isRef, baseMut, sp, slen, aid, offOut,
              [.constantIndex off minLen fromEnd],
              ⟨[.constantIndex off minLen fromEnd], rfl, rfl⟩,
              hTy, hLsGet, hAddr, hUns, hNotRef, hLaySome, hLt64, hPtrEv⟩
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
                    cases hIdxSl : binTreeGet? slots idxLid with
                    | none => rw [hIdxSl] at hRes; cases hRes
                    | some idxSl =>
                      rw [hIdxSl] at hRes
                      cases idxSl with
                      | dead | uninit _ | partialTuple _ => cases hRes
                      | val idxSym =>
                        cases hRes
                        refine ⟨(fun hF => by cases hF), fun _ => ?_⟩
                        let ⟨⟨ms1, sp, slen, iSv, aid, offOut,
                            hM1, hEvSp, hEvIdx, hW, hS, hAddr, hLt64⟩, _⟩ := hObs
                        rw [hMem] at hM1; cases hM1
                        rw [hEvSp] at hSlC; cases hSlC
                        let ⟨cI, hCI, hIdxLs⟩ :=
                          binTreeToListMapOpt_get? hWf hConc hIdxSl
                        dsimp only [SymSlotV2.concretizeFrom] at hCI
                        rw [hEvIdx] at hCI; cases hCI
                        subst hBase
                        have hResIdx : resolveIndexProjsV2 bodyLocals ls memState
                            [.index idxLid] =
                            .ok [.constantIndex iSv.bits.toNat
                              (iSv.bits.toNat + 1) false] := by
                          dsimp only [resolveIndexProjsV2, readIndexLocalV2]
                          rw [hIdxTy, hIdxLs]
                          dsimp only
                          rw [hW, hS]
                          rfl
                        have hPtrEv : (SymValV2.sliceDynElemPtr m elemTy ptrSym
                            idxSym).evalFrom args base =
                            some (.ptr ⟨some aid, UInt64.ofNat offOut, .isize⟩) := by
                          rw [SymValV2.evalFrom_sliceDynElemPtr, hMem, hEvSp, hEvIdx]
                          dsimp only [valSliceDynElemPtr?, valSliceConstElemPtr?]
                          rw [hW, hS]
                          rw [ite_bool_true (show (IntWidth.beq IntWidth.isize IntWidth.isize && !false) = true from rfl)]
                          rw [hAddr]
                          dsimp only
                          rw [ite_bool_true hLt64]
                        exact ⟨lid, isRef, baseMut, sp, slen, aid, offOut,
                          [.constantIndex iSv.bits.toNat
                            (iSv.bits.toNat + 1) false],
                          ⟨[.index idxLid], rfl, hResIdx⟩,
                          hTy, hLsGet, hAddr, hUns, hNotRef, hLaySome,
                          hLt64, hPtrEv⟩
                | i8 | i16 | i32 | i64 | i128 => cases hRes
              | bool | unit | never | char | ordering | enum _ | tuple _
              | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _
              | box _ | rangeTo _ | rangeFrom _ | range _ | option _
              | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
              | unsupported => cases hRes
          | deref | field _ _ | subslice _ _ _ | downcast _ | unsupported => cases hRes
      | bool | int _ _ | unit | never | char | ordering | enum _
      | tuple _ | ref _ _ | rawPtr _ _ | str | array _ _ | vec _
      | box _ | rangeTo _ | rangeFrom _ | range _ | option _
      | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
      | unsupported => rw [hPt] at hRes; cases hRes

theorem symResolveDerefPlaceV2_sound {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState} {slots : BinTree SymSlotV2}
    {ls : List LocalSlot} {m : SymMemV2} {memState : MemoryState}
    {p : Place} {ptrSv : SymValV2} {elemTy : MirTy} {isSliceElem : Bool}
    {obs : List SymObligationV2}
    (hMem : m.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hRes : symResolveDerefPlaceV2 (binTreeOfList bodyLocals) slots m p =
      some (ptrSv, elemTy, isSliceElem, obs))
    (hObs : symObligationsHoldV2From args base obs)
    (hPtr : isSliceElem = false → ∃ pv, ptrSv.evalFrom args base = some (.ptr pv)) :
    match isSliceElem with
    | false =>
      ∃ lid isRef baseMut pv,
        p = ⟨lid, [.deref]⟩ ∧
        Trusted.MirSemantics.getElem? bodyLocals lid =
          some (if (isRef : Bool) then MirTy.ref baseMut elemTy else MirTy.rawPtr baseMut elemTy) ∧
        Trusted.MirSemantics.getElem? ls lid = some (.immediate (some (.ptr pv))) ∧
        obs = [] ∧
        isUnsizedTy elemTy = false ∧
        (layoutOfTyV2 elemTy).isSome = true ∧
        ptrSv.evalFrom args base = some (.ptr pv)
    | true =>
      ∃ lid isRef baseMut sp slen aid offOut resolvedRest,
        (∃ tail, p = ⟨lid, .deref :: tail⟩ ∧
          resolveIndexProjsV2 bodyLocals ls memState tail = .ok resolvedRest) ∧
        Trusted.MirSemantics.getElem? bodyLocals lid =
          some (if (isRef : Bool) then MirTy.ref baseMut (.slice elemTy)
                else MirTy.rawPtr baseMut (.slice elemTy)) ∧
        Trusted.MirSemantics.getElem? ls lid = some (.immediate (some (.slicePtr sp slen))) ∧
        sliceElemAddrV2 memState elemTy sp slen.toNat resolvedRest = .ok (elemTy, aid, offOut) ∧
        isUnsizedTy elemTy = false ∧
        isRefTy elemTy = false ∧
        (layoutOfTyV2 elemTy).isSome = true ∧
        Nat.blt offOut (Nat.pow 2 64) = true ∧
        ptrSv.evalFrom args base = some (.ptr ⟨some aid, UInt64.ofNat offOut, .isize⟩) := by
  cases p with
  | mk lid proj =>
    cases proj with
    | nil => cases hRes
    | cons hd rest =>
      cases hd with
      | field _ _ | constantIndex _ _ _ | subslice _ _ _ | downcast _ | index _
      | unsupported => cases hRes
      | deref =>
        dsimp only [symResolveDerefPlaceV2] at hRes
        rw [binTreeGet?_ofList] at hRes
        cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
        | none => rw [hTy] at hRes; cases hRes
        | some baseTy =>
          rw [hTy] at hRes
          cases hSl : binTreeGet? slots lid with
          | none => rw [hSl] at hRes; cases hRes
          | some sl =>
            rw [hSl] at hRes
            cases sl with
            | dead | uninit _ | partialTuple _ => cases hRes
            | val ptrSym =>
              cases baseTy with
              | ref baseMut pt =>
                dsimp only [asPtrOrRefTy?] at hRes
                have hAux := symResolveDerefPlaceV2_ptrOrRef_aux (isRef := true)
                  hMem hWf hConc hTy hSl rfl hRes hObs hPtr
                cases isSliceElem
                · exact hAux.1 rfl
                · exact hAux.2 rfl
              | rawPtr baseMut pt =>
                dsimp only [asPtrOrRefTy?] at hRes
                have hAux := symResolveDerefPlaceV2_ptrOrRef_aux (isRef := false)
                  hMem hWf hConc hTy hSl rfl hRes hObs hPtr
                cases isSliceElem
                · exact hAux.1 rfl
                · exact hAux.2 rfl
              | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
              | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
              | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
              | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRes

/-! ## 5. Operand & Operand-List Soundness -/

theorem evalSymConstV2_sound {bodyLocals : List MirTy}
    {ls : List LocalSlot} {memState : MemoryState} {c : ConstOperand} {v : Val}
    (hC : evalSymConstV2 c = some v) :
    evalOperandToSlotV2 bodyLocals ls memState (.constant c) =
      .ok (c.ty, some v, ls, memState) := by
  cases c with
  | mk cty clit =>
    cases clit with
    | scalar bits =>
      dsimp only [evalSymConstV2] at hC
      cases hLit : evalConstLitV2 cty (.scalar bits) with
      | error _ => rw [hLit] at hC; cases hC
      | ok v0 =>
        rw [hLit] at hC; cases hC
        cases cty with
        | nonZero _ _ | float _ | fnPtr _ =>
          dsimp only [evalOperandToSlotV2]; rw [hLit]
        | _ =>
          dsimp only [evalOperandToSlotV2]
          dsimp only [evalConstLitV2] at hLit
          rw [hLit]
    | zeroSized =>
      cases cty with
      | struct_ l fs =>
        dsimp only [evalSymConstV2] at hC
        cases hDec : decodeValV2 profileV2TargetEndian (.struct_ l fs) [] with
        | error _ => rw [hDec] at hC; cases hC
        | ok opt =>
          rw [hDec] at hC
          cases opt with
          | none => cases hC
          | some v0 => cases hC; dsimp only [evalOperandToSlotV2]; rw [hDec]
      | union_ l fs =>
        dsimp only [evalSymConstV2] at hC
        cases hDec : decodeValV2 profileV2TargetEndian (.union_ l fs) [] with
        | error _ => rw [hDec] at hC; cases hC
        | ok opt =>
          rw [hDec] at hC
          cases opt with
          | none => cases hC
          | some v0 => cases hC; dsimp only [evalOperandToSlotV2]; rw [hDec]
      | adtEnum l vs =>
        dsimp only [evalSymConstV2] at hC
        cases hDec : decodeValV2 profileV2TargetEndian (.adtEnum l vs) [] with
        | error _ => rw [hDec] at hC; cases hC
        | ok opt =>
          rw [hDec] at hC
          cases opt with
          | none => cases hC
          | some v0 => cases hC; dsimp only [evalOperandToSlotV2]; rw [hDec]
      | fnDef id =>
        dsimp only [evalSymConstV2] at hC
        cases hLit : evalConstLitV2 (.fnDef id) .zeroSized with
        | error _ => rw [hLit] at hC; cases hC
        | ok v0 =>
          rw [hLit] at hC; cases hC
          dsimp only [evalOperandToSlotV2]; rw [hLit]
      | bool | int _ _ | unit | never | char | str | ordering | enum _
      | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _
      | box _ | rangeTo _ | rangeFrom _ | range _ | option _ | recAdt _ _
      | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | unsupported | fmtFormatter | fnPtr _ | unsafeCell _ | atomic _ | nonNull _ =>
        dsimp only [evalSymConstV2] at hC
        cases hLit : evalConstLit _ .zeroSized with
        | error _ => rw [hLit] at hC; cases hC
        | ok v0 =>
          rw [hLit] at hC; cases hC
          dsimp only [evalOperandToSlotV2]; rw [hLit]
    | rodataBytes bytes =>
      dsimp only [evalSymConstV2] at hC
      cases hSup : isSupportedV2DataTy cty with
      | false => rw [hSup] at hC; cases hC
      | true =>
        rw [hSup, Bool.not_true, ite_bool_false rfl] at hC
        cases hDec : decodeValV2 profileV2TargetEndian cty
            (bytes.map rodataByteToAllocByte) with
        | error _ => rw [hDec] at hC; cases hC
        | ok opt =>
          rw [hDec] at hC
          cases opt with
          | none => cases hC
          | some v0 =>
            cases hC
            dsimp only [evalOperandToSlotV2]
            rw [hSup, Bool.not_true, Bool.false_and, ite_bool_false rfl, hDec]
    | rodataRef _ _ _ _ | fnPtr _ => cases hC

private theorem symResolveDerefPlaceV2_sliceTail_single
    {localsT : BinTree MirTy} {slotsT : BinTree SymSlotV2} {m : SymMemV2}
    {lid : LocalId} {tail : List ProjectionElem} {ptrSv : SymValV2}
    {elemTy : MirTy} {obs : List SymObligationV2}
    (hRes : symResolveDerefPlaceV2 localsT slotsT m ⟨lid, .deref :: tail⟩ =
      some (ptrSv, elemTy, true, obs)) :
    ∃ e, tail = [e] := by
  dsimp only [symResolveDerefPlaceV2] at hRes
  cases hTy : binTreeGet? localsT lid with
  | none => rw [hTy] at hRes; cases hRes
  | some baseTy =>
    rw [hTy] at hRes
    cases hSl : binTreeGet? slotsT lid with
    | none => rw [hSl] at hRes; cases hRes
    | some sl =>
      rw [hSl] at hRes
      cases sl with
      | dead | uninit _ | partialTuple _ => cases hRes
      | val _ =>
        dsimp only at hRes
        cases hBase : asPtrOrRefTy? baseTy with
        | none => rw [hBase] at hRes; cases hRes
        | some r =>
          rw [hBase] at hRes; dsimp only at hRes
          cases tail with
          | nil =>
            dsimp only at hRes
            cases hC : (!isUnsizedTy r.2.2 && (layoutOfTyV2 r.2.2).isSome) with
            | false => rw [hC, ite_bool_false rfl] at hRes; cases hRes
            | true => rw [hC, ite_bool_true rfl] at hRes; cases hRes
          | cons ep rest =>
            cases rest with
            | cons _ _ => cases hRes
            | nil => exact ⟨ep, rfl⟩

private theorem readPlaceV2_deref_slice_ok {bodyLocals : List MirTy}
    {ls : List LocalSlot} {memState : MemoryState} {lid : LocalId}
    {isRef : Bool} {baseMut : Mutability} {elemTy : MirTy}
    {tail resolvedRest : List ProjectionElem} {sp : PtrVal} {slen : UInt64}
    {aid offOut : Nat} {v : Val}
    (hTail : ∃ e, tail = [e])
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (if isRef then MirTy.ref baseMut (.slice elemTy)
            else MirTy.rawPtr baseMut (.slice elemTy)))
    (hSlot : Trusted.MirSemantics.getElem? ls lid =
      some (.immediate (some (.slicePtr sp slen))))
    (hIdx : resolveIndexProjsV2 bodyLocals ls memState tail = .ok resolvedRest)
    (hAddr : sliceElemAddrV2 memState elemTy sp slen.toNat resolvedRest =
      .ok (elemTy, aid, offOut))
    (hLoad : loadIndirectV2 memState elemTy ⟨aid, offOut⟩ = .ok (some v)) :
    readPlaceV2 bodyLocals ls memState false ⟨lid, .deref :: tail⟩ =
      .ok (elemTy, some v, ls, memState) := by
  let ⟨e, hEq⟩ := hTail
  subst hEq
  have hResSingle : ∃ rh, resolvedRest = [rh] := by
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
    dsimp only [readPlaceV2]
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_false rfl, ite_bool_true (show (![e].isEmpty) = true from rfl), hIdx]
    dsimp only [readDerefProjectedV2]
    rw [ite_bool_true (show isUnsizedTy (.slice elemTy) = true from rfl)]
    dsimp only [readDerefSliceV2]
    rw [hAddr]
    dsimp only
    rw [hLoad]
  | false =>
    rw [ite_bool_false rfl] at hTy
    dsimp only [readPlaceV2]
    rw [hTy, hSlot]
    dsimp only
    rw [ite_bool_false rfl, ite_bool_true (show (![e].isEmpty) = true from rfl), hIdx]
    dsimp only [readDerefProjectedV2]
    rw [ite_bool_true (show isUnsizedTy (.slice elemTy) = true from rfl)]
    dsimp only [readDerefSliceV2]
    rw [hAddr]
    dsimp only
    rw [hLoad]

theorem symEvalOperandWithTreesV2_sound {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState}
    {slots slots1 : BinTree SymSlotV2} {ls : List LocalSlot}
    {m : SymMemV2} {memState : MemoryState} {op : Operand} {ty : MirTy}
    {sv : SymValV2} {obs : List SymObligationV2} {v : Val}
    (hMem : m.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m op =
      some (ty, sv, slots1, obs))
    (hObs : symObligationsHoldV2From args base obs)
    (hEv : sv.evalFrom args base = some v) :
    ∃ ls1,
      BinChunkTree.wf slots1 = true ∧
      concretizeLocalsV2From args base slots1 = some ls1 ∧
      evalOperandToSlotV2 bodyLocals ls memState op =
        .ok (ty, some v, ls1, memState) := by
  cases op with
  | constant c =>
    dsimp only [symEvalOperandWithTreesV2] at hOp
    cases hC : evalSymConstV2 c with
    | none => rw [hC] at hOp; cases hOp
    | some v0 =>
      rw [hC] at hOp; cases hOp
      cases hEv
      exact ⟨ls, hWf, hConc, evalSymConstV2_sound hC⟩
  | copy p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | nil =>
        dsimp only [symEvalOperandWithTreesV2] at hOp
        rw [binTreeGet?_ofList] at hOp
        cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
        | none => rw [hTy] at hOp; cases hOp
        | some sty =>
          rw [hTy] at hOp
          cases hSl : binTreeGet? slots lid with
          | none => rw [hSl] at hOp; cases hOp
          | some sl =>
            rw [hSl] at hOp
            cases sl with
            | dead | uninit _ | partialTuple _ => cases hOp
            | val sv0 =>
              dsimp only at hOp
              cases hSup : isSupportedV2LocalTy sty with
              | false => rw [hSup] at hOp; cases hOp
              | true =>
                rw [hSup, ite_bool_true rfl] at hOp; cases hOp
                let ⟨c, hSlC, hLsGet⟩ := binTreeToListMapOpt_get? hWf hConc hSl
                dsimp only [SymSlotV2.concretizeFrom] at hSlC
                rw [hEv] at hSlC; cases hSlC
                exact ⟨ls, hWf, hConc, readPlaceV2_copy_local hTy hLsGet hSup⟩
      | cons pr rest =>
        cases pr with
        | deref =>
          dsimp only [symEvalOperandWithTreesV2] at hOp
          cases hRes : symResolveDerefPlaceV2 (binTreeOfList bodyLocals) slots
              m ⟨lid, .deref :: rest⟩ with
          | none => rw [hRes] at hOp; cases hOp
          | some res =>
            cases res with
            | mk ptrSv res1 =>
              cases res1 with
              | mk pt res2 =>
                cases res2 with
                | mk isSliceElem ptrObs =>
                  rw [hRes] at hOp; cases hOp
                  rw [SymValV2.evalFrom_load, hMem] at hEv
                  cases hEvPtr : ptrSv.evalFrom args base with
                  | none => rw [hEvPtr] at hEv; cases hEv
                  | some pVal =>
                    rw [hEvPtr] at hEv
                    dsimp only [valLoadMem?] at hEv
                    cases pVal with
                    | ptr pv =>
                      dsimp only at hEv
                      cases hRead : readMemPtrV2 memState ty pv with
                      | error _ => rw [hRead] at hEv; cases hEv
                      | ok rv =>
                        rw [hRead] at hEv; cases hEv
                        have hPtrObs := (symObligationsHoldV2_appendObs.mp hObs).1
                        have hDeref := symResolveDerefPlaceV2_sound hMem hWf hConc
                          hRes hPtrObs (fun _ => ⟨pv, hEvPtr⟩)
                        cases isSliceElem with
                        | false =>
                          let ⟨lid', isRef, baseMut, pv', hPEq, hTy, hLsGet, _,
                            _, _, hPtrEv'⟩ := hDeref
                          rw [hEvPtr] at hPtrEv'; cases hPtrEv'
                          cases hPEq
                          exact ⟨ls, hWf, hConc,
                            readMemPtrV2_to_readPlaceV2_deref hTy hLsGet hRead⟩
                        | true =>
                          let ⟨lid', isRef, baseMut, sp, slen, aid, offOut,
                            resolvedRest, ⟨tail, hPEq, hResIdx⟩, hTy, hLsGet, hAddr,
                            hUns, hNotRef, hLay, hLt64, hPtrEv'⟩ := hDeref
                          rw [hEvPtr] at hPtrEv'; cases hPtrEv'
                          cases hPEq
                          have hTailSingle :=
                            symResolveDerefPlaceV2_sliceTail_single hRes
                          have hLoad := readMemPtrV2_of_nonRef_slice hUns hNotRef hLay
                            hLt64 (hRead)
                          exact ⟨ls, hWf, hConc,
                            readPlaceV2_deref_slice_ok hTailSingle hTy hLsGet hResIdx
                              hAddr hLoad⟩
                    | bool _ | scalar _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
                    | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
                    | ordering _ | unit | enumVal _ _ | tuple _ | array _
                    | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hEv
        | field idx fTy =>
          dsimp only [symEvalOperandWithTreesV2] at hOp
          rw [binTreeGet?_ofList] at hOp
          cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
          | none => rw [hTy] at hOp; cases hOp
          | some baseTy =>
            rw [hTy] at hOp
            cases hSl : binTreeGet? slots lid with
            | none => rw [hSl] at hOp; cases hOp
            | some sl =>
              rw [hSl] at hOp
              cases sl with
              | dead | uninit _ => cases hOp
              | val sv0 =>
                dsimp only at hOp
                cases hP : symProjectValV2 baseTy sv0 (.field idx fTy :: rest) with
                | none => rw [hP] at hOp; cases hOp
                | some res =>
                  rw [hP] at hOp; cases hOp
                  let ⟨c, hSlC, hLsGet⟩ := binTreeToListMapOpt_get? hWf hConc hSl
                  dsimp only [SymSlotV2.concretizeFrom] at hSlC
                  cases hEv0 : sv0.evalFrom args base with
                  | none => rw [hEv0] at hSlC; cases hSlC
                  | some v0 =>
                    rw [hEv0] at hSlC; cases hSlC
                    let ⟨hStatic, hProj⟩ :=
                      symProjectValV2_sound args base hEv0 hP hEv
                    have hRes := resolveIndexProjsV2_static
                      (bodyLocals := bodyLocals) (ls := ls) (m := memState)
                      hStatic
                    refine ⟨ls, hWf, hConc, ?_⟩
                    dsimp only [evalOperandToSlotV2, readPlaceV2]
                    rw [hTy, hLsGet]
                    dsimp only
                    rw [ite_bool_false rfl, hRes]
                    dsimp only
                    rw [hProj]
              | partialTuple fs =>
                dsimp only at hOp
                cases rest with
                | cons _ _ => cases hOp
                | nil =>
                  cases baseTy with
                  | tuple ts =>
                    dsimp only [asFieldProj?, asTupleFields?] at hOp
                    cases hGT : symGetElem? ts idx with
                    | none => rw [hGT] at hOp; cases hOp
                    | some elemTy =>
                      rw [hGT] at hOp
                      cases hGF : symGetElem? fs idx with
                      | none => rw [hGF] at hOp; cases hOp
                      | some optSv =>
                        rw [hGF] at hOp
                        cases optSv with
                        | none => cases hOp
                        | some elemSv =>
                          dsimp only at hOp
                          cases hEq : symMirTyEq elemTy fTy with
                          | false => rw [hEq] at hOp; cases hOp
                          | true =>
                            rw [hEq, ite_bool_true rfl] at hOp; cases hOp
                            let ⟨c, hSlC, hLsGet⟩ :=
                              binTreeToListMapOpt_get? hWf hConc hSl
                            dsimp only [SymSlotV2.concretizeFrom] at hSlC
                            cases hCF : concretizeOptSymValsV2From args base fs with
                            | none => rw [hCF] at hSlC; cases hSlC
                            | some cfs =>
                              rw [hCF] at hSlC; cases hSlC
                              let ⟨v0, hEv0, hGetC⟩ :=
                                concretizeOptSymValsV2From_getElem? hCF hGF
                              rw [hEv] at hEv0; cases hEv0
                              rw [symGetElem?_eq] at hGT
                              refine ⟨ls, hWf, hConc, ?_⟩
                              dsimp only [evalOperandToSlotV2, readPlaceV2,
                                resolveIndexProjsV2, consResolvedProjV2]
                              rw [hTy, hLsGet]
                              dsimp only
                              have hNE : (!([] : List ProjectionElem).isEmpty) = false := rfl
                              rw [ite_bool_false rfl, ite_bool_false hNE, hGT, hGetC]
                              dsimp only
                              rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl)]
                  | bool | int _ _ | unit | never | char | ordering | enum _
                  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _
                  | box _ | rangeTo _ | rangeFrom _ | range _ | option _
                  | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                  | unsupported => cases hOp
        | constantIndex off minLen fromEnd =>
          dsimp only [symEvalOperandWithTreesV2] at hOp
          rw [binTreeGet?_ofList] at hOp
          cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
          | none => rw [hTy] at hOp; cases hOp
          | some baseTy =>
            rw [hTy] at hOp
            cases hSl : binTreeGet? slots lid with
            | none => rw [hSl] at hOp; cases hOp
            | some sl =>
              rw [hSl] at hOp
              cases sl with
              | dead | uninit _ | partialTuple _ => cases hOp
              | val sv0 =>
                dsimp only at hOp
                cases hP : symProjectValV2 baseTy sv0
                    (.constantIndex off minLen fromEnd :: rest) with
                | none => rw [hP] at hOp; cases hOp
                | some res =>
                  rw [hP] at hOp; cases hOp
                  let ⟨c, hSlC, hLsGet⟩ := binTreeToListMapOpt_get? hWf hConc hSl
                  dsimp only [SymSlotV2.concretizeFrom] at hSlC
                  cases hEv0 : sv0.evalFrom args base with
                  | none => rw [hEv0] at hSlC; cases hSlC
                  | some v0 =>
                    rw [hEv0] at hSlC; cases hSlC
                    let ⟨hStatic, hProj⟩ :=
                      symProjectValV2_sound args base hEv0 hP hEv
                    have hRes := resolveIndexProjsV2_static
                      (bodyLocals := bodyLocals) (ls := ls) (m := memState)
                      hStatic
                    refine ⟨ls, hWf, hConc, ?_⟩
                    dsimp only [evalOperandToSlotV2, readPlaceV2]
                    rw [hTy, hLsGet]
                    dsimp only
                    rw [Bool.false_and, ite_bool_false rfl, hRes]
                    dsimp only
                    rw [hProj]; rfl
        | subslice _ _ _ | downcast _ | index _ | unsupported =>
          dsimp only [symEvalOperandWithTreesV2] at hOp
          rw [binTreeGet?_ofList] at hOp
          cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
          | none => rw [hTy] at hOp; cases hOp
          | some _ =>
            rw [hTy] at hOp
            cases hSl : binTreeGet? slots lid with
            | none => rw [hSl] at hOp; cases hOp
            | some sl =>
              rw [hSl] at hOp
              cases sl with
              | dead | uninit _ => cases hOp
              | val sv0 =>
                dsimp only [symProjectValV2] at hOp
                cases hOp
              | partialTuple _ => cases hOp
  | move p =>
    cases p with
    | mk lid proj =>
      cases proj with
      | nil =>
        dsimp only [symEvalOperandWithTreesV2] at hOp
        rw [binTreeGet?_ofList] at hOp
        cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
        | none => rw [hTy] at hOp; cases hOp
        | some sty =>
          rw [hTy] at hOp
          cases hSl : binTreeGet? slots lid with
          | none => rw [hSl] at hOp; cases hOp
          | some sl =>
            rw [hSl] at hOp
            cases sl with
            | dead | uninit _ | partialTuple _ => cases hOp
            | val sv0 =>
              dsimp only at hOp
              cases hSup : isSupportedV2LocalTy sty with
              | false => rw [hSup] at hOp; cases hOp
              | true =>
                rw [hSup, ite_bool_true rfl] at hOp
                cases hSet : binTreeSet? slots lid (.uninit sty) with
                | none => rw [hSet] at hOp; cases hOp
                | some s1 =>
                  rw [hSet] at hOp; cases hOp
                  let ⟨c, hSlC, hLsGet⟩ :=
                    binTreeToListMapOpt_get? hWf hConc hSl
                  dsimp only [SymSlotV2.concretizeFrom] at hSlC
                  rw [hEv] at hSlC; cases hSlC
                  let ⟨ls1, hSetLs, hConc1, hWf1⟩ :=
                    binTreeToListMapOpt_set? hWf hConc hSet
                      (newB := liveUninitSlot ty) rfl
                  exact ⟨ls1, hWf1, hConc1,
                    readPlaceV2_move_local hTy hLsGet hSup hSetLs⟩
      | cons pr rest =>
        cases pr with
        | field idx fTy =>
          cases rest with
          | cons _ _ => cases hOp
          | nil =>
            dsimp only [symEvalOperandWithTreesV2] at hOp
            rw [binTreeGet?_ofList] at hOp
            cases hTy : Trusted.MirSemantics.getElem? bodyLocals lid with
            | none => rw [hTy] at hOp; cases hOp
            | some baseTy =>
              rw [hTy] at hOp
              cases baseTy with
              | tuple ts =>
                dsimp only [asFieldProj?, asTupleFields?] at hOp
                cases hGT : symGetElem? ts idx with
                | none => rw [hGT] at hOp; cases hOp
                | some elemTy =>
                  rw [hGT] at hOp
                  dsimp only at hOp
                  cases hEq : symMirTyEq elemTy fTy with
                  | false => rw [hEq] at hOp; cases hOp
                  | true =>
                    rw [hEq, Bool.not_true, ite_bool_false rfl] at hOp
                    cases hSl : binTreeGet? slots lid with
                    | none => rw [hSl] at hOp; cases hOp
                    | some sl =>
                      rw [hSl] at hOp
                      cases sl with
                      | dead | uninit _ => cases hOp
                      | partialTuple fs =>
                        dsimp only at hOp
                        cases hGF : symGetElem? fs idx with
                        | none => rw [hGF] at hOp; cases hOp
                        | some optSv =>
                          rw [hGF] at hOp
                          cases optSv with
                          | none => cases hOp
                          | some elemSv =>
                            cases hSF : symSetElem? fs idx (movedFieldSym? elemTy) with
                            | none => rw [hSF] at hOp; cases hOp
                            | some fs' =>
                              rw [hSF] at hOp
                              dsimp only at hOp
                              cases hSL : binTreeSet? slots lid
                                  (if fs'.all Option.isNone = true then .uninit (.tuple ts)
                                   else .partialTuple fs') with
                              | none => rw [hSL] at hOp; cases hOp
                              | some s1 =>
                                rw [hSL] at hOp; cases hOp
                                let ⟨c, hSlC, hLsGet⟩ :=
                                  binTreeToListMapOpt_get? hWf hConc hSl
                                dsimp only [SymSlotV2.concretizeFrom] at hSlC
                                cases hCF : concretizeOptSymValsV2From args base fs with
                                | none => rw [hCF] at hSlC; cases hSlC
                                | some cfs =>
                                  rw [hCF] at hSlC; cases hSlC
                                  let ⟨v0, hEv0, hGetC⟩ :=
                                    concretizeOptSymValsV2From_getElem? hCF hGF
                                  rw [hEv] at hEv0; cases hEv0
                                  let movedVal : Option Val :=
                                    match liveUninitSlot ty with
                                    | .immediate w => w
                                    | .dead => none
                                    | .indirect _ => none
                                    | .partialTuple _ => none
                                    | .movedEnumDiscr _ => none
                                  let ⟨cfs', hSetCfs, hConcFs'⟩ :=
                                    concretizeOptSymValsV2From_setElem? hCF hSF
                                      (co := movedVal)
                                      (movedFieldSym?_concretize args base ty)
                                  have hAllEq :=
                                    concretizeOptSymValsV2From_all_isNone hConcFs'
                                  have hNextC :
                                      SymSlotV2.concretizeFrom args base
                                        (if fs'.all Option.isNone = true then
                                          .uninit (.tuple ts)
                                         else .partialTuple fs') =
                                      some (if cfs'.all Option.isNone = true then
                                              .immediate none
                                            else .partialTuple cfs') := by
                                    rw [hAllEq]
                                    cases fs'.all Option.isNone with
                                    | true => rfl
                                    | false =>
                                      rw [ite_bool_false rfl, ite_bool_false rfl]
                                      dsimp only [SymSlotV2.concretizeFrom]
                                      rw [hConcFs']
                                  let ⟨ls1, hSetLs, hConc1, hWf1⟩ :=
                                    binTreeToListMapOpt_set? hWf hConc hSL hNextC
                                  rw [symGetElem?_eq] at hGT
                                  rw [symSetElem?_eq] at hSF
                                  refine ⟨ls1, hWf1, hConc1, ?_⟩
                                  dsimp only [evalOperandToSlotV2, readPlaceV2,
                                    tupleSlotFields?]
                                  rw [hTy, hLsGet]
                                  dsimp only
                                  have hNE : (!([] : List ProjectionElem).isEmpty) = false := rfl
                                  rw [ite_bool_true rfl, ite_bool_false hNE,
                                    hGT, hGetC]
                                  dsimp only
                                  rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl)]
                                  cases hLU : liveUninitSlot ty with
                                  | dead =>
                                    dsimp only [movedVal] at hSetCfs
                                    rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                                  | immediate _ =>
                                    dsimp only [movedVal] at hSetCfs
                                    rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                                  | partialTuple _ =>
                                    dsimp only [movedVal] at hSetCfs
                                    rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                                  | indirect _ =>
                                    dsimp only [movedVal] at hSetCfs
                                    rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                                  | movedEnumDiscr _ =>
                                    dsimp only [movedVal] at hSetCfs
                                    rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                      | val sv0 =>
                        dsimp only at hOp
                        let ⟨c, hSlC, hLsGet⟩ :=
                          binTreeToListMapOpt_get? hWf hConc hSl
                        dsimp only [SymSlotV2.concretizeFrom] at hSlC
                        cases hEv0 : sv0.evalFrom args base with
                        | none => rw [hEv0] at hSlC; cases hSlC
                        | some v0 =>
                          rw [hEv0] at hSlC; cases hSlC
                          have hAfterSplit :
                              ∀ {fs0 fs' : List (Option SymValV2)}
                                {elemSv : SymValV2} {vs : List Val},
                                v0 = .tuple vs →
                                concretizeOptSymValsV2From args base fs0 =
                                  some (vs.map some) →
                                symGetElem? fs0 idx = some (some elemSv) →
                                symSetElem? fs0 idx (movedFieldSym? elemTy) =
                                  some fs' →
                                binTreeSet? slots lid
                                    (if fs'.all Option.isNone then
                                      .uninit (.tuple ts)
                                     else .partialTuple fs') = some slots1 →
                                elemSv.evalFrom args base = some v →
                                ∃ ls1,
                                  BinChunkTree.wf slots1 = true ∧
                                  concretizeLocalsV2From args base slots1 = some ls1 ∧
                                  evalOperandToSlotV2 bodyLocals ls memState
                                    (.move ⟨lid, [.field idx fTy]⟩) =
                                    .ok (elemTy, some v, ls1, memState) := by
                            intro fs0 fs' elemSv vs hV0Eq hCF hGF hSF hSL hEvE
                            subst hV0Eq
                            let ⟨v1, hEv1, hGetC⟩ :=
                              concretizeOptSymValsV2From_getElem? hCF hGF
                            rw [hEvE] at hEv1; cases hEv1
                            let movedVal : Option Val :=
                              match liveUninitSlot elemTy with
                              | .immediate w => w
                              | .dead => none
                              | .indirect _ => none
                              | .partialTuple _ => none
                              | .movedEnumDiscr _ => none
                            let ⟨cfs', hSetCfs, hConcFs'⟩ :=
                              concretizeOptSymValsV2From_setElem? hCF hSF
                                (co := movedVal)
                                (movedFieldSym?_concretize args base elemTy)
                            have hAllEq :=
                              concretizeOptSymValsV2From_all_isNone hConcFs'
                            have hNextC :
                                SymSlotV2.concretizeFrom args base
                                  (if fs'.all Option.isNone = true then
                                    .uninit (.tuple ts)
                                   else .partialTuple fs') =
                                some (if cfs'.all Option.isNone = true then
                                        .immediate none
                                      else .partialTuple cfs') := by
                              rw [hAllEq]
                              cases fs'.all Option.isNone with
                              | true => rfl
                              | false =>
                                rw [ite_bool_false rfl, ite_bool_false rfl]
                                dsimp only [SymSlotV2.concretizeFrom]
                                rw [hConcFs']
                            let ⟨ls1, hSetLs, hConc1, hWf1⟩ :=
                              binTreeToListMapOpt_set? hWf hConc hSL hNextC
                            rw [symGetElem?_eq] at hGT
                            refine ⟨ls1, hWf1, hConc1, ?_⟩
                            dsimp only [evalOperandToSlotV2, readPlaceV2,
                              tupleSlotFields?]
                            rw [hTy, hLsGet]
                            dsimp only
                            have hNE : (!([] : List ProjectionElem).isEmpty) = false := rfl
                            rw [ite_bool_true rfl, ite_bool_false hNE,
                              hGT, hGetC]
                            dsimp only
                            rw [ite_bool_false (by rw [symMirTyEq_mirTyBeq hEq]; rfl)]
                            cases hLU : liveUninitSlot elemTy with
                            | dead =>
                              dsimp only [movedVal] at hSetCfs
                              rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                            | immediate _ =>
                              dsimp only [movedVal] at hSetCfs
                              rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                            | partialTuple _ =>
                              dsimp only [movedVal] at hSetCfs
                              rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                            | indirect _ =>
                              dsimp only [movedVal] at hSetCfs
                              rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                            | movedEnumDiscr _ =>
                              dsimp only [movedVal] at hSetCfs
                              rw [hLU] at hSetCfs; rw [hSetCfs]; dsimp only; rw [hSetLs]
                          cases hAs : asSymTuple? sv0 with
                          | some svs =>
                            rw [hAs] at hOp
                            dsimp only at hOp
                            cases hLen : Nat.beq svs.length ts.length with
                            | true =>
                              rw [hLen, ite_bool_true rfl] at hOp
                              dsimp only at hOp
                              have hSvEq : sv0 = .tuple svs := by
                                cases sv0 with
                                | tuple xs => cases hAs; rfl
                                | structVal _ _ | arg _ | conc _ | boolNot _
                                | unOp _ _ | binOp _ _ _ | intCast _ _
                                | projField _ _ | projIndex _ _ _
                                | intToBytes _ _ _ _ | intFromBytes _ _ _ _
                                | array _ | ptrAdd _ _ _ _ | load _ _ _
                                | ptrToPtr _ _ _ | sliceLen _
                                | sliceConstElemPtr _ _ _ _ _ _
                                | sliceDynElemPtr _ _ _ _
                                | discriminant _ _ _ => cases hAs
                              subst hSvEq
                              rw [SymValV2.evalFrom_tuple] at hEv0
                              cases hEvs : evalSymValsV2From args base svs with
                              | none => rw [hEvs] at hEv0; cases hEv0
                              | some vs =>
                                rw [hEvs] at hEv0; cases hEv0
                                cases hGF : symGetElem? (svs.map some) idx with
                                | none => rw [hGF] at hOp; cases hOp
                                | some o =>
                                  rw [hGF] at hOp
                                  cases o with
                                  | none => cases hOp
                                  | some elemSv =>
                                    cases hSF : symSetElem? (svs.map some) idx
                                        (movedFieldSym? elemTy) with
                                    | none => rw [hSF] at hOp; cases hOp
                                    | some fs' =>
                                      rw [hSF] at hOp; dsimp only at hOp
                                      cases hSL : binTreeSet? slots lid
                                          (if fs'.all Option.isNone = true then
                                            .uninit (.tuple ts)
                                           else .partialTuple fs') with
                                      | none => rw [hSL] at hOp; cases hOp
                                      | some s1' =>
                                        rw [hSL] at hOp; cases hOp
                                        exact hAfterSplit rfl
                                          (concretizeOptSymValsV2From_map_some hEvs)
                                          hGF hSF hSL hEv
                            | false =>
                              rw [hLen, ite_bool_false rfl] at hOp
                              dsimp only at hOp
                              cases hGF : symGetElem? (mkProjFieldSlots sv0 0 ts.length) idx with
                              | none => rw [hGF] at hOp; cases hOp
                              | some o =>
                                rw [hGF] at hOp
                                cases o with
                                | none => cases hOp
                                | some elemSv =>
                                  cases hSF : symSetElem? (mkProjFieldSlots sv0 0 ts.length) idx
                                      (movedFieldSym? elemTy) with
                                  | none => rw [hSF] at hOp; cases hOp
                                  | some fs' =>
                                    rw [hSF] at hOp; dsimp only at hOp
                                    cases hSL : binTreeSet? slots lid
                                        (if fs'.all Option.isNone = true then
                                          .uninit (.tuple ts)
                                         else .partialTuple fs') with
                                    | none => rw [hSL] at hOp; cases hOp
                                    | some s1' =>
                                      rw [hSL] at hOp; cases hOp
                                      let ⟨⟨v1, hEv1, hChk1⟩, _⟩ := hObs
                                      rw [hEv0] at hEv1; cases hEv1
                                      let ⟨vs, hVEq, hVLen⟩ := checkValV2_tuple_inv hChk1
                                      have hEv0' : sv0.evalFrom args base = some (.tuple vs) := by
                                        rw [hVEq] at hEv0; exact hEv0
                                      exact hAfterSplit hVEq
                                        (concretizeOptSymValsV2From_mkProjFieldSlots
                                          hEv0' 0 ts.length
                                          (by rw [Nat.zero_add]; exact hVLen.symm))
                                        hGF hSF hSL hEv
                          | none =>
                            rw [hAs] at hOp
                            dsimp only at hOp
                            cases hGF : symGetElem? (mkProjFieldSlots sv0 0 ts.length) idx with
                            | none => rw [hGF] at hOp; cases hOp
                            | some o =>
                              rw [hGF] at hOp
                              cases o with
                              | none => cases hOp
                              | some elemSv =>
                                cases hSF : symSetElem? (mkProjFieldSlots sv0 0 ts.length) idx
                                    (movedFieldSym? elemTy) with
                                | none => rw [hSF] at hOp; cases hOp
                                | some fs' =>
                                  rw [hSF] at hOp; dsimp only at hOp
                                  cases hSL : binTreeSet? slots lid
                                      (if fs'.all Option.isNone = true then
                                        .uninit (.tuple ts)
                                       else .partialTuple fs') with
                                  | none => rw [hSL] at hOp; cases hOp
                                  | some s1' =>
                                    rw [hSL] at hOp; cases hOp
                                    let ⟨⟨v1, hEv1, hChk1⟩, _⟩ := hObs
                                    rw [hEv0] at hEv1; cases hEv1
                                    let ⟨vs, hVEq, hVLen⟩ := checkValV2_tuple_inv hChk1
                                    have hEv0' : sv0.evalFrom args base = some (.tuple vs) := by
                                      rw [hVEq] at hEv0; exact hEv0
                                    exact hAfterSplit hVEq
                                      (concretizeOptSymValsV2From_mkProjFieldSlots
                                        hEv0' 0 ts.length
                                        (by rw [Nat.zero_add]; exact hVLen.symm))
                                      hGF hSF hSL hEv
              | bool | int _ _ | unit | never | char | ordering | enum _
              | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _
              | box _ | rangeTo _ | rangeFrom _ | range _ | option _
              | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
              | unsupported => cases hOp
        | deref | constantIndex _ _ _ | subslice _ _ _ | downcast _ | index _
        | unsupported =>
          cases hOp

theorem symEvalOperandsWithTreesV2_sound {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState}
    {m : SymMemV2} {memState : MemoryState}
    (hMem : m.evalFrom args base = some memState) :
    ∀ {slots slots1 : BinTree SymSlotV2} {ls : List LocalSlot}
      {ops : List Operand} {typedSvs : List (MirTy × SymValV2)}
      {obs : List SymObligationV2} {vs : List Val},
      BinChunkTree.wf slots = true →
      concretizeLocalsV2From args base slots = some ls →
      symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m slots ops =
        some (typedSvs, slots1, obs) →
      symObligationsHoldV2From args base obs →
      evalSymValsV2From args base (typedSvs.map Prod.snd) = some vs →
      ∃ typedVals ls1,
        argValues typedVals = vs ∧
        typedVals.map Prod.fst = typedSvs.map Prod.fst ∧
        BinChunkTree.wf slots1 = true ∧
        concretizeLocalsV2From args base slots1 = some ls1 ∧
        evalArgOperandsV2 bodyLocals ls memState ops =
          .ok (typedVals, ls1, memState)
  | slots, _, ls, [], _, _, vs, hWf, hConc, hOps, _, hEv => by
    cases hOps; cases hEv
    exact ⟨[], ls, rfl, rfl, hWf, hConc, rfl⟩
  | slots, slots1, ls, op :: rest, typedSvs, obs, vs, hWf, hConc, hOps, hObs,
      hEv => by
    unfold symEvalOperandsWithTreesV2 at hOps
    cases h1 : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m op with
    | none => rw [h1] at hOps; cases hOps
    | some r1 =>
      cases r1 with
      | mk ty r1a =>
        cases r1a with
        | mk sv r1b =>
          cases r1b with
          | mk sMid obs1 =>
            rw [h1] at hOps
            dsimp only at hOps
            cases h2 : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m sMid
                rest with
            | none => rw [h2] at hOps; cases hOps
            | some r2 =>
              cases r2 with
              | mk more r2a =>
                cases r2a with
                | mk sEnd obs2 =>
                  rw [h2] at hOps
                  cases hOps
                  let ⟨hObs1, hObs2⟩ := symObligationsHoldV2_appendObs.mp hObs
                  change (match sv.evalFrom args base with
                    | none => none
                    | some vh =>
                      match evalSymValsV2From args base (more.map Prod.snd) with
                      | none => none
                      | some vt => some (vh :: vt)) = some vs at hEv
                  cases hEv1 : sv.evalFrom args base with
                  | none => rw [hEv1] at hEv; cases hEv
                  | some vh =>
                    rw [hEv1] at hEv
                    cases hEvMore : evalSymValsV2From args base (more.map Prod.snd) with
                    | none => rw [hEvMore] at hEv; cases hEv
                    | some vt =>
                      rw [hEvMore] at hEv; cases hEv
                      let ⟨lsMid, hWfMid, hConcMid, hSlot1⟩ :=
                        symEvalOperandWithTreesV2_sound hMem hWf hConc h1 hObs1 hEv1
                      let ⟨moreVals, lsEnd, hArgMore, hTysMore, hWfEnd, hConcEnd,
                          hRestEval⟩ :=
                        symEvalOperandsWithTreesV2_sound hMem hWfMid hConcMid h2 hObs2 hEvMore
                      refine ⟨(ty, vh) :: moreVals, lsEnd, congrArg (vh :: ·) hArgMore,
                        congrArg (ty :: ·) hTysMore, hWfEnd, hConcEnd, ?_⟩
                      unfold evalArgOperandsV2
                      rw [hSlot1]
                      dsimp only
                      rw [hRestEval]

theorem evalPrimitiveOperandV2_of_slot_ty {bodyLocals : List MirTy}
    {ls ls1 : List LocalSlot} {m : MemoryState} {op : Operand}
    {ty : MirTy} {v : Val}
    (hPrim : isPrimitiveReadableTy ty = true)
    (hSlot : evalOperandToSlotV2 bodyLocals ls m op = .ok (ty, some v, ls1, m)) :
    evalPrimitiveOperandV2 bodyLocals ls m op = .ok (v, ls1, m) := by
  dsimp only [evalPrimitiveOperandV2]
  rw [hSlot]
  dsimp only
  rw [ite_bool_false (by rw [hPrim]; rfl)]

theorem evalPrimitiveOperandV2_of_slot {bodyLocals : List MirTy}
    {ls ls1 : List LocalSlot} {m : MemoryState} {op : Operand} {v : Val}
    (hSlot : evalOperandToSlotV2 bodyLocals ls m op = .ok (.bool, some v, ls1, m)) :
    evalPrimitiveOperandV2 bodyLocals ls m op = .ok (v, ls1, m) :=
  evalPrimitiveOperandV2_of_slot_ty rfl hSlot

end Anneal.MirSymExec.V2

end
