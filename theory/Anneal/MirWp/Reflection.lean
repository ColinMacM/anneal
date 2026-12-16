-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp.Core
public import Anneal.MirWp.Scalars

public section

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## Part II: Type Reflection, `checkVal` / `ValidEntryArgs` Inversion, and
Operator Adequacy -/

/-- Exact boolean-to-propositional equality law for `IntWidth.beq`. -/
theorem IntWidth.beq_iff {w₁ w₂ : IntWidth} :
    IntWidth.beq w₁ w₂ = true ↔ w₁ = w₂ := by
  constructor
  · intro h
    cases w₁ <;> cases w₂ <;> first | rfl | cases h
  · intro h
    subst h
    cases w₁ <;> rfl

/-- Exact boolean-to-propositional equality law for `Mutability.beq`. -/
theorem Mutability.beq_iff {m₁ m₂ : Mutability} :
    Mutability.beq m₁ m₂ = true ↔ m₁ = m₂ := by
  constructor
  · intro h
    cases m₁ <;> cases m₂ <;> first | rfl | cases h
  · intro h
    subst h
    cases m₁ <;> rfl

/-- Exact boolean-to-propositional equality law for `natListBeq`. -/
theorem natListBeq_iff {xs ys : List Nat} :
    natListBeq xs ys = true ↔ xs = ys := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => cases h
    | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
        change (Nat.beq x y && natListBeq xs ys) = true at h
        cases hxy : Nat.beq x y with
        | false => rw [hxy] at h; cases h
        | true =>
          rw [hxy] at h
          rw [Nat.eq_of_beq_eq_true hxy, ih h]
  · intro h
    subst h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (Nat.beq x x && natListBeq xs xs) = true
      rw [Nat.beq_refl, ih]
      rfl

/-- Exact boolean-to-propositional equality law for `EnumTagRepr.beq`. -/
theorem EnumTagRepr.beq_iff {r₁ r₂ : EnumTagRepr} :
    EnumTagRepr.beq r₁ r₂ = true ↔ r₁ = r₂ := by
  constructor
  · intro h
    cases r₁ with
    | zeroSized =>
      cases r₂ with
      | zeroSized => rfl
      | scalar _ _ => cases h
    | scalar w₁ s₁ =>
      cases r₂ with
      | zeroSized => cases h
      | scalar w₂ s₂ =>
        cases w₁ <;> cases w₂ <;> cases s₁ <;> cases s₂ <;>
          first | rfl | cases h
  · intro h
    subst h
    cases r₁ with
    | zeroSized => rfl
    | scalar w s => cases w <;> cases s <;> rfl

/-- Exact boolean-to-propositional equality law for `EnumTy.beq`. -/
theorem EnumTy.beq_iff {e₁ e₂ : EnumTy} :
    EnumTy.beq e₁ e₂ = true ↔ e₁ = e₂ := by
  constructor
  · intro h
    cases e₁ with
    | mk id₁ dw₁ ds₁ tr₁ discs₁ =>
      cases e₂ with
      | mk id₂ dw₂ ds₂ tr₂ discs₂ =>
        unfold EnumTy.beq at h
        dsimp only at h
        cases h1 : Nat.beq id₁ id₂ with
        | false => rw [h1] at h; cases h
        | true =>
          rw [h1] at h
          cases h2 : IntWidth.beq dw₁ dw₂ with
          | false => rw [h2] at h; cases h
          | true =>
            rw [h2] at h
            cases h3 : (ds₁ == ds₂) with
            | false => rw [h3] at h; cases h
            | true =>
              rw [h3] at h
              cases h4 : EnumTagRepr.beq tr₁ tr₂ with
              | false => rw [h4] at h; cases h
              | true =>
                rw [h4] at h
                rw [Nat.eq_of_beq_eq_true h1, IntWidth.beq_iff.mp h2,
                    eq_of_beq h3, EnumTagRepr.beq_iff.mp h4,
                    natListBeq_iff.mp h]
  · intro h
    subst h
    cases e₁ with
    | mk id₁ dw₁ ds₁ tr₁ discs₁ =>
      unfold EnumTy.beq
      dsimp only
      rw [Nat.beq_refl, IntWidth.beq_iff.mpr rfl, beq_self_eq_true,
          EnumTagRepr.beq_iff.mpr rfl, natListBeq_iff.mpr rfl]
      rfl

/-- Exact boolean-to-propositional equality law for `StructLayout.beq`. -/
theorem StructLayout.beq_iff {l₁ l₂ : StructLayout} :
    StructLayout.beq l₁ l₂ = true ↔ l₁ = l₂ := by
  constructor
  · intro h
    cases l₁ with
    | mk id₁ sz₁ al₁ offs₁ =>
      cases l₂ with
      | mk id₂ sz₂ al₂ offs₂ =>
        unfold StructLayout.beq at h
        dsimp only at h
        cases h1 : Nat.beq id₁ id₂ with
        | false => rw [h1] at h; cases h
        | true =>
          rw [h1] at h
          cases h2 : Nat.beq sz₁ sz₂ with
          | false => rw [h2] at h; cases h
          | true =>
            rw [h2] at h
            cases h3 : Nat.beq al₁ al₂ with
            | false => rw [h3] at h; cases h
            | true =>
              rw [h3] at h
              rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
                  Nat.eq_of_beq_eq_true h3, natListBeq_iff.mp h]
  · intro h
    subst h
    cases l₁ with
    | mk id₁ sz₁ al₁ offs₁ =>
      unfold StructLayout.beq
      dsimp only
      rw [Nat.beq_refl, Nat.beq_refl, Nat.beq_refl, natListBeq_iff.mpr rfl]
      rfl

/-- Split a true conjunction. -/
private theorem band_split {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- Exact boolean-to-propositional equality law for `AdtTagEncoding.beq`. -/
theorem AdtTagEncoding.beq_iff {a b : AdtTagEncoding} :
    AdtTagEncoding.beq a b = true ↔ a = b := by
  constructor
  · intro h
    cases a with
    | empty => cases b <;> first | rfl | cases h
    | single => cases b <;> first | rfl | cases h
    | direct => cases b <;> first | rfl | cases h
    | niche u₁ f₁ l₁ s₁ =>
      cases b with
      | niche u₂ f₂ l₂ s₂ =>
        change (Nat.beq u₁ u₂ && Nat.beq f₁ f₂ && Nat.beq l₁ l₂ &&
          Nat.beq s₁ s₂) = true at h
        have k3 := band_split h
        have k2 := band_split k3.1
        have k1 := band_split k2.1
        rw [Nat.eq_of_beq_eq_true k1.1, Nat.eq_of_beq_eq_true k1.2,
          Nat.eq_of_beq_eq_true k2.2, Nat.eq_of_beq_eq_true k3.2]
      | empty | single | direct => cases h
  · intro h
    subst h
    cases a with
    | empty => rfl
    | single => rfl
    | direct => rfl
    | niche u f l s =>
      change (Nat.beq u u && Nat.beq f f && Nat.beq l l &&
        Nat.beq s s) = true
      rw [Nat.beq_refl, Nat.beq_refl, Nat.beq_refl, Nat.beq_refl]
      rfl

/-- Exact boolean-to-propositional equality law for `AdtEnumLayout.beq`. -/
theorem AdtEnumLayout.beq_iff {a b : AdtEnumLayout} :
    AdtEnumLayout.beq a b = true ↔ a = b := by
  constructor
  · intro h
    cases a with
    | mk id₁ sz₁ al₁ dw₁ ds₁ discs₁ to₁ tw₁ ts₁ vs₁ ve₁ enc₁ =>
      cases b with
      | mk id₂ sz₂ al₂ dw₂ ds₂ discs₂ to₂ tw₂ ts₂ vs₂ ve₂ enc₂ =>
        unfold AdtEnumLayout.beq at h
        dsimp only at h
        have k11 := band_split h
        have k10 := band_split k11.1
        have k9 := band_split k10.1
        have k8 := band_split k9.1
        have k7 := band_split k8.1
        have k6 := band_split k7.1
        have k5 := band_split k6.1
        have k4 := band_split k5.1
        have k3 := band_split k4.1
        have k2 := band_split k3.1
        have k1 := band_split k2.1
        rw [Nat.eq_of_beq_eq_true k1.1, Nat.eq_of_beq_eq_true k1.2,
          Nat.eq_of_beq_eq_true k2.2, IntWidth.beq_iff.mp k3.2,
          eq_of_beq k4.2, natListBeq_iff.mp k5.2, Nat.eq_of_beq_eq_true k6.2,
          IntWidth.beq_iff.mp k7.2, eq_of_beq k8.2,
          Nat.eq_of_beq_eq_true k9.2, Nat.eq_of_beq_eq_true k10.2,
          AdtTagEncoding.beq_iff.mp k11.2]
  · intro h
    subst h
    cases a with
    | mk id sz al dw ds discs to tw ts vs ve enc =>
      unfold AdtEnumLayout.beq
      dsimp only
      rw [Nat.beq_refl, Nat.beq_refl, Nat.beq_refl, IntWidth.beq_iff.mpr rfl,
        beq_self_eq_true, natListBeq_iff.mpr rfl, Nat.beq_refl,
        IntWidth.beq_iff.mpr rfl, beq_self_eq_true, Nat.beq_refl,
        Nat.beq_refl, AdtTagEncoding.beq_iff.mpr rfl]
      rfl

mutual
  /-- Soundness direction of `MirTy.beq`. -/
  theorem mirTy_beq_sound :
      ∀ (t₁ : MirTy), ∀ (t₂ : MirTy), MirTy.beq t₁ t₂ = true → t₁ = t₂
    | .bool => fun t₂ h => by
      cases t₂ <;> first | rfl | cases h
    | .int w₁ s₁ => fun t₂ h => by
      cases t₂ with
      | int w₂ s₂ =>
        change (IntWidth.beq w₁ w₂ && (s₁ == s₂)) = true at h
        cases hw : IntWidth.beq w₁ w₂ with
        | false => rw [hw] at h; cases h
        | true =>
          rw [hw] at h
          rw [IntWidth.beq_iff.mp hw, eq_of_beq h]
      | bool | unit | never | char | ordering | enum _ | tuple _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .unit => fun t₂ h => by
      cases t₂ <;> first | rfl | cases h
    | .never => fun t₂ h => by
      cases t₂ <;> first | rfl | cases h
    | .char => fun t₂ h => by
      cases t₂ <;> first | rfl | cases h
    | .ordering => fun t₂ h => by
      cases t₂ <;> first | rfl | cases h
    | .enum ety₁ => fun t₂ h => by
      cases t₂ with
      | enum ety₂ =>
        change EnumTy.beq ety₁ ety₂ = true at h
        rw [EnumTy.beq_iff.mp h]
      | bool | int _ _ | unit | never | char | ordering | tuple _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .tuple fs₁ => fun t₂ h => by
      cases t₂ with
      | tuple fs₂ =>
        change MirTy.beqList fs₁ fs₂ = true at h
        rw [mirTy_beqList_sound fs₁ fs₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .ref m₁ p₁ => fun t₂ h => by
      cases t₂ with
      | ref m₂ p₂ =>
        change (Mutability.beq m₁ m₂ && MirTy.beq p₁ p₂) = true at h
        cases hm : Mutability.beq m₁ m₂ with
        | false => rw [hm] at h; cases h
        | true =>
          rw [hm] at h
          rw [Mutability.beq_iff.mp hm, mirTy_beq_sound p₁ p₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | rawPtr _ _ | slice _ | str | vec _ | box _ | array _ _ | rangeTo _
      | rangeFrom _ | range _ | option _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .rawPtr m₁ p₁ => fun t₂ h => by
      cases t₂ with
      | rawPtr m₂ p₂ =>
        change (Mutability.beq m₁ m₂ && MirTy.beq p₁ p₂) = true at h
        cases hm : Mutability.beq m₁ m₂ with
        | false => rw [hm] at h; cases h
        | true =>
          rw [hm] at h
          rw [Mutability.beq_iff.mp hm, mirTy_beq_sound p₁ p₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | slice _ | str | vec _ | box _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .slice e₁ => fun t₂ h => by
      cases t₂ with
      | slice e₂ =>
        change MirTy.beq e₁ e₂ = true at h
        rw [mirTy_beq_sound e₁ e₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | str | vec _ | box _ | rangeTo _ | rangeFrom _
      | unsupported | array _ _ | option _ | range _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .vec e₁ => fun t₂ h => by
      cases t₂ with
      | vec e₂ =>
        change MirTy.beq e₁ e₂ = true at h
        rw [mirTy_beq_sound e₁ e₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | box _
      | rangeTo _ | rangeFrom _ | unsupported | array _ _ | option _
      | range _ | str
      | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .box p₁ => fun t₂ h => by
      cases t₂ with
      | box p₂ =>
        change MirTy.beq p₁ p₂ = true at h
        rw [mirTy_beq_sound p₁ p₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | vec _
      | array _ _ | rangeTo _ | rangeFrom _ | range _ | option _
      | unsupported | str | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .str => fun t₂ h => by
      cases t₂ <;> first | rfl | cases h
    | .array e₁ n₁ => fun t₂ h => by
      cases t₂ with
      | array e₂ n₂ =>
        change (Nat.beq n₁ n₂ && MirTy.beq e₁ e₂) = true at h
        cases hn : Nat.beq n₁ n₂ with
        | false => rw [hn] at h; cases h
        | true =>
          rw [hn] at h
          rw [Nat.eq_of_beq_eq_true hn, mirTy_beq_sound e₁ e₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | rangeTo _ | rangeFrom _ | unsupported
      | option _ | range _ | box _ | vec _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .rangeTo e₁ => fun t₂ h => by
      cases t₂ with
      | rangeTo e₂ =>
        change MirTy.beq e₁ e₂ = true at h
        rw [mirTy_beq_sound e₁ e₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeFrom _
      | range _ | option _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .rangeFrom e₁ => fun t₂ h => by
      cases t₂ with
      | rangeFrom e₂ =>
        change MirTy.beq e₁ e₂ = true at h
        rw [mirTy_beq_sound e₁ e₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | range _ | option _
      | unsupported | box _ | vec _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .range e₁ => fun t₂ h => by
      cases t₂ with
      | range e₂ =>
        change MirTy.beq e₁ e₂ = true at h
        rw [mirTy_beq_sound e₁ e₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | vec _ | box _
      | rangeTo _ | rangeFrom _ | option _
      | str | unsupported | array _ _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .option e₁ => fun t₂ h => by
      cases t₂ with
      | option e₂ =>
        change MirTy.beq e₁ e₂ = true at h
        rw [mirTy_beq_sound e₁ e₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | rangeTo _ | rangeFrom _ | range _
      | str | unsupported | array _ _ | box _ | vec _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .struct_ l₁ fs₁ => fun t₂ h => by
      cases t₂ with
      | struct_ l₂ fs₂ =>
        change (StructLayout.beq l₁ l₂ && MirTy.beqList fs₁ fs₂) = true at h
        cases hl : StructLayout.beq l₁ l₂ with
        | false => rw [hl] at h; cases h
        | true =>
          rw [hl] at h
          rw [StructLayout.beq_iff.mp hl, mirTy_beqList_sound fs₁ fs₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | union_ _ _ | str | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .union_ l₁ fs₁ => fun t₂ h => by
      cases t₂ with
      | union_ l₂ fs₂ =>
        change (StructLayout.beq l₁ l₂ && MirTy.beqList fs₁ fs₂) = true at h
        cases hl : StructLayout.beq l₁ l₂ with
        | false => rw [hl] at h; cases h
        | true =>
          rw [hl] at h
          rw [StructLayout.beq_iff.mp hl, mirTy_beqList_sound fs₁ fs₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | str | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | simd _ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .recAdt i₁ d₁ => fun t₂ h => by
      cases t₂ with
      | recAdt i₂ d₂ =>
        change (Nat.beq i₁ i₂ && MirTy.beq d₁ d₂) = true at h
        cases hi : Nat.beq i₁ i₂ with
        | false => rw [hi] at h; cases h
        | true =>
          rw [hi] at h
          rw [Nat.eq_of_beq_eq_true hi, mirTy_beq_sound d₁ d₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | str | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .recSelf i₁ => fun t₂ h => by
      cases t₂ with
      | recSelf i₂ =>
        change Nat.beq i₁ i₂ = true at h
        rw [Nat.eq_of_beq_eq_true h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | str | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .adtEnum l₁ vs₁ => fun t₂ h => by
      cases t₂ with
      | adtEnum l₂ vs₂ =>
        change (AdtEnumLayout.beq l₁ l₂ && MirTy.beqList vs₁ vs₂) = true at h
        cases hl : AdtEnumLayout.beq l₁ l₂ with
        | false => rw [hl] at h; cases h
        | true =>
          rw [hl] at h
          rw [AdtEnumLayout.beq_iff.mp hl, mirTy_beqList_sound vs₁ vs₂ h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | str | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .nonZero w₁ s₁ => fun t₂ h => by
      cases t₂ with
      | nonZero w₂ s₂ =>
        change (IntWidth.beq w₁ w₂ && (s₁ == s₂)) = true at h
        cases hw : IntWidth.beq w₁ w₂ with
        | false => rw [hw] at h; cases h
        | true =>
          rw [hw] at h
          rw [IntWidth.beq_iff.mp hw, eq_of_beq h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | float _ | simd _ _ _ | str | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .float w₁ => fun t₂ h => by
      cases t₂ with
      | float w₂ =>
        change FloatWidth.beq w₁ w₂ = true at h
        cases w₁ <;> cases w₂ <;> first | rfl | cases h
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | simd _ _ _ | str | dynTrait _ | dynMetadata _ | fmtFormatter | union_ _ _ | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .dynTrait tid₁ => fun t₂ h => by
      cases t₂ with
      | dynTrait tid₂ =>
        change Nat.beq tid₁ tid₂ = true at h
        rw [Nat.eq_of_beq_eq_true h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | str | dynMetadata _ | fmtFormatter | union_ _ _ | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .dynMetadata tid₁ => fun t₂ h => by
      cases t₂ with
      | dynMetadata tid₂ =>
        change Nat.beq tid₁ tid₂ = true at h
        rw [Nat.eq_of_beq_eq_true h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _ | union_ _ _ | str | dynTrait _ | fmtFormatter | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .fmtFormatter => fun t₂ h => by
      cases t₂ <;> first | rfl | cases h
    | .simd e₁ n₁ a₁ => fun t₂ h => by
      cases t₂ with
      | simd e₂ n₂ a₂ =>
        change ((SimdElemTy.beq e₁ e₂ && Nat.beq n₁ n₂) && Nat.beq a₁ a₂) = true at h
        cases hEA : (SimdElemTy.beq e₁ e₂ && Nat.beq n₁ n₂) with
        | false => rw [hEA] at h; cases h
        | true =>
          rw [hEA] at h
          have hA : a₁ = a₂ := Nat.eq_of_beq_eq_true h
          cases hE : SimdElemTy.beq e₁ e₂ with
          | false => rw [hE] at hEA; cases hEA
          | true =>
            rw [hE] at hEA
            have hN : n₁ = n₂ := Nat.eq_of_beq_eq_true hEA
            have hElem : e₁ = e₂ := by
              cases e₁ with
              | int w₁ s₁ =>
                cases e₂ with
                | int w₂ s₂ =>
                  change (IntWidth.beq w₁ w₂ && (s₁ == s₂)) = true at hE
                  cases hw : IntWidth.beq w₁ w₂ with
                  | false => rw [hw] at hE; cases hE
                  | true =>
                    rw [hw] at hE
                    rw [IntWidth.beq_iff.mp hw, eq_of_beq hE]
                | float _ => cases hE
              | float w₁ =>
                cases e₂ with
                | int _ _ => cases hE
                | float w₂ =>
                  change FloatWidth.beq w₁ w₂ = true at hE
                  cases w₁ <;> cases w₂ <;> first | rfl | cases hE
            rw [hElem, hN, hA]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | str
      | dynTrait _ | dynMetadata _ | fmtFormatter | union_ _ _ | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .fnDef i₁ => fun t₂ h => by
      cases t₂ with
      | fnDef i₂ =>
        change Nat.beq i₁ i₂ = true at h
        rw [Nat.eq_of_beq_eq_true h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | union_ _ _ | str | dynTrait _ | dynMetadata _ | fmtFormatter | fnPtr _ | simd _ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .fnPtr i₁ => fun t₂ h => by
      cases t₂ with
      | fnPtr i₂ =>
        change Nat.beq i₁ i₂ = true at h
        rw [Nat.eq_of_beq_eq_true h]
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | array _ _ | rangeTo _ | rangeFrom _
      | range _ | option _ | box _ | vec _ | unsupported | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | union_ _ _ | str | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | simd _ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases h
    | .unsafeCell t₁ => fun t₂ h => by
      cases t₂ with
      | unsafeCell t₂' =>
        change MirTy.beq t₁ t₂' = true at h
        rw [mirTy_beq_sound t₁ t₂' h]
      | _ => cases h
    | .atomic t₁ => fun t₂ h => by
      cases t₂ with
      | atomic t₂' =>
        change MirTy.beq t₁ t₂' = true at h
        rw [mirTy_beq_sound t₁ t₂' h]
      | _ => cases h
    | .nonNull t₁ => fun t₂ h => by
      cases t₂ with
      | nonNull t₂' =>
        change MirTy.beq t₁ t₂' = true at h
        rw [mirTy_beq_sound t₁ t₂' h]
      | _ => cases h
    | .unsupported => fun t₂ h => by
      cases t₂ <;> first | rfl | cases h

  /-- Soundness direction of `MirTy.beqList`. -/
  theorem mirTy_beqList_sound :
      ∀ (fs₁ : List MirTy), ∀ (fs₂ : List MirTy),
        MirTy.beqList fs₁ fs₂ = true → fs₁ = fs₂
    | [] => fun fs₂ h => by
      cases fs₂ with
      | nil => rfl
      | cons _ _ => cases h
    | x :: xs => fun fs₂ h => by
      cases fs₂ with
      | nil => cases h
      | cons y ys =>
        change (MirTy.beq x y && MirTy.beqList xs ys) = true at h
        cases hx : MirTy.beq x y with
        | false => rw [hx] at h; cases h
        | true =>
          rw [hx] at h
          rw [mirTy_beq_sound x y hx, mirTy_beqList_sound xs ys h]
end

mutual
  /-- Reflexivity of `MirTy.beq` across the full `MirTy` grammar. -/
  theorem mirTy_beq_refl : ∀ (t : MirTy), MirTy.beq t t = true
    | .bool => rfl
    | .int w s => by
      change (IntWidth.beq w w && (s == s)) = true
      rw [IntWidth.beq_iff.mpr rfl, beq_self_eq_true]
      rfl
    | .unit => rfl
    | .never => rfl
    | .char => rfl
    | .ordering => rfl
    | .enum ety => EnumTy.beq_iff.mpr rfl
    | .tuple fs => mirTy_beqList_refl fs
    | .ref m p => by
      change (Mutability.beq m m && MirTy.beq p p) = true
      rw [Mutability.beq_iff.mpr rfl, mirTy_beq_refl p]
      rfl
    | .rawPtr m p => by
      change (Mutability.beq m m && MirTy.beq p p) = true
      rw [Mutability.beq_iff.mpr rfl, mirTy_beq_refl p]
      rfl
    | .slice e => mirTy_beq_refl e
    | .str => rfl
    | .array e n => by
      change (Nat.beq n n && MirTy.beq e e) = true
      rw [Nat.beq_refl, mirTy_beq_refl e]
      rfl
    | .vec e => mirTy_beq_refl e
    | .box p => mirTy_beq_refl p
    | .rangeTo e => mirTy_beq_refl e
    | .rangeFrom e => mirTy_beq_refl e
    | .range e => mirTy_beq_refl e
    | .option e => mirTy_beq_refl e
    | .struct_ l fs => by
      change (StructLayout.beq l l && MirTy.beqList fs fs) = true
      rw [StructLayout.beq_iff.mpr rfl, mirTy_beqList_refl fs]
      rfl
    | .union_ l fs => by
      change (StructLayout.beq l l && MirTy.beqList fs fs) = true
      rw [StructLayout.beq_iff.mpr rfl, mirTy_beqList_refl fs]
      rfl
    | .recAdt i d => by
      change (Nat.beq i i && MirTy.beq d d) = true
      rw [Nat.beq_refl, mirTy_beq_refl d]
      rfl
    | .recSelf i => Nat.beq_refl i
    | .adtEnum l vs => by
      change (AdtEnumLayout.beq l l && MirTy.beqList vs vs) = true
      rw [AdtEnumLayout.beq_iff.mpr rfl, mirTy_beqList_refl vs]
      rfl
    | .nonZero w s => by
      change (IntWidth.beq w w && (s == s)) = true
      rw [IntWidth.beq_iff.mpr rfl, beq_self_eq_true]
      rfl
    | .float w => by
      change FloatWidth.beq w w = true
      cases w <;> rfl
    | .dynTrait tid => Nat.beq_refl tid
    | .dynMetadata tid => Nat.beq_refl tid
    | .fmtFormatter => rfl
    | .simd e n a => by
      change ((SimdElemTy.beq e e && Nat.beq n n) && Nat.beq a a) = true
      have hE : SimdElemTy.beq e e = true := by
        cases e with
        | int w s =>
          change (IntWidth.beq w w && (s == s)) = true
          rw [IntWidth.beq_iff.mpr rfl, beq_self_eq_true]; rfl
        | float w =>
          change FloatWidth.beq w w = true
          cases w <;> rfl
      rw [hE, Nat.beq_refl, Nat.beq_refl]; rfl
    | .fnDef i => Nat.beq_refl i
    | .fnPtr i => Nat.beq_refl i
    | .unsafeCell inner => mirTy_beq_refl inner
    | .atomic inner => mirTy_beq_refl inner
    | .nonNull pointee => mirTy_beq_refl pointee
    | .unsupported => rfl

  /-- Reflexivity of `MirTy.beqList`. -/
  theorem mirTy_beqList_refl : ∀ (fs : List MirTy), MirTy.beqList fs fs = true
    | [] => rfl
    | x :: xs => by
      change (MirTy.beq x x && MirTy.beqList xs xs) = true
      rw [mirTy_beq_refl x, mirTy_beqList_refl xs]
      rfl
end

/-- Complete structural `beq ↔ =` law across all `MirTy` constructors. -/
theorem MirTy.beq_iff {t₁ t₂ : MirTy} : MirTy.beq t₁ t₂ = true ↔ t₁ = t₂ :=
  ⟨mirTy_beq_sound t₁ t₂, fun h => by subst h; exact mirTy_beq_refl t₁⟩

/-- Master characterization of `checkVal` via `Val.ty?`. -/
theorem checkVal_iff_ty? {v : Val} {ty : MirTy} :
    checkVal v ty = true ↔ v.ty? = some ty := by
  unfold checkVal
  cases hTy : v.ty? with
  | none =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | some vTy =>
    dsimp only
    constructor
    · intro h
      rw [MirTy.beq_iff.mp h]
    · intro h
      injection h with hEq
      subst hEq
      exact MirTy.beq_iff.mpr rfl

/-- A tuple value has, if any, a tuple type: only an overflow pair
`.tuple [.scalar sv, .bool b]` has a type (`Val.ty?`). -/
theorem Val.ty?_tuple_some {fs : List Val} {ty : MirTy}
    (h : (Val.tuple fs).ty? = some ty) : ∃ ts, ty = .tuple ts := by
  cases fs with
  | nil => cases h
  | cons x xs =>
    cases xs with
    | nil => cases x <;> cases h
    | cons y ys =>
      cases ys with
      | cons _ _ => cases x <;> cases y <;> cases h
      | nil =>
        cases x <;> cases y <;> first
          | cases h
          | (dsimp only [Val.ty?] at h
             cases hWf : ScalarVal.wf _ with
             | false => rw [hWf] at h; cases h
             | true =>
               rw [hWf] at h
               injection h with hTy
               exact ⟨_, hTy.symm⟩)

/-- Width- and signedness-parametric `checkVal` introduction for truncated
128-bit scalar payloads across all 12 integer types. -/
theorem checkVal_scalar_truncateBits (w : IntWidth) (s : Bool)
    (x : BitVec 128) :
    checkVal (.scalar ⟨w, s, truncateBits w x⟩) (.int w s) = true := by
  apply checkVal_iff_ty?.mpr
  dsimp only [Val.ty?]
  rw [scalarWf_truncateBits w s x]
  rfl

/-- `u64` specialization of `checkVal_scalar_truncateBits` for 64-bit scalar
proofs. -/
theorem checkVal_u64_truncateBits (x : BitVec 128) :
    checkVal (.scalar ⟨.i64, false, truncateBits .i64 x⟩) (.int .i64 false) =
      true :=
  checkVal_scalar_truncateBits .i64 false x

/-- Any scalar payload bounded by `intWidthModulus w` satisfies `checkVal` at
`(.int w s)`. -/
theorem checkVal_scalar_of_toNat_lt {w : IntWidth} {s : Bool} {x : BitVec 128}
    (h : x.toNat < intWidthModulus w) :
    checkVal (.scalar ⟨w, s, x⟩) (.int w s) = true := by
  rw [← truncateBits_of_toNat_lt h]
  exact checkVal_scalar_truncateBits w s x

/-- Exact inversion and introduction law for `checkVal` at integer types. -/
theorem checkVal_int_iff {v : Val} {w : IntWidth} {s : Bool} :
    checkVal v (.int w s) = true ↔
    ∃ bits : BitVec 128,
      v = .scalar ⟨w, s, bits⟩ ∧ truncateBits w bits = bits := by
  rw [checkVal_iff_ty?]
  constructor
  · intro h
    cases v with
    | scalar sv =>
      cases sv with
      | mk sw ss bits =>
        dsimp only [Val.ty?] at h
        cases hWf : ScalarVal.wf ⟨sw, ss, bits⟩ with
        | false => rw [hWf] at h; cases h
        | true =>
          rw [hWf] at h
          change some (MirTy.int sw ss) = some (MirTy.int w s) at h
          injection h with hTy
          injection hTy with hw hs
          subst hw; subst hs
          exact ⟨bits, rfl, eq_of_beq hWf⟩
    | enumVal ety idx =>
      dsimp only [Val.ty?] at h
      cases hAdm : (enumAdmitted ety && Nat.blt idx ety.discriminants.length)
        <;> rw [hAdm] at h <;> cases h
    | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
    | rangeTo _ | rangeFrom _ | range _ _ | optionVal _
    | bool _ | char _ | ordering _ | unit | array _ | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | tuple _ =>
      let ⟨_, hTs⟩ := Val.ty?_tuple_some h
      cases hTs
  · intro h
    let ⟨bits, hv, hTrunc⟩ := h
    subst hv
    have hWf : ScalarVal.wf ⟨w, s, bits⟩ = true := by
      unfold ScalarVal.wf
      dsimp only
      rw [hTrunc]
      exact beq_self_eq_true bits
    dsimp only [Val.ty?]
    rw [ite_bool_true hWf]

/-- Exact inversion and introduction law for `checkVal` at `.bool`. -/
theorem checkVal_bool_iff {v : Val} :
    checkVal v .bool = true ↔ ∃ b : Bool, v = .bool b := by
  rw [checkVal_iff_ty?]
  constructor
  · intro h
    cases v with
    | bool b => exact ⟨b, rfl⟩
    | scalar sv =>
      dsimp only [Val.ty?] at h
      cases hWf : sv.wf <;> rw [hWf] at h <;> cases h
    | enumVal ety idx =>
      dsimp only [Val.ty?] at h
      cases hAdm : (enumAdmitted ety && Nat.blt idx ety.discriminants.length)
        <;> rw [hAdm] at h <;> cases h
    | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
    | rangeTo _ | rangeFrom _ | range _ _ | optionVal _
    | char _ | ordering _ | unit | array _ | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | tuple _ =>
      let ⟨_, hTs⟩ := Val.ty?_tuple_some h
      cases hTs
  · intro h
    let ⟨b, hb⟩ := h
    subst hb
    rfl

/-- Exact inversion and introduction law for `checkVal` at `.unit`. -/
theorem checkVal_unit_iff {v : Val} :
    checkVal v .unit = true ↔ v = .unit := by
  rw [checkVal_iff_ty?]
  constructor
  · intro h
    cases v with
    | unit => rfl
    | scalar sv =>
      dsimp only [Val.ty?] at h
      cases hWf : sv.wf <;> rw [hWf] at h <;> cases h
    | enumVal ety idx =>
      dsimp only [Val.ty?] at h
      cases hAdm : (enumAdmitted ety && Nat.blt idx ety.discriminants.length)
        <;> rw [hAdm] at h <;> cases h
    | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
    | rangeTo _ | rangeFrom _ | range _ _ | optionVal _
    | bool _ | char _ | ordering _ | array _ | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | tuple _ =>
      let ⟨_, hTs⟩ := Val.ty?_tuple_some h
      cases hTs
  · intro h
    subst h
    rfl

/-- No runtime `Val` inhabits `MirTy.never` (`!`). -/
theorem checkVal_never_false (v : Val) : checkVal v .never = false := by
  cases h : checkVal v .never with
  | false => rfl
  | true =>
    have hTy := checkVal_iff_ty?.mp h
    cases v with
    | scalar sv =>
      dsimp only [Val.ty?] at hTy
      cases hWf : sv.wf <;> rw [hWf] at hTy <;> cases hTy
    | enumVal ety idx =>
      dsimp only [Val.ty?] at hTy
      cases hAdm : (enumAdmitted ety && Nat.blt idx ety.discriminants.length)
        <;> rw [hAdm] at hTy <;> cases hTy
    | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
    | rangeTo _ | rangeFrom _ | range _ _ | optionVal _
    | bool _ | char _ | ordering _ | unit | array _ | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases hTy
    | tuple _ =>
      let ⟨_, hTs⟩ := Val.ty?_tuple_some hTy
      cases hTs

/-- Exact inversion and introduction law for `checkVal` at fieldless `.enum ety`
for arbitrary `EnumTy` and arbitrary variant count `ety.discriminants.length`.
-/
theorem checkVal_enum_iff {v : Val} {ety : EnumTy} :
    checkVal v (.enum ety) = true ↔
    enumAdmitted ety = true ∧
    ∃ idx : Fin ety.discriminants.length, v = .enumVal ety idx.val := by
  rw [checkVal_iff_ty?]
  constructor
  · intro h
    cases v with
    | enumVal ety' var =>
      dsimp only [Val.ty?] at h
      cases hAdm : enumAdmitted ety' with
      | false => rw [hAdm] at h; cases h
      | true =>
        rw [hAdm] at h
        cases hBlt : Nat.blt var ety'.discriminants.length with
        | false => rw [hBlt] at h; cases h
        | true =>
          rw [hBlt] at h
          change some (MirTy.enum ety') = some (MirTy.enum ety) at h
          injection h with hTy
          injection hTy with hEty
          subst hEty
          exact ⟨hAdm, ⟨⟨var, Nat.le_of_ble_eq_true hBlt⟩, rfl⟩⟩
    | scalar sv =>
      dsimp only [Val.ty?] at h
      cases hWf : sv.wf <;> rw [hWf] at h <;> cases h
    | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
    | rangeTo _ | rangeFrom _ | range _ _ | optionVal _
    | bool _ | char _ | ordering _ | unit | array _ | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | tuple _ =>
      let ⟨_, hTs⟩ := Val.ty?_tuple_some h
      cases hTs
  · intro h
    let ⟨hAdm, ⟨idx, hEq⟩⟩ := h
    subst hEq
    have hBlt : Nat.blt idx.val ety.discriminants.length = true :=
      Nat.ble_eq_true_of_le idx.isLt
    dsimp only [Val.ty?]
    rw [hAdm, hBlt]
    rfl

/-- Empty-parameter inversion law for `checkArgsMatch`. -/
theorem checkArgsMatch_nil_iff {args : List Val} :
    checkArgsMatch args [] = true ↔ args = [] := by
  cases args with
  | nil =>
    constructor <;> intro _ <;> rfl
  | cons _ _ =>
    constructor <;> intro h <;> cases h

/-- Cons-parameter peeling law for `checkArgsMatch` at arbitrary arity. -/
theorem checkArgsMatch_cons_iff {args : List Val} {ty : MirTy}
    {tys : List MirTy} :
    checkArgsMatch args (ty :: tys) = true ↔
    ∃ v rest,
      args = v :: rest ∧
      checkVal v ty = true ∧
      checkArgsMatch rest tys = true := by
  cases args with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; let ⟨_, _, hEq, _, _⟩ := h; cases hEq
  | cons v rest =>
    change (checkVal v ty && checkArgsMatch rest tys) = true ↔ _
    constructor
    · intro h
      cases hv : checkVal v ty with
      | false => rw [hv] at h; cases h
      | true =>
        rw [hv] at h
        exact ⟨v, rest, rfl, hv, h⟩
    · intro h
      let ⟨v', rest', hEq, hv, hRest⟩ := h
      injection hEq with hvEq hRestEq
      subst hvEq; subst hRestEq
      rw [hv, hRest]
      rfl

/-- `checkArgsMatch` enforces equal argument and parameter-type lengths. -/
theorem checkArgsMatch_length {args : List Val} {tys : List MirTy}
    (h : checkArgsMatch args tys = true) :
    args.length = tys.length := by
  induction tys generalizing args with
  | nil =>
    rw [checkArgsMatch_nil_iff.mp h]
    rfl
  | cons ty rest ih =>
    let ⟨_, argsRest, hEq, _, hRest⟩ := checkArgsMatch_cons_iff.mp h
    subst hEq
    exact congrArg Nat.succ (ih hRest)

/-- Any parameter type list containing `MirTy.never` admits zero matching
argument lists. -/
theorem not_checkArgsMatch_of_never {args : List Val} {tys : List MirTy}
    (hMem : .never ∈ tys) :
    checkArgsMatch args tys ≠ true := by
  induction hMem generalizing args with
  | head _ =>
    intro h
    let ⟨v, _, _, hv, _⟩ := checkArgsMatch_cons_iff.mp h
    rw [checkVal_never_false v] at hv
    cases hv
  | tail _ _ ih =>
    intro h
    let ⟨_, rest, _, _, hRest⟩ := checkArgsMatch_cons_iff.mp h
    exact ih hRest

/-- Any body with an uninhabited `MirTy.never` parameter has vacuously
uninhabited `ValidEntryArgs`. -/
theorem not_validEntryArgs_of_never {body : Body} {args : List Val}
    (hMem : .never ∈ (body.locals.drop 1).take body.argumentCount) :
    ¬ ValidEntryArgs body args :=
  not_checkArgsMatch_of_never hMem

/-! ### Entry Initialization (`initState`) -/

/-- Single-frame running state in body `defId` (default `0`) with empty
`callerMem` and memory `mem` (default `entryMemory`). -/
@[expose] def mkState (blockIdx stmtIdx : Nat) (locals : List LocalSlot)
    (defId : DefId := 0) (mem : MemoryState := entryMemory) : State :=
  {
    frames := [{
      defId := defId
      blockIdx := blockIdx
      stmtIdx := stmtIdx
      locals := locals
    }]
    callerMem := ⟨[]⟩
    mem := mem
  }

/-- Entry initialization equation for `initState p { args := args }` when the
entry body satisfies `BodyStaticAdmitted` and `ValidEntryArgs`: the entry state
is one frame of body `p.entryDefId` at block `0` and statement `0`, holding the
locals that `initLocalsLoop` builds. -/
theorem initState_eq_ok {p : Program} {body : Body} {args : List Val}
    (h_body : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (h_adm : BodyStaticAdmitted p body = true)
    (h_args : ValidEntryArgs body args) :
    initState p { args := args } =
      .ok (mkState 0 0 (initLocalsLoop body args 0 body.locals)
        p.entryDefId) := by
  unfold BodyStaticAdmitted singleBodyStaticAdmitted at h_adm
  unfold ValidEntryArgs at h_args
  unfold initState mkState
  dsimp only
  rw [h_body]
  dsimp only
  rw [h_args]
  have hAnd : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
    intro a b h; cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩
  let ⟨h1to8, _hNotExt⟩ := hAnd h_adm
  let ⟨h1to7, h8⟩ := hAnd h1to8
  let ⟨h1to6c, h7⟩ := hAnd h1to7
  let ⟨h1to6a, h6⟩ := hAnd h1to6c
  let ⟨h1to5c, h5a⟩ := hAnd h1to6a
  let ⟨h1to5d, h5c⟩ := hAnd h1to5c
  let ⟨h1to5, h5d⟩ := hAnd h1to5d
  let ⟨h1to4, h5⟩ := hAnd h1to5
  let ⟨h1to3, h4⟩ := hAnd h1to4
  let ⟨h1toExt, h3⟩ := hAnd h1to3
  let ⟨h1toId, hExt1⟩ := hAnd h1toExt
  let ⟨h1to2, hid⟩ := hAnd h1toId
  let ⟨h1, h2⟩ := hAnd h1to2
  cases hExte : body.isExternal
  · cases h3e : body.basicBlocks.isEmpty
    · rw [h1, h2, h4, h5, h5d, h5c, h5a, h6, h7, h8]
      rfl
    · rw [h3e] at h3; cases h3
  · rw [hExte] at hExt1; cases hExt1

/-! ### Width- and Signedness-Parametric Operator Adequacy -/

theorem and_isUnchecked_false {b : Bool} {op : BinOp}
    (h : op.isUnchecked = false) : (b && op.isUnchecked) = false := by
  rw [h]
  exact Bool.and_false b

/-- Wrapping binary arithmetic (`.add`, `.sub`, `.mul`) succeeds and produces a
well-typed `Val` across all six `IntWidth`s and both signedness modes. -/
theorem evalBinOp_wrapping_arith_ok {op : BinOp}
    (hOp : op = .add ∨ op = .sub ∨ op = .mul)
    (w : IntWidth) (s : Bool) (b₁ b₂ : BitVec 128) :
    ∃ out : Val,
      evalBinOp op (.scalar ⟨w, s, b₁⟩) (.scalar ⟨w, s, b₂⟩) = .ok out ∧
      checkVal out (.int w s) = true := by
  have hEqW : IntWidth.beq w w = true := IntWidth.beq_iff.mpr rfl
  have hEqS : (s == s) = true := beq_self_eq_true s
  have hGuard : (!(IntWidth.beq w w && (s == s))) = false := by
    rw [hEqW, hEqS]
    rfl
  have hDiv2 :
      (s && false &&
        (decodeScalar ⟨w, s, b₁⟩ == signedMinInt w &&
          decodeScalar ⟨w, s, b₂⟩ == Neg.neg 1)) = false := by
    cases s <;> rfl
  cases hOp with
  | inl hAdd =>
    subst hAdd
    let ⟨sv, lossy, hTr, hw, hs, hWf⟩ :=
      truncateScalar_ok w s
        (decodeScalar ⟨w, s, b₁⟩ + decodeScalar ⟨w, s, b₂⟩)
    refine ⟨.scalar sv, ?_, checkVal_iff_ty?.mpr ?_⟩
    · unfold evalBinOp evalArithOp
      dsimp only
      rw [ite_bool_false (rfl : BinOp.add.isShift = false)]
      rw [ite_bool_false hGuard]
      rw [ite_bool_false hDiv2]
      rw [hTr]
      dsimp only
      exact ite_bool_false (and_isUnchecked_false rfl)
    · dsimp only [Val.ty?]
      rw [hWf, hw, hs]
      rfl
  | inr hRest =>
    cases hRest with
    | inl hSub =>
      subst hSub
      let ⟨sv, lossy, hTr, hw, hs, hWf⟩ :=
        truncateScalar_ok w s
          (decodeScalar ⟨w, s, b₁⟩ - decodeScalar ⟨w, s, b₂⟩)
      refine ⟨.scalar sv, ?_, checkVal_iff_ty?.mpr ?_⟩
      · unfold evalBinOp evalArithOp
        dsimp only
        rw [ite_bool_false (rfl : BinOp.sub.isShift = false)]
        rw [ite_bool_false hGuard]
        rw [ite_bool_false hDiv2]
        rw [hTr]
        dsimp only
        exact ite_bool_false (and_isUnchecked_false rfl)
      · dsimp only [Val.ty?]
        rw [hWf, hw, hs]
        rfl
    | inr hMul =>
      subst hMul
      let ⟨sv, lossy, hTr, hw, hs, hWf⟩ :=
        truncateScalar_ok w s
          (decodeScalar ⟨w, s, b₁⟩ * decodeScalar ⟨w, s, b₂⟩)
      refine ⟨.scalar sv, ?_, checkVal_iff_ty?.mpr ?_⟩
      · unfold evalBinOp evalArithOp
        dsimp only
        rw [ite_bool_false (rfl : BinOp.mul.isShift = false)]
        rw [ite_bool_false hGuard]
        rw [ite_bool_false hDiv2]
        rw [hTr]
        dsimp only
        exact ite_bool_false (and_isUnchecked_false rfl)
      · dsimp only [Val.ty?]
        rw [hWf, hw, hs]
        rfl

/-- Explicit closed-form equation for unsigned wrapping `.add` across all six
`IntWidth` variants. -/
theorem evalBinOp_unsigned_add (w : IntWidth) (b₁ b₂ : BitVec 128) :
    evalBinOp .add (.scalar ⟨w, false, b₁⟩) (.scalar ⟨w, false, b₂⟩) =
      .ok (.scalar ⟨w, false,
        truncateBits w (bvOfInt 128
          (decodeScalar ⟨w, false, b₁⟩ + decodeScalar ⟨w, false, b₂⟩))⟩) := by
  have hGuard : (!(IntWidth.beq w w && (false == false))) = false := by
    rw [IntWidth.beq_iff.mpr rfl]
    rfl
  unfold evalBinOp evalArithOp truncateScalar
  dsimp only
  rw [ite_bool_false (rfl : BinOp.add.isShift = false)]
  rw [ite_bool_false hGuard]
  exact ite_bool_false (and_isUnchecked_false rfl)

/-- Bitwise binary operators (`.bitAnd`, `.bitOr`, `.bitXor`) succeed and
produce a well-typed `Val` across all six `IntWidth`s and both signednesses. -/
theorem evalBinOp_bitwise_ok {op : BinOp}
    (hOp : op = .bitAnd ∨ op = .bitOr ∨ op = .bitXor)
    (w : IntWidth) (s : Bool) (b₁ b₂ : BitVec 128) :
    ∃ out : Val,
      evalBinOp op (.scalar ⟨w, s, b₁⟩) (.scalar ⟨w, s, b₂⟩) = .ok out ∧
      checkVal out (.int w s) = true := by
  have hEqW : IntWidth.beq w w = true := IntWidth.beq_iff.mpr rfl
  have hEqS : (s == s) = true := beq_self_eq_true s
  cases hOp with
  | inl hAnd =>
    subst hAnd
    unfold evalBinOp
    dsimp only [BinOp.isShift]
    rw [hEqW, hEqS]
    exact ⟨_, rfl,
      checkVal_scalar_truncateBits w s
        (bvAnd (truncateBits w b₁) (truncateBits w b₂))⟩
  | inr hRest =>
    cases hRest with
    | inl hOr =>
      subst hOr
      unfold evalBinOp
      dsimp only [BinOp.isShift]
      rw [hEqW, hEqS]
      exact ⟨_, rfl,
        checkVal_scalar_truncateBits w s
          (bvOr (truncateBits w b₁) (truncateBits w b₂))⟩
    | inr hXor =>
      subst hXor
      unfold evalBinOp
      dsimp only [BinOp.isShift]
      rw [hEqW, hEqS]
      exact ⟨_, rfl,
        checkVal_scalar_truncateBits w s
          (bvXor (truncateBits w b₁) (truncateBits w b₂))⟩

/-- Wrapping shifts (`.shl`, `.shr`) succeed and produce a well-typed `Val` for
any LHS `(w, s)` and any RHS `(rw, rs)`. -/
theorem evalBinOp_wrapping_shift_ok {op : BinOp}
    (hOp : op = .shl ∨ op = .shr)
    (w rw : IntWidth) (s rs : Bool) (b₁ b₂ : BitVec 128) :
    ∃ out : Val,
      evalBinOp op (.scalar ⟨w, s, b₁⟩) (.scalar ⟨rw, rs, b₂⟩) = .ok out ∧
      checkVal out (.int w s) = true := by
  cases hOp with
  | inl hShl =>
    subst hShl
    let ⟨sv, _, hTr, hw, hs, hWf⟩ :=
      truncateScalar_ok w s
        (intShiftLeft (decodeScalar ⟨w, s, b₁⟩)
          (intEmod (decodeScalar ⟨rw, rs, b₂⟩) (Int.ofNat w.bitWidth)).toNat)
    refine ⟨.scalar sv, ?_, checkVal_iff_ty?.mpr ?_⟩
    · unfold evalBinOp evalShiftOp
      dsimp only
      rw [ite_bool_true (rfl : BinOp.shl.isShift = true)]
      rw [hTr]
      dsimp only
      exact ite_bool_false (and_isUnchecked_false rfl)
    · dsimp only [Val.ty?]
      rw [hWf, hw, hs]
      rfl
  | inr hShr =>
    subst hShr
    let ⟨sv, _, hTr, hw, hs, hWf⟩ :=
      truncateScalar_ok w s
        (intShiftRight (decodeScalar ⟨w, s, b₁⟩)
          (intEmod (decodeScalar ⟨rw, rs, b₂⟩) (Int.ofNat w.bitWidth)).toNat)
    refine ⟨.scalar sv, ?_, checkVal_iff_ty?.mpr ?_⟩
    · unfold evalBinOp evalShiftOp
      dsimp only
      rw [ite_bool_true (rfl : BinOp.shr.isShift = true)]
      rw [hTr]
      dsimp only
      exact ite_bool_false (and_isUnchecked_false rfl)
    · dsimp only [Val.ty?]
      rw [hWf, hw, hs]
      rfl

/-- Scalar comparisons (`.eq`, `.ne`, `.lt`, `.le`, `.gt`, `.ge`) succeed and
produce a `.bool` value across all six `IntWidth`s and both signedness modes. -/
theorem evalBinOp_cmp_ok {op : BinOp}
    (hOp : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    (w : IntWidth) (s : Bool) (b₁ b₂ : BitVec 128) :
    ∃ b : Bool,
      evalBinOp op (.scalar ⟨w, s, b₁⟩) (.scalar ⟨w, s, b₂⟩) = .ok (.bool b) :=
  by
  have hEqW : IntWidth.beq w w = true := IntWidth.beq_iff.mpr rfl
  have hEqS : (s == s) = true := beq_self_eq_true s
  cases hOp with
  | inl h =>
    subst h; unfold evalBinOp; dsimp only [BinOp.isShift]
    rw [hEqW, hEqS]; exact ⟨_, rfl⟩
  | inr h => cases h with
    | inl h =>
      subst h; unfold evalBinOp; dsimp only [BinOp.isShift]
      rw [hEqW, hEqS]; exact ⟨_, rfl⟩
    | inr h => cases h with
      | inl h =>
        subst h; unfold evalBinOp; dsimp only [BinOp.isShift]
        rw [hEqW, hEqS]; exact ⟨_, rfl⟩
      | inr h => cases h with
        | inl h =>
          subst h; unfold evalBinOp; dsimp only [BinOp.isShift]
          rw [hEqW, hEqS]; exact ⟨_, rfl⟩
        | inr h => cases h with
          | inl h =>
            subst h; unfold evalBinOp; dsimp only [BinOp.isShift]
            rw [hEqW, hEqS]; exact ⟨_, rfl⟩
          | inr h =>
            subst h; unfold evalBinOp; dsimp only [BinOp.isShift]
            rw [hEqW, hEqS]; exact ⟨_, rfl⟩

/-- `UnOp.not` on scalars succeeds and preserves `checkVal` across all six
`IntWidth`s and both signedness modes. -/
theorem evalUnOp_not_scalar_ok (w : IntWidth) (s : Bool) (b : BitVec 128) :
    ∃ out : Val,
      evalUnOp .not (.scalar ⟨w, s, b⟩) = .ok out ∧
      checkVal out (.int w s) = true := by
  unfold evalUnOp
  dsimp only
  let ⟨sv, _, hTr, hw, hs, hWf⟩ :=
    truncateScalar_ok w s (intNot (decodeScalar ⟨w, s, b⟩))
  rw [hTr]
  refine ⟨.scalar sv, rfl, checkVal_iff_ty?.mpr ?_⟩
  dsimp only [Val.ty?]
  rw [hWf, hw, hs]
  rfl

/-- Signed `UnOp.neg` succeeds and preserves `checkVal` across all six
`IntWidth`s (including wrapping `-INT_MIN == INT_MIN`). -/
theorem evalUnOp_signed_neg_ok (w : IntWidth) (b : BitVec 128) :
    ∃ out : Val,
      evalUnOp .neg (.scalar ⟨w, true, b⟩) = .ok out ∧
      checkVal out (.int w true) = true := by
  unfold evalUnOp
  dsimp only
  let ⟨sv, _, hTr, hw, hs, hWf⟩ :=
    truncateScalar_ok w true (Neg.neg (decodeScalar ⟨w, true, b⟩))
  rw [hTr]
  refine ⟨.scalar sv, rfl, checkVal_iff_ty?.mpr ?_⟩
  dsimp only [Val.ty?]
  rw [hWf, hw, hs]
  rfl

/-! ### Compositional Multi-Body Crate Dispatch -/

/-- Right-nested conjunction of `BodyVerified` obligations for a slice of
`p.bodies` starting at `DefId` index `idx`. Reduces definitionally on concrete
body lists without manual `Nat` index splitting or `Option.some.inj`.

The definition folds over the list with `List.foldr` instead of recursing by
pattern matching: equation-compiler recursion makes Lean emit an `unsafe`
`BodiesVerified._unsafe_rec` helper even for a `Prop`, and `anneal-audit`
rejects every `unsafe` constant. -/
@[expose] def BodiesVerified (p : Program) (specs : Specs) (idx : Nat)
    (bs : List Body) : Prop :=
  bs.foldr
    (fun body ih curIdx =>
      BodyVerified p curIdx body (specs.safety body.identity) ∧
      ih (curIdx + 1))
    (fun _ => True)
    idx

/-- Soundness of `BodiesVerified`: discharges the universal `getElem? p.bodies`
body-verification obligation in `ProgramVerified` (`CrateTheorem` /
`UnitTheorem`). -/
theorem bodiesVerified_getElem {p : Program} {specs : Specs} :
    ∀ {idx : Nat} {bs : List Body},
      BodiesVerified p specs idx bs →
      ∀ (k : Nat) (b : Body),
        Trusted.MirSemantics.getElem? bs k = some b →
        BodyVerified p (idx + k) b (specs.safety b.identity)
  | _, [], _, _, _, hGet => by cases hGet
  | idx, b₀ :: rest, hBs, 0, b, hGet => by
    injection hGet with hEq
    subst hEq
    rw [Nat.add_zero]
    exact hBs.1
  | idx, _ :: rest, hBs, k + 1, b, hGet => by
    have hSub := bodiesVerified_getElem hBs.2 k b hGet
    have hIdx : idx + 1 + k = idx + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [← hIdx]
    exact hSub

end Anneal.MirWp

end
