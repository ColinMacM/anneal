-- anneal-trust-tier: candidate:mir_semantics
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
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirAst.TargetProfile
public import Trusted.MirModel
public import Trusted.MirSemantics

@[expose] public section

namespace Anneal.Generics

open Trusted.MirAst Trusted.MirSemantics

/-!
# Symbolic Type Predicates, `repr` Layouts, and Type Lemmas
(`Anneal.Generics.SymTy`)

Zero-TCB (`theory/`) symbolic-type library over closed `Trusted.MirAst` and
`Trusted.MirSemantics` queries for universal generic proofs:

1. **Built-in bound predicates (`copyOkV2`, `sizedV2`):** Structural `0`-TCB
   predicates mapping `T : Copy` and `T : Sized` bounds into hypotheses over
   `MirTy` (excluding `&mut`, `Box`, `Vec`, owned recursive ADTs, and
   `Range`/`RangeFrom` from `copyOkV2`, while checking `RangeTo<T>` via `T`).
2. **`repr` layout hypotheses (`reprCLayout`, `ReprTransparentOk`,
   `dstLayoutOf`):** Functional `0`-TCB layout calculators over
   `TargetLayoutProfile` for `#[repr(C)]`, `#[repr(C, packed(N))]`,
   `#[repr(C, align(N))]`, `#[repr(transparent)]`, and `KnownLayout::LAYOUT`.
3. **Symbolic `MirTy` lemmas & canaries:** `layoutOfTyV2` and
   `isSupportedV2LocalTy` inversion lemmas, plus kernel-checked positive and
   negative `copyOkV2` and `reprCLayout` canaries.
-/

/-! ## 1. Built-In Bound Predicates (`copyOkV2`, `sizedV2`) -/

mutual
  /-- Zero-TCB `Copy`-compatibility predicate on `MirTy`: `true` for scalars,
  `char`, `bool`, fieldless enums, shared references, raw pointers, and arrays,
  tuples, `Option`s, `RangeTo`s, structs, and payload enums whose components
  satisfy `copyOkV2`; `false` for `&mut`, `Box`, `Vec`, `Range`/`RangeFrom`,
  `.recAdt`, `.recSelf`, unsized `.slice`/`.str`, and `.unsupported`. -/
  noncomputable def copyOkV2 : MirTy → Bool
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _
    | .unit
    | .never
    | .char
    | .ordering
    | .enum _
    | .dynMetadata _
    | .fnDef _
    | .fnPtr _ => true
    | .ref .shared _ | .rawPtr _ _ => true
    | .ref .mut _ => false
    | .array elem _ => copyOkV2 elem
    | .tuple fs => copyOkListV2 fs
    | .option inner => copyOkV2 inner
    | .rangeTo elem => copyOkV2 elem
    | .struct_ _ fs => copyOkListV2 fs
    | .union_ _ fs => copyOkListV2 fs
    | .adtEnum _ vs => copyOkListV2 vs
    | .vec _ | .box _ | .recAdt _ _ | .recSelf _ => false
    | .rangeFrom _ | .range _ => false
    | .slice _ | .str | .dynTrait _ | .fmtFormatter | .unsafeCell _ | .atomic _ | .unsupported => false

  /-- Elementwise `copyOkV2` across a list of field or variant types. -/
  noncomputable def copyOkListV2 : List MirTy → Bool
    | [] => true
    | t :: ts => copyOkV2 t && copyOkListV2 ts
end

/-- Zero-TCB `Sized`-compatibility predicate on `MirTy`: `ty` is not unsized
(`.slice` / `.str`) and has a finite `layoutOfTyV2`. -/
noncomputable def sizedV2 (ty : MirTy) : Bool :=
  !isUnsizedTy ty && (layoutOfTyV2 ty).isSome

/-! ## 2. `repr(C)` and `repr(transparent)` Layout Hypotheses -/

/-- `#[repr(C)]` modifier kind for generic struct layout hypotheses. -/
inductive ReprCKind where
  | plain
  | packed (alignBytes : Nat)
  | align (alignBytes : Nat)

/-- Round `n` up to a positive alignment `a` (returns `n` if `a = 0`). -/
def alignUp (n a : Nat) : Nat :=
  if Nat.beq a 0 then n
  else
    let rem := Nat.mod n a
    if Nat.beq rem 0 then n else n + (a - rem)

/-- Integer base-2 logarithm floor for positive powers of 2 (`1 -> 0`,
`2 -> 1`, `4 -> 2`, ...), bounded by fuel `30` (`alignLog2 ≤ 29`). -/
noncomputable def log2Bounded : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.ble n 1 then 0
    else 1 + log2Bounded fuel (Nat.div n 2)

/-- Whether `n` is a positive power of 2 up to `2^29` (`alignLog2 ≤ 29`). -/
noncomputable def isValidAlignBytes (n : Nat) : Bool :=
  Nat.blt 0 n && Nat.ble n (Nat.pow 2 29) &&
    Nat.beq (Nat.pow 2 (log2Bounded 30 n)) n

/-- Compute `(size, alignLog2, fieldOffsets)` for a `#[repr(C)]` struct under
`profile : TargetLayoutProfile`, `kind : ReprCKind`, and ordered field layouts.
Mirrors `rustc_abi::LayoutCalculator::univariant` for `StructKind::AlwaysSized`
with `ReprOptions::c()`. -/
noncomputable def reprCLayoutGo (packedCapLog2? : Option Nat)
    (minAlignLog2 : Nat) :
    Nat → Nat → List LayoutData → Nat × Nat × List Nat
  | curOff, maxAlignLog2, [] =>
    let finalAlignLog2 := Nat.max maxAlignLog2 minAlignLog2
    let finalSize := alignUp curOff (Nat.pow 2 finalAlignLog2)
    (finalSize, finalAlignLog2, [])
  | curOff, maxAlignLog2, f :: rest =>
    let effAlignLog2 :=
      match packedCapLog2? with
      | none => f.alignLog2
      | some cap => Nat.min f.alignLog2 cap
    let fOff := alignUp curOff (Nat.pow 2 effAlignLog2)
    let nextOff := fOff + f.size
    let nextMax := Nat.max maxAlignLog2 effAlignLog2
    let (sz, al, offs) :=
      reprCLayoutGo packedCapLog2? minAlignLog2 nextOff nextMax rest
    (sz, al, fOff :: offs)

/-- Exclusive object-size bound by target pointer width (`2^31` on 32-bit
targets, `structSizeBound = 2^61` on 64-bit targets). -/
noncomputable def targetObjSizeBound : PtrWidth → Nat
  | .p32 => Nat.pow 2 31
  | .p64 => structSizeBound

/-- Functional `0`-TCB `#[repr(C)]` layout hypothesis over
`TargetLayoutProfile` and `ReprCKind`, producing `Option StructLayout` with
struct `id`. Returns `none` if `profile` is invalid, any field exceeds
`profile.maxAlignLog2`, `packed(N)` / `align(N)` has an invalid alignment or
exceeds `profile.maxAlignLog2`, or the resulting size exceeds
`targetObjSizeBound profile.ptrWidth`. -/
noncomputable def reprCLayout (profile : TargetLayoutProfile) (kind : ReprCKind)
    (id : Nat) (fields : List LayoutData) : Option StructLayout :=
  if !validTargetLayoutProfile profile ||
      !fields.all (fun f => Nat.ble f.alignLog2 profile.maxAlignLog2) then
    none
  else
    let aggLog2 := profile.aligns.aggregateAlignLog2
    let sizeBound := targetObjSizeBound profile.ptrWidth
    match kind with
    | .plain =>
      let (sz, al, offs) := reprCLayoutGo none aggLog2 0 0 fields
      if Nat.blt sz sizeBound then
        some { id := id, size := sz, alignLog2 := al, fieldOffsets := offs }
      else none
    | .packed n =>
      if !isValidAlignBytes n then none
      else
        let capLog2 := log2Bounded 30 n
        if !Nat.ble capLog2 profile.maxAlignLog2 then none
        else
          let minLog2 := profile.aligns.i8AlignLog2
          let (sz, al, offs) :=
            reprCLayoutGo (some capLog2) minLog2 0 0 fields
          if Nat.blt sz sizeBound then
            some { id := id, size := sz, alignLog2 := al, fieldOffsets := offs }
          else none
    | .align n =>
      if !isValidAlignBytes n then none
      else
        let reqLog2 := log2Bounded 30 n
        if !Nat.ble reqLog2 profile.maxAlignLog2 then none
        else
          let minLog2 := Nat.max aggLog2 reqLog2
          let (sz, al, offs) := reprCLayoutGo none minLog2 0 0 fields
          if Nat.blt sz sizeBound then
            some { id := id, size := sz, alignLog2 := al, fieldOffsets := offs }
          else none

/-- Predicate classifying a 1-ZST field layout (`size = 0` and alignment 1). -/
def is1ZstLayout (l : LayoutData) : Bool :=
  Nat.beq l.size 0 && Nat.beq l.alignLog2 0

/-- `#[repr(transparent)]` hypothesis over `StructLayout` and field layouts:
`sl.fieldOffsets.length = fields.length`, every field offset lies within
`sl.size` (`off ≤ sl.size`, constraining 1-ZST fields too), and either all
fields are 1-ZSTs with `sl.size = 0 ∧ sl.alignLog2 = 0`, or there is a unique
non-1-ZST field at index `idx` (with every other field `j ≠ idx` a 1-ZST)
whose offset is `0` and whose `(size, alignLog2)` equals
`(sl.size, sl.alignLog2)`. -/
def ReprTransparentOk (fields : List LayoutData) (sl : StructLayout) : Prop :=
  sl.fieldOffsets.length = fields.length ∧
  (∀ (j off : Nat),
    Trusted.MirSemantics.getElem? sl.fieldOffsets j = some off →
    off ≤ sl.size) ∧
  ((fields.all is1ZstLayout = true ∧ sl.size = 0 ∧ sl.alignLog2 = 0) ∨
   (∃ (idx : Nat) (nonZst : LayoutData),
     Trusted.MirSemantics.getElem? fields idx = some nonZst ∧
     is1ZstLayout nonZst = false ∧
     (∀ (j : Nat) (f : LayoutData),
       j ≠ idx →
       Trusted.MirSemantics.getElem? fields j = some f →
       is1ZstLayout f = true) ∧
     Trusted.MirSemantics.getElem? sl.fieldOffsets idx = some 0 ∧
     sl.size = nonZst.size ∧
     sl.alignLog2 = nonZst.alignLog2))

/-- Zero-TCB `KnownLayout::LAYOUT` pair `(size, alignBytes)` for a sized
type `ty`. -/
noncomputable def dstLayoutOf (ty : MirTy) : Option (Nat × Nat) :=
  match layoutOfTyV2 ty with
  | none => none
  | some lay => some (lay.size, Nat.pow 2 lay.alignLog2)

/-! ## 3. Symbolic Type Inversion Lemmas -/

/-- `layoutOfTyV2` on `.bool` is `some ⟨1, 0⟩`. -/
theorem layoutOfTyV2_bool : layoutOfTyV2 .bool = some ⟨1, 0⟩ := rfl

/-- `layoutOfTyV2` on `.unit` is `some ⟨0, 0⟩`. -/
theorem layoutOfTyV2_unit : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl

/-- `layoutOfTyV2` on `.int w s` is `some (intLayout w)`. -/
theorem layoutOfTyV2_int (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (.int w s) = some (intLayout w) := rfl

/-- `layoutOfTyV2` on a sized shared or mutable reference is `some ⟨8, 3⟩`. -/
theorem layoutOfTyV2_ref_sized (m : Mutability) (pt : MirTy)
    (hSized : isUnsizedTy pt = false) :
    layoutOfTyV2 (.ref m pt) = some ⟨8, 3⟩ := by
  unfold layoutOfTyV2
  cases pt <;> first
    | rfl
    | (dsimp [isUnsizedTy] at hSized; cases hSized)

/-- `layoutOfTyV2` on a sized raw pointer is `some ⟨8, 3⟩`. -/
theorem layoutOfTyV2_rawPtr_sized (m : Mutability) (pt : MirTy)
    (hSized : isUnsizedTy pt = false) :
    layoutOfTyV2 (.rawPtr m pt) = some ⟨8, 3⟩ := by
  unfold layoutOfTyV2
  cases pt <;> first
    | rfl
    | (dsimp [isUnsizedTy] at hSized; cases hSized)

/-- `layoutOfTyV2` on an array `[T; n]` maps `layoutOfArrayV2 T`. -/
theorem layoutOfTyV2_array (elem : MirTy) (len : Nat) :
    layoutOfTyV2 (.array elem len) =
      match layoutOfArrayV2 elem with
      | none => none
      | some elemLay => some ⟨len * elemLay.size, elemLay.alignLog2⟩ := rfl

/-- `isSupportedV2LocalTy` accepts booleans, integers, and `()`. -/
theorem isSupportedV2LocalTy_primitives (w : IntWidth) (s : Bool) :
    isSupportedV2LocalTy .bool = true ∧
    isSupportedV2LocalTy (.int w s) = true ∧
    isSupportedV2LocalTy .unit = true :=
  ⟨rfl, rfl, rfl⟩

/-- `copyOkV2` excludes mutable references. -/
theorem copyOkV2_mut_ref_false (pt : MirTy) :
    copyOkV2 (.ref .mut pt) = false := rfl

/-- `copyOkV2` excludes `Box<T>`. -/
theorem copyOkV2_box_false (pt : MirTy) :
    copyOkV2 (.box pt) = false := rfl

/-- `copyOkV2` excludes `Vec<T>`. -/
theorem copyOkV2_vec_false (elem : MirTy) :
    copyOkV2 (.vec elem) = false := rfl

/-- `copyOkV2` excludes `Range<T>`. -/
theorem copyOkV2_range_false (elem : MirTy) :
    copyOkV2 (.range elem) = false := rfl

/-- `copyOkV2` accepts all integer widths and signednesses. -/
theorem copyOkV2_int_true (w : IntWidth) (s : Bool) :
    copyOkV2 (.int w s) = true := rfl

/-- `copyOkV2` accepts all shared references `&T`. -/
theorem copyOkV2_shared_ref_true (pt : MirTy) :
    copyOkV2 (.ref .shared pt) = true := rfl

/-- `copyOkV2` accepts all raw pointers `*const T` / `*mut T`. -/
theorem copyOkV2_rawPtr_true (m : Mutability) (pt : MirTy) :
    copyOkV2 (.rawPtr m pt) = true := rfl

/-- On any ref-free, handle-free value `v` of type `ty`, `refsValidInMem m ty v`
reduces to `true`, confirming that `.useRetag` and `.use` coincide on such
types. -/
theorem refsValidInMem_of_noRef_noHandle (m : MemoryState) (v : Val) :
    (∀ w s, refsValidInMem m (.int w s) v = true) ∧
    refsValidInMem m .bool v = true ∧
    refsValidInMem m .unit v = true ∧
    refsValidInMem m .char v = true ∧
    refsValidInMem m .ordering v = true := by
  refine ⟨fun w s => ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold refsValidInMem; rfl)

/-! ## 4. Kernel-Checked `copyOkV2` and `reprCLayout` Canaries -/

/-- Positive `copyOkV2` canaries (`u32`, `&i32`, `(u8, u16)`,
`RangeTo<usize>`). -/
theorem canary_copyOkV2_positives :
    copyOkV2 (.int .i32 false) = true ∧
    copyOkV2 (.ref .shared (.int .i32 true)) = true ∧
    copyOkV2 (.tuple [.int .i8 false, .int .i16 false]) = true ∧
    copyOkV2 (.rangeTo (.int .isize false)) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative `copyOkV2` canaries (`&mut i32`, `Box<i32>`, `Range<usize>`,
`RangeFrom<usize>`, `RangeTo<Box<u8>>`). -/
theorem canary_copyOkV2_negatives :
    copyOkV2 (.ref .mut (.int .i32 true)) = false ∧
    copyOkV2 (.box (.int .i32 true)) = false ∧
    copyOkV2 (.range (.int .isize false)) = false ∧
    copyOkV2 (.rangeFrom (.int .isize false)) = false ∧
    copyOkV2 (.rangeTo (.box (.int .i8 false))) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Sample 64-bit little-endian `TargetLayoutProfile` for `reprCLayout`
checks. -/
def x86_64Profile : TargetLayoutProfile := {
  ptrWidth := .p64
  endian := .little
  aligns := {
    i8AlignLog2 := 0
    i16AlignLog2 := 1
    i32AlignLog2 := 2
    i64AlignLog2 := 3
    i128AlignLog2 := 4
    ptrAlignLog2 := 3
    aggregateAlignLog2 := 0
  }
  vecLayout := { capWordIdx := 0, ptrWordIdx := 1, lenWordIdx := 2 }
  maxAlignLog2 := 29
}

/-- Positive `repr(C)` layout canary: `{ u8, u64 }` has size 16, alignLog2 3,
offsets `[0, 8]`. -/
theorem canary_reprC_u8_u64 :
    reprCLayout x86_64Profile .plain 1 [⟨1, 0⟩, ⟨8, 3⟩] =
      some { id := 1, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] } :=
  rfl

/-- Positive `repr(C, packed(1))` canary (`Unalign<u64>`): size 8, alignLog2 0,
offsets `[0]`. -/
theorem canary_reprC_packed_u64 :
    reprCLayout x86_64Profile (.packed 1) 2 [⟨8, 3⟩] =
      some { id := 2, size := 8, alignLog2 := 0, fieldOffsets := [0] } :=
  rfl

/-- Positive `repr(C, packed(2))` canary (`{ u8, u64 }`): size 10, alignLog2 1,
offsets `[0, 2]`. -/
theorem canary_reprC_packed2_u8_u64 :
    reprCLayout x86_64Profile (.packed 2) 3 [⟨1, 0⟩, ⟨8, 3⟩] =
      some { id := 3, size := 10, alignLog2 := 1, fieldOffsets := [0, 2] } :=
  rfl

/-- Positive `repr(C, align(16))` canary (`{ u8 }`): size 16, alignLog2 4,
offsets `[0]`. -/
theorem canary_reprC_align16_u8 :
    reprCLayout x86_64Profile (.align 16) 4 [⟨1, 0⟩] =
      some { id := 4, size := 16, alignLog2 := 4, fieldOffsets := [0] } :=
  rfl

/-- Negative canary: `reprCLayout` rejects non-power-of-two `packed(3)`. -/
theorem canary_reprC_packed3_rejected :
    reprCLayout x86_64Profile (.packed 3) 5 [⟨8, 3⟩] = none :=
  rfl

/-- Negative canary: `reprCLayout` on a valid `.p32` profile admits
`2^31 - 1` bytes and rejects structs `≥ 2^31` bytes. -/
theorem canary_reprC_p32_oversize_rejected :
    let prof : TargetLayoutProfile := {
      x86_64Profile with
      ptrWidth := .p32
      aligns := { x86_64Profile.aligns with ptrAlignLog2 := 2 }
    }
    validTargetLayoutProfile prof = true ∧
    reprCLayout prof .plain 6 [⟨Nat.pow 2 31 - 1, 0⟩] =
      some {
        id := 6, size := Nat.pow 2 31 - 1, alignLog2 := 0, fieldOffsets := [0]
      } ∧
    reprCLayout prof .plain 6 [⟨Nat.pow 2 31, 0⟩] = none :=
  ⟨rfl, rfl, rfl⟩

/-- Negative canary: `reprCLayout` on a valid `maxAlignLog2 = 3` profile admits
`.packed 8` and rejects `.packed 16` exceeding `profile.maxAlignLog2`. -/
theorem canary_reprC_packed_exceeds_maxAlign_rejected :
    let prof : TargetLayoutProfile := {
      x86_64Profile with
      maxAlignLog2 := 3
      aligns := { x86_64Profile.aligns with i128AlignLog2 := 3 }
    }
    validTargetLayoutProfile prof = true ∧
    reprCLayout prof (.packed 8) 7 [⟨1, 0⟩] =
      some { id := 7, size := 1, alignLog2 := 0, fieldOffsets := [0] } ∧
    reprCLayout prof (.packed 16) 7 [⟨1, 0⟩] = none :=
  ⟨rfl, rfl, rfl⟩

/-- Negative canary: `reprCLayout` rejects any field whose `alignLog2` exceeds
`profile.maxAlignLog2` across `.plain`, `.packed`, and `.align` (including
`alignLog2 > 29` on `x86_64Profile` and `alignLog2 = 4 > 3` on a
`maxAlignLog2 = 3` profile), as well as `.align 16` exceeding
`maxAlignLog2 = 3`. -/
theorem canary_reprC_field_exceeds_maxAlign_rejected :
    let prof : TargetLayoutProfile := {
      x86_64Profile with
      maxAlignLog2 := 3
      aligns := { x86_64Profile.aligns with i128AlignLog2 := 3 }
    }
    validTargetLayoutProfile prof = true ∧
    reprCLayout prof (.packed 1) 9 [⟨16, 4⟩] = none ∧
    reprCLayout prof .plain 9 [⟨16, 4⟩] = none ∧
    reprCLayout prof (.align 8) 9 [⟨16, 4⟩] = none ∧
    reprCLayout prof (.align 16) 9 [⟨1, 0⟩] = none ∧
    reprCLayout x86_64Profile (.packed 1) 10 [⟨0, 30⟩] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative canary: `ReprTransparentOk` rejects a multi-field struct with two
non-1-ZST fields `[⟨4, 2⟩, ⟨8, 3⟩]`. -/
theorem canary_reprTransparent_two_nonZst_rejected :
    ¬ ReprTransparentOk [⟨4, 2⟩, ⟨8, 3⟩]
      { id := 1, size := 4, alignLog2 := 2, fieldOffsets := [0, 0] } := by
  intro h
  cases h.2.2 with
  | inl hZst =>
    have hAll := hZst.1
    change false = true at hAll
    nomatch hAll
  | inr hEx =>
    cases hEx with
    | intro idx hIdx =>
      cases hIdx with
      | intro nonZst hBody =>
        have hUniq := hBody.2.2.1
        cases idx with
        | zero =>
          have h1 := hUniq 1 ⟨8, 3⟩ (by intro hEq; nomatch hEq) rfl
          change false = true at h1
          nomatch h1
        | succ k =>
          have h0 := hUniq 0 ⟨4, 2⟩ (by intro hEq; nomatch hEq) rfl
          change false = true at h0
          nomatch h0

/-- Regression canary: `.packed 4` uses `profile.aligns.i8AlignLog2` (`0`),
not `aggregateAlignLog2` (`2`), yielding size `1` and `alignLog2 = 0`. -/
theorem canary_reprC_packed_ignores_aggregateAlign :
    let prof : TargetLayoutProfile := {
      x86_64Profile with
      aligns := { x86_64Profile.aligns with aggregateAlignLog2 := 2 }
    }
    reprCLayout prof (.packed 4) 8 [⟨1, 0⟩] =
      some { id := 8, size := 1, alignLog2 := 0, fieldOffsets := [0] } :=
  rfl

/-- Negative canary: `ReprTransparentOk` rejects out-of-bounds 1-ZST offsets
(`999 > size`) on both all-ZST and mixed structs. -/
theorem canary_reprTransparent_oob_zst_offset_rejected :
    ¬ ReprTransparentOk [⟨0, 0⟩]
      { id := 2, size := 0, alignLog2 := 0, fieldOffsets := [999] } ∧
    ¬ ReprTransparentOk [⟨4, 2⟩, ⟨0, 0⟩]
      { id := 3, size := 4, alignLog2 := 2, fieldOffsets := [0, 999] } := by
  refine ⟨?_, ?_⟩
  · intro h
    have hOff := h.2.1 0 999 rfl
    have hFalse : ¬ (999 ≤ 0) := by decide
    exact hFalse hOff
  · intro h
    have hOff := h.2.1 1 999 rfl
    have hFalse : ¬ (999 ≤ 4) := by decide
    exact hFalse hOff

end Anneal.Generics

end
