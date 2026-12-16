-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Stdlib.Common
public import Anneal.Stdlib.Convert

public section

namespace Anneal.Stdlib.Mem

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Convert

/-!
# Zero-TCB Verified `core::mem` & `core::hint` Models (`Anneal.Stdlib.Mem`)

Pure specifications, algebraic laws, zero-`CoreCallOp` Profile v2 MIR models,
and `CoreContracts` / `CoreCallOp` bridges for `core::mem` and `core::hint`
(`call_core_mem_slice_hint` / `zerocopy` first-customer):
- `core::mem::{replace, swap, take, drop}` value-preservation and
  state-transfer laws (composing with `Anneal.Stdlib.Convert.specMemReplace`,
  `specMemSwap`, `specMemTake`)
- `core::hint::black_box` value-preservation identity
- `core::mem::{size_of, align_of}` power-of-two alignment, stride, and
  `layoutOfTyV2` divisibility identities, plus `CoreCallOp.memSizeOf` bridges
- `core::mem::MaybeUninit<T>` state-machine laws and byte-level
  initialized-prefix monotonicity/extension lemmas over `isSliceAllInit` /
  `initBytes?`
- `CoreCallOp.memReplace` operational characterization and memory-frame laws

Gap: pure-MIR models use `anneal::stdlib_model::*` identities and by-value
signatures (`(uN, uN)` for `replace`, scalar/unit/bool for `drop` and
`black_box`), while the `CoreCallOp.{memSizeOf, memReplace}` theorems
characterize trusted Profile v2 core contracts directly; `MaybeUninit<T>`
capture-level MIR lowering (unions) and `&mut T` ABI bridging for `swap`/`take`
remain follow-up work.
-/

/-! ## Pure Specifications & Algebraic Laws (`mem` & `hint`) -/

/-- Pure specification of `core::mem::drop(x)`: consumes `x` and returns `()`.
-/
@[expose] def specMemDrop {α : Type} (_x : α) : Unit := ()

/-- Pure specification of `core::hint::black_box(x)`: opaque identity that
preserves `x`. -/
@[expose] def specHintBlackBox {α : Type} (x : α) : α := x

/-- `specMemDrop` always yields `()`. -/
theorem specMemDrop_eq_unit {α : Type} (x : α) : specMemDrop x = () := rfl

/-- `specHintBlackBox` is the exact value-preserving identity. -/
theorem specHintBlackBox_eq {α : Type} (x : α) : specHintBlackBox x = x := rfl

/-- `specHintBlackBox` is idempotent. -/
theorem specHintBlackBox_idem {α : Type} (x : α) :
    specHintBlackBox (specHintBlackBox x) = x := rfl

/-- `specMemReplace` of a value with itself leaves the state unchanged and
returns the original value. -/
theorem specMemReplace_self {α : Type} (x : α) :
    specMemReplace x x = (x, x) := rfl

/-- Sequential `specMemReplace` steps return the intermediate value and retain
the final written value. -/
theorem specMemReplace_compose {α : Type} (v0 v1 v2 : α) :
    let (r1, s1) := specMemReplace v0 v1
    let (r2, s2) := specMemReplace s1 v2
    r1 = v0 ∧ r2 = v1 ∧ s2 = v2 :=
  ⟨rfl, rfl, rfl⟩

/-- `specMemSwap` exchanges components cleanly (`(b, a)`). -/
theorem specMemSwap_components {α : Type} (a b : α) :
    (specMemSwap a b).1 = b ∧ (specMemSwap a b).2 = a :=
  ⟨rfl, rfl⟩

/-- `specMemTake` reduces to `specMemReplace` with `default`. -/
theorem specMemTake_eq_replace {α : Type} (default old : α) :
    specMemTake default old = specMemReplace old default := rfl

/-! ## `size_of`, `align_of`, Power-of-Two & Stride Identities -/

/-- Pure specification of `size_of` for a `LayoutData`. -/
@[expose] def specSizeOf (lay : LayoutData) : Nat := lay.size

/-- Pure specification of `align_of` (`2^alignLog2`) for a `LayoutData`. -/
@[expose] def specAlignOf (lay : LayoutData) : Nat := Nat.pow 2 lay.alignLog2

/-- Pure specification of Rust array/slice element stride: rounds `size_of` up
to a multiple of `align_of` (equal to `size_of` when `align_of ∣ size_of`). -/
@[expose] def specStrideOf (lay : LayoutData) : Nat :=
  let a := specAlignOf lay
  let rem := Nat.mod lay.size a
  if Nat.beq rem 0 then lay.size else lay.size + (a - rem)

/-- Predicate stating that `n` is an exact power of two. -/
@[expose] def specIsPowerOfTwo (n : Nat) : Prop :=
  ∃ k : Nat, n = Nat.pow 2 k

/-- Every `specAlignOf lay` is strictly positive (`0 < align_of`). -/
theorem specAlignOf_pos (lay : LayoutData) : 0 < specAlignOf lay :=
  nat_two_pow_pos lay.alignLog2

/-- Every `specAlignOf lay` is an exact power of two. -/
theorem specAlignOf_isPowerOfTwo (lay : LayoutData) :
    specIsPowerOfTwo (specAlignOf lay) :=
  ⟨lay.alignLog2, rfl⟩

/-- For every primitive integer width `w`, `size_of` equals `align_of` under
Anneal's 64-bit natural-alignment target layout. -/
theorem specSizeOf_int_eq_alignOf (w : IntWidth) :
    specSizeOf (intLayout w) = specAlignOf (intLayout w) := by
  cases w <;> rfl

/-- For every primitive integer width `w`, `align_of` divides `size_of`. -/
theorem specAlignOf_dvd_sizeOf_int (w : IntWidth) :
    Nat.mod (specSizeOf (intLayout w)) (specAlignOf (intLayout w)) = 0 := by
  rw [specSizeOf_int_eq_alignOf w]
  exact nat_mod_self _

/-- Whenever `align_of` divides `size_of`, `specStrideOf lay = lay.size`. -/
theorem specStrideOf_eq_sizeOf_of_aligned {lay : LayoutData}
    (hDiv : Nat.mod lay.size (specAlignOf lay) = 0) :
    specStrideOf lay = lay.size := by
  unfold specStrideOf
  dsimp only
  rw [(nat_beq_iff _ 0).mpr hDiv]
  rfl

/-- Successive array element offsets satisfy the constant stride identity
`(i + 1) * size = i * size + size`. -/
theorem specArrayOffset_succ (elemSize i : Nat) :
    (i + 1) * elemSize = i * elemSize + elemSize :=
  Nat.succ_mul i elemSize

private theorem nat_mul_mod_eq_zero_of_mod_eq_zero {a b : Nat}
    (h : Nat.mod b a = 0) : ∀ n : Nat, Nat.mod (n * b) a = 0
  | 0 => by
    rw [Nat.zero_mul]
    exact nat_zero_mod a
  | n + 1 => by
    rw [Nat.succ_mul, ← nat_add_mod_mod, h, Nat.add_zero]
    exact nat_mul_mod_eq_zero_of_mod_eq_zero h n

/-- If `align_of` divides `elemLay.size`, then every element byte offset
`i * elemLay.size` and the full array size `n * elemLay.size` are divisible by
`specAlignOf elemLay`. -/
theorem specArrayStride_aligned {elemLay : LayoutData}
    (hDiv : Nat.mod elemLay.size (specAlignOf elemLay) = 0) (k : Nat) :
    Nat.mod (k * elemLay.size) (specAlignOf elemLay) = 0 :=
  nat_mul_mod_eq_zero_of_mod_eq_zero hDiv k

private theorem nat_two_mul_mod_eq_zero {a : Nat} :
    Nat.mod (2 * a) a = 0 := by
  have hEq : 2 * a = a + a := Nat.two_mul a
  rw [hEq, nat_add_mod_self_left, nat_mod_self]

/-- Every Day-1 `layoutOfTy ty = some lay` satisfies `align_of ∣ size_of`. -/
theorem layoutOfTy_aligned :
    ∀ {ty : MirTy} {lay : LayoutData},
      layoutOfTy ty = some lay →
      Nat.mod lay.size (specAlignOf lay) = 0 := by
  intro ty lay h
  cases ty with
  | bool =>
    injection h with hEq; subst hEq; rfl
  | int w _ =>
    injection h with hEq; subst hEq; exact specAlignOf_dvd_sizeOf_int w
  | char =>
    injection h with hEq; subst hEq; rfl
  | ordering =>
    injection h with hEq; subst hEq; rfl
  | unit =>
    injection h with hEq; subst hEq; rfl
  | never =>
    injection h with hEq; subst hEq; rfl
  | enum ety =>
    unfold layoutOfTy at h
    dsimp only at h
    cases hAdm : enumAdmitted ety with
    | false =>
      have hNot : (!enumAdmitted ety) = true := by rw [hAdm]; rfl
      rw [hNot] at h; cases h
    | true =>
      have hNot : (!enumAdmitted ety) = false := by rw [hAdm]; rfl
      rw [hNot, ite_false_of (fun hc => by cases hc)] at h
      cases hTag : ety.tagRepr with
      | zeroSized =>
        rw [hTag] at h; injection h with hEq; subst hEq; rfl
      | scalar tagW _ =>
        rw [hTag] at h; injection h with hEq; subst hEq
        exact specAlignOf_dvd_sizeOf_int tagW
  | tuple ts =>
    cases ts with
    | nil => unfold layoutOfTy at h; cases h
    | cons t0 rest =>
      cases t0 with
      | int w s =>
        cases rest with
        | nil => unfold layoutOfTy at h; cases h
        | cons t1 rest2 =>
          cases t1 with
          | bool =>
            cases rest2 with
            | nil =>
              injection h with hEq; subst hEq
              unfold overflowPairLayout specAlignOf
              dsimp only
              change Nat.mod (2 * specSizeOf (intLayout w))
                (Nat.pow 2 (intLayout w).alignLog2) = 0
              rw [specSizeOf_int_eq_alignOf w]
              unfold specAlignOf
              exact nat_two_mul_mod_eq_zero
            | cons _ _ => unfold layoutOfTy at h; cases h
          | _ => unfold layoutOfTy at h; cases h
      | _ => unfold layoutOfTy at h; cases h
  | _ =>
    unfold layoutOfTy at h; cases h

private theorem layoutOfPtrOrRangeV2_aligned {ty : MirTy} {lay : LayoutData}
    (h : layoutOfPtrOrRangeV2 ty = some lay) :
    Nat.mod lay.size (specAlignOf lay) = 0 := by
  cases ty with
  | rawPtr _ pt | ref _ pt | nonNull pt =>
    unfold layoutOfPtrOrRangeV2 at h
    dsimp only at h
    cases hU : isUnsizedTy pt <;>
      (rw [hU] at h; injection h with hEq; subst hEq; unfold specAlignOf; rfl)
  | rangeTo elem | rangeFrom elem =>
    cases elem with
    | int w s =>
      cases w with
      | isize =>
        cases s with
        | false =>
          unfold layoutOfPtrOrRangeV2 at h
          injection h with hEq; subst hEq; unfold specAlignOf; rfl
        | true => unfold layoutOfPtrOrRangeV2 at h; cases h
      | _ => unfold layoutOfPtrOrRangeV2 at h; cases h
    | _ => unfold layoutOfPtrOrRangeV2 at h; cases h
  | nonZero w _ =>
    unfold layoutOfPtrOrRangeV2 at h
    injection h with hEq; subst hEq
    cases w <;> (unfold intLayout specAlignOf; rfl)
  | float w =>
    unfold layoutOfPtrOrRangeV2 at h
    injection h with hEq; subst hEq
    cases w <;> (unfold FloatWidth.bitsWidth intLayout specAlignOf; rfl)
  | simd elem lanes alignLog2 =>
    unfold layoutOfPtrOrRangeV2 at h
    dsimp only at h
    cases hAdm : simdAdmitted elem lanes alignLog2 with
    | false => rw [hAdm] at h; cases h
    | true =>
      rw [hAdm] at h
      injection h with hEq; subst hEq
      unfold simdAdmitted at hAdm
      unfold specAlignOf
      dsimp only at hAdm
      dsimp only
      exact (nat_beq_iff _ 0).mp (bool_and_right hAdm)
  | dynMetadata _ =>
    unfold layoutOfPtrOrRangeV2 at h
    injection h with hEq; subst hEq; unfold specAlignOf; rfl
  | fnDef _ =>
    unfold layoutOfPtrOrRangeV2 at h
    injection h with hEq; subst hEq
    unfold specAlignOf; rfl
  | fnPtr _ =>
    unfold layoutOfPtrOrRangeV2 at h
    injection h with hEq; subst hEq
    unfold intLayout specAlignOf; rfl
  | _ => unfold layoutOfPtrOrRangeV2 at h; cases h

/-- Every Profile v2 array/struct/ADT/handle layout
`layoutOfArrayV2 ty = some lay` satisfies `align_of ∣ size_of`. -/
theorem layoutOfArrayV2_aligned :
    ∀ {ty : MirTy} {lay : LayoutData},
      layoutOfArrayV2 ty = some lay →
      Nat.mod lay.size (specAlignOf lay) = 0 := by
  intro ty lay h
  cases ty with
  | array elem len =>
    unfold layoutOfArrayV2 at h
    cases hSub : layoutOfArrayV2 elem with
    | none => rw [hSub] at h; cases h
    | some elemLay =>
      rw [hSub] at h
      injection h with hEq; subst hEq
      exact specArrayStride_aligned (layoutOfArrayV2_aligned hSub) len
  | struct_ l fields =>
    unfold layoutOfArrayV2 at h
    cases hSp : structFieldSpansV2 l.size l.alignLog2 l.fieldOffsets fields with
    | none => rw [hSp] at h; cases h
    | some spans =>
      rw [hSp] at h
      dsimp only at h
      cases hCond : (Nat.blt l.size structSizeBound &&
          Nat.ble l.alignLog2 29 &&
          Nat.beq (Nat.mod l.size (Nat.pow 2 l.alignLog2)) 0 &&
          natSpansPairwiseDisjoint spans) with
      | false => rw [hCond] at h; cases h
      | true =>
        rw [hCond] at h
        injection h with hEq; subst hEq
        unfold specAlignOf
        dsimp only
        exact (nat_beq_iff _ 0).mp
          (bool_and_right (bool_and_left hCond))
  | union_ l fields =>
    unfold layoutOfArrayV2 at h
    cases hCond : (!fields.isEmpty && Nat.blt l.size structSizeBound &&
        Nat.ble l.alignLog2 29 &&
        Nat.beq (Nat.mod l.size (Nat.pow 2 l.alignLog2)) 0 &&
        unionFieldSpansOkV2 l.size l.alignLog2 l.fieldOffsets fields) with
    | false => rw [hCond] at h; cases h
    | true =>
      rw [hCond] at h
      injection h with hEq; subst hEq
      unfold specAlignOf
      dsimp only
      exact (nat_beq_iff _ 0).mp
        (bool_and_right (bool_and_left hCond))
  | unsafeCell inner | atomic inner =>
    unfold layoutOfArrayV2 at h
    exact layoutOfArrayV2_aligned h
  | box pt =>
    unfold layoutOfArrayV2 at h
    cases hU : isUnsizedTy pt <;>
      (rw [hU] at h; injection h with hEq; subst hEq; unfold specAlignOf; rfl)
  | vec _ =>
    injection h with hEq; subst hEq; unfold specAlignOf; rfl
  | option inner =>
    cases inner with
    | box pt | nonNull pt =>
      unfold layoutOfArrayV2 at h
      cases hU : isUnsizedTy pt <;>
        (rw [hU] at h; injection h with hEq; subst hEq; unfold specAlignOf; rfl)
    | vec _ =>
      injection h with hEq; subst hEq; unfold specAlignOf; rfl
    | bool | unit =>
      injection h with hEq; subst hEq; unfold specAlignOf; rfl
    | int w s =>
      unfold layoutOfArrayV2 at h
      cases hSub : layoutOfTy (.int w s) with
      | none => rw [hSub] at h; cases h
      | some subLay =>
        rw [hSub] at h
        dsimp only at h
        injection h with hEq; subst hEq
        have hDiv := layoutOfTy_aligned hSub
        unfold specAlignOf at hDiv
        unfold specAlignOf
        dsimp only
        rw [nat_add_mod_self_left, hDiv]
    | _ => unfold layoutOfArrayV2 at h; cases h
  | recAdt _ defn =>
    unfold layoutOfArrayV2 at h
    exact layoutOfArrayV2_aligned h
  | recSelf _ =>
    unfold layoutOfArrayV2 at h; cases h
  | adtEnum l vs =>
    unfold layoutOfArrayV2 at h
    cases hCond : (adtEnumHeadWfV2 l vs.length && adtVariantsWfV2 l 0 vs) with
    | false => rw [hCond] at h; cases h
    | true =>
      rw [hCond] at h
      injection h with hEq; subst hEq
      have hHead := bool_and_left hCond
      unfold adtEnumHeadWfV2 at hHead
      dsimp only at hHead
      unfold specAlignOf
      dsimp only
      exact (nat_beq_iff _ 0).mp
        (bool_and_right (bool_and_left hHead))
  | _ =>
    unfold layoutOfArrayV2 at h
    cases hBase : layoutOfTy _ with
    | some baseLay =>
      rw [hBase] at h; dsimp only at h; injection h with hEq; subst hEq
      exact layoutOfTy_aligned hBase
    | none =>
      rw [hBase] at h
      dsimp only at h
      exact layoutOfPtrOrRangeV2_aligned h

/-- Every Profile v2 type layout `layoutOfTyV2 ty = some lay` satisfies
`align_of ∣ size_of`. -/
theorem layoutOfTyV2_aligned {ty : MirTy} {lay : LayoutData}
    (h : layoutOfTyV2 ty = some lay) :
    Nat.mod lay.size (specAlignOf lay) = 0 := by
  unfold layoutOfTyV2 at h
  cases hBase : layoutOfTy ty with
  | some baseLay =>
    rw [hBase] at h; injection h with hEq; subst hEq
    exact layoutOfTy_aligned hBase
  | none =>
    rw [hBase] at h
    cases ty with
    | array elem len =>
      dsimp only at h
      cases hSub : layoutOfArrayV2 elem with
      | none => rw [hSub] at h; cases h
      | some elemLay =>
        rw [hSub] at h; injection h with hEq; subst hEq
        exact specArrayStride_aligned (layoutOfArrayV2_aligned hSub) len
    | box pt =>
      dsimp only at h
      cases hU : isUnsizedTy pt <;>
        (rw [hU] at h; injection h with hEq; subst hEq; unfold specAlignOf; rfl)
    | vec _ =>
      dsimp only at h; injection h with hEq; subst hEq; unfold specAlignOf; rfl
    | option inner =>
      dsimp only at h
      cases inner with
      | box pt | nonNull pt =>
        dsimp only at h
        cases hU : isUnsizedTy pt <;>
          (rw [hU] at h; injection h with hEq; subst hEq; unfold specAlignOf; rfl)
      | vec _ =>
        dsimp only at h; injection h with hEq; subst hEq; unfold specAlignOf; rfl
      | bool | unit =>
        dsimp only at h; injection h with hEq; subst hEq; unfold specAlignOf; rfl
      | _ =>
        cases hGuard : (!isSizedNoRefV2Ty _ || !isOptionPayloadSupportedV2 _) with
        | true => rw [hGuard] at h; cases h
        | false =>
          rw [hGuard] at h; dsimp only at h
          cases hSub : layoutOfTyV2 _ with
          | none => rw [hSub] at h; cases h
          | some subLay =>
            rw [hSub] at h; injection h with hEq; subst hEq
            have hDiv := layoutOfTyV2_aligned hSub
            unfold specAlignOf at hDiv
            unfold specAlignOf
            dsimp only
            rw [nat_add_mod_self_left, hDiv]
    | struct_ _ _ | union_ _ _ | recAdt _ _ | adtEnum _ _ =>
      dsimp only at h; exact layoutOfArrayV2_aligned h
    | unsafeCell _ | atomic _ =>
      dsimp only at h; exact layoutOfTyV2_aligned h
    | recSelf _ => dsimp only at h; cases h
    | _ =>
      dsimp only at h; exact layoutOfPtrOrRangeV2_aligned h

/-! ## `MaybeUninit<T>` State Machine & Initialized-Prefix Lemmas -/

/-- Pure logical state machine for `core::mem::MaybeUninit<α>`. -/
inductive MaybeUninitState (α : Type) where
  | uninit
  | init (val : α)

/-- Construct an uninitialized `MaybeUninitState`. -/
@[expose] def specMaybeUninitUninit {α : Type} : MaybeUninitState α := .uninit

/-- Construct an initialized `MaybeUninitState`. -/
@[expose] def specMaybeUninitNew {α : Type} (v : α) : MaybeUninitState α :=
  .init v

/-- Write a value into a `MaybeUninitState`, transitioning to `.init v`. -/
@[expose] def specMaybeUninitWrite {α : Type}
    (_s : MaybeUninitState α) (v : α) : MaybeUninitState α :=
  .init v

/-- Extract the initialized value if initialized (`assume_init`), or `none`
when uninitialized. -/
@[expose] def specMaybeUninitAssumeInit {α : Type} :
    MaybeUninitState α → Option α
  | .uninit => none
  | .init v => some v

/-- Boolean predicate checking whether a `MaybeUninitState` is initialized. -/
@[expose] def specMaybeUninitIsInit {α : Type} : MaybeUninitState α → Bool
  | .uninit => false
  | .init _ => true

/-- `assume_init (new v) = some v`. -/
theorem specMaybeUninitAssumeInit_new {α : Type} (v : α) :
    specMaybeUninitAssumeInit (specMaybeUninitNew v) = some v := rfl

/-- `assume_init (write s v) = some v`. -/
theorem specMaybeUninitAssumeInit_write {α : Type} (s : MaybeUninitState α)
    (v : α) :
    specMaybeUninitAssumeInit (specMaybeUninitWrite s v) = some v := rfl

/-- `assume_init uninit = none`. -/
theorem specMaybeUninitAssumeInit_uninit {α : Type} :
    specMaybeUninitAssumeInit (@specMaybeUninitUninit α) = none := rfl

/-- `write` always produces an initialized state. -/
theorem specMaybeUninitIsInit_write {α : Type} (s : MaybeUninitState α)
    (v : α) :
    specMaybeUninitIsInit (specMaybeUninitWrite s v) = true := rfl

/-- `assume_init` yields `some _` iff `isInit = true`. -/
theorem specMaybeUninitAssumeInit_isSome_iff {α : Type}
    (s : MaybeUninitState α) :
    (specMaybeUninitAssumeInit s).isSome = specMaybeUninitIsInit s := by
  cases s <;> rfl

/-- Whether the prefix of length `n` of byte buffer `bs` is in-bounds
(`n ≤ bs.length`) and fully initialized (modeling `MaybeUninit`
initialized-prefix tracking on `[MaybeUninit<u8>; N]`). -/
@[expose] noncomputable def isPrefixInit (n : Nat) (bs : List AllocByte) : Bool :=
  Nat.ble n bs.length && isSliceAllInit (bs.take n)

/-- Every prefix of length `0` is trivially initialized. -/
theorem isPrefixInit_zero (bs : List AllocByte) : isPrefixInit 0 bs = true := rfl

/-- Any prefix length exceeding `bs.length` fails `isPrefixInit`. -/
theorem isPrefixInit_gt_length {n : Nat} {bs : List AllocByte}
    (hGt : bs.length < n) :
    isPrefixInit n bs = false := by
  unfold isPrefixInit
  rw [(nat_ble_false_iff n bs.length).mpr hGt]
  rfl

/-- Concatenation preserves `isSliceAllInit`. -/
theorem isSliceAllInit_append :
    ∀ {xs ys : List AllocByte},
      isSliceAllInit xs = true →
      isSliceAllInit ys = true →
      isSliceAllInit (xs ++ ys) = true
  | [], ys, _, hy => hy
  | .uninit :: _, _, hx, _ => by cases hx
  | .init b p :: xs, ys, hx, hy => by
    unfold isSliceAllInit at hx
    unfold isSliceAllInit
    exact isSliceAllInit_append hx hy

private theorem isSliceAllInit_take_le :
    ∀ (xs : List AllocByte) (a b : Nat),
      a ≤ b → isSliceAllInit (xs.take b) = true →
      isSliceAllInit (xs.take a) = true
  | [], 0, _, _, _ => rfl
  | [], _ + 1, _, _, _ => rfl
  | _, 0, _, _, _ => rfl
  | .uninit :: _, _ + 1, _ + 1, _, hb => by cases hb
  | .init _ _ :: xs, a + 1, b + 1, hab, hb => by
    unfold isSliceAllInit at hb
    unfold isSliceAllInit
    exact isSliceAllInit_take_le xs a b (Nat.le_of_succ_le_succ hab) hb

/-- Taking a shorter prefix preserves `isPrefixInit`: if `k ≤ n` and
`isPrefixInit n bs = true`, then `k ≤ bs.length` and `isPrefixInit k bs = true`.
-/
theorem isPrefixInit_mono {k n : Nat} {bs : List AllocByte}
    (hLe : k ≤ n) (hInit : isPrefixInit n bs = true) :
    isPrefixInit k bs = true := by
  unfold isPrefixInit at hInit
  unfold isPrefixInit
  have hNLe : n ≤ bs.length := (nat_ble_iff n bs.length).mp (bool_and_left hInit)
  have hSlice : isSliceAllInit (bs.take n) = true := bool_and_right hInit
  have hKLe : Nat.ble k bs.length = true :=
    (nat_ble_iff k bs.length).mpr (Nat.le_trans hLe hNLe)
  rw [hKLe, isSliceAllInit_take_le bs k n hLe hSlice]
  rfl

/-- Any prefix `xs.take k` of length `k ≤ xs.length` has exact length `k`. -/
theorem list_take_length_of_le {α : Type} :
    ∀ (xs : List α) (k : Nat), k ≤ xs.length → (xs.take k).length = k
  | _, 0, _ => rfl
  | [], _ + 1, h => by cases h
  | _ :: xs, k + 1, h =>
    congrArg Nat.succ (list_take_length_of_le xs k (Nat.le_of_succ_le_succ h))

/-- Writing an initialized byte chunk `newBs` at offset `off` inside a
fixed-size buffer `bs` (`off + newBs.length ≤ bs.length`) whose prefix
`[0, off)` is already initialized preserves buffer length and extends the
initialized prefix to `[0, off + newBs.length)`. -/
theorem isPrefixInit_writeExtend {off : Nat} {bs newBs : List AllocByte}
    (hFit : off + newBs.length ≤ bs.length)
    (hPre : isPrefixInit off bs = true)
    (hNew : isSliceAllInit newBs = true) :
    isPrefixInit (off + newBs.length)
        (bs.take off ++ newBs ++ bs.drop (off + newBs.length)) = true ∧
    (bs.take off ++ newBs ++ bs.drop (off + newBs.length)).length = bs.length := by
  unfold isPrefixInit at hPre
  have hOff : off ≤ bs.length :=
    Nat.le_trans (Nat.le_add_right off newBs.length) hFit
  have hPreSlice : isSliceAllInit (bs.take off) = true := bool_and_right hPre
  have hTakeLen : (bs.take off).length = off :=
    list_take_length_of_le bs off hOff
  have hDropAll : ∀ (xs : List AllocByte) (n : Nat),
      (xs.drop n).length = xs.length - n := by
    intro xs
    induction xs with
    | nil =>
      intro n
      cases n with
      | zero => rfl
      | succ k => exact (Nat.zero_sub _).symm
    | cons _ tl ih =>
      intro n
      cases n with
      | zero => exact (Nat.sub_zero _).symm
      | succ k =>
        change (tl.drop k).length = (tl.length + 1) - (k + 1)
        rw [Nat.succ_sub_succ, ih k]
  have hDropLen : (bs.drop (off + newBs.length)).length =
      bs.length - (off + newBs.length) :=
    hDropAll bs (off + newBs.length)
  have hOutLen : (bs.take off ++ newBs ++ bs.drop (off + newBs.length)).length =
      bs.length := by
    rw [List.length_append, List.length_append, hTakeLen, hDropLen]
    exact Nat.add_sub_of_le hFit
  have hPreNew : isSliceAllInit (bs.take off ++ newBs) = true :=
    isSliceAllInit_append hPreSlice hNew
  have hSelf : ∀ (p q : List AllocByte), (p ++ q).take p.length = p := by
    intro p q
    induction p with
    | nil => rfl
    | cons x xs ih => exact congrArg (x :: ·) ih
  have hSub : (bs.take off ++ newBs ++ bs.drop (off + newBs.length)).take
      (off + newBs.length) = bs.take off ++ newBs := by
    have hLenBoth : (bs.take off ++ newBs).length = off + newBs.length := by
      rw [List.length_append, hTakeLen]
    have hSelfTake := hSelf (bs.take off ++ newBs) (bs.drop (off + newBs.length))
    rw [hLenBoth] at hSelfTake
    exact hSelfTake
  refine ⟨?_, hOutLen⟩
  unfold isPrefixInit
  rw [hOutLen, (nat_ble_iff _ _).mpr hFit, hSub, hPreNew]
  rfl

/-- Whenever `isSliceAllInit bs = true`, `initBytes? bs` succeeds and returns
the exact list of initialized bytes with matching length. -/
theorem initBytes?_some_of_isSliceAllInit :
    ∀ {bs : List AllocByte},
      isSliceAllInit bs = true →
      ∃ raw : List UInt8, initBytes? bs = some raw ∧ raw.length = bs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | .uninit :: _, h => by cases h
  | .init b _ :: rest, h => by
    unfold isSliceAllInit at h
    have ⟨raw, hRaw, hLen⟩ := initBytes?_some_of_isSliceAllInit h
    refine ⟨b :: raw, ?_, congrArg Nat.succ hLen⟩
    unfold initBytes?
    rw [hRaw]

/-! ## Pure-MIR Bodies (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for `core::mem::drop<ty>(x: ty) -> ()` on drop-free
types. Locals: `_0 : ()`, `_1 : ty`. -/
@[expose] noncomputable def memDropBody (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::mem::drop"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.unit, ty]
    basicBlocks := [
      { statements := [.assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `core::hint::black_box<ty>(x: ty) -> ty`.
Locals: `_0 : ty`, `_1 : ty`. -/
@[expose] noncomputable def hintBlackBoxBody (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::hint::black_box"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [ty, ty]
    basicBlocks := [
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ }
    ] }

/-- Pure value-level MIR `Body` for `core::mem::replace` on `uN`:
`(old, src) ↦ (old, src)`.
Locals: `_0 : (uN, uN)`, `_1 : uN`, `_2 : uN`. -/
@[expose] noncomputable def memReplacePairBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::mem::replace_pair"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [.int w false, .int w false], .int w false, .int w false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.aggregateTuple [.copy ⟨1, []⟩, .copy ⟨2, []⟩])
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Pure-MIR Bodies, Profile v2) -/

/-- `core::mem::drop` on any unsigned integer `uN` executes cleanly in Profile
v2, preserving caller memory and returning `specMemDrop (.scalar sv) = ()`. -/
theorem memDrop_exec_uint (w : IntWidth) (cm : CallerMemory) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hSv : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibResultV2 (memDropBody (.int w false))
      { args := [.scalar sv], callerMem := cm } .unit := by
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int w false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int w false) && true = true
    rw [hSv]; rfl
  have hInit : initStateV2 (stdlibProg (memDropBody (.int w false)))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate (some .unit), .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some .unit), .immediate (some (.scalar sv))])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_done (out := .returned ⟨.unit, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `core::mem::drop` on `bool` executes cleanly in Profile v2, preserving
caller memory and returning `()`. -/
theorem memDrop_exec_bool (cm : CallerMemory) (b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memDropBody .bool)
      { args := [.bool b], callerMem := cm } .unit := by
  have hInit : initStateV2 (stdlibProg (memDropBody .bool))
      { args := [.bool b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate (some .unit), .immediate (some (.bool b))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some .unit), .immediate (some (.bool b))])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_done (out := .returned ⟨.unit, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `core::mem::drop` on `()` executes cleanly in Profile v2. -/
theorem memDrop_exec_unit (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memDropBody .unit)
      { args := [.unit], callerMem := cm } .unit := by
  have hInit : initStateV2 (stdlibProg (memDropBody .unit))
      { args := [.unit], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate (some .unit), .immediate (some .unit)]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some .unit), .immediate (some .unit)])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_done (out := .returned ⟨.unit, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `core::hint::black_box` on any unsigned integer `uN` executes cleanly in
Profile v2, preserving caller memory and returning
`specHintBlackBox (.scalar sv)`. -/
theorem hintBlackBox_exec_uint (w : IntWidth) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hSv : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibResultV2 (hintBlackBoxBody (.int w false))
      { args := [.scalar sv], callerMem := cm }
      (specHintBlackBox (.scalar sv)) := by
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int w false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int w false) && true = true
    rw [hSv]; rfl
  have hInit : initStateV2 (stdlibProg (hintBlackBoxBody (.int w false)))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar sv)), .immediate (some (.scalar sv))])
  · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
    exact stdlib_writePlaceDestV2_local_imm hSv rfl rfl
  apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

/-- `core::hint::black_box` on `bool` executes cleanly in Profile v2, preserving
caller memory and returning `specHintBlackBox (.bool b)`. -/
theorem hintBlackBox_exec_bool (cm : CallerMemory) (b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (hintBlackBoxBody .bool)
      { args := [.bool b], callerMem := cm }
      (specHintBlackBox (.bool b)) := by
  have hInit : initStateV2 (stdlibProg (hintBlackBoxBody .bool))
      { args := [.bool b], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some (.bool b))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool b)), .immediate (some (.bool b))])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_done (out := .returned ⟨.bool b, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Pure value-level `core::mem::replace` on `uN` executes cleanly in Profile
v2, returning `.tuple [.scalar old, .scalar src]` matching `specMemReplace`. -/
theorem memReplacePair_exec (w : IntWidth) (cm : CallerMemory)
    (old src : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hOld : checkVal (.scalar old) (.int w false) = true)
    (hSrc : checkVal (.scalar src) (.int w false) = true) :
    PureStdlibResultV2 (memReplacePairBody w)
      { args := [.scalar old, .scalar src], callerMem := cm }
      (.tuple [(specMemReplace (.scalar old) (.scalar src)).1,
               (specMemReplace (.scalar old) (.scalar src)).2]) := by
  have hChkArgs : checkArgsMatchV2 [.scalar old, .scalar src]
      [.int w false, .int w false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar old) (.int w false) &&
      (checkVal (.scalar src) (.int w false) && true) = true
    rw [hOld, hSrc]; rfl
  have hInit : initStateV2 (stdlibProg (memReplacePairBody w))
      { args := [.scalar old, .scalar src], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar old)),
         .immediate (some (.scalar src))]) :=
    stdlib_init_ok hCM
      rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hAgg : evalRvalueV2 (memReplacePairBody w).locals
      [.immediate none, .immediate (some (.scalar old)),
       .immediate (some (.scalar src))]
      (entryMemoryWithCaller cm) (.tuple [.int w false, .int w false])
      (.aggregateTuple [.copy ⟨1, []⟩, .copy ⟨2, []⟩]) =
      .ok (.tuple [.scalar old, .scalar src],
        [.immediate none, .immediate (some (.scalar old)),
         .immediate (some (.scalar src))],
        entryMemoryWithCaller cm) := by
    cases w <;> (
      change (if (!((checkVal (.scalar old) (.int _ false) &&
          (checkVal (.scalar src) (.int _ false) && true)))) = true then
        Except.error FaultKind.unsupported
        else Except.ok (Val.tuple [.scalar old, .scalar src], _, _)) = _
      rw [hOld, hSrc]; rfl)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.tuple [.scalar old, .scalar src])),
     .immediate (some (.scalar old)), .immediate (some (.scalar src))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hOld hSrc) rfl rfl)
      (by cases w <;> rfl)
  apply runsV2_done (out := .returned ⟨.tuple [.scalar old, .scalar src], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  · rfl

/-! ## `CoreContracts` / `CoreCallOp` Bridges (`mem::size_of` & `mem::replace`)
-/

private theorem mirTy_isize_beq_refl :
    MirTy.beq (.int .isize false) (.int .isize false) = true :=
  mirTy_int_beq_refl .isize false

/-- Bridge from trusted `CoreCallOp.memSizeOf` to `specSizeOf lay`: for any
sized supported local type `ty` whose `layoutOfTyV2 ty = some lay` fits below
`isize::MAX + 1`, `execCoreCallOp m (.memSizeOf ty) [] (.int .isize false)`
returns `mkUint .isize (specSizeOf lay)`. -/
theorem coreCall_memSizeOf_eq_layout {m : MemoryState} {ty : MirTy}
    {lay : LayoutData}
    (hSized : isUnsizedTy ty = false)
    (hSupp : isSupportedV2LocalTy ty = true)
    (hLay : layoutOfTyV2 ty = some lay)
    (hBound : lay.size < isizeMaxBytes) :
    execCoreCallOp m (.memSizeOf ty) [] (.int .isize false) =
      .ok (.scalar (mkUint .isize (specSizeOf lay))) := by
  unfold execCoreCallOp
  dsimp only
  have hCond : (!MirTy.beq (.int .isize false) (.int .isize false) ||
      isUnsizedTy ty || !isSupportedV2LocalTy ty) = false := by
    rw [mirTy_isize_beq_refl, hSized, hSupp]; rfl
  rw [hCond, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  have hNblt : (!Nat.blt lay.size isizeMaxBytes) = false := by
    rw [(nat_blt_iff _ _).mpr hBound]; rfl
  rw [hNblt]
  rfl

/-- Bridge from `CoreCallOp.memSizeOf` to `layoutOfTyV2_aligned`: given
`layoutOfTyV2 ty = some lay` with `lay.size < isizeMaxBytes`, `memSizeOf`
returns `specSizeOf lay` and `specAlignOf lay` divides `specSizeOf lay`. -/
theorem coreCall_memSizeOf_aligned {m : MemoryState} {ty : MirTy}
    {lay : LayoutData}
    (hSized : isUnsizedTy ty = false)
    (hSupp : isSupportedV2LocalTy ty = true)
    (hLay : layoutOfTyV2 ty = some lay)
    (hBound : lay.size < isizeMaxBytes) :
    execCoreCallOp m (.memSizeOf ty) [] (.int .isize false) =
      .ok (.scalar (mkUint .isize (specSizeOf lay))) ∧
    Nat.mod (specSizeOf lay) (specAlignOf lay) = 0 :=
  ⟨coreCall_memSizeOf_eq_layout hSized hSupp hLay hBound,
   layoutOfTyV2_aligned hLay⟩

/-- `CoreCallOp.memSizeOf` specialized to any integer type `.int w s`. -/
theorem coreCall_memSizeOf_int (m : MemoryState) (w : IntWidth) (s : Bool) :
    execCoreCallOp m (.memSizeOf (.int w s)) [] (.int .isize false) =
      .ok (.scalar (mkUint .isize (specSizeOf (intLayout w)))) := by
  have hSized : isUnsizedTy (.int w s) = false := rfl
  have hSupp : isSupportedV2LocalTy (.int w s) = true := by
    cases w <;> cases s <;> rfl
  have hLay : layoutOfTyV2 (.int w s) = some (intLayout w) := by
    unfold layoutOfTyV2 layoutOfTy; rfl
  have hBound : (intLayout w).size < isizeMaxBytes := by
    cases w <;> exact (nat_blt_iff _ _).mp rfl
  exact coreCall_memSizeOf_eq_layout hSized hSupp hLay hBound

/-- `CoreCallOp.memSizeOf` specialized to `.bool` returns `1`. -/
theorem coreCall_memSizeOf_bool (m : MemoryState) :
    execCoreCallOp m (.memSizeOf .bool) [] (.int .isize false) =
      .ok (.scalar (mkUint .isize 1)) :=
  coreCall_memSizeOf_eq_layout (lay := ⟨1, 0⟩) rfl rfl rfl
    ((nat_blt_iff _ _).mp rfl)

/-- `CoreCallOp.memSizeOf` specialized to `.unit` returns `0`. -/
theorem coreCall_memSizeOf_unit (m : MemoryState) :
    execCoreCallOp m (.memSizeOf .unit) [] (.int .isize false) =
      .ok (.scalar (mkUint .isize 0)) :=
  coreCall_memSizeOf_eq_layout (lay := ⟨0, 0⟩) rfl rfl rfl
    ((nat_blt_iff _ _).mp rfl)

/-- `CoreCallOp.memSizeOf` specialized to a thin reference/pointer (`8` bytes on
64-bit targets). -/
theorem coreCall_memSizeOf_thinRef (m : MemoryState) (muta : Mutability)
    (pt : MirTy)
    (hSized : isUnsizedTy pt = false)
    (hSupp : isSupportedV2LocalTy (.ref muta pt) = true) :
    execCoreCallOp m (.memSizeOf (.ref muta pt)) [] (.int .isize false) =
      .ok (.scalar (mkUint .isize 8)) := by
  have hLay : layoutOfTyV2 (.ref muta pt) = some ⟨8, 3⟩ := by
    unfold layoutOfTyV2 layoutOfTy layoutOfPtrOrRangeV2
    dsimp only
    rw [hSized]; rfl
  exact coreCall_memSizeOf_eq_layout rfl hSupp hLay ((nat_blt_iff _ _).mp rfl)

/-- `CoreCallOp.memSizeOf` specialized to a wide slice reference `&[T]` /
`&mut [T]` (`16` bytes on 64-bit targets). -/
theorem coreCall_memSizeOf_sliceRef (m : MemoryState) (muta : Mutability)
    (elem : MirTy)
    (hSupp : isSupportedV2LocalTy (.ref muta (.slice elem)) = true) :
    execCoreCallOp m (.memSizeOf (.ref muta (.slice elem))) []
        (.int .isize false) =
      .ok (.scalar (mkUint .isize 16)) := by
  have hLay : layoutOfTyV2 (.ref muta (.slice elem)) = some ⟨16, 3⟩ := rfl
  exact coreCall_memSizeOf_eq_layout rfl hSupp hLay ((nat_blt_iff _ _).mp rfl)

/-- Profile v2 `Body` invoking `CoreCallOp.memSizeOf ty` directly via
`TerminatorKind.coreCall`. Locals: `_0 : usize`. -/
@[expose] noncomputable def memSizeOfCallBody (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::mem::size_of_call"
    argumentCount := 0
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.memSizeOf ty) [] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Executing `memSizeOfCallBody ty` in Profile v2 terminates cleanly with
`mkUint .isize (specSizeOf lay)` and unchanged caller memory. -/
theorem memSizeOfCall_exec (cm : CallerMemory) (ty : MirTy) (lay : LayoutData)
    (hCM : validCallerMemory cm = true)
    (hSized : isUnsizedTy ty = false)
    (hSupp : isSupportedV2LocalTy ty = true)
    (hLay : layoutOfTyV2 ty = some lay)
    (hBound : lay.size < isizeMaxBytes) :
    PureStdlibResultV2 (memSizeOfCallBody ty)
      { args := [], callerMem := cm }
      (.scalar (mkUint .isize (specSizeOf lay))) := by
  have hInit : initStateV2 (stdlibProg (memSizeOfCallBody ty))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.memSizeOf ty) [] (.int .isize false) =
      .ok (.scalar (mkUint .isize (specSizeOf lay)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [coreCall_memSizeOf_eq_layout hSized hSupp hLay hBound]
  have hWr : writePlaceV2 (memSizeOfCallBody ty).locals [.immediate none]
      (entryMemoryWithCaller cm) ⟨0, []⟩ (.int .isize false)
      (.scalar (mkUint .isize (specSizeOf lay))) =
      .ok ([.immediate (some (.scalar (mkUint .isize (specSizeOf lay))))],
        entryMemoryWithCaller cm) := by
    unfold writePlaceV2 writePlaceDestV2
    have hChk := checkValV2_mkUint .isize (specSizeOf lay)
    have hNotChk : (!checkValV2 (.scalar (mkUint .isize (specSizeOf lay)))
        (.int .isize false)) = false := by
      rw [hChk]; rfl
    rw [hNotChk]; rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar (mkUint .isize (specSizeOf lay))))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg (memSizeOfCallBody ty))
      (body := memSizeOfCallBody ty) (callers := []) rfl rfl rfl rfl rfl rfl
      rfl rfl hCall hWr rfl
  apply runsV2_done
      (out := .returned ⟨.scalar (mkUint .isize (specSizeOf lay)), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Characterization of trusted `CoreCallOp.memReplace` on a live mutable
allocation `aid`: loads `oldVal`, stores `srcVal` via `hStore`, and returns
`(oldVal, m1)` where `oldVal = (specMemReplace oldVal srcVal).1`. -/
theorem coreCall_memReplace_exec_ok {m m1 : MemoryState} {ty : MirTy}
    {lay : LayoutData} {p : PtrVal} {aid : AllocId} {a : Allocation}
    {oldVal srcVal : Val}
    (hTy : (isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) = true)
    (hChkSrc : checkValV2 srcVal ty = true)
    (hRefsSrc : refsValidInMem m ty srcVal = true)
    (hRefDst : refValidInMem m .mut ty (.ptr p) = .ok ())
    (hLay : layoutOfTyV2 ty = some lay)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hMut : (Nat.blt 0 lay.size && !Mutability.beq a.mutability .mut) = false)
    (hLoad : loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ = .ok (some oldVal))
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList m [.ref .mut ty, ty] [.ptr p, srcVal]) = true)
    (hStore : storeIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ srcVal = .ok m1) :
    execCoreContractOpInfallible m (.memReplace ty)
        [(.ref .mut ty, .ptr p), (ty, srcVal)] ty =
      .ok ((specMemReplace oldVal srcVal).1, m1) := by
  unfold execCoreContractOpInfallible execMemReplace
  dsimp only
  have hTyEq := mirTy_beq_refl ty
  have hHead : (!MirTy.beq ty ty || !MirTy.beq ty ty || !MirTy.beq ty ty) =
      false := by
    rw [hTyEq]; rfl
  have hGuard1 : (!(isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) ||
      !checkValV2 srcVal ty) = false := by
    rw [hTy, hChkSrc]; rfl
  have hGuard2 : (!refsValidInMem m ty srcVal) = false := by
    rw [hRefsSrc]; rfl
  have hGuard3 : (!a.live ||
      (Nat.blt 0 lay.size && !Mutability.beq a.mutability .mut)) = false := by
    rw [hLive, hMut]; rfl
  have hGuard4 : (!spansPairwiseDisjoint
      (valueAccessSpansList m [.ref .mut ty, ty] [.ptr p, srcVal])) =
      false := by
    rw [hDisj]; rfl
  rw [hHead, ite_false_of (fun hc => by cases hc),
    hGuard1, ite_false_of (fun hc => by cases hc),
    hGuard2, ite_false_of (fun hc => by cases hc),
    hRefDst]
  dsimp only
  rw [hLay]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hGuard3, ite_false_of (fun hc => by cases hc), hLoad]
  dsimp only
  rw [hGuard4, ite_false_of (fun hc => by cases hc), hStore]
  rfl

/-- Characterization of trusted `CoreCallOp.memReplace` on a zero-sized type
(`lay.size = 0`) with a non-null aligned provenance-free pointer: returns
`(oldVal, m)` with memory unchanged. -/
theorem coreCall_memReplace_zst_ok {m : MemoryState} {ty : MirTy}
    {lay : LayoutData} {p : PtrVal} {oldVal srcVal : Val}
    (hTy : (isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) = true)
    (hChkSrc : checkValV2 srcVal ty = true)
    (hRefsSrc : refsValidInMem m ty srcVal = true)
    (hRefDst : refValidInMem m .mut ty (.ptr p) = .ok ())
    (hLay : layoutOfTyV2 ty = some lay)
    (hNoAid : p.allocId = none)
    (hNonNull : Nat.beq p.offsetBytes.toNat 0 = false)
    (hZeroSz : lay.size = 0)
    (hAlign : Nat.beq (Nat.mod p.offsetBytes.toNat
      (Nat.pow 2 lay.alignLog2)) 0 = true)
    (hDec : decodeValV2 profileV2TargetEndian ty [] = .ok (some oldVal)) :
    execCoreContractOpInfallible m (.memReplace ty)
        [(.ref .mut ty, .ptr p), (ty, srcVal)] ty =
      .ok ((specMemReplace oldVal srcVal).1, m) := by
  unfold execCoreContractOpInfallible execMemReplace
  dsimp only
  have hTyEq := mirTy_beq_refl ty
  have hHead : (!MirTy.beq ty ty || !MirTy.beq ty ty || !MirTy.beq ty ty) =
      false := by
    rw [hTyEq]; rfl
  have hGuard1 : (!(isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) ||
      !checkValV2 srcVal ty) = false := by
    rw [hTy, hChkSrc]; rfl
  have hGuard2 : (!refsValidInMem m ty srcVal) = false := by
    rw [hRefsSrc]; rfl
  have hZstCond : (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
      !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0) =
      false := by
    rw [hNonNull, hZeroSz, hAlign]; rfl
  rw [hHead, ite_false_of (fun hc => by cases hc),
    hGuard1, ite_false_of (fun hc => by cases hc),
    hGuard2, ite_false_of (fun hc => by cases hc),
    hRefDst]
  dsimp only
  rw [hLay]
  dsimp only
  rw [hNoAid]
  dsimp only
  rw [hZstCond, ite_false_of (fun hc => by cases hc), hDec]
  rfl

private theorem findAllocation_replaceAllocation_ne {a' : Allocation}
    {id : AllocId} :
    ∀ {allocs : List Allocation},
      a'.allocId ≠ id →
      findAllocation id (replaceAllocation a' allocs) = findAllocation id allocs
  | [], _ => rfl
  | x :: rest, hNe => by
    change findAllocation id (if Nat.beq x.allocId a'.allocId then a' :: rest
      else x :: replaceAllocation a' rest) = findAllocation id (x :: rest)
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      change findAllocation id (a' :: rest) = findAllocation id (x :: rest)
      have hX : x.allocId = a'.allocId := (nat_beq_iff _ _).mp hEq
      have hNe1 : Nat.beq a'.allocId id = false := by
        cases hb : Nat.beq a'.allocId id with
        | false => rfl
        | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hb))
      have hNe2 : Nat.beq x.allocId id = false := by rw [hX]; exact hNe1
      unfold findAllocation
      rw [hNe1, hNe2]
      rfl
    | false =>
      change findAllocation id (x :: replaceAllocation a' rest) =
        findAllocation id (x :: rest)
      unfold findAllocation
      rw [findAllocation_replaceAllocation_ne hNe]

/-- Frame law for `writeBytes`: modifying bytes in allocation `aid` preserves
`nextAllocId` and leaves every other allocation (`id ≠ aid`) unchanged. -/
theorem writeBytes_frame {m m1 : MemoryState} {aid id : AllocId} {off : Nat}
    {alignLog2 : Nat} {bytes : List AllocByte}
    (hWr : writeBytes m ⟨aid, off⟩ alignLog2 bytes = .ok m1)
    (hNe : aid ≠ id) :
    m1.nextAllocId = m.nextAllocId ∧
    findAllocation id m1.allocations = findAllocation id m.allocations := by
  unfold writeBytes at hWr
  cases hFind : findAllocation aid m.allocations with
  | none => rw [hFind] at hWr; cases hWr
  | some a =>
    rw [hFind] at hWr
    dsimp only at hWr
    cases hLen0 : Nat.beq bytes.length 0 with
    | true =>
      rw [hLen0] at hWr
      cases hAl : !isAligned a off alignLog2 with
      | true => rw [hAl] at hWr; cases hWr
      | false =>
        rw [hAl] at hWr; injection hWr with hEq; subst hEq; exact ⟨rfl, rfl⟩
    | false =>
      rw [hLen0] at hWr
      cases hChk : (!a.live || !isInBounds a off bytes.length ||
          !isAligned a off alignLog2) with
      | true => rw [hChk] at hWr; cases hWr
      | false =>
        rw [hChk] at hWr
        cases hMut : a.mutability
        · rw [hMut] at hWr; cases hWr
        · rw [hMut] at hWr
          injection hWr with hEq; subst hEq
          refine ⟨rfl, ?_⟩
          exact findAllocation_replaceAllocation_ne (id := id)
            (allocs := m.allocations) (fun hId => hNe (by
              have hAidEq := findAllocation_allocId_eq hFind
              dsimp only at hId
              rw [hAidEq] at hId; exact hId))

/-- Frame law for `storeIndirectV2`: writing at `⟨aid, off⟩` preserves
`nextAllocId` and every other allocation `id ≠ aid`. -/
theorem storeIndirectV2_frame {m m1 : MemoryState} {ty : MirTy}
    {aid id : AllocId} {off : Nat} {v : Val}
    (hSt : storeIndirectV2 m ty ⟨aid, off⟩ v = .ok m1)
    (hNe : aid ≠ id) :
    m1.nextAllocId = m.nextAllocId ∧
    findAllocation id m1.allocations = findAllocation id m.allocations := by
  unfold storeIndirectV2 at hSt
  cases hLay : layoutOfTyV2 ty with
  | none => rw [hLay] at hSt; cases hSt
  | some lay =>
    rw [hLay] at hSt
    dsimp only at hSt
    cases hEnc : encodeValV2 profileV2TargetEndian ty v with
    | error _ => rw [hEnc] at hSt; cases hSt
    | ok bs =>
      rw [hEnc] at hSt
      dsimp only at hSt
      exact writeBytes_frame hSt hNe

/-- Frame law for `CoreCallOp.memReplace`: replacing through pointer
`p` (`p.allocId = some aid`) preserves `nextAllocId` and every allocation
`id ≠ aid`. -/
theorem coreCall_memReplace_frame {m m1 : MemoryState} {ty : MirTy}
    {p : PtrVal} {aid id : AllocId} {srcVal retVal : Val}
    (hAid : p.allocId = some aid)
    (hNe : aid ≠ id)
    (hCall : execMemReplace m ty p srcVal = .ok (retVal, m1)) :
    m1.nextAllocId = m.nextAllocId ∧
    findAllocation id m1.allocations = findAllocation id m.allocations := by
  unfold execMemReplace at hCall
  cases hGuard1 : (!(isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) ||
      !checkValV2 srcVal ty) with
  | true => rw [hGuard1] at hCall; cases hCall
  | false =>
    rw [hGuard1, ite_false_of (fun hc => by cases hc)] at hCall
    cases hGuard2 : (!refsValidInMem m ty srcVal) with
    | true => rw [hGuard2] at hCall; cases hCall
    | false =>
      rw [hGuard2, ite_false_of (fun hc => by cases hc)] at hCall
      cases hRef : refValidInMem m .mut ty (.ptr p) with
      | error _ => rw [hRef] at hCall; cases hCall
      | ok _ =>
        rw [hRef] at hCall; dsimp only at hCall
        cases hLay : layoutOfTyV2 ty with
        | none => rw [hLay] at hCall; cases hCall
        | some lay =>
          rw [hLay, hAid] at hCall; dsimp only at hCall
          cases hFind : findAllocation aid m.allocations with
          | none => rw [hFind] at hCall; cases hCall
          | some a =>
            rw [hFind] at hCall; dsimp only at hCall
            cases hMut : (!a.live ||
                (Nat.blt 0 lay.size && !Mutability.beq a.mutability .mut)) with
            | true => rw [hMut] at hCall; cases hCall
            | false =>
              rw [hMut, ite_false_of (fun hc => by cases hc)] at hCall
              cases hLd : loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
              | error _ => rw [hLd] at hCall; cases hCall
              | ok optOld =>
                cases optOld with
                | none => rw [hLd] at hCall; cases hCall
                | some oldVal =>
                  rw [hLd] at hCall; dsimp only at hCall
                  cases hDisj : (!spansPairwiseDisjoint
                      (valueAccessSpansList m [.ref .mut ty, ty]
                        [.ptr p, srcVal])) with
                  | true => rw [hDisj] at hCall; cases hCall
                  | false =>
                    rw [hDisj, ite_false_of (fun hc => by cases hc)] at hCall
                    cases hSt : storeIndirectV2 m ty
                        ⟨aid, p.offsetBytes.toNat⟩ srcVal with
                    | error _ => rw [hSt] at hCall; cases hCall
                    | ok m' =>
                      rw [hSt] at hCall
                      injection hCall with hPair
                      injection hPair with _ hM
                      rw [← hM]
                      exact storeIndirectV2_frame hSt hNe

end Anneal.Stdlib.Mem

end
