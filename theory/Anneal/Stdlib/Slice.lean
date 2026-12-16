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

public section

namespace Anneal.Stdlib.Slice

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::slice` Contracts & MIR Models (`Anneal.Stdlib.Slice`)

Pure value-level specifications and algebraic laws for nine `core::slice`
operations (`call_core_mem_slice_hint` / `zerocopy` first-customer):
- `is_empty`, `get`, `first`, `last`
- `split_first`, `split_last`, `split_at` (total checked split returning
  `Option`)
- `starts_with`, `ends_with`

Zero-`CoreCallOp` Profile v2 MIR models and `PureStdlibResultV2` theorems for
four operations executing directly through Anneal's Profile v2 MIR interpreter
(`UnOp.ptrMetadata`, `BinOp.eq`, `BinOp.lt`, `ProjectionElem.deref`,
`ProjectionElem.index`, `ProjectionElem.constantIndex`, `SwitchInt`,
`Rvalue.aggregateOption`):
- `sliceIsEmptyBody` (`<[T]>::is_empty` for any sized ref-free element type)
- `sliceGetCopiedU8Body`, `sliceFirstCopiedU8Body`, `sliceLastCopiedU8Body`
  (copied-`u8` returns for `get`, `first`, `last`)

Trusted `CoreContracts` bridge theorems connect `execCoreContractOpInfallible`
for `CoreCallOp.sliceIsEmpty` to `specSliceIsEmpty`, and connect panicking
`execSliceSplitAtOutcome` (`CoreCallOp.sliceSplitAt`) to total
`specSliceSplitAt` (panicking precisely where `specSliceSplitAt` returns
`none`, and matching `pre.length` / `suf.length` when it returns `some`).

Gap: the operational MIR models use `anneal::stdlib_model::slice::*` identities
and by-value copied `Option<u8>` returns for `get`/`first`/`last`, and their
`exec_some` theorems take loaded byte and allocation bounds as caller
hypotheses rather than linking directly to `specSliceGet`/`First`/`Last` over
an abstract byte list; MIR models for `split_*`/`starts_with`/`ends_with` and
automated bridging from captured sysroot `core::slice` MIR (`Option<&T>` /
`(&[T], &[T])`) remain follow-up work.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `<[T]>::is_empty`. -/
@[expose] def specSliceIsEmpty {α : Type} (xs : List α) : Bool :=
  Nat.beq xs.length 0

/-- Pure specification of `<[T]>::get(idx)` returning `Option α`. -/
@[expose] def specSliceGet {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => specSliceGet xs i

/-- Pure specification of `<[T]>::first`. -/
@[expose] def specSliceFirst {α : Type} : List α → Option α
  | [] => none
  | x :: _ => some x

/-- Pure specification of `<[T]>::last`. -/
@[expose] def specSliceLast {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: x :: xs => specSliceLast (x :: xs)

/-- Pure specification of `<[T]>::split_first`, returning `some (first, tail)`
when non-empty. -/
@[expose] def specSliceSplitFirst {α : Type} : List α → Option (α × List α)
  | [] => none
  | x :: xs => some (x, xs)

/-- Pure specification of `<[T]>::split_last`, returning `some (last, init)`
matching Rust's `(last, elements)` tuple order. -/
@[expose] def specSliceSplitLast {α : Type} : List α → Option (α × List α)
  | [] => none
  | [x] => some (x, [])
  | x :: y :: xs =>
    match specSliceSplitLast (y :: xs) with
    | none => none
    | some (last, init) => some (last, x :: init)

/-- Pure specification of `<[T]>::split_at_checked(mid)` / guarded `split_at`,
returning `some (prefix, suffix)` iff `mid ≤ xs.length`. -/
@[expose] def specSliceSplitAt {α : Type} (xs : List α) (mid : Nat) :
    Option (List α × List α) :=
  if Nat.ble mid xs.length then some (xs.take mid, xs.drop mid) else none

/-- Elementwise boolean list equality parameterized by `eq : α → α → Bool`. -/
@[expose] def specSliceListEq {α : Type} (eq : α → α → Bool) :
    List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && specSliceListEq eq xs ys
  | _, _ => false

/-- Pure specification of `<[T]>::starts_with(needle)`. -/
@[expose] def specSliceStartsWith {α : Type} (eq : α → α → Bool)
    (xs needle : List α) : Bool :=
  Nat.ble needle.length xs.length &&
    specSliceListEq eq (xs.take needle.length) needle

/-- Pure specification of `<[T]>::ends_with(needle)`. -/
@[expose] def specSliceEndsWith {α : Type} (eq : α → α → Bool)
    (xs needle : List α) : Bool :=
  Nat.ble needle.length xs.length &&
    specSliceListEq eq (xs.drop (xs.length - needle.length)) needle

/-- `specSliceIsEmpty xs = true ↔ xs.length = 0`. -/
theorem specSliceIsEmpty_iff_length_zero {α : Type} (xs : List α) :
    specSliceIsEmpty xs = true ↔ xs.length = 0 :=
  nat_beq_iff xs.length 0

/-- `specSliceIsEmpty xs = true ↔ xs = []`. -/
theorem specSliceIsEmpty_iff_nil {α : Type} (xs : List α) :
    specSliceIsEmpty xs = true ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons _ _ =>
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- `specSliceGet xs i` returns `some _` iff `i < xs.length`. -/
theorem specSliceGet_isSome_iff {α : Type} :
    ∀ (xs : List α) (i : Nat),
      (specSliceGet xs i).isSome = true ↔ i < xs.length
  | [], i =>
    ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, 0 =>
    ⟨fun _ => Nat.zero_lt_succ _, fun _ => rfl⟩
  | _ :: xs, i + 1 => by
    constructor
    · intro h
      exact Nat.succ_lt_succ ((specSliceGet_isSome_iff xs i).mp h)
    · intro h
      exact (specSliceGet_isSome_iff xs i).mpr (Nat.lt_of_succ_lt_succ h)

/-- Out-of-bounds `specSliceGet` (`xs.length ≤ i`) always returns `none`. -/
theorem specSliceGet_none_of_ge {α : Type} :
    ∀ {xs : List α} {i : Nat}, xs.length ≤ i → specSliceGet xs i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by cases h
  | _ :: xs, i + 1, h =>
    specSliceGet_none_of_ge (xs := xs) (Nat.le_of_succ_le_succ h)

/-- `specSliceGet xs i = some x` implies `i < xs.length`. -/
theorem specSliceGet_some_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : specSliceGet xs i = some x) : i < xs.length := by
  apply (specSliceGet_isSome_iff xs i).mp
  rw [h]
  rfl

/-- `specSliceFirst` equals `specSliceGet xs 0`. -/
theorem specSliceFirst_eq_get_zero {α : Type} (xs : List α) :
    specSliceFirst xs = specSliceGet xs 0 := by
  cases xs <;> rfl

/-- `specSliceFirst xs = none ↔ specSliceIsEmpty xs = true`. -/
theorem specSliceFirst_none_iff {α : Type} (xs : List α) :
    specSliceFirst xs = none ↔ specSliceIsEmpty xs = true := by
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- `specSliceLast xs = none ↔ specSliceIsEmpty xs = true`. -/
theorem specSliceLast_none_iff {α : Type} :
    ∀ (xs : List α), specSliceLast xs = none ↔ specSliceIsEmpty xs = true
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [_] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: y :: ys => by
    have hRec := specSliceLast_none_iff (y :: ys)
    exact ⟨fun h => (by
      have hEmp := hRec.mp h
      cases hEmp),
      fun h => (by cases h)⟩

/-- `specSliceLast` of a non-empty list equals
`specSliceGet xs (xs.length - 1)`. -/
theorem specSliceLast_eq_get_pred {α : Type} :
    ∀ (x : α) (xs : List α),
      specSliceLast (x :: xs) = specSliceGet (x :: xs) xs.length
  | _, [] => rfl
  | _, y :: ys => specSliceLast_eq_get_pred y ys

/-- `specSliceLast (xs ++ [x]) = some x`. -/
theorem specSliceLast_append_singleton {α : Type} :
    ∀ (xs : List α) (x : α), specSliceLast (xs ++ [x]) = some x
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: ys, x => specSliceLast_append_singleton (y :: ys) x

/-- `specSliceSplitFirst` reconstructs the input slice. -/
theorem specSliceSplitFirst_reconstruct {α : Type} {xs : List α} {h : α}
    {t : List α} (hs : specSliceSplitFirst xs = some (h, t)) :
    h :: t = xs := by
  cases xs with
  | nil => cases hs
  | cons x rest =>
    injection hs with hPair
    injection hPair with h1 h2
    subst h1; subst h2; rfl

/-- First component of `specSliceSplitFirst` agrees with `specSliceFirst`. -/
theorem specSliceSplitFirst_fst {α : Type} (xs : List α) :
    (specSliceSplitFirst xs).map Prod.fst = specSliceFirst xs := by
  cases xs <;> rfl

/-- Tail returned by `specSliceSplitFirst` has length `xs.length - 1`. -/
theorem specSliceSplitFirst_tail_len {α : Type} {xs : List α} {h : α}
    {t : List α} (hs : specSliceSplitFirst xs = some (h, t)) :
    t.length + 1 = xs.length := by
  rw [← specSliceSplitFirst_reconstruct hs]
  rfl

/-- `specSliceSplitLast` reconstructs the input slice
(`init ++ [last] = xs`). -/
theorem specSliceSplitLast_reconstruct {α : Type} :
    ∀ {xs : List α} {last : α} {init : List α},
      specSliceSplitLast xs = some (last, init) → init ++ [last] = xs
  | [], _, _, h => by cases h
  | [x], last, init, h => by
    injection h with hPair
    injection hPair with h1 h2
    subst h1; subst h2; rfl
  | x :: y :: ys, last, init, h => by
    unfold specSliceSplitLast at h
    cases hRec : specSliceSplitLast (y :: ys) with
    | none => rw [hRec] at h; cases h
    | some p =>
      cases p with
      | mk l' i' =>
        rw [hRec] at h
        injection h with hPair
        injection hPair with h1 h2
        subst h1; subst h2
        change x :: (i' ++ [l']) = x :: y :: ys
        rw [specSliceSplitLast_reconstruct hRec]

/-- First component of `specSliceSplitLast` agrees with `specSliceLast`. -/
theorem specSliceSplitLast_fst {α : Type} :
    ∀ (xs : List α), (specSliceSplitLast xs).map Prod.fst = specSliceLast xs
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
    unfold specSliceSplitLast specSliceLast
    have hIH := specSliceSplitLast_fst (y :: ys)
    cases hRec : specSliceSplitLast (y :: ys) with
    | none => rw [hRec] at hIH; exact hIH
    | some p =>
      cases p with
      | mk l' i' =>
        rw [hRec] at hIH
        exact hIH

/-- Init prefix returned by `specSliceSplitLast` has length `xs.length - 1`. -/
theorem specSliceSplitLast_init_len {α : Type} {xs : List α} {last : α}
    {init : List α} (hs : specSliceSplitLast xs = some (last, init)) :
    init.length + 1 = xs.length := by
  rw [← specSliceSplitLast_reconstruct hs, List.length_append]
  rfl

private theorem list_take_append_drop {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (x :: ·) (list_take_append_drop n xs)

private theorem list_length_take_of_le {α : Type} :
    ∀ {n : Nat} {xs : List α}, n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by cases h
  | n + 1, _ :: xs, h =>
    congrArg Nat.succ (list_length_take_of_le (Nat.le_of_succ_le_succ h))

private theorem list_length_drop {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, xs => (Nat.sub_zero xs.length).symm
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: xs => by
    change (xs.drop n).length = (xs.length + 1) - (n + 1)
    rw [list_length_drop n xs, Nat.succ_sub_succ]

private theorem list_take_append_exact {α : Type} :
    ∀ (p s : List α), (p ++ s).take p.length = p
  | [], _ => rfl
  | x :: xs, s => congrArg (x :: ·) (list_take_append_exact xs s)

private theorem list_drop_append_exact {α : Type} :
    ∀ (p s : List α), (p ++ s).drop p.length = s
  | [], _ => rfl
  | _ :: xs, s => list_drop_append_exact xs s

/-- `specSliceSplitAt` succeeds iff `mid ≤ xs.length`. -/
theorem specSliceSplitAt_some_iff {α : Type} (xs : List α) (mid : Nat) :
    specSliceSplitAt xs mid = some (xs.take mid, xs.drop mid) ↔
      mid ≤ xs.length := by
  unfold specSliceSplitAt
  cases h : Nat.ble mid xs.length with
  | true => exact ⟨fun _ => (nat_ble_iff _ _).mp h, fun _ => rfl⟩
  | false =>
    constructor
    · intro heq; cases heq
    · intro hle
      have ht := (nat_ble_iff _ _).mpr hle
      rw [h] at ht; cases ht

/-- `specSliceSplitAt` returns `none` iff `xs.length < mid`. -/
theorem specSliceSplitAt_none_iff {α : Type} (xs : List α) (mid : Nat) :
    specSliceSplitAt xs mid = none ↔ xs.length < mid := by
  unfold specSliceSplitAt
  cases h : Nat.ble mid xs.length with
  | false => exact ⟨fun _ => (nat_ble_false_iff _ _).mp h, fun _ => rfl⟩
  | true =>
    constructor
    · intro heq; cases heq
    · intro hlt
      exact False.elim (Nat.not_lt_of_ge ((nat_ble_iff _ _).mp h) hlt)

/-- Successful `specSliceSplitAt` reconstructs `pre ++ suf = xs`. -/
theorem specSliceSplitAt_reconstruct {α : Type} {xs pre suf : List α}
    {mid : Nat} (h : specSliceSplitAt xs mid = some (pre, suf)) :
    pre ++ suf = xs := by
  unfold specSliceSplitAt at h
  cases hB : Nat.ble mid xs.length with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h
    injection h with hPair
    injection hPair with h1 h2
    subst h1; subst h2
    exact list_take_append_drop mid xs

/-- Successful `specSliceSplitAt` yields exact prefix and suffix lengths. -/
theorem specSliceSplitAt_lengths {α : Type} {xs pre suf : List α} {mid : Nat}
    (h : specSliceSplitAt xs mid = some (pre, suf)) :
    pre.length = mid ∧ suf.length = xs.length - mid := by
  unfold specSliceSplitAt at h
  cases hB : Nat.ble mid xs.length with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h
    injection h with hPair
    injection hPair with h1 h2
    subst h1; subst h2
    exact ⟨list_length_take_of_le ((nat_ble_iff _ _).mp hB),
      list_length_drop mid xs⟩

private theorem specSliceListEq_refl {α : Type} {eq : α → α → Bool}
    (hRefl : ∀ a, eq a a = true) :
    ∀ xs : List α, specSliceListEq eq xs xs = true
  | [] => rfl
  | x :: xs => by
    unfold specSliceListEq
    rw [hRefl x, specSliceListEq_refl hRefl xs]
    rfl

/-- Every slice starts with the empty slice. -/
theorem specSliceStartsWith_nil {α : Type} (eq : α → α → Bool) (xs : List α) :
    specSliceStartsWith eq xs [] = true := by
  unfold specSliceStartsWith
  dsimp only [List.length]
  rw [Nat.ble_eq_true_of_le (Nat.zero_le xs.length)]
  rfl

/-- Every slice ends with the empty slice. -/
theorem specSliceEndsWith_nil {α : Type} (eq : α → α → Bool) (xs : List α) :
    specSliceEndsWith eq xs [] = true := by
  unfold specSliceEndsWith
  have hDrop : xs.drop (xs.length - 0) = [] := by
    rw [Nat.sub_zero]
    have hLen := list_length_drop xs.length xs
    rw [Nat.sub_self] at hLen
    cases hD : xs.drop xs.length with
    | nil => rfl
    | cons _ _ => rw [hD] at hLen; cases hLen
  dsimp only [List.length]
  rw [Nat.ble_eq_true_of_le (Nat.zero_le xs.length), hDrop]
  rfl

/-- `starts_with` returns `false` when `needle` is longer than `xs`. -/
theorem specSliceStartsWith_of_long {α : Type} (eq : α → α → Bool)
    {xs needle : List α} (h : xs.length < needle.length) :
    specSliceStartsWith eq xs needle = false := by
  unfold specSliceStartsWith
  rw [(nat_ble_false_iff needle.length xs.length).mpr h]
  rfl

/-- `ends_with` returns `false` when `needle` is longer than `xs`. -/
theorem specSliceEndsWith_of_long {α : Type} (eq : α → α → Bool)
    {xs needle : List α} (h : xs.length < needle.length) :
    specSliceEndsWith eq xs needle = false := by
  unfold specSliceEndsWith
  rw [(nat_ble_false_iff needle.length xs.length).mpr h]
  rfl

/-- `p ++ s` starts with `p` under any reflexive equality predicate. -/
theorem specSliceStartsWith_append {α : Type} {eq : α → α → Bool}
    (hRefl : ∀ a, eq a a = true) (p s : List α) :
    specSliceStartsWith eq (p ++ s) p = true := by
  unfold specSliceStartsWith
  have hLe : p.length ≤ (p ++ s).length := by
    rw [List.length_append]; exact Nat.le_add_right p.length s.length
  rw [Nat.ble_eq_true_of_le hLe, list_take_append_exact,
    specSliceListEq_refl hRefl p]
  rfl

/-- `p ++ s` ends with `s` under any reflexive equality predicate. -/
theorem specSliceEndsWith_append {α : Type} {eq : α → α → Bool}
    (hRefl : ∀ a, eq a a = true) (p s : List α) :
    specSliceEndsWith eq (p ++ s) s = true := by
  unfold specSliceEndsWith
  have hLe : s.length ≤ (p ++ s).length := by
    rw [List.length_append]; exact Nat.le_add_left s.length p.length
  have hSub : (p ++ s).length - s.length = p.length := by
    rw [List.length_append, Nat.add_sub_cancel]
  rw [Nat.ble_eq_true_of_le hLe, hSub, list_drop_append_exact,
    specSliceListEq_refl hRefl s]
  rfl

/-- `starts_with` factors through `split_at` at `needle.length`. -/
theorem specSliceStartsWith_splitAt {α : Type} {eq : α → α → Bool}
    {xs needle : List α} (h : specSliceStartsWith eq xs needle = true) :
    ∃ pre suf : List α,
      specSliceSplitAt xs needle.length = some (pre, suf) ∧
        specSliceListEq eq pre needle = true := by
  unfold specSliceStartsWith at h
  have hLe := (nat_ble_iff _ _).mp (bool_and_left h)
  have hEq := bool_and_right h
  exact ⟨xs.take needle.length, xs.drop needle.length,
    (specSliceSplitAt_some_iff xs needle.length).mpr hLe, hEq⟩

/-- `ends_with` factors through `split_at` at `xs.length - needle.length`. -/
theorem specSliceEndsWith_splitAt {α : Type} {eq : α → α → Bool}
    {xs needle : List α} (h : specSliceEndsWith eq xs needle = true) :
    ∃ pre suf : List α,
      specSliceSplitAt xs (xs.length - needle.length) = some (pre, suf) ∧
        specSliceListEq eq suf needle = true := by
  unfold specSliceEndsWith at h
  have hEq := bool_and_right h
  exact ⟨xs.take (xs.length - needle.length),
    xs.drop (xs.length - needle.length),
    (specSliceSplitAt_some_iff xs (xs.length - needle.length)).mpr
      (Nat.sub_le xs.length needle.length),
    hEq⟩

/-! ## Pure-MIR Bodies (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for `<[elem]>::is_empty(&self) -> bool` using
`UnOp.ptrMetadata` and `BinOp.eq` against `0usize`.
Locals: `_0 : bool`, `_1 : &[elem]`, `_2 : usize`. -/
@[expose] noncomputable def sliceIsEmptyBody (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::slice::is_empty"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .ref .shared (.slice elem), .int .isize false]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)),
          .assign ⟨0, []⟩
            (.binaryOp .eq (.copy ⟨2, []⟩)
              (.constant ⟨.int .isize false, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `<[u8]>::get(idx).copied() -> Option<u8>` using
`UnOp.ptrMetadata`, `BinOp.lt`, `SwitchInt`, `.deref :: [.index 2]`, and
`Rvalue.aggregateOption`.
Locals: `_0 : Option<u8>`, `_1 : &[u8]`, `_2 : usize`, `_3 : usize`,
`_4 : bool`, `_5 : u8`. -/
@[expose] noncomputable def sliceGetCopiedU8Body : Body :=
  { identity := "anneal::stdlib_model::slice::get_copied_u8"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int .i8 false), .ref .shared (.slice (.int .i8 false)),
      .int .isize false, .int .isize false, .bool, .int .i8 false]
    basicBlocks := [
      -- bb0: _3 = ptrMetadata(_1); _4 = lt(_2, _3); switchInt(_4)
      { statements := [
          .assign ⟨3, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)),
          .assign ⟨4, []⟩ (.binaryOp .lt (.copy ⟨2, []⟩) (.copy ⟨3, []⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (idx < len): _5 = (*_1)[_2]; _0 = Some(_5); return
      { statements := [
          .assign ⟨5, []⟩ (.use (.copy ⟨1, [.deref, .index 2]⟩)),
          .assign ⟨0, []⟩
            (.aggregateOption 1 (.int .i8 false) (some (.copy ⟨5, []⟩)))
        ]
        terminator := .return_ },
      -- bb2 (idx >= len): _0 = None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int .i8 false) none)
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `<[u8]>::first().copied() -> Option<u8>` using
`UnOp.ptrMetadata`, `BinOp.eq`, `SwitchInt`, and
`.deref :: [.constantIndex 0 1 false]`.
Locals: `_0 : Option<u8>`, `_1 : &[u8]`, `_2 : usize`, `_3 : bool`, `_4 : u8`.
-/
@[expose] noncomputable def sliceFirstCopiedU8Body : Body :=
  { identity := "anneal::stdlib_model::slice::first_copied_u8"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int .i8 false), .ref .shared (.slice (.int .i8 false)),
      .int .isize false, .bool, .int .i8 false]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)),
          .assign ⟨3, []⟩
            (.binaryOp .eq (.copy ⟨2, []⟩)
              (.constant ⟨.int .isize false, .scalar 0⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 2)], otherwise := 1 } },
      { statements := [
          .assign ⟨4, []⟩
            (.use (.copy ⟨1, [.deref, .constantIndex 0 1 false]⟩)),
          .assign ⟨0, []⟩
            (.aggregateOption 1 (.int .i8 false) (some (.copy ⟨4, []⟩)))
        ]
        terminator := .return_ },
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int .i8 false) none)
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `<[u8]>::last().copied() -> Option<u8>` using
`UnOp.ptrMetadata`, `BinOp.eq`, `SwitchInt`, and
`.deref :: [.constantIndex 1 1 true]` (1-based offset from end).
Locals: `_0 : Option<u8>`, `_1 : &[u8]`, `_2 : usize`, `_3 : bool`, `_4 : u8`.
-/
@[expose] noncomputable def sliceLastCopiedU8Body : Body :=
  { identity := "anneal::stdlib_model::slice::last_copied_u8"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int .i8 false), .ref .shared (.slice (.int .i8 false)),
      .int .isize false, .bool, .int .i8 false]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)),
          .assign ⟨3, []⟩
            (.binaryOp .eq (.copy ⟨2, []⟩)
              (.constant ⟨.int .isize false, .scalar 0⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 2)], otherwise := 1 } },
      { statements := [
          .assign ⟨4, []⟩
            (.use (.copy ⟨1, [.deref, .constantIndex 1 1 true]⟩)),
          .assign ⟨0, []⟩
            (.aggregateOption 1 (.int .i8 false) (some (.copy ⟨4, []⟩)))
        ]
        terminator := .return_ },
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int .i8 false) none)
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem evalPrimitiveOperandV2_const_usize_zero
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState} :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.constant ⟨.int .isize false, .scalar 0⟩) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩, locals, mem) := by
  have hTr : truncateBits .isize (0 : BitVec 128) = (0 : BitVec 128) :=
    stdlib_truncateBits_ofNat_of_lt (uintMod_pos .isize)
  have hBne : (truncateBits .isize (0 : BitVec 128) !=
      (0 : BitVec 128)) = false := by
    rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit
  dsimp only
  rw [hBne, hTr]
  rfl

private theorem evalBinOp_eq_usize_zero (len : UInt64) :
    evalBinOp .eq
      (.scalar ⟨.isize, false,
        truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
      (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool (Nat.beq len.toNat 0)) := by
  have hLenLt : len.toNat < uintMod .isize := u64_toNat_lt len
  unfold evalBinOp decodeScalar
  dsimp only
  rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hLenLt]
  have hZ : (truncateBits .isize (BitVec.ofNat 128 0)).toNat = 0 := by
    rw [truncateBits_ofNat_toNat]; exact nat_mod_eq_of_lt (uintMod_pos .isize)
  rw [hZ]
  change Except.ok (Val.bool (decide (Int.ofNat len.toNat = Int.ofNat 0))) =
    Except.ok (Val.bool (Nat.beq len.toNat 0))
  cases h : Nat.beq len.toNat 0 with
  | true =>
    have hEq := (nat_beq_iff len.toNat 0).mp h
    rw [hEq]; rfl
  | false =>
    have hNe : ¬ (Int.ofNat len.toNat = Int.ofNat 0) := fun hi => by
      have hN : len.toNat = 0 := Int.ofNat.inj hi
      have ht := (nat_beq_iff len.toNat 0).mpr hN
      rw [h] at ht; cases ht
    rw [decide_eq_false hNe]

private theorem evalBinOp_lt_usize_u64 (idx : ScalarVal) (len : UInt64)
    (hW : idx.width = .isize) (hS : idx.signed = false) :
    evalBinOp .lt (.scalar idx)
      (.scalar ⟨.isize, false,
        truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩) =
      .ok (.bool (Nat.blt (uintVal idx) len.toNat)) := by
  have hLenLt : len.toNat < uintMod .isize := u64_toNat_lt len
  cases idx with
  | mk iw is ib =>
    dsimp only at hW hS
    subst hW; subst hS
    unfold evalBinOp decodeScalar uintVal
    dsimp only
    rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hLenLt]
    change Except.ok (Val.bool
      (decide (Int.ofNat (truncateBits .isize ib).toNat <
        Int.ofNat len.toNat))) =
      Except.ok (Val.bool
        (Nat.blt (truncateBits .isize ib).toNat len.toNat))
    cases h : Nat.blt (truncateBits .isize ib).toNat len.toNat with
    | true =>
      rw [decide_eq_true ((int_ofNat_lt_iff _ _).mpr ((nat_blt_iff _ _).mp h))]
    | false =>
      have hNlt : ¬ (Int.ofNat (truncateBits .isize ib).toNat <
          Int.ofNat len.toNat) := fun hi => by
        have ht := (nat_blt_iff _ _).mpr ((int_ofNat_lt_iff _ _).mp hi)
        rw [h] at ht; cases ht
      rw [decide_eq_false hNlt]

private theorem evalRvalueV2_ptrMetadata_slice {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {elem : MirTy}
    {p : PtrVal} {len : UInt64}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 =
      some (.ref .shared (.slice elem)))
    (hSlot : Trusted.MirSemantics.getElem? locals 1 =
      some (.immediate (some (.slicePtr p len))))
    (hSupp : isSupportedV2LocalTy (.ref .shared (.slice elem)) = true)
    (hRef : refValidInMem mem .shared (.slice elem) (.slicePtr p len) = .ok ()) :
    evalRvalueV2 bodyLocals locals mem (.int .isize false)
        (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)) =
      .ok (.scalar (mkUint .isize len.toNat), locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  have hNotSupp : (!isSupportedV2LocalTy (.ref .shared (.slice elem))) = false := by
    rw [hSupp]; rfl
  rw [hNotSupp, ite_false_of (fun hc => by cases hc),
    ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [hRef]
  rfl

private theorem isAligned_zero (a : Allocation) (byteOff : Nat) :
    isAligned a byteOff 0 = true := by
  unfold isAligned
  rw [Nat.ble_eq_true_of_le (Nat.zero_le a.alignLog2),
    show Nat.pow 2 0 = 1 from rfl]
  have hMod : Nat.mod byteOff 1 = 0 :=
    Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (nat_mod_lt byteOff (Nat.zero_lt_succ 0)))
  rw [hMod]
  rfl

private theorem loadIndirectV2_u8_ok {mem : MemoryState} {aid : AllocId}
    {a : Allocation} {byteOff : Nat} {b : UInt8}
    (hFind : findAllocation aid mem.allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a byteOff 1 = true)
    (hByte : Trusted.MirSemantics.getElem? a.bytes byteOff = some (.init b)) :
    loadIndirectV2 mem (.int .i8 false) ⟨aid, byteOff⟩ =
      .ok (some (.scalar (mkUint .i8 b.toNat))) := by
  have hDropTake : ((a.bytes.drop byteOff).take 1) = [.init b] := by
    have hGo : ∀ (xs : List AllocByte) (n : Nat),
        Trusted.MirSemantics.getElem? xs n = some (.init b) →
        (xs.drop n).take 1 = [.init b] := by
      intro xs n
      induction xs generalizing n with
      | nil => intro hg; cases n <;> cases hg
      | cons x rest ih =>
        cases n with
        | zero =>
          intro hg
          injection hg with hEq
          subst hEq; rfl
        | succ k =>
          intro hg
          exact ih k hg
    exact hGo a.bytes byteOff hByte
  have hRead : readBytes mem ⟨aid, byteOff⟩ 1 0 = .ok [.init b] := by
    unfold readBytes
    rw [hFind]
    dsimp only
    rw [hLive, hInB, isAligned_zero a byteOff, hDropTake]
    rfl
  have hDec : decodeValV2 profileV2TargetEndian (.int .i8 false) [.init b] =
      .ok (some (.scalar (mkUint .i8 b.toNat))) := by
    have hBLt : b.toNat < uintMod .i8 := by
      change b.toNat < 256; exact b.toBitVec.isLt
    have hTr : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
        BitVec.ofNat 128 b.toNat := stdlib_truncateBits_ofNat_of_lt hBLt
    have hBne : (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
        BitVec.ofNat 128 b.toNat) = false := by
      rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
    have hDecU : decodeUInt .little [b] = b.toNat := by
      change b.toNat + 256 * 0 = b.toNat
      rw [Nat.mul_zero, Nat.add_zero]
    change (match evalConstLit (.int .i8 false)
        (.scalar (BitVec.ofNat 128 (decodeUInt .little [b]))) with
      | Except.ok v => Except.ok (some v)
      | Except.error k => Except.error k) = _
    rw [hDecU]
    change (match (if (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
          BitVec.ofNat 128 b.toNat) = true then Except.error FaultKind.unsupported
        else Except.ok (Val.scalar ⟨.i8, false,
          truncateBits .i8 (BitVec.ofNat 128 b.toNat)⟩)) with
      | Except.ok v => Except.ok (some v)
      | Except.error k => Except.error k) = _
    rw [hBne, ite_false_of (fun hc => by cases hc)]
    rfl
  change (match readBytes mem ⟨aid, byteOff⟩ 1 0 with
    | Except.error k => Except.error k
    | Except.ok bytes =>
      decodeValV2 profileV2TargetEndian (.int .i8 false) bytes) = _
  rw [hRead]
  dsimp only
  rw [hDec]

private theorem evalRvalueV2_read_u8_slice_resolved {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {p : PtrVal} {len : UInt64} {aid : AllocId} {a : Allocation}
    {p0 : ProjectionElem} {off minLen idx : Nat} {fromEnd : Bool}
    {b : UInt8}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 =
      some (.ref .shared (.slice (.int .i8 false))))
    (hSlot : Trusted.MirSemantics.getElem? locals 1 =
      some (.immediate (some (.slicePtr p len))))
    (hRes : resolveIndexProjsV2 bodyLocals locals mem [p0] =
      .ok [.constantIndex off minLen fromEnd])
    (hOff : constantIndexOffset len.toNat off minLen fromEnd = .ok idx)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a (p.offsetBytes.toNat + idx) 1 = true)
    (hByte : Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + idx) =
      some (.init b)) :
    evalRvalueV2 bodyLocals locals mem (.int .i8 false)
        (.use (.copy ⟨1, [.deref, p0]⟩)) =
      .ok (.scalar (mkUint .i8 b.toNat), locals, mem) := by
  have hAddr : sliceElemAddrV2 mem (.int .i8 false) p len.toNat
      [.constantIndex off minLen fromEnd] =
      .ok (MirTy.int .i8 false, aid, p.offsetBytes.toNat + idx) := by
    change (match constantIndexOffset len.toNat off minLen fromEnd with
      | Except.error k => Except.error k
      | Except.ok i =>
        match p.allocId with
        | none => Except.error FaultKind.unsupported
        | some aid' =>
          match findAllocation aid' mem.allocations with
          | none => Except.error FaultKind.undefined
          | some a' =>
            if (!a'.live || !isInBounds a' (p.offsetBytes.toNat + i * 1) 1 ||
                !isAligned a' (p.offsetBytes.toNat + i * 1) 0) = true then
              Except.error FaultKind.undefined
            else
              Except.ok (MirTy.int .i8 false, aid',
                p.offsetBytes.toNat + i * 1 + 0)) = _
    rw [hOff]
    dsimp only
    rw [hAid]
    dsimp only
    rw [hFind]
    dsimp only
    rw [Nat.mul_one, Nat.add_zero, hLive, hInB,
      isAligned_zero a (p.offsetBytes.toNat + idx)]
    rfl
  have hLoad := loadIndirectV2_u8_ok hFind hLive hInB hByte
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [resolveIndexProjsV2]
  rw [hRes]
  dsimp only [consResolvedProjV2, readDerefProjectedV2]
  have hNe : (![p0].isEmpty) = true := rfl
  have hUns : isUnsizedTy (.slice (.int .i8 false)) = true := rfl
  rw [ite_false_of (fun hc => by cases hc), hNe, ite_true_of rfl, hUns,
    ite_true_of rfl]
  dsimp only [readDerefSliceV2]
  rw [hAddr]
  dsimp only
  rw [hLoad]
  rfl

private theorem tyHasDynV2_false_of_isSizedNoRefV2Ty
    (ty : MirTy) (h : isSizedNoRefV2Ty ty = true) :
    tyHasDynV2 ty = false := by
  cases ty with
  | bool | int _ _ | char | ordering | unit | never | enum _ | nonZero _ _ | float _ | simd _ _ _ | fnDef _ | fnPtr _ => rfl
  | option inner =>
    unfold isSizedNoRefV2Ty at h
    cases hI : isSizedNoRefV2Ty inner with
    | false => rw [hI] at h; cases h
    | true => exact tyHasDynV2_false_of_isSizedNoRefV2Ty inner hI
  | tuple _ | array _ _ | vec _ | box _ | ref _ _ | rawPtr _ _ | slice _
  | unsupported
  | str
  | rangeTo _
  | rangeFrom _
  | range _
  | struct_ _ _
  | recAdt _ _
  | recSelf _
  | adtEnum _ _
  | dynTrait _
  | dynMetadata _
  | fmtFormatter
  | union_ _ _
  | unsafeCell _
  | atomic _ | nonNull _ =>
    cases h

/-- `<[elem]>::is_empty` executes cleanly in Profile v2 on any valid shared
slice of a sized ref-free element type, preserving caller memory and returning
`Nat.beq len.toNat 0`. -/
theorem sliceIsEmpty_exec (elem : MirTy) (cm : CallerMemory) (p : PtrVal)
    (len : UInt64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hCM : validCallerMemory cm = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice elem)
      (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice elem)] [.slicePtr p len]) = true) :
    PureStdlibResultV2 (sliceIsEmptyBody elem)
      { args := [.slicePtr p len], callerMem := cm }
      (.bool (Nat.beq len.toNat 0)) := by
  have hSuppSlice : isSupportedV2LocalTy (.ref .shared (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  have hChkArg : checkValV2 (.slicePtr p len) (.ref .shared (.slice elem)) =
      true := by
    unfold checkValV2; rw [hPtrW]; rfl
  have hChkArgs : checkArgsMatchV2 [.slicePtr p len]
      [.ref .shared (.slice elem)] = true := by
    unfold checkArgsMatchV2; rw [hChkArg]; rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .shared (.slice elem)] [.slicePtr p len] = true := by
    unfold refsValidInMemList refsValidInMem
    rw [hRef]; rfl
  have hLocs : (sliceIsEmptyBody elem).locals.all isSupportedV2LocalTy = true := by
    unfold sliceIsEmptyBody; dsimp only [List.all]
    rw [hSuppSlice]; rfl
  have hNoRawList : tyListHasRawPtrV2 [.ref .shared (.slice elem)] = false := rfl
  have hNoDynList : tyListHasDynV2 [.ref .shared (.slice elem)] = false := by
    change (tyHasDynV2 elem || false) = false
    rw [tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem]
    rfl
  have hInit : initStateV2 (stdlibProg (sliceIsEmptyBody elem))
      { args := [.slicePtr p len], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.slicePtr p len)),
         .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChkArgs hRefs hDisj
      hNoRawList rfl rfl hNoDynList rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice rfl rfl hSuppSlice hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.bool (Nat.beq len.toNat 0))),
     .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_zero (evalBinOp_eq_usize_zero len))
      rfl rfl
  apply runsV2_done (out := .returned ⟨.bool (Nat.beq len.toNat 0), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem init_sliceGetCopiedU8 (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (idxSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hPtrW : p.width = .isize)
    (hIdx : checkVal (.scalar idxSv) (.int .isize false) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false)), .int .isize false]
        [.slicePtr p len, .scalar idxSv]) = true) :
    initStateV2 (stdlibProg sliceGetCopiedU8Body)
      { args := [.slicePtr p len, .scalar idxSv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.slicePtr p len)),
         .immediate (some (.scalar idxSv)), .immediate none, .immediate none,
         .immediate none]) := by
  have hChkArgs : checkArgsMatchV2 [.slicePtr p len, .scalar idxSv]
      [.ref .shared (.slice (.int .i8 false)), .int .isize false] = true := by
    unfold checkArgsMatchV2 checkValV2
    rw [hPtrW]
    change (true && (checkVal (.scalar idxSv) (.int .isize false) && true)) =
      true
    rw [hIdx]; rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .shared (.slice (.int .i8 false)), .int .isize false]
      [.slicePtr p len, .scalar idxSv] = true := by
    unfold refsValidInMemList refsValidInMem
    rw [hRef]; rfl
  exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs hRefs hDisj
    rfl rfl rfl

/-- Out-of-bounds `<[u8]>::get(idx).copied()` (`len ≤ idx`) executes cleanly
in Profile v2 and returns `Option::None`. -/
theorem sliceGetCopiedU8_exec_none (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (idxSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hPtrW : p.width = .isize)
    (hIdx : checkVal (.scalar idxSv) (.int .isize false) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false)), .int .isize false]
        [.slicePtr p len, .scalar idxSv]) = true)
    (hGe : len.toNat ≤ uintVal idxSv) :
    PureStdlibResultV2 sliceGetCopiedU8Body
      { args := [.slicePtr p len, .scalar idxSv], callerMem := cm }
      (.optionVal none) := by
  let ⟨hiW, hiS, _⟩ := checkVal_uint_elim hIdx
  have hInit := init_sliceGetCopiedU8 cm p len idxSv hCM hPtrW hIdx hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hBlt : Nat.blt (uintVal idxSv) len.toNat = false :=
    (nat_blt_false_iff _ _).mpr hGe
  have hLt := evalBinOp_lt_usize_u64 idxSv len hiW hiS
  rw [hBlt] at hLt
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice rfl rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        hLt)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 2 1
    [.immediate (some (.optionVal none)), .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_none_ok rfl) rfl rfl
  apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- In-bounds `<[u8]>::get(idx).copied()` (`idx < len`) executes cleanly in
Profile v2, reads byte `b` from the slice allocation, and returns `Some(b)`. -/
theorem sliceGetCopiedU8_exec_some (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (idxSv : ScalarVal) (aid : AllocId) (a : Allocation)
    (b : UInt8)
    (hCM : validCallerMemory cm = true)
    (hPtrW : p.width = .isize)
    (hIdx : checkVal (.scalar idxSv) (.int .isize false) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false)), .int .isize false]
        [.slicePtr p len, .scalar idxSv]) = true)
    (hLtNat : uintVal idxSv < len.toNat)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a (p.offsetBytes.toNat + uintVal idxSv) 1 = true)
    (hByte : Trusted.MirSemantics.getElem? a.bytes
      (p.offsetBytes.toNat + uintVal idxSv) = some (.init b)) :
    PureStdlibResultV2 sliceGetCopiedU8Body
      { args := [.slicePtr p len, .scalar idxSv], callerMem := cm }
      (.optionVal (some (.scalar (mkUint .i8 b.toNat)))) := by
  let ⟨hiW, hiS, hiWf⟩ := checkVal_uint_elim hIdx
  have hInit := init_sliceGetCopiedU8 cm p len idxSv hCM hPtrW hIdx hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hBlt : Nat.blt (uintVal idxSv) len.toNat = true :=
    (nat_blt_iff _ _).mpr hLtNat
  have hLt := evalBinOp_lt_usize_u64 idxSv len hiW hiS
  rw [hBlt] at hLt
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice rfl rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        hLt)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  have hRes : resolveIndexProjsV2 sliceGetCopiedU8Body.locals
      [.immediate none, .immediate (some (.slicePtr p len)),
       .immediate (some (.scalar idxSv)),
       .immediate (some (.scalar (mkUint .isize len.toNat))),
       .immediate (some (.bool true)), .immediate none]
      (entryMemoryWithCaller cm) [.index 2] =
      .ok [.constantIndex (uintVal idxSv) (uintVal idxSv + 1) false] := by
    cases idxSv with
    | mk iw is ib =>
      dsimp only at hiW hiS hiWf
      subst hiW; subst hiS
      unfold ScalarVal.wf at hiWf
      have hTr : truncateBits .isize ib = ib := eq_of_beq hiWf
      unfold uintVal
      dsimp only
      rw [hTr]
      rfl
  have hOff : constantIndexOffset len.toNat (uintVal idxSv)
      (uintVal idxSv + 1) false = .ok (uintVal idxSv) := by
    unfold constantIndexOffset
    rw [Nat.ble_eq_true_of_le hLtNat, (nat_blt_iff _ _).mpr hLtNat]; rfl
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_read_u8_slice_resolved rfl rfl hRes hOff hAid hFind
        hLive hInB hByte)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 b.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 1 2
    [.immediate (some (.optionVal (some (.scalar (mkUint .i8 b.toNat))))),
     .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar idxSv)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_some_ok rfl rfl rfl
        (checkValV2_mkUint .i8 b.toNat))
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_option_some (checkValV2_mkUint .i8 b.toNat)) rfl rfl)
      rfl
  apply runsV2_done
      (out := .returned ⟨.optionVal (some (.scalar (mkUint .i8 b.toNat))), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem init_sliceEndCopiedU8 (body : Body) (cm : CallerMemory)
    (p : PtrVal) (len : UInt64)
    (hBody : body = sliceFirstCopiedU8Body ∨ body = sliceLastCopiedU8Body)
    (hCM : validCallerMemory cm = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false))] [.slicePtr p len]) = true) :
    initStateV2 (stdlibProg body)
      { args := [.slicePtr p len], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.slicePtr p len)),
         .immediate none, .immediate none, .immediate none]) := by
  have hChkArgs : checkArgsMatchV2 [.slicePtr p len]
      [.ref .shared (.slice (.int .i8 false))] = true := by
    unfold checkArgsMatchV2 checkValV2; rw [hPtrW]; rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .shared (.slice (.int .i8 false))] [.slicePtr p len] = true := by
    unfold refsValidInMemList refsValidInMem; rw [hRef]; rfl
  cases hBody with
  | inl h =>
    subst h
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs hRefs hDisj
      rfl rfl rfl
  | inr h =>
    subst h
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs hRefs hDisj
      rfl rfl rfl

/-- `<[u8]>::first().copied()` on an empty slice (`len = 0`) returns `None`. -/
theorem sliceFirstCopiedU8_exec_none (cm : CallerMemory) (p : PtrVal)
    (len : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false))] [.slicePtr p len]) = true)
    (hZero : len.toNat = 0) :
    PureStdlibResultV2 sliceFirstCopiedU8Body
      { args := [.slicePtr p len], callerMem := cm } (.optionVal none) := by
  have hInit := init_sliceEndCopiedU8 sliceFirstCopiedU8Body cm p len
    (Or.inl rfl) hCM hPtrW hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hEq0 : Nat.beq len.toNat 0 = true := (nat_beq_iff _ _).mpr hZero
  have hEq := evalBinOp_eq_usize_zero len
  rw [hEq0] at hEq
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice rfl rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_zero hEq)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 2 1
    [.immediate (some (.optionVal none)), .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_none_ok rfl) rfl rfl
  apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `<[u8]>::first().copied()` on a non-empty slice (`0 < len`) returns
`Some(b)` for the byte at offset `p.offsetBytes`. -/
theorem sliceFirstCopiedU8_exec_some (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (aid : AllocId) (a : Allocation) (b : UInt8)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false))] [.slicePtr p len]) = true)
    (hPos : 0 < len.toNat)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a p.offsetBytes.toNat 1 = true)
    (hByte : Trusted.MirSemantics.getElem? a.bytes p.offsetBytes.toNat =
      some (.init b)) :
    PureStdlibResultV2 sliceFirstCopiedU8Body
      { args := [.slicePtr p len], callerMem := cm }
      (.optionVal (some (.scalar (mkUint .i8 b.toNat)))) := by
  have hInit := init_sliceEndCopiedU8 sliceFirstCopiedU8Body cm p len
    (Or.inl rfl) hCM hPtrW hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hNe0 : Nat.beq len.toNat 0 = false := by
    cases h : Nat.beq len.toNat 0 with
    | false => rfl
    | true =>
      have h0 := (nat_beq_iff _ _).mp h
      rw [h0] at hPos; cases hPos
  have hEq := evalBinOp_eq_usize_zero len
  rw [hNe0] at hEq
  have hOff : constantIndexOffset len.toNat 0 1 false = .ok 0 := by
    unfold constantIndexOffset
    rw [Nat.ble_eq_true_of_le hPos, (nat_blt_iff 0 len.toNat).mpr hPos]; rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice rfl rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_zero hEq)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_read_u8_slice_resolved rfl rfl rfl hOff hAid hFind hLive
        (by rw [Nat.add_zero]; exact hInB)
        (by rw [Nat.add_zero]; exact hByte))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 b.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 1 2
    [.immediate (some (.optionVal (some (.scalar (mkUint .i8 b.toNat))))),
     .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_some_ok rfl rfl rfl
        (checkValV2_mkUint .i8 b.toNat))
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_option_some (checkValV2_mkUint .i8 b.toNat)) rfl rfl)
      rfl
  apply runsV2_done
      (out := .returned ⟨.optionVal (some (.scalar (mkUint .i8 b.toNat))), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `<[u8]>::last().copied()` on an empty slice (`len = 0`) returns `None`. -/
theorem sliceLastCopiedU8_exec_none (cm : CallerMemory) (p : PtrVal)
    (len : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false))] [.slicePtr p len]) = true)
    (hZero : len.toNat = 0) :
    PureStdlibResultV2 sliceLastCopiedU8Body
      { args := [.slicePtr p len], callerMem := cm } (.optionVal none) := by
  have hInit := init_sliceEndCopiedU8 sliceLastCopiedU8Body cm p len
    (Or.inr rfl) hCM hPtrW hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hEq0 : Nat.beq len.toNat 0 = true := (nat_beq_iff _ _).mpr hZero
  have hEq := evalBinOp_eq_usize_zero len
  rw [hEq0] at hEq
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice rfl rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_zero hEq)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 2 1
    [.immediate (some (.optionVal none)), .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_none_ok rfl) rfl rfl
  apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `<[u8]>::last().copied()` on a non-empty slice (`0 < len`) returns
`Some(b)` for the byte at offset `p.offsetBytes + (len - 1)`. -/
theorem sliceLastCopiedU8_exec_some (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (aid : AllocId) (a : Allocation) (b : UInt8)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false))] [.slicePtr p len]) = true)
    (hPos : 0 < len.toNat)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a (p.offsetBytes.toNat + (len.toNat - 1)) 1 = true)
    (hByte : Trusted.MirSemantics.getElem? a.bytes
      (p.offsetBytes.toNat + (len.toNat - 1)) = some (.init b)) :
    PureStdlibResultV2 sliceLastCopiedU8Body
      { args := [.slicePtr p len], callerMem := cm }
      (.optionVal (some (.scalar (mkUint .i8 b.toNat)))) := by
  have hInit := init_sliceEndCopiedU8 sliceLastCopiedU8Body cm p len
    (Or.inr rfl) hCM hPtrW hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hNe0 : Nat.beq len.toNat 0 = false := by
    cases h : Nat.beq len.toNat 0 with
    | false => rfl
    | true =>
      have h0 := (nat_beq_iff _ _).mp h
      rw [h0] at hPos; cases hPos
  have hEq := evalBinOp_eq_usize_zero len
  rw [hNe0] at hEq
  have hOff : constantIndexOffset len.toNat 1 1 true = .ok (len.toNat - 1) := by
    unfold constantIndexOffset
    rw [Nat.ble_eq_true_of_le hPos]; rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice rfl rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_zero hEq)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_read_u8_slice_resolved rfl rfl rfl hOff hAid hFind hLive
        hInB hByte)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 b.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 1 2
    [.immediate (some (.optionVal (some (.scalar (mkUint .i8 b.toNat))))),
     .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_some_ok rfl rfl rfl
        (checkValV2_mkUint .i8 b.toNat))
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_option_some (checkValV2_mkUint .i8 b.toNat)) rfl rfl)
      rfl
  apply runsV2_done
      (out := .returned ⟨.optionVal (some (.scalar (mkUint .i8 b.toNat))), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-! ## `CoreContracts` Characterizations & Spec Bridges -/

/-- Characterization of trusted `CoreCallOp.sliceIsEmpty`: returns
`Nat.beq len.toNat 0` on any valid slice reference. -/
theorem coreCall_sliceIsEmpty_eq_spec {m : MemoryState} {reqMut : Mutability}
    {elem : MirTy} {p : PtrVal} {len : UInt64}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hRef : refValidInMem m reqMut (.slice elem) (.slicePtr p len) = .ok ()) :
    execCoreContractOpInfallible m (.sliceIsEmpty elem)
      [(.ref reqMut (.slice elem), .slicePtr p len)] .bool =
      .ok (.bool (Nat.beq len.toNat 0), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [mirTy_beq_refl elem, hElem]
  change (if (!true || !true || !true) = true then
      Except.error FaultKind.unsupported
    else match refValidInMem m reqMut (.slice elem) (.slicePtr p len) with
      | Except.error k => Except.error k
      | Except.ok () => Except.ok (Val.bool (Nat.beq len.toNat 0), m)) = _
  rw [hRef]
  rfl

/-- Bridge between trusted `CoreCallOp.sliceIsEmpty` and `specSliceIsEmpty`:
for any logical slice `xs` with `xs.length = len.toNat`,
`execCoreContractOpInfallible .sliceIsEmpty` returns `specSliceIsEmpty xs`. -/
theorem coreCall_sliceIsEmpty_eq_specSliceIsEmpty {α : Type} {m : MemoryState}
    {reqMut : Mutability} {elem : MirTy} {p : PtrVal} {len : UInt64}
    {xs : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hRef : refValidInMem m reqMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat) :
    execCoreContractOpInfallible m (.sliceIsEmpty elem)
      [(.ref reqMut (.slice elem), .slicePtr p len)] .bool =
      .ok (.bool (specSliceIsEmpty xs), m) := by
  unfold specSliceIsEmpty
  rw [hLen]
  exact coreCall_sliceIsEmpty_eq_spec hElem hRef

/-- Characterization of trusted panicking `CoreCallOp.sliceSplitAt` when
`len < mid`: `execSliceSplitAtOutcome` returns `.panicked`. -/
theorem coreCall_sliceSplitAt_panics_of_gt {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {p : PtrVal} {len : UInt64}
    {mid : Nat}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hGt : len.toNat < mid) :
    execSliceSplitAtOutcome m reqMut inMut elem p len mid = .panicked := by
  unfold execSliceSplitAtOutcome
  rw [hElem, hNoUpgrade]
  dsimp only
  rw [hRef]
  dsimp only
  rw [(nat_ble_false_iff mid len.toNat).mpr hGt]
  rfl

/-- Bridge between panicking trusted `CoreCallOp.sliceSplitAt` and total
`specSliceSplitAt`: whenever `specSliceSplitAt xs mid = none` (i.e.
`xs.length < mid`), `execSliceSplitAtOutcome` returns `.panicked`. -/
theorem coreCall_sliceSplitAt_panics_of_spec_none {α : Type} {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {p : PtrVal} {len : UInt64}
    {mid : Nat} {xs : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hNone : specSliceSplitAt xs mid = none) :
    execSliceSplitAtOutcome m reqMut inMut elem p len mid = .panicked := by
  have hGt : len.toNat < mid := by
    rw [← hLen]
    exact (specSliceSplitAt_none_iff xs mid).mp hNone
  exact coreCall_sliceSplitAt_panics_of_gt hElem hNoUpgrade hRef hGt

/-- Characterization of trusted `CoreCallOp.sliceSplitAt` when `mid ≤ len`:
returns prefix length `mid` and suffix length `len - mid`. -/
theorem coreCall_sliceSplitAt_ok_of_le {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {p p' : PtrVal} {len : UInt64} {mid : Nat}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLe : mid ≤ len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p mid = .ok p') :
    execSliceSplitAtOutcome m reqMut inMut elem p len mid =
      .ok (.tuple [.slicePtr p (UInt64.ofNat mid),
        .slicePtr p' (UInt64.ofNat (len.toNat - mid))]) m := by
  unfold execSliceSplitAtOutcome
  rw [hElem, hNoUpgrade]
  dsimp only
  rw [hRef]
  dsimp only
  rw [Nat.ble_eq_true_of_le hLe, hLay]
  dsimp only
  rw [hAdd]
  rfl

/-- Bridge between trusted `CoreCallOp.sliceSplitAt` and total
`specSliceSplitAt`: whenever `specSliceSplitAt xs mid = some (pre, suf)` with
`xs.length = len.toNat`, `execSliceSplitAtOutcome` returns subslice pointers
carrying exact lengths `pre.length` and `suf.length`. -/
theorem coreCall_sliceSplitAt_ok_of_spec_some {α : Type} {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {p p' : PtrVal} {len : UInt64} {mid : Nat} {xs pre suf : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hSome : specSliceSplitAt xs mid = some (pre, suf))
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p mid = .ok p') :
    execSliceSplitAtOutcome m reqMut inMut elem p len mid =
      .ok (.tuple [.slicePtr p (UInt64.ofNat pre.length),
        .slicePtr p' (UInt64.ofNat suf.length)]) m := by
  have ⟨hPre, hSuf⟩ := specSliceSplitAt_lengths hSome
  have hLe : mid ≤ len.toNat := by
    rw [← hLen]
    unfold specSliceSplitAt at hSome
    cases hB : Nat.ble mid xs.length with
    | false => rw [hB] at hSome; cases hSome
    | true => exact (nat_ble_iff mid xs.length).mp hB
  rw [hPre, hSuf, hLen]
  exact coreCall_sliceSplitAt_ok_of_le hElem hNoUpgrade hRef hLe hLay hAdd

end Anneal.Stdlib.Slice

end
