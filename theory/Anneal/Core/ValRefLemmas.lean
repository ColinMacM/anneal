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
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Bytes

public section

namespace Anneal.Core

open Trusted.MirAst Trusted.MirSemantics

/-!
# Value/Reference Helper Lemmas (`Anneal.Core.ValRefLemmas`)

Zero-TCB Pass-1 `@[simp]` and `rfl`/`cases v` simplification lemmas for
`Trusted.MirSemantics.refAllocIds`, `Trusted.MirSemantics.refsValidInMem`, and
`Trusted.MirSemantics.refAccessSpans` (plus `refsStayInCallerMem` and
`valueAccessSpans` wrappers).

Because `refAllocIds`, `refsValidInMem`, and `refAccessSpans` match on both
`MirTy` and `Val`, Lean's kernel blocks `rfl` when `v : Val` is a free
variable (for example, on raw-pointer or scalar parameters in Profile v2
function proofs). Exhaustive `cases v <;> rfl` lemmas here discharge those
goals in one `@[simp]` or `rw` step without generating `_sparseCasesOn`
splitters.
-/

/-! ## 1. `refAllocIds` Lemmas -/

@[simp] theorem refAllocIds_bool (v : Val) :
    refAllocIds .bool v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_int (w : IntWidth) (s : Bool) (v : Val) :
    refAllocIds (.int w s) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_unit (v : Val) :
    refAllocIds .unit v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_never (v : Val) :
    refAllocIds .never v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_char (v : Val) :
    refAllocIds .char v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_ordering (v : Val) :
    refAllocIds .ordering v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_enum (ety : EnumTy) (v : Val) :
    refAllocIds (.enum ety) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_rawPtr (mu : Mutability) (pt : MirTy) (v : Val) :
    refAllocIds (.rawPtr mu pt) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_slice (elem : MirTy) (v : Val) :
    refAllocIds (.slice elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_str (v : Val) :
    refAllocIds .str v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_vec (elem : MirTy) (v : Val) :
    refAllocIds (.vec elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_box (pt : MirTy) (v : Val) :
    refAllocIds (.box pt) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_rangeTo (elem : MirTy) (v : Val) :
    refAllocIds (.rangeTo elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_rangeFrom (elem : MirTy) (v : Val) :
    refAllocIds (.rangeFrom elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_range (elem : MirTy) (v : Val) :
    refAllocIds (.range elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_recAdt (id : Nat) (defn : MirTy) (v : Val) :
    refAllocIds (.recAdt id defn) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_recSelf (id : Nat) (v : Val) :
    refAllocIds (.recSelf id) v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_unsupported (v : Val) :
    refAllocIds .unsupported v = [] := by
  cases v <;> rfl

@[simp] theorem refAllocIds_ref_slice (reqMut : Mutability) (elem : MirTy)
    (p : PtrVal) (len : UInt64) :
    refAllocIds (.ref reqMut (.slice elem)) (.slicePtr p len) =
      match p.allocId with
      | some aid => [aid]
      | none => [] :=
  rfl

@[simp] theorem refAllocIds_ref_str (reqMut : Mutability) (p : PtrVal)
    (len : UInt64) :
    refAllocIds (.ref reqMut .str) (.slicePtr p len) =
      match p.allocId with
      | some aid => [aid]
      | none => [] :=
  rfl

@[simp] theorem refAllocIds_ref_ptr (reqMut : Mutability) (pt : MirTy)
    (p : PtrVal) :
    refAllocIds (.ref reqMut pt) (.ptr p) =
      match p.allocId with
      | some aid => [aid]
      | none => [] := by
  cases pt <;> rfl

@[simp] theorem refAllocIds_option_none (inner : MirTy) :
    refAllocIds (.option inner) (.optionVal none) = [] :=
  rfl

@[simp] theorem refAllocIds_option_some (inner : MirTy) (v : Val) :
    refAllocIds (.option inner) (.optionVal (some v)) =
      refAllocIds inner v :=
  rfl

@[simp] theorem refAllocIds_tuple (ts : List MirTy) (vs : List Val) :
    refAllocIds (.tuple ts) (.tuple vs) = refAllocIdsList ts vs :=
  rfl

@[simp] theorem refAllocIds_struct (lay : StructLayout) (ts : List MirTy)
    (vs : List Val) :
    refAllocIds (.struct_ lay ts) (.tuple vs) = refAllocIdsList ts vs :=
  rfl

@[simp] theorem refAllocIds_array (elem : MirTy) (n : Nat) (vs : List Val) :
    refAllocIds (.array elem n) (.array vs) = refAllocIdsArray elem vs :=
  rfl

@[simp] theorem refAllocIds_adtEnum (lay : AdtEnumLayout) (vs : List MirTy)
    (i : Nat) (p : Val) :
    refAllocIds (.adtEnum lay vs) (.adtVal i p) =
      match Trusted.MirSemantics.getElem? vs i with
      | some t => refAllocIds t p
      | none => [] :=
  rfl

@[simp] theorem refAllocIdsList_nil :
    refAllocIdsList [] [] = [] :=
  rfl

@[simp] theorem refAllocIdsList_cons (t : MirTy) (ts : List MirTy) (v : Val)
    (vs : List Val) :
    refAllocIdsList (t :: ts) (v :: vs) =
      refAllocIds t v ++ refAllocIdsList ts vs :=
  rfl

@[simp] theorem refAllocIdsArray_nil (elem : MirTy) :
    refAllocIdsArray elem [] = [] :=
  rfl

@[simp] theorem refAllocIdsArray_cons (elem : MirTy) (v : Val)
    (vs : List Val) :
    refAllocIdsArray elem (v :: vs) =
      refAllocIds elem v ++ refAllocIdsArray elem vs :=
  rfl

/-! ## 2. `refsValidInMem` Lemmas -/

@[simp] theorem refsValidInMem_bool (m : MemoryState) (v : Val) :
    refsValidInMem m .bool v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_int (m : MemoryState) (w : IntWidth) (s : Bool)
    (v : Val) :
    refsValidInMem m (.int w s) v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_unit (m : MemoryState) (v : Val) :
    refsValidInMem m .unit v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_never (m : MemoryState) (v : Val) :
    refsValidInMem m .never v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_char (m : MemoryState) (v : Val) :
    refsValidInMem m .char v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_ordering (m : MemoryState) (v : Val) :
    refsValidInMem m .ordering v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_enum (m : MemoryState) (ety : EnumTy)
    (v : Val) :
    refsValidInMem m (.enum ety) v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_rawPtr (m : MemoryState) (mu : Mutability)
    (pt : MirTy) (v : Val) :
    refsValidInMem m (.rawPtr mu pt) v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_slice (m : MemoryState) (elem : MirTy)
    (v : Val) :
    refsValidInMem m (.slice elem) v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_str (m : MemoryState) (v : Val) :
    refsValidInMem m .str v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_rangeTo (m : MemoryState) (elem : MirTy)
    (v : Val) :
    refsValidInMem m (.rangeTo elem) v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_rangeFrom (m : MemoryState) (elem : MirTy)
    (v : Val) :
    refsValidInMem m (.rangeFrom elem) v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_range (m : MemoryState) (elem : MirTy)
    (v : Val) :
    refsValidInMem m (.range elem) v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_recSelf (m : MemoryState) (id : Nat)
    (v : Val) :
    refsValidInMem m (.recSelf id) v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_unsupported (m : MemoryState) (v : Val) :
    refsValidInMem m .unsupported v = true := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_ref (m : MemoryState) (reqMut : Mutability)
    (pt : MirTy) (v : Val) :
    refsValidInMem m (.ref reqMut pt) v =
      match refValidInMem m reqMut pt v with
      | .ok () => true
      | .error _ => false := by
  cases v <;> rfl

@[simp] theorem refsValidInMem_option_none (m : MemoryState) (inner : MirTy) :
    refsValidInMem m (.option inner) (.optionVal none) = true :=
  rfl

@[simp] theorem refsValidInMem_option_some (m : MemoryState) (inner : MirTy)
    (v : Val) :
    refsValidInMem m (.option inner) (.optionVal (some v)) =
      refsValidInMem m inner v :=
  rfl

@[simp] theorem refsValidInMem_vec (m : MemoryState) (elem : MirTy)
    (bufPtr : PtrVal) (cap len : UInt64) :
    refsValidInMem m (.vec elem) (.vec bufPtr cap len) =
      match ownedValidInMem m true (.vec elem) (.vec bufPtr cap len) with
      | .ok () => true
      | .error _ => false :=
  rfl

@[simp] theorem refsValidInMem_box (m : MemoryState) (pt : MirTy)
    (boxP : PtrVal) (optLen : Option UInt64) :
    refsValidInMem m (.box pt) (.boxPtr boxP optLen) =
      match ownedValidInMem m true (.box pt) (.boxPtr boxP optLen) with
      | .ok () => true
      | .error _ => false :=
  rfl

@[simp] theorem refsValidInMem_tuple (m : MemoryState) (ts : List MirTy)
    (vs : List Val) :
    refsValidInMem m (.tuple ts) (.tuple vs) = refsValidInMemList m ts vs :=
  rfl

@[simp] theorem refsValidInMem_struct (m : MemoryState) (lay : StructLayout)
    (ts : List MirTy) (vs : List Val) :
    refsValidInMem m (.struct_ lay ts) (.tuple vs) =
      refsValidInMemList m ts vs :=
  rfl

@[simp] theorem refsValidInMem_recAdt (m : MemoryState) (id : Nat)
    (defn : MirTy) (v : Val) :
    refsValidInMem m (.recAdt id defn) v =
      match ownedValidInMem m true (.recAdt id defn) v with
      | .ok () => true
      | .error _ => false := by
  cases v <;> rfl

@[simp] theorem refsValidInMemList_nil (m : MemoryState) :
    refsValidInMemList m [] [] = true :=
  rfl

@[simp] theorem refsValidInMemList_cons (m : MemoryState) (t : MirTy)
    (ts : List MirTy) (v : Val) (vs : List Val) :
    refsValidInMemList m (t :: ts) (v :: vs) =
      (refsValidInMem m t v && refsValidInMemList m ts vs) :=
  rfl

theorem refsValidInMem_array_of_noHeapHandle (m : MemoryState) (elem : MirTy)
    (n : Nat) (vs : List Val) (h : tyHasHeapHandleV2 elem = false) :
    refsValidInMem m (.array elem n) (.array vs) =
      refsValidInMemArray m elem vs := by
  change
    (if tyHasHeapHandleV2 elem = true then
      match ownedValidInMem m true (.array elem n) (.array vs) with
      | .ok () => true
      | .error _ => false
    else refsValidInMemArray m elem vs) =
      refsValidInMemArray m elem vs
  rw [h]
  rfl

@[simp] theorem refsValidInMemArray_nil (m : MemoryState) (elem : MirTy) :
    refsValidInMemArray m elem [] = true :=
  rfl

@[simp] theorem refsValidInMemArray_cons (m : MemoryState) (elem : MirTy)
    (v : Val) (vs : List Val) :
    refsValidInMemArray m elem (v :: vs) =
      (refsValidInMem m elem v && refsValidInMemArray m elem vs) :=
  rfl

/-! ## 3. `refAccessSpans` Lemmas -/

@[simp] theorem refAccessSpans_bool (v : Val) :
    refAccessSpans .bool v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_int (w : IntWidth) (s : Bool) (v : Val) :
    refAccessSpans (.int w s) v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_unit (v : Val) :
    refAccessSpans .unit v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_never (v : Val) :
    refAccessSpans .never v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_char (v : Val) :
    refAccessSpans .char v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_ordering (v : Val) :
    refAccessSpans .ordering v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_enum (ety : EnumTy) (v : Val) :
    refAccessSpans (.enum ety) v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_rawPtr (mu : Mutability) (pt : MirTy)
    (v : Val) :
    refAccessSpans (.rawPtr mu pt) v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_slice (elem : MirTy) (v : Val) :
    refAccessSpans (.slice elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_str (v : Val) :
    refAccessSpans .str v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_rangeTo (elem : MirTy) (v : Val) :
    refAccessSpans (.rangeTo elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_rangeFrom (elem : MirTy) (v : Val) :
    refAccessSpans (.rangeFrom elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_range (elem : MirTy) (v : Val) :
    refAccessSpans (.range elem) v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_recSelf (id : Nat) (v : Val) :
    refAccessSpans (.recSelf id) v = [] := by
  cases v <;> rfl

@[simp] theorem refAccessSpans_unsupported (v : Val) :
    refAccessSpans .unsupported v = [] := by
  cases v <;> rfl

-- Use `dsimp only [refAccessSpans]` (pure delta/iota unfolding; never `simp`
-- or `unfold`) so no equation or `_sparseCasesOn` splitters are realized.
@[simp] theorem refAccessSpans_ref_slice (reqMut : Mutability) (elem : MirTy)
    (p : PtrVal) (len : UInt64) :
    refAccessSpans (.ref reqMut (.slice elem)) (.slicePtr p len) =
      match layoutOfTyV2 elem with
      | some lay =>
        match p.allocId with
        | some aid =>
          [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat,
            len.toNat * lay.size)]
        | none => []
      | none => [] := by
  dsimp only [refAccessSpans]
  cases layoutOfTyV2 elem <;> cases p.allocId <;> rfl

@[simp] theorem refAccessSpans_ref_str (reqMut : Mutability) (p : PtrVal)
    (len : UInt64) :
    refAccessSpans (.ref reqMut .str) (.slicePtr p len) =
      match p.allocId with
      | some aid =>
        [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat, len.toNat)]
      | none => [] :=
  rfl

@[simp] theorem refAccessSpans_ref_fmtFormatter (p : PtrVal) :
    refAccessSpans (.ref .mut .fmtFormatter) (.ptr p) =
      match p.allocId with
      | some aid => [(true, aid, p.offsetBytes.toNat, 1)]
      | none => [] :=
  rfl

@[simp] theorem refAccessSpans_ref_ptr (reqMut : Mutability) (pt : MirTy)
    (p : PtrVal) (hNotFmt : MirTy.beq pt .fmtFormatter = false := by rfl) :
    refAccessSpans (.ref reqMut pt) (.ptr p) =
      match layoutOfTyV2 pt with
      | some lay =>
        match p.allocId with
        | some aid =>
          [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat, lay.size)]
        | none => []
      | none => [] := by
  cases pt with
  | fmtFormatter => cases hNotFmt
  | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _
  | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _ | union_ _ _ | recAdt _ _
  | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | dynTrait _
  | dynMetadata _ | simd _ _ _ | fnDef _ | fnPtr _ | unsafeCell _ | atomic _ | nonNull _
  | unsupported =>
    dsimp only [refAccessSpans]
    cases layoutOfTyV2 _ <;> cases p.allocId <;> rfl

@[simp] theorem refAccessSpans_option_none (inner : MirTy) :
    refAccessSpans (.option inner) (.optionVal none) = [] :=
  rfl

@[simp] theorem refAccessSpans_option_some (inner : MirTy) (v : Val) :
    refAccessSpans (.option inner) (.optionVal (some v)) =
      refAccessSpans inner v :=
  rfl

@[simp] theorem refAccessSpans_tuple (ts : List MirTy) (vs : List Val) :
    refAccessSpans (.tuple ts) (.tuple vs) = refAccessSpansList ts vs :=
  rfl

@[simp] theorem refAccessSpans_struct (lay : StructLayout) (ts : List MirTy)
    (vs : List Val) :
    refAccessSpans (.struct_ lay ts) (.tuple vs) = refAccessSpansList ts vs :=
  rfl

@[simp] theorem refAccessSpans_array (elem : MirTy) (n : Nat) (vs : List Val) :
    refAccessSpans (.array elem n) (.array vs) = refAccessSpansArray elem vs :=
  rfl

@[simp] theorem refAccessSpans_adtEnum (lay : AdtEnumLayout) (vs : List MirTy)
    (i : Nat) (p : Val) :
    refAccessSpans (.adtEnum lay vs) (.adtVal i p) =
      match Trusted.MirSemantics.getElem? vs i with
      | some t => refAccessSpans t p
      | none => [] :=
  rfl

@[simp] theorem refAccessSpans_vec (elem : MirTy) (p : PtrVal)
    (cap len : UInt64) :
    refAccessSpans (.vec elem) (.vec p cap len) =
      ownedBufAccessSpans elem p cap :=
  rfl

@[simp] theorem refAccessSpans_box_slice (elem : MirTy) (p : PtrVal)
    (len : UInt64) :
    refAccessSpans (.box (.slice elem)) (.boxPtr p (some len)) =
      ownedBufAccessSpans elem p len :=
  rfl

@[simp] theorem refAccessSpans_box_sized (pt : MirTy) (p : PtrVal) :
    refAccessSpans (.box pt) (.boxPtr p none) =
      ownedBufAccessSpans pt p 1 := by
  cases pt <;> rfl

@[simp] theorem refAccessSpans_recAdt (j : Nat) (defn : MirTy) (v : Val) :
    refAccessSpans (.recAdt j defn) v =
      ownedHandleRecAccessSpans j defn defn v := by
  cases v <;> rfl

@[simp] theorem refAccessSpansList_nil :
    refAccessSpansList [] [] = [] :=
  rfl

@[simp] theorem refAccessSpansList_cons (t : MirTy) (ts : List MirTy) (v : Val)
    (vs : List Val) :
    refAccessSpansList (t :: ts) (v :: vs) =
      refAccessSpans t v ++ refAccessSpansList ts vs :=
  rfl

@[simp] theorem refAccessSpansArray_nil (elem : MirTy) :
    refAccessSpansArray elem [] = [] :=
  rfl

@[simp] theorem refAccessSpansArray_cons (elem : MirTy) (v : Val)
    (vs : List Val) :
    refAccessSpansArray elem (v :: vs) =
      refAccessSpans elem v ++ refAccessSpansArray elem vs :=
  rfl

/-! ## 4. Derived `refsStayInCallerMem` and `valueAccessSpans` Helpers -/

theorem refsStayInCallerMem_of_refAllocIds_nil (cm : CallerMemory) (ty : MirTy)
    (v : Val) (h : refAllocIds ty v = []) :
    refsStayInCallerMem cm ty v = true := by
  unfold refsStayInCallerMem
  rw [h]
  rfl

@[simp] theorem refsStayInCallerMem_rawPtr (cm : CallerMemory) (mu : Mutability)
    (pt : MirTy) (v : Val) :
    refsStayInCallerMem cm (.rawPtr mu pt) v = true :=
  refsStayInCallerMem_of_refAllocIds_nil cm (.rawPtr mu pt) v
    (refAllocIds_rawPtr mu pt v)

@[simp] theorem valueAccessSpans_rawPtr (m : MemoryState) (mu : Mutability)
    (pt : MirTy) (v : Val) :
    valueAccessSpans m (.rawPtr mu pt) v = [] :=
  refAccessSpans_rawPtr mu pt v

end Anneal.Core

end
