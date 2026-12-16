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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.MirWp

public section

namespace Anneal.Core

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-!
# Core Contract Safety Theorems & Canaries (`Anneal.Core.CoreContractCanaries`)

Pass-1 proofs and executable operational canaries covering:
- `Trusted.MirSemantics.CoreContracts` safety/frame/provenance invariants
  (`sliceIndexRange`, `sliceSplitAt`, `mem::replace`, `Option::take`,
  `Option::unwrap`, `checked_{add,mul,sub}`, `is_multiple_of`,
  `saturating_add`, `wrapping_{shl,shr}`, `leading_zeros`, `overflowing_*`,
  `cmp::{min,max}`)
- Concrete `ReachesResultV2` / `evalStepV2` positive and negative witnesses.
-/

/-! ## Helper Lemmas (Pass-1 Pure Kernel) -/

/-- Canary-local `Except` projection over `CoreCallOutcome`, mapping
`.panicked` to `corePanicTrap`. -/
noncomputable def coreOutcomeToExcept :
    CoreCallOutcome → Except FaultKind (Val × MemoryState)
  | .ok v m => .ok (v, m)
  | .panicked => .error corePanicTrap
  | .fault k => .error k

/-- Canary-local `Except` projection over `execCoreContractOpOutcome`. -/
noncomputable def execCoreContractOp (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  coreOutcomeToExcept (execCoreContractOpOutcome m op args dstTy)

/-- Canary-local `Except` projection over `execCoreCallWithMemOutcome`. -/
noncomputable def execCoreCallWithMem (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  coreOutcomeToExcept (execCoreCallWithMemOutcome m op args dstTy)

private theorem findAllocation_allocId {aid : AllocId} {xs : List Allocation}
    {a : Allocation} (h : findAllocation aid xs = some a) :
    a.allocId = aid := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    unfold findAllocation at h
    cases hEq : Nat.beq x.allocId aid with
    | false =>
      rw [hEq] at h
      exact ih h
    | true =>
      rw [hEq] at h
      injection h with hA
      subst hA
      exact Nat.eq_of_beq_eq_true hEq

private theorem findAllocation_replaceAllocation_ne {a' : Allocation}
    {aid : AllocId} {xs : List Allocation}
    (hNe : Nat.beq a'.allocId aid = false) :
    findAllocation aid (replaceAllocation a' xs) = findAllocation aid xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [replaceAllocation]
    cases hEq : Nat.beq x.allocId a'.allocId with
    | false =>
      cases hX : Nat.beq x.allocId aid with
      | false =>
        change findAllocation aid (x :: replaceAllocation a' rest) =
          findAllocation aid (x :: rest)
        unfold findAllocation
        rw [hX]
        exact ih
      | true =>
        change findAllocation aid (x :: replaceAllocation a' rest) =
          findAllocation aid (x :: rest)
        unfold findAllocation
        rw [hX]
        rfl
    | true =>
      have hxEq : x.allocId = a'.allocId := Nat.eq_of_beq_eq_true hEq
      have hxAid : Nat.beq x.allocId aid = false := by
        rw [hxEq]; exact hNe
      change findAllocation aid (a' :: rest) = findAllocation aid (x :: rest)
      unfold findAllocation
      rw [hNe, hxAid]
      rfl

private theorem writeBytes_preserves_other_allocations {m m' : MemoryState}
    {place : MemPlace} {alignLog2 : Nat} {bytes : List AllocByte}
    {aid : AllocId} (hNe : Nat.beq place.allocId aid = false)
    (hW : writeBytes m place alignLog2 bytes = .ok m') :
    findAllocation aid m'.allocations = findAllocation aid m.allocations ∧
    m'.nextAllocId = m.nextAllocId := by
  unfold writeBytes at hW
  cases hFind : findAllocation place.allocId m.allocations with
  | none => rw [hFind] at hW; cases hW
  | some a =>
    rw [hFind] at hW
    dsimp only at hW
    cases hLen : Nat.beq bytes.length 0 with
    | true =>
      rw [hLen] at hW
      cases hAl : !isAligned a place.offset alignLog2 with
      | true => rw [hAl] at hW; cases hW
      | false =>
        rw [hAl] at hW
        injection hW with hEq
        subst hEq
        exact ⟨rfl, rfl⟩
    | false =>
      rw [hLen] at hW
      cases hChk : (!a.live || !isInBounds a place.offset bytes.length ||
          !isAligned a place.offset alignLog2) with
      | true => rw [hChk] at hW; cases hW
      | false =>
        rw [hChk] at hW
        cases hMut : a.mutability
        · rw [hMut] at hW; cases hW
        · rw [hMut] at hW
          injection hW with hMem
          subst hMem
          have hAidA : a.allocId = place.allocId := findAllocation_allocId hFind
          have hNeA : Nat.beq a.allocId aid = false := by
            rw [hAidA]; exact hNe
          exact ⟨findAllocation_replaceAllocation_ne hNeA, rfl⟩

/-! ## Structural & Safety Contracts for `CoreContracts` -/

/-- Projecting a lifted `Except` result back through `coreOutcomeToExcept` is
the identity. -/
theorem coreCallOutcome_toExcept_ofExcept
    (e : Except FaultKind (Val × MemoryState)) :
    coreOutcomeToExcept (CoreCallOutcome.ofExcept e) = e := by
  cases e with
  | error k => rfl
  | ok r => cases r; rfl

/-- `Option::unwrap` on `None` panics. -/
theorem coreContract_optionUnwrap_none_panics (m : MemoryState)
    (inner : MirTy) :
    execCoreContractOpOutcome m (.optionUnwrap inner)
      [(.option inner, .optionVal none)] inner = .panicked := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [mirTy_beq_refl inner]
  rfl

/-- `slice::is_empty` agrees with `len.toNat == 0` on valid slices. -/
theorem coreContract_sliceIsEmpty_ok {m : MemoryState} {elem : MirTy}
    {reqMut : Mutability} {p : PtrVal} {len : UInt64}
    (hNoRef : isSizedNoRefV2Ty elem = true)
    (hValid : refValidInMem m reqMut (.slice elem) (.slicePtr p len) = .ok ()) :
    execCoreContractOp m (.sliceIsEmpty elem)
      [(.ref reqMut (.slice elem), .slicePtr p len)] .bool =
      .ok (.bool (Nat.beq len.toNat 0), m) := by
  have hE : execCoreContractOp m (.sliceIsEmpty elem)
      [(.ref reqMut (.slice elem), .slicePtr p len)] .bool =
      execCoreContractOpInfallible m (.sliceIsEmpty elem)
        [(.ref reqMut (.slice elem), .slicePtr p len)] .bool :=
    coreCallOutcome_toExcept_ofExcept _
  rw [hE]
  unfold execCoreContractOpInfallible
  dsimp only
  rw [mirTy_beq_refl elem, hNoRef]
  have hCond : (!true || !MirTy.beq .bool .bool || !true) = false := rfl
  have hIfFalse : ∀ {α : Type} (x y : α),
      (if false = true then x else y) = y := fun _ _ => rfl
  rw [hCond, hIfFalse, hValid]

/-- Any successful `execSliceSubsliceOutcome` preserves `MemoryState` and
`allocId` provenance and guarantees `startOff ≤ endOff ≤ len.toNat`. -/
theorem execSliceSubsliceOutcome_preserves_prov_and_bounds
    {m m' : MemoryState} {reqMut inMut : Mutability} {elem : MirTy}
    {p p' : PtrVal} {len len' : UInt64} {startOff endOff : Nat}
    (hOk : execSliceSubsliceOutcome m reqMut inMut elem p len startOff endOff =
      .ok (.slicePtr p' len') m') :
    m' = m ∧ p'.allocId = p.allocId ∧
    startOff ≤ endOff ∧ endOff ≤ len.toNat ∧
    len'.toNat = (UInt64.ofNat (endOff - startOff)).toNat := by
  unfold execSliceSubsliceOutcome at hOk
  cases hNoRef : isSizedNoRefV2Ty elem with
  | false => rw [hNoRef] at hOk; cases hOk
  | true =>
    rw [hNoRef] at hOk
    cases hMut :
        (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) with
    | true => rw [hMut] at hOk; cases hOk
    | false =>
      rw [hMut] at hOk
      cases hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) with
      | error k => rw [hRef] at hOk; cases hOk
      | ok u =>
        rw [hRef] at hOk
        dsimp only at hOk
        cases hBnd :
            (!Nat.ble startOff endOff || !Nat.ble endOff len.toNat) with
        | true => rw [hBnd] at hOk; cases hOk
        | false =>
          rw [hBnd] at hOk
          cases hLay : layoutOfTyV2 elem with
          | none => rw [hLay] at hOk; cases hOk
          | some lay =>
            rw [hLay] at hOk
            dsimp only at hOk
            cases hAdd : ptrAddInMem m lay.size p startOff with
            | error k => rw [hAdd] at hOk; cases hOk
            | ok pAdd =>
              rw [hAdd] at hOk
              injection hOk with hEqV hEqM
              injection hEqV with hPEq hLenEq
              have hProvEq : pAdd.allocId = p.allocId := by
                unfold ptrAddInMem at hAdd
                change (if !Nat.blt (startOff * lay.size) isizeMaxBytes then
                    Except.error FaultKind.undefined
                  else
                    match p.allocId with
                    | none =>
                      if Nat.beq (startOff * lay.size) 0 then Except.ok p
                      else .error .undefined
                    | some aid =>
                      match findAllocation aid m.allocations with
                      | none => .error .undefined
                      | some a =>
                        if !a.live || !Nat.ble (p.offsetBytes.toNat +
                            startOff * lay.size) a.bytes.length then
                          .error .undefined
                        else
                          .ok { p with
                            offsetBytes := UInt64.ofNat (p.offsetBytes.toNat +
                              startOff * lay.size) }) = .ok pAdd at hAdd
                cases hLim : Nat.blt (startOff * lay.size) isizeMaxBytes with
                | false => rw [hLim] at hAdd; cases hAdd
                | true =>
                  rw [hLim] at hAdd
                  change (match p.allocId with
                    | none =>
                      if Nat.beq (startOff * lay.size) 0 then Except.ok p
                      else Except.error FaultKind.undefined
                    | some aid =>
                      match findAllocation aid m.allocations with
                      | none => Except.error FaultKind.undefined
                      | some a =>
                        if !a.live || !Nat.ble (p.offsetBytes.toNat +
                            startOff * lay.size) a.bytes.length then
                          Except.error FaultKind.undefined
                        else
                          Except.ok { p with
                            offsetBytes := UInt64.ofNat (p.offsetBytes.toNat +
                              startOff * lay.size) }) = .ok pAdd at hAdd
                  cases hAid : p.allocId with
                  | none =>
                    rw [hAid] at hAdd
                    cases hZ : Nat.beq (startOff * lay.size) 0 with
                    | false => rw [hZ] at hAdd; cases hAdd
                    | true =>
                      rw [hZ] at hAdd
                      injection hAdd with hP0
                      rw [← hP0, hAid]
                  | some aid =>
                    rw [hAid] at hAdd
                    dsimp only at hAdd
                    cases hF : findAllocation aid m.allocations with
                    | none => rw [hF] at hAdd; cases hAdd
                    | some a =>
                      rw [hF] at hAdd
                      dsimp only at hAdd
                      cases hOkB :
                          (!a.live || !Nat.ble (p.offsetBytes.toNat +
                            startOff * lay.size) a.bytes.length) with
                      | true => rw [hOkB] at hAdd; cases hAdd
                      | false =>
                        rw [hOkB] at hAdd
                        injection hAdd with hP1
                        rw [← hP1]
              have hBle1 : Nat.ble startOff endOff = true := by
                cases h1 : Nat.ble startOff endOff with
                | true => rfl
                | false => rw [h1] at hBnd; cases hBnd
              have hBle2 : Nat.ble endOff len.toNat = true := by
                cases h2 : Nat.ble endOff len.toNat with
                | true => rfl
                | false =>
                  cases h1 : Nat.ble startOff endOff <;>
                    rw [h1, h2] at hBnd <;> cases hBnd
              refine ⟨hEqM.symm, ?_, Nat.le_of_ble_eq_true hBle1,
                Nat.le_of_ble_eq_true hBle2, ?_⟩
              · rw [← hPEq]; exact hProvEq
              · rw [← hLenEq]

/-- An out-of-bounds range subslice panics. -/
theorem execSliceSubsliceOutcome_oob_panics {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {p : PtrVal} {len : UInt64}
    {startOff endOff : Nat}
    (hNoRef : isSizedNoRefV2Ty elem = true)
    (hMut :
      (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) = false)
    (hValid : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hOob : (!Nat.ble startOff endOff || !Nat.ble endOff len.toNat) = true) :
    execSliceSubsliceOutcome m reqMut inMut elem p len startOff endOff =
      .panicked := by
  unfold execSliceSubsliceOutcome
  rw [hNoRef]
  rw [hMut]
  rw [hValid]
  dsimp only
  rw [hOob]
  rfl

/-- `mem::replace` / `Option::take` preserve every unrelated allocation id
in memory as well as `nextAllocId`. -/
theorem execMemReplace_preserves_other_allocs {m m' : MemoryState}
    {ty : MirTy} {p : PtrVal} {srcVal oldVal : Val} {aid otherId : AllocId}
    (hAlloc : p.allocId = some aid)
    (hNe : Nat.beq aid otherId = false)
    (hOk : execMemReplace m ty p srcVal = .ok (oldVal, m')) :
    findAllocation otherId m'.allocations =
      findAllocation otherId m.allocations ∧
    m'.nextAllocId = m.nextAllocId := by
  unfold execMemReplace at hOk
  cases hGuard : (!(isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) ||
      !checkValV2 srcVal ty) with
  | true => rw [hGuard] at hOk; cases hOk
  | false =>
    rw [hGuard] at hOk
    cases hRefs : refsValidInMem m ty srcVal with
    | false => rw [hRefs] at hOk; cases hOk
    | true =>
      rw [hRefs] at hOk
      cases hOld : refValidInMem m .mut ty (.ptr p) with
      | error k => rw [hOld] at hOk; cases hOk
      | ok u =>
        cases u
        rw [hOld] at hOk
        dsimp only at hOk
        cases hLay : layoutOfTyV2 ty with
        | none => rw [hLay] at hOk; cases hOk
        | some lay =>
          rw [hLay, hAlloc] at hOk
          dsimp only at hOk
          cases hFind : findAllocation aid m.allocations with
          | none => rw [hFind] at hOk; cases hOk
          | some a =>
            rw [hFind] at hOk
            dsimp only at hOk
            cases hMut : (!a.live || (Nat.blt 0 lay.size &&
                !Mutability.beq a.mutability .mut)) with
            | true => rw [hMut] at hOk; cases hOk
            | false =>
              rw [hMut] at hOk
              cases hLoad : loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
              | error k => rw [hLoad] at hOk; cases hOk
              | ok optOld =>
                rw [hLoad] at hOk
                cases optOld with
                | none => cases hOk
                | some loaded =>
                  dsimp only at hOk
                  cases hDisj : !spansPairwiseDisjoint
                      (valueAccessSpansList m [.ref .mut ty, ty]
                        [.ptr p, srcVal]) with
                  | true => rw [hDisj] at hOk; cases hOk
                  | false =>
                    rw [hDisj] at hOk
                    let place := MemPlace.mk aid p.offsetBytes.toNat
                    cases hStore : storeIndirectV2 m ty place srcVal with
                    | error k => rw [hStore] at hOk; cases hOk
                    | ok m1 =>
                      rw [hStore] at hOk
                      injection hOk with hPair
                      have hMemEq : m1 = m' := congrArg Prod.snd hPair
                      rw [← hMemEq]
                      unfold storeIndirectV2 at hStore
                      rw [hLay] at hStore
                      dsimp only at hStore
                      cases hEnc : encodeValV2 profileV2TargetEndian ty srcVal with
                      | error k => rw [hEnc] at hStore; cases hStore
                      | ok encBytes =>
                        rw [hEnc] at hStore
                        exact writeBytes_preserves_other_allocations hNe hStore

/-- `checked_add` agrees with `truncateScalarWithHostOverflow` overflow
detection. -/
theorem execCheckedArith_add_iff {w : IntWidth} {s : Bool}
    {lSv rSv : ScalarVal} {m : MemoryState} :
    (execCheckedArith .add w s lSv rSv m = .ok (.optionVal none, m) ↔
      ∃ sv, truncateScalarWithHostOverflow w s
        (decodeScalar lSv + decodeScalar rSv) = .ok (sv, true)) := by
  unfold execCheckedArith
  dsimp only
  cases hTr : truncateScalarWithHostOverflow w s
      (decodeScalar lSv + decodeScalar rSv) with
  | error k =>
    constructor
    · intro h; cases h
    · intro h
      let ⟨_, hEq⟩ := h
      cases hEq
  | ok p =>
    cases p with
    | mk sv ovf =>
      cases ovf with
      | false =>
        constructor
        · intro h; cases h
        · intro h
          let ⟨_, hEq⟩ := h
          injection hEq with hP
          have hF : false = true := congrArg Prod.snd hP
          cases hF
      | true =>
        constructor
        · intro _; exact ⟨sv, rfl⟩
        · intro _; rfl

/-! ## Concrete Operational Canaries (`execCoreContractOp` & `StepV2`) -/

@[expose] def canaryUsizeTy : MirTy := .int .isize false
@[expose] def canaryU8Ty : MirTy := .int .i8 false
@[expose] def canaryU32Ty : MirTy := .int .i32 false
@[expose] def canaryU64Ty : MirTy := .int .i64 false

@[expose] def canaryU8Val (n : Nat) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

@[expose] def canaryUsizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

@[expose] def canaryU64Val (n : Nat) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

@[expose] def mkCanarySliceMemAligned (alignLog2 : Nat) (bytes : List UInt8) :
    MemoryState :=
  let alloc : Allocation := {
    allocId := 2
    alignLog2 := alignLog2
    mutability := .mut
    bytes := bytes.map (fun b => AllocByte.init b none)
    live := true
  }
  { nextAllocId := 3, allocations := [alloc] }

@[expose] def mkCanarySliceMem (bytes : List UInt8) : MemoryState :=
  mkCanarySliceMemAligned 0 bytes

/-- Canary 1: `<[u8] as Index<Range<usize>>>::index` succeeds on `&s[1..3]`
with provenance preserved and pointer offset advanced by 1. -/
theorem canary_sliceIndexRange_ok :
    let m := mkCanarySliceMem [10, 20, 30, 40]
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    execCoreContractOp m (.sliceIndexRange .shared canaryU8Ty)
      [(.ref .shared (.slice canaryU8Ty), .slicePtr p 4),
       (.range canaryUsizeTy, .range 1 3)]
      (.ref .shared (.slice canaryU8Ty)) =
      .ok (.slicePtr ⟨some 2, 1, .isize⟩ 2, m) := by
  unfold execCoreContractOp execCoreContractOpOutcome
    execCoreContractOpInfallible execSliceSubsliceOutcome isSizedNoRefV2Ty
    refValidInMem sliceFromRawPartsCheck sliceRefRawCheck findAllocation
    layoutOfTyV2 layoutOfTy intLayout ptrAddInMem
    isInBounds isAligned isSliceAllInit
  rfl

/-- Canary 2: `<[u8] as Index<Range<usize>>>::index` fails closed via
`corePanicTrap` when `end > len`. -/
theorem canary_sliceIndexRange_oob_traps :
    let m := mkCanarySliceMem [10, 20, 30, 40]
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    execCoreContractOp m (.sliceIndexRange .shared canaryU8Ty)
      [(.ref .shared (.slice canaryU8Ty), .slicePtr p 4),
       (.range canaryUsizeTy, .range 2 5)]
      (.ref .shared (.slice canaryU8Ty)) =
      .error corePanicTrap := by
  unfold execCoreContractOp execCoreContractOpOutcome
    execCoreContractOpInfallible execSliceSubsliceOutcome isSizedNoRefV2Ty
    refValidInMem sliceFromRawPartsCheck sliceRefRawCheck findAllocation
    layoutOfTyV2 layoutOfTy intLayout
    isInBounds isAligned isSliceAllInit corePanicTrap
  rfl

/-- Canary 3: `core::slice::split_at` on `4`-byte slice at `mid = 2` returns
disjoint `2`-byte subslices preserving `allocId = 2`. -/
theorem canary_sliceSplitAt_ok :
    let m := mkCanarySliceMem [10, 20, 30, 40]
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    let sliceRefTy := MirTy.ref .shared (.slice canaryU8Ty)
    execCoreContractOp m (.sliceSplitAt .shared canaryU8Ty)
      [(sliceRefTy, .slicePtr p 4),
       (canaryUsizeTy, canaryUsizeVal 2)]
      (.tuple [sliceRefTy, sliceRefTy]) =
      .ok (.tuple [.slicePtr p 2, .slicePtr ⟨some 2, 2, .isize⟩ 2], m) := by
  unfold execCoreContractOp execCoreContractOpOutcome
    execCoreContractOpInfallible execSliceSplitAtCall execSliceSplitAtOutcome
    isSizedNoRefV2Ty
    refValidInMem sliceFromRawPartsCheck sliceRefRawCheck findAllocation
    layoutOfTyV2 layoutOfTy intLayout ptrAddInMem
    isInBounds isAligned isSliceAllInit canaryUsizeVal
  rfl

/-- Canary 4: `u64::is_multiple_of` matches Rust on `(0, 0)`, `(5, 0)`, and
`(6, 3)`. -/
theorem canary_isMultipleOf_cases :
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i64 false)
      [(canaryU64Ty, canaryU64Val 0), (canaryU64Ty, canaryU64Val 0)] .bool =
      .ok (.bool true, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i64 false)
      [(canaryU64Ty, canaryU64Val 5), (canaryU64Ty, canaryU64Val 0)] .bool =
      .ok (.bool false, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i64 false)
      [(canaryU64Ty, canaryU64Val 6), (canaryU64Ty, canaryU64Val 3)] .bool =
      .ok (.bool true, MemoryState.empty) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    unfold execCoreContractOp execCoreContractOpOutcome
      execCoreContractOpInfallible canaryU64Val
    rfl)

/-- Canary 5: `checked_add`, `saturating_add`, `wrapping_shl`, `leading_zeros`,
and `overflowing_sub` match Rust `u8` semantics. -/
theorem canary_scalar_ops :
    execCoreContractOp MemoryState.empty (.numCheckedAdd .i8 false)
      [(canaryU8Ty, canaryU8Val 250), (canaryU8Ty, canaryU8Val 10)]
      (.option canaryU8Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingAdd .i8 false)
      [(canaryU8Ty, canaryU8Val 250), (canaryU8Ty, canaryU8Val 10)] canaryU8Ty =
      .ok (canaryU8Val 255, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numWrappingShl .i8 false)
      [(canaryU8Ty, canaryU8Val 1),
       (canaryU32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩)]
      canaryU8Ty = .ok (canaryU8Val 2, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i8 false)
      [(canaryU8Ty, canaryU8Val 0x0f)] canaryU32Ty =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 4⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingSub .i8 false)
      [(canaryU8Ty, canaryU8Val 0), (canaryU8Ty, canaryU8Val 1)]
      (.tuple [canaryU8Ty, .bool]) =
      .ok (.tuple [canaryU8Val 255, .bool true], MemoryState.empty) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold execCoreContractOp execCoreContractOpOutcome
      execCoreContractOpInfallible execCheckedArith execOverflowingArith
      saturateScalar evalShiftOp leadingZerosFrom
      decodeScalar truncateScalar truncateBits canaryU8Val
    rfl)

/-- Canary 6: single-step `evalStepV2` constructs `Some(77u8)`, computes
`discriminant` (`1`), downcasts `(opt as Some).0`, and reaches `return_`. -/
theorem canary_evalStepV2_option_roundtrip :
    let body : Body := {
      argumentCount := 1
      locals := [canaryU8Ty, canaryU8Ty, .option canaryU8Ty, .int .isize true]
      basicBlocks := [
        {
          statements := [
            .assign ⟨2, []⟩
              (.aggregateOption 1 canaryU8Ty (some (.copy ⟨1, []⟩))),
            .assign ⟨3, []⟩ (.discriminant ⟨2, []⟩)
          ]
          terminator := .switchInt (.copy ⟨3, []⟩) {
            branches := [(1, 1)]
            otherwise := 2
          }
        },
        {
          statements := [
            .assign ⟨0, []⟩
              (.use (.copy ⟨2, [.downcast 1, .field 0 canaryU8Ty]⟩))
          ]
          terminator := .return_
        },
        {
          statements := []
          terminator := .unreachable
        }
      ]
    }
    let prog : Program := {
      bodies := [body]
      entryDefId := 0
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .unit
    }
    let q : Query := { args := [canaryU8Val 77], callerMem := ⟨[]⟩ }
    BehaviorV2 prog q (.returned ⟨canaryU8Val 77, ⟨[]⟩⟩) := by
  intro body prog q
  exact (spec_and_behaviorV2_of_exec_eq (p := prog) (q := q)
    (out := .returned ⟨canaryU8Val 77, ⟨[]⟩⟩) (fuel := 10) rfl).2.1

/-- Canary 7: `core::mem::replace::<u8>` reads `42`, writes `99`, and
preserves memory round-trip through `loadIndirectV2`. -/
theorem canary_memReplace_roundtrip :
    let m0 := mkCanarySliceMem [42]
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    match execCoreContractOp m0 (.memReplace canaryU8Ty)
        [(.ref .mut canaryU8Ty, .ptr p), (canaryU8Ty, canaryU8Val 99)]
        canaryU8Ty with
    | .ok (oldVal, m1) =>
      oldVal = canaryU8Val 42 ∧
      loadIndirectV2 m1 canaryU8Ty ⟨2, 0⟩ = .ok (some (canaryU8Val 99))
    | .error _ => False := by
  unfold execCoreContractOp execCoreContractOpOutcome
    execCoreContractOpInfallible execMemReplace isSizedNoRefV2Ty refValidInMem
    checkValV2 checkVal Val.ty? refsValidInMem layoutOfTyV2 layoutOfTy
    intLayout findAllocation
    loadIndirectV2 storeIndirectV2 readBytes writeBytes encodeValV2
    decodeValV2 encodeVal decodeVal replaceAllocation isInBounds isAligned
    spansPairwiseDisjoint spanDisjointWith spanDisjoint valueAccessSpansList
    tyListHasNestedHeapHandleV2 tyHasNestedHeapHandleV2 refAccessSpansList
    refAccessSpans ownedHandleAccessSpans canaryU8Val
  exact ⟨rfl, rfl⟩

/-- Canary 8: `core::cmp::min` tie returns `self` (`lSv`) and `core::cmp::max`
tie returns `other` (`rSv`), matching `library/core/src/cmp.rs:1038,1077`
(distinguished via `ScalarVal` inputs with distinct un-truncated upper bits
that decode to the same `i8`/`u8` mathematical value). -/
theorem canary_cmp_min_max_tie_break :
    let lU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 5⟩
    let rU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 261⟩
    let lI8 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 255⟩
    let rI8 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 511⟩
    execCoreContractOp MemoryState.empty (.cmpMin .i8 false)
      [(canaryU8Ty, .scalar lU8), (canaryU8Ty, .scalar rU8)] canaryU8Ty =
      .ok (.scalar lU8, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.cmpMax .i8 false)
      [(canaryU8Ty, .scalar lU8), (canaryU8Ty, .scalar rU8)] canaryU8Ty =
      .ok (.scalar rU8, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.cmpMin .i8 true)
      [(.int .i8 true, .scalar lI8), (.int .i8 true, .scalar rI8)]
      (.int .i8 true) =
      .ok (.scalar lI8, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.cmpMax .i8 true)
      [(.int .i8 true, .scalar lI8), (.int .i8 true, .scalar rI8)]
      (.int .i8 true) =
      .ok (.scalar rI8, MemoryState.empty) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    unfold execCoreContractOp execCoreContractOpOutcome
      execCoreContractOpInfallible decodeScalar truncateBits
    rfl)

/-- Canary 9: `isSizedNoRefV2Ty` and `isNicheFreeOptionPayloadV2` fail closed
on `#[repr(Rust)]` tuples (`(u8, u32, u8)` and `OverflowPair`), ranges
(`Range<usize>`, `RangeTo<usize>`, `RangeFrom<usize>`), and nested options
(`&Option<Option<u8>>`), and `BodyStaticAdmittedV2` rejects a body containing
`&(u8, u32, u8)`. -/
theorem canary_univariant_and_nested_option_refused :
    let reorderedTuple :=
      MirTy.tuple [canaryU8Ty, canaryU32Ty, canaryU8Ty]
    let overflowPair := MirTy.tuple [canaryU8Ty, .bool]
    let sliceTuple := MirTy.tuple [canaryU8Ty, canaryU32Ty]
    let badBody : Body := {
      identity := "canary::bad_tuple_ref"
      argumentCount := 1
      locals := [.unit, .ref .shared reorderedTuple]
      basicBlocks := [{ statements := [], terminator := .return_ }]
    }
    let prog : Program := {
      bodies := [badBody]
      entryDefId := 0
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .unit
    }
    isSizedNoRefV2Ty reorderedTuple = false ∧
    isSizedNoRefV2Ty overflowPair = false ∧
    isSizedNoRefV2Ty (.range canaryUsizeTy) = false ∧
    isSizedNoRefV2Ty (.rangeTo canaryUsizeTy) = false ∧
    isSizedNoRefV2Ty (.rangeFrom canaryUsizeTy) = false ∧
    isSizedNoRefV2Ty (.option (.option canaryU8Ty)) = false ∧
    isNicheFreeOptionPayloadV2 reorderedTuple = false ∧
    isNicheFreeOptionPayloadV2 (.range canaryUsizeTy) = false ∧
    isSupportedV2LocalTy (.ref .shared reorderedTuple) = false ∧
    isSupportedV2LocalTy (.option reorderedTuple) = false ∧
    isSupportedV2LocalTy (.ref .shared (.slice sliceTuple)) = false ∧
    isSupportedV2LocalTy (.ref .shared (.option (.option canaryU8Ty))) = false ∧
    BodyStaticAdmittedV2 prog badBody = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hAll :
      ({
        identity := "canary::bad_tuple_ref"
        argumentCount := 1
        locals := [.unit,
          .ref .shared (MirTy.tuple [canaryU8Ty, canaryU32Ty, canaryU8Ty])]
        basicBlocks := [{ statements := [], terminator := .return_ }]
      } : Body).locals.all isSupportedV2LocalTy = false := rfl
  unfold BodyStaticAdmittedV2
  dsimp only
  rw [hAll, Bool.and_false, Bool.false_and]

/-- Canary 10: local tuples (`(bool, u64, u32)`, `(&[u8], &[u8])`), local
`Range<usize>`, `Option<u64>`, and `&mut Option<u64>` remain admitted. -/
theorem canary_supported_locals_and_opt_ref_preserved :
    isSupportedV2LocalTy (.tuple [.bool, canaryU64Ty, canaryU32Ty]) = true ∧
    isSupportedV2LocalTy
      (.tuple [.ref .shared (.slice canaryU8Ty),
        .ref .shared (.slice canaryU8Ty)]) = true ∧
    isSupportedV2LocalTy (.option canaryU64Ty) = true ∧
    isSupportedV2LocalTy (.range canaryUsizeTy) = true ∧
    isSupportedV2LocalTy (.ref .mut (.option canaryU64Ty)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Canary 11: 128-bit checked, saturating, and overflowing arithmetic preserve
mathematical host overflow detection (`intHostOverflow`) alongside in-bounds
execution. -/
theorem canary_i128_overflow_contracts :
    let u128Ty : MirTy := .int .i128 false
    let i128Ty : MirTy := .int .i128 true
    let u128Max : ScalarVal :=
      ⟨.i128, false, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    let u128Zero : ScalarVal := ⟨.i128, false, 0⟩
    let u128One : ScalarVal := ⟨.i128, false, 1⟩
    let u128Two : ScalarVal := ⟨.i128, false, 2⟩
    let u128Three : ScalarVal := ⟨.i128, false, 3⟩
    let i128Max : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105727⟩
    let i128Min : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105728⟩
    let i128One : ScalarVal := ⟨.i128, true, 1⟩
    let i128NegOne : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    execCoreCallWithMem MemoryState.empty (.numCheckedAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numCheckedSub .i128 false)
      [(u128Ty, .scalar u128Zero), (u128Ty, .scalar u128One)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numCheckedAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)]
      (.option i128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numCheckedMul .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128Two)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numCheckedAdd .i128 false)
      [(u128Ty, .scalar u128One), (u128Ty, .scalar u128Two)]
      (.option u128Ty) =
      .ok (.optionVal (some (.scalar u128Three)), MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numSaturatingAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)] u128Ty =
      .ok (.scalar u128Max, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numSaturatingAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)] i128Ty =
      .ok (.scalar i128Max, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numSaturatingAdd .i128 true)
      [(i128Ty, .scalar i128Min), (i128Ty, .scalar i128NegOne)] i128Ty =
      .ok (.scalar i128Min, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numOverflowingAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Zero, .bool true], MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numOverflowingSub .i128 false)
      [(u128Ty, .scalar u128Zero), (u128Ty, .scalar u128One)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Max, .bool true], MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numOverflowingAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)]
      (.tuple [i128Ty, .bool]) =
      .ok (.tuple [.scalar i128Min, .bool true], MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary 12: `&[Option<u64>]` containing `None` (with `.uninit` inactive
payload bytes matching `encodeValV2`) passes `refValidInMem`,
`execSliceSubsliceOutcome` (`&s[1..2]`), and `execSliceSplitAtOutcome`
(`split_at(1)`), while uninitialized `None` tag bytes or uninitialized `Some`
payload bytes fail closed with `.undefined`; and `isInhabitedV2Ty` /
`refValidInMem` reject
positive-length slices of uninhabited types (`!`, `[!; 1]`, `((), !)`) while
admitting empty `&[] : &[!]` and inhabited ZSTs (`()`, `[!; 0]`). -/
theorem canary_slice_option_none_and_uninhabited :
    let optU64Ty := MirTy.option canaryU64Ty
    let noneBytes :=
      List.replicate 8 (AllocByte.init 0 none) ++
        List.replicate 8 AllocByte.uninit
    let some42Bytes :=
      (AllocByte.init 1 none :: List.replicate 7 (AllocByte.init 0 none)) ++
        (AllocByte.init 42 none :: List.replicate 7 (AllocByte.init 0 none))
    let mGood : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2
        alignLog2 := 3
        mutability := .mut
        bytes := noneBytes ++ some42Bytes
        live := true
      }]
    }
    let mBadTag : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2
        alignLog2 := 3
        mutability := .mut
        bytes := (AllocByte.uninit :: List.replicate 15 (AllocByte.init 0 none))
        live := true
      }]
    }
    let mBadSome : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2
        alignLog2 := 3
        mutability := .mut
        bytes := (AllocByte.init 1 none ::
          List.replicate 7 (AllocByte.init 0 none)) ++
          List.replicate 8 AllocByte.uninit
        live := true
      }]
    }
    let pAlloc : PtrVal := ⟨some 2, 0, .isize⟩
    let pDang : PtrVal := ⟨none, 8, .isize⟩
    let sliceRefTy := MirTy.ref .shared (.slice optU64Ty)
    encodeValV2 profileV2TargetEndian optU64Ty (.optionVal none) =
      .ok noneBytes ∧
    refValidInMem mGood .shared (.slice optU64Ty) (.slicePtr pAlloc 2) =
      .ok () ∧
    execCoreContractOp mGood (.sliceIndexRange .shared optU64Ty)
      [(sliceRefTy, .slicePtr pAlloc 2),
       (.range canaryUsizeTy, .range 1 2)]
      sliceRefTy =
      .ok (.slicePtr ⟨some 2, 16, .isize⟩ 1, mGood) ∧
    execCoreContractOp mGood (.sliceSplitAt .shared optU64Ty)
      [(sliceRefTy, .slicePtr pAlloc 2),
       (canaryUsizeTy, canaryUsizeVal 1)]
      (.tuple [sliceRefTy, sliceRefTy]) =
      .ok (.tuple [.slicePtr pAlloc 1, .slicePtr ⟨some 2, 16, .isize⟩ 1],
        mGood) ∧
    refValidInMem mBadTag .shared (.slice optU64Ty) (.slicePtr pAlloc 1) =
      .error .undefined ∧
    refValidInMem mBadSome .shared (.slice optU64Ty) (.slicePtr pAlloc 1) =
      .error .undefined ∧
    isInhabitedV2Ty .never = false ∧
    isInhabitedV2Ty (.array .never 1) = false ∧
    isInhabitedV2Ty (.array .never 0) = true ∧
    isInhabitedV2Ty (.tuple [.unit, .never]) = false ∧
    isInhabitedV2Ty (.option .never) = true ∧
    refValidInMem MemoryState.empty .shared (.slice .never)
      (.slicePtr pDang 1) = .error .undefined ∧
    refValidInMem mGood .mut (.slice .never)
      (.slicePtr pAlloc 1) = .error .undefined ∧
    refValidInMem MemoryState.empty .shared (.slice .never)
      (.slicePtr pDang 0) = .ok () ∧
    refValidInMem MemoryState.empty .shared (.slice .unit)
      (.slicePtr pDang 3) = .ok () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary 13: projected `Option` discriminants (`*opt_ref` via `.deref` and
`pair.0` via `.field 0`) evaluate to `0isize`/`1isize` and enforce
`dstTy = isize`, while `Option::unwrap` validates reference payloads via
`refsValidInMem` (rejecting dangling references as `.undefined`). -/
theorem canary_option_projected_discriminant_and_unwrap_ref :
    let optU64Ty := MirTy.option canaryU64Ty
    let refOptTy := MirTy.ref .shared optU64Ty
    let refU8Ty := MirTy.ref .shared canaryU8Ty
    let tupTy := MirTy.tuple [optU64Ty, canaryU64Ty]
    let noneBytes :=
      List.replicate 8 (AllocByte.init 0 none) ++
        List.replicate 8 AllocByte.uninit
    let someBytes :=
      (AllocByte.init 1 none :: List.replicate 7 (AllocByte.init 0 none)) ++
        (AllocByte.init 7 none :: List.replicate 7 (AllocByte.init 0 none))
    let optMem : MemoryState := {
      nextAllocId := 4
      allocations := [
        { allocId := 2, alignLog2 := 3, mutability := .shared,
          bytes := noneBytes, live := true },
        { allocId := 3, alignLog2 := 3, mutability := .shared,
          bytes := someBytes, live := true }
      ]
    }
    let deadRefMem : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2, alignLog2 := 0, mutability := .shared,
        bytes := [.init 5 none], live := false
      }]
    }
    let derefPlace : Place := { localId := 0, projection := [.deref] }
    let fieldPlace : Place := { localId := 0, projection := [.field 0 optU64Ty] }
    let isizeTy : MirTy := .int .isize true
    evalRvalueV2 [refOptTy] [.immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
      optMem isizeTy (.discriminant derefPlace) =
      .ok (.scalar ⟨.isize, true, 0⟩,
        [.immediate (some (.ptr ⟨some 2, 0, .isize⟩))], optMem) ∧
    evalRvalueV2 [refOptTy] [.immediate (some (.ptr ⟨some 3, 0, .isize⟩))]
      optMem isizeTy (.discriminant derefPlace) =
      .ok (.scalar ⟨.isize, true, 1⟩,
        [.immediate (some (.ptr ⟨some 3, 0, .isize⟩))], optMem) ∧
    evalRvalueV2 [tupTy]
      [.immediate (some (.tuple [.optionVal (some (canaryU64Val 9)),
        canaryU64Val 1]))]
      MemoryState.empty isizeTy (.discriminant fieldPlace) =
      .ok (.scalar ⟨.isize, true, 1⟩,
        [.immediate (some (.tuple [.optionVal (some (canaryU64Val 9)),
          canaryU64Val 1]))],
        MemoryState.empty) ∧
    evalRvalueV2 [optU64Ty] [.immediate (some (.optionVal none))]
      MemoryState.empty canaryU8Ty (.discriminant { localId := 0 }) =
      .error .unsupported ∧
    execCoreContractOp deadRefMem (.optionUnwrap refU8Ty)
      [(.option refU8Ty, .optionVal (some (.ptr ⟨some 2, 0, .isize⟩)))]
      refU8Ty = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Canary 14: `Range<usize>` projected field assignments (`r.start = x` and
`r.end = y`) update the respective bound via `writePlaceV2`
(`validatePlaceProjV2` + `updateValAtProjV2`), out-of-bounds field `2` fails
closed, and indirect-local `Option` downcast `Move` fails closed as
`.unsupported`. -/
theorem canary_range_field_assign_and_indirect_downcast_move_refused :
    let rangeTy : MirTy := .range canaryUsizeTy
    let optU64Ty : MirTy := .option canaryU64Ty
    let locals0 : List LocalSlot := [.immediate (some (.range 1 5))]
    let locals1 : List LocalSlot := [.immediate (some (.range 2 5))]
    let locals2 : List LocalSlot := [.immediate (some (.range 2 9))]
    let pStart : Place := { localId := 0, projection := [.field 0 canaryUsizeTy] }
    let pEnd : Place := { localId := 0, projection := [.field 1 canaryUsizeTy] }
    let pBad : Place := { localId := 0, projection := [.field 2 canaryUsizeTy] }
    let movePlace : Place :=
      { localId := 0, projection := [.downcast 1, .field 0 canaryU64Ty] }
    writePlaceV2 [rangeTy] locals0 MemoryState.empty pStart canaryUsizeTy
      (canaryUsizeVal 2) = .ok (locals1, MemoryState.empty) ∧
    writePlaceV2 [rangeTy] locals1 MemoryState.empty pEnd canaryUsizeTy
      (canaryUsizeVal 9) = .ok (locals2, MemoryState.empty) ∧
    writePlaceV2 [rangeTy] locals0 MemoryState.empty pBad canaryUsizeTy
      (canaryUsizeVal 0) = .error .unsupported ∧
    evalOperandToSlotV2 [optU64Ty] [.indirect ⟨2, 0⟩] MemoryState.empty
      (.move movePlace) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Canary 15: a projected field assignment `p.0 = x` to an immediate struct
local updates that field via `writePlaceV2` (`validatePlaceProjV2` +
`updateValAtProjV2`), and a mistyped or out-of-bounds field fails closed. -/
theorem canary_immediate_struct_field_assign :
    let lay : StructLayout := { id := 0, size := 8, alignLog2 := 2, fieldOffsets := [0, 4] }
    let pairTy : MirTy := .struct_ lay [canaryU8Ty, canaryU32Ty]
    let u32v : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩
    let locals0 : List LocalSlot := [.immediate (some (.tuple [canaryU8Val 1, u32v]))]
    let locals1 : List LocalSlot := [.immediate (some (.tuple [canaryU8Val 7, u32v]))]
    let p0 : Place := { localId := 0, projection := [.field 0 canaryU8Ty] }
    let pBadTy : Place := { localId := 0, projection := [.field 0 canaryU32Ty] }
    let pBadIdx : Place := { localId := 0, projection := [.field 2 canaryU8Ty] }
    writePlaceV2 [pairTy] locals0 MemoryState.empty p0 canaryU8Ty
      (canaryU8Val 7) = .ok (locals1, MemoryState.empty) ∧
    writePlaceV2 [pairTy] locals0 MemoryState.empty pBadTy canaryU32Ty
      u32v = .error .unsupported ∧
    writePlaceV2 [pairTy] locals0 MemoryState.empty pBadIdx canaryU8Ty
      (canaryU8Val 7) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Canary 16: core scalar and slice operations (`count_ones`, `trailing_zeros`,
`next_power_of_two`, `next_multiple_of`, `overflowing_mul`, `mem::size_of`,
`from_le_bytes`, and `[u16]::get_unchecked` with `Range`/`RangeTo`/`RangeFrom`)
match pinned `core` semantics, fail closed on `next_power_of_two` overflow and
`next_multiple_of` divisor zero or overflow, and preserve 128-bit overflow
detection across `checked_add`, `saturating_add`, and `overflowing_mul`. -/
theorem canary_core_scalar_ops :
    let u128Ty := MirTy.int .i128 false
    let u128Max := ScalarVal.mk .i128 false
      (BitVec.ofNat 128 340282366920938463463374607431768211455)
    let u128One := ScalarVal.mk .i128 false (BitVec.ofNat 128 1)
    let u128Two64 := ScalarVal.mk .i128 false
      (BitVec.ofNat 128 18446744073709551616)
    let u16SliceMem := mkCanarySliceMemAligned 1 [10, 0, 20, 0, 30, 0]
    let u16Ty := MirTy.int .i16 false
    let u16SliceTy := MirTy.slice u16Ty
    execCoreCallWithMem MemoryState.empty (.numCountOnes .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, BitVec.ofNat 128 0xff⟩)]
      canaryU32Ty =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 8⟩, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numTrailingZeros .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0⟩)]
      canaryU32Ty =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 16⟩, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numNextPowerOfTwo .i8 false)
      [(canaryU8Ty, canaryU8Val 0)] canaryU8Ty =
      .ok (canaryU8Val 1, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numNextPowerOfTwo .i8 false)
      [(canaryU8Ty, canaryU8Val 128)] canaryU8Ty =
      .ok (canaryU8Val 128, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numNextPowerOfTwo .i8 false)
      [(canaryU8Ty, canaryU8Val 129)] canaryU8Ty = .error corePanicTrap ∧
    execCoreCallWithMem MemoryState.empty (.numNextMultipleOf .i64 false)
      [(canaryU64Ty, canaryU64Val 23), (canaryU64Ty, canaryU64Val 8)]
      canaryU64Ty =
      .ok (canaryU64Val 24, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numNextMultipleOf .i8 false)
      [(canaryU8Ty, canaryU8Val 0), (canaryU8Ty, canaryU8Val 0)] canaryU8Ty =
      .error corePanicTrap ∧
    execCoreCallWithMem MemoryState.empty (.numNextMultipleOf .i8 false)
      [(canaryU8Ty, canaryU8Val 255), (canaryU8Ty, canaryU8Val 2)] canaryU8Ty =
      .error corePanicTrap ∧
    execCoreCallWithMem MemoryState.empty (.numOverflowingMul .i128 false)
      [(u128Ty, .scalar u128Two64), (u128Ty, .scalar u128Two64)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar ⟨.i128, false, 0⟩, .bool true],
        MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numCheckedAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numSaturatingAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)]
      u128Ty =
      .ok (.scalar u128Max, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty
      (.memSizeOf (.option canaryU64Ty)) [] canaryUsizeTy =
      .ok (canaryUsizeVal 16, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty
      (.memSizeOf (.ref .shared (.slice canaryU8Ty))) [] canaryUsizeTy =
      .ok (canaryUsizeVal 16, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.intFromLeBytes .i16 false)
      [(.array canaryU8Ty 2, .array [canaryU8Val 0x34, canaryU8Val 0x12])]
      u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩,
        MemoryState.empty) ∧
    execCoreCallWithMem u16SliceMem .sliceGetUncheckedRange
      [(.ref .shared u16SliceTy, .slicePtr ⟨some 2, 0, .isize⟩ 3),
       (.range canaryUsizeTy, .range 1 3)]
      (.ref .shared u16SliceTy) =
      .ok (.slicePtr ⟨some 2, 2, .isize⟩ 2, u16SliceMem) ∧
    execCoreCallWithMem u16SliceMem .sliceGetUncheckedIndex
      [(.ref .shared u16SliceTy, .slicePtr ⟨some 2, 0, .isize⟩ 3),
       (canaryUsizeTy, canaryUsizeVal 2)]
      (.ref .shared u16Ty) =
      .ok (.ptr ⟨some 2, 4, .isize⟩, u16SliceMem) ∧
    execCoreCallWithMem MemoryState.empty (.numDivCeil .i64 false)
      [(canaryU64Ty, canaryU64Val 13), (canaryU64Ty, canaryU64Val 4)]
      canaryU64Ty =
      .ok (canaryU64Val 4, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numDivCeil .i8 false)
      [(canaryU8Ty, canaryU8Val 5), (canaryU8Ty, canaryU8Val 0)] canaryU8Ty =
      .error corePanicTrap ∧
    execCoreCallWithMem MemoryState.empty (.numCheckedShl .i8 false)
      [(canaryU8Ty, canaryU8Val 1), (canaryU32Ty, .scalar ⟨.i32, false, 7⟩)]
      (.option canaryU8Ty) =
      .ok (.optionVal (some (canaryU8Val 128)), MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numCheckedShl .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, BitVec.ofNat 128 0xff⟩),
       (canaryU32Ty, .scalar ⟨.i32, false, 1⟩)]
      (.option (.int .i8 true)) =
      .ok (.optionVal (some (.scalar ⟨.i8, true, BitVec.ofNat 128 0xfe⟩)),
        MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.numCheckedShl .i8 false)
      [(canaryU8Ty, canaryU8Val 1), (canaryU32Ty, .scalar ⟨.i32, false, 8⟩)]
      (.option canaryU8Ty) =
      .ok (.optionVal none, MemoryState.empty) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nat_ble_refl (n : Nat) : Nat.ble n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

private theorem uint64_ofNat_toNat_of_lt {n : Nat} (h : n < UInt64.size) :
    (UInt64.ofNat n).toNat = n := by
  have h1 : (UInt64.ofNat n).toNat = Nat.mod n UInt64.size := by
    rfl
  rw [h1]
  exact Nat.mod_eq_of_lt h

/-- General contract theorem for `slice::split_at_mut`
(`execSliceSplitAtOutcome` with `reqMut = .mut`): any successful split of a
mutable slice preserves memory, enforces `mid ≤ len`, returns two `&mut` slices
with matching
provenance `some aid` whose byte spans `[base, base + mid * size)` and
`[base + mid * size, base + len * size)` are strictly disjoint, satisfy
`spansPairwiseDisjoint`, and have union equal to the input span
`[base, base + len * size)`. -/
theorem execSliceSplitAtOutcome_mut_disjoint_and_union
    {m m' : MemoryState} {inMut : Mutability} {elem : MirTy}
    {p : PtrVal} {len : UInt64} {mid : Nat} {resVal : Val}
    {lay : LayoutData} {aid : AllocId}
    (hLay : layoutOfTyV2 elem = some lay)
    (hProv : p.allocId = some aid)
    (hAllocBound : ∀ a, findAllocation aid m.allocations = some a →
      a.bytes.length < UInt64.size)
    (hOk : execSliceSplitAtOutcome m .mut inMut elem p len mid =
      .ok resVal m') :
    m' = m ∧
    mid ≤ len.toNat ∧
    ∃ p' : PtrVal,
      p'.allocId = some aid ∧
      p'.offsetBytes.toNat = p.offsetBytes.toNat + mid * lay.size ∧
      resVal = .tuple [
        .slicePtr p (UInt64.ofNat mid),
        .slicePtr p' (UInt64.ofNat (len.toNat - mid))
      ] ∧
      spansPairwiseDisjoint
        (refAccessSpans
          (.tuple [.ref .mut (.slice elem), .ref .mut (.slice elem)])
          resVal) = true ∧
      (∀ off : Nat,
        ¬ ((p.offsetBytes.toNat ≤ off ∧
            off < p.offsetBytes.toNat + mid * lay.size) ∧
           (p'.offsetBytes.toNat ≤ off ∧
            off < p'.offsetBytes.toNat + (len.toNat - mid) * lay.size))) ∧
      (∀ off : Nat,
        ((p.offsetBytes.toNat ≤ off ∧
          off < p.offsetBytes.toNat + mid * lay.size) ∨
         (p'.offsetBytes.toNat ≤ off ∧
          off < p'.offsetBytes.toNat + (len.toNat - mid) * lay.size)) ↔
        (p.offsetBytes.toNat ≤ off ∧
          off < p.offsetBytes.toNat + len.toNat * lay.size)) := by
  unfold execSliceSplitAtOutcome at hOk
  cases hSized : !isSizedNoRefV2Ty elem with
  | true => rw [hSized] at hOk; cases hOk
  | false =>
    rw [hSized] at hOk
    dsimp only at hOk
    cases hMut : (Mutability.beq inMut .shared && Mutability.beq .mut .mut) with
    | true => rw [hMut] at hOk; cases hOk
    | false =>
      rw [hMut] at hOk
      cases hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) with
      | error k => rw [hRef] at hOk; cases hOk
      | ok u =>
        cases u
        rw [hRef] at hOk
        dsimp only at hOk
        cases hBle : Nat.ble mid len.toNat with
        | false =>
          rw [hBle] at hOk
          cases hOk
        | true =>
          rw [hBle] at hOk
          rw [hLay] at hOk
          dsimp only at hOk
          cases hAdd : ptrAddInMem m lay.size p mid with
          | error k => rw [hAdd] at hOk; cases hOk
          | ok p' =>
            rw [hAdd] at hOk
            dsimp only at hOk
            injection hOk with hRes hMem
            have hMidLe : mid ≤ len.toNat := Nat.le_of_ble_eq_true hBle
            have hMidLt : mid < UInt64.size :=
              Nat.lt_of_le_of_lt hMidLe len.toBitVec.isLt
            have hSubLt : len.toNat - mid < UInt64.size :=
              Nat.lt_of_le_of_lt (Nat.sub_le len.toNat mid) len.toBitVec.isLt
            unfold ptrAddInMem at hAdd
            dsimp only at hAdd
            cases hDelta : !Nat.blt (mid * lay.size) isizeMaxBytes with
            | true => rw [hDelta] at hAdd; cases hAdd
            | false =>
              rw [hDelta, hProv] at hAdd
              dsimp only [ite, instDecidableEqBool] at hAdd
              cases hFind : findAllocation aid m.allocations with
              | none => rw [hFind] at hAdd; cases hAdd
              | some a =>
                rw [hFind] at hAdd
                dsimp only at hAdd
                cases hLive : (!a.live ||
                    !Nat.ble (p.offsetBytes.toNat + mid * lay.size)
                      a.bytes.length) with
                | true => rw [hLive] at hAdd; cases hAdd
                | false =>
                  rw [hLive] at hAdd
                  injection hAdd with hP'
                  have hOffBle :
                      Nat.ble (p.offsetBytes.toNat + mid * lay.size)
                        a.bytes.length = true := by
                    cases h2 : Nat.ble (p.offsetBytes.toNat + mid * lay.size)
                        a.bytes.length with
                    | true => rfl
                    | false =>
                      cases h1 : a.live <;> rw [h1, h2] at hLive <;>
                        cases hLive
                  have hOffLe :
                      p.offsetBytes.toNat + mid * lay.size ≤ a.bytes.length :=
                    Nat.le_of_ble_eq_true hOffBle
                  have hOffLt :
                      p.offsetBytes.toNat + mid * lay.size < UInt64.size :=
                    Nat.lt_of_le_of_lt hOffLe (hAllocBound a hFind)
                  have hP'Prov : p'.allocId = some aid := by
                    rw [← hP']
                  have hP'Off :
                      p'.offsetBytes.toNat =
                        p.offsetBytes.toNat + mid * lay.size := by
                    rw [← hP']
                    exact uint64_ofNat_toNat_of_lt hOffLt
                  have hTotalLen :
                      mid * lay.size + (len.toNat - mid) * lay.size =
                        len.toNat * lay.size := by
                    rw [← Nat.add_mul, Nat.add_sub_of_le hMidLe]
                  have hEndEq :
                      p'.offsetBytes.toNat + (len.toNat - mid) * lay.size =
                        p.offsetBytes.toNat + len.toNat * lay.size := by
                    rw [hP'Off, Nat.add_assoc, hTotalLen]
                  have hDisjBool :
                      spansPairwiseDisjoint
                        (refAccessSpans
                          (.tuple [.ref .mut (.slice elem),
                            .ref .mut (.slice elem)])
                          resVal) = true := by
                    rw [← hRes]
                    unfold refAccessSpans refAccessSpansList
                    unfold refAccessSpans refAccessSpansList
                    unfold refAccessSpans refAccessSpansList
                    rw [hLay, hProv, hP'Prov]
                    dsimp only [List.append]
                    unfold spansPairwiseDisjoint spanDisjointWith spanDisjoint
                    rw [uint64_ofNat_toNat_of_lt hMidLt, hP'Off]
                    cases hN1 : Nat.beq (mid * lay.size) 0 with
                    | true =>
                      simp [hN1, spanDisjointWith, spansPairwiseDisjoint]
                    | false =>
                      cases hN2 :
                          Nat.beq ((UInt64.ofNat (len.toNat - mid)).toNat *
                            lay.size) 0 with
                      | true =>
                        simp [hN1, hN2, spanDisjointWith, spansPairwiseDisjoint]
                      | false =>
                        simp [hN1, hN2, nat_ble_refl, spanDisjointWith,
                          spansPairwiseDisjoint]
                  refine ⟨hMem.symm, hMidLe, p', hP'Prov, hP'Off, hRes.symm,
                    hDisjBool, ?_, ?_⟩
                  · intro off hBoth
                    have hLt : off < p.offsetBytes.toNat + mid * lay.size :=
                      hBoth.1.2
                    have hGe : p.offsetBytes.toNat + mid * lay.size ≤ off := by
                      rw [← hP'Off]; exact hBoth.2.1
                    exact Nat.lt_irrefl off (Nat.lt_of_lt_of_le hLt hGe)
                  · intro off
                    constructor
                    · intro hOr
                      cases hOr with
                      | inl hL =>
                        have hMidMulLe :
                            mid * lay.size ≤ len.toNat * lay.size :=
                          Nat.mul_le_mul_right lay.size hMidLe
                        exact ⟨hL.1, Nat.lt_of_lt_of_le hL.2
                          (Nat.add_le_add_left hMidMulLe p.offsetBytes.toNat)⟩
                      | inr hR =>
                        have hBaseLe :
                            p.offsetBytes.toNat ≤ p'.offsetBytes.toNat := by
                          rw [hP'Off]
                          exact Nat.le_add_right _ _
                        rw [hEndEq] at hR
                        exact ⟨Nat.le_trans hBaseLe hR.1, hR.2⟩
                    · intro hIn
                      cases Nat.lt_or_ge off
                          (p.offsetBytes.toNat + mid * lay.size) with
                      | inl hLt => exact Or.inl ⟨hIn.1, hLt⟩
                      | inr hGe =>
                        refine Or.inr ⟨?_, ?_⟩
                        · rw [hP'Off]; exact hGe
                        · rw [hEndEq]; exact hIn.2

/-- Canary 17: `evalTerminatorV2` on `.coreCall (.sliceSplitAt .mut ...)`
aborts with post-mutation caller memory on `mid > len` under `--panic abort`
without a crate-local `#[panic_handler]` (distinct from the entry `callerMem`
snapshot), faults `.undefined` if the destination local is `.dead`, stays
`.fault .unsupported` under `--panic unwind`, crate-local `#[panic_handler]`,
or `.cleanup` unwind, and produces disjoint `&mut` subslices whose union is
the input span when `mid ≤ len`. -/
theorem canary_split_at_mut_disjoint_union_and_panic_abort :
    let mutSliceTy : MirTy := .ref .mut (.slice canaryU8Ty)
    let retPairTy : MirTy := .tuple [mutSliceTy, mutSliceTy]
    let splitBb (uw : UnwindAction) : BasicBlock := {
      statements := []
      terminator := .coreCall (.sliceSplitAt .mut canaryU8Ty)
        [.copy { localId := 1 }, .copy { localId := 2 }]
        { localId := 0 } (some 1) uw
    }
    let splitBody (uw : UnwindAction) : Body := {
      argumentCount := 2
      locals := [retPairTy, mutSliceTy, canaryUsizeTy]
      basicBlocks := [splitBb uw, { statements := [], terminator := .return_ }]
    }
    let cmInit : CallerMemory := ⟨[{
      allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [.init 10 none, .init 20 none, .init 30 none],
      live := true
    }]⟩
    let mMut : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2, alignLog2 := 0, mutability := .mut,
        bytes := [.init 99 none, .init 20 none, .init 30 none],
        live := true
      }]
    }
    let cmAfter : CallerMemory := ⟨mMut.allocations⟩
    let mkFrame (dstSlot : LocalSlot) (mid : Nat) : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        dstSlot,
        .immediate (some (.slicePtr ⟨some 2, 0, .isize⟩ 3)),
        .immediate (some (canaryUsizeVal mid))
      ]
    }
    evalTerminatorV2 (splitBody .unreachable) (splitBb .unreachable)
      (mkFrame (.immediate none) 4) mMut cmInit .abort false false =
      .done (.aborted cmAfter) ∧
    evalTerminatorV2 (splitBody .unreachable) (splitBb .unreachable)
      (mkFrame .dead 4) mMut cmInit .abort false false =
      .fault .undefined ∧
    evalTerminatorV2 (splitBody .unreachable) (splitBb .unreachable)
      (mkFrame (.immediate none) 4) mMut cmInit .unwind false false =
      .fault .undefined ∧
    evalTerminatorV2 (splitBody .unreachable) (splitBb .unreachable)
      (mkFrame (.immediate none) 4) mMut cmInit .abort true false =
      .fault .unsupported ∧
    evalTerminatorV2 (splitBody (.cleanup 1)) (splitBb (.cleanup 1))
      (mkFrame (.immediate none) 4) mMut cmInit .abort false false =
      .fault .unsupported ∧
    execSliceSplitAtOutcome mMut .mut .mut canaryU8Ty
      ⟨some 2, 0, .isize⟩ 3 1 =
      .ok (.tuple [
        .slicePtr ⟨some 2, 0, .isize⟩ 1,
        .slicePtr ⟨some 2, 1, .isize⟩ 2
      ]) mMut ∧
    spansPairwiseDisjoint (refAccessSpans retPairTy
      (.tuple [
        .slicePtr ⟨some 2, 0, .isize⟩ 1,
        .slicePtr ⟨some 2, 1, .isize⟩ 2
      ])) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary 18: `<[T; N] as Index/IndexMut<Range<usize>>>` and
`RangeFrom<usize>` delegate through `execArraySubsliceOutcome`, validating
thin array references, enforcing `len < 2^64` and mutability, scaling offsets
by element size, and trapping OOB ranges via `corePanicTrap` at the
`execCoreContractOp` level. -/
theorem canary_array_index_range_and_range_from :
    let mMut : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2, alignLog2 := 1, mutability := .mut,
        bytes := [.init 10 none, .init 0 none,
                  .init 20 none, .init 0 none,
                  .init 30 none, .init 0 none],
        live := true
      }]
    }
    let mRo : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2, alignLog2 := 1, mutability := .shared,
        bytes := [.init 10 none, .init 0 none,
                  .init 20 none, .init 0 none,
                  .init 30 none, .init 0 none],
        live := true
      }]
    }
    let u16Ty : MirTy := .int .i16 false
    let arrU16Ty : MirTy := .array u16Ty 3
    let sliceU16Ty : MirTy := .slice u16Ty
    let rangeTy : MirTy := .range canaryUsizeTy
    let rangeFromTy : MirTy := .rangeFrom canaryUsizeTy
    execCoreContractOp mMut (.sliceIndexRange .mut u16Ty)
      [(.ref .mut arrU16Ty, .ptr ⟨some 2, 0, .isize⟩),
       (rangeTy, .range 1 3)]
      (.ref .mut sliceU16Ty) =
      .ok (.slicePtr ⟨some 2, 2, .isize⟩ 2, mMut) ∧
    execCoreContractOp mRo (.sliceIndexRangeFrom .shared u16Ty)
      [(.ref .shared arrU16Ty, .ptr ⟨some 2, 0, .isize⟩),
       (rangeFromTy, .rangeFrom 2)]
      (.ref .shared sliceU16Ty) =
      .ok (.slicePtr ⟨some 2, 4, .isize⟩ 1, mRo) ∧
    execCoreContractOp mMut (.sliceIndexRange .shared .unit)
      [(.ref .shared (.array .unit 5), .ptr ⟨none, 1, .isize⟩),
       (rangeTy, .range 1 4)]
      (.ref .shared (.slice .unit)) =
      .ok (.slicePtr ⟨none, 1, .isize⟩ 3, mMut) ∧
    execCoreContractOp mRo (.sliceIndexRange .shared u16Ty)
      [(.ref .shared arrU16Ty, .ptr ⟨some 2, 0, .isize⟩),
       (rangeTy, .range 1 4)]
      (.ref .shared sliceU16Ty) = .error corePanicTrap ∧
    execCoreContractOp mRo (.sliceIndexRangeFrom .shared u16Ty)
      [(.ref .shared arrU16Ty, .ptr ⟨some 2, 0, .isize⟩),
       (rangeFromTy, .rangeFrom 4)]
      (.ref .shared sliceU16Ty) = .error corePanicTrap ∧
    execCoreContractOp mMut (.sliceIndexRange .mut u16Ty)
      [(.ref .shared arrU16Ty, .ptr ⟨some 2, 0, .isize⟩),
       (rangeTy, .range 0 2)]
      (.ref .mut sliceU16Ty) = .error .undefined ∧
    execCoreContractOp mRo (.sliceIndexRange .mut u16Ty)
      [(.ref .mut arrU16Ty, .ptr ⟨some 2, 0, .isize⟩),
       (rangeTy, .range 0 2)]
      (.ref .mut sliceU16Ty) = .error .undefined ∧
    execCoreContractOp mMut (.sliceIndexRange .shared u16Ty)
      [(.ref .shared (.array u16Ty 4), .ptr ⟨some 2, 0, .isize⟩),
       (rangeTy, .range 0 1)]
      (.ref .shared sliceU16Ty) = .error .undefined ∧
    execArraySubsliceOutcome mMut .shared .shared .unit (Nat.pow 2 64)
      ⟨none, 1, .isize⟩ 0 0 = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `evalOperandToSlotV2` and `evalRodataRefConstV2` admit a `.recAdt`
payload-enum constant whose active variant is heap-free (both `.direct` and
Box-null `.niche` encodings, via `.rodataBytes` and shared `.rodataRef`),
while failing closed (`.error .unsupported`) when the active variant owns a
heap handle (`Box<Self>`), when the niche tag is uninitialized, or when a
raw pointer targets a non-data recursive enum. -/
theorem canary_rec_adt_rodata_const_heap_free_vs_owned :
    let vEmpty : MirTy := .struct_ ⟨901, 16, 3, []⟩ []
    let vRec : MirTy :=
      .struct_ ⟨902, 16, 3, [8]⟩ [.box (.recSelf 900)]
    let lay : AdtEnumLayout :=
      ⟨900, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    let recTy : MirTy := .recAdt 900 (.adtEnum lay [vEmpty, vRec])
    let emptyBytes : List RodataByte :=
      .init 0 :: List.replicate 15 .uninit
    let recBytes : List RodataByte :=
      .init 1 :: List.replicate 7 .uninit ++
      [.init 8, .init 0, .init 0, .init 0,
       .init 0, .init 0, .init 0, .init 0]
    let cEmpty : Operand :=
      .constant ⟨recTy, .rodataBytes emptyBytes⟩
    let cRec : Operand :=
      .constant ⟨recTy, .rodataBytes recBytes⟩
    let rEmpty : Operand :=
      .constant ⟨.ref .shared recTy, .rodataRef emptyBytes 3 0 none⟩
    let rRec : Operand :=
      .constant ⟨.ref .shared recTy, .rodataRef recBytes 3 0 none⟩
    let pEmpty : Operand :=
      .constant ⟨.rawPtr .shared recTy, .rodataRef emptyBytes 3 0 none⟩
    let nVRec : MirTy :=
      .struct_ ⟨911, 8, 3, [0]⟩ [.box (.recSelf 910)]
    let nVEmpty : MirTy := .struct_ ⟨912, 8, 3, []⟩ []
    let nLay : AdtEnumLayout :=
      ⟨910, 8, 3, .isize, true, [0, 1], 0, .i64, false,
       1, 18446744073709551615, .niche 0 1 1 0⟩
    let nRecTy : MirTy := .recAdt 910 (.adtEnum nLay [nVRec, nVEmpty])
    let nEmptyBytes : List RodataByte := List.replicate 8 (.init 0)
    let nRecBytes : List RodataByte :=
      .init 8 :: List.replicate 7 (.init 0)
    let nUninitBytes : List RodataByte := List.replicate 8 .uninit
    let ncEmpty : Operand :=
      .constant ⟨nRecTy, .rodataBytes nEmptyBytes⟩
    let ncRec : Operand :=
      .constant ⟨nRecTy, .rodataBytes nRecBytes⟩
    let ncUninit : Operand :=
      .constant ⟨nRecTy, .rodataBytes nUninitBytes⟩
    evalOperandToSlotV2 [] [] MemoryState.empty cEmpty =
      .ok (recTy, some (.adtVal 0 (.tuple [])), [], MemoryState.empty) ∧
    evalOperandToSlotV2 [] [] MemoryState.empty cRec =
      .error .unsupported ∧
    (match evalOperandToSlotV2 [] [] MemoryState.empty rEmpty with
     | .ok (ty, some (.ptr _), [], _) => MirTy.beq ty (.ref .shared recTy)
     | _ => false) = true ∧
    evalOperandToSlotV2 [] [] MemoryState.empty rRec =
      .error .unsupported ∧
    evalOperandToSlotV2 [] [] MemoryState.empty pEmpty =
      .error .unsupported ∧
    evalOperandToSlotV2 [] [] MemoryState.empty ncEmpty =
      .ok (nRecTy, some (.adtVal 1 (.tuple [])), [], MemoryState.empty) ∧
    evalOperandToSlotV2 [] [] MemoryState.empty ncRec =
      .error .unsupported ∧
    evalOperandToSlotV2 [] [] MemoryState.empty ncUninit =
      .error .unsupported := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `execCoreContractOp (.scalarClone ty)` clones primitive `Copy` scalars
(`usize`, `bool`) through valid shared references, faults `.undefined` on
dangling pointers or invalid `bool`/`char` bit patterns, and fails closed
`.unsupported` on non-primitive types, `&mut` receivers, or mismatched
pointee/destination types. -/
theorem canary_scalar_clone_core_call :
    let uTy : MirTy := .int .isize false
    let uVal : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 42⟩
    let uBytes : List AllocByte :=
      (encodeVal profileV2TargetEndian uTy uVal).toOption.getD []
    let allocU : Allocation :=
      { allocId := 1
      , alignLog2 := 3
      , mutability := .shared
      , bytes := uBytes
      , live := true }
    let allocB : Allocation :=
      { allocId := 2
      , alignLog2 := 0
      , mutability := .shared
      , bytes := [.init 1]
      , live := true }
    let allocBadBool : Allocation :=
      { allocId := 3
      , alignLog2 := 0
      , mutability := .shared
      , bytes := [.init 2]
      , live := true }
    let allocBadChar : Allocation :=
      { allocId := 4
      , alignLog2 := 2
      , mutability := .shared
      , bytes := [.init 0, .init 216, .init 0, .init 0]
      , live := true }
    let mem : MemoryState :=
      { allocations := [allocU, allocB, allocBadBool, allocBadChar]
      , nextAllocId := 5 }
    let pU : PtrVal := ⟨some 1, 0, .isize⟩
    let pB : PtrVal := ⟨some 2, 0, .isize⟩
    let pBadBool : PtrVal := ⟨some 3, 0, .isize⟩
    let pBadChar : PtrVal := ⟨some 4, 0, .isize⟩
    let pNull : PtrVal := ⟨none, 0, .isize⟩
    execCoreContractOpInfallible mem (.scalarClone uTy)
      [(.ref .shared uTy, .ptr pU)] uTy = .ok (uVal, mem) ∧
    execCoreContractOpInfallible mem (.scalarClone .bool)
      [(.ref .shared .bool, .ptr pB)] .bool = .ok (.bool true, mem) ∧
    execCoreContractOpInfallible mem (.scalarClone uTy)
      [(.ref .shared uTy, .ptr pNull)] uTy = .error .undefined ∧
    execCoreContractOpInfallible mem (.scalarClone .bool)
      [(.ref .shared .bool, .ptr pBadBool)] .bool = .error .undefined ∧
    execCoreContractOpInfallible mem (.scalarClone .char)
      [(.ref .shared .char, .ptr pBadChar)] .char = .error .undefined ∧
    execCoreContractOpInfallible mem (.scalarClone .unit)
      [(.ref .shared .unit, .ptr pB)] .unit = .error .unsupported ∧
    execCoreContractOpInfallible mem (.scalarClone .bool)
      [(.ref .mut .bool, .ptr pB)] .bool = .error .unsupported ∧
    execCoreContractOpInfallible mem (.scalarClone .bool)
      [(.ref .shared uTy, .ptr pU)] .bool = .error .unsupported ∧
    execCoreContractOpInfallible mem (.scalarClone .bool)
      [(.ref .shared .bool, .ptr pB)] uTy = .error .unsupported := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary: `intToBeBytes`/`intFromBeBytes`/`intToNeBytes`/`intFromNeBytes`,
`memZeroed`, `memSizeOfVal`, `strAsBytes`, and `ptrCast` match Rust operational
semantics on valid inputs and fail closed with `.undefined` or `.unsupported`
on invalid targets or types. -/
theorem canary_bytes_zeroed_size_of_val_str_and_cast :
    let u16Ty := MirTy.int .i16 false
    let u16SliceTy := MirTy.slice u16Ty
    let u8SliceTy := MirTy.slice canaryU8Ty
    let u16V : Val := .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩
    let beBytes : List Val := [canaryU8Val 0x12, canaryU8Val 0x34]
    let neBytes : List Val := [canaryU8Val 0x34, canaryU8Val 0x12]
    let pairLay : StructLayout := { id := 0, size := 8, alignLog2 := 2, fieldOffsets := [0, 4] }
    let pairTy : MirTy := .struct_ pairLay [canaryU8Ty, canaryU32Ty]
    let sliceMem := mkCanarySliceMemAligned 1 [10, 0, 20, 0, 30, 0]
    let strAlloc : Allocation :=
      { allocId := 3
      , alignLog2 := 0
      , mutability := .shared
      , bytes := [.init 97, .init 98, .init 99]
      , live := true }
    let pairAlloc : Allocation :=
      { allocId := 4
      , alignLog2 := 2
      , mutability := .shared
      , bytes := List.replicate 8 (.init 0 none)
      , live := true }
    let mem : MemoryState :=
      { allocations := sliceMem.allocations ++ [strAlloc, pairAlloc]
      , nextAllocId := 5 }
    let pU16Slice : PtrVal := ⟨some 2, 0, .isize⟩
    let pStr : PtrVal := ⟨some 3, 0, .isize⟩
    let pPair : PtrVal := ⟨some 4, 0, .isize⟩
    let pDangling : PtrVal := ⟨some 99, 0, .isize⟩
    let pNull : PtrVal := ⟨none, 0, .isize⟩
    execCoreCallWithMem MemoryState.empty (.intToBeBytes .i16 false)
      [(u16Ty, u16V)] (.array canaryU8Ty 2) =
      .ok (.array beBytes, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.intFromBeBytes .i16 false)
      [(.array canaryU8Ty 2, .array beBytes)] u16Ty =
      .ok (u16V, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.intToNeBytes .i16 false)
      [(u16Ty, u16V)] (.array canaryU8Ty 2) =
      .ok (.array neBytes, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.intFromNeBytes .i16 false)
      [(.array canaryU8Ty 2, .array neBytes)] u16Ty =
      .ok (u16V, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.memZeroed (.int .i32 false)) [] canaryU32Ty =
      .ok (.scalar ⟨.i32, false, 0⟩, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.memZeroed (.option canaryU64Ty)) []
      (.option canaryU64Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.memZeroed pairTy) [] pairTy =
      .ok (.tuple [canaryU8Val 0, .scalar ⟨.i32, false, 0⟩], MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.memZeroed (.rawPtr .shared canaryU8Ty)) []
      (.rawPtr .shared canaryU8Ty) =
      .ok (.ptr pNull, MemoryState.empty) ∧
    execCoreCallWithMem MemoryState.empty (.memZeroed (.ref .shared canaryU8Ty)) []
      (.ref .shared canaryU8Ty) = .error .unsupported ∧
    execCoreCallWithMem MemoryState.empty
      (.memZeroed (.enum ⟨705, .i8, false, .scalar .i8 false, [1, 2]⟩)) []
      (.enum ⟨705, .i8, false, .scalar .i8 false, [1, 2]⟩) = .error .unsupported ∧
    execCoreCallWithMem MemoryState.empty (.memZeroed (.vec canaryU8Ty)) []
      (.vec canaryU8Ty) = .error .unsupported ∧
    execCoreCallWithMem MemoryState.empty (.memZeroed (.tuple [canaryU8Ty])) []
      (.tuple [canaryU8Ty]) = .error .unsupported ∧
    execCoreCallWithMem MemoryState.empty (.memZeroed (.tuple [canaryU32Ty, .bool])) []
      (.tuple [canaryU32Ty, .bool]) = .error .unsupported ∧
    execCoreCallWithMem mem (.memSizeOfVal u16SliceTy)
      [(.ref .shared u16SliceTy, .slicePtr pU16Slice 3)] canaryUsizeTy =
      .ok (canaryUsizeVal 6, mem) ∧
    execCoreCallWithMem mem (.memSizeOfVal .str)
      [(.ref .shared .str, .slicePtr pStr 3)] canaryUsizeTy =
      .ok (canaryUsizeVal 3, mem) ∧
    execCoreCallWithMem mem (.memSizeOfVal pairTy)
      [(.ref .shared pairTy, .ptr pPair)] canaryUsizeTy =
      .ok (canaryUsizeVal 8, mem) ∧
    execCoreCallWithMem mem (.memSizeOfVal .str)
      [(.ref .shared .str, .slicePtr pDangling 3)] canaryUsizeTy =
      .error .undefined ∧
    execCoreCallWithMem mem .strAsBytes
      [(.ref .shared .str, .slicePtr pStr 3)] (.ref .shared u8SliceTy) =
      .ok (.slicePtr pStr 3, mem) ∧
    execCoreCallWithMem mem .strAsBytes
      [(.ref .shared .str, .slicePtr pDangling 3)] (.ref .shared u8SliceTy) =
      .error .undefined ∧
    execCoreCallWithMem mem (.ptrCast .shared)
      [(.rawPtr .shared u16SliceTy, .slicePtr pU16Slice 3)] (.rawPtr .shared canaryU8Ty) =
      .ok (.ptr pU16Slice, mem) ∧
    execCoreCallWithMem mem (.ptrCast .mut)
      [(.rawPtr .mut canaryU32Ty, .ptr pStr)] (.rawPtr .mut canaryU8Ty) =
      .ok (.ptr pStr, mem) ∧
    execCoreCallWithMem mem (.ptrCast .shared)
      [(.rawPtr .mut canaryU32Ty, .ptr pStr)] (.rawPtr .shared canaryU8Ty) =
      .error .unsupported ∧
    execCoreCallWithMem mem (.ptrCast .shared)
      [(.rawPtr .shared canaryU32Ty, .ptr pStr)] (.rawPtr .mut canaryU8Ty) =
      .error .unsupported ∧
    execCoreCallWithMem mem (.ptrCast .mut)
      [(.rawPtr .shared canaryU32Ty, .ptr pStr)] (.rawPtr .mut canaryU8Ty) =
      .error .unsupported ∧
    execCoreCallWithMem mem (.ptrCast .shared)
      [(.rawPtr .shared u16SliceTy, .slicePtr pU16Slice 3)] (.rawPtr .shared u8SliceTy) =
      .error .unsupported ∧
    execCoreCallWithMem mem (.ptrCast .mut)
      [(.rawPtr .mut u8SliceTy, .slicePtr pStr 3)] (.rawPtr .mut u8SliceTy) =
      .ok (.slicePtr pStr 3, mem) ∧
    execCoreCallWithMem mem (.ptrCast .mut)
      [(.rawPtr .mut .str, .slicePtr pStr 3)] (.rawPtr .mut .str) =
      .ok (.slicePtr pStr 3, mem) ∧
    execCoreCallWithMem mem (.ptrCast .mut)
      [(.rawPtr .mut .str, .slicePtr pStr 3)] (.rawPtr .mut canaryU8Ty) =
      .ok (.ptr pStr, mem) ∧
    execCoreCallWithMem mem (.nonNullNewUnchecked .str)
      [(.rawPtr .mut .str, .slicePtr pStr 3)] (.nonNull .str) =
      .ok (.slicePtr pStr 3, mem) ∧
    execCoreCallWithMem mem (.nonNullNewUnchecked .str)
      [(.rawPtr .mut .str, .slicePtr ⟨none, 0, .isize⟩ 3)] (.nonNull .str) =
      .error .undefined ∧
    execCoreCallWithMem mem .sliceLen
      [(.rawPtr .mut u8SliceTy, .slicePtr ⟨none, 0, .isize⟩ 5)] canaryUsizeTy =
      .ok (canaryUsizeVal 5, mem) ∧
    execCoreCallWithMem mem .sliceLen
      [(.rawPtr .shared u16SliceTy, .slicePtr pDangling 7)] canaryUsizeTy =
      .ok (canaryUsizeVal 7, mem) ∧
    evalPtrToPtrCastV2 (.rawPtr .shared u16SliceTy) (.slicePtr pU16Slice 3)
      (.rawPtr .shared canaryU8Ty) = .ok (.ptr pU16Slice) ∧
    evalPtrToPtrCastV2 (.rawPtr .shared u16SliceTy) (.slicePtr pU16Slice 3)
      (.rawPtr .mut canaryU8Ty) = .error .unsupported := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary: first-class `NonNull<T>` (`MirTy.nonNull`). `checkValV2` rejects a
null `NonNull` and accepts a non-null one; `Option<NonNull<u32>>` has the
8-byte null-pointer niche (`layoutOfTyV2`, `encodeValV2`, `decodeValV2`), and
decoding null bytes at `NonNull<u32>` is `.undefined`. `NonNull::new`,
`NonNull::new_unchecked`, `NonNull::add`, `NonNull::as_ptr`,
`NonNull::cast`, `NonNull::as_ref`, `<NonNull<T> as PartialEq>::eq`,
`<*const T>::as_ref`, and `<*mut T>::as_mut` follow their pinned `core`
bodies, and ill-typed calls fail closed with `.unsupported`. -/
theorem canary_non_null_first_class :
    let nnU32 : MirTy := .nonNull canaryU32Ty
    let dataAlloc : Allocation :=
      { allocId := 2
      , alignLog2 := 3
      , mutability := .mut
      , bytes := List.replicate 8 (.init 0 none)
      , live := true }
    -- An 8-byte slot holding a `NonNull<u32>` to offset 0 of allocation 2.
    let slotAlloc : Allocation :=
      { allocId := 3
      , alignLog2 := 3
      , mutability := .shared
      , bytes := List.replicate 8 (.init 0 (some 2))
      , live := true }
    let mem : MemoryState :=
      { allocations := [dataAlloc, slotAlloc], nextAllocId := 4 }
    let pA : PtrVal := ⟨some 2, 0, .isize⟩
    let pA4 : PtrVal := ⟨some 2, 4, .isize⟩
    let pSlot : PtrVal := ⟨some 3, 0, .isize⟩
    let pNull : PtrVal := ⟨none, 0, .isize⟩
    let zeros : List AllocByte := List.replicate 8 (.init 0 none)
    checkValV2 (.ptr pNull) nnU32 = false ∧
    checkValV2 (.ptr pA) nnU32 = true ∧
    layoutOfTyV2 (.option nnU32) = some ⟨8, 3⟩ ∧
    encodeValV2 profileV2TargetEndian (.option nnU32) (.optionVal none) =
      .ok zeros ∧
    decodeValV2 profileV2TargetEndian (.option nnU32) zeros =
      .ok (some (.optionVal none)) ∧
    decodeValV2 profileV2TargetEndian nnU32 zeros = .error .undefined ∧
    execCoreCallWithMem mem (.nonNullNew canaryU32Ty)
      [(.rawPtr .mut canaryU32Ty, .ptr pA)] (.option nnU32) =
      .ok (.optionVal (some (.ptr pA)), mem) ∧
    execCoreCallWithMem mem (.nonNullNew canaryU32Ty)
      [(.rawPtr .mut canaryU32Ty, .ptr pNull)] (.option nnU32) =
      .ok (.optionVal none, mem) ∧
    execCoreCallWithMem mem (.nonNullNew canaryU32Ty)
      [(.rawPtr .mut canaryU32Ty, .ptr pA)] nnU32 = .error .unsupported ∧
    execCoreCallWithMem mem (.nonNullNewUnchecked canaryU32Ty)
      [(.rawPtr .mut canaryU32Ty, .ptr pA)] nnU32 = .ok (.ptr pA, mem) ∧
    execCoreCallWithMem mem (.nonNullNewUnchecked canaryU32Ty)
      [(.rawPtr .mut canaryU32Ty, .ptr pNull)] nnU32 = .error .undefined ∧
    execCoreCallWithMem mem (.ptrAdd .mut canaryU32Ty)
      [(nnU32, .ptr pA), (canaryUsizeTy, canaryUsizeVal 1)] nnU32 =
      .ok (.ptr pA4, mem) ∧
    execCoreCallWithMem mem (.ptrCast .mut) [(nnU32, .ptr pA)]
      (.rawPtr .mut canaryU32Ty) = .ok (.ptr pA, mem) ∧
    execCoreCallWithMem mem (.ptrCast .mut) [(nnU32, .ptr pA)]
      (.nonNull canaryU8Ty) = .ok (.ptr pA, mem) ∧
    execCoreCallWithMem mem (.ptrCast .mut) [(nnU32, .ptr pA)]
      (.rawPtr .shared canaryU32Ty) = .error .unsupported ∧
    execCoreCallWithMem mem (.nonNullAsRef .shared canaryU32Ty)
      [(.ref .shared nnU32, .ptr pSlot)] (.ref .shared canaryU32Ty) =
      .ok (.ptr pA, mem) ∧
    execCoreCallWithMem mem (.nonNullEq canaryU32Ty)
      [(.ref .shared nnU32, .ptr pSlot), (.ref .shared nnU32, .ptr pSlot)]
      .bool = .ok (.bool true, mem) ∧
    execCoreCallWithMem mem (.ptrAsRef .shared .shared canaryU32Ty)
      [(.rawPtr .shared canaryU32Ty, .ptr pNull)]
      (.option (.ref .shared canaryU32Ty)) = .ok (.optionVal none, mem) ∧
    execCoreCallWithMem mem (.ptrAsRef .mut .mut canaryU32Ty)
      [(.rawPtr .mut canaryU32Ty, .ptr pA)]
      (.option (.ref .mut canaryU32Ty)) =
      .ok (.optionVal (some (.ptr pA)), mem) ∧
    execCoreCallWithMem mem (.ptrAsRef .shared .mut canaryU32Ty)
      [(.rawPtr .shared canaryU32Ty, .ptr pA)]
      (.option (.ref .mut canaryU32Ty)) = .error .unsupported := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A null pointer is never a valid `NonNull<T>` value, for any pointee: the
validity check behind `Option<NonNull<T>>`'s null niche. -/
theorem checkValV2_nonNull_null (pt : MirTy) :
    checkValV2 (.ptr ⟨none, 0, .isize⟩) (.nonNull pt) = false := by
  cases pt <;> rfl

/-- A wide null pointer is never a valid `NonNull<[T]>` value. -/
theorem checkValV2_nonNull_slice_null (elem : MirTy) (len : UInt64) :
    checkValV2 (.slicePtr ⟨none, 0, .isize⟩ len) (.nonNull (.slice elem)) =
      false :=
  rfl

/-- A pointer with provenance is a valid thin `NonNull<T>` exactly when it is a
valid thin raw-pointer value. -/
theorem checkValV2_nonNull_prov (pt : MirTy) (aid : Nat) (off : UInt64) :
    checkValV2 (.ptr ⟨some aid, off, .isize⟩) (.nonNull pt) =
      (!MirTy.beq pt .fmtFormatter && !isUnsizedTy pt) := by
  cases pt <;> rfl

/-- `NonNull::new_unchecked` on a null thin pointer is undefined behavior, for
every pointee and memory. -/
theorem execCoreCallOp_nonNullNewUnchecked_null (m : MemoryState) (pt : MirTy)
    (hSized : isUnsizedTy pt = false)
    (hSup : isSupportedV2LocalTy (.nonNull pt) = true) :
    execCoreCallOp m (.nonNullNewUnchecked pt)
      [(.rawPtr .mut pt, .ptr ⟨none, 0, .isize⟩)] (.nonNull pt) =
      .error .undefined := by
  unfold execCoreCallOp
  simp only [mirTy_beq_refl, hSup, hSized, Bool.not_true, Bool.or_false]
  rfl

/-- Canary: zero-sized `.struct_` and `.adtEnum` self-overlapping copies pass
`checkAssignCopyHazardV2` while non-ZST `.struct_` self-overlapping copies
fault `.undefined`, and a raw-pointer deref load of a payload `.adtEnum`
(`isSupportedV2DataTy`) decodes valid discriminants and faults `.undefined` on
invalid discriminants. -/
theorem canary_zst_copy_hazard_and_raw_ptr_payload_enum :
    let zstStructTy : MirTy :=
      .struct_ { id := 700, size := 0, alignLog2 := 0, fieldOffsets := [] } []
    let zstVarTy : MirTy :=
      .struct_ { id := 702, size := 0, alignLog2 := 0, fieldOffsets := [] } []
    let zstEnumLay : AdtEnumLayout :=
      ⟨701, 0, 0, .i8, false, [0], 0, .i8, false, 0, 0, .single⟩
    let zstEnumTy : MirTy := .adtEnum zstEnumLay [zstVarTy]
    let badDirectZstEnumLay : AdtEnumLayout :=
      ⟨704, 0, 0, .i8, false, [0], 0, .i8, false, 0, 0, .direct⟩
    let badDirectZstEnumTy : MirTy := .adtEnum badDirectZstEnumLay [zstVarTy]
    let pairLay : StructLayout :=
      { id := 703, size := 8, alignLog2 := 2, fieldOffsets := [0, 4] }
    let pairTy : MirTy := .struct_ pairLay [canaryU8Ty, canaryU32Ty]
    let vPayload : MirTy :=
      .struct_ { id := 711, size := 8, alignLog2 := 2, fieldOffsets := [4] }
        [canaryU32Ty]
    let vUnit : MirTy :=
      .struct_ { id := 712, size := 8, alignLog2 := 2, fieldOffsets := [] } []
    let payloadEnumLay : AdtEnumLayout :=
      ⟨710, 8, 2, .i8, false, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    let payloadEnumTy : MirTy := .adtEnum payloadEnumLay [vPayload, vUnit]
    let rawPtrEnumTy : MirTy := .rawPtr .mut payloadEnumTy
    let validEnumBytes : List AllocByte :=
      [.init 0, .uninit, .uninit, .uninit,
       .init 42, .init 0, .init 0, .init 0]
    let badTagEnumBytes : List AllocByte :=
      [.init 2, .uninit, .uninit, .uninit,
       .init 42, .init 0, .init 0, .init 0]
    let mem : MemoryState := {
      nextAllocId := 5
      allocations := [
        { allocId := 2, alignLog2 := 2, mutability := .mut,
          bytes := List.replicate 8 (.init 0), live := true },
        { allocId := 3, alignLog2 := 2, mutability := .mut,
          bytes := validEnumBytes, live := true },
        { allocId := 4, alignLog2 := 2, mutability := .mut,
          bytes := badTagEnumBytes, live := true }
      ]
    }
    let selfCopy : Rvalue := .use (.copy { localId := 0 })
    let derefCopy : Rvalue :=
      .use (.copy { localId := 0, projection := [.deref] })
    let pValid : PtrVal := ⟨some 3, 0, .isize⟩
    let pBadTag : PtrVal := ⟨some 4, 0, .isize⟩
    layoutOfTyV2 zstEnumTy = some ⟨0, 0⟩ ∧
    layoutOfTyV2 badDirectZstEnumTy = none ∧
    copyReprOfTyV2 badDirectZstEnumTy = .memoryCopy ∧
    checkAssignCopyHazardV2 [zstStructTy] [.indirect ⟨2, 0⟩] mem (.local 0)
      zstStructTy selfCopy = .ok () ∧
    checkAssignCopyHazardV2 [zstEnumTy] [.indirect ⟨2, 0⟩] mem (.local 0)
      zstEnumTy selfCopy = .ok () ∧
    checkAssignCopyHazardV2 [pairTy] [.indirect ⟨2, 0⟩] mem (.local 0)
      pairTy selfCopy = .error .undefined ∧
    isSupportedV2DataTy payloadEnumTy = true ∧
    evalRvalueV2 [rawPtrEnumTy] [.immediate (some (.ptr pValid))] mem
      payloadEnumTy derefCopy =
      .ok (.adtVal 0 (.tuple [.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩]),
        [.immediate (some (.ptr pValid))], mem) ∧
    evalRvalueV2 [rawPtrEnumTy] [.immediate (some (.ptr pBadTag))] mem
      payloadEnumTy derefCopy = .error .undefined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked Profile v2 `NonZero<Int>` and `is_power_of_two` canaries:
- `evalConstLitV2` faults `.undefined` on zero and accepts nonzero scalars;
- `encodeValV2` / `decodeValV2` round-trip nonzero bytes and fault `.undefined`
  on all-zero bytes;
- `numIsPowerOfTwo`, `nonZeroNew`, `nonZeroNewUnchecked`, and `nonZeroGet`
  produce exact positive and UB results;
- `optionUnwrap` over niche `.adtEnum` succeeds on `Some(NonZero)` and panics
  on `None`, while failing closed on non-`NonZero` `.adtEnum` `Option` payloads.
-/
theorem canary_nonZero_and_isPowerOfTwo_semantics :
    let u32Ty : MirTy := .int .i32 false
    let nzTy : MirTy := .nonZero .i32 false
    let noneVar : MirTy := .struct_ ⟨101, 4, 2, []⟩ []
    let someVar : MirTy := .struct_ ⟨102, 4, 2, [0]⟩ [nzTy]
    let optNzLay : AdtEnumLayout :=
      { id := 100
      , size := 4
      , alignLog2 := 2
      , discrWidth := .isize
      , discrSigned := false
      , discriminants := [0, 1]
      , tagOffset := 0
      , tagWidth := .i32
      , tagSigned := false
      , tagValidStart := 0
      , tagValidEnd := 4294967295
      , encoding := .niche 1 0 0 0 }
    let optNzTy : MirTy := .adtEnum optNzLay [noneVar, someVar]
    let optU32Ty : MirTy :=
      .adtEnum optNzLay [noneVar, .struct_ ⟨103, 4, 2, [0]⟩ [u32Ty]]
    let sv0 : ScalarVal := ⟨.i32, false, BitVec.ofNat 128 0⟩
    let sv1 : ScalarVal := ⟨.i32, false, BitVec.ofNat 128 1⟩
    let sv4 : ScalarVal := ⟨.i32, false, BitVec.ofNat 128 4⟩
    let sv6 : ScalarVal := ⟨.i32, false, BitVec.ofNat 128 6⟩
    let sv7 : ScalarVal := ⟨.i32, false, BitVec.ofNat 128 7⟩
    let zeroBytes : List AllocByte :=
      [.init 0 none, .init 0 none, .init 0 none, .init 0 none]
    let sevenBytes : List AllocByte :=
      [.init 7 none, .init 0 none, .init 0 none, .init 0 none]
    let mem : MemoryState := { allocations := [], nextAllocId := 1 }
    evalConstLitV2 nzTy (.scalar (BitVec.ofNat 128 0)) = .error .undefined ∧
    evalConstLitV2 nzTy (.scalar (BitVec.ofNat 128 7)) = .ok (.scalar sv7) ∧
    encodeValV2 .little nzTy (.scalar sv7) = .ok sevenBytes ∧
    decodeValV2 .little nzTy sevenBytes = .ok (some (.scalar sv7)) ∧
    decodeValV2 .little nzTy zeroBytes = .error .undefined ∧
    execCoreContractOpInfallible mem (.numIsPowerOfTwo .i32)
      [(u32Ty, .scalar sv0)] .bool = .ok (.bool false, mem) ∧
    execCoreContractOpInfallible mem (.numIsPowerOfTwo .i32)
      [(u32Ty, .scalar sv1)] .bool = .ok (.bool true, mem) ∧
    execCoreContractOpInfallible mem (.numIsPowerOfTwo .i32)
      [(u32Ty, .scalar sv4)] .bool = .ok (.bool true, mem) ∧
    execCoreContractOpInfallible mem (.numIsPowerOfTwo .i32)
      [(u32Ty, .scalar sv6)] .bool = .ok (.bool false, mem) ∧
    execCoreContractOpInfallible mem (.nonZeroNew .i32 false)
      [(u32Ty, .scalar sv0)] optNzTy = .ok (.adtVal 0 (.tuple []), mem) ∧
    execCoreContractOpInfallible mem (.nonZeroNew .i32 false)
      [(u32Ty, .scalar sv7)] optNzTy =
        .ok (.adtVal 1 (.tuple [.scalar sv7]), mem) ∧
    execCoreContractOpInfallible mem (.nonZeroNewUnchecked .i32 false)
      [(u32Ty, .scalar sv0)] nzTy = .error .undefined ∧
    execCoreContractOpInfallible mem (.nonZeroNewUnchecked .i32 false)
      [(u32Ty, .scalar sv7)] nzTy = .ok (.scalar sv7, mem) ∧
    execCoreContractOpInfallible mem (.nonZeroGet .i32 false)
      [(nzTy, .scalar sv7)] u32Ty = .ok (.scalar sv7, mem) ∧
    execCoreContractOpInfallible mem (.nonZeroGet .i32 false)
      [(nzTy, .scalar sv0)] u32Ty = .error .undefined ∧
    execCoreContractOpOutcome mem (.optionUnwrap nzTy)
      [(optNzTy, .adtVal 1 (.tuple [.scalar sv7]))] nzTy =
        .ok (.scalar sv7) mem ∧
    execCoreContractOpOutcome mem (.optionUnwrap nzTy)
      [(optNzTy, .adtVal 0 (.tuple []))] nzTy = .panicked ∧
    execCoreContractOpOutcome mem (.optionUnwrap u32Ty)
      [(optU32Ty, .adtVal 1 (.tuple [.scalar sv7]))] u32Ty =
        .fault .unsupported := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- `execCoreCallWithMemOutcome` executes `ptrIsNull`, `ptrIsAligned`
(failing closed `.unsupported` when allocation `alignLog2 < lay.alignLog2`),
`ptrReadUnaligned`, `ptrWriteUnaligned`, `ptrCopyNonoverlapping` (failing
closed `.unsupported` when copied bytes carry provenance), and
`ptrCopyFromNonoverlapping`; and `isSupportedV2LocalTy` admits non-recursive
`Freeze` structs carrying references and raw pointers (`[FieldWrapper; 2]`). -/
theorem canary_raw_ptr_slice_core_calls_and_ptr_ref_structs :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let u64Ty : MirTy := .int .i64 false
    let usizeTy : MirTy := .int .isize false
    let allocAligned : Allocation :=
      { allocId := 1
      , alignLog2 := 2
      , mutability := .mut
      , bytes :=
          [ .init 1, .init 0x78, .init 0x56, .init 0x34, .init 0x12
          , .uninit, .init 9 (some 42), .uninit ]
      , live := true }
    let allocLowAlign : Allocation :=
      { allocId := 2
      , alignLog2 := 0
      , mutability := .shared
      , bytes := [.init 1, .init 2, .init 3, .init 4]
      , live := true }
    let allocRo : Allocation :=
      { allocId := 3
      , alignLog2 := 2
      , mutability := .shared
      , bytes := [.init 10, .init 20, .init 30, .init 40]
      , live := true }
    let mem : MemoryState :=
      { allocations := [allocAligned, allocLowAlign, allocRo], nextAllocId := 4 }
    let pNull : PtrVal := ⟨none, 0, .isize⟩
    let pDangleU32 : PtrVal := ⟨none, 4, .isize⟩
    let p1Off0 : PtrVal := ⟨some 1, 0, .isize⟩
    let p1Off1 : PtrVal := ⟨some 1, 1, .isize⟩
    let p1Off4 : PtrVal := ⟨some 1, 4, .isize⟩
    let p1Off5 : PtrVal := ⟨some 1, 5, .isize⟩
    let p1End : PtrVal := ⟨some 1, 8, .isize⟩
    let p1Oob : PtrVal := ⟨some 1, 9, .isize⟩
    let pUnknown : PtrVal := ⟨some 99, 0, .isize⟩
    let p2Off0 : PtrVal := ⟨some 2, 0, .isize⟩
    let fieldWrapper : MirTy :=
      .struct_ ⟨900, 32, 3, [0, 16]⟩
        [.ref .shared (.slice u64Ty), .ref .shared .str]
    let arrWrapper : MirTy := .array fieldWrapper 2
    let nestedRefStruct : MirTy :=
      .struct_ ⟨901, 8, 3, [0]⟩ [.ref .shared (.ref .shared u8Ty)]
    -- `ptrIsNull` & `ptrIsAligned`
    execCoreCallWithMemOutcome mem (.ptrIsNull .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr pNull)] .bool = .ok (.bool true) mem ∧
    execCoreCallWithMemOutcome mem (.ptrIsNull .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr p1Off0)] .bool = .ok (.bool false) mem ∧
    execCoreCallWithMemOutcome mem (.ptrIsNull .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr p1End)] .bool = .ok (.bool false) mem ∧
    execCoreCallWithMemOutcome mem (.ptrIsNull .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr p1Oob)] .bool = .fault .unsupported ∧
    execCoreCallWithMemOutcome mem (.ptrIsNull .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr pUnknown)] .bool = .fault .unsupported ∧
    execCoreCallWithMemOutcome mem (.ptrIsAligned .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr p1Off4)] .bool = .ok (.bool true) mem ∧
    execCoreCallWithMemOutcome mem (.ptrIsAligned .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr p1Off1)] .bool = .ok (.bool false) mem ∧
    execCoreCallWithMemOutcome mem (.ptrIsAligned .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr p2Off0)] .bool = .fault .unsupported ∧
    execCoreCallWithMemOutcome mem (.ptrIsAligned .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr pDangleU32)] .bool = .ok (.bool true) mem ∧
    -- `ptrReadUnaligned`, `ptrWriteUnaligned`, `ptrCopyNonoverlapping`
    execCoreCallWithMemOutcome mem (.ptrReadUnaligned .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr p1Off1)] u32Ty =
        .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 0x12345678⟩) mem ∧
    (match execCoreCallWithMemOutcome mem (.ptrWriteUnaligned u32Ty)
      [(.rawPtr .mut u32Ty, .ptr p1Off1),
       (u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 0x04030201⟩)] .unit with
     | .ok .unit mem' =>
       execCoreCallWithMemOutcome mem' (.ptrReadUnaligned .shared u32Ty)
         [(.rawPtr .shared u32Ty, .ptr p1Off1)] u32Ty
     | other => other) =
        .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 0x04030201⟩)
          { mem with allocations :=
            (replaceAllocation
              ({ allocAligned with bytes :=
                [ .init 1, .init 1, .init 2, .init 3, .init 4
                , .uninit, .init 9 (some 42), .uninit ] })
              mem.allocations) } ∧
    (match execCoreCallWithMemOutcome mem (.ptrCopyNonoverlapping .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p1Off4),
       (.rawPtr .mut u8Ty, .ptr p1Off0),
       (usizeTy, .scalar ⟨.isize, false, BitVec.ofNat 128 2⟩)] .unit with
     | .ok .unit mem' =>
       (findAllocation 1 mem'.allocations).map (fun a => a.bytes.take 2)
     | _ => none) = some [.init 0x12, .uninit] ∧
    execCoreCallWithMemOutcome mem (.ptrCopyNonoverlapping .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p1Off5),
       (.rawPtr .mut u8Ty, .ptr p1Off0),
       (usizeTy, .scalar ⟨.isize, false, BitVec.ofNat 128 2⟩)] .unit =
        .fault .unsupported ∧
    execCoreCallWithMemOutcome mem (.ptrCopyFromNonoverlapping u8Ty)
      [(.rawPtr .mut u8Ty, .ptr p1Off1),
       (.rawPtr .shared u8Ty, .ptr p1Off0),
       (usizeTy, .scalar ⟨.isize, false, BitVec.ofNat 128 2⟩)] .unit =
        .fault .undefined ∧
    -- Zero-size provenance accesses mirror `ptrIsNull`: one-past-end
    -- succeeds, while out-of-bounds or unknown provenance fails closed.
    execCoreCallWithMemOutcome mem (.ptrCopyNonoverlapping .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p1End),
       (.rawPtr .mut u8Ty, .ptr p1End),
       (usizeTy, .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩)] .unit =
        .ok .unit mem ∧
    execCoreCallWithMemOutcome mem (.ptrCopyNonoverlapping .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p1Oob),
       (.rawPtr .mut u8Ty, .ptr p1Off0),
       (usizeTy, .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩)] .unit =
        .fault .unsupported ∧
    execCoreCallWithMemOutcome mem (.ptrReadUnaligned .shared .unit)
      [(.rawPtr .shared .unit, .ptr p1End)] .unit = .ok .unit mem ∧
    execCoreCallWithMemOutcome mem (.ptrReadUnaligned .shared .unit)
      [(.rawPtr .shared .unit, .ptr p1Oob)] .unit = .fault .unsupported ∧
    execCoreCallWithMemOutcome mem (.ptrWriteUnaligned .unit)
      [(.rawPtr .mut .unit, .ptr p1End), (.unit, .unit)] .unit =
        .ok .unit mem ∧
    execCoreCallWithMemOutcome mem (.ptrWriteUnaligned .unit)
      [(.rawPtr .mut .unit, .ptr pUnknown), (.unit, .unit)] .unit =
        .fault .unsupported ∧
    -- Ref/raw-ptr struct admission
    isSupportedV2LocalTy fieldWrapper = true ∧
    isSupportedV2LocalTy arrWrapper = true ∧
    isSupportedV2LocalTy (.tuple [fieldWrapper, u8Ty]) = true ∧
    isSupportedV2LocalTy (.ref .shared fieldWrapper) = false ∧
    isSupportedV2LocalTy nestedRefStruct = false ∧
    -- `coreCallOperandsAdmittedV2` fails closed on `.indirect` destinations and
    -- in-place moved `.indirect` arguments for raw-pointer core calls
    -- (`x = read_unaligned(&raw const x)` and
    -- `write_unaligned(&raw mut x, x)`).
    coreCallOperandsAdmittedV2
      [.indirect ⟨1, 0⟩, .immediate (some (.ptr p1Off0))]
      (.ptrReadUnaligned .shared u32Ty)
      [.copy ⟨1, []⟩] ⟨0, []⟩ = false ∧
    coreCallOperandsAdmittedV2
      [.immediate none, .immediate (some (.ptr p1Off0)), .indirect ⟨1, 0⟩]
      (.ptrWriteUnaligned u32Ty)
      [.copy ⟨1, []⟩, .move ⟨2, []⟩] ⟨0, []⟩ = false ∧
    -- `ptrReadUnaligned` fails closed with `.unsupported` on provenance-bearing
    -- bytes (`OFFSET_IS_ADDR = false`).
    execCoreCallWithMemOutcome mem (.ptrReadUnaligned .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨some 1, 6, .isize⟩)] u8Ty =
        .fault .unsupported := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `-Cpanic=unwind` & TB v3 Protector Unwind Canaries (`T2-20c`) -/

@[expose] noncomputable def unwindCanaryExecV2 :
    Nat → Program → State → Option (StepResult State TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepV2 p s with
    | .step s' => unwindCanaryExecV2 n p s'
    | other => some other

@[expose] noncomputable def unwindCanaryExecTb :
    Nat → Program → TbProgramMeta → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _, _ => none
  | n + 1, p, pm, s =>
    match evalStepTbWith p pm 0 s with
    | .step s' => unwindCanaryExecTb n p pm s'
    | other => some other

/-- Positive `-Cpanic=unwind` multi-frame cleanup canary in Profile v2:
callee panics into its cleanup block (`*r = 5`), executes `.unwindResume` into
caller's cleanup block (`*r = 9`), and completes with `.done (.unwound cm')`
carrying `9`. -/
theorem unwind_cleanup_v2_multiframe_canary :
    let u8Ty : MirTy := .int .i8 false
    let refMutU8 : MirTy := .ref .mut u8Ty
    let initCm : CallerMemory := ⟨[{
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 0 none], live := true
    }]⟩
    let callerBody : Body := {
      argumentCount := 1
      locals := [.unit, refMutU8, .unit]
      basicBlocks := [
        { statements := []
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨2, []⟩ (some 1) (.cleanup 2)
          cleanup := false },
        { statements := [], terminator := .return_, cleanup := false },
        { statements := [
            .assign ⟨1, [.deref]⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 9)⟩))
          ]
          terminator := .unwindResume
          cleanup := true }
      ]
      identity := "canary::unwind_caller"
    }
    let calleeBody : Body := {
      argumentCount := 1
      locals := [.unit, refMutU8]
      basicBlocks := [
        { statements := []
          terminator := .assert (.constant ⟨.bool, .scalar 0⟩) true .divByZero 0 (.cleanup 1)
          cleanup := false },
        { statements := [
            .assign ⟨1, [.deref]⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 5)⟩))
          ]
          terminator := .unwindResume
          cleanup := true }
      ]
      identity := "canary::unwind_callee"
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      panicStrategy := .unwind
      hasLocalPanicHandler := false
      entryDefId := 0
      bodies := [callerBody, calleeBody]
    }
    let s0 : State := {
      frames := [{
        defId := 0, blockIdx := 0, stmtIdx := 0,
        locals := [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩)), .immediate none]
      }]
      callerMem := initCm
      mem := { allocations := initCm.allocations, nextAllocId := 2 }
    }
    unwindCanaryExecV2 8 prog s0 =
      some (.done (.unwound ⟨[{
        allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [.init 9 none], live := true
      }]⟩)) :=
  rfl

/-- Negative `-Cpanic=unwind` canaries in Profile v2:
1. Double-panic in callee cleanup (`unwind := .terminate`) aborts cleanly with
   callee's pre-abort write (`5`), skipping caller cleanup.
2. Unwinding across `unwind := .unreachable` faults `.fault .undefined`.
3. `hasLocalPanicHandler := true` under `.unwind` stays `.fault .unsupported`.
4. `TerminatorKind.unwindResume` in a non-cleanup block stays
   `.fault .unsupported`. -/
theorem unwind_cleanup_v2_negative_canaries :
    let u8Ty : MirTy := .int .i8 false
    let refMutU8 : MirTy := .ref .mut u8Ty
    let initCm : CallerMemory := ⟨[{
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 0 none], live := true
    }]⟩
    let mkState (d : DefId) (b : BasicBlockId) (callers : List FrameState) : State := {
      frames := {
        defId := d, blockIdx := b, stmtIdx := 0,
        locals := [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      } :: callers
      callerMem := initCm
      mem := { allocations := initCm.allocations, nextAllocId := 2 }
    }
    let callerUnreach : Body := {
      argumentCount := 1
      locals := [.unit, refMutU8, .unit]
      basicBlocks := [
        { statements := []
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨2, []⟩ (some 1) .unreachable
          cleanup := false },
        { statements := [], terminator := .return_, cleanup := false }
      ]
    }
    let calleeDoublePanic : Body := {
      argumentCount := 1
      locals := [.unit, refMutU8]
      basicBlocks := [
        { statements := [
            .assign ⟨1, [.deref]⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 5)⟩))
          ]
          terminator := .assert (.constant ⟨.bool, .scalar 0⟩) true .boundsCheck 0 .terminate
          cleanup := true }
      ]
    }
    let calleeResume : Body := {
      argumentCount := 1
      locals := [.unit, refMutU8]
      basicBlocks := [
        { statements := [], terminator := .unwindResume, cleanup := true }
      ]
    }
    let callerFrame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0,
      locals := [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩)), .immediate none]
    }
    let progDouble : Program := {
      scope := .crate, pointerWidthBits := 64, mirProfileVersion := 2,
      panicStrategy := .unwind, hasLocalPanicHandler := false,
      bodies := [callerUnreach, calleeDoublePanic]
    }
    let progUnreach : Program := {
      scope := .crate, pointerWidthBits := 64, mirProfileVersion := 2,
      panicStrategy := .unwind, hasLocalPanicHandler := false,
      bodies := [callerUnreach, calleeResume]
    }
    let progLocalHandler : Program := {
      progDouble with hasLocalPanicHandler := true
    }
    let nonCleanupBb : BasicBlock := {
      statements := [], terminator := .unwindResume, cleanup := false
    }
    unwindCanaryExecV2 4 progDouble (mkState 1 0 [callerFrame]) =
      some (.done (.aborted ⟨[{
        allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [.init 5 none], live := true
      }]⟩)) ∧
    evalStepV2 progUnreach (mkState 1 0 [callerFrame]) = .fault .undefined ∧
    unwindCanaryExecV2 4 progLocalHandler (mkState 1 0 [callerFrame]) =
      some (.fault .unsupported) ∧
    evalUnwindResumeV2 progUnreach nonCleanupBb callerFrame []
      MemoryState.empty ⟨[]⟩ = .fault .unsupported := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Negative Tree Borrows v3 (`MirProfileV3Tb`) protector unwind canary:
callee holds a protected `r : &mut u8` (`FnEntry` protector on `frameId = 2`,
tag `2` child of root tag `1`) and writes through an aliased raw pointer
`p : *mut u8` (tag `1`) inside its OWN cleanup block (`cleanup := true`, before
`unwindResume`) -> `.fault .undefined`. -/
theorem tb_v3_protector_held_in_callee_cleanup_ub_canary :
    let u8Ty : MirTy := .int .i8 false
    let refMutU8 : MirTy := .ref .mut u8Ty
    let rawMutU8 : MirTy := .rawPtr .mut u8Ty
    let initAlloc : Allocation := {
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 0 none], live := true
    }
    let callerBody : Body := {
      argumentCount := 1
      locals := [.unit, rawMutU8, .unit]
      basicBlocks := [
        { statements := []
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨2, []⟩ (some 1) (.cleanup 2)
          cleanup := false },
        { statements := [], terminator := .return_, cleanup := false },
        { statements := [], terminator := .unwindResume, cleanup := true }
      ]
      identity := "canary::tb_unwind_caller_ub"
    }
    let calleeWritesInOwnCleanup : Body := {
      argumentCount := 2
      locals := [.unit, refMutU8, rawMutU8]
      basicBlocks := [
        { statements := []
          terminator := .assert (.constant ⟨.bool, .scalar 0⟩) true .divByZero 0 (.cleanup 1)
          cleanup := false },
        { statements := [
            .assign ⟨2, [.deref]⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 3)⟩))
          ]
          terminator := .unwindResume
          cleanup := true }
      ]
      identity := "canary::tb_callee_own_cleanup_ub"
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 3
      panicStrategy := .unwind
      hasLocalPanicHandler := false
      entryDefId := 0
      bodies := [callerBody, calleeWritesInOwnCleanup]
    }
    let sCallee : StateTb := {
      frames := [
        { frameId := 2
          frame := {
            defId := 1, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩))
            ]
          }
          localTags := [.none, .ptrTag (some 2), .ptrTag (some 1)] },
        { frameId := 1
          frame := {
            defId := 0, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
              .immediate none
            ]
          }
          localTags := [.none, .ptrTag (some 1), .none] }
      ]
      nextFrameId := 3
      nextTag := 3
      tbState := {
        frames := [{ frameId := 2, protectedTags := [(1, 2)] }, { frameId := 1, protectedTags := [] }]
        allocTrees := [{
          allocId := 1
          tree := [
            { tag := 1, parent := none, children := [2] },
            { tag := 2, parent := some 1, children := [] }
          ]
          segments := [{
            offset := 0, size := 1
            entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
            ]
          }]
        }]
      }
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[initAlloc]⟩
      mem := { nextAllocId := 2, allocations := [initAlloc] }
    }
    unwindCanaryExecTb 4 prog { bodyMeta := [] } sCallee = some (.fault .undefined) :=
  rfl

/-- Positive Tree Borrows v3 (`MirProfileV3Tb`) protector unwind canary:
callee unwinds out of its frame via `unwindResume` (releasing `frameId = 2`'s
`FnEntry` protector on tag `2` via `tbExitFrameAndClean`), then caller's
cleanup block writes `7 : u8` through `p : *mut u8` (tag `1`) -> `.done
(.unwound cm')` carrying `7`. -/
theorem tb_v3_protector_released_on_unwind_resume_canary :
    let u8Ty : MirTy := .int .i8 false
    let refMutU8 : MirTy := .ref .mut u8Ty
    let rawMutU8 : MirTy := .rawPtr .mut u8Ty
    let initAlloc : Allocation := {
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 0 none], live := true
    }
    let callerBody : Body := {
      argumentCount := 1
      locals := [.unit, rawMutU8, .unit]
      basicBlocks := [
        { statements := []
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨2, []⟩ (some 1) (.cleanup 2)
          cleanup := false },
        { statements := [], terminator := .return_, cleanup := false },
        { statements := [
            .assign ⟨1, [.deref]⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 7)⟩))
          ]
          terminator := .unwindResume
          cleanup := true }
      ]
      identity := "canary::tb_unwind_caller_ok"
    }
    let calleeReleasesProtector : Body := {
      argumentCount := 2
      locals := [.unit, refMutU8, rawMutU8]
      basicBlocks := [
        { statements := []
          terminator := .assert (.constant ⟨.bool, .scalar 0⟩) true .divByZero 0 (.cleanup 1)
          cleanup := false },
        { statements := [], terminator := .unwindResume, cleanup := true }
      ]
      identity := "canary::tb_callee_releases_protector"
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 3
      panicStrategy := .unwind
      hasLocalPanicHandler := false
      entryDefId := 0
      bodies := [callerBody, calleeReleasesProtector]
    }
    let sCallee : StateTb := {
      frames := [
        { frameId := 2
          frame := {
            defId := 1, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩))
            ]
          }
          localTags := [.none, .ptrTag (some 2), .ptrTag (some 1)] },
        { frameId := 1
          frame := {
            defId := 0, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
              .immediate none
            ]
          }
          localTags := [.none, .ptrTag (some 1), .none] }
      ]
      nextFrameId := 3
      nextTag := 3
      tbState := {
        frames := [{ frameId := 2, protectedTags := [(1, 2)] }, { frameId := 1, protectedTags := [] }]
        allocTrees := [{
          allocId := 1
          tree := [
            { tag := 1, parent := none, children := [2] },
            { tag := 2, parent := some 1, children := [] }
          ]
          segments := [{
            offset := 0, size := 1
            entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
            ]
          }]
        }]
      }
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[initAlloc]⟩
      mem := { nextAllocId := 2, allocations := [initAlloc] }
    }
    unwindCanaryExecTb 6 prog { bodyMeta := [] } sCallee =
      some (.done (.unwound ⟨[{
        allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [.init 7 none], live := true
      }]⟩)) :=
  rfl

end Anneal.Core

end
