-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step.CoreDispatchV2

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.Step.CoreDispatchV2`

Holds positive anti-overreach canaries and shared helpers for
`StepCoreDispatchRefutations.lean` without importing `Boundary.lean` or
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Empty `MemoryState` alias for leaf fixtures. -/
noncomputable def emptyMemory : MemoryState := MemoryState.empty

/-- Live mutable 4-byte allocation holding initialized `0` bytes. -/
noncomputable def v2MutInit4Alloc : Allocation := {
  allocId := 1
  alignLog2 := 2
  mutability := .mut
  bytes := [.init 0 none, .init 0 none, .init 0 none, .init 0 none]
  live := true
}

/-- Wrap a single allocation in a `MemoryState`. -/
noncomputable def v2MemOf (a : Allocation) : MemoryState :=
  { nextAllocId := 2, allocations := [a] }

/-- Construct an `isize` scalar `Val` from its two's-complement bit pattern. -/
noncomputable def v2IsizeBits (bits : Nat) : Val :=
  .scalar ⟨.isize, true, BitVec.ofNat 128 bits⟩

/-- Construct a `usize` scalar `Val`. -/
noncomputable def v2UsizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- Anti-overreach positive canary for
`Trusted.MirSemantics.Step.CoreDispatchV2`:
valid `usize::unchecked_sub` and valid UTF-8 `&str` `validatePanicAbortArgs`
continue to succeed under every single-guard mutant of `CoreDispatchV2`. -/
theorem step_core_dispatch_sanity_basic :
    let okStrMem : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2, bytes := [.init 0x6f none, .init 0x6b none],
        alignLog2 := 0, mutability := .shared, live := true
      }]
    }
    execCoreCallOp MemoryState.empty .usizeUncheckedSub
      [(.int .isize false, .scalar ⟨.isize, false, 10⟩),
       (.int .isize false, .scalar ⟨.isize, false, 3⟩)]
      (.int .isize false) = .ok (.scalar ⟨.isize, false, 7⟩) ∧
    validatePanicAbortArgs okStrMem
      [(.ref .shared .str, .slicePtr ⟨some 2, 0, .isize⟩ 2)] = .ok () :=
  ⟨rfl, rfl⟩


noncomputable def coreOutcomeToExcept :
    CoreCallOutcome → Except FaultKind (Val × MemoryState)
  | .ok v m => .ok (v, m)
  | .panicked => .error corePanicTrap
  | .fault k => .error k

noncomputable def execCoreContractOp (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  coreOutcomeToExcept (execCoreContractOpOutcome m op args dstTy)

/-- Read-only 4-byte allocation holding 2 initialized `u16` elements for the
`get_unchecked` element-stride refutations. -/
noncomputable def sharedInitU16x2Mem : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 1
      mutability := .shared
      bytes := [.init 1 none, .init 0 none, .init 2 none, .init 0 none]
      live := true
    }], nextAllocId := 2 }

/-- Anti-overreach canaries for core scalar and slice ops: in-bounds
`next_power_of_two`, `next_multiple_of`, `div_ceil`, `checked_shl`,
`count_ones`, `trailing_zeros`, `overflowing_mul`, `mem::size_of`,
`intFromLeBytes`, and `get_unchecked(idx: usize)` continue to succeed. -/
theorem positive_core_scalar_ops_canaries :
    execNextPowerOfTwo .i8 128 = .ok ⟨.i8, false, 128⟩ ∧
    execNextMultipleOf .i8 13 4 = .ok ⟨.i8, false, 16⟩ ∧
    execCoreContractOp MemoryState.empty (.numDivCeil .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 13⟩),
       (.int .i8 false, .scalar ⟨.i8, false, 4⟩)] (.int .i8 false) =
      .ok (.scalar ⟨.i8, false, 4⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCheckedShl .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 1⟩),
       (.int .i32 false, .scalar ⟨.i32, false, 7⟩)]
      (.option (.int .i8 false)) =
      .ok (.optionVal (some (.scalar ⟨.i8, false, 128⟩)), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCountOnes .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, BitVec.ofNat 128 0xff⟩)]
      (.int .i32 false) =
      .ok (.scalar ⟨.i32, false, 8⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numTrailingZeros .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 8⟩)] (.int .i32 false) =
      .ok (.scalar ⟨.i32, false, 3⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingMul .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 12⟩),
       (.int .i8 false, .scalar ⟨.i8, false, 10⟩)]
      (.tuple [.int .i8 false, .bool]) =
      .ok (.tuple [.scalar ⟨.i8, false, 120⟩, .bool false], MemoryState.empty) ∧
    execCoreCallOp MemoryState.empty
      (.memSizeOf (.option (.int .i64 false))) [] (.int .isize false) =
      .ok (.scalar ⟨.isize, false, 16⟩) ∧
    execCoreCallOp MemoryState.empty (.intFromLeBytes .i16 false)
      [(.array (.int .i8 false) 2,
        .array [.scalar ⟨.i8, false, 0x34⟩, .scalar ⟨.i8, false, 0x12⟩])]
      (.int .i16 false) =
      .ok (.scalar ⟨.i16, false, 0x1234⟩) ∧
    execCoreCallOp sharedInitU16x2Mem .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i16 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.int .isize false, .scalar ⟨.isize, false, 0⟩)]
      (.ref .shared (.int .i16 false)) =
      .ok (.ptr ⟨some 1, 0, .isize⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive canary for `nonNullNewUnchecked`: a non-null provenance-free
pointer (such as `NonNull::dangling`'s address) and a pointer in bounds or one
past the end of a live allocation pass through unchanged as a `NonNull<T>`
(`MirTy.nonNull`). -/
theorem sanity_step_v2_non_null_new_unchecked_ok :
    let u8Ty : MirTy := .int .i8 false
    execCoreCallOp (v2MemOf v2MutInit4Alloc) (.nonNullNewUnchecked u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨none, 8, .isize⟩)] (.nonNull u8Ty) =
      .ok (.ptr ⟨none, 8, .isize⟩) ∧
    execCoreCallOp (v2MemOf v2MutInit4Alloc) (.nonNullNewUnchecked u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨some 1, 4, .isize⟩)] (.nonNull u8Ty) =
      .ok (.ptr ⟨some 1, 4, .isize⟩) ∧
    execCoreCallOp (v2MemOf v2MutInit4Alloc)
      (.nonNullNewUnchecked (.slice u8Ty))
      [(.rawPtr .mut (.slice u8Ty), .slicePtr ⟨some 1, 0, .isize⟩ 4)]
      (.nonNull (.slice u8Ty)) =
      .ok (.slicePtr ⟨some 1, 0, .isize⟩ 4) :=
  ⟨rfl, rfl, rfl⟩

/-- Positive canary for `.ptrNull` and `.ptrSliceFromRawParts`: null raw
pointers synthesize `⟨none, 0, .isize⟩` for sized pointees (including ZSTs),
and `slice_from_raw_parts{,_mut}` preserves data pointer address/provenance
and `len` metadata without dereferencing or null-checking. -/
theorem sanity_step_v2_ptr_null_and_slice_from_raw_parts_ok :
    let u8Ty : MirTy := .int .i8 false
    execCoreCallOp MemoryState.empty (.ptrNull .shared u8Ty)
      [] (.rawPtr .shared u8Ty) = .ok (.ptr ⟨none, 0, .isize⟩) ∧
    execCoreCallOp MemoryState.empty (.ptrNull .mut .unit)
      [] (.rawPtr .mut .unit) = .ok (.ptr ⟨none, 0, .isize⟩) ∧
    execCoreCallOp (v2MemOf v2MutInit4Alloc)
      (.ptrSliceFromRawParts .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨some 1, 0, .isize⟩),
       (.int .isize false, .scalar ⟨.isize, false, 4⟩)]
      (.rawPtr .shared (.slice u8Ty)) =
      .ok (.slicePtr ⟨some 1, 0, .isize⟩ 4) ∧
    execCoreCallOp MemoryState.empty
      (.ptrSliceFromRawParts .mut u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨none, 0, .isize⟩),
       (.int .isize false, .scalar ⟨.isize, false, 99⟩)]
      (.rawPtr .mut (.slice u8Ty)) =
      .ok (.slicePtr ⟨none, 0, .isize⟩ 99) :=
  ⟨rfl, rfl, rfl, rfl⟩

end GuardMutation
