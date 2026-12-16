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
import Trusted.MirSemantics.CoreContracts
import CoreContractsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.CoreContracts`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `core_contracts_slice_subslice_in_mut`: `Index::index(0..1)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though `reqMut = .shared`, because `execSliceSubsliceOutcome` validates the
input at `inMut`. -/
theorem refute_core_contracts_slice_subslice_in_mut :
    (match execCoreContractOp sharedInit2Mem
        (.sliceIndexRange .shared (.int .i8 false))
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.range (.int .isize false), .range 0 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `core_contracts_slice_split_at_in_mut`: `slice::split_at(1)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though `reqMut = .shared`, because `execSliceSplitAtOutcome` validates the
input at `inMut`. -/
theorem refute_core_contracts_slice_split_at_in_mut :
    (match execCoreContractOp sharedInit2Mem
        (.sliceSplitAt .shared (.int .i8 false))
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.int .isize false, .scalar ⟨.isize, false, 1⟩)]
        (.tuple [.ref .shared (.slice (.int .i8 false)),
          .ref .shared (.slice (.int .i8 false))]) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `core_contracts_i128_host_overflow`: 128-bit checked, saturating,
and overflowing arithmetic detect mathematical overflow (`intHostOverflow`)
before `BitVec 128` carrier truncation across unsigned and signed edges. -/
theorem refute_core_contracts_i128_host_overflow :
    let u128Ty : MirTy := .int .i128 false
    let i128Ty : MirTy := .int .i128 true
    let u128Max : ScalarVal :=
      ⟨.i128, false, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    let u128Zero : ScalarVal := ⟨.i128, false, 0⟩
    let u128One : ScalarVal := ⟨.i128, false, 1⟩
    let u128Two : ScalarVal := ⟨.i128, false, 2⟩
    let i128Max : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105727⟩
    let i128Min : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105728⟩
    let i128One : ScalarVal := ⟨.i128, true, 1⟩
    let i128NegOne : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    let u128Two64 : ScalarVal :=
      ⟨.i128, false, BitVec.ofNat 128 18446744073709551616⟩
    execCoreContractOp MemoryState.empty (.numCheckedAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCheckedSub .i128 false)
      [(u128Ty, .scalar u128Zero), (u128Ty, .scalar u128One)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCheckedAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)]
      (.option i128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCheckedMul .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128Two)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)] u128Ty =
      .ok (.scalar u128Max, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)] i128Ty =
      .ok (.scalar i128Max, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingAdd .i128 true)
      [(i128Ty, .scalar i128Min), (i128Ty, .scalar i128NegOne)] i128Ty =
      .ok (.scalar i128Min, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Zero, .bool true], MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingSub .i128 false)
      [(u128Ty, .scalar u128Zero), (u128Ty, .scalar u128One)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Max, .bool true], MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)]
      (.tuple [i128Ty, .bool]) =
      .ok (.tuple [.scalar i128Min, .bool true], MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingMul .i128 false)
      [(u128Ty, .scalar u128Two64), (u128Ty, .scalar u128Two64)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Zero, .bool true], MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `core_contracts_option_unwrap_refs_valid`: `Option::unwrap` on
`Some(&u8)` pointing into a dead allocation faults `.undefined` via
`refsValidInMem`, while a live `Some(&u8)` succeeds. -/
theorem refute_core_contracts_option_unwrap_refs_valid :
    let refU8Ty : MirTy := .ref .shared (.int .i8 false)
    let deadMem : MemoryState := {
      allocations := [{
        allocId := 2
        alignLog2 := 0
        mutability := .shared
        bytes := [.init 7 none]
        live := false
      }]
      nextAllocId := 3
    }
    let liveMem : MemoryState := {
      allocations := [{
        allocId := 2
        alignLog2 := 0
        mutability := .shared
        bytes := [.init 7 none]
        live := true
      }]
      nextAllocId := 3
    }
    execCoreContractOp deadMem (.optionUnwrap refU8Ty)
      [(.option refU8Ty, .optionVal (some (.ptr ⟨some 2, 0, .isize⟩)))]
      refU8Ty = .error .undefined ∧
    execCoreContractOp liveMem (.optionUnwrap refU8Ty)
      [(.option refU8Ty, .optionVal (some (.ptr ⟨some 2, 0, .isize⟩)))]
      refU8Ty = .ok (.ptr ⟨some 2, 0, .isize⟩, liveMem) :=
  ⟨rfl, rfl⟩

/-- Helper memory holding a live outer `&u32` slot (allocId 2) pointing to a
live initialized `u32` (allocId 1, value `7`) and a second outer slot
(allocId 3) pointing to a dead `u32` allocation (allocId 4). -/
private noncomputable def nestedU32Mem : MemoryState :=
  let liveInnerPtrBytes : List AllocByte :=
    [.init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
     .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1)]
  let deadInnerPtrBytes : List AllocByte :=
    [.init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4),
     .init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4)]
  { allocations := [
      { allocId := 1, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true },
      { allocId := 2, alignLog2 := 3, mutability := .mut,
        bytes := liveInnerPtrBytes, live := true },
      { allocId := 3, alignLog2 := 3, mutability := .shared,
        bytes := deadInnerPtrBytes, live := true },
      { allocId := 4, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := false }
    ],
    nextAllocId := 5 }

/-- Guard `core_contracts_default_val_dst_type`: `CoreCallOp.defaultVal`
rejects a destination type that disagrees with the op's integer type. -/
theorem refute_core_contracts_default_val_dst_type :
    (match execCoreContractOp nestedU32Mem (.defaultVal (.int .i8 false)) []
        (.int .i32 false) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `core_contracts_ref_int_partial_eq_second_arg`:
`CoreCallOp.refIntPartialEq` validates and reads the second `&&int` argument,
faulting `.undefined` when the second argument's inner `&u32` is dead. -/
theorem refute_core_contracts_ref_int_partial_eq_second_arg :
    let rrU32 := MirTy.ref .shared (.ref .shared (.int .i32 false))
    (match execCoreContractOp nestedU32Mem (.refIntPartialEq .i32 false false)
        [(rrU32, .ptr ⟨some 2, 0, .isize⟩), (rrU32, .ptr ⟨some 3, 0, .isize⟩)]
        .bool with
     | .error .undefined => True
     | _ => False) ∧
    (match execCoreContractOp nestedU32Mem (.refIntPartialEq .i32 false false)
        [(rrU32, .ptr ⟨some 2, 0, .isize⟩), (rrU32, .ptr ⟨some 2, 0, .isize⟩)]
        .bool with
     | .ok (.bool true, _) => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `core_contracts_ref_int_ord_cmp_second_arg`:
`CoreCallOp.refIntOrdCmp` validates and reads the second `&int` argument,
faulting `.undefined` when the second argument's `&i32` is dead while
returning `.ordering .equal` on two valid equal `&i32` references. -/
theorem refute_core_contracts_ref_int_ord_cmp_second_arg :
    let rI32 := MirTy.ref .shared (.int .i32 true)
    let m : MemoryState :=
      { allocations := [
          { allocId := 1, alignLog2 := 2, mutability := .shared,
            bytes := [.init 5 none, .init 0 none, .init 0 none, .init 0 none],
            live := true },
          { allocId := 2, alignLog2 := 2, mutability := .shared,
            bytes := [.init 5 none, .init 0 none, .init 0 none, .init 0 none],
            live := false }
        ], nextAllocId := 3 }
    (match execCoreContractOp m (.refIntOrdCmp .i32 true)
        [(rI32, .ptr ⟨some 1, 0, .isize⟩), (rI32, .ptr ⟨some 2, 0, .isize⟩)]
        .ordering with
     | .error .undefined => True
     | _ => False) ∧
    (match execCoreContractOp m (.refIntOrdCmp .i32 true)
        [(rI32, .ptr ⟨some 1, 0, .isize⟩), (rI32, .ptr ⟨some 1, 0, .isize⟩)]
        .ordering with
     | .ok (.ordering .equal, _) => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `core_contracts_ref_int_ord_cmp_ty_match`:
`CoreCallOp.refIntOrdCmp` fails closed with `.error .unsupported` when
the argument integer width, signedness, or destination type disagrees with
the operation's parameters. -/
theorem refute_core_contracts_ref_int_ord_cmp_ty_match :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1, alignLog2 := 2, mutability := .shared,
          bytes := [.init 5 none, .init 0 none, .init 0 none, .init 0 none],
          live := true }],
        nextAllocId := 2 }
    execCoreContractOp m (.refIntOrdCmp .i32 true)
      [(.ref .shared (.int .i32 true), .ptr ⟨some 1, 0, .isize⟩),
       (.ref .shared (.int .i32 true), .ptr ⟨some 1, 0, .isize⟩)]
      .bool = .error .unsupported ∧
    execCoreContractOp m (.refIntOrdCmp .i32 true)
      [(.ref .shared (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩),
       (.ref .shared (.int .i32 true), .ptr ⟨some 1, 0, .isize⟩)]
      .ordering = .error .unsupported ∧
    execCoreContractOp m (.refIntOrdCmp .i32 true)
      [(.ref .shared (.int .i16 true), .ptr ⟨some 1, 0, .isize⟩),
       (.ref .shared (.int .i32 true), .ptr ⟨some 1, 0, .isize⟩)]
      .ordering = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩



/-- Guard `core_contracts_next_power_of_two_overflow_trap`: `next_power_of_two`
fails closed via `corePanicTrap` when `self > 2^(BITS - 1)`. -/
theorem refute_core_contracts_next_power_of_two_overflow_trap :
    execNextPowerOfTwo .i8 129 = .error corePanicTrap :=
  rfl

/-- Guard `core_contracts_next_multiple_of_div_zero_trap`: `next_multiple_of`
fails closed via `corePanicTrap` when `rhs = 0`. -/
theorem refute_core_contracts_next_multiple_of_div_zero_trap :
    execNextMultipleOf .i8 0 0 = .error corePanicTrap :=
  rfl

/-- Guard `core_contracts_next_multiple_of_overflow_trap`: `next_multiple_of`
fails closed via `corePanicTrap` when the rounded result exceeds `2^BITS - 1`.
-/
theorem refute_core_contracts_next_multiple_of_overflow_trap :
    execNextMultipleOf .i8 255 2 = .error corePanicTrap :=
  rfl

/-- Guard `core_contracts_next_power_of_two_unsigned_only`: signed
`numNextPowerOfTwo` calls fail closed as `.unsupported`. -/
theorem refute_core_contracts_next_power_of_two_unsigned_only :
    execCoreContractOp MemoryState.empty (.numNextPowerOfTwo .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, 4⟩)] (.int .i8 false) =
      .error .unsupported :=
  rfl

/-- Guard `core_contracts_next_multiple_of_unsigned_only`: signed
`numNextMultipleOf` calls fail closed as `.unsupported`. -/
theorem refute_core_contracts_next_multiple_of_unsigned_only :
    execCoreContractOp MemoryState.empty (.numNextMultipleOf .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, 4⟩),
       (.int .i8 true, .scalar ⟨.i8, true, 2⟩)] (.int .i8 false) =
      .error .unsupported :=
  rfl

/-- Guard `core_contracts_cmp_min_tie_break`: `Ord::min` returns the first
argument (`self`) when `self` and `other` compare equal. -/
theorem refute_core_contracts_cmp_min_tie_break :
    let lU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 5⟩
    let rU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 261⟩
    execCoreContractOp MemoryState.empty (.cmpMin .i8 false)
      [(.int .i8 false, .scalar lU8), (.int .i8 false, .scalar rU8)]
      (.int .i8 false) =
      .ok (.scalar lU8, MemoryState.empty) :=
  rfl

/-- Guard `core_contracts_cmp_max_tie_break`: `Ord::max` returns the second
argument (`other`) when `self` and `other` compare equal. -/
theorem refute_core_contracts_cmp_max_tie_break :
    let lU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 5⟩
    let rU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 261⟩
    execCoreContractOp MemoryState.empty (.cmpMax .i8 false)
      [(.int .i8 false, .scalar lU8), (.int .i8 false, .scalar rU8)]
      (.int .i8 false) =
      .ok (.scalar rU8, MemoryState.empty) :=
  rfl

/-- Guard `core_contracts_div_ceil_div_zero_trap`: `div_ceil` fails closed via
`corePanicTrap` when `rhs = 0`. -/
theorem refute_core_contracts_div_ceil_div_zero_trap :
    execCoreContractOp MemoryState.empty (.numDivCeil .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 5⟩),
       (.int .i8 false, .scalar ⟨.i8, false, 0⟩)] (.int .i8 false) =
      .error corePanicTrap :=
  rfl

/-- Guard `core_contracts_div_ceil_unsigned_only`: signed `numDivCeil` calls
fail closed as `.unsupported`. -/
theorem refute_core_contracts_div_ceil_unsigned_only :
    execCoreContractOp MemoryState.empty (.numDivCeil .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, 5⟩),
       (.int .i8 true, .scalar ⟨.i8, true, 2⟩)] (.int .i8 false) =
      .error .unsupported :=
  rfl

/-- Guard `core_contracts_checked_shl_oob_none`: `checked_shl` returns `None`
when the shift amount reaches or exceeds `BITS`. -/
theorem refute_core_contracts_checked_shl_oob_none :
    execCoreContractOp MemoryState.empty (.numCheckedShl .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 1⟩),
       (.int .i32 false, .scalar ⟨.i32, false, 8⟩)]
      (.option (.int .i8 false)) =
      .ok (.optionVal none, MemoryState.empty) :=
  rfl

/-- Guards `core_contracts_leading_zeros_bit_test` and
`core_contracts_leading_zeros_width`: dedicated `u32::leading_zeros` and
`u64::leading_zeros` checks across zero, low-bit, and MSB-set inputs. -/
theorem refute_core_contracts_leading_zeros_u32_u64 :
    let u32Ty : MirTy := .int .i32 false
    let u64Ty : MirTy := .int .i64 false
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, 0⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 32⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, 1⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 31⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 0x80000000⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 0⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, 0⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 64⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, 1⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 63⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, BitVec.ofNat 128 0x8000000000000000⟩)]
      u32Ty =
      .ok (.scalar ⟨.i32, false, 0⟩, MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `core_contracts_count_ones_bit_count`: `count_ones` sums set bits
across `u32` and signed `i8` operands. -/
theorem refute_core_contracts_count_ones :
    let u32Ty : MirTy := .int .i32 false
    execCoreContractOp MemoryState.empty (.numCountOnes .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 0x0f0f0f0f⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 16⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCountOnes .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, BitVec.ofNat 128 0xff⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 8⟩, MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guard `core_contracts_trailing_zeros_bit_test`: `trailing_zeros` stops at
the least-significant set bit for `u32` and `u64` and returns `BITS` for `0`. -/
theorem refute_core_contracts_trailing_zeros :
    let u32Ty : MirTy := .int .i32 false
    let u64Ty : MirTy := .int .i64 false
    execCoreContractOp MemoryState.empty (.numTrailingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, 0⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 32⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numTrailingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, 8⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 3⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numTrailingZeros .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, BitVec.ofNat 128 0x100000000⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 32⟩, MemoryState.empty) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `core_contracts_is_multiple_of_zero_rhs`: `0.is_multiple_of(0)` is
`true` while `5.is_multiple_of(0)` is `false`. -/
theorem refute_core_contracts_is_multiple_of_zero_rhs :
    let u64Ty : MirTy := .int .i64 false
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, 0⟩), (u64Ty, .scalar ⟨.i64, false, 0⟩)]
      .bool = .ok (.bool true, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, 5⟩), (u64Ty, .scalar ⟨.i64, false, 0⟩)]
      .bool = .ok (.bool false, MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guard `core_contracts_is_multiple_of_unsigned_only`: signed
`numIsMultipleOf` fails closed as `.unsupported`. -/
theorem refute_core_contracts_is_multiple_of_unsigned_only :
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, 4⟩),
       (.int .i8 true, .scalar ⟨.i8, true, 2⟩)] .bool =
      .error .unsupported :=
  rfl

private noncomputable def mutInit3Mem : MemoryState :=
  { allocations := [{
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 10 none, .init 20 none, .init 30 none],
      live := true
    }], nextAllocId := 2 }

/-- Guard `core_contracts_split_at_mut_bounds_panic`: `split_at_mut` with
`mid > len` returns `.panicked` (which aborts under `--panic abort`). -/
theorem refute_core_contracts_split_at_mut_bounds_panic :
    execSliceSplitAtOutcome mutInit3Mem .mut .mut (.int .i8 false)
      ⟨some 1, 0, .isize⟩ 3 4 = .panicked :=
  rfl

/-- Guard `core_contracts_split_at_mut_no_shared_upgrade`: `split_at_mut`
forbids upgrading a `.shared` input slice reference to `.mut`. -/
theorem refute_core_contracts_split_at_mut_no_shared_upgrade :
    execSliceSplitAtOutcome mutInit3Mem .mut .shared (.int .i8 false)
      ⟨some 1, 0, .isize⟩ 3 1 = .fault .undefined :=
  rfl

/-- Guard `core_contracts_split_at_mut_suffix_offset_disjoint`: `split_at_mut`
advances the suffix pointer by `mid * size` so both returned `&mut` slices have
disjoint spans. -/
theorem refute_core_contracts_split_at_mut_suffix_offset_disjoint :
    let pairTy : MirTy := .tuple [
      .ref .mut (.slice (.int .i8 false)),
      .ref .mut (.slice (.int .i8 false))
    ]
    match execSliceSplitAtOutcome mutInit3Mem .mut .mut (.int .i8 false)
        ⟨some 1, 0, .isize⟩ 3 1 with
    | .ok v _ => spansPairwiseDisjoint (refAccessSpans pairTy v) = true
    | _ => False :=
  rfl

/-- Guard `core_contracts_split_at_mut_suffix_len_union`: `split_at_mut` sets
the suffix slice length to `len - mid` so prefix and suffix partition the input
span without exceeding allocation bounds. -/
theorem refute_core_contracts_split_at_mut_suffix_len_union :
    execSliceSplitAtOutcome mutInit3Mem .mut .mut (.int .i8 false)
      ⟨some 1, 0, .isize⟩ 3 1 =
      .ok (.tuple [
        .slicePtr ⟨some 1, 0, .isize⟩ 1,
        .slicePtr ⟨some 1, 1, .isize⟩ 2
      ]) mutInit3Mem :=
  rfl

/-- Guard `core_contracts_array_subslice_len_u64_bound`:
`execArraySubsliceOutcome` rejects synthetic array lengths `>= 2^64` as
`.unsupported` before entering `execSliceSubsliceOutcome` (which would fault
`.undefined` on a null pointer). -/
theorem refute_core_contracts_array_subslice_len_u64_bound :
    execArraySubsliceOutcome mutInit3Mem .shared .shared .unit (Nat.pow 2 64)
      ⟨none, 0, .isize⟩ 0 0 = .fault .unsupported :=
  rfl

/-- Guard `core_contracts_subslice_oob_panics`: `&s[1..4]` on a 3-element
`&mut [u8]` panics rather than faulting. -/
theorem refute_core_contracts_subslice_oob_panics :
    execSliceSubsliceOutcome mutInit3Mem .mut .mut (.int .i8 false)
      ⟨some 1, 0, .isize⟩ 3 1 4 = .panicked :=
  rfl

/-- Guard `core_contracts_split_at_oob_panics`: `split_at(4)` on a 3-element
`&[u8]` panics (`mid > len`) rather than faulting. -/
theorem refute_core_contracts_split_at_oob_panics :
    (match execSliceSplitAtOutcome mutInit3Mem .shared .shared (.int .i8 false)
        ⟨some 1, 0, .isize⟩ 3 4 with
     | .fault _ => false
     | _ => true) = true :=
  rfl

/-- Guard `core_contracts_option_unwrap_none_panics`: `Option::<u8>::unwrap`
on `None` panics rather than faulting. -/
theorem refute_core_contracts_option_unwrap_none_panics :
    (match execCoreContractOpOutcome MemoryState.empty
        (.optionUnwrap (.int .i8 false))
        [(.option (.int .i8 false), .optionVal none)] (.int .i8 false) with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `core_contracts_mem_replace_readonly_zst`: `execMemReplace` on a
zero-sized `()` pointee in a live `.shared` `.rodata` allocation succeeds
(`lay.size == 0`) rather than faulting on `.shared`. -/
theorem refute_core_contracts_mem_replace_readonly_zst :
    let m : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 0, mutability := .shared,
        bytes := [], live := true
      }]
      nextAllocId := 2
    }
    execMemReplace m .unit ⟨some 1, 0, .isize⟩ .unit = .ok (.unit, m) :=
  rfl


/-- Guard `core_contracts_unit_partial_eq_validates_refs`:
`CoreCallOp.unitPartialEq` validates both `&()` references via `refValidInMem`,
faulting `.undefined` on a null `&()` pointer. -/
theorem refute_core_contracts_unit_partial_eq_validates_refs :
    (match execCoreContractOp nestedU32Mem (.unitPartialEq false)
        [(.ref .shared .unit, .ptr ⟨none, 0, .isize⟩),
         (.ref .shared .unit, .ptr ⟨none, 1, .isize⟩)]
        .bool with
     | .error .undefined => True
     | _ => False) ∧
    (match execCoreContractOp nestedU32Mem (.unitPartialEq false)
        [(.ref .shared .unit, .ptr ⟨none, 1, .isize⟩),
         (.ref .shared .unit, .ptr ⟨none, 1, .isize⟩)]
        .bool with
     | .ok (.bool true, _) => True
     | _ => False) :=
  ⟨trivial, trivial⟩

private noncomputable def u8Ty : MirTy := .int .i8 false

/-- A `u16` value. -/
noncomputable def seU16 (n : Nat) : Val := .scalar ⟨.i16, false, BitVec.ofNat 128 n⟩

/-- A `u32` value. -/
noncomputable def seU32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- `enum E { A(u32), B(u16), C(u32) }` with a direct `u16` tag at 0. -/
noncomputable def seETy : MirTy :=
  .adtEnum ⟨1, 8, 2, .isize, true, [0, 1, 2], 0, .i16, false, 0, 2, .direct⟩
    [.struct_ ⟨11, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨12, 8, 2, [2]⟩ [.int .i16 false],
     .struct_ ⟨13, 8, 2, [4]⟩ [.int .i32 false]]

/-- `Option<E>` as a payload enum: `None` is the niche `3` of `E`'s tag. -/
noncomputable def seOptTy : MirTy :=
  .adtEnum ⟨2, 8, 2, .isize, true, [0, 1], 0, .i16, false, 0, 3,
    .niche 1 0 0 3⟩
    [.struct_ ⟨21, 8, 2, []⟩ [], .struct_ ⟨22, 8, 2, [0]⟩ [seETy]]

/-- The live allocation `aid`, aligned to `2^align`, holding `v : ty`. -/
private noncomputable def dcAlloc (aid : AllocId) (align : Nat) (ty : MirTy)
    (v : Val) : Allocation := {
  allocId := aid
  alignLog2 := align
  mutability := .mut
  bytes :=
    match encodeValV2 profileV2TargetEndian ty v with
    | .ok bs => bs
    | .error _ => []
}

/-- Allocation 1 holds `Some(E::B(4))` and allocation 2 holds `None`. -/
noncomputable def seOptMem : MemoryState := {
  allocations := [
    dcAlloc 1 2 seOptTy (.adtVal 1 (.tuple [.adtVal 1 (.tuple [seU16 4])])),
    dcAlloc 2 2 seOptTy (.adtVal 0 (.tuple []))]
  nextAllocId := 3
}

/-- Guard `core_adt_option_shape`: `Option::is_none` on an `Option` that is a
payload enum reads its variant, and the payload enum must have the shape of
`Option<inner>`. -/
theorem refute_core_adt_option_shape :
    execCoreContractOp seOptMem (.optionIsNone seETy)
        [(.ref .shared seOptTy, .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .ok (.bool false, seOptMem) ∧
    execCoreContractOp seOptMem (.optionIsNone seETy)
        [(.ref .shared seOptTy, .ptr ⟨some 2, 0, .isize⟩)] .bool =
      .ok (.bool true, seOptMem) ∧
    execCoreContractOp seOptMem (.optionIsSome seETy)
        [(.ref .shared seOptTy, .ptr ⟨some 2, 0, .isize⟩)] .bool =
      .ok (.bool false, seOptMem) ∧
    execCoreContractOp seOptMem (.optionIsNone (.int .i32 false))
        [(.ref .shared seOptTy, .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A `u8` value. -/
noncomputable def tryU8 (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- `Result<u8, err>`, `[Ok(u8), Err(err)]`. The contracts below read only
the variant shapes, not the layout. -/
noncomputable def tryResTy (ok err : MirTy) : MirTy :=
  .adtEnum ⟨70, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨71, 2, 0, [1]⟩ [ok], .struct_ ⟨72, 2, 0, [1]⟩ [err]]

/-- `?`'s residual `Result<Infallible, err>`, `Variants::Single { index: 1 }`.
-/
noncomputable def tryResidualTy (err : MirTy) : MirTy :=
  .adtEnum ⟨73, 1, 0, .isize, true, [0, 1], 0, .i8, false, 1, 1, .single⟩
    [.struct_ ⟨74, 0, 0, [0]⟩ [.never], .struct_ ⟨75, 1, 0, [0]⟩ [err]]

/-- `ControlFlow<b, cont>`, `[Continue(cont), Break(b)]`. -/
noncomputable def tryCfTy (cont b : MirTy) : MirTy :=
  .adtEnum ⟨76, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨77, 2, 0, [1]⟩ [cont], .struct_ ⟨78, 2, 0, [1]⟩ [b]]

/-- `Option<inner>` as a payload enum, `[None, Some(inner)]`. -/
noncomputable def tryOptTy (inner : MirTy) : MirTy :=
  .adtEnum ⟨79, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨80, 2, 0, []⟩ [], .struct_ ⟨81, 2, 0, [1]⟩ [inner]]

/-- `?`'s residual `Option<Infallible>`, `Variants::Single { index: 0 }`. -/
noncomputable def tryOptResidualTy : MirTy :=
  .adtEnum ⟨82, 0, 0, .isize, true, [0, 1], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨83, 0, 0, []⟩ [], .struct_ ⟨84, 0, 0, [0]⟩ [.never]]

/-- `u8`, `u16`, and the `ControlFlow` that `Result<u8, u8>::branch` returns.
-/
noncomputable def tryU8Ty : MirTy := .int .i8 false

noncomputable def tryU16Ty : MirTy := .int .i16 false

noncomputable def tryResCfTy : MirTy :=
  tryCfTy tryU8Ty (tryResidualTy tryU8Ty)

/-- Guards `core_try_branch_result_*`, `core_adt_result_shape_{ok,err}`, and
`core_adt_control_flow_{continue,break}`: `Result<u8, u8>::branch` maps
`Ok(4)` to `Continue(4)` and `Err(5)` to `Break(Err(5))`, while another
source `Result` or a destination other than
`ControlFlow<Result<Infallible, u8>, u8>` is unsupported. -/
theorem refute_core_try_branch_result :
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 0 (.tuple [tryU8 4]))]
        tryResCfTy =
      .ok (.adtVal 0 (.tuple [tryU8 4]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        tryResCfTy =
      .ok (.adtVal 1 (.tuple [.adtVal 1 (.tuple [tryU8 5])]),
        MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU16Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        tryResCfTy = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU16Ty, .adtVal 1 (.tuple [tryU8 5]))]
        tryResCfTy = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryCfTy tryU8Ty (tryResidualTy tryU16Ty)) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryCfTy tryU8Ty (tryResTy tryU8Ty tryU8Ty)) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryCfTy tryU16Ty (tryResidualTy tryU8Ty)) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_try_branch_option_*` and `core_adt_option_residual`:
`Option<u8>::branch`, on an `Option` or a payload-enum `Option`, maps
`Some(4)` to `Continue(4)` and `None` to `Break(None)`, while another source
`Option` or a destination other than `ControlFlow<Option<Infallible>, u8>` is
unsupported. -/
theorem refute_core_try_branch_option :
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU8Ty, .optionVal (some (tryU8 4)))]
        (tryCfTy tryU8Ty tryOptResidualTy) =
      .ok (.adtVal 0 (.tuple [tryU8 4]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU8Ty, .optionVal none)]
        (tryCfTy tryU8Ty tryOptResidualTy) =
      .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU16Ty, .optionVal none)]
        (tryCfTy tryU8Ty tryOptResidualTy) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU8Ty, .optionVal none)]
        (tryCfTy tryU8Ty (tryResidualTy tryU8Ty)) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU8Ty, .optionVal none)]
        (tryCfTy tryU8Ty (tryOptTy tryU8Ty)) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(tryOptTy tryU8Ty, .adtVal 1 (.tuple [tryU8 4]))]
        (tryCfTy tryU8Ty tryOptResidualTy) =
      .ok (.adtVal 0 (.tuple [tryU8 4]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(tryOptTy tryU8Ty, .adtVal 0 (.tuple []))]
        (tryCfTy tryU8Ty tryOptResidualTy) =
      .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(tryOptTy tryU16Ty, .adtVal 0 (.tuple []))]
        (tryCfTy tryU8Ty tryOptResidualTy) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(tryOptTy tryU8Ty, .adtVal 0 (.tuple []))]
        (tryCfTy tryU16Ty tryOptResidualTy) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_from_residual_result_*`: `Result<u8, u8>::from_residual`
maps the residual `Err(5)` to `Err(5)` only when the residual's and the
destination's error types are both `u8`, so that `From` is the identity. -/
theorem refute_core_from_residual_result :
    execCoreContractOp MemoryState.empty
        (.fromResidualResult tryU8Ty tryU8Ty)
        [(tryResidualTy tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryResTy tryU8Ty tryU8Ty) =
      .ok (.adtVal 1 (.tuple [tryU8 5]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty
        (.fromResidualResult tryU8Ty tryU8Ty)
        [(tryResidualTy tryU16Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryResTy tryU8Ty tryU8Ty) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty
        (.fromResidualResult tryU8Ty tryU8Ty)
        [(tryResidualTy tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryResTy tryU8Ty tryU16Ty) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `core_from_residual_option_*`: `Option<u8>::from_residual` maps
the residual `None` to `None`, as an `Option` or a payload-enum `Option`,
while another residual or destination is unsupported. -/
theorem refute_core_from_residual_option :
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptResidualTy, .adtVal 0 (.tuple []))] (.option tryU8Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptResidualTy, .adtVal 0 (.tuple []))] (tryOptTy tryU8Ty) =
      .ok (.adtVal 0 (.tuple []), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptTy tryU8Ty, .adtVal 0 (.tuple []))] (.option tryU8Ty) =
      .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptResidualTy, .adtVal 0 (.tuple []))] (.option tryU16Ty) =
      .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptResidualTy, .adtVal 0 (.tuple []))] (tryOptTy tryU16Ty) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Shared `&u8` type and dangling pointer for `?` call-boundary validity
refutations. -/
noncomputable def tryRefU8Ty : MirTy := .ref .shared tryU8Ty

noncomputable def tryDanglingPtr : Val := .ptr ⟨some 9, 0, .isize⟩

/-- A live 1-byte heap allocation for aliasing `Box<u8>` pair refutations. -/
noncomputable def tryBoxPairTy : MirTy := .tuple [.box tryU8Ty, .box tryU8Ty]

noncomputable def tryAliasedBoxPair : Val :=
  .tuple [.boxPtr ⟨some 1, 0, .isize⟩ none, .boxPtr ⟨some 1, 0, .isize⟩ none]

noncomputable def tryOneByteMem : MemoryState :=
  { nextAllocId := 2
    allocations := [{ allocId := 1, alignLog2 := 0, mutability := .mut,
                      bytes := [.init 7 none], live := true }] }

/-- Guards `core_try_payload_refs_valid`, `core_try_payload_spans_disjoint`,
`core_try_branch_result_{ok,err}_valid`, `core_try_branch_option{,_adt}_valid`,
and `core_from_residual_result_valid`: by-value payloads crossing a `?`
`Try::branch` or `FromResidual::from_residual` call boundary reject dangling
references and aliasing owned handles with `.error .undefined`. -/
theorem refute_core_try_payload_valid :
    execCoreContractOp MemoryState.empty (.tryBranchResult tryRefU8Ty tryU8Ty)
        [(tryResTy tryRefU8Ty tryU8Ty, .adtVal 0 (.tuple [tryDanglingPtr]))]
        (tryCfTy tryRefU8Ty (tryResidualTy tryU8Ty)) = .error .undefined ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryRefU8Ty)
        [(tryResTy tryU8Ty tryRefU8Ty, .adtVal 1 (.tuple [tryDanglingPtr]))]
        (tryCfTy tryU8Ty (tryResidualTy tryRefU8Ty)) = .error .undefined ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryRefU8Ty)
        [(.option tryRefU8Ty, .optionVal (some tryDanglingPtr))]
        (tryCfTy tryRefU8Ty tryOptResidualTy) = .error .undefined ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryRefU8Ty)
        [(tryOptTy tryRefU8Ty, .adtVal 1 (.tuple [tryDanglingPtr]))]
        (tryCfTy tryRefU8Ty tryOptResidualTy) = .error .undefined ∧
    execCoreContractOp MemoryState.empty (.fromResidualResult tryU8Ty tryRefU8Ty)
        [(tryResidualTy tryRefU8Ty, .adtVal 1 (.tuple [tryDanglingPtr]))]
        (tryResTy tryU8Ty tryRefU8Ty) = .error .undefined ∧
    execCoreContractOp tryOneByteMem (.tryBranchResult tryBoxPairTy tryU8Ty)
        [(tryResTy tryBoxPairTy tryU8Ty, .adtVal 0 (.tuple [tryAliasedBoxPair]))]
        (tryCfTy tryBoxPairTy (tryResidualTy tryU8Ty)) = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `core_scalar_clone_prim_only`: `CoreCallOp.scalarClone` fails closed
with `.error .unsupported` on non-primitive types such as `.unit` even when
backed by a valid shared reference. -/
theorem refute_core_scalar_clone_prim_only :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1
          alignLog2 := 0
          mutability := .shared
          bytes := [.init 0]
          live := true }]
      , nextAllocId := 2 }
    execCoreContractOp m (.scalarClone .unit)
      [(.ref .shared .unit, .ptr ⟨some 1, 0, .isize⟩)] .unit =
      .error .unsupported :=
  rfl

/-- Guard `core_scalar_clone_ty_match`: `CoreCallOp.scalarClone` fails closed
with `.error .unsupported` when the receiver pointee or destination type
disagrees with the operation's primitive type. -/
theorem refute_core_scalar_clone_ty_match :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1
          alignLog2 := 1
          mutability := .shared
          bytes := [.init 1, .init 0]
          live := true }]
      , nextAllocId := 2 }
    execCoreContractOp m (.scalarClone (.int .i8 false))
      [(.ref .shared (.int .i16 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.int .i8 false) = .error .unsupported ∧
    execCoreContractOp m (.scalarClone (.int .i8 false))
      [(.ref .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.int .i16 false) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `core_scalar_clone_invalid_bytes`: `CoreCallOp.scalarClone` faults
with `.error .undefined` when `loadIndirectV2` returns `.ok none` on
uninitialized bytes. -/
theorem refute_core_scalar_clone_invalid_bytes :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1
          alignLog2 := 0
          mutability := .shared
          bytes := [.uninit]
          live := true }]
      , nextAllocId := 2 }
    execCoreContractOp m (.scalarClone .bool)
      [(.ref .shared .bool, .ptr ⟨some 1, 0, .isize⟩)]
      .bool = .error .undefined :=
  rfl

/-- The owned `Vec<u8>` type. -/
noncomputable def mrVecTy : MirTy := .vec u8Ty

/-- Allocation 1 holds a `Box<u8>` handle whose buffer, allocation 99, does
not exist; allocation 2 is a valid `u8` buffer. -/
noncomputable def mrDanglingBoxMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes :=
        match encodeValV2 profileV2TargetEndian (.box u8Ty)
            (.boxPtr ⟨some 99, 0, .isize⟩ none) with
        | .ok bs => bs
        | .error _ => [] },
    { allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [.init 7 none] }]
  nextAllocId := 3
}

/-- Guard `core_mem_replace_old_valid`: `mem::replace` validates `*dest`
before overwriting it, so replacing a `Box<u8>` whose buffer dangles is
`.undefined` instead of returning the dangling handle as the old value. -/
theorem refute_core_mem_replace_old_valid :
    execMemReplace mrDanglingBoxMem (.box u8Ty) ⟨some 1, 0, .isize⟩
        (.boxPtr ⟨some 2, 0, .isize⟩ none) = .error .undefined :=
  rfl

/-- Guard `core_mem_replace_ty`: `mem::replace` of a reference type is
`.unsupported` before its source is validated, so a dangling `&u8` source
does not turn the refusal into `.undefined`. -/
theorem refute_core_mem_replace_ty :
    execMemReplace MemoryState.empty (.ref .shared u8Ty) ⟨some 9, 0, .isize⟩
        (.ptr ⟨some 9, 0, .isize⟩) = .error .unsupported :=
  rfl

/-- Owned pair `(Box<u8>, Box<u8>)` layout used by
`refute_core_mem_replace_spans_disjoint`. -/
noncomputable def mrPairBoxTy : MirTy :=
  .struct_ ⟨9, 16, 3, [0, 8]⟩ [.box u8Ty, .box u8Ty]

/-- Recursive node `{ tag: u64, next: Option<Box<Self>> }` (id `7`) used to
detect `*dest` vs `src` buffer overlap in `mem::replace`. -/
noncomputable def mrRecNodeDefn : MirTy :=
  .struct_ ⟨7, 16, 3, [0, 8]⟩ [.int .i64 false, .option (.box (.recSelf 7))]

/-- Closed recursive type of `mrRecNodeDefn`. -/
noncomputable def mrRecNodeTy : MirTy := .recAdt 7 mrRecNodeDefn

/-- Allocation 1 holds a valid `(Box<u8>, Box<u8>)` owning buffers 3 and 4;
allocations 2, 3, and 4 are live mutable `u8` buffers. -/
noncomputable def mrPairDisjointMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes :=
        match encodeValV2 profileV2TargetEndian mrPairBoxTy
            (.tuple [.boxPtr ⟨some 3, 0, .isize⟩ none,
              .boxPtr ⟨some 4, 0, .isize⟩ none]) with
        | .ok bs => bs
        | .error _ => [] },
    { allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [.init 7 none] },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [.init 8 none] },
    { allocId := 4, alignLog2 := 0, mutability := .mut,
      bytes := [.init 9 none] }]
  nextAllocId := 5
}

/-- Allocation 1 holds a leaf `mrRecNodeTy` (`next = None`). -/
noncomputable def mrRecNodeLeafMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes :=
        match encodeValV2 profileV2TargetEndian mrRecNodeDefn
            (.tuple [.scalar ⟨.i64, false, 1⟩, .optionVal none]) with
        | .ok bs => bs
        | .error _ => [] }]
  nextAllocId := 2
}

/-- Allocation 1 holds `Box<u8>` pointing to live buffer 2; allocation 3 is an
independent live `u8` buffer. -/
noncomputable def mrBoxValidMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes :=
        match encodeValV2 profileV2TargetEndian (.box u8Ty)
            (.boxPtr ⟨some 2, 0, .isize⟩ none) with
        | .ok bs => bs
        | .error _ => [] },
    { allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [.init 7 none] },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [.init 8 none] }]
  nextAllocId := 4
}

/-- Guard `core_mem_replace_spans_disjoint`: `mem::replace` faults
`.undefined` when (1) `src` has cross-field heap aliasing, (2) `*dest`
overlaps a heap buffer owned by `src` (which would form a cycle), or (3) the
old value in `*dest` shares a heap buffer with `src`; disjoint `Box<u8>`
replacement still succeeds. -/
theorem refute_core_mem_replace_spans_disjoint :
    execMemReplace mrPairDisjointMem mrPairBoxTy ⟨some 1, 0, .isize⟩
        (.tuple [.boxPtr ⟨some 2, 0, .isize⟩ none,
          .boxPtr ⟨some 2, 0, .isize⟩ none]) = .error .undefined ∧
    execMemReplace mrRecNodeLeafMem mrRecNodeTy ⟨some 1, 0, .isize⟩
        (.tuple [.scalar ⟨.i64, false, 2⟩,
          .optionVal (some (.boxPtr ⟨some 1, 0, .isize⟩ none))]) =
      .error .undefined ∧
    execMemReplace mrBoxValidMem (.box u8Ty) ⟨some 1, 0, .isize⟩
        (.boxPtr ⟨some 2, 0, .isize⟩ none) = .error .undefined ∧
    (execMemReplace mrBoxValidMem (.box u8Ty) ⟨some 1, 0, .isize⟩
        (.boxPtr ⟨some 3, 0, .isize⟩ none)).isOk = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `core_nonzero_get_checks_val`: `nonZeroGet` faults `.undefined` when
its `MirTy.nonZero` argument holds an invalid zero scalar. -/
theorem refute_core_nonzero_get_checks_val :
    execCoreContractOpInfallible MemoryState.empty (.nonZeroGet .i32 false)
        [(.nonZero .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)]
        (.int .i32 false) =
      .error .undefined :=
  rfl

/-- Guard `core_nonzero_new_unchecked_rejects_zero`: `nonZeroNewUnchecked`
faults `.undefined` on zero integer input. -/
theorem refute_core_nonzero_new_unchecked_rejects_zero :
    execCoreContractOpInfallible MemoryState.empty
        (.nonZeroNewUnchecked .i32 false)
        [(.int .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)]
        (.nonZero .i32 false) =
      .error .undefined :=
  rfl

/-- Guards `core_contract_ptr_copy_nonoverlapping_overlap`,
`core_contract_ptr_write_unaligned_mut_dst`,
`core_contract_ptr_copy_nonoverlapping_mut_dst`, and
`core_contract_ptr_copy_from_nonoverlapping_mut_dst`: overlapping same-alloc
copies fault `.undefined`, and write/copy ops reject `.shared` destinations. -/
theorem refute_core_contract_raw_ptr_guards :
    let u8Ty : MirTy := .int .i8 false
    let usizeTy : MirTy := .int .isize false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4], live := true } ],
        nextAllocId := 2 }
    let p0 : PtrVal := ⟨some 1, 0, .isize⟩
    let p1 : PtrVal := ⟨some 1, 1, .isize⟩
    let vByte : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 9⟩
    let vCount1 : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩
    execPtrCopyNonoverlapping mem u8Ty p0 p1 2 = .error .undefined ∧
    execCoreContractOpInfallible mem (.ptrWriteUnaligned u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p0), (u8Ty, vByte)] .unit =
      .error .unsupported ∧
    execCoreContractOpInfallible mem (.ptrCopyNonoverlapping .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p0), (.rawPtr .shared u8Ty, .ptr p1),
       (usizeTy, vCount1)] .unit = .error .unsupported ∧
    execCoreContractOpInfallible mem (.ptrCopyFromNonoverlapping u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p1), (.rawPtr .shared u8Ty, .ptr p0),
       (usizeTy, vCount1)] .unit = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `core_contract_ptr_copy_nonoverlapping_prov_refused`:
`execPtrCopyNonoverlapping` fails closed with `.error .unsupported` whenever
any copied source byte carries pointer provenance. -/
theorem refute_core_contract_ptr_copy_nonoverlapping_prov_refused :
    let u8Ty : MirTy := .int .i8 false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 7 (some 99), .uninit], live := true } ],
        nextAllocId := 2 }
    execPtrCopyNonoverlapping mem u8Ty ⟨some 1, 0, .isize⟩
      ⟨some 1, 1, .isize⟩ 1 = .error .unsupported :=
  rfl

/-- Guards `core_contracts_num_rotate_left_mod_and_wrap` and
`core_contracts_num_rotate_right_mod_and_wrap`: `rotate_left` wraps shifted-out
high bits into the low bits and `rotate_right` wraps shifted-out low bits into
the high bits, with shift counts reduced modulo `bitWidth`. -/
theorem refute_core_contracts_num_rotate :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let i16Ty : MirTy := .int .i16 true
    execCoreContractOp MemoryState.empty (.numRotateLeft .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0x81⟩),
       (u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 0x03⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numRotateRight .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0x81⟩),
       (u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 0xc0⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numRotateRight .i16 true)
      [(i16Ty, .scalar ⟨.i16, true, BitVec.ofNat 128 0x8001⟩),
       (u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 1⟩)] i16Ty =
      .ok (.scalar ⟨.i16, true, BitVec.ofNat 128 0xc000⟩, MemoryState.empty) :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `core_contracts_num_saturating_sub_clamps` and
`core_contracts_num_saturating_mul_clamps`: saturating subtraction and
multiplication clamp to `[min, max]` across signed/unsigned widths including
`i128::MIN * -1`. -/
theorem refute_core_contracts_num_saturating_sub_mul :
    let u8Ty : MirTy := .int .i8 false
    let i8Ty : MirTy := .int .i8 true
    let i128Ty : MirTy := .int .i128 true
    let i128Min : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105728⟩
    let i128Max : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105727⟩
    let i128NegOne : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    execCoreContractOp MemoryState.empty (.numSaturatingSub .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩),
       (u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingSub .i8 true)
      [(i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 0x80⟩),
       (i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 1⟩)] i8Ty =
      .ok (.scalar ⟨.i8, true, BitVec.ofNat 128 0x80⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingMul .i8 true)
      [(i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 0x80⟩),
       (i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 0xff⟩)] i8Ty =
      .ok (.scalar ⟨.i8, true, BitVec.ofNat 128 0x7f⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingMul .i128 true)
      [(i128Ty, .scalar i128Min), (i128Ty, .scalar i128NegOne)] i128Ty =
      .ok (.scalar i128Max, MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `core_contracts_num_count_zeros_complement`,
`core_contracts_num_swap_bytes_reverses`,
`core_contracts_num_reverse_bits_reverses`, and endian conversion guards:
`count_zeros` counts zero bits (`w.bitWidth - countOnesFrom`), `swap_bytes`
reverses bytes, `reverse_bits` reverses bits, `{to,from}_le` is identity on
little-endian, and `{to,from}_be` byte-swaps on little-endian. -/
theorem refute_core_contracts_num_endian_bits :
    let u8Ty : MirTy := .int .i8 false
    let i8Ty : MirTy := .int .i8 true
    let u16Ty : MirTy := .int .i16 false
    let i16Ty : MirTy := .int .i16 true
    let u32Ty : MirTy := .int .i32 false
    execCoreContractOp MemoryState.empty (.numCountZeros .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 8⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSwapBytes .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x3412⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSwapBytes .i16 true)
      [(i16Ty, .scalar ⟨.i16, true, BitVec.ofNat 128 0xfffe⟩)] i16Ty =
      .ok (.scalar ⟨.i16, true, BitVec.ofNat 128 0xfeff⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numReverseBits .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0xb1⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 0x8d⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numReverseBits .i8 true)
      [(i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 0x01⟩)] i8Ty =
      .ok (.scalar ⟨.i8, true, BitVec.ofNat 128 0x80⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numToLe .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numFromLe .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numToBe .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x3412⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numFromBe .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x3412⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩, MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `core_mem_swap_endpoints_valid`: `mem::swap` validates both `&mut T`
endpoints (including owned heap buffers) before swapping, so swapping a
`Box<u8>` whose buffer dangles faults `.undefined`, while swapping a reference
type remains `.unsupported`. -/
theorem refute_core_mem_swap_endpoints_valid :
    let liveBoxBytes : List AllocByte :=
      match encodeValV2 profileV2TargetEndian (.box u8Ty)
          (.boxPtr ⟨some 3, 0, .isize⟩ none) with
      | .ok bs => bs
      | .error _ => []
    let deadBoxBytes : List AllocByte :=
      match encodeValV2 profileV2TargetEndian (.box u8Ty)
          (.boxPtr ⟨some 4, 0, .isize⟩ none) with
      | .ok bs => bs
      | .error _ => []
    let danglingSwapMem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := liveBoxBytes, live := true },
            { allocId := 2, alignLog2 := 3, mutability := .mut,
              bytes := deadBoxBytes, live := true },
            { allocId := 3, alignLog2 := 0, mutability := .mut,
              bytes := [.init 7 none], live := true },
            { allocId := 4, alignLog2 := 0, mutability := .mut,
              bytes := [.init 8 none], live := false } ],
        nextAllocId := 5 }
    execMemSwap danglingSwapMem (.box u8Ty)
        ⟨some 1, 0, .isize⟩ ⟨some 2, 0, .isize⟩ = .error .undefined ∧
    execMemSwap MemoryState.empty (.ref .shared u8Ty)
        ⟨some 9, 0, .isize⟩ ⟨some 10, 0, .isize⟩ = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `core_mem_swap_ty_match`: `CoreCallOp.memSwap` refuses mismatched
operand pointee types or non-unit destinations with `.error .unsupported`. -/
theorem refute_core_mem_swap_ty_match :
    let u8PairMem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 10 none], live := true },
            { allocId := 2, alignLog2 := 0, mutability := .mut,
              bytes := [.init 20 none], live := true } ],
        nextAllocId := 3 }
    execCoreContractOpInfallible u8PairMem (.memSwap u8Ty)
        [(.ref .mut u8Ty, .ptr ⟨some 1, 0, .isize⟩),
         (.ref .mut u8Ty, .ptr ⟨some 2, 0, .isize⟩)] .bool =
      .error .unsupported :=
  rfl

/-- Guard `core_mem_swap_spans_disjoint`: `mem::swap` faults `.undefined` on
same-location non-zero `&mut u8` swaps and on distinct `&mut Box<u8>` slots
sharing the same heap buffer, while disjoint `&mut u8` swaps succeed and
exchange the stored bytes. -/
theorem refute_core_mem_swap_spans_disjoint :
    let u8PairMem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 10 none], live := true },
            { allocId := 2, alignLog2 := 0, mutability := .mut,
              bytes := [.init 20 none], live := true } ],
        nextAllocId := 3 }
    let sharedBoxBytes : List AllocByte :=
      match encodeValV2 profileV2TargetEndian (.box u8Ty)
          (.boxPtr ⟨some 3, 0, .isize⟩ none) with
      | .ok bs => bs
      | .error _ => []
    let aliasBoxMem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := sharedBoxBytes, live := true },
            { allocId := 2, alignLog2 := 3, mutability := .mut,
              bytes := sharedBoxBytes, live := true },
            { allocId := 3, alignLog2 := 0, mutability := .mut,
              bytes := [.init 7 none], live := true } ],
        nextAllocId := 4 }
    execMemSwap u8PairMem u8Ty ⟨some 1, 0, .isize⟩ ⟨some 1, 0, .isize⟩ =
      .error .undefined ∧
    execMemSwap aliasBoxMem (.box u8Ty) ⟨some 1, 0, .isize⟩ ⟨some 2, 0, .isize⟩ =
      .error .undefined ∧
    (match execMemSwap u8PairMem u8Ty ⟨some 1, 0, .isize⟩ ⟨some 2, 0, .isize⟩ with
     | .ok (.unit, m') =>
       match loadIndirectV2 m' u8Ty ⟨1, 0⟩, loadIndirectV2 m' u8Ty ⟨2, 0⟩ with
       | .ok (some (.scalar s1)), .ok (some (.scalar s2)) =>
         Nat.beq s1.bits.toNat 20 && Nat.beq s2.bits.toNat 10
       | _, _ => false
     | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `core_contracts_cmp_clamp_inverted_bounds_panics`,
`core_contracts_cmp_clamp_low_bound`, and
`core_contracts_cmp_clamp_high_bound`: `CoreCallOp.cmpClamp` returns
`.panicked` when `min > max`, clamps below `min` to `min`, and clamps above
`max` to `max`. -/
theorem refute_core_contracts_cmp_clamp :
    let i8Ty : MirTy := .int .i8 true
    let sNeg5 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 251⟩
    let sNeg2 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 254⟩
    let sPos1 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 1⟩
    let sPos4 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 4⟩
    (match execCoreContractOpOutcome MemoryState.empty (.cmpClamp .i8 true)
        [(i8Ty, .scalar sPos1), (i8Ty, .scalar sPos4), (i8Ty, .scalar sNeg2)]
        i8Ty with
     | .panicked => True
     | _ => False) ∧
    (match execCoreContractOpOutcome MemoryState.empty (.cmpClamp .i8 true)
        [(i8Ty, .scalar sNeg5), (i8Ty, .scalar sNeg2), (i8Ty, .scalar sPos1)]
        i8Ty with
     | .ok (.scalar sv) _ => Nat.beq sv.bits.toNat 254 = true
     | _ => False) ∧
    (match execCoreContractOpOutcome MemoryState.empty (.cmpClamp .i8 true)
        [(i8Ty, .scalar sPos4), (i8Ty, .scalar sNeg2), (i8Ty, .scalar sPos1)]
        i8Ty with
     | .ok (.scalar sv) _ => Nat.beq sv.bits.toNat 1 = true
     | _ => False) :=
  ⟨trivial, rfl, rfl⟩

/-- Guards `core_contract_ptr_write_mut_dst`, `core_contract_ptr_write_aligned`,
`core_contract_ptr_copy_prov_refused`, `core_contract_ptr_swap_mut_ptrs`, and
`core_contract_ptr_swap_prov_refused`: `ptrWrite` requires `*mut T` and pointee
alignment, `ptrSwap` requires mutable raw pointers, and both `execPtrCopy` and
`execPtrSwap` fail closed with `.unsupported` on provenance-bearing bytes. -/
theorem refute_core_contract_ptr_write_copy_swap_guards :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let mem8 : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4,
                        .init 5, .init 6, .init 7, .init 8], live := true } ],
        nextAllocId := 2 }
    let memProv : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 7 (some 99), .init 8], live := true } ],
        nextAllocId := 2 }
    let p0 : PtrVal := ⟨some 1, 0, .isize⟩
    let p1 : PtrVal := ⟨some 1, 1, .isize⟩
    let vByte : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 9⟩
    let vU32 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 0x12345678⟩
    execCoreContractOpInfallible mem8 (.ptrWrite u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p0), (u8Ty, vByte)] .unit =
      .error .unsupported ∧
    execCoreContractOpInfallible mem8 (.ptrWrite u32Ty)
      [(.rawPtr .mut u32Ty, .ptr p1), (u32Ty, vU32)] .unit =
      .error .undefined ∧
    execPtrCopy memProv u8Ty p0 p1 1 = .error .unsupported ∧
    execCoreContractOpInfallible mem8 (.ptrSwap u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p0), (.rawPtr .mut u8Ty, .ptr p1)] .unit =
      .error .unsupported ∧
    execPtrSwap memProv u8Ty p0 p1 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Positive canary: `write_bytes::<c_void>(p, 0, 3)` on the one-byte opaque
`c_void` model (a fieldless `u8`-tagged enum with discriminants `[0, 1]`)
writes exactly 3 bytes, as native code and Miri do (`zlib-rs`'s
`allocate.rs` zeroes allocations this way). Lowering `c_void` to a
zero-sized type would make this a no-op. -/
theorem canary_core_contract_ptr_write_bytes_c_void :
    let u8Ty : MirTy := .int .i8 false
    let cVoid : MirTy := .enum ⟨7, .i8, false, .scalar .i8 false, [0, 1]⟩
    let mem3 : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4], live := true } ],
        nextAllocId := 2 }
    execCoreContractOpInfallible mem3 (.ptrWriteBytes cVoid)
        [(.rawPtr .mut cVoid, .ptr ⟨some 1, 0, .isize⟩),
         (u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 3⟩)] .unit =
      .ok (.unit,
        { allocations :=
            [ { allocId := 1, alignLog2 := 0, mutability := .mut,
                bytes := [.init 0, .init 0, .init 0, .init 4], live := true } ],
          nextAllocId := 2 }) :=
  rfl

/-- Guards `core_contract_ptr_write_bytes_zero_count_align`,
`core_contract_ptr_write_bytes_no_prov`, and
`core_contract_ptr_write_bytes_size_cap`: `ptrWriteBytes` faults `.undefined`
on a misaligned pointer even when `count = 0` (the documented `write_bytes`
precondition), on a non-zero write through a provenance-free pointer, and on a
byte count of `isize::MAX + 1` or more, and fills `count * size_of::<T>()`
bytes otherwise. -/
theorem refute_core_contract_ptr_write_bytes_guards :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let mem8 : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4,
                        .init 5, .init 6, .init 7, .init 8], live := true } ],
        nextAllocId := 2 }
    let val : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 0xab⟩
    let count (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
    execCoreContractOpInfallible mem8 (.ptrWriteBytes u32Ty)
      [(.rawPtr .mut u32Ty, .ptr ⟨none, 1, .isize⟩), (u8Ty, val),
       (.int .isize false, count 0)] .unit =
      .error .undefined ∧
    execCoreContractOpInfallible mem8 (.ptrWriteBytes u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨none, 4, .isize⟩), (u8Ty, val),
       (.int .isize false, count 1)] .unit =
      .error .undefined ∧
    execCoreContractOpInfallible mem8 (.ptrWriteBytes u32Ty)
      [(.rawPtr .mut u32Ty, .ptr ⟨some 1, 0, .isize⟩), (u8Ty, val),
       (.int .isize false, count (Nat.pow 2 62))] .unit =
      .error .undefined ∧
    execCoreContractOpInfallible mem8 (.ptrWriteBytes u8Ty)
        [(.rawPtr .mut u8Ty, .ptr ⟨some 1, 1, .isize⟩), (u8Ty, val),
         (.int .isize false, count 2)] .unit =
      .ok (.unit,
        { allocations :=
            [ { allocId := 1, alignLog2 := 2, mutability := .mut,
                bytes := [.init 1, .init 0xab, .init 0xab, .init 4,
                          .init 5, .init 6, .init 7, .init 8], live := true } ],
          nextAllocId := 2 }) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `core_contract_slice_index_range_to_end`: `Index<RangeTo<usize>>`
returns the prefix `[0, end)` of the slice and panics when `end > len`. -/
theorem refute_core_contract_slice_index_range_to :
    let u8Ty : MirTy := .int .i8 false
    let p : PtrVal := ⟨some 1, 0, .isize⟩
    let call (endOff : UInt64) : CoreCallOutcome :=
      execCoreContractOpOutcome sharedInit2Mem (.sliceIndexRangeTo .shared u8Ty)
        [(.ref .shared (.slice u8Ty), .slicePtr p 2),
         (.rangeTo (.int .isize false), .rangeTo endOff)]
        (.ref .shared (.slice u8Ty))
    call 1 = .ok (.slicePtr p 1) sharedInit2Mem ∧
    call 3 = .panicked :=
  ⟨rfl, rfl⟩

/-- Guards `core_contract_slice_copy_from_slice_len` and
`core_contract_slice_copy_within_dest`: `copy_from_slice` panics when the two
lengths differ and otherwise copies `src` into `self`; `copy_within(0..2, dest)`
panics when `dest > len - 2` and otherwise copies the (overlapping) range. -/
theorem refute_core_contract_slice_copy_guards :
    let u8Ty : MirTy := .int .i8 false
    let mem (b0 b1 b2 b3 : UInt8) : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init b0 none, .init b1 none, .init b2 none, .init b3 none],
              live := true } ],
        nextAllocId := 2 }
    let cfs (srcLen : UInt64) : CoreCallOutcome :=
      execCoreContractOpOutcome (mem 1 2 3 4) (.sliceCopyFromSlice u8Ty)
        [(.ref .mut (.slice u8Ty), .slicePtr ⟨some 1, 0, .isize⟩ 2),
         (.ref .shared (.slice u8Ty), .slicePtr ⟨some 1, 2, .isize⟩ srcLen)] .unit
    let cw (dest : Nat) : CoreCallOutcome :=
      execCoreContractOpOutcome (mem 1 2 3 4) (.sliceCopyWithin u8Ty)
        [(.ref .mut (.slice u8Ty), .slicePtr ⟨some 1, 0, .isize⟩ 4),
         (.range (.int .isize false), .range 0 2),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 dest⟩)] .unit
    cfs 1 = .panicked ∧
    cfs 2 = .ok .unit (mem 3 4 3 4) ∧
    cw 3 = .panicked ∧
    cw 1 = .ok .unit (mem 1 1 2 4) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `core_contract_mem_take_int_default`: `mem::take` on a `&mut u8`
returns the old value and leaves `u8::default() = 0` behind. -/
theorem refute_core_contract_mem_take_default :
    let u8Ty : MirTy := .int .i8 false
    let mem (b : UInt8) : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init b none], live := true } ],
        nextAllocId := 2 }
    execCoreContractOpInfallible (mem 7) (.memTake u8Ty)
        [(.ref .mut u8Ty, .ptr ⟨some 1, 0, .isize⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩, mem 0) :=
  rfl

/-- `Result<(), core::fmt::Error>` payload enum type for `fmtWriteStr`
refutations. -/
noncomputable def fmtResTy : MirTy :=
  .adtEnum ⟨77, 1, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨78, 1, 0, [0]⟩ [.unit],
     .struct_ ⟨79, 1, 0, [0]⟩ [.struct_ ⟨80, 0, 0, []⟩ []]]

/-- Guards `core_fmt_write_str_dst_ty`, `core_fmt_write_str_fmt_ref_valid`,
`core_fmt_write_str_str_utf8`, and `core_fmt_write_str_choice_bounds`:
`validateFmtWriteStrArgs` and `execFmtWriteStrOutcome` validate the destination
type, `&mut Formatter` liveness/mutability, UTF-8 `&str` bytes, and demonic
choice bounds `c ∈ {0, 1, 2}`. -/
theorem refute_core_fmt_write_str_guards :
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := [.init 0 none], live := true },
            { allocId := 2, alignLog2 := 0, mutability := .shared,
              bytes := [.init 65 none], live := true },
            { allocId := 3, alignLog2 := 0, mutability := .shared,
              bytes := [.init 255 none], live := true } ],
        nextAllocId := 4 }
    let okArgs : List (MirTy × Val) :=
      [ (.ref .mut .fmtFormatter, .ptr ⟨some 1, 0, .isize⟩),
        (.ref .shared .str, .slicePtr ⟨some 2, 0, .isize⟩ 1) ]
    let danglingFmtArgs : List (MirTy × Val) :=
      [ (.ref .mut .fmtFormatter, .ptr ⟨none, 0, .isize⟩),
        (.ref .shared .str, .slicePtr ⟨some 2, 0, .isize⟩ 1) ]
    let badUtf8Args : List (MirTy × Val) :=
      [ (.ref .mut .fmtFormatter, .ptr ⟨some 1, 0, .isize⟩),
        (.ref .shared .str, .slicePtr ⟨some 3, 0, .isize⟩ 1) ]
    validateFmtWriteStrArgs mem okArgs .unit = .error .unsupported ∧
    validateFmtWriteStrArgs mem danglingFmtArgs fmtResTy = .error .undefined ∧
    validateFmtWriteStrArgs mem badUtf8Args fmtResTy = .error .unsupported ∧
    execFmtWriteStrOutcome mem okArgs fmtResTy 3 = .fault .unsupported ∧
    execFmtWriteStrOutcome mem okArgs fmtResTy 0 =
      .ok (.adtVal 0 (.tuple [.unit])) mem ∧
    execFmtWriteStrOutcome mem okArgs fmtResTy 1 =
      .ok (.adtVal 1 (.tuple [.tuple []])) mem ∧
    execFmtWriteStrOutcome mem okArgs fmtResTy 2 = .panicked :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GuardMutation
