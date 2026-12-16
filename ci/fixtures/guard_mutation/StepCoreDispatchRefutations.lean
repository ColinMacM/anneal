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
import StepCoreDispatchSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.Step.CoreDispatchV2`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Read-only 2-byte allocation with id `1` holding initialized bytes, for
the `get_unchecked` input-mutability refutations. -/
noncomputable def sharedInit2Mem : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 0
      mutability := .shared
      bytes := [.init 0 none, .init 0 none]
      live := true
    }], nextAllocId := 2 }

/-- Guard `step_v2_get_unchecked_range_to_in_mut`: `get_unchecked(..1)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though the result is `&[u8]`, because the input is validated at its own
mutability. -/
theorem refute_step_v2_get_unchecked_range_to_in_mut :
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRangeTo
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.rangeTo (.int .isize false), .rangeTo 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_get_unchecked_range_from_in_mut`: `get_unchecked(1..)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though the result is `&[u8]`. -/
theorem refute_step_v2_get_unchecked_range_from_in_mut :
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRangeFrom
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.rangeFrom (.int .isize false), .rangeFrom 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_get_unchecked_range_in_mut`: `get_unchecked(0..1)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though the result is `&[u8]`. -/
theorem refute_step_v2_get_unchecked_range_in_mut :
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRange
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.range (.int .isize false), .range 0 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  trivial



/-- Guard `step_v2_get_unchecked_range_from_elem_stride`: `get_unchecked(1..)`
on `&[u16]` advances the slice pointer by `w.byteSize = 2` bytes per element. -/
theorem refute_step_v2_get_unchecked_range_from_elem_stride :
    execCoreCallOp sharedInitU16x2Mem .sliceGetUncheckedRangeFrom
      [(.ref .shared (.slice (.int .i16 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.rangeFrom (.int .isize false), .rangeFrom 1)]
      (.ref .shared (.slice (.int .i16 false))) =
      .ok (.slicePtr ⟨some 1, 2, .isize⟩ 1) :=
  rfl

/-- Guard `step_v2_get_unchecked_range_elem_stride`: `get_unchecked(1..2)`
on `&[u16]` advances the slice pointer by `w.byteSize = 2` bytes per element. -/
theorem refute_step_v2_get_unchecked_range_elem_stride :
    execCoreCallOp sharedInitU16x2Mem .sliceGetUncheckedRange
      [(.ref .shared (.slice (.int .i16 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.range (.int .isize false), .range 1 2)]
      (.ref .shared (.slice (.int .i16 false))) =
      .ok (.slicePtr ⟨some 1, 2, .isize⟩ 1) :=
  rfl

/-- Guard `step_v2_mem_size_of_unsupported_local_ty`: `core::mem::size_of`
rejects `[&u8; 2]` (not `isSupportedV2LocalTy`) as `.unsupported` even though
`layoutOfArrayV2` has pointer layout support. -/
theorem refute_step_v2_mem_size_of_unsupported_local_ty :
    execCoreCallOp MemoryState.empty
      (.memSizeOf (.array (.ref .shared (.int .i8 false)) 2)) []
      (.int .isize false) = .error .unsupported :=
  rfl

/-- Guard `step_v2_mem_size_of_isize_max`: `core::mem::size_of` on
`[u8; 2^63]` (whose `layoutOfTyV2` size is `isize::MAX + 1`) fails closed with
`.unsupported` instead of truncating to an `isize`-wide `usize`, while
`[u8; 4]` still reports `4`. -/
theorem refute_step_v2_mem_size_of_isize_max :
    execCoreCallOp MemoryState.empty
      (.memSizeOf (.array (.int .i8 false) (Nat.pow 2 63))) []
      (.int .isize false) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty
      (.memSizeOf (.array (.int .i8 false) 4)) []
      (.int .isize false) = .ok (.scalar ⟨.isize, false, 4⟩) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_int_from_le_bytes_array_len`: `intFromLeBytes` rejects a
byte array whose length disagrees with `w.byteSize` as `.unsupported`. -/
theorem refute_step_v2_int_from_le_bytes_array_len :
    execCoreCallOp MemoryState.empty (.intFromLeBytes .i16 false)
      [(.array (.int .i8 false) 1, .array [.scalar ⟨.i8, false, 0x34⟩])]
      (.int .i16 false) = .error .unsupported :=
  rfl

/-- Guard `step_v2_array_eq_dangling_ref`: `CoreCallOp.arrayEq` validates
reference operands via `refValidInMem`, faulting `.undefined` on `&mut [u8; 2]`
over a `.shared` allocation (so skipping validation flips to `.ok true`). -/
theorem refute_step_v2_array_eq_dangling_ref :
    (match execCoreCallOp
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .shared
            bytes := [.init 1 none, .init 2 none]
            live := true
          }], nextAllocId := 2 }
        (.arrayEq (.int .i8 false) 2)
        [(.ref .mut (.array (.int .i8 false) 2), .ptr ⟨some 1, 0, .isize⟩),
         (.ref .shared (.array (.int .i8 false) 2), .ptr ⟨some 1, 0, .isize⟩)]
        .bool with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_core_call_partial_eq_ne_routed`:
`execCoreCallOpWithMemOutcome` routes `CoreCallOp.partialEqNe` to
`execCoreCallOp`, so `ne` on two equal `[u8; 2]` values returns `false`
(dropping the route falls through to the `core` contracts, which fault
`.unsupported`). -/
theorem refute_step_v2_core_call_partial_eq_ne_routed :
    (match execCoreCallOpWithMemOutcome
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .shared
            bytes := [.init 1 none, .init 2 none]
            live := true
          }], nextAllocId := 2 }
        (.partialEqNe (.array (.int .i8 false) 2))
        [(.ref .shared (.array (.int .i8 false) 2), .ptr ⟨some 1, 0, .isize⟩),
         (.ref .shared (.array (.int .i8 false) 2), .ptr ⟨some 1, 0, .isize⟩)]
        .bool with
     | .ok (.bool false) _ => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_core_panic_abort_ref_valid`:
`validatePanicAbortArgs` re-validates `refValidInMem` on `&str` arguments
passed to `.coreCall .panicAbort`, faulting `.error .undefined` on a dangling
`&str` slice pointer. -/
theorem refute_step_v2_core_panic_abort_ref_valid :
    let danglingStr : Val := .slicePtr ⟨some 99, 0, .isize⟩ 0
    validatePanicAbortArgs MemoryState.empty [(.ref .shared .str, danglingStr)] =
      .error .undefined :=
  rfl

/-- Guard `step_v2_core_panic_abort_non_utf8_unsupported`:
`validatePanicAbortArgs` rejects initialized non-UTF-8 `&str` bytes passed to
`.coreCall .panicAbort` as `.error .unsupported`. -/
theorem refute_step_v2_core_panic_abort_non_utf8_unsupported :
    let badUtf8Mem : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2
        bytes := [.init 0xff none]
        alignLog2 := 0
        mutability := .shared
        live := true
      }]
    }
    let badStr : Val := .slicePtr ⟨some 2, 0, .isize⟩ 1
    validatePanicAbortArgs badUtf8Mem [(.ref .shared .str, badStr)] =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_get_unchecked_index_in_mut`: `get_unchecked(idx)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
when returning `&u8`. -/
theorem refute_step_v2_get_unchecked_index_in_mut :
    execCoreCallOp sharedInit2Mem .sliceGetUncheckedIndex
      [(.ref .mut (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.int .isize false, .scalar ⟨.isize, false, 0⟩)]
      (.ref .shared (.int .i8 false)) = .error .undefined :=
  rfl

/-- Guard `step_v2_get_unchecked_index_oob`: `get_unchecked(idx)` faults with
`.undefined` when `idx >= len`. -/
theorem refute_step_v2_get_unchecked_index_oob :
    execCoreCallOp sharedInit2Mem .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.int .isize false, .scalar ⟨.isize, false, 2⟩)]
      (.ref .shared (.int .i8 false)) = .error .undefined :=
  rfl

/-- Guard `step_v2_get_unchecked_index_elem_stride`: `get_unchecked(1)` on
`&[u16]` advances the element pointer by `lay.size = 2`. -/
theorem refute_step_v2_get_unchecked_index_elem_stride :
    execCoreCallOp sharedInitU16x2Mem .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i16 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.int .isize false, .scalar ⟨.isize, false, 1⟩)]
      (.ref .shared (.int .i16 false)) =
      .ok (.ptr ⟨some 1, 2, .isize⟩) :=
  rfl

/-- Guard `step_v2_usize_unchecked_sub_underflow`: `usize::unchecked_sub(0, 1)`
faults with `.undefined` instead of silently saturating `0 - 1 = 0`. -/
theorem refute_step_v2_usize_unchecked_sub_underflow :
    execCoreCallOp MemoryState.empty .usizeUncheckedSub
      [(.int .isize false, v2UsizeVal 0), (.int .isize false, v2UsizeVal 1)]
      (.int .isize false) = .error .undefined :=
  rfl

/-- Guard `step_v2_mem_align_of_align`: `mem::align_of::<[u16; 3]>()` is `2`
(the alignment), not `6` (the size). -/
theorem refute_step_v2_mem_align_of_align :
    execCoreCallOp MemoryState.empty (.memAlignOf (.array (.int .i16 false) 3)) []
      (.int .isize false) = .ok (v2UsizeVal 2) :=
  rfl

/-- Anti-overreach canary: the same `get_unchecked` calls (`RangeTo`,
`RangeFrom`, and `Range`) on a `&[u8]` input over `.shared` succeed. -/
theorem positive_step_v2_get_unchecked_shared_input :
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRangeTo
        [(.ref .shared (.slice (.int .i8 false)),
            .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.rangeTo (.int .isize false), .rangeTo 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .ok _ => True
     | .error _ => False) ∧
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRangeFrom
        [(.ref .shared (.slice (.int .i8 false)),
            .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.rangeFrom (.int .isize false), .rangeFrom 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .ok _ => True
     | .error _ => False) ∧
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRange
        [(.ref .shared (.slice (.int .i8 false)),
            .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.range (.int .isize false), .range 0 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .ok _ => True
     | .error _ => False) :=
  ⟨trivial, trivial, trivial⟩

/-- Guards `step_v2_core_ptr_cast_mutability` and
`step_v2_core_ptr_cast_dst_mutability`: `execCoreCallOp (.ptrCast reqMut)`
forbids `*const T -> *mut U` whether `reqMut` is `.shared` (mismatched
destination) or `.mut` (mismatched argument). -/
theorem refute_step_v2_core_ptr_cast_mutability :
    execCoreCallOp MemoryState.empty (.ptrCast .shared)
      [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.rawPtr .mut (.int .i8 false)) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.ptrCast .mut)
      [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.rawPtr .mut (.int .i8 false)) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_core_mem_zeroed_dst_ty`,
`step_v2_core_mem_zeroed_unsupported_local_ty`,
`step_v2_core_mem_zeroed_overflow_pair`,
`step_v2_core_mem_zeroed_heap_handle`, and
`step_v2_core_mem_zeroed_invalid_zero_unsupported`: `execCoreCallOp .memZeroed`
rejects mismatched destination types, unsupported local types
(`[*const u8; 2]`), overflow-pair tuples (`(u8, bool)`), heap-handle types
(`Option<Box<u8>>`), and fieldless enums without a zero discriminant
(`#[repr(u8)] enum E { A = 1, B = 2 }`) as `.unsupported`
(not `.undefined`). -/
theorem refute_step_v2_core_mem_zeroed_gates :
    let nonZeroEnumTy : MirTy :=
      .enum ⟨705, .i8, false, .scalar .i8 false, [1, 2]⟩
    let overflowPairTy : MirTy :=
      .tuple [.int .i8 false, .bool]
    execCoreCallOp MemoryState.empty (.memZeroed (.int .i32 false)) []
      (.int .i8 false) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty
      (.memZeroed (.array (.rawPtr .shared (.int .i8 false)) 2)) []
      (.array (.rawPtr .shared (.int .i8 false)) 2) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.memZeroed overflowPairTy) []
      overflowPairTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty
      (.memZeroed (.option (.box (.int .i8 false)))) []
      (.option (.box (.int .i8 false))) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.memZeroed nonZeroEnumTy) []
      nonZeroEnumTy = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_core_mem_size_of_val_pointee_eq` and
`step_v2_core_str_as_bytes_dst_ty`: `execCoreCallOp .memSizeOfVal` rejects a
mismatched argument pointee type even over a valid 4-byte allocation, and
`execCoreCallOp .strAsBytes` requires destination type `&[u8]`. -/
theorem refute_step_v2_core_mem_size_of_val_and_str_as_bytes :
    let mem4 : MemoryState := {
      allocations := [{
        allocId := 1
        alignLog2 := 2
        mutability := .shared
        bytes := List.replicate 4 (.init 0 none)
        live := true
      }]
      nextAllocId := 2
    }
    execCoreCallOp mem4 (.memSizeOfVal (.int .i32 false))
      [(.ref .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.int .isize false) = .error .unsupported ∧
    execCoreCallOp sharedInit2Mem .strAsBytes
      [(.ref .shared .str, .slicePtr ⟨some 1, 0, .isize⟩ 2)]
      (.ref .shared .str) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_core_call_ptr_is_null_oob_bounds` and
`step_v2_core_call_ptr_is_aligned_alloc_align`: `ptrIsNull` fails closed on
out-of-bounds provenance pointers, and `ptrIsAligned` fails closed when
allocation alignment is strictly weaker than pointee alignment. -/
theorem refute_step_v2_raw_ptr_core_call_exec_guards :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.ptrIsNull .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨some 1, 5, .isize⟩)] .bool =
      .error .unsupported ∧
    execCoreCallOp mem (.ptrIsAligned .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_core_call_ptr_read_unaligned_no_prov`: under CTFE
`OFFSET_IS_ADDR = false`, `ptrReadUnaligned` fails closed with `.unsupported`
on provenance-bearing pointer bytes for both full `usize` reads
(`leak_ptr_as_zero`) and single-byte `u8` reads (`leak_ptr_byte_by_byte`),
rather than returning `.ok (Val.scalar 0)`. -/
theorem refute_step_v2_ptr_read_unaligned_no_prov :
    let usizeTy : MirTy := .int .isize false
    let u8Ty : MirTy := .int .i8 false
    let ptrBytes : List AllocByte := List.replicate 8 (.init 0 (some 7))
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := ptrBytes, live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.ptrReadUnaligned .shared usizeTy)
      [(.rawPtr .shared usizeTy, .ptr ⟨some 1, 0, .isize⟩)] usizeTy =
      .error .unsupported ∧
    execCoreCallOp mem (.ptrReadUnaligned .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨some 1, 0, .isize⟩)] u8Ty =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_core_call_non_null_new_unchecked_null_ub`,
`step_v2_core_call_non_null_null_offset`, and
`step_v2_core_call_non_null_oob_bounds`: `nonNullNewUnchecked` faults
`.undefined` on a null pointer (a provenance-free pointer at offset `0`, as a
thin pointer or as the data pointer of a slice pointer) and fails closed with
`.unsupported` on an out-of-bounds provenance pointer, whose address is
unknown. -/
theorem refute_step_v2_non_null_new_unchecked_guards :
    let u8Ty : MirTy := .int .i8 false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.nonNullNewUnchecked u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨none, 0, .isize⟩)] (.rawPtr .mut u8Ty) =
      .error .undefined ∧
    execCoreCallOp mem (.nonNullNewUnchecked (.slice u8Ty))
      [(.rawPtr .mut (.slice u8Ty), .slicePtr ⟨none, 0, .isize⟩ 3)]
      (.rawPtr .mut (.slice u8Ty)) =
      .error .undefined ∧
    execCoreCallOp mem (.nonNullNewUnchecked u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨some 1, 5, .isize⟩)] (.rawPtr .mut u8Ty) =
      .error .unsupported ∧
    execCoreCallOp mem (.nonNullNewUnchecked u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨some 99, 0, .isize⟩)] (.rawPtr .mut u8Ty) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_core_mem_align_of_val_pointee_eq`:
`execCoreCallOp .memAlignOfVal` rejects a mismatched argument pointee type even
over a valid 4-byte allocation. -/
theorem refute_step_v2_core_mem_align_of_val :
    let mem4 : MemoryState := {
      allocations := [{
        allocId := 1
        alignLog2 := 2
        mutability := .shared
        bytes := List.replicate 4 (.init 0 none)
        live := true
      }]
      nextAllocId := 2
    }
    execCoreCallOp mem4 (.memAlignOfVal (.int .i32 false))
      [(.ref .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.int .isize false) = .error .unsupported :=
  rfl

/-- Guards `step_v2_core_call_ptr_null_dst_type`,
`step_v2_core_call_ptr_null_supported_pointee`,
`step_v2_core_call_ptr_slice_from_raw_parts_mut_check`, and
`step_v2_core_call_ptr_slice_from_raw_parts_elem_sized_no_ref`: `.ptrNull`
rejects mismatched destination mutability and unsized pointees, and
`.ptrSliceFromRawParts` rejects `*const T -> *mut [T]` upgrades and
non-`isSizedNoRefV2Ty` slice elements. -/
theorem refute_step_v2_ptr_null_and_slice_from_raw_parts_guards :
    let u8Ty : MirTy := .int .i8 false
    let arrTy : MirTy := .array u8Ty 2
    execCoreCallOp MemoryState.empty (.ptrNull .shared u8Ty)
      [] (.rawPtr .mut u8Ty) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.ptrNull .shared (.slice u8Ty))
      [] (.rawPtr .shared (.slice u8Ty)) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.ptrSliceFromRawParts .mut u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨none, 0, .isize⟩),
       (.int .isize false, .scalar ⟨.isize, false, 3⟩)]
      (.rawPtr .mut (.slice u8Ty)) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.ptrSliceFromRawParts .shared arrTy)
      [(.rawPtr .shared arrTy, .ptr ⟨none, 0, .isize⟩),
       (.int .isize false, .scalar ⟨.isize, false, 1⟩)]
      (.rawPtr .shared (.slice arrTy)) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_ptr_offset_neg_branch`, `step_v2_ptr_elem_arith_stride`,
`step_v2_ptr_elem_arith_signedness`, and `step_v2_ptr_byte_arith_wide_meta`:
`ptrOffset` negates negative `isize` counts via `ptrSubInMem`, element-stride
ops scale by `lay.size` and enforce `isize`/`usize` signedness, and
byte-stride ops preserve wide-pointer length metadata. -/
theorem refute_step_v2_ptr_arith_guards :
    let u32Ty : MirTy := .int .i32 false
    let u8Ty : MirTy := .int .i8 false
    let sliceU8Ty : MirTy := .slice u8Ty
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := List.replicate 8 (.init 0 none), live := true } ],
        nextAllocId := 2 }
    let negOne : ScalarVal :=
      ⟨.isize, true, BitVec.ofNat 128 (Nat.pow 2 64 - 1)⟩
    execCoreCallOp mem (.ptrOffset .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 4, .isize⟩),
       (.int .isize true, .scalar negOne)]
      (.rawPtr .shared u32Ty) = .ok (.ptr ⟨some 1, 0, .isize⟩) ∧
    execCoreCallOp mem (.ptrSub .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 4, .isize⟩),
       (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
      (.rawPtr .shared u32Ty) = .ok (.ptr ⟨some 1, 0, .isize⟩) ∧
    execCoreCallOp mem (.ptrSub .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 4, .isize⟩),
       (.int .isize true, .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)]
      (.rawPtr .shared u32Ty) = .error .unsupported ∧
    execCoreCallOp mem (.ptrByteAdd .shared sliceU8Ty)
      [(.rawPtr .shared sliceU8Ty, .slicePtr ⟨some 1, 0, .isize⟩ 5),
       (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 2⟩)]
      (.rawPtr .shared sliceU8Ty) = .ok (.slicePtr ⟨some 1, 2, .isize⟩ 5) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_ptr_read_aligned` and
`step_v2_core_call_ptr_read_no_prov`: `ptrRead` rejects misaligned loads as
`.undefined` and fails closed with `.unsupported` on provenance bytes. -/
theorem refute_step_v2_ptr_read_guards :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let memAligned : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4,
                        .init 5, .init 6, .init 7, .init 8], live := true } ],
        nextAllocId := 2 }
    let memProv : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 0 (some 7)], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp memAligned (.ptrRead .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 1, .isize⟩)] u32Ty =
      .error .undefined ∧
    execCoreCallOp memProv (.ptrRead .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨some 1, 0, .isize⟩)] u8Ty =
      .error .unsupported :=
  ⟨rfl, rfl⟩

private def tbSliceAlloc1 : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 10 none, AllocByte.init 20 none]
    live := true }

private def tbSliceAlloc2 : Allocation :=
  { allocId := 2
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 30 none, AllocByte.init 40 none]
    live := true }

private noncomputable def tbTwoAllocState : StateTb :=
  let mem : MemoryState := { nextAllocId := 3, allocations := [tbSliceAlloc1, tbSliceAlloc2] }
  let tb1 := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 2
  let tb2 := miriInitAllocTree tb1 2 2 2
  { frames := []
    nextFrameId := 2
    nextTag := 3
    tbState := tb2
    memTags := []
    allocRootTags := [(1, 1), (2, 2)]
    callerMem := ⟨[tbSliceAlloc1, tbSliceAlloc2]⟩
    mem := mem }

/-- Guard `tb_slice_as_mut_ptr_no_writable`: `sliceAsMutPtr` keeps the returned
`*mut u8` tag in `Reserved` (not `Unique`), so a subsequent read through the
parent slice tag (`self.len()`) does not freeze the raw pointer before a write.
-/
theorem refute_tb_slice_as_mut_ptr_no_writable :
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.sliceAsMutPtr (.int .i8 false))
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2)]
        [.ptrTag (some 1)] (.rawPtr .mut (.int .i8 false)) with
     | (.ok _ _, ptrTag, st1) =>
       match tbAccessMem st1 (some 1) (some 1) 0 2 .read with
       | .ok st2 =>
         match tbAccessMem st2 (some 1) (tbExtractPtrTag? ptrTag) 0 1 .write with
         | .ok _ => true
         | .error _ => false
       | .error _ => false
     | _ => false) = true :=
  rfl

/-- Guard `tb_slice_from_raw_parts_mut_reborrows_tag`: `sliceFromRawPartsMut`
must reborrow the raw pointer tag into `&mut [T]`, faulting `.undefined` when a
backed non-empty raw pointer lacks a provenance tag. -/
theorem refute_tb_slice_from_raw_parts_mut_reborrows_tag :
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.sliceFromRawPartsMut (.int .i8 false))
        [(.rawPtr .mut (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
        [.ptrTag none, .none] (.ref .mut (.slice (.int .i8 false))) with
     | (.fault .undefined, _, _) => true
     | _ => false) = true :=
  rfl

/-- Guard `tb_ptr_copy_nonoverlapping_checks_tb_access`: `execPtrCopyTb` must
perform Tree Borrows `.read`/`.write` accesses on non-zero copies, faulting
`.undefined` when the destination pointer carries no provenance tag. -/
theorem refute_tb_ptr_copy_nonoverlapping_checks_tb_access :
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.ptrCopyNonoverlapping .shared (.int .i8 false))
        [(.rawPtr .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.rawPtr .mut (.int .i8 false), .ptr ⟨some 2, 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
        [.ptrTag (some 1), .ptrTag none, .none] .unit with
     | (.fault .undefined, _, _) => true
     | _ => false) = true :=
  rfl

/-- Guard `tb_cell_call_requires_unfrozen_recv`: `tbBeginTransientCellCall`
fails closed `.error .unsupported` when `recvFacts` leaves `isFreeze = true`
(missing `TbProgramMeta` for `&UnsafeCell<u32>`). -/
theorem refute_tb_cell_call_requires_unfrozen_recv :
    let ucTy : MirTy :=
      .struct_ { id := 9901, size := 4, alignLog2 := 2, fieldOffsets := [0] }
        [.int .i32 false]
    let a : Allocation :=
      { allocId := 1, alignLog2 := 2, mutability := .mut,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true }
    let mem : MemoryState := { allocations := [a], nextAllocId := 2 }
    let tb0 : MiriTbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
    let st : StateTb :=
      { frames := [], nextFrameId := 2, nextTag := 2, tbState := tb0,
        memTags := [], allocRootTags := [(1, 1)], callerMem := ⟨[a]⟩, mem := mem }
    (match tbBeginTransientCellCall { localFacts := [] } { isFreeze := true }
        st .shared ucTy (.int .i32 false)
        ⟨some 1, 0, .isize⟩ (.ptrTag (some 1)) with
     | .error .unsupported => true
     | _ => false) = true :=
  rfl

/-- Guards `step_v2_core_call_manually_drop_new_transparent`,
`step_v2_core_call_manually_drop_into_inner_transparent`,
`step_v2_core_call_manually_drop_deref_mutability`, and
`step_v2_core_call_manually_drop_deref_ref_valid`:
`manuallyDropNew` and `manuallyDropIntoInner` fail closed with
`.error .unsupported` on non-transparent wrapper layouts, and
`manuallyDropDeref` fails closed on shared/mut mismatches and faults
`.error .undefined` on a null `&ManuallyDrop<u32>` reference. -/
theorem refute_step_v2_manually_drop_guards :
    let u32Ty : MirTy := .int .i32 false
    let mdU32 : MirTy := .struct_ ⟨42, 4, 2, [0]⟩ [u32Ty]
    let paddedU32 : MirTy := .struct_ ⟨43, 8, 2, [0]⟩ [u32Ty]
    let v7 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 7⟩
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.manuallyDropNew u32Ty) [(u32Ty, v7)] paddedU32 =
      .error .unsupported ∧
    execCoreCallOp mem (.manuallyDropIntoInner u32Ty)
      [(paddedU32, .tuple [v7])] u32Ty =
      .error .unsupported ∧
    execCoreCallOp mem (.manuallyDropDeref .mut u32Ty)
      [(.ref .shared mdU32, .ptr ⟨some 1, 0, .isize⟩)] (.ref .mut u32Ty) =
      .error .unsupported ∧
    execCoreCallOp mem (.manuallyDropDeref .shared u32Ty)
      [(.ref .shared mdU32, .ptr ⟨none, 0, .isize⟩)] (.ref .shared u32Ty) =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_maybe_uninit_shape`,
`step_v2_core_call_maybe_uninit_assume_init_undef`, and
`step_v2_core_call_maybe_uninit_assume_init_ref_valid`: `MaybeUninit<u32>`
operations fail closed with `.error .unsupported` on a union that is not
`[(), ManuallyDrop<u32>]`, `assume_init` faults `.error .undefined` on
uninitialized bytes and on an invalid `bool` byte `2`, and
`assume_init_ref` faults `.error .undefined` on uninitialized memory. -/
theorem refute_step_v2_maybe_uninit_guards :
    let u32Ty : MirTy := .int .i32 false
    let muU32 : MirTy :=
      .union_ ⟨50, 4, 2, [0, 0]⟩ [.unit, .struct_ ⟨51, 4, 2, [0]⟩ [u32Ty]]
    let notMu : MirTy :=
      .union_ ⟨52, 4, 2, [0, 0]⟩
        [.unit, .struct_ ⟨53, 4, 2, [0]⟩ [.int .i32 true]]
    let muBool : MirTy :=
      .union_ ⟨54, 1, 0, [0, 0]⟩ [.unit, .struct_ ⟨55, 1, 0, [0]⟩ [.bool]]
    let v7 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 7⟩
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.uninit, .uninit, .uninit, .uninit], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.maybeUninitNew u32Ty) [(u32Ty, v7)] notMu =
      .error .unsupported ∧
    execCoreCallOp mem (.maybeUninitAssumeInit u32Ty)
      [(muU32, .bytes [.uninit, .uninit, .uninit, .uninit])] u32Ty =
      .error .undefined ∧
    execCoreCallOp mem (.maybeUninitAssumeInit .bool)
      [(muBool, .bytes [.init 2 none])] .bool =
      .error .undefined ∧
    execCoreCallOp mem (.maybeUninitAssumeInitRef u32Ty)
      [(.ref .shared muU32, .ptr ⟨some 1, 0, .isize⟩)] (.ref .shared u32Ty) =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `tb_ptr_arith_preserves_tag`: pure provenance-preserving pointer
arithmetic (`ptrOffset`, `ptrByteAdd`, etc.) preserves the input pointer's
Tree Borrows provenance tag in `execCoreCallTb`. -/
theorem refute_tb_ptr_arith_preserves_tag :
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.ptrByteAdd .mut (.int .i8 false))
        [(.rawPtr .mut (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
        [.ptrTag (some 1), .none] (.rawPtr .mut (.int .i8 false)) with
     | (.ok (.ptr p) _, .ptrTag (some 1), _) => Nat.beq p.offsetBytes.toNat 1
     | _ => false) = true ∧
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.ptrOffset .mut (.int .i8 false))
        [(.rawPtr .mut (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.int .isize true, .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)]
        [.ptrTag (some 1), .none] (.rawPtr .mut (.int .i8 false)) with
     | (.ok (.ptr p) _, .ptrTag (some 1), _) => Nat.beq p.offsetBytes.toNat 1
     | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_core_call_simd_splat_arg_ty`,
`step_v2_core_call_simd_from_array_len`, and
`step_v2_core_call_simd_to_array_dst`: each portable SIMD `CoreCallOp` fails
closed with `.error .unsupported` on lane type, array length, or destination
type mismatches. -/
theorem refute_step_v2_simd_core_call_guards :
    let u32Ty : MirTy := .int .i32 false
    let i32Ty : MirTy := .int .i32 true
    let simdTy : MirTy := .simd (.int .i32 false) 4 4
    let v7 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 7⟩
    let v4 : Val := .array [v7, v7, v7, v7]
    execCoreCallOp MemoryState.empty (.simdSplat simdTy)
      [(i32Ty, v7)] simdTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdFromArray simdTy)
      [(.array u32Ty 3, v4)] simdTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdToArray simdTy)
      [(simdTy, v4)] (.array u32Ty 3) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_ptr_eq_distinct_in_bounds`,
`step_v2_core_call_ptr_eq_free_nonnull`,
`step_v2_core_call_ptr_eq_slice_len`, and
`step_v2_core_call_non_null_dangling_align`:
`rawPtrEq` decides pointers strictly inside two distinct live allocations as
unequal but fails closed on a one-past-the-end pointer (which may share the
next allocation's address), fails closed on a provenance-free non-null address
such as `NonNull::dangling()` against an allocation, decides a null pointer as
unequal to an in-bounds one, and treats slice pointers of different lengths as
unequal. `nonNullDangling` returns the provenance-free address
`align_of::<T>()`. -/
theorem refute_step_v2_ptr_eq_and_dangling_guards :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 1, .init 2], live := true },
            { allocId := 2, alignLog2 := 0, mutability := .mut,
              bytes := [.init 3, .init 4], live := true } ],
        nextAllocId := 3 }
    let eq (p q : PtrVal) : Except FaultKind Val :=
      execCoreCallOp mem (.rawPtrEq u8Ty)
        [(.rawPtr .shared u8Ty, .ptr p), (.rawPtr .shared u8Ty, .ptr q)] .bool
    eq ⟨some 1, 1, .isize⟩ ⟨some 2, 0, .isize⟩ = .ok (.bool false) ∧
    eq ⟨some 1, 2, .isize⟩ ⟨some 2, 0, .isize⟩ = .error .unsupported ∧
    eq ⟨some 1, 1, .isize⟩ ⟨some 1, 1, .isize⟩ = .ok (.bool true) ∧
    eq ⟨none, 1, .isize⟩ ⟨some 2, 0, .isize⟩ = .error .unsupported ∧
    eq ⟨none, 0, .isize⟩ ⟨some 2, 0, .isize⟩ = .ok (.bool false) ∧
    execCoreCallOp mem (.rawPtrEq (.slice u8Ty))
      [(.rawPtr .shared (.slice u8Ty), .slicePtr ⟨some 1, 0, .isize⟩ 1),
       (.rawPtr .shared (.slice u8Ty), .slicePtr ⟨some 1, 0, .isize⟩ 2)] .bool =
      .ok (.bool false) ∧
    execCoreCallOp mem (.nonNullDangling u32Ty) [] (.rawPtr .mut u32Ty) =
      .ok (.ptr ⟨none, 4, .isize⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_core_call_int_from_widen_lossless`: `.intFromWiden` admits
only lossless widenings, so `i8 -> usize` fails closed with
`.error .unsupported`, while `u8 -> usize` keeps the value. -/
theorem refute_step_v2_int_from_widen_lossless :
    execCoreCallOp MemoryState.empty (.intFromWiden .i8 true .isize false)
      [(.int .i8 true, .scalar ⟨.i8, true, BitVec.ofNat 128 255⟩)] (.int .isize false) =
      .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.intFromWiden .i8 false .isize false)
      [(.int .i8 false, .scalar ⟨.i8, false, BitVec.ofNat 128 200⟩)] (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 200⟩) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_core_call_range_inclusive_check_val`: `.rangeInclusiveNew`
checks the built `{ start, end, exhausted: false }` against the destination
struct, so an argument value that is not a valid `Idx` fails closed with
`.error .unsupported`. A tuple destination is not the synthetic
`RangeInclusive<Idx>` struct and also fails closed, while the struct
destination receives `{ start, end, exhausted: false }`. -/
theorem refute_step_v2_range_inclusive_guards :
    let usz : MirTy := .int .isize false
    let rangeTy : MirTy := .struct_ ⟨60, 24, 3, [0, 8, 16]⟩ [usz, usz, .bool]
    let a : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩
    let b : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 5⟩
    execCoreCallOp MemoryState.empty (.rangeInclusiveNew usz) [(usz, .bool true), (usz, b)]
      rangeTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.rangeInclusiveNew usz) [(usz, a), (usz, b)]
      (.tuple [usz, usz, .bool]) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.rangeInclusiveNew usz) [(usz, a), (usz, b)] rangeTy =
      .ok (.tuple [a, b, .bool false]) :=
  ⟨rfl, rfl, rfl⟩

/-- Read-only allocation with id `1` holding `bytes`, for the `str` and array
`CoreCallOp` refutations. -/
noncomputable def sharedBytesMem (bytes : List UInt8) : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 0
      mutability := .shared
      bytes := bytes.map (fun b => .init b none)
      live := true
    }], nextAllocId := 2 }

/-- Guards `step_v2_core_call_str_trim_end_utf8` and
`step_v2_core_call_str_trim_end_strip`: `.strTrimEndMatchesChar` fails closed
with `.error .unsupported` on bytes that are not valid UTF-8, removes every
trailing copy of an ASCII needle (`"ab\0\0"` -> `"ab"`), and removes trailing
copies of a multi-byte needle (`"aéé"` -> `"a"`). -/
theorem refute_step_v2_str_trim_end_guards :
    let strRef : MirTy := .ref .shared .str
    let p : PtrVal := ⟨some 1, 0, .isize⟩
    execCoreCallOp (sharedBytesMem [0xFF, 0x00]) .strTrimEndMatchesChar
      [(strRef, .slicePtr p 2), (.char, .char (Char.ofNat 0))] strRef =
      .error .unsupported ∧
    execCoreCallOp (sharedBytesMem [0x61, 0x62, 0x00, 0x00]) .strTrimEndMatchesChar
      [(strRef, .slicePtr p 4), (.char, .char (Char.ofNat 0))] strRef =
      .ok (.slicePtr p 2) ∧
    execCoreCallOp (sharedBytesMem [0x61, 0xC3, 0xA9, 0xC3, 0xA9]) .strTrimEndMatchesChar
      [(strRef, .slicePtr p 5), (.char, .char (Char.ofNat 0xE9))] strRef =
      .ok (.slicePtr p 1) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_core_call_array_copy_clone_dst_ty`: `.arrayCopyClone`
requires the destination type `[T; N]`, so a `[u8; 3]` destination for a
`[u8; 4]` clone fails closed with `.error .unsupported`, while `[u8; 4]`
receives the loaded array. -/
theorem refute_step_v2_array_copy_clone_dst_ty :
    let u8Ty : MirTy := .int .i8 false
    let byte (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩
    let arg : MirTy × Val := (.ref .shared (.array u8Ty 4), .ptr ⟨some 1, 0, .isize⟩)
    execCoreCallOp (sharedBytesMem [1, 2, 3, 4]) (.arrayCopyClone u8Ty 4) [arg]
      (.array u8Ty 3) = .error .unsupported ∧
    execCoreCallOp (sharedBytesMem [1, 2, 3, 4]) (.arrayCopyClone u8Ty 4) [arg]
      (.array u8Ty 4) = .ok (.array [byte 1, byte 2, byte 3, byte 4]) :=
  ⟨rfl, rfl⟩
end GuardMutation
