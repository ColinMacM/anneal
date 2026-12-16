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
import Trusted.MirSemantics.Step.RvaluesV2

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.Step.RvaluesV2`

Holds positive anti-overreach canaries and shared helpers for
`StepRvaluesRefutations.lean` without importing `Boundary.lean` or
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

/-- Shared `Box`/`Vec` helpers for `StepRvaluesRefutations.lean`. -/
noncomputable def rvU8Ty : MirTy := .int .i8 false
noncomputable def rvU32Ty : MirTy := .int .i32 false
noncomputable def rvB (b : UInt8) : AllocByte := .init b none
noncomputable def rvBuf (bs : List AllocByte) : Allocation :=
  { allocId := 2, alignLog2 := 0, mutability := .mut, bytes := bs, live := true }
noncomputable def rvMem (allocs : List Allocation) : MemoryState :=
  { nextAllocId := 3, allocations := allocs }
noncomputable def rvBufPtr : PtrVal := ⟨some 2, 0, .isize⟩

/-- Anti-overreach positive canary for `Trusted.MirSemantics.Step.RvaluesV2`:
a valid `Box::as_ref` cast continues to succeed under every single-guard mutant
of `RvaluesV2`. -/
theorem step_rvalues_sanity_basic :
    evalCastKindV2 (rvMem [rvBuf [rvB 7]]) (.ref .shared rvU8Ty)
        (.box rvU8Ty) (.boxPtr rvBufPtr none) (.ref .shared rvU8Ty) =
      .ok (.ptr rvBufPtr) :=
  rfl

/-- Live immutable (`.shared`) 4-byte allocation holding initialized bytes. -/
noncomputable def v2SharedInit4Alloc : Allocation :=
  { v2MutInit4Alloc with mutability := .shared }

/-- Live mutable 1-byte allocation holding an uninitialized byte. -/
noncomputable def v2MutUninit1Alloc : Allocation := {
  allocId := 1
  alignLog2 := 0
  mutability := .mut
  bytes := [.uninit]
  live := true
}

/-- Live mutable 1-byte allocation holding invalid `bool` byte `2`. -/
noncomputable def v2InvalidBoolAlloc : Allocation := {
  allocId := 1
  alignLog2 := 0
  mutability := .mut
  bytes := [.init 2 none]
  live := true
}

/-- Deallocated (`live = false`) 4-byte allocation with id `1`. -/
noncomputable def v2DeadAlloc : Allocation :=
  { v2MutInit4Alloc with live := false }

-- ---------------------------------------------------------------------------
-- Trusted/MirSemantics/Bytes.lean Profile v2 guards
-- ---------------------------------------------------------------------------

/-- Anti-overreach canary for `step_v2_ptr_cast_const_to_mut`: `PtrToPtr`
casts that do not add mutability (`*mut u32` to `*const u32`, `*mut u32` to
`*mut u8`, `*const u32` to `*const u8`, `*mut [u8]` to `*const [u8]`,
`*const [u8]` to `*const [u16]`, `*mut [u32]` to `*const [u8]`, and wide-to-thin
`*const [u16]` to `*const u8`) still succeed preserving `(ptr, len)`. -/
theorem positive_step_v2_ptr_cast_keeps_or_drops_mut :
    (match evalPtrToPtrCastV2 (.rawPtr .mut (.int .i32 false))
        (.ptr ⟨some 1, 0, .isize⟩) (.rawPtr .shared (.int .i32 false)) with
     | .ok (.ptr ⟨some 1, 0, .isize⟩) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .mut (.int .i32 false))
        (.ptr ⟨some 1, 0, .isize⟩) (.rawPtr .mut (.int .i8 false)) with
     | .ok (.ptr ⟨some 1, 0, .isize⟩) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .shared (.int .i32 false))
        (.ptr ⟨some 1, 0, .isize⟩) (.rawPtr .shared (.int .i8 false)) with
     | .ok (.ptr ⟨some 1, 0, .isize⟩) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .mut (.slice (.int .i8 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .shared (.slice (.int .i8 false))) with
     | .ok (.slicePtr ⟨some 1, 0, .isize⟩ 4) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .shared (.slice (.int .i8 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .shared (.slice (.int .i16 false))) with
     | .ok (.slicePtr ⟨some 1, 0, .isize⟩ 4) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .mut (.slice (.int .i32 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .shared (.slice (.int .i8 false))) with
     | .ok (.slicePtr ⟨some 1, 0, .isize⟩ 4) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .shared (.slice (.int .i16 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .shared (.int .i8 false)) with
     | .ok (.ptr ⟨some 1, 0, .isize⟩) => True
     | _ => False) :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Anti-overreach canary: `evalRvalueV2 .offset` with a `usize` count succeeds
within bounds. -/
theorem positive_step_v2_offset_usize :
    (match evalRvalueV2
        [.rawPtr .shared (.int .i16 false), .rawPtr .shared (.int .i16 false),
          .int .isize false]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate (some (v2UsizeVal 2))]
        (v2MemOf v2MutInit4Alloc)
        (.rawPtr .shared (.int .i16 false))
        (.binaryOp .offset (.copy { localId := 1, projection := [] })
          (.copy { localId := 2, projection := [] })) with
     | .ok (.ptr ⟨some 1, 4, .isize⟩, _, _) => True
     | _ => False) :=
  trivial

/-- Anti-overreach canary: `&raw const *p` through the same `*const u8`
still succeeds. -/
theorem positive_step_v2_raw_borrow_const_through_const :
    (match evalAddressOfRvalueV2
        [.unit, .rawPtr .shared (.int .i8 false), .rawPtr .shared (.int .i8 false)]
        [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate none]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.init 0 none]
            live := true
          }], nextAllocId := 2 }
        (.rawPtr .shared (.int .i8 false)) .shared
        { localId := 1, projection := [.deref] } with
     | .ok _ => True
     | .error _ => False) :=
  trivial

/-- Anti-overreach canary: `Rvalue.aggregateTuple []` targeting `MirTy.unit`
evaluates cleanly to `Val.unit`. -/
theorem positive_step_v2_aggregate_unit_empty :
    (match evalRvalueV2 [.unit] [.immediate none] emptyMemory .unit
        (.aggregateTuple []) with
     | .ok (.unit, _, _) => True
     | _ => False) :=
  trivial

theorem alloc_sanity_box_as_ref :
    evalCastKindV2 (rvMem [rvBuf [rvB 7]]) (.ref .shared rvU8Ty)
        (.box rvU8Ty) (.boxPtr rvBufPtr none) (.ref .shared rvU8Ty) =
      .ok (.ptr rvBufPtr) :=
  rfl

/-- Anti-overreach canary for the raw `str` pointer cast guards: `PtrToPtr`
casts between raw `str` pointers and raw byte-slice pointers (`*mut str` to
`*mut [u8]`, `*mut [u8]` to `*mut str`, `*mut str` to `*const str`) preserve
`(ptr, len)`, and a wide-to-thin `*const str` to `*const u8` cast drops the
length. -/
theorem positive_step_v2_ptr_cast_raw_str :
    (match evalPtrToPtrCastV2 (.rawPtr .mut .str)
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .mut (.slice (.int .i8 false))) with
     | .ok (.slicePtr ⟨some 1, 0, .isize⟩ 4) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .mut (.slice (.int .i8 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .mut .str) with
     | .ok (.slicePtr ⟨some 1, 0, .isize⟩ 4) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .mut .str)
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .shared .str) with
     | .ok (.slicePtr ⟨some 1, 0, .isize⟩ 4) => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .shared .str)
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .shared (.int .i8 false)) with
     | .ok (.ptr ⟨some 1, 0, .isize⟩) => True
     | _ => False) :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Positive round-trip witness for `encodeValV2`, `decodeValV2`, and
`ptrOrRefAllocIds` on provenance-bearing `.rawPtr _ .str`. -/
theorem positive_bytes_raw_str_roundtrip :
    (let ty := MirTy.rawPtr .mut .str
     let v : Val := .slicePtr ⟨some 7, 16, .isize⟩ 5
     (encodeValV2 profileV2TargetEndian ty v >>= decodeValV2 profileV2TargetEndian ty) =
       .ok (some v)) ∧
    ptrOrRefAllocIds (.rawPtr .mut .str) (.slicePtr ⟨some 7, 16, .isize⟩ 5) = [7] :=
  ⟨rfl, rfl⟩

/-- Anti-overreach canaries for `evalBitsTransmuteV2`: equal-size plain-data
transmutes preserve exact little-endian bytes (`u32 -> i32`, `[u8; 4] -> u32`),
while invalid target bit patterns (`u8(2) -> bool`, `u32(0) -> NonZeroU32`,
`u32(0xd800) -> char`, `() -> !`) fault `.undefined`. -/
theorem positive_step_v2_transmute_data_and_ub :
    evalBitsTransmuteV2 rvU32Ty
        (.scalar ⟨.i32, false, BitVec.ofNat 128 0xffffffff⟩) (.int .i32 true) =
      .ok (.scalar ⟨.i32, true, BitVec.ofNat 128 0xffffffff⟩) ∧
    evalBitsTransmuteV2 (.array rvU8Ty 4)
        (.array [.scalar ⟨.i8, false, BitVec.ofNat 128 0x78⟩,
          .scalar ⟨.i8, false, BitVec.ofNat 128 0x56⟩,
          .scalar ⟨.i8, false, BitVec.ofNat 128 0x34⟩,
          .scalar ⟨.i8, false, BitVec.ofNat 128 0x12⟩]) rvU32Ty =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 0x12345678⟩) ∧
    evalBitsTransmuteV2 rvU8Ty
        (.scalar ⟨.i8, false, BitVec.ofNat 128 2⟩) .bool = .error .undefined ∧
    evalBitsTransmuteV2 rvU32Ty
        (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩) (.nonZero .i32 false) =
      .error .undefined ∧
    evalBitsTransmuteV2 rvU32Ty
        (.scalar ⟨.i32, false, BitVec.ofNat 128 0xd800⟩) .char = .error .undefined ∧
    evalBitsTransmuteV2 .unit .unit .never = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Anti-overreach canaries for raw-pointer and shared-reference transmutes:
`*mut [u8] -> *const str` preserves `(ptr, len)`, `&u8(1) -> &bool` validates
in memory, and `&[u8] -> &str` validates initialized slice bytes. -/
theorem positive_step_v2_transmute_raw_ptr_and_shared_ref :
    evalBitsTransmuteV2 (.rawPtr .mut (.slice rvU8Ty))
        (.slicePtr rvBufPtr 3) (.rawPtr .shared .str) =
      .ok (.slicePtr rvBufPtr 3) ∧
    evalTransmuteV2 (rvMem [rvBuf [rvB 1]]) (.ref .shared rvU8Ty)
        (.ptr rvBufPtr) (.ref .shared .bool) = .ok (.ptr rvBufPtr) ∧
    evalTransmuteV2 (rvMem [rvBuf [rvB 65, rvB 66]])
        (.ref .shared (.slice rvU8Ty)) (.slicePtr rvBufPtr 2)
        (.ref .shared .str) = .ok (.slicePtr rvBufPtr 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Anti-overreach canaries for transmutes between raw pointers and
`NonNull`: `*mut u8 -> NonNull<u8>` and `NonNull<u8> -> *const u8` keep the
pointer in Profile v2, and Tree Borrows also admits
`*const u8 -> NonNull<u8>` and the wide `*const [u8] -> NonNull<[u8]>`, as
the sysroot slice iterators perform them. -/
theorem positive_step_transmute_raw_ptr_non_null :
    evalBitsTransmuteV2 (.rawPtr .mut rvU8Ty) (.ptr rvBufPtr) (.nonNull rvU8Ty) =
      .ok (.ptr rvBufPtr) ∧
    evalBitsTransmuteV2 (.nonNull rvU8Ty) (.ptr rvBufPtr) (.rawPtr .shared rvU8Ty) =
      .ok (.ptr rvBufPtr) ∧
    evalBitsTransmuteTb (.rawPtr .shared rvU8Ty) (.ptr rvBufPtr) (.nonNull rvU8Ty) =
      .ok (.ptr rvBufPtr) ∧
    evalBitsTransmuteTb (.rawPtr .shared (.slice rvU8Ty)) (.slicePtr rvBufPtr 3)
        (.nonNull (.slice rvU8Ty)) = .ok (.slicePtr rvBufPtr 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Positive round-trip witness for `CastKind.ptrToInt` and `CastKind.intToPtr`
exposing a live mutable allocation, reconstituting its provenance at an
in-bounds offset, and returning provenance-less pointers for unexposed
addresses. -/
theorem positive_step_v2_ptr_expose_and_reconstitute :
    let liveAlloc : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none, .init 9 none]
      live := true
    }
    let mem0 : MemoryState := { nextAllocId := 3, allocations := [liveAlloc] }
    let memExp : MemoryState := {
      nextAllocId := 3
      allocations := [liveAlloc]
      exposedAllocs := [(2, .mut)]
    }
    let addrSv : ScalarVal := ⟨.isize, false, BitVec.ofNat 128 (allocBaseAddr 2 + 1)⟩
    let unexpSv : ScalarVal := ⟨.isize, false, BitVec.ofNat 128 8⟩
    evalPtrToIntCastV2 mem0 (.rawPtr .mut (.int .i8 false))
        (.ptr ⟨some 2, 0, .isize⟩) (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 (allocBaseAddr 2)⟩, memExp) ∧
    (match evalRvalueV2 [.rawPtr .mut (.int .i8 false), .int .isize false]
        [.immediate none, .immediate (some (.scalar addrSv))] memExp
        (.rawPtr .mut (.int .i8 false))
        (.cast .intToPtr (.copy ⟨1, []⟩) (.rawPtr .mut (.int .i8 false))) with
     | .ok (.ptr ⟨some 2, 1, .isize⟩, _, _) => True
     | _ => False) ∧
    (match evalRvalueV2 [.rawPtr .shared (.int .i8 false), .int .isize false]
        [.immediate none, .immediate (some (.scalar unexpSv))] mem0
        (.rawPtr .shared (.int .i8 false))
        (.cast .intToPtr (.copy ⟨1, []⟩) (.rawPtr .shared (.int .i8 false))) with
     | .ok (.ptr ⟨none, 8, .isize⟩, _, _) => True
     | _ => False) :=
  ⟨rfl, trivial, trivial⟩

/-- Anti-overreach canary for `step_v2_ref_packed_underaligned`: borrowing a
1-aligned `u8` field of a `#[repr(C, packed)]` struct continues to succeed. -/
theorem positive_step_v2_ref_packed_aligned_field :
    let packedTy : MirTy :=
      .struct_ ⟨91, 5, 0, [0, 1]⟩ [rvU8Ty, rvU32Ty]
    let pVal : Val :=
      .tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 42⟩]
    (match evalRefRvalueV2 [.ref .shared rvU8Ty, packedTy]
        [.immediate none, .immediate (some pVal)] emptyMemory
        (.ref .shared rvU8Ty) .shared
        { localId := 1, projection := [.field 0 rvU8Ty] } with
      | .ok (.ptr _, _, _) => True
      | _ => False) :=
  trivial

/-- Anti-overreach canary for `CoerceShared` struct reborrows: coercing a
`&mut u8` wrapper struct pointing at a writable allocation to a `&u8` wrapper
struct preserves the pointer cleanly. -/
theorem positive_step_v2_coerce_shared_struct :
    let mutWrap : MirTy := .struct_ ⟨101, 8, 3, [0]⟩ [.ref .mut rvU8Ty]
    let shrWrap : MirTy := .struct_ ⟨102, 8, 3, [0]⟩ [.ref .shared rvU8Ty]
    evalTransmuteV2 (rvMem [rvBuf [rvB 7]]) mutWrap (.tuple [.ptr rvBufPtr])
        shrWrap = .ok (.tuple [.ptr rvBufPtr]) :=
  rfl

end GuardMutation
