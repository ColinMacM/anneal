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
import Trusted.MirSemantics.Step.PlacesV2
import StepPlacesSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.Step.PlacesV2`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `step_v2_partial_tuple_move_moved_field`: moving an already moved
tuple field faults with `.undefined`. -/
theorem refute_step_v2_partial_tuple_move_moved_field :
    (match readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty true
        { localId := 1, projection := [.field 1 .bool] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_partial_tuple_copy_moved_field`: copying an already moved
tuple field faults with `.undefined`. -/
theorem refute_step_v2_partial_tuple_copy_moved_field :
    (match readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty false
        { localId := 1, projection := [.field 1 .bool] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_partial_tuple_whole_read`: reading a partially moved tuple
as a whole faults with `.undefined`, for both copies and moves. -/
theorem refute_step_v2_partial_tuple_whole_read :
    (match readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty false { localId := 1, projection := [] } with
     | .error .undefined => True
     | _ => False) ∧
    (match readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty true { localId := 1, projection := [] } with
     | .error .undefined => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `step_v2_constant_index_min_len`: `ConstantIndex` rejects arrays
shorter than `minLength` as `.undefined`. -/
theorem refute_step_v2_constant_index_min_len :
    constantIndexOffset 2 0 4 false = .error .undefined :=
  rfl

/-- Guard `step_v2_constant_index_oob`: `ConstantIndex` rejects out-of-bounds
indices `off ≥ len` as `.undefined`. -/
theorem refute_step_v2_constant_index_oob :
    constantIndexOffset 2 3 2 false = .error .undefined :=
  rfl

/-- Guard `step_v2_read_deref_proj_raw_misaligned`: reading a sub-field
`(*p).1` (`bool`) through a misaligned `*const (u32, bool)` faults with
`.undefined` even though the `bool` leaf itself has alignment 1. -/
theorem refute_step_v2_read_deref_proj_raw_misaligned :
    (match readPlaceV2
        [.bool, .rawPtr .shared (.tuple [.int .i32 false, .bool])]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 1, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 2
            mutability := .shared
            bytes := [
              .init 0 none, .init 0 none, .init 0 none, .init 0 none,
              .init 0 none, .init 1 none, .init 0 none, .init 0 none
            ]
            live := true
          }], nextAllocId := 2 }
        false
        { localId := 1, projection := [.deref, .field 1 .bool] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_read_deref_proj_no_prov_misaligned`: reading a zero-sized
element `(*p)[0]` (`[u32; 0]`, align 4) through a provenance-free misaligned
`*const [[u32; 0]; 2]` at address `2` faults with `.undefined`. -/
theorem refute_step_v2_read_deref_proj_no_prov_misaligned :
    (match readPlaceV2
        [.array (.int .i32 false) 0,
         .rawPtr .shared (.array (.array (.int .i32 false) 0) 2)]
        [.immediate none, .immediate (some (.ptr ⟨none, 2, .isize⟩))]
        MemoryState.empty
        false
        { localId := 1, projection := [.deref, .constantIndex 0 1 false] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_ref_mut`: evaluating `.rodataRef` at a mutable
`&mut T` reference type fails closed with `.unsupported`. -/
theorem refute_step_v2_rodata_ref_mut :
    (match evalRodataRefConstV2
        (.ref .mut (.int .i8 false)) [.init 5] 0 0 none
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_slice_ref_mut`: evaluating `.rodataRef` at a mutable
`&mut [T]` slice reference type fails closed with `.unsupported`. -/
theorem refute_step_v2_rodata_slice_ref_mut :
    (match evalRodataRefConstV2
        (.ref .mut (.slice (.int .i8 false))) [.init 5] 0 0 (some 1)
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_raw_ptr_mut`: evaluating `.rodataRef` at a mutable
`*mut T` raw-pointer type fails closed with `.unsupported`. -/
theorem refute_step_v2_rodata_raw_ptr_mut :
    (match evalRodataRefConstV2
        (.rawPtr .mut (.int .i8 false)) [.init 5] 0 0 none
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_raw_slice_mut`: evaluating `.rodataRef` at a mutable
`*mut [T]` raw-slice type fails closed with `.unsupported`. -/
theorem refute_step_v2_rodata_raw_slice_mut :
    (match evalRodataRefConstV2
        (.rawPtr .mut (.slice (.int .i8 false))) [.init 5] 0 0 (some 1)
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_read_indirect_proj_propagates_error`: reading an unsupported
field projection from an uninitialized `.indirect` local propagates
`.error .unsupported` from `projectMemoryLayoutV2` rather than falling back to
a whole-local load and turning it into `.error .undefined`. -/
theorem refute_step_v2_read_indirect_proj_propagates_error :
    (match readPlaceV2
        [.unit, .tuple [.int .i8 false, .bool]]
        [.immediate none, .indirect ⟨1, 0⟩]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.uninit, .uninit]
            live := true
          }], nextAllocId := 2 }
        false
        { localId := 1, projection := [.field 5 .bool] } with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_index_dead_local`: `ProjectionElem.index` through a dead
`usize` index local faults with `.undefined`. -/
theorem refute_step_v2_index_dead_local :
    (match readPlaceV2
        [.int .i8 false, .array (.int .i8 false) 2, .int .isize false]
        [.immediate none,
         .immediate (some (.array [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
           .scalar ⟨.i8, false, BitVec.ofNat 128 2⟩])),
         .dead]
        emptyMemory false ⟨1, [.index 2]⟩ with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_index_uninit_local`: `ProjectionElem.index` through an
uninitialized `usize` index local faults with `.undefined`. -/
theorem refute_step_v2_index_uninit_local :
    (match readPlaceV2
        [.int .i8 false, .array (.int .i8 false) 2, .int .isize false]
        [.immediate none,
         .immediate (some (.array [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
           .scalar ⟨.i8, false, BitVec.ofNat 128 2⟩])),
         .immediate none]
        emptyMemory false ⟨1, [.index 2]⟩ with
     | .error .undefined => True
     | _ => False) :=
  trivial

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

/-- Guard `step_v2_read_place_deref_nested_ref_valid`: dereferencing a `&&u32`
local whose stored inner `&u32` is dangling faults `.undefined`. -/
theorem refute_step_v2_read_place_deref_nested_ref_valid :
    (match readPlaceV2
        [.ref .shared (.ref .shared (.int .i32 false))]
        [.immediate (some (.ptr ⟨some 3, 0, .isize⟩))]
        nestedU32Mem false ⟨0, [.deref]⟩ with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rec_proj_ty`: a static field projection of a recursive
struct checks the captured field type against the unfolded definition. -/
theorem refute_step_v2_rec_proj_ty :
    stepProjectedTyV2 sRecTy [.field 1 (.int .i8 false)] = none :=
  rfl

/-- Guard `step_v2_rec_mem_proj_ty`: a memory field projection of a recursive
struct checks the captured field type. -/
theorem refute_step_v2_rec_mem_proj_ty :
    projectMemoryLayoutV2 sRecTy [.field 1 (.int .i8 false)] =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_rec_imm_proj_ty`: an immediate field projection of a
recursive struct checks the captured field type. -/
theorem refute_step_v2_rec_imm_proj_ty :
    projectOneElemV2 sRecTy
        (.tuple [.scalar ⟨.i64, false, 1⟩, .scalar ⟨.i64, false, 5⟩,
          .optionVal none])
        (.field 1 (.int .i8 false)) = .error .unsupported :=
  rfl

/-- The `u8` type. -/
noncomputable def dcU8 : MirTy := .int .i8 false

/-- The `u32` type. -/
noncomputable def dcU32 : MirTy := .int .i32 false

/-- A `u32` scalar value. -/
noncomputable def dcU32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- The live allocation `aid`, aligned to `2^align`, holding `v : ty`. -/
noncomputable def dcAlloc (aid : AllocId) (align : Nat) (ty : MirTy) (v : Val) :
    Allocation := {
  allocId := aid
  alignLog2 := align
  mutability := .mut
  bytes :=
    match encodeValV2 profileV2TargetEndian ty v with
    | .ok bs => bs
    | .error _ => []
}

/-- Allocation 1 is `Some(Box)` owning allocation 2 (a `u8`), 3 is a `None`
`Option<Box<u8>>`, 4 is `Some(7u32)` and 5 a `None` `Option<u32>` (direct
tag), 6 is `Some(true)` (`Option<bool>`, a niche), and 7 is an empty
`Some(Vec<()>)`. -/
noncomputable def dcMem : MemoryState := {
  allocations := [
    dcAlloc 1 3 (.option (.box dcU8))
      (.optionVal (some (.boxPtr ⟨some 2, 0, .isize⟩ none))),
    dcAlloc 2 0 dcU8 (.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩),
    dcAlloc 3 3 (.option (.box dcU8)) (.optionVal none),
    dcAlloc 4 2 (.option dcU32) (.optionVal (some (dcU32Val 7))),
    dcAlloc 5 2 (.option dcU32) (.optionVal none),
    dcAlloc 6 0 (.option .bool) (.optionVal (some (.bool true))),
    dcAlloc 7 3 (.option (.vec .unit))
      (.optionVal (some (.vec ⟨none, 1, .isize⟩ 0 0)))]
  nextAllocId := 8
}

/-- Guard `step_v2_downcast_none_undefined`: the `Some` payload of an
in-memory `None` is `.undefined`, for both a niche and a direct tag. -/
theorem refute_step_v2_downcast_none_undefined :
    projectMemoryPlaceV2 dcMem 3 0 (.option (.box dcU8)) []
        [.downcast 1, .field 0 (.box dcU8)] = .error .undefined ∧
    projectMemoryPlaceV2 dcMem 5 0 (.option dcU32) []
        [.downcast 1, .field 0 dcU32] = .error .undefined :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_downcast_niche_offset`: the payload of a null-pointer
niche `Option<Box<u8>>` is at offset 0. -/
theorem refute_step_v2_downcast_niche_offset :
    projectMemoryPlaceV2 dcMem 1 0 (.option (.box dcU8)) []
        [.downcast 1, .field 0 (.box dcU8)] = .ok (.box dcU8, 0) :=
  rfl

/-- Guard `step_v2_downcast_tag_offset`: the payload of a direct-tag
`Option<u32>` follows its 4-byte tag. -/
theorem refute_step_v2_downcast_tag_offset :
    projectMemoryPlaceV2 dcMem 4 0 (.option dcU32) []
        [.downcast 1, .field 0 dcU32] = .ok (dcU32, 4) :=
  rfl

/-- Guard `step_v2_downcast_bool_unit`: `Option<bool>` keeps its payload in
the niche at offset 0, not after a tag, and is unsupported. -/
theorem refute_step_v2_downcast_bool_unit :
    projectMemoryPlaceV2 dcMem 6 0 (.option .bool) []
        [.downcast 1, .field 0 .bool] = .error .unsupported :=
  rfl

/-- Guard `step_v2_downcast_vec_zst`: in-memory payload projection of
`Option<Vec<()>>` remains conservatively unsupported. -/
theorem refute_step_v2_downcast_vec_zst :
    projectMemoryPlaceV2 dcMem 7 0 (.option (.vec .unit)) []
        [.downcast 1, .field 0 (.vec .unit)] = .error .unsupported :=
  rfl

/-- Guard `step_v2_downcast_field_ty`: the downcast field type must be the
payload type. -/
theorem refute_step_v2_downcast_field_ty :
    projectMemoryPlaceV2 dcMem 4 0 (.option dcU32) []
        [.downcast 1, .field 0 dcU8] = .error .unsupported :=
  rfl

/-- A struct whose only field, at offset 0, is an `Option<u32>`, so that
`dcMem`'s allocations 4 and 5 also hold one. -/
noncomputable def dcOptStruct : MirTy :=
  .struct_ ⟨77, 8, 2, [0]⟩ [.option dcU32]

/-- Guards `step_v2_read_indirect_downcast` and
`step_v2_read_indirect_field_downcast`: a promoted (`.indirect`) local reads
an `Option` payload through `as Some`, directly or below a struct field, and
the payload of an in-memory `None` is `.undefined`. -/
theorem refute_step_v2_read_indirect_downcast :
    readPlaceV2 [.unit, .option dcU32] [.immediate none, .indirect ⟨4, 0⟩]
        dcMem false
        { localId := 1, projection := [.downcast 1, .field 0 dcU32] } =
      .ok (dcU32, some (dcU32Val 7), [.immediate none, .indirect ⟨4, 0⟩],
        dcMem) ∧
    readPlaceV2 [.unit, .option dcU32] [.immediate none, .indirect ⟨5, 0⟩]
        dcMem false
        { localId := 1, projection := [.downcast 1, .field 0 dcU32] } =
      .error .undefined ∧
    readPlaceV2 [.unit, dcOptStruct] [.immediate none, .indirect ⟨4, 0⟩]
        dcMem false { localId := 1, projection :=
          [.field 0 (.option dcU32), .downcast 1, .field 0 dcU32] } =
      .ok (dcU32, some (dcU32Val 7), [.immediate none, .indirect ⟨4, 0⟩],
        dcMem) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_downcast_read_place`: reading `((*r) as Some).0` reads the
payload of the `Option` that `r` points at. -/
theorem refute_step_v2_downcast_read_place :
    readDerefProjectedV2 [] dcMem true (.option dcU32)
        (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
        [.downcast 1, .field 0 dcU32] =
      .ok (dcU32, some (dcU32Val 7), [], dcMem) :=
  rfl

/-- Guard `step_v2_move_option_downcast_indirect`: moving out of `(x as Some).0`
when `x` lives in memory (`.indirect`) faults with `.unsupported` instead of
leaving a live copy behind in memory. -/
theorem refute_step_v2_move_option_downcast_indirect :
    readPlaceV2 [.option (.box dcU8)] [.indirect ⟨1, 0⟩] dcMem true
        ⟨0, [.downcast 1, .field 0 (.box dcU8)]⟩ =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_ptr_offset_neg_underflow`: negative `evalPtrOffsetV2`
stepping before byte `0` of a live allocation (`offset = 1`, `count = -2`)
faults with `.undefined` instead of silently saturating `1 - 2 = 0`. -/
theorem refute_step_v2_ptr_offset_neg_underflow :
    evalPtrOffsetV2 (v2MemOf v2MutInit4Alloc) 1 ⟨some 1, 1, .isize⟩
      (v2IsizeBits (Nat.pow 2 64 - 2)) = .error .undefined :=
  rfl

/-- Guard `step_v2_ptr_offset_neg_start_oob`: negative `evalPtrOffsetV2`
starting past the end of a live 4-byte allocation (`offset = 6`, `count = -1`)
faults with `.undefined` even though `delta <= offset`. -/
theorem refute_step_v2_ptr_offset_neg_start_oob :
    evalPtrOffsetV2 (v2MemOf v2MutInit4Alloc) 1 ⟨some 1, 6, .isize⟩
      (v2IsizeBits (Nat.pow 2 64 - 1)) = .error .undefined :=
  rfl

/-- Guard `step_v2_ptr_offset_neg_null`: negative `evalPtrOffsetV2` on a
provenance-free pointer faults with `.undefined`. -/
theorem refute_step_v2_ptr_offset_neg_null :
    evalPtrOffsetV2 MemoryState.empty 1 ⟨none, 8, .isize⟩
      (v2IsizeBits (Nat.pow 2 64 - 1)) = .error .undefined :=
  rfl

/-- Guard `step_v2_ptr_offset_neg_dead_alloc`: negative `evalPtrOffsetV2` on a
deallocated (`live = false`) allocation faults with `.undefined`. -/
theorem refute_step_v2_ptr_offset_neg_dead_alloc :
    evalPtrOffsetV2 (v2MemOf v2DeadAlloc) 1 ⟨some 1, 2, .isize⟩
      (v2IsizeBits (Nat.pow 2 64 - 1)) = .error .undefined :=
  rfl

/-- Guard `step_v2_read_no_prov_non_zst`: dereferencing a provenance-free
(`IntToPtr`) `*const u8` at non-null aligned address `8` faults with
`.undefined` because `u8` is non-zero-sized. -/
theorem refute_step_v2_read_no_prov_non_zst :
    (match readPlaceV2
        [.unit, .rawPtr .shared u8Ty]
        [.immediate (some .unit), .immediate (some (.ptr ⟨none, 8, .isize⟩))]
        MemoryState.empty
        false
        ⟨1, [.deref]⟩ with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- `#[repr(C)] struct S1 { x: u64, z: () }` (`size = 8`, `z` at offset `8`). -/
private noncomputable def zstTrailingS1Ty : MirTy :=
  .struct_ ⟨201, 8, 3, [0, 8]⟩ [.int .i64 false, .unit]

/-- `#[repr(C)] struct S2 { x: u64, y: u64, z: () }` (`size = 16`, `z` at
offset `16`). -/
private noncomputable def zstTrailingS2Ty : MirTy :=
  .struct_ ⟨202, 16, 3, [0, 8, 16]⟩ [.int .i64 false, .int .i64 false, .unit]

/-- `#[repr(C)] struct S0 { z: (), x: u64 }` (`size = 8`, `z` at offset `0`). -/
private noncomputable def zstLeadingS0Ty : MirTy :=
  .struct_ ⟨203, 8, 3, [0, 0]⟩ [.unit, .int .i64 false]

/-- `enum SingleZst { A(()) }` (1-variant zero-sized payload enum). -/
private noncomputable def zstSingleEnumTy : MirTy :=
  .adtEnum ⟨204, 0, 0, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨205, 0, 0, [0]⟩ [.unit]]

/-- `#[repr(C)] struct SE1 { x: u64, e: SingleZst }` (`e` at offset `8`). -/
private noncomputable def zstTrailingEnumSE1Ty : MirTy :=
  .struct_ ⟨206, 8, 3, [0, 8]⟩ [.int .i64 false, zstSingleEnumTy]

/-- `#[repr(C)] struct SE2 { x: u64, y: u64, e: SingleZst }` (`e` at offset
`16`). -/
private noncomputable def zstTrailingEnumSE2Ty : MirTy :=
  .struct_ ⟨207, 16, 3, [0, 8, 16]⟩
    [.int .i64 false, .int .i64 false, zstSingleEnumTy]

/-- `#[repr(C)] struct SE0 { e: SingleZst, x: u64 }` (`e` at offset `0`). -/
private noncomputable def zstLeadingEnumSE0Ty : MirTy :=
  .struct_ ⟨208, 8, 3, [0, 0]⟩ [zstSingleEnumTy, .int .i64 false]

/-- 8-byte aligned allocation `1` with liveness `live`. -/
private noncomputable def zstTestMem (live : Bool) : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 3
      mutability := .shared
      bytes := [
        .init 0 none, .init 0 none, .init 0 none, .init 0 none,
        .init 0 none, .init 0 none, .init 0 none, .init 0 none
      ]
      live := live
    }], nextAllocId := 2 }

/-- Guard `step_v2_read_deref_proj_no_prov_nonzero_zst`: reading a trailing
zero-sized field `(*p).z` (`subOff = 8`) through a provenance-free aligned
raw pointer (`8usize as *const S1`) faults with `.undefined`, while reading a
zero-offset zero-sized field `(*p).z` (`subOff = 0`) still succeeds. -/
theorem refute_step_v2_read_deref_proj_no_prov_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨none, 8, .isize⟩))]
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS1Ty] locals
        MemoryState.empty false
        { localId := 1, projection := [.deref, .field 1 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstLeadingS0Ty] locals
        MemoryState.empty false
        { localId := 1, projection := [.deref, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_read_deref_proj_dangling_nonzero_zst`: reading a trailing
zero-sized field `(*p).z` (`subOff = 8`) through a dangling raw pointer after
`StorageDead` faults with `.undefined`, while the same read on a live
allocation and a zero-offset zero-sized read (`subOff = 0`) on the dangling
allocation both succeed. -/
theorem refute_step_v2_read_deref_proj_dangling_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let deadMem := zstTestMem false
    let liveMem := zstTestMem true
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS1Ty] locals
        deadMem false
        { localId := 1, projection := [.deref, .field 1 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS1Ty] locals
        liveMem false
        { localId := 1, projection := [.deref, .field 1 .unit] } =
      .ok (.unit, some .unit, locals, liveMem) ∧
    readPlaceV2 [.unit, .rawPtr .shared zstLeadingS0Ty] locals
        deadMem false
        { localId := 1, projection := [.deref, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, deadMem) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_read_deref_proj_oob_nonzero_zst`: reading a trailing
zero-sized field `(*p).z` (`subOff = 16`) through an out-of-bounds raw pointer
pointing at an 8-byte live allocation (`(&raw const a_u64) as *const S2`)
faults with `.undefined`, while an in-bounds `subOff = 8` read succeeds. -/
theorem refute_step_v2_read_deref_proj_oob_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let liveMem := zstTestMem true
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS2Ty] locals
        liveMem false
        { localId := 1, projection := [.deref, .field 2 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS1Ty] locals
        liveMem false
        { localId := 1, projection := [.deref, .field 1 .unit] } =
      .ok (.unit, some .unit, locals, liveMem) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_read_deref_proj_downcast_dangling_nonzero_zst`: downcasting
and reading a trailing zero-sized 1-variant enum field `((*p).e as A).0`
(`subOff = 8`) through a dangling raw pointer faults with `.undefined`, while
the same read on a live allocation and a zero-offset downcast (`subOff = 0`)
on the dangling allocation succeed. -/
theorem refute_step_v2_read_deref_proj_downcast_dangling_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let deadMem := zstTestMem false
    let liveMem := zstTestMem true
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingEnumSE1Ty] locals
        deadMem false
        { localId := 1,
          projection := [.deref, .field 1 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingEnumSE1Ty] locals
        liveMem false
        { localId := 1,
          projection := [.deref, .field 1 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, liveMem) ∧
    readPlaceV2 [.unit, .rawPtr .shared zstLeadingEnumSE0Ty] locals
        deadMem false
        { localId := 1,
          projection := [.deref, .field 0 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, deadMem) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_read_deref_proj_downcast_oob_nonzero_zst`: downcasting and
reading a trailing zero-sized 1-variant enum field `((*p).e as A).0`
(`subOff = 16 > 8`) through an out-of-bounds raw pointer faults with
`.undefined`, while an in-bounds `subOff = 8` downcast read succeeds. -/
theorem refute_step_v2_read_deref_proj_downcast_oob_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let liveMem := zstTestMem true
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingEnumSE2Ty] locals
        liveMem false
        { localId := 1,
          projection := [.deref, .field 2 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingEnumSE1Ty] locals
        liveMem false
        { localId := 1,
          projection := [.deref, .field 1 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, liveMem) :=
  ⟨rfl, rfl⟩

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

/-- Guard `step_v2_adt_downcast_variant`: the field of a variant other than
the one an immediate value holds is `.undefined`. -/
theorem refute_step_v2_adt_downcast_variant :
    projectValFieldV2 seETy (.adtVal 1 (.tuple [seU16 4]))
        [.downcast 0, .field 0 (.int .i32 false)] = .error .undefined ∧
    projectValFieldV2 seETy (.adtVal 1 (.tuple [seU16 4]))
        [.downcast 1, .field 0 (.int .i16 false)] =
      .ok (.int .i16 false, seU16 4) :=
  ⟨rfl, rfl⟩

/-- Allocation 1 holds `E::B(4)`, aligned to 4. -/
noncomputable def seMem : MemoryState := {
  allocations := [dcAlloc 1 2 seETy (.adtVal 1 (.tuple [seU16 4]))]
  nextAllocId := 2
}

/-- Guard `step_v2_adt_mem_downcast_variant`: in memory too, the field of a
variant the enum does not hold is `.undefined`; the field of the variant it
holds is at its offset in the enum. -/
theorem refute_step_v2_adt_mem_downcast_variant :
    projectMemoryPlaceV2 seMem 1 0 seETy []
        [.downcast 0, .field 0 (.int .i32 false)] = .error .undefined ∧
    projectMemoryPlaceV2 seMem 1 0 seETy []
        [.downcast 1, .field 0 (.int .i16 false)] = .ok (.int .i16 false, 2) :=
  ⟨rfl, rfl⟩

/-- A `u8` value. -/
noncomputable def srU8 (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- The definition of `enum T { Leaf(u8), Node(Box<T>) }` with layout id 5, a
direct `u8` tag at 0, and back edge `.recSelf i`. -/
noncomputable def srDefn (i : Nat) : MirTy :=
  .adtEnum ⟨5, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨51, 16, 3, [1]⟩ [.int .i8 false],
     .struct_ ⟨52, 16, 3, [8]⟩ [.box (.recSelf i)]]

/-- The closed recursive payload enum `T`. -/
noncomputable def srTy : MirTy := .recAdt 5 (srDefn 5)

/-- Allocation 1 holds `T::Leaf(7)`, aligned to 8. -/
noncomputable def srMem : MemoryState := {
  allocations := [dcAlloc 1 3 srTy (.adtVal 0 (.tuple [srU8 7]))]
  nextAllocId := 2
}

/-- Guards `step_v2_adt_rec_downcast` and `step_v2_adt_rec_mem_downcast`: the
field of the variant a recursive payload enum holds is readable, immediately
and in memory (at offset 1). -/
theorem refute_step_v2_adt_rec_downcast :
    projectValFieldV2 srTy (.adtVal 0 (.tuple [srU8 7]))
        [.downcast 0, .field 0 (.int .i8 false)] = .ok (.int .i8 false, srU8 7) ∧
    projectMemoryPlaceV2 srMem 1 0 srTy []
        [.downcast 0, .field 0 (.int .i8 false)] = .ok (.int .i8 false, 1) :=
  ⟨rfl, rfl⟩

/-- Non-heap single-field vs two-field payload enum for downcast-move guards:
variant 0 has one `u8` field; variant 1 has two `u8` fields. -/
noncomputable def dmPlainEnumTy : MirTy :=
  .adtEnum ⟨91, 4, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨92, 4, 0, [1]⟩ [.int .i8 false],
     .struct_ ⟨93, 4, 0, [1, 2]⟩ [.int .i8 false, .int .i8 false]]

/-- Heap-owning single-field payload enum for downcast-move and rodata-const
guards. -/
noncomputable def dmHeapEnumTy : MirTy :=
  .adtEnum ⟨94, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨95, 16, 3, [1]⟩ [.int .i8 false],
     .struct_ ⟨96, 16, 3, [8]⟩ [.box (.int .i8 false)]]

/-- Guard `step_v2_adt_move_downcast_single_field_only`: moving out of an
immediate payload enum local succeeds for a single-field variant (including on
a heap-owning enum, recording `.movedEnumDiscr`), but fails closed with
`.unsupported` when the variant has more than one field. -/
theorem refute_step_v2_adt_move_downcast_guards :
    (readPlaceV2 [.unit, dmPlainEnumTy]
        [.immediate none, .immediate (some (.adtVal 0 (.tuple [srU8 7])))]
        MemoryState.empty true
        ⟨1, [.downcast 0, .field 0 (.int .i8 false)]⟩).map (·.2.1) =
      .ok (some (srU8 7)) ∧
    (readPlaceV2 [.unit, dmHeapEnumTy]
        [.immediate none, .immediate (some (.adtVal 0 (.tuple [srU8 7])))]
        MemoryState.empty true
        ⟨1, [.downcast 0, .field 0 (.int .i8 false)]⟩).map (·.2.1) =
      .ok (some (srU8 7)) ∧
    readPlaceV2 [.unit, dmPlainEnumTy]
        [.immediate none,
         .immediate (some (.adtVal 1 (.tuple [srU8 7, srU8 9])))]
        MemoryState.empty true
        ⟨1, [.downcast 1, .field 0 (.int .i8 false)]⟩ =
      .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Local drop/move fixtures for direct `readPlaceV2` refutations (decoupled
from `Step.RvaluesV2` / `Step.CallsTermV2` / `Boundary`). -/
private noncomputable def plDropU8 : MirTy := .int .i8 false
private noncomputable def plDropVec1 : Val := .vec ⟨some 1, 0, .isize⟩ 2 2
private noncomputable def plDropMem : MemoryState :=
  { nextAllocId := 5
    allocations := [
      { allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [.init 10 none, .init 20 none], live := true },
      { allocId := 2, alignLog2 := 0, mutability := .mut,
        bytes := [.init 30 none], live := true },
      { allocId := 3, alignLog2 := 0, mutability := .mut,
        bytes := [.init 40 none], live := true }
    ] }
private noncomputable def plStructTy : MirTy :=
  .struct_ ⟨90, 32, 3, [0, 24]⟩ [.vec plDropU8, .int .i32 false]
private noncomputable def plOuterTy : MirTy :=
  .struct_ ⟨92, 40, 3, [32, 0]⟩ [.int .i8 false, plStructTy]
private noncomputable def plSVal : Val :=
  .tuple [plDropVec1, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩]
private noncomputable def plOptVecTy : MirTy := .option (.vec plDropU8)
private noncomputable def plVariantStructTy : MirTy :=
  .struct_ ⟨93, 32, 3, [0, 24]⟩ [plOptVecTy, .int .i32 false]
private noncomputable def plVariantPayload : Place :=
  ⟨1, [.field 0 plOptVecTy, .downcast 1, .field 0 (.vec plDropU8)]⟩

/-- Guards `step_v2_move_local_field` and
`step_v2_move_local_keeps_promotion`: moving `_1.0` out of a local `S`
promotes `_1` to its stack allocation (`5`) and returns the `Vec`. -/
theorem refute_step_v2_move_local_field :
    (match readPlaceV2 [.unit, plStructTy, .vec plDropU8]
        [.immediate none, .immediate (some plSVal), .immediate none]
        plDropMem true ⟨1, [.field 0 (.vec plDropU8)]⟩ with
     | .ok (ty, ov, locals1, _) =>
       Except.ok (ty, ov, Trusted.MirSemantics.getElem? locals1 1)
     | .error k => Except.error k) =
      Except.ok (.vec plDropU8, some plDropVec1, some (.indirect ⟨5, 0⟩)) :=
  rfl

/-- Guards `step_v2_move_local_deinit` and `step_v2_move_local_downcast_only`:
moving `_1.0` deinitializes the field in memory, so a second move of `_1.0`
faults with `.undefined` rather than duplicating the `Vec`. -/
theorem refute_step_v2_move_local_deinit :
    (match readPlaceV2 [.unit, plStructTy, .vec plDropU8]
        [.immediate none, .immediate (some plSVal), .immediate none]
        plDropMem true ⟨1, [.field 0 (.vec plDropU8)]⟩ with
     | .ok (_, _, locals1, mem1) =>
       match readPlaceV2 [.unit, plStructTy, .vec plDropU8]
           locals1 mem1 true ⟨1, [.field 0 (.vec plDropU8)]⟩ with
       | .ok _ => Except.ok ()
       | .error k => Except.error k
     | .error k => Except.error k) = Except.error .undefined :=
  rfl

/-- Guard `step_v2_move_local_nested`: moving `(_1.1).0` out of a nested
struct local promotes `_1` and returns the inner `Vec`. -/
theorem refute_step_v2_move_local_nested :
    (match readPlaceV2 [.unit, plOuterTy, .vec plDropU8]
        [.immediate none,
         .immediate (some (.tuple [.scalar ⟨.i8, false, 0⟩, plSVal])),
         .immediate none]
        plDropMem true ⟨1, [.field 1 plStructTy, .field 0 (.vec plDropU8)]⟩ with
     | .ok (ty, ov, locals1, _) =>
       Except.ok (ty, ov, Trusted.MirSemantics.getElem? locals1 1)
     | .error k => Except.error k) =
      Except.ok (.vec plDropU8, some plDropVec1, some (.indirect ⟨5, 0⟩)) :=
  rfl

/-- Guard `step_v2_move_local_downcast_keeps_bytes`: moving
`(_1.0 as Some).0` out leaves `o`'s bytes in place, so reading `_1.0`
afterwards is well-defined and still yields `Some`. -/
theorem refute_step_v2_move_local_downcast_keeps_bytes :
    let tys : List MirTy := [.unit, plVariantStructTy, .vec plDropU8]
    let locs : List LocalSlot :=
      [.immediate none,
       .immediate (some (.tuple [.optionVal (some plDropVec1),
         .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩])),
       .immediate none]
    (match readPlaceV2 tys locs plDropMem true plVariantPayload with
     | .ok (_, _, locals1, mem1) =>
       match readPlaceV2 tys locals1 mem1 false ⟨1, [.field 0 plOptVecTy]⟩ with
       | .ok (ty, ov, _, _) => Except.ok (ty, ov)
       | .error k => Except.error k
     | .error k => Except.error k) =
      Except.ok (plOptVecTy, some (.optionVal (some plDropVec1))) :=
  rfl

/-- The `u8` value `n`. -/
noncomputable def mtU8 (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- `(u8, Option<u8>)`. -/
noncomputable def mtOptTy : MirTy :=
  .tuple [.int .i8 false, .option (.int .i8 false)]

/-- `((u8, u8), u8)`. -/
noncomputable def mtNestTy : MirTy :=
  .tuple [.tuple [.int .i8 false, .int .i8 false], .int .i8 false]

/-- `(u8, Option<[u8; 2]>)`. -/
noncomputable def mtArrTy : MirTy :=
  .tuple [.int .i8 false, .option (.array (.int .i8 false) 2)]

/-- Locals `_0 = ()` and `_1 = v`. -/
noncomputable def mtLocals (v : Val) : List LocalSlot :=
  [.immediate (some .unit), .immediate (some v)]

/-- The variant-field path `(_1.1 as Some).0` of `mtOptTy`, with field `1`
typed `ty1`. -/
noncomputable def mtSomePath (ty1 : MirTy) : Place :=
  { localId := 1,
    projection := [.field 1 ty1, .downcast 1, .field 0 (.int .i8 false)] }

/-- Guard `step_v2_move_tuple_dispatch`: `move ((_1.1 as Some).0)` out of a
tuple local returns the payload. A tuple cannot move to memory, so routing
the move to `moveLocalPlaceV2` would refuse it. -/
theorem refute_step_v2_move_tuple_dispatch :
    readPlaceV2 [.unit, mtOptTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))]))
        MemoryState.empty true (mtSomePath (.option (.int .i8 false))) =
      .ok (.int .i8 false, some (mtU8 5),
        mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))]),
        MemoryState.empty) :=
  rfl

/-- Guard `step_v2_move_tuple_downcast_keeps`: a move through a variant
leaves the tuple as it was (the copy-move reading of `moveLocalPlaceV2`), so
the field enclosing the enum stays readable. Moving the payload of `None`
faults with `.undefined`. -/
theorem refute_step_v2_move_tuple_downcast_keeps :
    (match readPlaceV2 [.unit, mtOptTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))]))
        MemoryState.empty true (mtSomePath (.option (.int .i8 false))) with
     | .ok (_, _, locals1, _) =>
       locals1 = mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))])
     | .error _ => False) ∧
    (match readPlaceV2 [.unit, mtOptTy]
        (mtLocals (.tuple [mtU8 3, .optionVal none]))
        MemoryState.empty true (mtSomePath (.option (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  ⟨rfl, trivial⟩

/-- Guard `step_v2_move_tuple_requires_downcast`: `move ((_1.0).1)` without a
variant downcast fails closed with `.unsupported` instead of deinitializing
the whole field `_1.0` and falsely faulting sibling sub-fields as
`.undefined`. -/
theorem refute_step_v2_move_tuple_requires_downcast :
    (match readPlaceV2 [.unit, mtNestTy]
        (mtLocals (.tuple [.tuple [mtU8 1, mtU8 2], mtU8 3]))
        MemoryState.empty true
        { localId := 1,
          projection := [.field 0 (.tuple [.int .i8 false, .int .i8 false]),
            .field 1 (.int .i8 false)] } with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_move_tuple_field_or_downcast`: a nested tuple move through
a constant index (`move (((_1.1 as Some).0)[0])`) is not modeled and fails
closed even when the path contains a downcast. -/
theorem refute_step_v2_move_tuple_field_or_downcast :
    (match readPlaceV2 [.unit, mtArrTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some (.array [mtU8 1, mtU8 2]))]))
        MemoryState.empty true
        { localId := 1,
          projection := [.field 1 (.option (.array (.int .i8 false) 2)),
            .downcast 1, .field 0 (.array (.int .i8 false) 2),
            .constantIndex 0 2 false] } with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_move_tuple_field_type`: a path whose field `1` is typed
`u16`, not the tuple's `Option<u8>`, is refused. -/
theorem refute_step_v2_move_tuple_field_type :
    (match readPlaceV2 [.unit, mtOptTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))]))
        MemoryState.empty true (mtSomePath (.int .i16 false)) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Recursive payload enum `{ Empty, Rec(Box<Self>) }` used for `.rodata`
active-variant and raw-pointer refutation guards. -/
noncomputable def rodataRecAdtTy : MirTy :=
  .recAdt 900
    (.adtEnum
      ⟨900, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
      [.struct_ ⟨901, 16, 3, []⟩ [],
       .struct_ ⟨902, 16, 3, [8]⟩ [.box (.recSelf 900)]])

/-- Guard `step_v2_rodata_adt_active_variant_data_only`:
`rodataAdtVariantDataOkV2` rejects a recursive enum whose active variant owns
a `Box<Self>`. -/
theorem refute_step_v2_rodata_adt_active_variant_data_only :
    rodataAdtVariantDataOkV2 rodataRecAdtTy
        (.init 1 none :: List.replicate 7 .uninit ++
         [.init 8 none, .init 0 none, .init 0 none, .init 0 none,
          .init 0 none, .init 0 none, .init 0 none, .init 0 none]) = false :=
  rfl

/-- Canary: a heap-free non-recursive payload enum constant whose active
variant holds an `Option<u32>` (`Result<Option<u32>, ()>::Ok(Some(5))`) is
admitted by `rodataAdtVariantDataOkV2` (end-to-end `evalOperandToSlotV2`
decoding is checked in `StepRvaluesRefutations.lean` by
`canary_rodata_adt_option_field_admitted_decode`). -/
theorem canary_rodata_adt_option_field_admitted :
    let resOptTy : MirTy :=
      .adtEnum
        ⟨920, 12, 2, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
        [.struct_ ⟨921, 12, 2, [4]⟩ [.option (.int .i32 false)],
         .struct_ ⟨922, 12, 2, []⟩ []]
    rodataAdtVariantDataOkV2 resOptTy
        [.init 0 none, .uninit, .uninit, .uninit,
         .init 1 none, .init 0 none, .init 0 none, .init 0 none,
         .init 5 none, .init 0 none, .init 0 none, .init 0 none] = true :=
  rfl

/-- Guard `step_v2_rodata_ref_pointee_ok`: evaluating a `.rodataRef` shared
reference to a recursive enum whose active variant owns a `Box<Self>` fails
closed with `.error .unsupported`. -/
theorem refute_step_v2_rodata_ref_pointee_ok :
    (match evalRodataRefConstV2
        (.ref .shared rodataRecAdtTy)
        (.init 1 :: List.replicate 7 .uninit ++
         [.init 8, .init 0, .init 0, .init 0,
          .init 0, .init 0, .init 0, .init 0])
        3 0 none
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_raw_ptr_data_ty_only`: evaluating a `.rodataRef`
raw pointer to a recursive enum fails closed with `.error .unsupported` even
when the active variant is heap-free. -/
theorem refute_step_v2_rodata_raw_ptr_data_ty_only :
    (match evalRodataRefConstV2
        (.rawPtr .shared rodataRecAdtTy)
        (.init 0 :: List.replicate 15 .uninit)
        3 0 none
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-! ### Discriminant-only moved immediate enums (`LocalSlot.movedEnumDiscr`) -/

/-- Minimal 2-variant direct-tag payload enum `Result<u32, u8>` with
discriminants `0` (`Ok`) and `1` (`Err`). -/
private noncomputable def plMedAdtTy : MirTy :=
  .adtEnum ⟨91, 8, 2, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨910, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨911, 8, 2, [4]⟩ [.int .i8 false]]

/-- Minimal `Option<u32>` type for downcast-move tests. -/
private noncomputable def plMedOptTy : MirTy := .option (.int .i32 false)

/-- Local list `[isize, Option<u32>, Result<u32, u8>]`. -/
private noncomputable def plMedBodyLocals : List MirTy :=
  [.int .isize true, plMedOptTy, plMedAdtTy]

/-- Value `Some(42_u32)` for `plMedOptTy`. -/
private noncomputable def plMedSomeVal : Val :=
  .optionVal (some (.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩))

/-- Value `Ok(42_u32)` (variant `0`) for `plMedAdtTy`. -/
private noncomputable def plMedOkVal : Val :=
  .adtVal 0 (.tuple [.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩])

/-- Slots with `_1 = .movedEnumDiscr 1` and `_2 = .movedEnumDiscr 0`. -/
private noncomputable def plMedMovedLocals : List LocalSlot :=
  [.immediate none, .movedEnumDiscr 1, .movedEnumDiscr 0]

/-- Guard `step_v2_moved_enum_discr_records_variant`: moving a variant field out
of an immediate `Option` or payload enum records `.movedEnumDiscr vi` instead of
clearing the local to `liveUninitSlot`. -/
theorem refute_step_v2_moved_enum_discr_records_variant :
    readPlaceV2 plMedBodyLocals
        [.immediate none, .immediate (some plMedSomeVal), .immediate (some plMedOkVal)]
        MemoryState.empty true ⟨1, [.downcast 1, .field 0 (.int .i32 false)]⟩ =
      .ok (.int .i32 false, some (.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩),
        [.immediate none, .movedEnumDiscr 1, .immediate (some plMedOkVal)],
        MemoryState.empty) ∧
    readPlaceV2 plMedBodyLocals
        [.immediate none, .immediate (some plMedSomeVal), .immediate (some plMedOkVal)]
        MemoryState.empty true ⟨2, [.downcast 0, .field 0 (.int .i32 false)]⟩ =
      .ok (.int .i32 false, some (.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩),
        [.immediate none, .immediate (some plMedSomeVal), .movedEnumDiscr 0],
        MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_moved_enum_discr_whole_read_ub` and
`step_v2_moved_enum_discr_downcast_reread_ub`: after a downcast move leaves
`.movedEnumDiscr vi`, any second read or move of the moved variant field or of
the whole local faults with `.undefined` (preventing double-move / aliasing). -/
theorem refute_step_v2_moved_enum_discr_no_reread :
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty false ⟨1, []⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty true ⟨1, []⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty false
        ⟨1, [.downcast 1, .field 0 (.int .i32 false)]⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty true
        ⟨1, [.downcast 1, .field 0 (.int .i32 false)]⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty false
        ⟨2, [.downcast 0, .field 0 (.int .i32 false)]⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty true
        ⟨2, [.downcast 0, .field 0 (.int .i32 false)]⟩ =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def tbProvIndexAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 3
    mutability := .mut
    bytes := List.replicate 8 (AllocByte.init 0 (some 1))
    live := true }

private noncomputable def tbProvIndexState : StateTb :=
  { frames := []
    nextFrameId := 2
    nextTag := 2
    tbState :=
      miriInitAllocTree
        { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
        1 1 8
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 2, allocations := [tbProvIndexAlloc] } }

/-- Guard `tb_index_proj_rejects_prov`: `tbTouchIndexProjs` rejects an indirect
`usize` index local carrying pointer provenance with `.error .unsupported`. -/
theorem refute_tb_index_proj_rejects_prov :
    tbTouchIndexProjs [.int .isize false] [.indirect ⟨1, 0⟩] tbProvIndexState
        [.index 0] =
      .error .unsupported :=
  rfl

private def tbProvOptAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 1 (some 1), AllocByte.init 7 none]
    live := true }

private noncomputable def tbProvOptState : StateTb :=
  { frames := []
    nextFrameId := 2
    nextTag := 2
    tbState :=
      miriInitAllocTree
        { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
        1 1 2
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 2, allocations := [tbProvOptAlloc] } }

/-- Guard `tb_downcast_rejects_prov`: `projectMemoryPlaceTb` rejects an
indirect `Option` downcast whose tag byte carries pointer provenance with
`.error .unsupported`. -/
theorem refute_tb_downcast_rejects_prov :
    projectMemoryPlaceTb tbProvOptState 1 (some 1) 0
        (.option (.int .i8 false)) []
        [.downcast 1, .field 0 (.int .i8 false)] =
      .error .unsupported :=
  rfl

private def tbMoveDeinitAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 7 none]
    live := true }

private noncomputable def tbMoveDeinitState : StateTb :=
  { frames := []
    nextFrameId := 2
    nextTag := 3
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0
          size := 1
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .reservedFrz false, accessed := true, sifa := .none } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 2, allocations := [tbMoveDeinitAlloc] } }

/-- Guard `tb_move_deinit_writes`: moving out of an `.indirect` local emits a
Tree Borrows `.write` access for deinitialization, trapping foreign-write UB on
a protected `.reservedFrz false` child tag. -/
theorem refute_tb_move_deinit_writes :
    readPlaceTb [.int .i8 false] [.indirect ⟨1, 0⟩] [.none] tbMoveDeinitState
        true ⟨0, []⟩ =
      .error .undefined :=
  rfl

/-- Guard `tb_union_field_read_rejects_int_pun`: reading the `usize` field of a
pointer-bearing union `union { p: *mut u8, n: usize }` whose bytes hold a
pointer fails closed with `.unsupported` rather than stripping the pointer's
provenance, while reading the pointer field decodes the pointer. -/
theorem refute_tb_union_field_read_rejects_int_pun :
    let ptrU8 : MirTy := .rawPtr .mut (.int .i8 false)
    let u : MirTy := .union_ ⟨70, 8, 3, [0, 0]⟩ [ptrU8, .int .isize false]
    let ptrBytes : List AllocByte := List.replicate 8 (AllocByte.init 0 (some 1))
    projectOneElemV2 u (.bytes ptrBytes) (.field 1 (.int .isize false)) =
      .error .unsupported ∧
    projectOneElemV2 u (.bytes ptrBytes) (.field 0 ptrU8) =
      .ok (ptrU8, .ptr ⟨some 1, 0, .isize⟩) :=
  ⟨rfl, rfl⟩

end GuardMutation
