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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.TreeBorrows
public import Trusted.MirSemantics.Boundary
public import Anneal.MirWp.TbFraming
public import Trusted.Framework.Instances
public import Trusted.Framework.Bridge

public section

/-!
# D3-A Ring-0 Tree Borrows Promotion Canaries (`Anneal.MiriTreeBorrows.D3ACanaries`)

End-to-end concrete verification and explicit failing negative-control canaries
exercising `Trusted.MirSemantics` (`Memory`/`State`/`Step`/`TreeBorrows`) and
`Trusted.Framework.MirProfileV3Tb` (`mirProfileVersion = 3`):

1. **Framework & Static Admission (`canary_d3a_framework_profile_v3_tb`)**:
   `MirProfileV3Tb` admits mixed `&mut` + raw-pointer bodies
   (`BodyStaticAdmittedTb = true`) that Profile v2 rejects
   (`BodyStaticAdmittedV2 = false`), selects via `mirEnvelopeModel`, and
   honestly retains `DisclosedGap.callerRawPtrAliasing "mir_profile_v3_tb"` on
   raw-pointer bodies until caller-side provenance narrowing is modeled.
2. **`Unalign::update` Slow & Fast Paths (`canary_d3a_unalign_update_*`)**:
   Hand-built Lean MIR models (since `extract.rs` keeps `impl Drop` and
   raw-pointer struct lowering fail-closed for now) exercising mixed
   `&mut Unalign<u64>`, `&raw const (*_1)`, `&raw mut (*_1)`,
   `WriteBackOnDrop` stack promotion persisting `MemPtrTag` into `memTags`,
   intra-crate `Drop::drop` call recovering provenance tags from memory and
   writing back under the active `FnEntry` protector, the `align_of::<T>() == 1`
   `Unalign<u8>` fast path, plus an explicit failing conflicting-borrow negative
   control (`.fault .undefined`).
3. **`split_at_unchecked` (`canary_d3a_split_at_unchecked_*`)**:
   Exercises `&[u8]` (`sliceGetUncheckedRangeTo` and
   `sliceGetUncheckedRangeFrom`), `&mut [u8]` (`sliceSplitAt .mut u8` with lazy
   outside disabling and disjoint writes), and an explicit failing overlapping
   slice negative control (`.fault .undefined`).
4. **`&dyn Tr`, `UnsafeCell`, & `!Unpin` (`canary_d3a_dyn_trait_*`)**:
   Exercises `&dyn NonImmutableTr` (`.cell`), `&dyn ImmutableTr`
   (`.frozen` read OK / write traps `.fault .undefined`), mixed
   `(u32, UnsafeCell<u32>)` freeze spans (interior write OK / frozen-field write
   traps `.fault .undefined`), and `!Unpin` `&mut` retag exemption (aliasing
   raw write succeeds for `!Unpin`, fails `.fault .undefined` for `Unpin`).
5. **`CopyForDeref` vs `UseRetag` (`canary_d3a_use_vs_useRetag`)**:
   Preserves tag identity on `.use` (`WithRetag::No`), while `.useRetag` creates
   a `.reservedFrz false` child invalidated by a sibling write (trapping
   `.fault .undefined`).

All proofs compile under `-DwarningAsError=true` and `leanchecker --fresh` with
zero `sorryAx`, zero `omega`, and zero `bv_decide`.
-/

namespace Anneal.MiriTreeBorrows.D3A

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp

/-- Little-endian 8-byte initialized allocation for a `u64` value `n`. -/
@[expose] def u64LeBytes (n : Nat) : List AllocByte :=
  let b0 := AllocByte.init (UInt8.ofNat (Nat.mod n 256)) none
  let b1 := AllocByte.init (UInt8.ofNat (Nat.mod (Nat.div n 256) 256)) none
  let b2 := AllocByte.init (UInt8.ofNat (Nat.mod (Nat.div n 65536) 256)) none
  let b3 := AllocByte.init (UInt8.ofNat (Nat.mod (Nat.div n 16777216) 256)) none
  let z := AllocByte.init 0 none
  [b0, b1, b2, b3, z, z, z, z]

@[expose] def u64Ty : MirTy := .int .i64 false
@[expose] def u32Ty : MirTy := .int .i32 false
@[expose] def u8Ty : MirTy := .int .i8 false
@[expose] def usizeTy : MirTy := .int .isize false

@[expose] def u64Val (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩
@[expose] def u32Val (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
@[expose] def u8Val (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩
@[expose] def usizeVal (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- `Unalign<u64>` struct descriptor (1 field: `u64` at offset `0`). -/
@[expose] def unalignU64Ty : MirTy :=
  .struct_ { id := 9001, size := 8, alignLog2 := 3, fieldOffsets := [0] } [u64Ty]

/-- `WriteBackOnDrop<u64>` struct descriptor (`copy : u64`,
`slf : *mut Unalign<u64>`). -/
@[expose] def writeBackU64Ty : MirTy :=
  .struct_
    { id := 9002, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
    [u64Ty, .rawPtr .mut unalignU64Ty]

/-- `Unalign<u8>` struct descriptor for `align_of::<T>() == 1` fast path. -/
@[expose] def unalignU8Ty : MirTy :=
  .struct_ { id := 9003, size := 1, alignLog2 := 0, fieldOffsets := [0] } [u8Ty]

/-- `(u32, UnsafeCell<u32>)` 8-byte struct model. -/
@[expose] def cellPairTy : MirTy :=
  .struct_ { id := 9004, size := 8, alignLog2 := 2, fieldOffsets := [0, 4] } [u32Ty, u32Ty]

-- ============================================================================
-- 1. Unalign::update (slow path + WriteBackOnDrop in memory + fast path)
-- ============================================================================

/-- `WriteBackOnDrop<u64>::drop(&mut self)`: reads `slf = (*_1).1` out of
stack memory (recovering its `MemPtrTag`), reads `copy = (*_1).0`, builds
`Unalign(copy)`, and writes `*slf = Unalign(copy)` under outer `FnEntry`. -/
@[expose] def writeBackDropBody : Body :=
  { argumentCount := 1
    isUnsafe := true
    identity := "zerocopy::wrappers::WriteBackOnDrop::<u64>::drop"
    locals := [
      .unit,
      .ref .mut writeBackU64Ty,
      .rawPtr .mut unalignU64Ty,
      u64Ty,
      unalignU64Ty
    ]
    basicBlocks := [{
      statements := [
        .assign ⟨2, []⟩ (.use (.copy ⟨1, [.deref, .field 1 (.rawPtr .mut unalignU64Ty)]⟩)),
        .assign ⟨3, []⟩ (.use (.copy ⟨1, [.deref, .field 0 u64Ty]⟩)),
        .assign ⟨4, []⟩ (.aggregateStruct unalignU64Ty [.copy ⟨3, []⟩]),
        .assign ⟨2, [.deref]⟩ (.use (.move ⟨4, []⟩)),
        .assign ⟨0, []⟩ (.aggregateTuple [])
      ]
      terminator := .return_
    }] }

/-- Safe caller wrapper for `WriteBackOnDrop::drop` so intra-crate `.call`
satisfies `bodyCallAdmittedTb` (`!isUnsafe`). -/
@[expose] def writeBackDropWrapperBody : Body :=
  { writeBackDropBody with isUnsafe := false }

/-- `Unalign<u64>::update(self: &mut Unalign<u64>, newVal: u64) -> u64` slow
path:
- `_3 = &raw const (*_1)` (`AddressOf` through `&mut`, mixing refs & raw ptrs)
- `_4 = Copy ((*_3).0)` (read original `42`)
- `_5 = &raw mut (*_1)`
- `_6 = WriteBackOnDrop { copy := _4, slf := _5 }`
- `_7 = &mut (_6.0)` (promotes `_6` to stack memory, persisting `_5` into
  `memTags`)
- `*_7 = Copy _2` (`newVal = 99`)
- `_8 = &mut _6`
- call `write_back_drop(move _8)` -> overwrites caller `Unalign<u64>` with `99`
- returns `_4` (`42`). -/
@[expose] def unalignUpdateSlowBody : Body :=
  { argumentCount := 2
    isUnsafe := true
    identity := "zerocopy::wrappers::Unalign::<u64>::update"
    locals := [
      u64Ty,                       -- _0 return old u64
      .ref .mut unalignU64Ty,      -- _1 self
      u64Ty,                       -- _2 newVal
      .rawPtr .shared unalignU64Ty,-- _3 &raw const (*_1)
      u64Ty,                       -- _4 old copy
      .rawPtr .mut unalignU64Ty,   -- _5 &raw mut (*_1)
      writeBackU64Ty,              -- _6 WriteBackOnDrop
      .ref .mut u64Ty,             -- _7 &mut (_6.0)
      .ref .mut writeBackU64Ty,    -- _8 &mut _6
      .unit                        -- _9 drop result
    ]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.addressOf .shared ⟨1, [.deref]⟩),
          .assign ⟨4, []⟩ (.use (.copy ⟨3, [.deref, .field 0 u64Ty]⟩)),
          .assign ⟨5, []⟩ (.addressOf .mut ⟨1, [.deref]⟩),
          .assign ⟨6, []⟩ (.aggregateStruct writeBackU64Ty [.copy ⟨4, []⟩, .copy ⟨5, []⟩]),
          .assign ⟨7, []⟩ (.ref .mut ⟨6, [.field 0 u64Ty]⟩),
          .assign ⟨7, [.deref]⟩ (.use (.copy ⟨2, []⟩)),
          .assign ⟨8, []⟩ (.ref .mut ⟨6, []⟩)
        ]
        terminator := .call 1 [.move ⟨8, []⟩] ⟨9, []⟩ (some 1) .continue_ },
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨4, []⟩))
        ]
        terminator := .return_ }
    ] }

@[expose] def unalignUpdateSlowProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [unalignUpdateSlowBody, writeBackDropWrapperBody] }

/-- Same slow body tagged with `mirProfileVersion := 2` to contrast Profile v2
rejection vs Profile v3 TB admission. -/
@[expose] def unalignUpdateV2Prog : Program :=
  { unalignUpdateSlowProg with mirProfileVersion := 2 }

/-- Query for `Unalign::<u64>::update`: caller holds `Unalign(42)` at
`allocId := 1`, `newVal = 99`. -/
@[expose] def unalignUpdateQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩, u64Val 99]
    callerMem := ⟨[{
      allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := u64LeBytes 42
      live := true }]⟩ }

/-- `Unalign::<u8>::update` fast path (`align_of::<u8>() == 1`):
reads `(*_1).0` (`42`), writes `(*_1).0 = newVal` (`99`), returns old `42`. -/
@[expose] def unalignUpdateFastProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := false
      identity := "zerocopy::wrappers::Unalign::<u8>::update_fast"
      locals := [u8Ty, .ref .mut unalignU8Ty, u8Ty, u8Ty]
      basicBlocks := [{
        statements := [
          .assign ⟨3, []⟩ (.use (.copy ⟨1, [.deref, .field 0 u8Ty]⟩)),
          .assign ⟨1, [.deref, .field 0 u8Ty]⟩ (.use (.copy ⟨2, []⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩))
        ]
        terminator := .return_
      }]
    }] }

@[expose] def unalignFastQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩, u8Val 99]
    callerMem := ⟨[{
      allocId := 1
      alignLog2 := 0
      mutability := .mut
      bytes := [AllocByte.init 42 none]
      live := true }]⟩ }

/-- Explicit negative control for `Unalign::update`: a sibling `&mut u64` (`_2`)
aliases `_1` (`FnEntry` protected `.reservedFrz false`), and writing through
`_3 = &raw mut (*_1)` disables protected `_2`, trapping `.fault .undefined`. -/
@[expose] def unalignConflictNegProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := true
      identity := "zerocopy::wrappers::Unalign::update_aliasing_conflict_neg"
      locals := [
        u64Ty,
        .ref .mut unalignU64Ty,
        .ref .mut u64Ty,
        .rawPtr .mut unalignU64Ty,
        unalignU64Ty
      ]
      basicBlocks := [{
        statements := [
          .assign ⟨3, []⟩ (.addressOf .mut ⟨1, [.deref]⟩),
          .assign ⟨4, []⟩ (.aggregateStruct unalignU64Ty [.constant ⟨u64Ty, .scalar 99⟩]),
          .assign ⟨3, [.deref]⟩ (.use (.move ⟨4, []⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩))
        ]
        terminator := .return_
      }]
    }] }

@[expose] def unalignConflictNegQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩, .ptr ⟨some 1, 0, .isize⟩]
    callerMem := unalignUpdateQuery.callerMem }

/-- `implicitWrites := false` so both overlapping `&mut` entry arguments enter
as `FnEntry`-protected `.reservedFrz false` and statement execution itself
(writing through `_3 = &raw mut (*_1)`) triggers the Tree Borrows UB. -/
@[expose] def unalignConflictNegMeta : TbProgramMeta :=
  { bodyMeta := [(0, { implicitWrites := false })] }

theorem canary_d3a_framework_profile_v3_tb :
    BodyStaticAdmittedV2 unalignUpdateV2Prog unalignUpdateSlowBody = false ∧
    BodyStaticAdmittedTb unalignUpdateSlowProg unalignUpdateSlowBody = true ∧
    (mirEnvelopeModel unalignUpdateSlowProg).profileId = "mir_profile_v3_tb" ∧
    MirProfileV3Tb.programAdmitted unalignUpdateSlowProg = true ∧
    mirProfileV3RequiredGaps unalignUpdateSlowBody =
      [.callerMemoryThreadIsolation "mir_profile_v3_tb",
       .callerRawPtrAliasing "mir_profile_v3_tb"] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `DisclosedGap.callerNestedRefAliasing` fires exactly when a return or
argument local holds a reference behind another pointer. The verbatim
`Unalign::<u64>::update` body (`&mut Unalign<u64>` and `u64` arguments; its
`&mut u64` local `_7` is not an argument) does not disclose it, nor do by-value
tuples of references or raw pointers to scalars, while `&mut &mut T`, `&[&T]`,
and `&Box<T>` do. Swapping `_1` to `&mut &mut Unalign<u64>` appends the gap
after `callerRawPtrAliasing`. -/
theorem canary_d3a_profile_v3_tb_nested_ref_gap :
    bodyHasNestedRefEntryTb unalignUpdateSlowBody = false ∧
    tyHasNestedRefTb [] (.ref .mut (.ref .mut u64Ty)) = true ∧
    tyHasNestedRefTb [] (.ref .shared (.slice (.ref .shared u64Ty))) = true ∧
    tyHasNestedRefTb [] (.ref .shared (.box u64Ty)) = true ∧
    tyHasNestedRefTb [] (.tuple [.ref .mut u64Ty, .ref .shared u64Ty]) = false ∧
    tyHasNestedRefTb [] (.rawPtr .mut u64Ty) = false ∧
    mirProfileV3RequiredGaps
        { unalignUpdateSlowBody with
          locals := u64Ty :: .ref .mut (.ref .mut unalignU64Ty) ::
            unalignUpdateSlowBody.locals.drop 2 } =
      [.callerMemoryThreadIsolation "mir_profile_v3_tb",
       .callerRawPtrAliasing "mir_profile_v3_tb",
       .callerNestedRefAliasing "mir_profile_v3_tb"] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def uslowS0 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 0 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 99))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 2 3 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])])]) [] [(1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 2 [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)] []) [])
private noncomputable def uslowS3 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 3 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 99))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 42))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 2 3 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])])]) [] [(1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 2 [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)] []) [])
private noncomputable def uslowS6 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 6 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 99))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 42))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.indirect (Trusted.MirSemantics.MemPlace.mk 2 0)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 4)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 2 5 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])]), (Trusted.MirSemantics.MiriAllocTree.mk 2 [(Trusted.MirSemantics.MiriTopoNode.mk 3 (@Option.none _) [4]), (Trusted.MirSemantics.MiriTopoNode.mk 4 (@Option.some _ 3) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))]), (Trusted.MirSemantics.MiriSegment.mk 8 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk (Trusted.MirSemantics.MiriPerm.reservedFrz Bool.false) Bool.false Trusted.MirSemantics.MiriSifa.read))])])]) [(Trusted.MirSemantics.MemPtrTag.mk 2 8 2)] [(2, 3), (1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 3 [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true), (Trusted.MirSemantics.Allocation.mk 2 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 99) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1))] Bool.true)] []) [])
private noncomputable def uslowS7 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 7 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 99))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 42))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.indirect (Trusted.MirSemantics.MemPlace.mk 2 0)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 4)), (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 5)), Trusted.MirSemantics.TbTagVal.none])] 2 6 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])]), (Trusted.MirSemantics.MiriAllocTree.mk 2 [(Trusted.MirSemantics.MiriTopoNode.mk 3 (@Option.none _) [4, 5]), (Trusted.MirSemantics.MiriTopoNode.mk 4 (@Option.some _ 3) []), (Trusted.MirSemantics.MiriTopoNode.mk 5 (@Option.some _ 3) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.frozen Bool.true Trusted.MirSemantics.MiriSifa.read)), (Trusted.MirSemantics.MiriTagEntry.mk 5 (Trusted.MirSemantics.MiriLocState.mk (Trusted.MirSemantics.MiriPerm.reservedFrz Bool.false) Bool.true Trusted.MirSemantics.MiriSifa.read))]), (Trusted.MirSemantics.MiriSegment.mk 8 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk (Trusted.MirSemantics.MiriPerm.reservedFrz Bool.false) Bool.false Trusted.MirSemantics.MiriSifa.read)), (Trusted.MirSemantics.MiriTagEntry.mk 5 (Trusted.MirSemantics.MiriLocState.mk (Trusted.MirSemantics.MiriPerm.reservedFrz Bool.false) Bool.true Trusted.MirSemantics.MiriSifa.read))])])]) [(Trusted.MirSemantics.MemPtrTag.mk 2 8 2)] [(2, 3), (1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 3 [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true), (Trusted.MirSemantics.Allocation.mk 2 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 99) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1))] Bool.true)] []) [])
private noncomputable def uslowS8 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 2 (Trusted.MirSemantics.FrameState.mk 1 0 0 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _))] (@Option.none _) (@Option.some _ (Trusted.MirAst.Place.mk 9 [])) (@Option.some _ 1)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 6)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none]), (Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 7 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 99))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 42))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.indirect (Trusted.MirSemantics.MemPlace.mk 2 0)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 4)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 3 7 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 2 [(2, 6)]), (Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])]), (Trusted.MirSemantics.MiriAllocTree.mk 2 [(Trusted.MirSemantics.MiriTopoNode.mk 3 (@Option.none _) [4, 5]), (Trusted.MirSemantics.MiriTopoNode.mk 4 (@Option.some _ 3) []), (Trusted.MirSemantics.MiriTopoNode.mk 5 (@Option.some _ 3) [6]), (Trusted.MirSemantics.MiriTopoNode.mk 6 (@Option.some _ 5) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.disabled Bool.true Trusted.MirSemantics.MiriSifa.write)), (Trusted.MirSemantics.MiriTagEntry.mk 5 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 6 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))]), (Trusted.MirSemantics.MiriSegment.mk 8 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.disabled Bool.false Trusted.MirSemantics.MiriSifa.write)), (Trusted.MirSemantics.MiriTagEntry.mk 5 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 6 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])])]) [(Trusted.MirSemantics.MemPtrTag.mk 2 8 2)] [(2, 3), (1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 3 [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true), (Trusted.MirSemantics.Allocation.mk 2 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 99) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1))] Bool.true)] []) [])
private noncomputable def uslowS9 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 2 (Trusted.MirSemantics.FrameState.mk 1 0 1 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _))] (@Option.none _) (@Option.some _ (Trusted.MirAst.Place.mk 9 [])) (@Option.some _ 1)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 6)), (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none]), (Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 7 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 99))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 42))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.indirect (Trusted.MirSemantics.MemPlace.mk 2 0)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 4)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 3 7 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 2 [(2, 6)]), (Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])]), (Trusted.MirSemantics.MiriAllocTree.mk 2 [(Trusted.MirSemantics.MiriTopoNode.mk 3 (@Option.none _) [4, 5]), (Trusted.MirSemantics.MiriTopoNode.mk 4 (@Option.some _ 3) []), (Trusted.MirSemantics.MiriTopoNode.mk 5 (@Option.some _ 3) [6]), (Trusted.MirSemantics.MiriTopoNode.mk 6 (@Option.some _ 5) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.disabled Bool.true Trusted.MirSemantics.MiriSifa.write)), (Trusted.MirSemantics.MiriTagEntry.mk 5 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 6 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))]), (Trusted.MirSemantics.MiriSegment.mk 8 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.disabled Bool.false Trusted.MirSemantics.MiriSifa.write)), (Trusted.MirSemantics.MiriTagEntry.mk 5 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 6 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])])]) [(Trusted.MirSemantics.MemPtrTag.mk 2 8 2)] [(2, 3), (1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 3 [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true), (Trusted.MirSemantics.Allocation.mk 2 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 99) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1))] Bool.true)] []) [])
private noncomputable def uslowS12 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 2 (Trusted.MirSemantics.FrameState.mk 1 0 4 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 99))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _))] (@Option.none _) (@Option.some _ (Trusted.MirAst.Place.mk 9 [])) (@Option.some _ 1)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 6)), (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none]), (Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 7 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 99))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.i64 Bool.false (BitVec.ofNat 128 42))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.indirect (Trusted.MirSemantics.MemPlace.mk 2 0)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 2) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ Trusted.MirSemantics.Val.unit))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 4)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 3 7 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 2 [(2, 6)]), (Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])]), (Trusted.MirSemantics.MiriAllocTree.mk 2 [(Trusted.MirSemantics.MiriTopoNode.mk 3 (@Option.none _) [4, 5]), (Trusted.MirSemantics.MiriTopoNode.mk 4 (@Option.some _ 3) []), (Trusted.MirSemantics.MiriTopoNode.mk 5 (@Option.some _ 3) [6]), (Trusted.MirSemantics.MiriTopoNode.mk 6 (@Option.some _ 5) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.disabled Bool.true Trusted.MirSemantics.MiriSifa.write)), (Trusted.MirSemantics.MiriTagEntry.mk 5 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 6 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))]), (Trusted.MirSemantics.MiriSegment.mk 8 8 [(Trusted.MirSemantics.MiriTagEntry.mk 3 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 4 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.disabled Bool.false Trusted.MirSemantics.MiriSifa.write)), (Trusted.MirSemantics.MiriTagEntry.mk 5 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 6 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])])]) [(Trusted.MirSemantics.MemPtrTag.mk 2 8 2)] [(2, 3), (1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 42) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 3 [(Trusted.MirSemantics.Allocation.mk 1 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 99) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true), (Trusted.MirSemantics.Allocation.mk 2 3 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 99) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.some _ 1))] Bool.true)] []) [])

private theorem uslow_init :
    initStateTbWith unalignUpdateSlowProg { bodyMeta := [] } unalignUpdateQuery =
      .ok uslowS0 := rfl

private theorem uslow_step03 :
    runNStepsTb unalignUpdateSlowProg { bodyMeta := [] } 3 uslowS0 = some uslowS3 := rfl

private theorem uslow_step36 :
    runNStepsTb unalignUpdateSlowProg { bodyMeta := [] } 3 uslowS3 = some uslowS6 := rfl

private theorem uslow_step67 :
    runNStepsTb unalignUpdateSlowProg { bodyMeta := [] } 1 uslowS6 = some uslowS7 := rfl

private theorem uslow_step78 :
    runNStepsTb unalignUpdateSlowProg { bodyMeta := [] } 1 uslowS7 = some uslowS8 := rfl

private theorem uslow_step89 :
    runNStepsTb unalignUpdateSlowProg { bodyMeta := [] } 1 uslowS8 = some uslowS9 := rfl

private theorem uslow_step912 :
    runNStepsTb unalignUpdateSlowProg { bodyMeta := [] } 3 uslowS9 = some uslowS12 := rfl

private theorem uslow_step12_done :
    runStepsLoopTb unalignUpdateSlowProg { bodyMeta := [] } 10 uslowS12 =
      .done (.returned ⟨u64Val 42, ⟨[{
        allocId := 1
        alignLog2 := 3
        mutability := .mut
        bytes := u64LeBytes 99
        live := true }]⟩⟩) := rfl

theorem canary_d3a_unalign_update_slow_and_fast_paths :
    BehaviorTbWith unalignUpdateSlowProg { bodyMeta := [] } unalignUpdateQuery
      (.returned ⟨u64Val 42, ⟨[{
        allocId := 1
        alignLog2 := 3
        mutability := .mut
        bytes := u64LeBytes 99
        live := true }]⟩⟩) ∧
    runProgramTbWith unalignUpdateFastProg { bodyMeta := [] } unalignFastQuery 20 =
      .done (.returned ⟨u8Val 42, ⟨[{
        allocId := 1
        alignLog2 := 0
        mutability := .mut
        bytes := [AllocByte.init 99 none]
        live := true }]⟩⟩) ∧
    (match initStateTbWith unalignConflictNegProg unalignConflictNegMeta unalignConflictNegQuery with
      | .ok _ => true | .error _ => false) = true ∧
    runProgramTbWith unalignConflictNegProg unalignConflictNegMeta unalignConflictNegQuery 20 =
      .fault .undefined := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold BehaviorTbWith ReachesResultTbWith
  rw [uslow_init]
  cases runStepsLoopTb_done_reaches unalignUpdateSlowProg { bodyMeta := [] } 10 uslowS12 _ uslow_step12_done with
  | intro sEnd hPair =>
    cases hPair with
    | intro hReachEnd hLast =>
      have h03 := runNStepsTb_reaches unalignUpdateSlowProg { bodyMeta := [] } 3 uslowS0 uslowS3 uslow_step03
      have h36 := runNStepsTb_reaches unalignUpdateSlowProg { bodyMeta := [] } 3 uslowS3 uslowS6 uslow_step36
      have h67 := runNStepsTb_reaches unalignUpdateSlowProg { bodyMeta := [] } 1 uslowS6 uslowS7 uslow_step67
      have h78 := runNStepsTb_reaches unalignUpdateSlowProg { bodyMeta := [] } 1 uslowS7 uslowS8 uslow_step78
      have h89 := runNStepsTb_reaches unalignUpdateSlowProg { bodyMeta := [] } 1 uslowS8 uslowS9 uslow_step89
      have h912 := runNStepsTb_reaches unalignUpdateSlowProg { bodyMeta := [] } 3 uslowS9 uslowS12 uslow_step912
      exact ⟨sEnd,
        reachesTbWith_trans (reachesTbWith_trans (reachesTbWith_trans (reachesTbWith_trans
          (reachesTbWith_trans (reachesTbWith_trans h03 h36) h67) h78) h89) h912)
          hReachEnd,
        hLast⟩

-- ============================================================================
-- 2. split_at_unchecked (&[u8], &mut [u8] via sliceSplitAt, & overlapping neg)
-- ============================================================================

/-- `&[u8]::split_at_unchecked(&self, mid: usize)` (`..mid`, `mid..`) returning
`left[0] + right[1]`. -/
@[expose] def splitAtSharedProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := true
      identity := "zerocopy::byte_slice::split_at_unchecked_shared"
      locals := [
        u8Ty,
        .ref .shared (.slice u8Ty),
        usizeTy,
        .rangeTo usizeTy,
        .rangeFrom usizeTy,
        .ref .shared (.slice u8Ty),
        .ref .shared (.slice u8Ty),
        u8Ty,
        u8Ty
      ]
      basicBlocks := [
        { statements := [
            .assign ⟨3, []⟩ (.aggregateRangeTo usizeTy (.copy ⟨2, []⟩)),
            .assign ⟨4, []⟩ (.aggregateRangeFrom usizeTy (.copy ⟨2, []⟩))
          ]
          terminator := .coreCall .sliceGetUncheckedRangeTo
            [.copy ⟨1, []⟩, .move ⟨3, []⟩] ⟨5, []⟩ (some 1) .continue_ },
        { statements := []
          terminator := .coreCall .sliceGetUncheckedRangeFrom
            [.copy ⟨1, []⟩, .move ⟨4, []⟩] ⟨6, []⟩ (some 2) .continue_ },
        { statements := [
            .assign ⟨7, []⟩ (.use (.copy ⟨5, [.deref, .constantIndex 0 1 false]⟩)),
            .assign ⟨8, []⟩ (.use (.copy ⟨6, [.deref, .constantIndex 1 2 false]⟩)),
            .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨7, []⟩) (.copy ⟨8, []⟩))
          ]
          terminator := .return_ }
      ]
    }] }

/-- `&mut [u8]::split_at_unchecked` (`sliceSplitAt .mut u8` plus disjoint
left/right writes). -/
@[expose] def splitAtMutProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := true
      identity := "zerocopy::byte_slice::split_at_unchecked_mut"
      locals := [
        u8Ty,
        .ref .mut (.slice u8Ty),
        usizeTy,
        .tuple [.ref .mut (.slice u8Ty), .ref .mut (.slice u8Ty)],
        .ref .mut (.slice u8Ty),
        .ref .mut (.slice u8Ty),
        u8Ty
      ]
      basicBlocks := [
        { statements := []
          terminator := .coreCall (.sliceSplitAt .mut u8Ty)
            [.move ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩ (some 1) .continue_ },
        { statements := [
            .assign ⟨4, []⟩ (.use (.move ⟨3, [.field 0 (.ref .mut (.slice u8Ty))]⟩)),
            .assign ⟨5, []⟩ (.use (.move ⟨3, [.field 1 (.ref .mut (.slice u8Ty))]⟩)),
            .assign ⟨4, [.deref, .constantIndex 0 1 false]⟩ (.use (.constant ⟨u8Ty, .scalar 77⟩)),
            .assign ⟨5, [.deref, .constantIndex 1 2 false]⟩ (.use (.constant ⟨u8Ty, .scalar 88⟩)),
            .assign ⟨6, []⟩ (.use (.copy ⟨5, [.deref, .constantIndex 0 2 false]⟩)),
            .assign ⟨0, []⟩ (.use (.copy ⟨6, []⟩))
          ]
          terminator := .return_ }
      ]
    }] }

@[expose] def splitAtQuery (mut_ : Mutability) : Query :=
  { args := [.slicePtr ⟨some 1, 0, .isize⟩ 4, usizeVal 2]
    callerMem := ⟨[{
      allocId := 1
      alignLog2 := 0
      mutability := mut_
      bytes := [AllocByte.init 10 none, AllocByte.init 20 none, AllocByte.init 30 none, AllocByte.init 40 none]
      live := true }]⟩ }

/-- Negative control for `split_at_unchecked`: two overlapping protected mutable
slices (`[0, 3)` and `[2, 4)` inside a callee) collide when writing byte `2`,
trapping `.fault .undefined`. -/
@[expose] def splitOverlapNegProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := false
      identity := "zerocopy::byte_slice::overlapping_mut_slices_neg"
      locals := [
        u8Ty,
        .ref .mut (.slice u8Ty),
        .ref .mut (.slice u8Ty)
      ]
      basicBlocks := [{
        statements := [
          .assign ⟨1, [.deref, .constantIndex 2 3 false]⟩ (.use (.constant ⟨u8Ty, .scalar 99⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref, .constantIndex 0 2 false]⟩))
        ]
        terminator := .return_
      }]
    }] }

@[expose] def splitOverlapNegQuery : Query :=
  { args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, .slicePtr ⟨some 1, 2, .isize⟩ 2]
    callerMem := (splitAtQuery .mut).callerMem }

/-- `implicitWrites := false` so both overlapping `&mut [u8]` entry arguments
enter as `FnEntry`-protected `.reservedFrz false` and statement 0
(`(*_1)[2] = 99`) triggers runtime Tree Borrows UB disabling protected `_2`. -/
@[expose] def splitOverlapNegMeta : TbProgramMeta :=
  { bodyMeta := [(0, { implicitWrites := false })] }

private noncomputable def ssharedS0 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 0 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.slicePtr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize) (UInt64.ofNat 4)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.isize Bool.false (BitVec.ofNat 128 2))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 2 3 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 4 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.frozen Bool.true Trusted.MirSemantics.MiriSifa.read))])])]) [] [(1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 0 Trusted.MirAst.Mutability.shared [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 10) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 20) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 30) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 40) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 2 [(Trusted.MirSemantics.Allocation.mk 1 0 Trusted.MirAst.Mutability.shared [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 10) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 20) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 30) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 40) (@Option.none _))] Bool.true)] []) [])
private noncomputable def ssharedS2 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 2 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.slicePtr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize) (UInt64.ofNat 4)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.isize Bool.false (BitVec.ofNat 128 2))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.rangeTo (UInt64.ofNat 2)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.rangeFrom (UInt64.ofNat 2)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 2 3 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 4 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.frozen Bool.true Trusted.MirSemantics.MiriSifa.read))])])]) [] [(1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 0 Trusted.MirAst.Mutability.shared [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 10) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 20) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 30) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 40) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 2 [(Trusted.MirSemantics.Allocation.mk 1 0 Trusted.MirAst.Mutability.shared [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 10) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 20) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 30) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 40) (@Option.none _))] Bool.true)] []) [])
private noncomputable def ssharedS3 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := 1, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 4)),
          .immediate (some (usizeVal 2)),
          .immediate none,
          .immediate (some (.rangeFrom 2)),
          .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 2)),
          .immediate none, .immediate none, .immediate none
        ]
      }
      localTags := [.none, .ptrTag (some 2), .none, .none, .none, .ptrTag (some 4), .none, .none, .none]
    }]
    nextFrameId := 3
    nextTag := 5
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [3] },
          { tag := 3, parent := some 2, children := [4] },
          { tag := 4, parent := some 3, children := [] }
        ]
        segments := [
          { offset := 0, size := 2, entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 3, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 4, loc := { perm := .frozen, accessed := true, sifa := .read } }
          ] },
          { offset := 2, size := 2, entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 3, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 4, loc := { perm := .frozen, accessed := false, sifa := .read } }
          ] }
        ]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := (splitAtQuery .shared).callerMem
    mem := { nextAllocId := 2, allocations := (splitAtQuery .shared).callerMem.allocations } }

private noncomputable def ssharedS4 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := 2, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 4)),
          .immediate (some (usizeVal 2)),
          .immediate none, .immediate none,
          .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 2)),
          .immediate (some (.slicePtr ⟨some 1, 2, .isize⟩ 2)),
          .immediate none, .immediate none
        ]
      }
      localTags := [.none, .ptrTag (some 2), .none, .none, .none, .ptrTag (some 4), .ptrTag (some 6), .none, .none]
    }]
    nextFrameId := 4
    nextTag := 7
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [3, 5] },
          { tag := 3, parent := some 2, children := [4] },
          { tag := 4, parent := some 3, children := [] },
          { tag := 5, parent := some 2, children := [6] },
          { tag := 6, parent := some 5, children := [] }
        ]
        segments := [
          { offset := 0, size := 2, entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 3, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 4, loc := { perm := .frozen, accessed := true, sifa := .read } },
              { tag := 5, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 6, loc := { perm := .frozen, accessed := false, sifa := .read } }
          ] },
          { offset := 2, size := 2, entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 3, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 4, loc := { perm := .frozen, accessed := false, sifa := .read } },
              { tag := 5, loc := { perm := .frozen, accessed := true, sifa := .none } },
              { tag := 6, loc := { perm := .frozen, accessed := true, sifa := .read } }
          ] }
        ]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := (splitAtQuery .shared).callerMem
    mem := { nextAllocId := 2, allocations := (splitAtQuery .shared).callerMem.allocations } }

private noncomputable def smutS0 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := 0, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 4)),
          .immediate (some (usizeVal 2)),
          .immediate none, .immediate none, .immediate none, .immediate none
        ]
      }
      localTags := [.none, .ptrTag (some 2), .none, .none, .none, .none, .none]
    }]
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
          offset := 0, size := 4, entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := (splitAtQuery .mut).callerMem
    mem := { nextAllocId := 2, allocations := (splitAtQuery .mut).callerMem.allocations } }

private noncomputable def smutS1 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := 1, stmtIdx := 0
        locals := [
          .immediate none, .immediate none,
          .immediate (some (usizeVal 2)),
          .immediate (some (.tuple [
            .slicePtr ⟨some 1, 0, .isize⟩ 2,
            .slicePtr ⟨some 1, 2, .isize⟩ 2
          ])),
          .immediate none, .immediate none, .immediate none
        ]
      }
      localTags := [.none, .none, .none, .seq [.ptrTag (some 4), .ptrTag (some 5)], .none, .none, .none]
    }]
    nextFrameId := 3
    nextTag := 6
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [3] },
          { tag := 3, parent := some 2, children := [4, 5] },
          { tag := 4, parent := some 3, children := [] },
          { tag := 5, parent := some 3, children := [] }
        ]
        segments := [
          { offset := 0, size := 2, entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 3, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 4, loc := { perm := .reservedFrz false, accessed := true, sifa := .read } },
              { tag := 5, loc := { perm := .reservedFrz false, accessed := false, sifa := .read } }
          ] },
          { offset := 2, size := 2, entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 3, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 4, loc := { perm := .reservedFrz false, accessed := false, sifa := .read } },
              { tag := 5, loc := { perm := .reservedFrz false, accessed := true, sifa := .read } }
          ] }
        ]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := (splitAtQuery .mut).callerMem
    mem := { nextAllocId := 2, allocations := (splitAtQuery .mut).callerMem.allocations } }

private theorem sshared_init :
    initStateTbWith splitAtSharedProg { bodyMeta := [] } (splitAtQuery .shared) =
      .ok ssharedS0 := rfl

private theorem sshared_step02 :
    runNStepsTb splitAtSharedProg { bodyMeta := [] } 2 ssharedS0 =
      some ssharedS2 := rfl

private theorem sshared_step23 :
    runNStepsTb splitAtSharedProg { bodyMeta := [] } 1 ssharedS2 =
      some ssharedS3 := rfl

private theorem sshared_step34 :
    runNStepsTb splitAtSharedProg { bodyMeta := [] } 1 ssharedS3 =
      some ssharedS4 := rfl

private theorem sshared_step4_done :
    runStepsLoopTb splitAtSharedProg { bodyMeta := [] } 10 ssharedS4 =
      .done (.returned ⟨u8Val 50, (splitAtQuery .shared).callerMem⟩) := rfl

private theorem smut_init :
    initStateTbWith splitAtMutProg { bodyMeta := [] } (splitAtQuery .mut) =
      .ok smutS0 := rfl

private theorem smut_step01 :
    runNStepsTb splitAtMutProg { bodyMeta := [] } 1 smutS0 =
      some smutS1 := rfl

private theorem smut_step1_done :
    runStepsLoopTb splitAtMutProg { bodyMeta := [] } 12 smutS1 =
      .done (.returned ⟨u8Val 30, ⟨[{
        allocId := 1
        alignLog2 := 0
        mutability := .mut
        bytes := [AllocByte.init 77 none, AllocByte.init 20 none, AllocByte.init 30 none, AllocByte.init 88 none]
        live := true }]⟩⟩) := rfl

private theorem soverlap_init_ok :
    (match initStateTbWith splitOverlapNegProg splitOverlapNegMeta splitOverlapNegQuery with
      | .ok _ => true | .error _ => false) = true := rfl

private theorem soverlap_neg :
    runProgramTbWith splitOverlapNegProg splitOverlapNegMeta splitOverlapNegQuery 20 =
      .fault .undefined := rfl

/-- Negative control for `sliceSplitAt .shared` on a `&mut [u8]` input: the
returned shared `&[u8]` slices must receive `.frozen` tags so casting the left
slice to `*mut u8` and writing through it traps `.fault .undefined`. -/
@[expose] def splitMutAsSharedNegProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := true
      identity := "zerocopy::byte_slice::split_mut_as_shared_write_neg"
      locals := [
        u8Ty,
        .ref .mut (.slice u8Ty),
        usizeTy,
        .tuple [.ref .shared (.slice u8Ty), .ref .shared (.slice u8Ty)],
        .ref .shared (.slice u8Ty),
        .rawPtr .shared u8Ty,
        .rawPtr .mut u8Ty
      ]
      basicBlocks := [
        { statements := []
          terminator := .coreCall (.sliceSplitAt .shared u8Ty)
            [.move ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩ (some 1) .continue_ },
        { statements := [
            .assign ⟨4, []⟩ (.use (.move ⟨3, [.field 0 (.ref .shared (.slice u8Ty))]⟩)),
            .assign ⟨5, []⟩ (.addressOf .shared ⟨4, [.deref, .constantIndex 0 1 false]⟩),
            .assign ⟨6, []⟩ (.cast .ptrToPtr (.copy ⟨5, []⟩) (.rawPtr .mut u8Ty)),
            .assign ⟨6, [.deref]⟩ (.use (.constant ⟨u8Ty, .scalar 99⟩)),
            .assign ⟨0, []⟩ (.use (.copy ⟨4, [.deref, .constantIndex 0 1 false]⟩))
          ]
          terminator := .return_ }
      ]
    }] }

/-- Runs a program from an explicit initial state `s0`. Elaborator-side `rfl`
re-evaluates the unnormalized output of `initStateTbWith` at every later step,
so resuming from a normalized literal `s0` keeps runs that cross a call or a
slice split cheap to check. -/
private theorem runProgramTbWith_of_init (p : Program)
    (progMeta : TbProgramMeta) (q : Query) (fuel : Nat) (s0 : StateTb)
    (r : StepResult StateTb TerminalOut)
    (hInit : initStateTbWith p progMeta q = .ok s0)
    (hRun : runStepsLoopTb p progMeta fuel s0 = r) :
    runProgramTbWith p progMeta q fuel = r := by
  unfold runProgramTbWith
  rw [hInit]
  exact hRun

/-- Normalized initial `StateTb` of `splitMutAsSharedNegProg` on
`splitAtQuery .mut`. -/
private noncomputable def smasS0 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 0 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.slicePtr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize) (UInt64.ofNat 4)))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.scalar (Trusted.MirSemantics.ScalarVal.mk Trusted.MirAst.IntWidth.isize Bool.false (BitVec.ofNat 128 2))))), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.none _))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2)), Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none, Trusted.MirSemantics.TbTagVal.none])] 2 3 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 4 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none))])])]) [] [(1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 0 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 10) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 20) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 30) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 40) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 2 [(Trusted.MirSemantics.Allocation.mk 1 0 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 10) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 20) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 30) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 40) (@Option.none _))] Bool.true)] []) [])

private theorem splitMutAsShared_neg :
    runProgramTbWith splitMutAsSharedNegProg { bodyMeta := [] } (splitAtQuery .mut) 20 =
      .fault .undefined :=
  runProgramTbWith_of_init splitMutAsSharedNegProg { bodyMeta := [] }
    (splitAtQuery .mut) 20 smasS0 (.fault .undefined) rfl rfl

theorem canary_d3a_split_at_unchecked_positive_and_negative :
    BehaviorTbWith splitAtSharedProg { bodyMeta := [] } (splitAtQuery .shared)
      (.returned ⟨u8Val 50, (splitAtQuery .shared).callerMem⟩) ∧
    BehaviorTbWith splitAtMutProg { bodyMeta := [] } (splitAtQuery .mut)
      (.returned ⟨u8Val 30, ⟨[{
        allocId := 1
        alignLog2 := 0
        mutability := .mut
        bytes := [AllocByte.init 77 none, AllocByte.init 20 none, AllocByte.init 30 none, AllocByte.init 88 none]
        live := true }]⟩⟩) ∧
    (match initStateTbWith splitOverlapNegProg splitOverlapNegMeta splitOverlapNegQuery with
      | .ok _ => true | .error _ => false) = true ∧
    runProgramTbWith splitOverlapNegProg splitOverlapNegMeta splitOverlapNegQuery 20 =
      .fault .undefined ∧
    runProgramTbWith splitMutAsSharedNegProg { bodyMeta := [] } (splitAtQuery .mut) 20 =
      .fault .undefined := by
  refine ⟨?_, ?_, soverlap_init_ok, soverlap_neg, splitMutAsShared_neg⟩
  · unfold BehaviorTbWith ReachesResultTbWith
    rw [sshared_init]
    cases runStepsLoopTb_done_reaches splitAtSharedProg { bodyMeta := [] } 10 ssharedS4 _ sshared_step4_done with
    | intro sEnd hPair =>
      cases hPair with
      | intro hReachEnd hLast =>
        have h02 := runNStepsTb_reaches splitAtSharedProg { bodyMeta := [] } 2 ssharedS0 ssharedS2 sshared_step02
        have h23 := runNStepsTb_reaches splitAtSharedProg { bodyMeta := [] } 1 ssharedS2 ssharedS3 sshared_step23
        have h34 := runNStepsTb_reaches splitAtSharedProg { bodyMeta := [] } 1 ssharedS3 ssharedS4 sshared_step34
        exact ⟨sEnd, reachesTbWith_trans (reachesTbWith_trans (reachesTbWith_trans h02 h23) h34) hReachEnd, hLast⟩
  · unfold BehaviorTbWith ReachesResultTbWith
    rw [smut_init]
    cases runStepsLoopTb_done_reaches splitAtMutProg { bodyMeta := [] } 12 smutS1 _ smut_step1_done with
    | intro sEnd hPair =>
      cases hPair with
      | intro hReachEnd hLast =>
        have h01 := runNStepsTb_reaches splitAtMutProg { bodyMeta := [] } 1 smutS0 smutS1 smut_step01
        exact ⟨sEnd, reachesTbWith_trans h01 hReachEnd, hLast⟩

-- ============================================================================
-- 3. &dyn Tr Retag Readiness (.cell vs .frozen), UnsafeCell, & !Unpin
-- ============================================================================

/-- Program modeling `&dyn Tr` with `*const -> *mut` interior write
(`_2 = &raw const (*_1); _3 = _2 as *mut u64; *_3 = 123`). -/
@[expose] def dynTraitWriteProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 1
      isUnsafe := true
      identity := "anneal::d3a::dyn_trait_interior_write"
      locals := [u64Ty, .ref .shared u64Ty, .rawPtr .shared u64Ty, .rawPtr .mut u64Ty]
      basicBlocks := [{
        statements := [
          .assign ⟨2, []⟩ (.addressOf .shared ⟨1, [.deref]⟩),
          .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .mut u64Ty)),
          .assign ⟨3, [.deref]⟩ (.use (.constant ⟨u64Ty, .scalar 123⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref]⟩))
        ]
        terminator := .return_
      }]
    }] }

@[expose] def dynTraitCellMeta : TbProgramMeta :=
  { bodyMeta := [(0, {
      localFacts := [(1, { isUnpin := false, isUnsafeUnpin := false, isFreeze := false, isDynTrait := true })]
      pointeeSizes := [(1, 8)] })] }

@[expose] def dynTraitFrozenMeta : TbProgramMeta :=
  { bodyMeta := [(0, {
      localFacts := [(1, { isUnpin := true, isUnsafeUnpin := true, isFreeze := true, isDynTrait := true })]
      pointeeSizes := [(1, 8)] })] }

@[expose] def dynTraitQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[{
      allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := u64LeBytes 42
      live := true }]⟩ }

/-- `(u32, UnsafeCell<u32>)` freeze-span test: writes byte offset `4`
(`isFreeze = false`, interior cell OK) when `targetField = 1`, or writes byte
offset `0` (`isFreeze = true`, frozen neg control) when `targetField = 0`. -/
@[expose] def pairFreezeProg (targetField : FieldIdx) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 1
      isUnsafe := true
      identity := "anneal::d3a::mixed_unsafe_cell_pair"
      locals := [u32Ty, .ref .shared cellPairTy, .rawPtr .shared u32Ty, .rawPtr .mut u32Ty]
      basicBlocks := [{
        statements := [
          .assign ⟨2, []⟩ (.addressOf .shared ⟨1, [.deref, .field targetField u32Ty]⟩),
          .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .mut u32Ty)),
          .assign ⟨3, [.deref]⟩ (.use (.constant ⟨u32Ty, .scalar 77⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .field 0 u32Ty]⟩))
        ]
        terminator := .return_
      }]
    }] }

@[expose] def pairFreezeMeta : TbProgramMeta :=
  { bodyMeta := [(0, {
      localFacts := [(1, {
        isUnpin := true
        isUnsafeUnpin := true
        isFreeze := false
        freezeSpans := [
          { offset := 0, size := 4, frozen := true },
          { offset := 4, size := 4, frozen := false }
        ] })] })] }

@[expose] def pairFreezeQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[{
      allocId := 1
      alignLog2 := 2
      mutability := .mut
      bytes := [
        AllocByte.init 11 none, AllocByte.init 0 none, AllocByte.init 0 none, AllocByte.init 0 none,
        AllocByte.init 22 none, AllocByte.init 0 none, AllocByte.init 0 none, AllocByte.init 0 none]
      live := true }]⟩ }

/-- `!Unpin` `&mut u64` exemption test: caller passes aliased `(r, raw)` and
writes `*raw = 55`. Succeeds under `!Unpin` (`miriShouldRetag = false`), traps
`.fault .undefined` under `Unpin`. -/
@[expose] def unpinAliasProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := true
      identity := "anneal::d3a::unpin_retag_check"
      locals := [u64Ty, .ref .mut u64Ty, .rawPtr .mut u64Ty]
      basicBlocks := [{
        statements := [
          .assign ⟨2, [.deref]⟩ (.use (.constant ⟨u64Ty, .scalar 55⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref]⟩))
        ]
        terminator := .return_
      }]
    }] }

@[expose] def notUnpinMeta : TbProgramMeta :=
  { bodyMeta := [(0, {
      localFacts := [(1, { isUnpin := false, isUnsafeUnpin := false, isFreeze := true })] })] }

@[expose] def unpinAliasQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩, .ptr ⟨some 1, 0, .isize⟩]
    callerMem := dynTraitQuery.callerMem }

private theorem dynTrait_cell_ok :
    runProgramTbWith dynTraitWriteProg dynTraitCellMeta dynTraitQuery 20 =
      .done (.returned ⟨u64Val 123, ⟨[{
        allocId := 1
        alignLog2 := 3
        mutability := .mut
        bytes := u64LeBytes 123
        live := true }]⟩⟩) := rfl

private theorem dynTrait_frozen_ub :
    runProgramTbWith dynTraitWriteProg dynTraitFrozenMeta dynTraitQuery 20 =
      .fault .undefined := rfl

private theorem pairFreeze_cell_ok :
    runProgramTbWith (pairFreezeProg 1) pairFreezeMeta pairFreezeQuery 20 =
      .done (.returned ⟨u32Val 11, ⟨[{
        allocId := 1
        alignLog2 := 2
        mutability := .mut
        bytes := [
          AllocByte.init 11 none, AllocByte.init 0 none, AllocByte.init 0 none, AllocByte.init 0 none,
          AllocByte.init 77 none, AllocByte.init 0 none, AllocByte.init 0 none, AllocByte.init 0 none]
        live := true }]⟩⟩) := rfl

private theorem pairFreeze_frozen_ub :
    runProgramTbWith (pairFreezeProg 0) pairFreezeMeta pairFreezeQuery 20 =
      .fault .undefined := rfl

private theorem unpin_exempt_ok :
    runProgramTbWith unpinAliasProg notUnpinMeta unpinAliasQuery 20 =
      .done (.returned ⟨u64Val 55, ⟨[{
        allocId := 1
        alignLog2 := 3
        mutability := .mut
        bytes := u64LeBytes 55
        live := true }]⟩⟩) := rfl

private theorem unpin_retag_ub :
    runProgramTbWith unpinAliasProg { bodyMeta := [] } unpinAliasQuery 20 =
      .fault .undefined := rfl

theorem canary_d3a_dyn_trait_unsafecell_and_unpin :
    runProgramTbWith dynTraitWriteProg dynTraitCellMeta dynTraitQuery 20 =
      .done (.returned ⟨u64Val 123, ⟨[{
        allocId := 1
        alignLog2 := 3
        mutability := .mut
        bytes := u64LeBytes 123
        live := true }]⟩⟩) ∧
    runProgramTbWith dynTraitWriteProg dynTraitFrozenMeta dynTraitQuery 20 =
      .fault .undefined ∧
    runProgramTbWith (pairFreezeProg 1) pairFreezeMeta pairFreezeQuery 20 =
      .done (.returned ⟨u32Val 11, ⟨[{
        allocId := 1
        alignLog2 := 2
        mutability := .mut
        bytes := [
          AllocByte.init 11 none, AllocByte.init 0 none, AllocByte.init 0 none, AllocByte.init 0 none,
          AllocByte.init 77 none, AllocByte.init 0 none, AllocByte.init 0 none, AllocByte.init 0 none]
        live := true }]⟩⟩) ∧
    runProgramTbWith (pairFreezeProg 0) pairFreezeMeta pairFreezeQuery 20 =
      .fault .undefined ∧
    runProgramTbWith unpinAliasProg notUnpinMeta unpinAliasQuery 20 =
      .done (.returned ⟨u64Val 55, ⟨[{
        allocId := 1
        alignLog2 := 3
        mutability := .mut
        bytes := u64LeBytes 55
        live := true }]⟩⟩) ∧
    runProgramTbWith unpinAliasProg { bodyMeta := [] } unpinAliasQuery 20 =
      .fault .undefined :=
  ⟨dynTrait_cell_ok, dynTrait_frozen_ub, pairFreeze_cell_ok,
    pairFreeze_frozen_ub, unpin_exempt_ok, unpin_retag_ub⟩

-- ============================================================================
-- 4. CopyForDeref / Use (No Retag) vs UseRetag Negative Control
-- ============================================================================

/-- Contrasts `Rvalue.use` (no-retag `CopyForDeref`) against `Rvalue.useRetag`:
`_2 = use(_1)` preserves `_1`'s tag so `*_1 = 99` followed by `*_2` succeeds;
`_2 = useRetag(_1)` retags `_2` as a child `.reservedFrz false` tag invalidated
by `*_1 = 99`, so reading `*_2` traps `.fault .undefined`. -/
@[expose] def copyForDerefProg (retagCopy : Bool) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 1
      isUnsafe := false
      identity := "anneal::d3a::copy_for_deref_vs_use_retag"
      locals := [u64Ty, .ref .mut u64Ty, .ref .mut u64Ty]
      basicBlocks := [{
        statements := [
          .assign ⟨2, []⟩
            (if retagCopy then .useRetag (.copy ⟨1, []⟩) else .use (.copy ⟨1, []⟩)),
          .assign ⟨1, [.deref]⟩ (.use (.constant ⟨u64Ty, .scalar 99⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩))
        ]
        terminator := .return_
      }]
    }] }

private theorem copyForDeref_use_ok :
    runProgramTbWith (copyForDerefProg false) { bodyMeta := [] } dynTraitQuery 20 =
      .done (.returned ⟨u64Val 99, ⟨[{
        allocId := 1
        alignLog2 := 3
        mutability := .mut
        bytes := u64LeBytes 99
        live := true }]⟩⟩) := rfl

private theorem copyForDeref_useRetag_ub :
    runProgramTbWith (copyForDerefProg true) { bodyMeta := [] } dynTraitQuery 20 =
      .fault .undefined := rfl

theorem canary_d3a_use_vs_useRetag :
    runProgramTbWith (copyForDerefProg false) { bodyMeta := [] } dynTraitQuery 20 =
      .done (.returned ⟨u64Val 99, ⟨[{
        allocId := 1
        alignLog2 := 3
        mutability := .mut
        bytes := u64LeBytes 99
        live := true }]⟩⟩) ∧
    runProgramTbWith (copyForDerefProg true) { bodyMeta := [] } dynTraitQuery 20 =
      .fault .undefined :=
  ⟨copyForDeref_use_ok, copyForDeref_useRetag_ub⟩

-- ============================================================================
-- 5. Overlapping Returned `&mut` Negative Control & Two-Reference Entry Domain
-- ============================================================================

/-- Function returning two overlapping `&mut u8` without writing (via no-retag
`use` + tuple aggregate): Tree Borrows alone does not trap on return without a
write, so root `.return_` enforces `spansPairwiseDisjoint` and traps
`.undefined`. -/
@[expose] def overlapMutReturnProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 1
      isUnsafe := true
      identity := "anneal::d3a::overlap_mut_return_ub"
      locals := [
        .tuple [.ref .mut u8Ty, .ref .mut u8Ty],
        .ref .mut u8Ty,
        .ref .mut u8Ty
      ]
      basicBlocks := [{
        statements := [
          .assign ⟨2, []⟩ (.use (.copy ⟨1, []⟩)),
          .assign ⟨0, []⟩ (.aggregateTuple [.move ⟨1, []⟩, .move ⟨2, []⟩])
        ]
        terminator := .return_
      }]
    }] }

@[expose] def overlapMutReturnQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[{
      allocId := 1
      alignLog2 := 0
      mutability := .mut
      bytes := [AllocByte.init 7 none]
      live := true }]⟩ }

private noncomputable def overlapRetS0 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := 0, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate none
        ]
      }
      localTags := [.none, .ptrTag (some 2), .none]
    }]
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
          offset := 0, size := 1, entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := overlapMutReturnQuery.callerMem
    mem := { nextAllocId := 2, allocations := overlapMutReturnQuery.callerMem.allocations } }

private noncomputable def overlapRetS1 : StateTb :=
  { overlapRetS0 with
    frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := 0, stmtIdx := 1
        locals := [
          .immediate none,
          .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate (some (.ptr ⟨some 1, 0, .isize⟩))
        ]
      }
      localTags := [.none, .ptrTag (some 2), .ptrTag (some 2)]
    }] }

private theorem overlapRet_init :
    initStateTbWith overlapMutReturnProg { bodyMeta := [] } overlapMutReturnQuery =
      .ok overlapRetS0 := rfl

private theorem overlapRet_step01 :
    evalStepTbWith overlapMutReturnProg { bodyMeta := [] } 0 overlapRetS0 =
      .step overlapRetS1 := rfl

private theorem overlapRet_step1_ub :
    runStepsLoopTb overlapMutReturnProg { bodyMeta := [] } 3 overlapRetS1 =
      .fault .undefined := rfl

theorem canary_d3a_overlapping_mut_return_ub :
    runProgramTbWith overlapMutReturnProg { bodyMeta := [] }
        overlapMutReturnQuery 4 =
      .fault .undefined := by
  unfold runProgramTbWith
  rw [overlapRet_init]
  change (match evalStepTbWith overlapMutReturnProg { bodyMeta := [] } 0 overlapRetS0 with
    | .step s' => runStepsLoopTb overlapMutReturnProg { bodyMeta := [] } 3 s'
    | .done o => .done o | .fault k => .fault k) = .fault .undefined
  rw [overlapRet_step01]
  exact overlapRet_step1_ub

/-- Two-reference-parameter function `fn f(a: &mut u8, b: &u8) -> u8`:
disjoint arguments satisfy `ValidEntryArgsTb` and execute cleanly, while
overlapping arguments are excluded from `ValidEntryArgsTb`. -/
@[expose] def twoRefParamBody : Body :=
  { argumentCount := 2
    isUnsafe := false
    identity := "anneal::d3a::two_ref_params"
    locals := [u8Ty, .ref .mut u8Ty, .ref .shared u8Ty]
    basicBlocks := [{
      statements := [
        .assign ⟨1, [.deref]⟩ (.use (.copy ⟨2, [.deref]⟩)),
        .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref]⟩))
      ]
      terminator := .return_
    }] }

@[expose] def twoRefParamProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [twoRefParamBody] }

@[expose] def twoRefDisjointQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩, .ptr ⟨some 2, 0, .isize⟩]
    callerMem := ⟨[
      { allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [AllocByte.init 10 none], live := true },
      { allocId := 2, alignLog2 := 0, mutability := .shared,
        bytes := [AllocByte.init 55 none], live := true }
    ]⟩ }

@[expose] def twoRefOverlapQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩, .ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[{
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [AllocByte.init 10 none], live := true }]⟩ }

theorem canary_d3a_two_ref_params_valid_entry_and_exec :
    ValidEntryArgsTb twoRefParamBody twoRefDisjointQuery ∧
    ¬ ValidEntryArgsTb twoRefParamBody twoRefOverlapQuery ∧
    runProgramTbWith twoRefParamProg { bodyMeta := [] } twoRefDisjointQuery 6 =
      .done (.returned ⟨u8Val 55, ⟨[
        { allocId := 1, alignLog2 := 0, mutability := .mut,
          bytes := [AllocByte.init 55 none], live := true },
        { allocId := 2, alignLog2 := 0, mutability := .shared,
          bytes := [AllocByte.init 55 none], live := true }
      ]⟩⟩) := by
  refine ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_, rfl⟩
  intro h
  exact Bool.noConfusion (h.2.2.2.1 rfl)

/-- Wide-to-thin raw pointer cast (`*const [u8] -> *const u8`) preserves both
pointer address and Tree Borrows provenance tag. -/
theorem canary_d3a_ptr_wide_to_thin_cast :
    evalPtrToPtrCastTb (.rawPtr .shared (.slice u8Ty))
        (.slicePtr ⟨some 1, 4, .isize⟩ 3) (.rawPtr .shared u8Ty) =
      .ok (.ptr ⟨some 1, 4, .isize⟩) :=
  rfl

/-- Downcasting an `adtEnum` via `projectMemoryPlaceTb` emits TB `.read` ONLY
on the tag word (`tagOffset`), leaving an active protected `.unique` child
borrow on a disjoint payload field un-frozen and writable. -/
@[expose] noncomputable def splitEnumLayout : AdtEnumLayout :=
  { id := 77
    encoding := .direct
    size := 16
    alignLog2 := 2
    tagOffset := 0
    tagWidth := .i32
    tagSigned := false
    discrWidth := .i32
    discrSigned := false
    tagValidStart := 0
    tagValidEnd := 1
    discriminants := [0] }

@[expose] noncomputable def splitEnumTy : MirTy :=
  .adtEnum splitEnumLayout
    [.struct_ { id := 78, size := 16, alignLog2 := 2, fieldOffsets := [4, 8] } [u8Ty, u8Ty]]

@[expose] noncomputable def splitEnumInitMem : MemoryState :=
  { allocations := [{
      allocId := 1, alignLog2 := 2, mutability := .mut, live := true,
      bytes := List.replicate 16 (AllocByte.init 0 none)
    }],
    nextAllocId := 2 }

@[expose] noncomputable def splitEnumSt : StateTb :=
  { frames := [], nextFrameId := 2, nextTag := 3,
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [
          { offset := 0, size := 8, entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .frozen, accessed := false, sifa := .none } }
          ] },
          { offset := 8, size := 8, entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
          ] }
        ]
      }]
    },
    memTags := [], allocRootTags := [(1, 1)], callerMem := ⟨[]⟩, mem := splitEnumInitMem }

theorem canary_d3a_adt_downcast_preserves_sibling_borrow :
    (match projectMemoryPlaceTb splitEnumSt 1 (some 1) 0 splitEnumTy []
        [.downcast 0, .field 0 u8Ty] with
     | .ok (leafTy, off, st1) =>
       MirTy.beq leafTy u8Ty && Nat.beq off 4 &&
       (match tbAccessMem st1 (some 1) (some 2) 8 1 .write with
        | .ok _ => true
        | .error _ => false)
     | .error _ => false) = true :=
  rfl

/-- Reading `Rvalue.discriminant` on a dereferenced or indirect `adtEnum`
emits TB `.read` ONLY on the tag word (`tagOffset`), leaving an active
protected `.unique` child borrow on a disjoint payload field un-frozen and
writable (mirroring `Miri/Interpreter/Discriminant.lean:94-105`). -/
theorem canary_d3a_discriminant_preserves_sibling_borrow :
    (match evalRvalueTb { localFacts := [] } none [.ref .shared splitEnumTy]
        [.immediate (some (.ptr ⟨some 1, 0, .isize⟩))] [.ptrTag (some 1)]
        splitEnumSt (.int .i32 false)
        (.discriminant ⟨0, [.deref]⟩) with
     | .ok (.scalar sv, _, _, _, st1) =>
       Nat.beq sv.bits.toNat 0 &&
       (match tbAccessMem st1 (some 1) (some 2) 8 1 .write with
        | .ok _ => true
        | .error _ => false)
     | _ => false) = true :=
  rfl

-- ============================================================================
-- 5. `Body.tbMeta` Live-Wiring Canaries Under `MirProfileV3Tb`
-- ============================================================================

private theorem runStepsLoopTb_done_execOutcome (p : Program)
    (progMeta : TbProgramMeta) :
    ∀ (fuel : Nat) (s : StateTb) (out : TerminalOut),
      runStepsLoopTb p progMeta fuel s = .done out →
      execOutcomeStateTb p progMeta (fun _ => True) (fun _ => False) fuel s
  | 0, _, _, h => by cases h
  | fuel + 1, s, out, h => by
    unfold runStepsLoopTb at h
    unfold execOutcomeStateTb
    cases hStep : evalStepTbWith p progMeta 0 s with
    | fault _ => rw [hStep] at h; cases h
    | done _ => exact True.intro
    | step sNext =>
      rw [hStep] at h
      exact runStepsLoopTb_done_execOutcome p progMeta fuel sNext out h

/-- `MirProfileV3Tb` well-formedness and behavior from a terminating
fuel-bounded run. -/
private theorem mirProfileV3Tb_of_run_done (p : Program) (q : Query)
    (fuel : Nat) (out : TerminalOut) (res : TerminalOutcome Val CallerMemory)
    (hRun : runProgramTbWith p { bodyMeta := [] } q fuel = .done out)
    (hRes : mapMirTerminalOut out = res) :
    MirProfileV3Tb.wellFormed p q ∧ MirProfileV3Tb.produces p q res := by
  unfold runProgramTbWith at hRun
  cases hInit : initStateTbWith p { bodyMeta := [] } q with
  | error _ => rw [hInit] at hRun; cases hRun
  | ok s0 =>
    rw [hInit] at hRun
    exact ⟨(wellFormed_and_post_of_execOutcomeStateTb p { bodyMeta := [] } q
        fuel (fun _ => True) s0 hInit
        (runStepsLoopTb_done_execOutcome p { bodyMeta := [] } fuel s0 out
          hRun)).1,
      out,
      runProgramTbWith_done_implies_behavior p { bodyMeta := [] } q fuel out
        s0 hInit hRun,
      hRes⟩

/-- `MirProfileV3Tb` UB and ill-formedness from a fuel-bounded run that
faults with `.undefined`. -/
private theorem mirProfileV3Tb_of_run_ub (p : Program) (q : Query)
    (fuel : Nat)
    (hRun : runProgramTbWith p { bodyMeta := [] } q fuel = .fault .undefined) :
    MirProfileV3Tb.faultsUB p q ∧ ¬ MirProfileV3Tb.wellFormed p q := by
  unfold runProgramTbWith at hRun
  cases hInit : initStateTbWith p { bodyMeta := [] } q with
  | error k =>
    rw [hInit] at hRun
    cases hRun
    have hReach : ReachesResultTbWith p { bodyMeta := [] } q
        (.fault .undefined) := by
      unfold ReachesResultTbWith; rw [hInit]
    exact ⟨hReach, fun hWf => (show WellFormedTbWith p { bodyMeta := [] } q
      from hWf).2 .undefined hReach⟩
  | ok s0 =>
    rw [hInit] at hRun
    exact runProgramTbWith_fault_implies_ub p { bodyMeta := [] } q fuel
      .undefined s0 (fun h => FaultKind.noConfusion h) hInit hRun

/-- A reachable `.fault .unsupported` step refutes
`MirProfileV3Tb.wellFormed`. -/
private theorem mirProfileV3Tb_not_wellFormed_of_unsupported_step
    (p : Program) (q : Query) (n : Nat)
    (hFault : (match initStateTbWith p { bodyMeta := [] } q with
      | .error _ => false
      | .ok s0 =>
        match runNStepsTb p { bodyMeta := [] } n s0 with
        | none => false
        | some sn =>
          match evalStepTbWith p { bodyMeta := [] } 0 sn with
          | .fault .unsupported => true
          | _ => false) = true) :
    ¬ MirProfileV3Tb.wellFormed p q := by
  intro hWf
  have hWf' : WellFormedTbWith p { bodyMeta := [] } q := hWf
  cases hInit : initStateTbWith p { bodyMeta := [] } q with
  | error _ => rw [hInit] at hFault; cases hFault
  | ok s0 =>
    rw [hInit] at hFault
    dsimp only at hFault
    cases hN : runNStepsTb p { bodyMeta := [] } n s0 with
    | none => rw [hN] at hFault; cases hFault
    | some sn =>
      rw [hN] at hFault
      dsimp only at hFault
      cases hStep : evalStepTbWith p { bodyMeta := [] } 0 sn with
      | step _ => rw [hStep] at hFault; cases hFault
      | done _ => rw [hStep] at hFault; cases hFault
      | fault k =>
        have hReach : ReachesResultTbWith p { bodyMeta := [] } q
            (.fault k) := by
          unfold ReachesResultTbWith
          rw [hInit]
          exact ⟨sn, runNStepsTb_reaches p { bodyMeta := [] } n s0 sn hN, 0,
            rfl, hStep⟩
        exact hWf'.2 k hReach

@[expose] noncomputable def ucCellStructTy : MirTy :=
  .struct_ { id := 9901, size := 4, alignLog2 := 2, fieldOffsets := [0] } [u32Ty]

@[expose] noncomputable def ucGetWriteBody (withMeta : Bool) : Body :=
  { argumentCount := 1
    isUnsafe := true
    identity := "anneal::d3a::body_tbmeta_unsafecell_write"
    locals := [u32Ty, .ref .shared ucCellStructTy, .rawPtr .mut u32Ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.unsafeCellGet u32Ty) [.copy ⟨1, []⟩] ⟨2, []⟩
          (some 1) .continue_ },
      { statements := [
          .assign ⟨2, [.deref]⟩ (.use (.constant ⟨u32Ty, .scalar 77⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩))
        ]
        terminator := .return_ }
    ]
    tbMeta := if withMeta then { localFacts := [(1, { isFreeze := false })] }
      else { localFacts := [] } }

@[expose] noncomputable def ucGetWriteProg (withMeta : Bool) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [ucGetWriteBody withMeta] }

@[expose] noncomputable def ucGetQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[{
      allocId := 1
      alignLog2 := 2
      mutability := .mut
      bytes := [
        AllocByte.init 11 none, AllocByte.init 0 none,
        AllocByte.init 0 none, AllocByte.init 0 none]
      live := true }]⟩ }

@[expose] noncomputable def ucGetUpdatedMem : CallerMemory :=
  ⟨[{
    allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := [
      AllocByte.init 77 none, AllocByte.init 0 none,
      AllocByte.init 0 none, AllocByte.init 0 none]
    live := true }]⟩

/-- Positive & negative `UnsafeCell::get` + interior write canary directly
through `MirProfileV3Tb` (zero external `TbProgramMeta`):
- Positive (`withMeta = true`): `Body.tbMeta` marks local `1` unfrozen
  (`isFreeze := false`), so `MirProfileV3Tb.wellFormed`, `produces`,
  `entryDom`, and `returnValid` all hold.
- Negative (`withMeta = false`): omitting `Body.tbMeta` defaults local `1` to
  `isFreeze := true`, so `CoreCallOp.unsafeCellGet` fails closed with
  `.fault .unsupported`, refuting `MirProfileV3Tb.wellFormed`. -/
theorem canary_d3a_body_tbmeta_unsafecell_get_live_under_mir_profile_v3_tb :
    MirProfileV3Tb.programAdmitted (ucGetWriteProg true) = true ∧
    MirProfileV3Tb.bodyAdmitted (ucGetWriteProg true) (ucGetWriteBody true) = true ∧
    MirProfileV3Tb.entryDom (ucGetWriteBody true) ucGetQuery ∧
    MirProfileV3Tb.wellFormed (ucGetWriteProg true) ucGetQuery ∧
    MirProfileV3Tb.produces (ucGetWriteProg true) ucGetQuery
      (.returned (u32Val 77) ucGetUpdatedMem) ∧
    MirProfileV3Tb.returnValid (ucGetWriteBody true) (u32Val 77) ucGetUpdatedMem ∧
    ¬ MirProfileV3Tb.wellFormed (ucGetWriteProg false) ucGetQuery := by
  have hPos := mirProfileV3Tb_of_run_done (ucGetWriteProg true) ucGetQuery 12
    (.returned ⟨u32Val 77, ucGetUpdatedMem⟩)
    (.returned (u32Val 77) ucGetUpdatedMem) rfl rfl
  have hNeg := mirProfileV3Tb_not_wellFormed_of_unsupported_step
    (ucGetWriteProg false) ucGetQuery 0 rfl
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, hPos.1, hPos.2,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, hNeg⟩

@[expose] noncomputable def pairFreezeEmbeddedBody (targetField : FieldIdx)
    (withMeta : Bool) : Body :=
  { argumentCount := 1
    isUnsafe := true
    identity := "anneal::d3a::body_tbmeta_mixed_pair"
    locals := [u32Ty, .ref .shared cellPairTy, .rawPtr .shared u32Ty, .rawPtr .mut u32Ty]
    basicBlocks := [{
      statements := [
        .assign ⟨2, []⟩ (.addressOf .shared ⟨1, [.deref, .field targetField u32Ty]⟩),
        .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .mut u32Ty)),
        .assign ⟨3, [.deref]⟩ (.use (.constant ⟨u32Ty, .scalar 77⟩)),
        .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .field 0 u32Ty]⟩))
      ]
      terminator := .return_
    }]
    tbMeta := if withMeta then {
      localFacts := [(1, {
        isUnpin := true
        isUnsafeUnpin := true
        isFreeze := false
        freezeSpans := [
          { offset := 0, size := 4, frozen := true },
          { offset := 4, size := 4, frozen := false }
        ]
      })]
    } else { localFacts := [] } }

@[expose] noncomputable def pairFreezeEmbeddedProg (targetField : FieldIdx)
    (withMeta : Bool) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [pairFreezeEmbeddedBody targetField withMeta] }

@[expose] noncomputable def pairFreezeUpdatedMem : CallerMemory :=
  ⟨[{
    allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := [
      AllocByte.init 11 none, AllocByte.init 0 none, AllocByte.init 0 none, AllocByte.init 0 none,
      AllocByte.init 77 none, AllocByte.init 0 none, AllocByte.init 0 none, AllocByte.init 0 none]
    live := true }]⟩

/-- Positive & negative per-byte `freezeSpans` canary directly through
`MirProfileV3Tb` (zero external `TbProgramMeta`):
- Positive (`targetField = 1, withMeta = true`): writing unfrozen offset
  `[4..8)` succeeds under `MirProfileV3Tb.wellFormed` and
  `MirProfileV3Tb.produces`.
- Negative A (`targetField = 0, withMeta = true`): writing frozen offset
  `[0..4)` traps UB (`MirProfileV3Tb.faultsUB` and
  `¬ MirProfileV3Tb.wellFormed`).
- Negative B (`targetField = 1, withMeta = false`): dropping `Body.tbMeta`
  defaults offset `[4..8)` to `isFreeze := true` and traps UB. -/
theorem canary_d3a_body_tbmeta_freeze_spans_live_under_mir_profile_v3_tb :
    MirProfileV3Tb.wellFormed (pairFreezeEmbeddedProg 1 true) pairFreezeQuery ∧
    MirProfileV3Tb.produces (pairFreezeEmbeddedProg 1 true) pairFreezeQuery
      (.returned (u32Val 11) pairFreezeUpdatedMem) ∧
    MirProfileV3Tb.faultsUB (pairFreezeEmbeddedProg 0 true) pairFreezeQuery ∧
    ¬ MirProfileV3Tb.wellFormed (pairFreezeEmbeddedProg 0 true) pairFreezeQuery ∧
    MirProfileV3Tb.faultsUB (pairFreezeEmbeddedProg 1 false) pairFreezeQuery ∧
    ¬ MirProfileV3Tb.wellFormed (pairFreezeEmbeddedProg 1 false) pairFreezeQuery := by
  have hPos := mirProfileV3Tb_of_run_done (pairFreezeEmbeddedProg 1 true)
    pairFreezeQuery 20 (.returned ⟨u32Val 11, pairFreezeUpdatedMem⟩)
    (.returned (u32Val 11) pairFreezeUpdatedMem) rfl rfl
  have hNegFrozen := mirProfileV3Tb_of_run_ub (pairFreezeEmbeddedProg 0 true)
    pairFreezeQuery 20 rfl
  have hNegNoMeta := mirProfileV3Tb_of_run_ub (pairFreezeEmbeddedProg 1 false)
    pairFreezeQuery 20 rfl
  exact ⟨hPos.1, hPos.2, hNegFrozen.1, hNegFrozen.2, hNegNoMeta.1, hNegNoMeta.2⟩

@[expose] noncomputable def ucCallerBody : Body :=
  { argumentCount := 1
    isUnsafe := true
    identity := "anneal::d3a::body_tbmeta_uc_caller"
    locals := [u32Ty, .ref .shared ucCellStructTy]
    basicBlocks := [
      { statements := []
        terminator := .call 1 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ]
    tbMeta := { localFacts := [(1, { isFreeze := false })] } }

@[expose] noncomputable def ucCallerCalleeProg (calleeWithMeta : Bool) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [ucCallerBody, ucGetWriteBody calleeWithMeta] }

/-- Normalized initial `StateTb` of `ucCallerCalleeProg true` on
`ucGetQuery`. -/
private noncomputable def calleeS0 : StateTb :=
  (Trusted.MirSemantics.StateTb.mk [(Trusted.MirSemantics.FrameTb.mk 1 (Trusted.MirSemantics.FrameState.mk 0 0 0 [(Trusted.MirSemantics.LocalSlot.immediate (@Option.none _)), (Trusted.MirSemantics.LocalSlot.immediate (@Option.some _ (Trusted.MirSemantics.Val.ptr (Trusted.MirSemantics.PtrVal.mk (@Option.some _ 1) (UInt64.ofNat 0) Trusted.MirAst.IntWidth.isize))))] (@Option.none _) (@Option.none _) (@Option.none _)) [Trusted.MirSemantics.TbTagVal.none, (Trusted.MirSemantics.TbTagVal.ptrTag (@Option.some _ 2))])] 2 3 (Trusted.MirSemantics.MiriTbState.mk [(Trusted.MirSemantics.MiriFrameProtectors.mk 1 [(1, 2)])] [(Trusted.MirSemantics.MiriAllocTree.mk 1 [(Trusted.MirSemantics.MiriTopoNode.mk 1 (@Option.none _) [2]), (Trusted.MirSemantics.MiriTopoNode.mk 2 (@Option.some _ 1) [])] [(Trusted.MirSemantics.MiriSegment.mk 0 4 [(Trusted.MirSemantics.MiriTagEntry.mk 1 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.unique Bool.true Trusted.MirSemantics.MiriSifa.none)), (Trusted.MirSemantics.MiriTagEntry.mk 2 (Trusted.MirSemantics.MiriLocState.mk Trusted.MirSemantics.MiriPerm.cell Bool.false Trusted.MirSemantics.MiriSifa.write))])])]) [] [(1, 1)] (Trusted.MirSemantics.CallerMemory.mk [(Trusted.MirSemantics.Allocation.mk 1 2 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 11) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)]) (Trusted.MirSemantics.MemoryState.mk 2 [(Trusted.MirSemantics.Allocation.mk 1 2 Trusted.MirAst.Mutability.mut [(Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 11) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _)), (Trusted.MirSemantics.AllocByte.init (UInt8.ofNat 0) (@Option.none _))] Bool.true)] []) [])

/-- Interprocedural callee `Body.tbMeta` canary under `MirProfileV3Tb`:
caller (body 0, `isFreeze := false`) calls callee (body 1). Succeeds when
callee carries `Body.tbMeta` (`isFreeze := false`); fails closed when callee
omits `Body.tbMeta`, proving `evalCallTb` / `evalStepTbWith` look up the
callee's own `Body.tbMeta`. -/
theorem canary_d3a_body_tbmeta_callee_live_under_mir_profile_v3_tb :
    MirProfileV3Tb.wellFormed (ucCallerCalleeProg true) ucGetQuery ∧
    MirProfileV3Tb.produces (ucCallerCalleeProg true) ucGetQuery
      (.returned (u32Val 77) ucGetUpdatedMem) ∧
    ¬ MirProfileV3Tb.wellFormed (ucCallerCalleeProg false) ucGetQuery := by
  have hPos := mirProfileV3Tb_of_run_done (ucCallerCalleeProg true) ucGetQuery 6
    (.returned ⟨u32Val 77, ucGetUpdatedMem⟩)
    (.returned (u32Val 77) ucGetUpdatedMem)
    (runProgramTbWith_of_init (ucCallerCalleeProg true) { bodyMeta := [] }
      ucGetQuery 6 calleeS0 _ rfl rfl)
    rfl
  have hNeg := mirProfileV3Tb_not_wellFormed_of_unsupported_step
    (ucCallerCalleeProg false) ucGetQuery 1 rfl
  exact ⟨hPos.1, hPos.2, hNeg⟩

@[expose] noncomputable def retRefBody (withBigPointeeSize : Bool) : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "anneal::d3a::body_tbmeta_ret_ref"
    locals := [.ref .shared u32Ty]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    tbMeta := if withBigPointeeSize then
        { localFacts := [(0, { isDynTrait := true })], pointeeSizes := [(0, 8)] }
      else { localFacts := [] } }

/-- Direct `MirProfileV3Tb.entryDom` (`ValidEntryArgsTb`) and
`MirProfileV3Tb.returnValid` (`ValidMirReturnValTb`) liveness canary:
- `ValidEntryArgsTb` reads `body.tbMeta`: setting `implicitWrites := false`
  admits `twoRefOverlapQuery` where default `tbMeta` rejects it.
- `ValidMirReturnValTb` reads `body.tbMeta`: marking the return slot as a
  dynamically sized pointee (`isDynTrait := true`) of
  `pointeeSizes := [(0, 8)]` bytes rejects a returned pointer into a 4-byte
  allocation, which default `tbMeta` admits as a `&u32`.
-/
theorem canary_d3a_body_tbmeta_entry_return_valid_live :
    MirProfileV3Tb.entryDom { twoRefParamBody with tbMeta := { implicitWrites := false } }
      twoRefOverlapQuery ∧
    ¬ MirProfileV3Tb.entryDom twoRefParamBody twoRefOverlapQuery ∧
    MirProfileV3Tb.returnValid (retRefBody false) (.ptr ⟨some 1, 0, .isize⟩) ucGetUpdatedMem ∧
    ¬ MirProfileV3Tb.returnValid (retRefBody true) (.ptr ⟨some 1, 0, .isize⟩) ucGetUpdatedMem := by
  refine ⟨⟨rfl, rfl, rfl, fun h => Bool.noConfusion h, rfl⟩, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · intro h
    exact Bool.noConfusion (h.2.2.2.1 rfl)
  · intro h
    exact Bool.noConfusion (Eq.trans h.2.2.2.1.symm rfl : true = false)

end Anneal.MiriTreeBorrows.D3A

end
