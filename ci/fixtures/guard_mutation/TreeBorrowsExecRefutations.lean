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
import Trusted.MirSemantics.Memory
import Trusted.MirSemantics.TreeBorrows
import Trusted.MirSemantics.State
import Trusted.MirSemantics.Step

/-!
# Negative Refutations for Profile v3 Tree Borrows `State`/`Step` Guards

Exercises key Tree Borrows execution-hook soundness and fail-closed admission
guards in `Trusted.MirSemantics.State` and `Trusted.MirSemantics.Step`:

- `tbAccessMem`: missing provenance tag (`tagOpt = none`) on a backed
  allocation faults `.undefined`.
- `initStateTbWith`: invalid entry reference (`!entryRefsValidTb`) faults
  `.undefined`.
- `evalTerminatorTb` (`.coreCall`): enforces `coreCallOperandsAdmittedV2`
  (rejecting `mem::replace` when `dst` is `.indirect`).
- `evalTerminatorTb` (root `.return_`): rejects overlapping returned `&mut`
  values (`!spansPairwiseDisjoint`) and rejects missing protector frames
  (`miriExitCallFrame` error) as `.undefined`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def emptyTbState : StateTb :=
  { frames := []
    nextFrameId := 1
    nextTag := 1
    tbState := { frames := [], allocTrees := [] }
    memTags := []
    allocRootTags := []
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 1, allocations := [] } }

/-- Guard `tb_access_mem_none_tag_ub`: backed allocation access with
`tagOpt = none` must fault `.undefined`. -/
theorem refute_tb_access_mem_none_tag_ub :
    tbAccessMem emptyTbState (some 1) none 0 1 .read = .error .undefined :=
  rfl

private def badRefProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 1
      isUnsafe := false
      identity := "guard::tb_bad_ref"
      locals := [.unit, .ref .shared (.int .i32 false)]
      basicBlocks := [{ statements := [], terminator := .return_ }]
    }] }

private def badRefAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := List.replicate 8 (AllocByte.init 0 none)
    live := true }

private def badRefQuery : Query :=
  { args := [.ptr ⟨some 1, 1, .isize⟩], callerMem := ⟨[badRefAlloc]⟩ }

/-- Guard `tb_init_state_rejects_bad_entry_refs`: `initStateTbWith` rejects
misaligned entry references (even when live and in-bounds for retagging) as
`.error .undefined`. -/
theorem refute_tb_init_state_rejects_bad_entry_refs :
    initStateTbWith badRefProg { bodyMeta := [] } badRefQuery =
      .error .undefined :=
  rfl

private def coreCallIndirectDstBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_core_call_dst"
    locals := [
      .box (.int .i8 false),
      .ref .mut (.box (.int .i8 false)),
      .box (.int .i8 false)
    ]
    basicBlocks := [{
      statements := []
      terminator :=
        .coreCall (.memReplace (.box (.int .i8 false)))
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_
    }] }

private def coreCallIndirectFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate none, .immediate none]
    }
    localTags := [.none, .none, .none] }

private def dummyTbProg (b : Body) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [b] }

/-- Guard `tb_core_call_operands_admitted`: `evalTerminatorTb` `.coreCall`
fails closed `.fault .unsupported` when `coreCallOperandsAdmittedV2` is false
(here `mem::replace` copying a `Box<u8>` operand). -/
theorem refute_tb_core_call_operands_admitted :
    evalTerminatorTb (dummyTbProg coreCallIndirectDstBody) { localFacts := [] }
        coreCallIndirectDstBody
        { statements := []
          terminator :=
            .coreCall (.memReplace (.box (.int .i8 false)))
              [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ }
        coreCallIndirectFrame [] emptyTbState .unwind false false =
      .fault .unsupported :=
  rfl

private def overlapRetTy : MirTy :=
  .tuple [.ref .mut (.int .i8 false), .ref .mut (.int .i8 false)]

private def overlapRetAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 7 none]
    live := true }

private def overlapRetBody : Body :=
  { argumentCount := 0
    isUnsafe := true
    identity := "guard::tb_overlap_ret"
    locals := [overlapRetTy]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def overlapRetFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some (.tuple [
        .ptr ⟨some 1, 0, .isize⟩,
        .ptr ⟨some 1, 0, .isize⟩]))]
    }
    localTags := [.seq [.ptrTag (some 1), .ptrTag (some 1)]] }

private noncomputable def overlapRetState : StateTb :=
  { frames := [overlapRetFrame]
    nextFrameId := 2
    nextTag := 2
    tbState :=
      miriInitAllocTree
        { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
        1 1 1
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[overlapRetAlloc]⟩
    mem := { nextAllocId := 2, allocations := [overlapRetAlloc] } }

/-- Guard `tb_root_return_rejects_overlapping_mut`: returning overlapping
`(&mut u8, &mut u8)` from root `.return_` must fault `.undefined`. -/
theorem refute_tb_root_return_rejects_overlapping_mut :
    evalTerminatorTb (dummyTbProg overlapRetBody) { localFacts := [] } overlapRetBody
        { statements := [], terminator := .return_ }
        overlapRetFrame [] overlapRetState .unwind false false =
      .fault .undefined :=
  rfl

private def unitRetBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_missing_frame_ret"
    locals := [.unit]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def unitRetFrame : FrameTb :=
  { frameId := 99
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some .unit)]
    }
    localTags := [.none] }

/-- Guard `tb_root_return_exits_call_frame`: root `.return_` with a missing
protector frame id must fault `.undefined` via `miriExitCallFrame`. -/
theorem refute_tb_root_return_exits_call_frame :
    evalTerminatorTb (dummyTbProg unitRetBody) { localFacts := [] } unitRetBody
        { statements := [], terminator := .return_ }
        unitRetFrame [] emptyTbState .unwind false false =
      .fault .undefined :=
  rfl

private def disabledRetBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_disabled_ret"
    locals := [.ref .mut (.int .i8 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def disabledRetFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    }
    localTags := [.ptrTag (some 2)] }

private noncomputable def disabledRetState : StateTb :=
  { frames := [disabledRetFrame]
    nextFrameId := 2
    nextTag := 3
    tbState := {
      frames := [{ frameId := 1, protectedTags := [] }]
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
            { tag := 2, loc := { perm := .disabled, accessed := true, sifa := .none } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[overlapRetAlloc]⟩
    mem := { nextAllocId := 2, allocations := [overlapRetAlloc] } }

/-- Guard `tb_root_return_retags_ret_val`: returning a `.disabled` `&mut u8`
from root `.return_` must fault `.undefined` via `tbReborrowVal`. -/
theorem refute_tb_root_return_retags_ret_val :
    evalTerminatorTb (dummyTbProg disabledRetBody) { localFacts := [] } disabledRetBody
        { statements := [], terminator := .return_ }
        disabledRetFrame [] disabledRetState .unwind false false =
      .fault .undefined :=
  rfl

private def vecOverlapProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := false
      identity := "guard::tb_vec_overlap"
      locals := [.unit, .vec (.int .i8 false), .ref .shared (.int .i8 false)]
      basicBlocks := [{ statements := [], terminator := .return_ }]
    }] }

private def vecOverlapQuery : Query :=
  { args := [
      .vec ⟨some 1, 0, .isize⟩ 1 1,
      .ptr ⟨some 1, 0, .isize⟩
    ]
    callerMem := ⟨[overlapRetAlloc]⟩ }

/-- Guard `tb_init_state_rejects_vec_overlap`: `initStateTbWith` rejects
overlapping `(Vec<u8>, &u8)` entry arguments as `.error .undefined` even when
`implicitWrites = false`. -/
theorem refute_tb_init_state_rejects_vec_overlap :
    initStateTbWith vecOverlapProg
        { bodyMeta := [(0, { implicitWrites := false })] } vecOverlapQuery =
      .error .undefined :=
  rfl

private def nestedHeapOverlapProg : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      isUnsafe := false
      identity := "guard::tb_nested_heap_overlap"
      locals := [
        .unit,
        .ref .mut (.box (.int .i8 false)),
        .ref .shared (.int .i8 false)
      ]
      basicBlocks := [{ statements := [], terminator := .return_ }]
    }] }

private def nestedBoxSlotAlloc : Allocation :=
  { allocId := 2
    alignLog2 := 3
    mutability := .mut
    bytes := List.replicate 8 (AllocByte.init 0 (some 1))
    live := true }

private def nestedHeapOverlapQuery : Query :=
  { args := [
      .ptr ⟨some 2, 0, .isize⟩,
      .ptr ⟨some 1, 0, .isize⟩
    ]
    callerMem := ⟨[overlapRetAlloc, nestedBoxSlotAlloc]⟩ }

/-- Guard `tb_init_state_rejects_nested_heap_overlap`: `initStateTbWith`
rejects `(&mut Box<u8>, &u8)` whose nested heap buffer aliases the `&u8`
argument as `.error .undefined` even when `implicitWrites = false`. -/
theorem refute_tb_init_state_rejects_nested_heap_overlap :
    initStateTbWith nestedHeapOverlapProg
        { bodyMeta := [(0, { implicitWrites := false })] }
        nestedHeapOverlapQuery =
      .error .undefined :=
  rfl

private def sliceLenIndirectDstBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_core_call_indirect_dst"
    locals := [.int .isize false, .ref .shared (.slice (.int .i8 false))]
    basicBlocks := [{
      statements := []
      terminator :=
        .coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
    }] }

private def sliceLenIndirectFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.indirect ⟨1, 0⟩, .immediate none]
    }
    localTags := [.none, .none] }

/-- Guard `tb_core_call_rejects_indirect_dst`: `evalTerminatorTb` `.coreCall`
fails closed `.fault .unsupported` when `dst` is an `.indirect` stack slot
(even for ops admitted by `coreCallOperandsAdmittedV2` such as `.sliceLen`). -/
theorem refute_tb_core_call_rejects_indirect_dst :
    evalTerminatorTb (dummyTbProg sliceLenIndirectDstBody) { localFacts := [] }
        sliceLenIndirectDstBody
        { statements := []
          terminator :=
            .coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ }
        sliceLenIndirectFrame [] emptyTbState .unwind false false =
      .fault .unsupported :=
  rfl

private def sysrootInPlaceBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_sysroot_inplace_arg"
    locals := [.int .i8 false, .int .i8 false, .int .i8 false]
    basicBlocks := [{
      statements := []
      terminator :=
        .sysrootCall { kind := .wrappingAdd, width := .i8, signed := false }
          [.move ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_
    }] }

private def sysrootInPlaceFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .indirect ⟨1, 0⟩, .immediate none]
    }
    localTags := [.none, .none, .none] }

/-- Guard `tb_sysroot_call_rejects_inplace_args`: `evalTerminatorTb`
`.sysrootCall` fails closed `.fault .unsupported` when an argument moves an
`.indirect` local (`callInPlaceArgsV2`). -/
theorem refute_tb_sysroot_call_rejects_inplace_args :
    evalTerminatorTb (dummyTbProg sysrootInPlaceBody) { localFacts := [] }
        sysrootInPlaceBody
        { statements := []
          terminator :=
            .sysrootCall { kind := .wrappingAdd, width := .i8, signed := false }
              [.move ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ }
        sysrootInPlaceFrame [] emptyTbState .unwind false false =
      .fault .unsupported :=
  rfl

private def tbExecHeapRawMixBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_exec_heap_raw_mix"
    locals := [.unit, .vec (.int .i8 false), .rawPtr .mut (.int .i64 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def tbExecHeapRawMixProg : Program :=
  { scope := .unit
    bodies := [tbExecHeapRawMixBody]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3 }

/-- Guard `tb_init_state_rejects_heap_handle_raw_ptr_mix`: `initStateTbWith`
fails closed `.error .unsupported` when the entry body mixes a `Vec` local with
a raw pointer local. -/
theorem refute_tb_init_state_rejects_heap_handle_raw_ptr_mix :
    initStateTbWith tbExecHeapRawMixProg { bodyMeta := [] }
        { args := [], callerMem := ⟨[]⟩ } =
      .error .unsupported :=
  rfl

/-- Guard `tb_call_rejects_heap_handle_raw_ptr_mix`: `bodyCallAdmittedTb`
rejects a callee mixing a `Vec` local with a raw pointer local. -/
theorem refute_tb_call_rejects_heap_handle_raw_ptr_mix :
    bodyCallAdmittedTb tbExecHeapRawMixBody = false :=
  rfl

private def tbCallerHeapBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_caller_heap"
    locals := [.unit, .vec (.int .i8 false)]
    basicBlocks := [{
      statements := []
      terminator := .call 1 [] ⟨0, []⟩ (some 0) .continue_
    }] }

private def tbCalleeRawBody : Body :=
  { argumentCount := 0
    isUnsafe := false
    identity := "guard::tb_callee_raw"
    locals := [.unit, .rawPtr .mut (.int .i64 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def tbCrossHeapRawProg : Program :=
  { scope := .unit
    bodies := [tbCallerHeapBody, tbCalleeRawBody]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3 }

private def tbCallerHeapFrame : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate none]
    }
    localTags := [.none, .none] }

/-- Guard `tb_call_rejects_caller_heap_callee_raw`: `evalCallTb` fails closed
`.fault .unsupported` when an active caller frame reaches a `Vec`/`Box` handle
and the callee uses a raw pointer. -/
theorem refute_tb_call_rejects_caller_heap_callee_raw :
    evalCallTb { bodyMeta := [] } tbCrossHeapRawProg tbCallerHeapBody
        tbCallerHeapFrame [] emptyTbState 1 [] ⟨0, []⟩ (some 0) .continue_ =
      .fault .unsupported :=
  rfl

private def tbDynU32Ty : MirTy := .int .i32 false

private def tbDynSmallStruct : MirTy :=
  .struct_ { id := 1, size := 4, alignLog2 := 2, fieldOffsets := [0] } [tbDynU32Ty]

private def tbDynMutCallee : Body :=
  { argumentCount := 1
    isUnsafe := false
    identity := "guard::tb_dyn_mut_callee"
    locals := [tbDynU32Ty, .ref .mut tbDynSmallStruct]
    basicBlocks := [{
      statements := [.assign ⟨0, []⟩ (.use (.constant ⟨tbDynU32Ty, .scalar 1⟩))]
      terminator := .return_
    }] }

private def tbDynVt : VTableDesc :=
  { traitId := 0
    concreteTy := tbDynSmallStruct
    size := 4
    alignLog2 := 2
    methods := [{ slotIdx := 0, callee := 0, requiresMut := true }] }

private def tbDynSharedCaller : Body :=
  { argumentCount := 1
    isUnsafe := false
    identity := "guard::tb_dyn_shared_caller"
    locals := [tbDynU32Ty, .ref .shared (.dynTrait 0)]
    basicBlocks := [{
      statements := []
      terminator := .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
    }]
    vtables := [tbDynVt] }

private def tbDynSmallAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none]
    live := true }

/-- Guard `tb_dyn_retag_srw_not_frozen`: `tbDynRetagFacts` maps
`RetagPermV2.sharedReadWrite` (`&dyn Trait`) to `isFreeze = false` (`.cell`),
not `isFreeze = true` (`.frozen`). -/
theorem refute_tb_dyn_retag_srw_not_frozen :
    (tbDynRetagFacts .shared (.dynTrait 0) { isFreeze := true }).isFreeze = false :=
  rfl

/-- Guard `tb_init_state_rejects_incoherent_vtables`: `initStateTbWith` fails
closed `.error .unsupported` when `body.vtables` disagrees with `p.vtables`. -/
theorem refute_tb_init_state_rejects_incoherent_vtables :
    let prog : Program := {
      scope := .unit
      bodies := [tbDynMutCallee, { tbDynSharedCaller with vtables := [] }]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 3
      vtables := [tbDynVt]
    }
    initStateTbWith prog { bodyMeta := [] }
        { args := [.dynPtr ⟨some 1, 0, .isize⟩ 0], callerMem := ⟨[tbDynSmallAlloc]⟩ } =
      .error .unsupported :=
  rfl

/-- Guard `tb_vtable_call_rejects_shared_mut_slot`: `evalVtableCallTb` fails
closed `.fault .undefined` when calling a `requiresMut = true` slot through a
shared `&dyn Trait` receiver. -/
theorem refute_tb_vtable_call_rejects_shared_mut_slot :
    let prog : Program := {
      scope := .unit
      bodies := [{ tbDynMutCallee with vtables := [tbDynVt] }, tbDynSharedCaller]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 3
      vtables := [tbDynVt]
    }
    let st : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 2
      tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[tbDynSmallAlloc]⟩
      mem := { allocations := [tbDynSmallAlloc], nextAllocId := 2 }
    }
    let fr : FrameTb := {
      frameId := 1
      frame := {
        defId := 1, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0))]
      }
      localTags := [.none, .ptrTag (some 1)]
    }
    evalVtableCallTb { bodyMeta := [] } prog tbDynSharedCaller fr [] st
        0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined :=
  rfl

/-- Guard `tb_vtable_call_protects_self`: `evalVtableCallTb` retags the
unpacked concrete receiver under `calleeFid` (`tbRetagParamsLoop`), allocating
a fresh protected child tag (`nextTag` advances from 2 to 3). -/
theorem refute_tb_vtable_call_protects_self :
    let mutCaller : Body := {
      argumentCount := 1
      isUnsafe := false
      identity := "guard::tb_dyn_mut_caller"
      locals := [tbDynU32Ty, .ref .mut (.dynTrait 0)]
      basicBlocks := [{
        statements := []
        terminator := .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      vtables := [tbDynVt]
    }
    let prog : Program := {
      scope := .unit
      bodies := [{ tbDynMutCallee with vtables := [tbDynVt] }, mutCaller]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 3
      vtables := [tbDynVt]
    }
    let st : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 2
      tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[tbDynSmallAlloc]⟩
      mem := { allocations := [tbDynSmallAlloc], nextAllocId := 2 }
    }
    let fr : FrameTb := {
      frameId := 1
      frame := {
        defId := 1, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0))]
      }
      localTags := [.none, .ptrTag (some 1)]
    }
    match evalVtableCallTb { bodyMeta := [] } prog mutCaller fr [] st
        0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ with
    | .step st' => st'.nextTag = 3
    | _ => False :=
  rfl

private def tbUnsafeCellU32Ty : MirTy :=
  .struct_ { id := 9901, size := 4, alignLog2 := 2, fieldOffsets := [0] }
    [.int .i32 false]

/-- Guard `tb_core_recv_facts_rejects_projected_ref`: `tbCoreRecvFacts` fails
closed `.error .unsupported` when a `.ref` receiver is projected and
`tmeta.localFacts` is non-empty. -/
theorem refute_tb_core_recv_facts_rejects_projected_ref :
    tbCoreRecvFacts { localFacts := [(1, { isFreeze := false })] }
        [.copy ⟨1, [.field 0 (.ref .shared tbUnsafeCellU32Ty)]⟩]
        [(.ref .shared tbUnsafeCellU32Ty, .ptr ⟨some 1, 0, .isize⟩)] =
      .error .unsupported :=
  rfl

/-- Guards `tb_call_indirect_forged_scalar_ub`,
`tb_call_indirect_protects_params`, `tb_call_indirect_abi_mismatch_ub`,
`tb_call_indirect_unwinding_call_abi`, and
`tb_body_call_admitted_rejects_unwinding_abi`: `evalCallIndirectTb` faults
`.undefined` on a forged integer fn pointer and on Rust <-> C ABI mismatches,
fails closed `.unsupported` on unwinding call-site ABIs (even on forged
scalars) and on unwinding callee bodies in `bodyCallAdmittedTb`, and retags
reference parameters under the fresh callee `FnEntry` protector (advancing
`nextTag` from `2` to `3`) for both `.rust` and matching `.c false` indirect
calls. -/
theorem refute_tb_call_indirect_guards :
    let u32Ty : MirTy := .int .i32 false
    let refMutU32 : MirTy := .ref .mut u32Ty
    let callee : Body := {
      argumentCount := 1
      locals := [u32Ty, refMutU32]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::tb_indirect_callee"
    }
    let cCallee : Body := { callee with
      identity := "guard_mutation::tb_indirect_callee_c"
      abi := .c false
    }
    let cUnwindCallee : Body := { callee with
      identity := "guard_mutation::tb_indirect_callee_c_unwind"
      abi := .c true
    }
    let sysUnwindCallee : Body := { callee with
      identity := "guard_mutation::tb_indirect_callee_sys_unwind"
      abi := .system true
    }
    let caller : Body := {
      argumentCount := 2
      locals := [u32Ty, .fnPtr 1, refMutU32]
      basicBlocks := [{
        statements := []
        terminator :=
          .callIndirect .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "guard_mutation::tb_indirect_caller"
    }
    let prog : Program := {
      bodies := [callee, cCallee, caller]
      entryDefId := 2
      pointerWidthBits := 64
      mirProfileVersion := 3
      scope := .crate
    }
    let st : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 2
      tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[tbDynSmallAlloc]⟩
      mem := { allocations := [tbDynSmallAlloc], nextAllocId := 2 }
    }
    let frForged : FrameTb := {
      frameId := 1
      frame := {
        defId := 2, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none,
                   .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 0x1000⟩)),
                   .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      }
      localTags := [.none, .none, .ptrTag (some 1)]
    }
    let frOk : FrameTb := {
      frameId := 1
      frame := {
        defId := 2, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none,
                   .immediate (some (.ptr ⟨some 0, UInt64.ofNat 1, .isize⟩)),
                   .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      }
      localTags := [.none, .none, .ptrTag (some 1)]
    }
    let frC : FrameTb := {
      frameId := 1
      frame := {
        defId := 2, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none,
                   .immediate (some (.ptr ⟨some 0, UInt64.ofNat 2, .isize⟩)),
                   .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      }
      localTags := [.none, .none, .ptrTag (some 1)]
    }
    evalCallIndirectTb { bodyMeta := [] } prog caller frForged [] st
      .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectTb { bodyMeta := [] } prog caller frForged [] st
      (.c true) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .unsupported ∧
    evalCallIndirectTb { bodyMeta := [] } prog caller frC [] st
      .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectTb { bodyMeta := [] } prog caller frOk [] st
      (.c false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    (match evalCallIndirectTb { bodyMeta := [] } prog caller frOk [] st
        .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ with
     | .step st' => st'.nextTag = 3
     | _ => False) ∧
    (match evalCallIndirectTb { bodyMeta := [] } prog caller frC [] st
        (.c false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ with
     | .step st' => st'.nextTag = 3
     | _ => False) ∧
    bodyCallAdmittedTb cUnwindCallee = false ∧
    bodyCallAdmittedTb sysUnwindCallee = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `struct RefPair { r: &mut i64, x: i64 }`. -/
private def nestedRefPairTy : MirTy :=
  .struct_ { id := 9910, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
    [.ref .mut (.int .i64 false), .int .i64 false]

/-- Allocation `2` holds a `RefPair` whose `r` points into allocation `3`,
which does not exist. -/
private def danglingNestedRefMem : MemoryState :=
  { nextAllocId := 3
    allocations := [{
      allocId := 2
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (AllocByte.init 0 (some 3)) ++
        List.replicate 8 (AllocByte.init 0 none)
      live := true }] }

/-- Guard `tb_entry_refs_follow_nested_refs`: an entry `&mut RefPair` whose
stored reference dangles is not valid, because entry validity follows
references behind references (`tbEntryNestedRefsValid`). -/
theorem refute_tb_entry_refs_follow_nested_refs :
    entryRefsValidTb {} danglingNestedRefMem 1 [.ref .mut nestedRefPairTy]
      [.ptr ⟨some 2, 0, .isize⟩] = false :=
  rfl

/-- Guard `tb_struct_field_refuses_ref_to_pointer`: a Tree Borrows struct
field may not be a reference to a reference or to a raw pointer. -/
theorem refute_tb_struct_field_refuses_ref_to_pointer :
    isSupportedTbStructFieldTy (.ref .mut (.ref .mut (.int .i64 false))) = false ∧
    isSupportedTbStructFieldTy (.ref .shared (.rawPtr .mut (.int .i64 false))) = false :=
  ⟨rfl, rfl⟩

end GuardMutation
