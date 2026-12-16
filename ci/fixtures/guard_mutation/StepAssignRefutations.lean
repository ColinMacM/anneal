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
import Trusted.MirSemantics.Step.AssignV2
import StepAssignSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.Step.AssignV2`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Shared locals for the `Range` aggregate hazard refutations: `_1` is the
immediate `Range<usize>` `10..20` and `_2` an immediate `usize`. -/
noncomputable def rangeHazLocals : List MirTy × List LocalSlot :=
  ([.unit, .range (.int .isize false), .int .isize false],
   [.immediate none, .immediate (some (.range 10 20)),
    .immediate (some (.scalar ⟨.isize, false, 5⟩))])

/-- Shared locals for the `Option` payload hazard refutations:
`_1 : (Option<u32>, u32)`, `_2 : Option<u32>`, and
`_3 : (u32, u32, Option<u32>)`, all immediate. -/
noncomputable def optHazLocals : List MirTy × List LocalSlot :=
  let u32Ty : MirTy := .int .i32 false
  ([.unit, .tuple [.option u32Ty, u32Ty], .option u32Ty,
    .tuple [u32Ty, u32Ty, .option u32Ty]],
   [.immediate none,
    .immediate (some (.tuple [.optionVal (some (.scalar ⟨.i32, false, 7⟩)),
      .scalar ⟨.i32, false, 1⟩])),
    .immediate (some (.optionVal none)),
    .immediate (some (.tuple [.scalar ⟨.i32, false, 1⟩,
      .scalar ⟨.i32, false, 2⟩,
      .optionVal (some (.scalar ⟨.i32, false, 3⟩))]))])

/-- Guard `step_v2_write_readonly`: storing through `*const u8`
(`ptrMut = .shared`) into a live `.mut` allocation faults with `.undefined`. -/
theorem refute_step_v2_write_readonly :
    (match writePlaceV2
        [.unit, .rawPtr .shared (.int .i8 false)]
        [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.init 0 none]
            live := true
          }], nextAllocId := 2 }
        { localId := 1, projection := [.deref] }
        (.int .i8 false)
        (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Body with locals `_0 : ()` and `_1 : *mut ()`, whose only statement
`*_1 = PtrMetadata(move _1)` moves out of the pointer it stores through. -/
noncomputable def bodyStoreThroughMovedPtr : Body := {
  argumentCount := 1
  locals := [.unit, .rawPtr .mut .unit]
  basicBlocks := [{
    statements := [.assign ⟨1, [.deref]⟩
      (.unaryOp .ptrMetadata (.move ⟨1, []⟩))]
    terminator := .return_
  }]
}

/-- Guard `step_v2_assign_resolves_destination_first`: an assignment resolves
its destination before its rvalue runs, so `*_1 = PtrMetadata(move _1)` stores
through the pointer `_1` held before the move instead of faulting on the
moved-out slot. -/
theorem refute_step_v2_assign_resolves_destination_first :
    (match evalStatementV2 bodyStoreThroughMovedPtr
        { defId := 0, blockIdx := 0, stmtIdx := 0,
          locals := [.immediate (some .unit),
            .immediate (some (.ptr ⟨some 1, 0, .isize⟩))] }
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := []
            live := true
          }], nextAllocId := 2 }
        {}
        (.assign ⟨1, [.deref]⟩ (.unaryOp .ptrMetadata (.move ⟨1, []⟩))) with
     | .step _ => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_resolve_deref_proj_propagates_ub`: resolving an out-of-bounds
`ConstantIndex` through `&mut [u8; 4]` propagates `.error .undefined` rather
than collapsing it to `.error .unsupported`. -/
theorem refute_step_v2_resolve_deref_proj_propagates_ub :
    (match resolvePlaceDestV2
        [.unit, .ref .mut (.array (.int .i8 false) 4)]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.init 0 none, .init 0 none, .init 0 none, .init 0 none]
            live := true
          }], nextAllocId := 2 }
        { localId := 1, projection := [.deref, .constantIndex 5 4 false] }
        (.int .i8 false) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_resolve_local_proj_validates_first`: assigning to an
out-of-bounds projected immediate local faults `.fault .undefined` during
destination resolution before evaluating an `.unsupported` rvalue, and
`updateValAtProjV2` updates `RangeTo`/`RangeFrom` `.field 0`. -/
theorem refute_step_v2_resolve_local_proj_validates_first :
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .array (.int .i8 false) 4]
      basicBlocks := []
    }
    let frame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none,
        .immediate (some (.array [
          .scalar ⟨.i8, false, 0⟩, .scalar ⟨.i8, false, 0⟩,
          .scalar ⟨.i8, false, 0⟩, .scalar ⟨.i8, false, 0⟩
        ]))]
    }
    let stmt : StatementKind :=
      .assign
        { localId := 1, projection := [.constantIndex 5 4 false] }
        .unsupported
    (match evalStatementV2 body frame emptyMemory
        { allocations := [] } stmt with
     | .fault .undefined => True
     | _ => False) ∧
    (match updateValAtProjV2
        (.rangeTo (.int .isize false)) (.rangeTo 1)
        [.field 0 (.int .isize false)] (.scalar ⟨.isize, false, 7⟩) with
     | .ok (.rangeTo 7) => True
     | _ => False) ∧
    (match updateValAtProjV2
        (.rangeFrom (.int .isize false)) (.rangeFrom 2)
        [.field 0 (.int .isize false)] (.scalar ⟨.isize, false, 9⟩) with
     | .ok (.rangeFrom 9) => True
     | _ => False) :=
  ⟨trivial, trivial, trivial⟩

/-- Guard `step_v2_assign_use_overlap_ub`: `StatementKind.assign` with
`Rvalue.use` / `Rvalue.useRetag` faults `.fault .undefined` on overlapping
non-zero-sized `BackendRepr::Memory` or padded places (`*p = *p` on `[u8; 4]`,
local `a = a` on `[u8; 4]`, and `*p = *p` on padded `(u32, bool)`), while
permitting zero-sized (`[u8; 0]`, `[u32; 0]`), `Scalar` (`u32`,
`([u32; 0], u32)`), padding-free `ScalarPair` (`(u32, u32)`, `(u8, bool)`), and
disjoint element (`a[0] = a[1]`) copies. -/
theorem refute_step_v2_assign_use_overlap_ub :
    let arr4Ty : MirTy := .array u8Ty 4
    let zstArrTy : MirTy := .array (.int .i32 false) 0
    let mem4 : MemoryState := {
      allocations := [{
        allocId := 2
        alignLog2 := 2
        mutability := .mut
        bytes := [.init 1 none, .init 2 none, .init 3 none, .init 4 none]
        live := true
      }]
      nextAllocId := 3
    }
    let bodyPtrArr : Body := {
      argumentCount := 0
      locals := [.unit, .rawPtr .mut arr4Ty]
      basicBlocks := []
    }
    let framePtrArr : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none, .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
    }
    let bodyLocArr : Body := {
      argumentCount := 0
      locals := [.unit, arr4Ty]
      basicBlocks := []
    }
    let frameLocArr : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none, .immediate (some (.array [
        .scalar ⟨.i8, false, 1⟩, .scalar ⟨.i8, false, 2⟩,
        .scalar ⟨.i8, false, 3⟩, .scalar ⟨.i8, false, 4⟩
      ]))]
    }
    let bodyPaddedPair : Body := {
      argumentCount := 0
      locals := [.unit, .tuple [.int .i32 false, .bool]]
      basicBlocks := []
    }
    let framePaddedPair : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none,
        .immediate (some (.tuple [.scalar ⟨.i32, false, 9⟩, .bool true]))]
    }
    let bodyNoPadPair : Body := {
      argumentCount := 0
      locals := [.unit, .tuple [u8Ty, .bool], .tuple [.int .i32 false, .int .i32 false],
                 zstArrTy, .tuple [zstArrTy, .int .i32 false]]
      basicBlocks := []
    }
    let frameNoPadPair : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (.tuple [.scalar ⟨.i8, false, 9⟩, .bool true])),
        .immediate (some (.tuple [.scalar ⟨.i32, false, 1⟩, .scalar ⟨.i32, false, 2⟩])),
        .immediate (some (.array [])),
        .immediate (some (.tuple [.array [], .scalar ⟨.i32, false, 7⟩]))
      ]
    }
    let bodyArrOfArr : Body := {
      argumentCount := 0
      locals := [.unit, .array arr4Ty 2]
      basicBlocks := []
    }
    let vArr4 : Val := .array [
      .scalar ⟨.i8, false, 1⟩, .scalar ⟨.i8, false, 2⟩,
      .scalar ⟨.i8, false, 3⟩, .scalar ⟨.i8, false, 4⟩
    ]
    let frameArrOfArr : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none, .immediate (some (.array [vArr4, vArr4]))]
    }
    -- Negative (must fault `.undefined`):
    (match evalStatementV2 bodyPtrArr framePtrArr mem4 { allocations := [] }
        (.assign { localId := 1, projection := [.deref] }
          (.use (.copy { localId := 1, projection := [.deref] }))) with
     | .fault .undefined => True
     | _ => False) ∧
    (match evalStatementV2 bodyLocArr frameLocArr emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.use (.copy { localId := 1, projection := [] }))) with
     | .fault .undefined => True
     | _ => False) ∧
    (match evalStatementV2 bodyPaddedPair framePaddedPair emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.use (.copy { localId := 1, projection := [] }))) with
     | .fault .undefined => True
     | _ => False) ∧
    (match evalStatementV2 bodyArrOfArr frameArrOfArr emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [.constantIndex 0 2 false] }
          (.use (.copy { localId := 1, projection := [.constantIndex 0 2 false] }))) with
     | .fault .undefined => True
     | _ => False) ∧
    -- Positive anti-overreach (must step cleanly):
    (match evalStatementV2 bodyNoPadPair frameNoPadPair emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.use (.copy { localId := 1, projection := [] }))) with
     | .step _ => True
     | _ => False) ∧
    (match evalStatementV2 bodyNoPadPair frameNoPadPair emptyMemory { allocations := [] }
        (.assign { localId := 2, projection := [] }
          (.use (.copy { localId := 2, projection := [] }))) with
     | .step _ => True
     | _ => False) ∧
    (match evalStatementV2 bodyNoPadPair frameNoPadPair emptyMemory { allocations := [] }
        (.assign { localId := 3, projection := [] }
          (.use (.copy { localId := 3, projection := [] }))) with
     | .step _ => True
     | _ => False) ∧
    (match evalStatementV2 bodyNoPadPair frameNoPadPair emptyMemory { allocations := [] }
        (.assign { localId := 4, projection := [] }
          (.use (.copy { localId := 4, projection := [] }))) with
     | .step _ => True
     | _ => False) ∧
    (match evalStatementV2 bodyArrOfArr frameArrOfArr emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [.constantIndex 0 2 false] }
          (.use (.copy { localId := 1, projection := [.constantIndex 1 2 false] }))) with
     | .step _ => True
     | _ => False) :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Guard `step_v2_assign_aggregate_clobber_unsupported`: in-place `Aggregate`
where an earlier field write (`_1.0`) aliases a later operand (`_1.0` in
`_1 = (_1.1, _1.0)`) fails closed with `.fault .unsupported`, whereas
non-clobbering scalar `_1 = (_1.0, _1.1)` steps cleanly. -/
theorem refute_step_v2_assign_aggregate_clobber_unsupported :
    let u32Ty : MirTy := .int .i32 false
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .tuple [u32Ty, u32Ty]]
      basicBlocks := []
    }
    let frame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none,
        .immediate (some (.tuple [.scalar ⟨.i32, false, 1⟩, .scalar ⟨.i32, false, 2⟩]))]
    }
    (match evalStatementV2 body frame emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.aggregateTuple [
            .copy { localId := 1, projection := [.field 1 u32Ty] },
            .copy { localId := 1, projection := [.field 0 u32Ty] }
          ])) with
     | .fault .unsupported => True
     | _ => False) ∧
    (match evalStatementV2 body frame emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.aggregateTuple [
            .copy { localId := 1, projection := [.field 0 u32Ty] },
            .copy { localId := 1, projection := [.field 1 u32Ty] }
          ])) with
     | .step _ => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `step_v2_assign_aggregate_range_clobber_unsupported`: in-place
`_1 = Range { start: _1.1, end: _1.0 }` reads `_1.0` after the field-0 write
clobbered it (`write_aggregate` copies fields in order), so it fails closed
instead of evaluating both operands against the old `_1`. -/
theorem refute_step_v2_assign_aggregate_range_clobber_unsupported :
    checkAssignCopyHazardV2 rangeHazLocals.1 rangeHazLocals.2 emptyMemory
      (.local 1) (.range (.int .isize false))
      (.aggregateRange (.int .isize false)
        (.copy { localId := 1, projection :=
          [.field 1 (.int .isize false)] })
        (.copy { localId := 1, projection :=
          [.field 0 (.int .isize false)] })) =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_assign_range_field_span`: `Range` field projections on an
immediate local resolve to precise spans, so
`_1 = Range { start: _2, end: _1.1 }` (which reads only the field not yet
written) passes the hazard check. -/
theorem refute_step_v2_assign_range_field_span :
    checkAssignCopyHazardV2 rangeHazLocals.1 rangeHazLocals.2 emptyMemory
      (.local 1) (.range (.int .isize false))
      (.aggregateRange (.int .isize false)
        (.copy { localId := 2, projection := [] })
        (.copy { localId := 1, projection :=
          [.field 1 (.int .isize false)] })) =
      .ok () :=
  rfl

/-- Guard `step_v2_assign_option_payload_span`: an `Option` payload read
`(_3.2 as Some).0` resolves to a sub-span of `_3.2`, so
`_3 = (_1.1, (_3.2 as Some).0, _2)` passes, while
`_1 = (_2, (_1.0 as Some).0)` reads the payload of the already-overwritten
`_1.0` and fails closed. -/
theorem refute_step_v2_assign_option_payload_span :
    let u32Ty : MirTy := .int .i32 false
    checkAssignCopyHazardV2 optHazLocals.1 optHazLocals.2 emptyMemory
      (.local 3) (.tuple [u32Ty, u32Ty, .option u32Ty])
      (.aggregateTuple [
        .copy { localId := 1, projection := [.field 1 u32Ty] },
        .copy { localId := 3, projection :=
          [.field 2 (.option u32Ty), .downcast 1,
            .field 0 u32Ty] },
        .copy { localId := 2, projection := [] }]) = .ok () ∧
    checkAssignCopyHazardV2 optHazLocals.1 optHazLocals.2 emptyMemory
      (.local 1) (.tuple [.option u32Ty, u32Ty])
      (.aggregateTuple [
        .copy { localId := 2, projection := [] },
        .copy { localId := 1, projection :=
          [.field 0 (.option u32Ty), .downcast 1,
            .field 0 u32Ty] }]) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_assign_aggregate_unresolved_operand_unsupported`: a later
`Aggregate` operand whose source span cannot be resolved (here the bare
variant place `_1.0 as Some`) fails closed rather than being treated like a
constant. -/
theorem refute_step_v2_assign_aggregate_unresolved_operand_unsupported :
    let u32Ty : MirTy := .int .i32 false
    checkAssignCopyHazardV2 optHazLocals.1 optHazLocals.2 emptyMemory
      (.local 1) (.tuple [.option u32Ty, u32Ty])
      (.aggregateTuple [
        .copy { localId := 2, projection := [] },
        .copy { localId := 1, projection :=
          [.field 0 (.option u32Ty), .downcast 1] }]) =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_assign_aggregate_deref_ptr_clobber_unsupported`: when an
earlier `Aggregate` field write overwrites the memory holding a pointer local
`_2 : *const u32`, a later `copy (*_2)` operand fails closed with
`.fault .unsupported` (for both array destinations and tuple destinations taking
the conservative `baseSpan` path), whereas reading `*_2` at field 0 before `_2`
is overwritten steps cleanly. -/
theorem refute_step_v2_assign_aggregate_deref_ptr_clobber_unsupported :
    let u32Ty : MirTy := .int .i32 false
    let ptrU32Ty : MirTy := .rawPtr .shared u32Ty
    let arr2Ty : MirTy := .array u32Ty 2
    let tup3Ty : MirTy := .tuple [u32Ty, u32Ty, u32Ty]
    let mem : MemoryState := {
      allocations := [
        { allocId := 1, bytes := [
            .init 1 none, .init 0 none, .init 0 none, .init 0 none
          ], alignLog2 := 2, mutability := .mut, live := true },
        { allocId := 2, bytes := [
            .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
            .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
            .init 0 none, .init 0 none, .init 0 none, .init 0 none
          ], alignLog2 := 3, mutability := .mut, live := true }
      ]
      nextAllocId := 3
    }
    let body : Body := {
      argumentCount := 0
      locals := [
        .unit, u32Ty, ptrU32Ty, .rawPtr .mut arr2Ty, .rawPtr .mut tup3Ty
      ]
      basicBlocks := []
    }
    let frame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (.scalar ⟨.i32, false, 7⟩)),
        .indirect { allocId := 2, offset := 0 },
        .immediate (some (.ptr { allocId := some 2, offsetBytes := 0, width := .isize })),
        .immediate (some (.ptr { allocId := some 2, offsetBytes := 0, width := .isize }))
      ]
    }
    (match evalStatementV2 body frame mem { allocations := [] }
        (.assign { localId := 3, projection := [.deref] }
          (.aggregateArray u32Ty [
            .copy { localId := 1, projection := [] },
            .copy { localId := 2, projection := [.deref] }
          ])) with
     | .fault .unsupported => True
     | _ => False) ∧
    (match checkAggregateCopyHazardLoopV2 body.locals frame.locals mem
        (.memRange 2 0 12) tup3Ty false 0 [] [u32Ty, u32Ty, u32Ty] [
          .copy { localId := 1, projection := [] },
          .copy { localId := 2, projection := [.deref] },
          .copy { localId := 1, projection := [] }
        ] with
     | .error .unsupported => True
     | _ => False) ∧
    (match checkAggregateCopyHazardLoopV2 body.locals frame.locals mem
        (.memRange 2 0 12) tup3Ty false 0 [] [u32Ty, u32Ty, u32Ty] [
          .copy { localId := 2, projection := [.deref] },
          .copy { localId := 1, projection := [] },
          .copy { localId := 1, projection := [] }
        ] with
     | .ok () => True
     | _ => False) ∧
    (match evalStatementV2 body frame mem { allocations := [] }
        (.assign { localId := 3, projection := [.deref] }
          (.aggregateArray u32Ty [
            .copy { localId := 2, projection := [.deref] },
            .copy { localId := 1, projection := [] }
          ])) with
     | .step _ => True
     | _ => False) :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Guard `step_v2_assign_aggregate_field_overlap_ub`: in-place `Aggregate`
copying a `BackendRepr::Memory` field onto itself (`_1 = (_1.0, _1.1)` on
`([u8; 4], [u8; 4])`) faults `.fault .undefined`. -/
theorem refute_step_v2_assign_aggregate_field_overlap_ub :
    let arr4Ty : MirTy := .array u8Ty 4
    let vArr4 : Val := .array [
      .scalar ⟨.i8, false, 1⟩, .scalar ⟨.i8, false, 2⟩,
      .scalar ⟨.i8, false, 3⟩, .scalar ⟨.i8, false, 4⟩
    ]
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .tuple [arr4Ty, arr4Ty]]
      basicBlocks := []
    }
    let frame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none, .immediate (some (.tuple [vArr4, vArr4]))]
    }
    (match evalStatementV2 body frame emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.aggregateTuple [
            .copy { localId := 1, projection := [.field 0 arr4Ty] },
            .copy { localId := 1, projection := [.field 1 arr4Ty] }
          ])) with
     | .fault .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_assign_repeat_overlap_ub`: in-place `Rvalue.repeat_`
copying a `BackendRepr::Memory` element `a[0]` into `a = [a[0]; 2]` faults
`.fault .undefined`, while `a = [a[1]; 2]` (disjoint from `a[0]`) steps
cleanly. -/
theorem refute_step_v2_assign_repeat_overlap_ub :
    let arr4Ty : MirTy := .array u8Ty 4
    let vArr4 : Val := .array [
      .scalar ⟨.i8, false, 1⟩, .scalar ⟨.i8, false, 2⟩,
      .scalar ⟨.i8, false, 3⟩, .scalar ⟨.i8, false, 4⟩
    ]
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .array arr4Ty 2]
      basicBlocks := []
    }
    let frame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none, .immediate (some (.array [vArr4, vArr4]))]
    }
    (match evalStatementV2 body frame emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.repeat_ (.copy { localId := 1, projection := [.constantIndex 0 2 false] })
            arr4Ty 2)) with
     | .fault .undefined => True
     | _ => False) ∧
    (match evalStatementV2 body frame emptyMemory { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.repeat_ (.copy { localId := 1, projection := [.constantIndex 1 2 false] })
            arr4Ty 2)) with
     | .step _ => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- A padding-free stand-in for `MemoryId`, a `struct Node` with fields
`tag: u64`, `id: u64`, and `parent: Option<Box<Node>>` (layout id `7`, fields
at `[16, 0, 8]`), closed. -/
noncomputable def sRecTy : MirTy :=
  .recAdt 7 (.struct_ ⟨7, 24, 3, [16, 0, 8]⟩
    [.int .i64 false, .int .i64 false, .option (.box (.recSelf 7))])

/-- The unfolded `parent` field type of `sRecTy`. -/
noncomputable def sRecParentTy : MirTy := .option (.box sRecTy)

/-- Body mutating field `1` (`id: u64`) of an immediate `sRecTy` local `_1`. -/
noncomputable def sRecFieldAssignBody : Body := {
  identity := "rec_field_assign"
  argumentCount := 1
  locals := [sRecTy, sRecTy]
  basicBlocks := [{
    statements := [
      .assign ⟨1, [.field 1 (.int .i64 false)]⟩
        (.use (.constant ⟨.int .i64 false, .scalar (BitVec.ofNat 128 42)⟩))
    ]
    terminator := .return_
  }]
}

/-- Initial frame holding `n = (1, 5, None)` in `_1`. -/
noncomputable def sRecFieldAssignFrame : FrameState := {
  defId := 0
  blockIdx := 0
  stmtIdx := 0
  locals := [
    .immediate none,
    .immediate (some (.tuple [
      .scalar ⟨.i64, false, 1⟩,
      .scalar ⟨.i64, false, 5⟩,
      .optionVal none
    ]))
  ]
}

/-- Guard `step_v2_rec_update_proj`: `validatePlaceProjV2` and
`updateValAtProjV2` unfold `.recAdt` so field assignment on an immediate
self-recursive struct local updates the field in place, while a mismatched
field type faults `.unsupported`. -/
theorem refute_step_v2_rec_update_proj :
    evalStatementV2 sRecFieldAssignBody sRecFieldAssignFrame emptyMemory ⟨[]⟩
        (.assign ⟨1, [.field 1 (.int .i64 false)]⟩
          (.use (.constant ⟨.int .i64 false, .scalar (BitVec.ofNat 128 42)⟩))) =
      .step {
        frames := [{
          sRecFieldAssignFrame with
          stmtIdx := 1
          locals := [
            .immediate none,
            .immediate (some (.tuple [
              .scalar ⟨.i64, false, 1⟩,
              .scalar ⟨.i64, false, 42⟩,
              .optionVal none
            ]))
          ]
        }]
        callerMem := ⟨[]⟩
        mem := emptyMemory
      } ∧
    validatePlaceProjV2 sRecTy [.field 1 (.int .i32 false)] =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_rec_norm_imm_proj_overlap`: `normalizeImmProjPathV2` unfolds
`.recAdt` so an in-place self-copy of a `.memoryCopy` field (`_1.2 = copy _1.2`,
where field `2` has type `Option<Box<Node>>`) faults `.undefined`, whereas
copying from a disjoint local `_2` succeeds. -/
theorem refute_step_v2_rec_norm_imm_proj_overlap :
    checkAssignCopyHazardV2 [sRecTy, sRecTy, sRecParentTy]
        [.immediate none,
          .immediate (some (.tuple [
            .scalar ⟨.i64, false, 1⟩,
            .scalar ⟨.i64, false, 5⟩,
            .optionVal none])),
          .immediate (some (.optionVal none))]
        emptyMemory
        (.localProj 1 sRecTy [.field 2 sRecParentTy])
        sRecParentTy
        (.use (.copy ⟨1, [.field 2 sRecParentTy]⟩)) = .error .undefined ∧
    checkAssignCopyHazardV2 [sRecTy, sRecTy, sRecParentTy]
        [.immediate none,
          .immediate (some (.tuple [
            .scalar ⟨.i64, false, 1⟩,
            .scalar ⟨.i64, false, 5⟩,
            .optionVal none])),
          .immediate (some (.optionVal none))]
        emptyMemory
        (.localProj 1 sRecTy [.field 2 sRecParentTy])
        sRecParentTy
        (.use (.move ⟨2, []⟩)) = .ok () :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_assign_hazard_option_some`: `checkAssignCopyHazardV2` on
`.aggregateOption` permits `None::<Vec<u8>>` and disjoint `Some(move _1)`, while
rejecting self-overlapping `_0 = Some(move ((_0 as Some).0))` on an immediate
`Option<Vec<u8>>` as `.undefined`. -/
theorem refute_step_v2_assign_hazard_option_some :
    let vecU8 : MirTy := .vec (.int .i8 false)
    let optVecU8 : MirTy := .option vecU8
    let bodyLocs : List MirTy := [optVecU8, vecU8]
    let locs : List LocalSlot := [
      .immediate (some (.optionVal (some (.vec ⟨none, 1, .isize⟩ 0 0)))),
      .immediate (some (.vec ⟨none, 1, .isize⟩ 0 0))
    ]
    checkAssignCopyHazardV2 bodyLocs locs emptyMemory (.local 0) optVecU8
        (.aggregateOption 0 vecU8 none) = .ok () ∧
    checkAssignCopyHazardV2 bodyLocs locs emptyMemory (.local 0) optVecU8
        (.aggregateOption 1 vecU8 (some (.move ⟨1, []⟩))) = .ok () ∧
    checkAssignCopyHazardV2 bodyLocs locs emptyMemory (.local 0) optVecU8
        (.aggregateOption 1 vecU8
          (some (.move ⟨0, [.downcast 1, .field 0 vecU8]⟩))) =
      .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_write_no_prov_non_zst`: storing through a provenance-free
(`IntToPtr`) `*mut u8` at non-null aligned address `8` faults with `.undefined`
because `u8` is non-zero-sized. -/
theorem refute_step_v2_write_no_prov_non_zst :
    (match writePlaceV2
        [.unit, .rawPtr .mut u8Ty]
        [.immediate (some .unit), .immediate (some (.ptr ⟨none, 8, .isize⟩))]
        MemoryState.empty
        ⟨1, [.deref]⟩
        u8Ty
        (.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-! ## `srcPlaceCopySpanV2` parity with `readPlaceV2` / `placeAddrV2` -/

private def scsPairTy : MirTy :=
  .struct_ ⟨941, 8, 2, [0, 4]⟩ [.int .i32 false, .int .i32 false]

private def scsPairMem : MemoryState :=
  { allocations :=
      [{ allocId := 1, bytes := List.replicate 16 (.init 0 none),
         alignLog2 := 2, live := true, mutability := .mut }],
    nextAllocId := 2 }

private def scsIdxVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

private def scsVecTy : MirTy := .vec (.int .i8 false)

private def scsOptVecTy : MirTy := .option scsVecTy

private def scsOptVecMem : MemoryState :=
  { allocations :=
      [{ allocId := 1, bytes := List.replicate 48 (.init 0 none),
         alignLog2 := 3, live := true, mutability := .mut }],
    nextAllocId := 2 }

/-- Guard `step_v2_src_span_slice_ptr`: `srcPlaceCopySpanV2` resolves a
runtime-indexed `.slicePtr` element (`(*_1)[_2]`) via `resolveIndexProjsV2`
and `sliceElemAddrV2`, permitting disjoint copies of a `MemoryCopy` struct
while rejecting self-overlapping copies as `.undefined`. -/
theorem refute_step_v2_src_span_slice_ptr :
    let bodyLocs : List MirTy :=
      [scsPairTy, .ref .mut (.slice scsPairTy), .int .isize false]
    let locs : List LocalSlot :=
      [ .immediate none,
        .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 2)),
        .immediate (some (scsIdxVal 1)) ]
    let src : Place := ⟨1, [.deref, .index 2]⟩
    srcPlaceCopySpanV2 bodyLocs locs scsPairMem src =
      some (.memRange 1 8 8) ∧
    checkAssignCopyHazardV2 bodyLocs locs scsPairMem (.local 0) scsPairTy
        (.use (.copy src)) = .ok () ∧
    checkAssignCopyHazardV2 bodyLocs locs scsPairMem
        (.derefSlice scsPairTy 1 0) scsPairTy (.use (.copy src)) = .ok () ∧
    checkAssignCopyHazardV2 bodyLocs locs scsPairMem
        (.derefSlice scsPairTy 1 8) scsPairTy (.use (.copy src)) =
      .error .undefined ∧
    -- OOB and dead index fail closed to `none` / `.error .unsupported`.
    srcPlaceCopySpanV2 bodyLocs
        [.immediate none, .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 2)),
         .immediate (some (scsIdxVal 2))] scsPairMem src = none ∧
    srcPlaceCopySpanV2 bodyLocs
        [.immediate none, .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 2)),
         .dead] scsPairMem src = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_agg_index_clobber`: `checkAggregateCopyHazardLoopV2` fails
closed with `.unsupported` when an earlier Aggregate field write overwrites an
indirect `.index` local read by a later operand (whereas disjoint writes
succeed). -/
theorem refute_step_v2_agg_index_clobber :
    let arrTy : MirTy := .array scsPairTy 2
    let pairStructTy : MirTy :=
      .struct_ ⟨942, 16, 3, [0, 8]⟩ [.int .isize false, scsPairTy]
    let bodyLocs : List MirTy := [pairStructTy, arrTy, .int .isize false]
    let mem : MemoryState := {
      allocations := [
        { allocId := 1, bytes := List.replicate 16 (.init 0 none),
          alignLog2 := 2, live := true, mutability := .mut },
        { allocId := 2, bytes := List.replicate 16 (.init 0 none),
          alignLog2 := 3, live := true, mutability := .mut },
        { allocId := 3, bytes := List.replicate 16 (.init 0 none),
          alignLog2 := 3, live := true, mutability := .mut }
      ],
      nextAllocId := 4
    }
    let locs : List LocalSlot :=
      [.immediate none, .indirect ⟨1, 0⟩, .indirect ⟨3, 0⟩]
    let rv : Rvalue := .aggregateStruct pairStructTy [
      .constant ⟨.int .isize false, .scalar 5⟩,
      .copy ⟨1, [.index 2]⟩
    ]
    -- Writing field 0 into alloc 3 overwrites local 2 (`_i`) before operand 1.
    checkAssignCopyHazardV2 bodyLocs locs mem
        (.deref pairStructTy ⟨16, 3⟩ ⟨some 3, 0, .isize⟩) pairStructTy rv =
      .error .unsupported ∧
    -- Dead index local also fails closed once earlier fields are written.
    checkAssignCopyHazardV2 bodyLocs
        [.immediate none, .indirect ⟨1, 0⟩, .dead] mem
        (.deref pairStructTy ⟨16, 3⟩ ⟨some 2, 0, .isize⟩) pairStructTy rv =
      .error .unsupported ∧
    -- Disjoint aggregate destination succeeds.
    checkAssignCopyHazardV2 bodyLocs locs mem
        (.deref pairStructTy ⟨16, 3⟩ ⟨some 2, 0, .isize⟩) pairStructTy rv =
      .ok () :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_src_span_deref_index`: `srcPlaceCopySpanV2` resolves a
runtime `.index` projection below a sized `.deref` (`(*_1)[_2]`). -/
theorem refute_step_v2_src_span_deref_index :
    let arrTy : MirTy := .array scsPairTy 2
    let bodyLocs : List MirTy := [scsPairTy, .ref .mut arrTy, .int .isize false]
    let locs : List LocalSlot :=
      [ .immediate none,
        .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
        .immediate (some (scsIdxVal 1)) ]
    let src : Place := ⟨1, [.deref, .index 2]⟩
    srcPlaceCopySpanV2 bodyLocs locs scsPairMem src =
      some (.memRange 1 8 8) ∧
    checkAssignCopyHazardV2 bodyLocs locs scsPairMem (.local 0) scsPairTy
        (.use (.copy src)) = .ok () ∧
    checkAssignCopyHazardV2 bodyLocs locs scsPairMem
        (.derefProjected arrTy ⟨16, 2⟩ scsPairTy 8 ⟨some 1, 0, .isize⟩)
        scsPairTy (.use (.copy src)) = .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_src_span_deref_downcast`: `srcPlaceCopySpanV2` resolves a
`.downcast` projection below a sized `.deref` via `projectMemoryPlaceV2`. -/
theorem refute_step_v2_src_span_deref_downcast :
    let bodyLocs : List MirTy := [scsVecTy, .ref .mut scsOptVecTy]
    let locs : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let src : Place := ⟨1, [.deref, .downcast 1, .field 0 scsVecTy]⟩
    srcPlaceCopySpanV2 bodyLocs locs scsOptVecMem src =
      some (.memRange 1 0 24) ∧
    checkAssignCopyHazardV2 bodyLocs locs scsOptVecMem (.local 0) scsVecTy
        (.use (.copy src)) = .ok () ∧
    checkAssignCopyHazardV2 bodyLocs locs scsOptVecMem
        (.derefProjected scsOptVecTy ⟨24, 3⟩ scsVecTy 0 ⟨some 1, 0, .isize⟩)
        scsVecTy (.use (.copy src)) = .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_src_span_local_index`: `srcPlaceCopySpanV2` resolves a
runtime `.index` projection on both immediate and indirect local arrays. -/
theorem refute_step_v2_src_span_local_index :
    let arrTy : MirTy := .array scsPairTy 2
    let bodyLocs : List MirTy := [scsPairTy, arrTy, .int .isize false]
    let immLocs : List LocalSlot :=
      [.immediate none, .immediate none, .immediate (some (scsIdxVal 1))]
    let indLocs : List LocalSlot :=
      [.immediate none, .indirect ⟨1, 0⟩, .immediate (some (scsIdxVal 1))]
    let src : Place := ⟨1, [.index 2]⟩
    srcPlaceCopySpanV2 bodyLocs immLocs emptyMemory src =
      some (.immPath 1 [.index 1]) ∧
    checkAssignCopyHazardV2 bodyLocs immLocs emptyMemory (.local 0) scsPairTy
        (.use (.copy src)) = .ok () ∧
    checkAssignCopyHazardV2 bodyLocs immLocs emptyMemory
        (.localProj 1 arrTy [.constantIndex 1 2 false]) scsPairTy
        (.use (.copy src)) = .error .undefined ∧
    srcPlaceCopySpanV2 bodyLocs indLocs scsPairMem src =
      some (.memRange 1 8 8) ∧
    checkAssignCopyHazardV2 bodyLocs indLocs scsPairMem
        (.indirectProj scsPairTy ⟨1, 0⟩ 8) scsPairTy (.use (.copy src)) =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- `struct { a: u8, b: u8 }`. -/
noncomputable def pmPairTy : MirTy :=
  .struct_ ⟨60, 2, 0, [0, 1]⟩ [.int .i8 false, .int .i8 false]

/-- `struct { a: u8, b: () }`, with `b` at offset 1. -/
noncomputable def pmZstTy : MirTy :=
  .struct_ ⟨61, 1, 0, [0, 1]⟩ [.int .i8 false, .unit]

/-- A body with `_0 : ()` and `_1 : *const pt`. -/
noncomputable def pmBody (pt : MirTy) : Body := {
  argumentCount := 1
  locals := [.unit, .rawPtr .shared pt]
  basicBlocks := [{ statements := [], terminator := .return_ }]
}

/-- A frame whose `_1` is `slot`. -/
noncomputable def pmFrame (slot : LocalSlot) : FrameState :=
  { defId := 0, blockIdx := 0, stmtIdx := 0,
    locals := [.immediate (some .unit), slot] }

/-- Allocation 1 holds two initialized bytes and is live iff `live`. -/
noncomputable def pmMem (live : Bool) : MemoryState := {
  allocations := [{
    allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [.init 1 none, .init 2 none]
    live := live
  }]
  nextAllocId := 2
}

/-- `_1` points at allocation 1. -/
noncomputable def pmPtr : LocalSlot :=
  .immediate (some (.ptr ⟨some 1, 0, .isize⟩))

/-- Guard `step_v2_place_mention_reads_place`: `PlaceMention((*_1).1)` faults
with `.undefined` when `_1` points into a dead allocation or is itself dead,
instead of being skipped. -/
theorem refute_step_v2_place_mention_dangling :
    evalStatementV2 (pmBody pmPairTy) (pmFrame pmPtr) (pmMem false) {}
        (.placeMention ⟨1, [.deref, .field 1 (.int .i8 false)]⟩) =
      .fault .undefined ∧
    evalStatementV2 (pmBody pmPairTy) (pmFrame .dead) (pmMem true) {}
        (.placeMention ⟨1, [.deref, .field 1 (.int .i8 false)]⟩) =
      .fault .undefined :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_place_mention_zst_deref`: `PlaceMention((*_1).1)` of a
zero-sized field behind a deref on a live in-bounds allocation is refused with
`.unsupported` by `placeMentionZstDerefV2`, while the same mention on a dead
allocation faults with `.undefined` in `readDerefProjectedV2`. -/
theorem refute_step_v2_place_mention_zst :
    evalStatementV2 (pmBody pmZstTy) (pmFrame pmPtr) (pmMem true) {}
        (.placeMention ⟨1, [.deref, .field 1 .unit]⟩) = .fault .unsupported ∧
    evalStatementV2 (pmBody pmZstTy) (pmFrame pmPtr) (pmMem false) {}
        (.placeMention ⟨1, [.deref, .field 1 .unit]⟩) = .fault .undefined :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_place_mention_zst_only`: `PlaceMention((*_1).1)` of a
`u8` field of a live allocation steps past the statement and leaves the
locals and memory unchanged. -/
theorem refute_step_v2_place_mention_valid :
    evalStatementV2 (pmBody pmPairTy) (pmFrame pmPtr) (pmMem true) {}
        (.placeMention ⟨1, [.deref, .field 1 (.int .i8 false)]⟩) =
      .step {
        frames := [{ pmFrame pmPtr with stmtIdx := 1 }]
        callerMem := {}
        mem := pmMem true
      } :=
  rfl

/-- A body with `_0 : ()` and `_1 : &[u8]`. -/
noncomputable def pmSliceBody : Body := {
  argumentCount := 1
  locals := [.unit, .ref .shared (.slice (.int .i8 false))]
  basicBlocks := [{ statements := [], terminator := .return_ }]
}

/-- `_1` is a two-element slice reference into allocation 1. -/
noncomputable def pmSlicePtr : LocalSlot :=
  .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 2))

/-- Guard `step_v2_place_mention_slice_deref_admitted`: `PlaceMention(*_1)`
for `_1 : &[u8]` steps past the statement with the locals and memory
unchanged, even when allocation 1 is dead, because `deref_pointer` reads only
`_1` and never accesses the pointee. -/
theorem refute_step_v2_place_mention_slice_deref :
    evalStatementV2 pmSliceBody (pmFrame pmSlicePtr) (pmMem false) {}
        (.placeMention ⟨1, [.deref]⟩) =
      .step {
        frames := [{ pmFrame pmSlicePtr with stmtIdx := 1 }]
        callerMem := {}
        mem := pmMem false
      } :=
  rfl

/-- Guard `step_v2_place_mention_slice_deref_reads_ptr`: `PlaceMention(*_1)`
for `_1 : &[u8]` faults with `.undefined` when `_1` is uninitialized
(`read_immediate` throws `InvalidUninitBytes`) or dead (`DeadLocal`). -/
theorem refute_step_v2_place_mention_slice_deref_uninit :
    evalStatementV2 pmSliceBody (pmFrame (.immediate none)) (pmMem true) {}
        (.placeMention ⟨1, [.deref]⟩) = .fault .undefined ∧
    evalStatementV2 pmSliceBody (pmFrame .dead) (pmMem true) {}
        (.placeMention ⟨1, [.deref]⟩) = .fault .undefined :=
  ⟨rfl, rfl⟩

/-- `[u32; 2]` (8 bytes, `isMemoryCopyReprTyV2 = true`). -/
noncomputable def seArr2Ty : MirTy := .array (.int .i32 false) 2

/-- `enum EA { Pair([u32; 2]) }` with a single variant holding `[u32; 2]`. -/
noncomputable def seArrEnumTy : MirTy :=
  .adtEnum ⟨98, 8, 2, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨99, 8, 2, [0]⟩ [seArr2Ty]]

/-- The definition of `enum T { Leaf(u8), Node(Box<T>) }` with layout id 5, a
direct `u8` tag at 0, and back edge `.recSelf i`. -/
private noncomputable def srDefn (i : Nat) : MirTy :=
  .adtEnum ⟨5, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨51, 16, 3, [1]⟩ [.int .i8 false],
     .struct_ ⟨52, 16, 3, [8]⟩ [.box (.recSelf i)]]

/-- The closed recursive payload enum `T`. -/
private noncomputable def srTy : MirTy := .recAdt 5 (srDefn 5)

/-- Guard `step_v2_assign_adt_enum_payload_span`: `normalizeImmProjPathV2`
resolves validated `.adtEnum` and recursive `.recAdt` payload-enum downcasts to
the whole-enum span so disjoint `MemoryCopy` field copies succeed while
same-field overlaps fault `.undefined` and bare downcasts stay `.unsupported`.
-/
theorem refute_step_v2_assign_adt_enum_payload_span :
    let boxSr : MirTy := .box srTy
    let pairTy : MirTy := .tuple [seArrEnumTy, seArr2Ty]
    checkAssignCopyHazardV2 [seArr2Ty, seArrEnumTy]
        [.immediate none, .immediate none] emptyMemory
        (.local 0) seArr2Ty
        (.use (.copy ⟨1, [.downcast 0, .field 0 seArr2Ty]⟩)) = .ok () ∧
    normalizeImmProjPathV2 srTy [.downcast 1, .field 0 boxSr] = some [] ∧
    checkAssignCopyHazardV2 [pairTy, seArr2Ty]
        [.immediate none, .immediate none] emptyMemory
        (.local 0) pairTy
        (.aggregateTuple [
          .copy ⟨0, [.field 0 seArrEnumTy, .downcast 0, .field 0 seArr2Ty]⟩,
          .copy ⟨1, []⟩]) = .error .undefined ∧
    checkAssignCopyHazardV2 [seArr2Ty, seArrEnumTy]
        [.immediate none, .immediate none] emptyMemory
        (.local 0) seArr2Ty
        (.use (.copy ⟨1, [.downcast 0]⟩)) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_assign_adt_enum_self_overlap_unsupported`: an
`.aggregateAdtEnum` assignment whose operand overlaps the destination enum fails
closed as `.unsupported` (avoiding false `.undefined` across variants or
fields), while a disjoint source succeeds. -/
theorem refute_step_v2_assign_adt_enum_self_overlap_unsupported :
    checkAssignCopyHazardV2 [seArrEnumTy]
        [.immediate none] emptyMemory
        (.local 0) seArrEnumTy
        (.aggregateAdtEnum seArrEnumTy 0
          [.copy ⟨0, [.downcast 0, .field 0 seArr2Ty]⟩]) =
      .error .unsupported ∧
    checkAssignCopyHazardV2 [seArrEnumTy, seArrEnumTy]
        [.immediate none, .immediate none] emptyMemory
        (.local 0) seArrEnumTy
        (.aggregateAdtEnum seArrEnumTy 0
          [.copy ⟨1, [.downcast 0, .field 0 seArr2Ty]⟩]) = .ok () :=
  ⟨rfl, rfl⟩


/-- Local drop/move fixtures for direct `evalStatementV2` copy-hazard
refutations (decoupled from `Step.CallsTermV2` / `Boundary`). -/
private noncomputable def asDropU8 : MirTy := .int .i8 false
private noncomputable def asDropVec1 : Val := .vec ⟨some 1, 0, .isize⟩ 2 2
private noncomputable def asDropVecEmpty : Val := .vec ⟨none, 1, .isize⟩ 0 0
private noncomputable def asDropMem : MemoryState :=
  { nextAllocId := 5
    allocations := [
      { allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [.init 10 none, .init 20 none], live := true },
      { allocId := 2, alignLog2 := 0, mutability := .mut,
        bytes := [.init 30 none], live := true },
      { allocId := 3, alignLog2 := 0, mutability := .mut,
        bytes := [.init 40 none], live := true }
    ] }
private noncomputable def asTreeTy : MirTy :=
  .recAdt 97 (.struct_ ⟨97, 32, 3, [24, 0]⟩ [.int .i64 false, .vec (.recSelf 97)])
private noncomputable def asE2Ty : MirTy :=
  .adtEnum ⟨94, 32, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨95, 32, 3, [24, 0]⟩ [.box asDropU8, .vec asDropU8]]
private noncomputable def asW2Ty : MirTy :=
  .struct_ ⟨96, 40, 3, [0, 32]⟩ [asE2Ty, .int .i32 false]
private noncomputable def asE2Field (i : Nat) (ty : MirTy) : Place :=
  ⟨1, [.field 0 asE2Ty, .downcast 0, .field i ty]⟩

/-- Guard `step_v2_hazard_rec_struct_path`: `_2 = move _1.1` out of a local
`Tree` held directly in its slot passes the copy-hazard check, which follows
the recursive struct's unfolding, and gives `_2` the `Vec`. -/
theorem refute_step_v2_hazard_rec_struct_path :
    let body : Body := {
      argumentCount := 1
      locals := [.unit, asTreeTy, .vec asTreeTy]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::move_rec_struct_field" }
    let frame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (.tuple [.scalar ⟨.i64, false, 0⟩, asDropVecEmpty])),
        .immediate none] }
    (match evalStatementV2 body frame asDropMem {}
        (.assign ⟨2, []⟩ (.use (.move ⟨1, [.field 1 (.vec asTreeTy)]⟩))) with
     | .step s' =>
       match s'.frames with
       | f :: _ =>
         Except.ok (Trusted.MirSemantics.getElem? f.locals 1,
           Trusted.MirSemantics.getElem? f.locals 2)
       | [] => Except.ok (none, none)
     | .done _ => Except.ok (none, none)
     | .fault k => Except.error k) =
      Except.ok (some (.indirect ⟨5, 0⟩), some (.immediate (some asDropVecEmpty))) :=
  rfl

/-- Guard `step_v2_hazard_indirect_variant_path`: after
`_2 = move (_1.0 as A).0` promotes `_1` to its stack allocation, the
copy-hazard check of `_3 = move (_1.0 as A).1` resolves the variant field
there, so both moves succeed and free nothing. -/
theorem refute_step_v2_hazard_indirect_variant_path :
    let body : Body := {
      argumentCount := 1
      locals := [.unit, asW2Ty, .box asDropU8, .vec asDropU8]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::move_two_variant_fields" }
    let frame0 : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (.tuple [.adtVal 0 (.tuple
          [.boxPtr ⟨some 3, 0, .isize⟩ none, asDropVec1]),
          .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩])),
        .immediate none,
        .immediate none] }
    (match evalStatementV2 body frame0 asDropMem {}
        (.assign ⟨2, []⟩ (.use (.move (asE2Field 0 (.box asDropU8))))) with
     | .step s1 =>
       match s1.frames with
       | f1 :: _ =>
         match evalStatementV2 body f1 s1.mem s1.callerMem
             (.assign ⟨3, []⟩ (.use (.move (asE2Field 1 (.vec asDropU8))))) with
         | .step s2 =>
           Except.ok ((findAllocation 1 s2.mem.allocations).map (·.live),
             (findAllocation 3 s2.mem.allocations).map (·.live))
         | .done _ => Except.ok (none, none)
         | .fault k => Except.error k
       | [] => Except.ok (none, none)
     | .done _ => Except.ok (none, none)
     | .fault k => Except.error k) = Except.ok (some true, some true) :=
  rfl

/-- Regression canary for `writePlaceV2` / `writePlaceDestV2` `.derefProjected`
and `.derefSlice` arms on read-only allocations: storing a non-zero-sized `u8`
value through a projected struct field (`(*p).1`), projected array element
(`(*p)[1]`), slice element (`(*s)[1]`), or slice-element field (`(*s)[0].1`)
into a live `.shared` allocation resolves to `.derefProjected` / `.derefSlice`
and faults with `.error .undefined` (`WriteToReadOnly` via `storeIndirectV2`
→ `writeBytes`), whereas the identical store into a `.mut` allocation updates
byte `1` and succeeds. -/
theorem canary_step_v2_write_deref_projected_and_slice_readonly_ub :
    let u8Ty : MirTy := .int .i8 false
    let u8Val : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 7⟩
    let pairStructTy : MirTy := .struct_ ⟨101, 2, 0, [0, 1]⟩ [u8Ty, u8Ty]
    let arrTy : MirTy := .array u8Ty 2
    let p1 : PtrVal := ⟨some 1, 0, .isize⟩
    let sharedMem : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 0, mutability := .shared,
        bytes := [.init 0 none, .init 0 none], live := true
      }]
      nextAllocId := 2
    }
    let mutMem : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [.init 0 none, .init 0 none], live := true
      }]
      nextAllocId := 2
    }
    let mutMemUpdated : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [.init 0 none, .init 7 none], live := true
      }]
      nextAllocId := 2
    }
    let ptrLocs : List LocalSlot := [.immediate (some .unit), .immediate (some (.ptr p1))]
    let slice2Locs : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.slicePtr p1 2))]
    let slice1Locs : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.slicePtr p1 1))]
    -- 1. `.derefProjected` struct field store into `.shared` faults
    --    `.undefined` (and succeeds on `.mut`).
    resolvePlaceDestV2 [.unit, .ref .mut pairStructTy] ptrLocs sharedMem
        { localId := 1, projection := [.deref, .field 1 u8Ty] } u8Ty =
      .ok (.derefProjected pairStructTy ⟨2, 0⟩ u8Ty 1 p1) ∧
    writePlaceV2 [.unit, .ref .mut pairStructTy] ptrLocs sharedMem
        { localId := 1, projection := [.deref, .field 1 u8Ty] } u8Ty u8Val =
      .error .undefined ∧
    writePlaceV2 [.unit, .ref .mut pairStructTy] ptrLocs mutMem
        { localId := 1, projection := [.deref, .field 1 u8Ty] } u8Ty u8Val =
      .ok (ptrLocs, mutMemUpdated) ∧
    -- 2. `.derefProjected` array-element store into `.shared` faults
    --    `.undefined` (and succeeds on `.mut`).
    resolvePlaceDestV2 [.unit, .ref .mut arrTy] ptrLocs sharedMem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } u8Ty =
      .ok (.derefProjected arrTy ⟨2, 0⟩ u8Ty 1 p1) ∧
    writePlaceV2 [.unit, .ref .mut arrTy] ptrLocs sharedMem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } u8Ty u8Val =
      .error .undefined ∧
    writePlaceV2 [.unit, .ref .mut arrTy] ptrLocs mutMem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } u8Ty u8Val =
      .ok (ptrLocs, mutMemUpdated) ∧
    -- 3. `.derefSlice` slice-element store into `.shared` faults `.undefined`
    --    (and succeeds on `.mut`).
    resolvePlaceDestV2 [.unit, .ref .mut (.slice u8Ty)] slice2Locs sharedMem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } u8Ty =
      .ok (.derefSlice u8Ty 1 1) ∧
    writePlaceV2 [.unit, .ref .mut (.slice u8Ty)] slice2Locs sharedMem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } u8Ty u8Val =
      .error .undefined ∧
    writePlaceV2 [.unit, .ref .mut (.slice u8Ty)] slice2Locs mutMem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } u8Ty u8Val =
      .ok (slice2Locs, mutMemUpdated) ∧
    -- 4. `.derefSlice` sub-field store into `.shared` faults `.undefined`
    --    (and succeeds on `.mut`).
    resolvePlaceDestV2 [.unit, .ref .mut (.slice pairStructTy)] slice1Locs sharedMem
        { localId := 1, projection := [.deref, .constantIndex 0 1 false, .field 1 u8Ty] } u8Ty =
      .ok (.derefSlice u8Ty 1 1) ∧
    writePlaceV2 [.unit, .ref .mut (.slice pairStructTy)] slice1Locs sharedMem
        { localId := 1, projection := [.deref, .constantIndex 0 1 false, .field 1 u8Ty] }
        u8Ty u8Val =
      .error .undefined ∧
    writePlaceV2 [.unit, .ref .mut (.slice pairStructTy)] slice1Locs mutMem
        { localId := 1, projection := [.deref, .constantIndex 0 1 false, .field 1 u8Ty] }
        u8Ty u8Val =
      .ok (slice1Locs, mutMemUpdated) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Discriminant-only moved immediate enums (`LocalSlot.movedEnumDiscr`) -/

/-- Minimal 2-variant direct-tag payload enum `Result<u32, u8>` with
discriminants `0` (`Ok`) and `1` (`Err`). -/
private noncomputable def asMedAdtTy : MirTy :=
  .adtEnum ⟨91, 8, 2, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨910, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨911, 8, 2, [4]⟩ [.int .i8 false]]

/-- Minimal `Option<u32>` type for downcast-move overwrite tests. -/
private noncomputable def asMedOptTy : MirTy := .option (.int .i32 false)

/-- Local list `[isize, Option<u32>, Result<u32, u8>]`. -/
private noncomputable def asMedBodyLocals : List MirTy :=
  [.int .isize true, asMedOptTy, asMedAdtTy]

/-- Value `Err(7_u8)` (variant `1`) for `asMedAdtTy`. -/
private noncomputable def asMedErrVal : Val :=
  .adtVal 1 (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩])

/-- Slots with `_1 = .movedEnumDiscr 1` and `_2 = .movedEnumDiscr 0`. -/
private noncomputable def asMedMovedLocals : List LocalSlot :=
  [.immediate none, .movedEnumDiscr 1, .movedEnumDiscr 0]

/-- Guards `step_v2_moved_enum_discr_overwrite` and
`step_v2_moved_enum_discr_dest_copy_span`: overwriting a whole
`.movedEnumDiscr` local via `writePlaceDestV2` and `destCopySpanV2` succeeds
and restores an initialized `.immediate (some v)` slot. -/
theorem refute_step_v2_moved_enum_discr_overwrite :
    writePlaceDestV2 asMedMovedLocals MemoryState.empty (.local 2) asMedAdtTy
        asMedErrVal =
      .ok ([.immediate none, .movedEnumDiscr 1, .immediate (some asMedErrVal)],
        MemoryState.empty) ∧
    destCopySpanV2 asMedMovedLocals (.local 2) asMedAdtTy = some (.immPath 2 []) ∧
    srcPlaceCopySpanV2 asMedBodyLocals asMedMovedLocals MemoryState.empty ⟨2, []⟩ =
      some (.immPath 2 []) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_intrinsic_assume_false_ub`: `.intrinsicAssume` steps on
`true` and faults `.undefined` on `false` (and on an uninitialized `bool`). -/
theorem refute_step_v2_intrinsic_assume_false_ub :
    let body : Body := {
      argumentCount := 1
      locals := [.unit, .bool]
      basicBlocks := []
    }
    let frameFalse : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none, .immediate (some (.bool false))]
    }
    let frameTrue : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none, .immediate (some (.bool true))]
    }
    let frameUninit : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none, .immediate none]
    }
    evalStatementV2 body frameFalse emptyMemory { allocations := [] }
        (.intrinsicAssume (.copy ⟨1, []⟩)) = .fault .undefined ∧
    evalStatementV2 body frameUninit emptyMemory { allocations := [] }
        (.intrinsicAssume (.copy ⟨1, []⟩)) = .fault .undefined ∧
    (match evalStatementV2 body frameTrue emptyMemory { allocations := [] }
        (.intrinsicAssume (.copy ⟨1, []⟩)) with
     | .step s' =>
       match s'.frames with
       | [f'] => f'.stmtIdx = 1
       | _ => False
     | _ => False) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_intrinsic_copy_nonoverlapping_elem_match`:
`.intrinsicCopyNonoverlapping` fails closed with `.unsupported` when the
annotated `elem` type disagrees with the pointer pointee types, faults
`.undefined` on overlapping spans, and copies bytes cleanly on disjoint
allocations. -/
theorem refute_step_v2_intrinsic_copy_nonoverlapping_elem_match :
    let usizeTy : MirTy := .int .isize false
    let body : Body := {
      argumentCount := 3
      locals := [.unit, .rawPtr .shared u8Ty, .rawPtr .mut u8Ty, usizeTy]
      basicBlocks := []
    }
    let mem : MemoryState := {
      nextAllocId := 3
      allocations := [
        { allocId := 1, alignLog2 := 0, mutability := .shared,
          bytes := [.init 0x11 none, .init 0x22 none, .init 0x33 none, .init 0x44 none],
          live := true },
        { allocId := 2, alignLog2 := 0, mutability := .mut,
          bytes := [.init 0 none, .init 0 none, .init 0 none, .init 0 none],
          live := true }
      ]
    }
    let frameDisjoint : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
        .immediate (some (.ptr ⟨some 2, 0, .isize⟩)),
        .immediate (some (v2UsizeVal 2))
      ]
    }
    let frameOverlap : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (.ptr ⟨some 2, 0, .isize⟩)),
        .immediate (some (.ptr ⟨some 2, 1, .isize⟩)),
        .immediate (some (v2UsizeVal 2))
      ]
    }
    evalStatementV2 body frameDisjoint mem { allocations := [] }
        (.intrinsicCopyNonoverlapping u32Ty
          (.copy ⟨1, []⟩) (.copy ⟨2, []⟩) (.copy ⟨3, []⟩)) = .fault .unsupported ∧
    evalStatementV2 body frameOverlap mem { allocations := [] }
        (.intrinsicCopyNonoverlapping u8Ty
          (.copy ⟨1, []⟩) (.copy ⟨2, []⟩) (.copy ⟨3, []⟩)) = .fault .undefined ∧
    (match evalStatementV2 body frameDisjoint mem { allocations := [] }
        (.intrinsicCopyNonoverlapping u8Ty
          (.copy ⟨1, []⟩) (.copy ⟨2, []⟩) (.copy ⟨3, []⟩)) with
     | .step s' =>
       match readBytes s'.mem ⟨2, 0⟩ 4 0 with
       | .ok [.init 0x11 none, .init 0x22 none, .init 0 none, .init 0 none] => True
       | _ => False
     | _ => False) :=
  ⟨rfl, rfl, trivial⟩

/-- Guard `tb_intrinsic_assume_false_ub`: `evalStatementTb` faults `.undefined`
when `.intrinsicAssume` receives `false` or an uninitialized `bool`, and steps
`stmtIdx` on `true`. -/
theorem refute_tb_intrinsic_assume_false_ub :
    let body : Body := {
      argumentCount := 1
      locals := [.unit, .bool]
      basicBlocks := []
    }
    let st0 : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 1
      tbState := { frames := [], allocTrees := [] }
      memTags := []
      allocRootTags := []
      callerMem := ⟨[]⟩
      mem := emptyMemory
    }
    let frameFalse : FrameTb := {
      frameId := 1
      frame := {
        defId := 0, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some (.bool false))]
      }
      localTags := [.none, .none]
    }
    let frameTrue : FrameTb := {
      frameId := 1
      frame := {
        defId := 0, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate (some (.bool true))]
      }
      localTags := [.none, .none]
    }
    let frameUninit : FrameTb := {
      frameId := 1
      frame := {
        defId := 0, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate none]
      }
      localTags := [.none, .none]
    }
    evalStatementTb { implicitWrites := true } body frameFalse [] st0
        (.intrinsicAssume (.copy ⟨1, []⟩)) = .fault .undefined ∧
    evalStatementTb { implicitWrites := true } body frameUninit [] st0
        (.intrinsicAssume (.copy ⟨1, []⟩)) = .fault .undefined ∧
    (match evalStatementTb { implicitWrites := true } body frameTrue [] st0
        (.intrinsicAssume (.copy ⟨1, []⟩)) with
     | .step s' =>
       match s'.frames with
       | [f'] => f'.frame.stmtIdx = 1
       | _ => False
     | _ => False) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `tb_intrinsic_copy_nonoverlapping_checks_tb_access`:
`evalStatementTb` performs Tree Borrows `.read`/`.write` accesses on non-zero
`.intrinsicCopyNonoverlapping` statements, faulting `.undefined` when a pointer
carries no provenance tag while copying bytes cleanly when tags are valid. -/
theorem refute_tb_intrinsic_copy_nonoverlapping_checks_tb_access :
    let usizeTy : MirTy := .int .isize false
    let body : Body := {
      argumentCount := 3
      locals := [.unit, .rawPtr .shared u8Ty, .rawPtr .mut u8Ty, usizeTy]
      basicBlocks := []
    }
    let alloc1 : Allocation := {
      allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := [.init 0x11 none, .init 0x22 none], live := true
    }
    let alloc2 : Allocation := {
      allocId := 2, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none, .init 0 none], live := true
    }
    let mem : MemoryState := { nextAllocId := 3, allocations := [alloc1, alloc2] }
    let tb1 := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 2
    let tb2 := miriInitAllocTree tb1 2 2 2
    let st : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 3
      tbState := tb2
      memTags := []
      allocRootTags := [(1, 1), (2, 2)]
      callerMem := ⟨[alloc1, alloc2]⟩
      mem := mem
    }
    let baseFrame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [
        .immediate none,
        .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
        .immediate (some (.ptr ⟨some 2, 0, .isize⟩)),
        .immediate (some (v2UsizeVal 2))
      ]
    }
    let fMissingDstTag : FrameTb := {
      frameId := 1, frame := baseFrame
      localTags := [.none, .ptrTag (some 1), .ptrTag none, .none]
    }
    let fValidTags : FrameTb := {
      frameId := 1, frame := baseFrame
      localTags := [.none, .ptrTag (some 1), .ptrTag (some 2), .none]
    }
    evalStatementTb { implicitWrites := true } body fMissingDstTag [] st
        (.intrinsicCopyNonoverlapping u8Ty
          (.copy ⟨1, []⟩) (.copy ⟨2, []⟩) (.copy ⟨3, []⟩)) = .fault .undefined ∧
    (match evalStatementTb { implicitWrites := true } body fValidTags [] st
        (.intrinsicCopyNonoverlapping u8Ty
          (.copy ⟨1, []⟩) (.copy ⟨2, []⟩) (.copy ⟨3, []⟩)) with
     | .step s' =>
       match readBytes s'.mem ⟨2, 0⟩ 2 0 with
       | .ok [.init 0x11 none, .init 0x22 none] => True
       | _ => False
     | _ => False) :=
  ⟨rfl, trivial⟩

/-- Direct-tag `#[repr(C, u8)]` enum `{ A(u32), B(u32) }` (size 8, align 4,
tag `u8` at offset 0, payload `u32` at offset 4). -/
private noncomputable def sdDirectEnumTy : MirTy :=
  .adtEnum ⟨701, 8, 2, .i8, false, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨702, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨703, 8, 2, [4]⟩ [.int .i32 false]]

/-- Direct-tag enum with an uninhabited second variant `{ Live(u8), Dead(!) }`
(size 2, align 1, direct `u8` tag at offset 0). -/
private noncomputable def sdUninhabEnumTy : MirTy :=
  .adtEnum ⟨704, 2, 0, .i8, false, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨705, 2, 0, [1]⟩ [.int .i8 false],
     .struct_ ⟨706, 2, 0, [0]⟩ [.never]]

/-- Niche-encoded `Option<NonZeroU32>` (`None` = 0 niche at 0, `Some` = 1
untagged, size 4, align 4). -/
private noncomputable def sdNicheOptNzTy : MirTy :=
  .adtEnum ⟨707, 4, 2, .isize, true, [0, 1], 0, .i32, false, 0, 4294967295, .niche 1 0 0 0⟩
    [.struct_ ⟨708, 4, 2, []⟩ [],
     .struct_ ⟨709, 4, 2, [0]⟩ [.nonZero .i32 false]]

/-- Guard `step_v2_set_discriminant_uninhabited_ub`: `evalStatementV2` faults
`.undefined` when `SetDiscriminant` targets an uninhabited enum variant. -/
theorem refute_step_v2_set_discriminant_uninhabited_ub :
    let body : Body := {
      argumentCount := 0
      locals := [.unit, sdUninhabEnumTy]
      basicBlocks := []
    }
    let frame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate (some .unit), .immediate none]
    }
    evalStatementV2 body frame emptyMemory {} (.setDiscriminant ⟨1, []⟩ 1) =
      .fault .undefined :=
  rfl

/-- Guard `step_v2_set_discriminant_niche_untagged_validates`: `SetDiscriminant`
for the untagged variant of a niche-encoded enum (`Option<NonZeroU32>` `Some`)
succeeds when the niche bytes decode to `Some` (non-zero) and faults
`.undefined` when they encode `None` (`0`) or are uninitialized. -/
theorem refute_step_v2_set_discriminant_niche_untagged_validates :
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .rawPtr .mut sdNicheOptNzTy]
      basicBlocks := []
    }
    let memNone : MemoryState := {
      nextAllocId := 2
      allocations := [{
        allocId := 1, alignLog2 := 2, mutability := .mut, live := true
        bytes := [.init 0 none, .init 0 none, .init 0 none, .init 0 none]
      }]
    }
    let memSome : MemoryState := {
      nextAllocId := 2
      allocations := [{
        allocId := 1, alignLog2 := 2, mutability := .mut, live := true
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none]
      }]
    }
    let frame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    }
    evalStatementV2 body frame memNone {} (.setDiscriminant ⟨1, [.deref]⟩ 1) =
      .fault .undefined ∧
    (match evalStatementV2 body frame memSome {} (.setDiscriminant ⟨1, [.deref]⟩ 1) with
     | .step s' =>
       match s'.frames with
       | [f'] => f'.stmtIdx = 1
       | _ => False
     | _ => False) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_set_discriminant_write_readonly_ub`: `SetDiscriminant`
through a misaligned pointer to a 4-aligned direct-tag enum faults `.undefined`
(`CheckAlignMsg::BasedOn`) even though the tag itself is a 1-byte `u8`, while an
aligned mutable pointer overwrites ONLY byte 0 and leaves payload bytes 4..8
intact. -/
theorem refute_step_v2_set_discriminant_write_readonly_ub :
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .rawPtr .mut sdDirectEnumTy]
      basicBlocks := []
    }
    let mem : MemoryState := {
      nextAllocId := 2
      allocations := [{
        allocId := 1, alignLog2 := 2, mutability := .mut, live := true
        bytes := [
          .init 0 none, .uninit, .uninit, .uninit,
          .init 42 none, .init 0 none, .init 0 none, .init 0 none,
          .uninit
        ]
      }]
    }
    let frameMisaligned : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 1, .isize⟩))]
    }
    let frameAligned : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    }
    evalStatementV2 body frameMisaligned mem {} (.setDiscriminant ⟨1, [.deref]⟩ 1) =
      .fault .undefined ∧
    (match evalStatementV2 body frameAligned mem {} (.setDiscriminant ⟨1, [.deref]⟩ 1) with
     | .step s' =>
       match readBytes s'.mem ⟨1, 0⟩ 1 0, readBytes s'.mem ⟨1, 4⟩ 4 2 with
       | .ok [.init 1 none], .ok [.init 42 none, .init 0 none, .init 0 none, .init 0 none] => True
       | _, _ => False
     | _ => False) :=
  ⟨rfl, trivial⟩

/-- Guard `tb_set_discriminant_checks_tb_access`: `evalStatementTb` enforces
Tree Borrows `.write` access on tagged `SetDiscriminant` writes, faulting
`.undefined` when the pointer carries no provenance tag while succeeding when
its tag is valid. -/
theorem refute_tb_set_discriminant_checks_tb_access :
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .rawPtr .mut sdDirectEnumTy]
      basicBlocks := []
    }
    let alloc1 : Allocation := {
      allocId := 1, alignLog2 := 2, mutability := .mut, live := true
      bytes := [
        .init 0 none, .uninit, .uninit, .uninit,
        .init 42 none, .init 0 none, .init 0 none, .init 0 none
      ]
    }
    let mem : MemoryState := { nextAllocId := 2, allocations := [alloc1] }
    let tb1 := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 8
    let st : StateTb := {
      frames := []
      nextFrameId := 2
      nextTag := 2
      tbState := tb1
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[alloc1]⟩
      mem := mem
    }
    let baseFrame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0
      locals := [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    }
    let fMissingTag : FrameTb := {
      frameId := 1, frame := baseFrame
      localTags := [.none, .ptrTag none]
    }
    let fValidTag : FrameTb := {
      frameId := 1, frame := baseFrame
      localTags := [.none, .ptrTag (some 1)]
    }
    evalStatementTb { implicitWrites := true } body fMissingTag [] st
        (.setDiscriminant ⟨1, [.deref]⟩ 1) = .fault .undefined ∧
    (match evalStatementTb { implicitWrites := true } body fValidTag [] st
        (.setDiscriminant ⟨1, [.deref]⟩ 1) with
     | .step s' =>
       match readBytes s'.mem ⟨1, 0⟩ 1 0 with
       | .ok [.init 1 none] => True
       | _ => False
     | _ => False) :=
  ⟨rfl, trivial⟩

end GuardMutation
