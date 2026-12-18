-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirSemantics.AllocContracts
public import Trusted.MirSemantics.Step.V1Core
public import Trusted.MirSemantics.Step.PlacesV2
public import Trusted.MirSemantics.Step.RvaluesV2
public import Trusted.MirSemantics.Step.AssignV2
public import Trusted.MirSemantics.Step.CoreDispatchV2

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Small-Step Execution Cluster: `CallsTermV2` (`Trusted.MirSemantics.Step.CallsTermV2`)

Profile v2 call, return, terminator, and `evalStepV2` rules.
-/

/-- Whether local `localId` of `locals` is an `.indirect` stack allocation. -/
noncomputable def localIsIndirectV2 (locals : List LocalSlot)
    (localId : LocalId) : Bool :=
  match getElem? locals localId with
  | some (.indirect _) => true
  | _ => false

/-- Whether a Profile v2 call would pass an argument that already lives in
memory, mirroring Profile v1's `evalCallArg`: a `move` of an `.indirect`
local (which upstream passes in place, `FnArg::InPlace`), or a `copy` of an
`.indirect` local when the call also moves an argument. -/
noncomputable def callInPlaceArgsV2 (locals : List LocalSlot)
    (args : List Operand) : Bool :=
  let hasMove : Bool :=
    args.any (fun a => match a with | .move _ => true | _ => false)
  args.any (fun a =>
    match a with
    | .move place => localIsIndirectV2 locals place.localId
    | .copy place => hasMove && localIsIndirectV2 locals place.localId
    | .constant _ => false)

/-- Operand admission for a `.coreCall`, checked by `evalTerminatorV2` before
the operands are evaluated:
- For operations that overwrite `*dest` in memory
  (`.memReplace`, `.memSwap`, `.optionTake`, `execMemReplace`, `execMemSwap`):
  - The moved operands and the destination must be pairwise distinct
    unprojected locals (`moveDefinitelyDisjoint`), as for `evalCallV2`.
  - The destination local must not live in memory (`localIsIndirectV2`). Only
    a local in memory can overlap `*dest`, and Profile v2 does not model a
    result write that overlaps the write through `dest` (`.unsupported`).
  - A `.memReplace` whose type owns heap buffers (`tyHasHeapHandleV2`) must
    move its source (`Operand.move`) or pass a constant (`Operand.constant`,
    whose active variant is already restricted to heap-free owned data). A copy
    would give each buffer two owners.
- For raw-pointer core calls (`.ptrIsNull`, `.ptrNull`,
  `.ptrSliceFromRawParts`, `.ptrIsAligned`, `.ptrReadUnaligned`,
  `.ptrWriteUnaligned`, `.ptrCopyNonoverlapping`,
  `.ptrCopyFromNonoverlapping`, `.ptrRead`, `.ptrWrite`, `.ptrCopy`,
  `.ptrCopyFrom`, `.ptrSwap`, `.nonNullNewUnchecked`, `.ptrCast`), which are
  regular Rust functions
  (`InstanceKind::Item`) where upstream Miri unconditionally writes uninit
  and installs a `Mutable` protector on an `.indirect` destination in
  `init_stack_frame` and passes moved `.indirect` arguments in place
  (`FnArg::InPlace` with `protectArgument`):
  - Require `moveDefinitelyDisjoint args dst`, `!callInPlaceArgsV2 locals args`,
    and `!localIsIndirectV2 locals dst.localId` (mirroring `evalCallV2`),
    failing closed with `.unsupported` on self-aliasing or in-place calls such
    as `x = read_unaligned(&raw const x)` or
    `write_unaligned(&raw mut x, x)`. -/
noncomputable def coreCallOperandsAdmittedV2 (locals : List LocalSlot)
    (op : CoreCallOp) (args : List Operand) (dst : Place) : Bool :=
  match op with
  | .memReplace ty =>
    moveDefinitelyDisjoint args dst &&
      !localIsIndirectV2 locals dst.localId &&
      (match args with
       | [_, .move _] | [_, .constant _] => true
       | _ => !tyHasHeapHandleV2 ty)
  | .memSwap _ | .optionTake _ | .sliceIterNext _ =>
    moveDefinitelyDisjoint args dst && !localIsIndirectV2 locals dst.localId
  | .manuallyDropNew ty | .manuallyDropIntoInner ty =>
    match args with
    | [.move _] | [.constant _] => true
    | _ => !tyHasHeapHandleV2 ty
  | .ptrIsNull _ _ | .ptrNull _ _ | .ptrSliceFromRawParts _ _
  | .ptrIsAligned _ _ | .ptrReadUnaligned _ _
  | .ptrWriteUnaligned _ | .ptrCopyNonoverlapping _ _
  | .ptrCopyFromNonoverlapping _ | .nonNullNewUnchecked _ | .ptrCast _
  | .sliceAsPtr _ | .sliceAsMutPtr _
  | .sliceFromRawParts _ | .sliceFromRawPartsMut _ =>
    moveDefinitelyDisjoint args dst &&
      !callInPlaceArgsV2 locals args &&
      !localIsIndirectV2 locals dst.localId
  | .ptrRead _ _ | .ptrWrite _ | .ptrCopy _ _ | .ptrCopyFrom _ | .ptrSwap _
  | .ptrOffset _ _ | .ptrSub _ _ | .ptrWrappingOffset _ _ | .ptrWrappingAdd _ _
  | .ptrWrappingSub _ _ | .ptrByteOffset _ _ | .ptrByteAdd _ _
  | .ptrByteSub _ _ | .ptrWrappingByteOffset _ _ | .ptrWrappingByteAdd _ _
  | .ptrWrappingByteSub _ _ =>
    moveDefinitelyDisjoint args dst &&
      !callInPlaceArgsV2 locals args &&
      !localIsIndirectV2 locals dst.localId
  | _ => true

/-- Allocation ids of the returning frame's in-memory (`.indirect`) locals,
which `rustc` deallocates when it pops the frame. -/
noncomputable def frameLocalAllocIds : List LocalSlot → List AllocId
  | [] => []
  | .indirect mplace :: rest => mplace.allocId :: frameLocalAllocIds rest
  | _ :: rest => frameLocalAllocIds rest

/-- Allocation ids of `allocs`. -/
noncomputable def allocIdsOf : List Allocation → List AllocId
  | [] => []
  | a :: rest => a.allocId :: allocIdsOf rest

/-- Allocations created during the call that are still live on return: the
mutable ones absent from the caller's `callerIds` that are not one of the
returning frame's local allocations (`frameIds`). In Profile v2 these are the
heap buffers of the `Vec` and `Box` contracts
(`Trusted.MirSemantics.AllocContracts`), which outlive the call. Callee
`.rodata` allocations (`.shared`, `isRodataAllocId`) are excluded: no returned
value may point into them (`hasEscapingRodataPtr`). -/
noncomputable def calleeLiveAllocations (callerIds frameIds : List AllocId) :
    List Allocation → List Allocation
  | [] => []
  | a :: rest =>
    if a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId callerIds && natNotElem a.allocId frameIds then
      a :: calleeLiveAllocations callerIds frameIds rest
    else
      calleeLiveAllocations callerIds frameIds rest

/-- Caller-visible memory on a Profile v2 return: the caller's allocations as
updated by the call (`extractCallerMemory`), followed by the heap buffers the
call created and did not free (`calleeLiveAllocations`), so a returned or
grown `Vec`/`Box` buffer is visible to `post`. The returning frame's local
allocations are not visible. -/
noncomputable def extractReturnMemoryV2 (callerMem : CallerMemory)
    (mem : MemoryState) (frameLocals : List LocalSlot) : CallerMemory :=
  ⟨(extractCallerMemory callerMem mem).allocations ++
    calleeLiveAllocations (allocIdsOf callerMem.allocations)
      (frameLocalAllocIds frameLocals) mem.allocations⟩

/-- Whether local `localId` is `r : &mut Vec<T>` or `r : &mut Box<P>`, whose
`Drop` of `(*r)` goes through the `Vec`/`Box` handle readers
(`readVecFromRef`, `readBoxFromRef`) rather than `dropProjectedV2`. -/
noncomputable def isDropHandleRefV2 (bodyLocals : List MirTy)
    (localId : LocalId) : Bool :=
  match getElem? bodyLocals localId with
  | some (.ref .mut (.vec _)) | some (.ref .mut (.box _)) => true
  | _ => false

/-- The `Drop` of the place `(*r).rest` with `r : &mut pt` holding `pv`. It is
the drop half of an assignment through a mutable reference (`*r = v`,
`(*r).f = v`, `(*r).f[i] = v`), which `rustc` lowers to a `Drop` of the old
value followed by the store. `rest` has had its `.index` projections resolved
to `.constantIndex` (`resolveIndexProjsV2`), and `projectMemoryLayoutV2`
admits only field and constant-index projections, bounds-checking the index
against the array length (`.undefined` when out of bounds). A downcast is
`.unsupported`: deinitializing a variant's field in place could leave a niche
enum's tag bytes inconsistent with its payload, so only whole enums are
dropped.

As for writes through `r` (`writePlaceDestV2`), the whole pointee must be live,
mutable, in bounds, and aligned. The leaf value is loaded (`loadIndirectV2`
validates it, and an uninitialized value, which drop elaboration never leaves
behind, is `.unsupported`), its drop glue runs (`dropGlueV2`, which handles
self-recursive values with fuel), and the leaf is deinitialized, as the
unprojected arms do. A leaf type without drop glue, which drop elaboration
never leaves a `Drop` on, a leaf type that is not a supported local type
(which bounds the types `dropGlueV2` reaches), and a pointer without
provenance are `.unsupported`. -/
noncomputable def dropDerefPlaceV2 (mem : MemoryState) (pt : MirTy)
    (pv : PtrVal) (rest : List ProjectionElem) :
    Except FaultKind MemoryState :=
  match layoutOfTyV2 pt, projectMemoryLayoutV2 pt rest, pv.allocId with
  | none, _, _ => .error .unsupported
  | _, .error k, _ => .error k
  | _, _, none => .error .unsupported
  | some ptLay, .ok (leafTy, subOff), some aid =>
    if !isSupportedV2LocalTy leafTy then
      .error .unsupported
    else if !tyNeedsDropV2 leafTy then
      .error .unsupported
    else
      match findAllocation aid mem.allocations with
      | none => .error .undefined
      | some a =>
        if !a.live || !Mutability.beq a.mutability .mut ||
            !isInBounds a pv.offsetBytes.toNat ptLay.size ||
            !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 then
          .error .undefined
        else
          let leaf : MemPlace := ⟨aid, pv.offsetBytes.toNat + subOff⟩
          match loadPlaceLeafAtV2 mem pt rest leafTy leaf with
          | .error k => .error k
          | .ok none => .error .unsupported
          | .ok (some v) =>
            match dropGlueV2 mem leafTy v with
            | .error k => .error k
            | .ok mem1 => deinitPlaceLeafAtV2 mem1 pt rest leafTy leaf

/-- The `Drop` of a projected place `l.rest` rooted at the local `l`, with no
dereference: the drop half of an assignment into a field or element of a
local (`s.f[i] = v`), or the drop of a field a partial move left behind. The
local is first moved to its stack allocation (`promoteLocalToMemory`, as
taking a reference to it does; a local already there stays put), then `rest`
has its `.index` projections resolved (`resolveIndexProjsV2`, `.undefined` on
a dead or uninitialized index local), and the leaf is dropped in place as
through a reference to the local (`dropDerefPlaceV2`), which admits field
and constant-index projections, with constant indices bounds-checked.

A place through a variant (`(l.f as V).i`), which drop elaboration leaves
for the fields a partial move out of the variant did not take, is resolved
by `projectMemoryPlaceV2` instead (`.undefined` unless the enum holds `V`).
Its drop glue runs and the field is left in place, as `moveLocalPlaceV2`
leaves a field moved out through a variant: a variant's field may hold a
niche enum's tag, which a later downcast to drop another field reads. MIR
never drops the field again nor drops the enum whole. The leaf type must be
a supported local type with drop glue. A local's stack place starts its
allocation (`allocateStack`), so the pointer is `⟨mp.allocId, 0⟩`; any other
place is `.unsupported`. The locals returned are those after the
promotion. -/
noncomputable def dropLocalPlaceV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place) :
    Except FaultKind (List LocalSlot × MemoryState) :=
  match promoteLocalToMemory bodyLocals locals mem place.localId with
  | .error k => .error k
  | .ok (lt, mp, locals1, mem1) =>
    if !Nat.beq mp.offset 0 then .error .unsupported else
    match resolveIndexProjsV2 bodyLocals locals1 mem1 place.projection with
    | .error k => .error k
    | .ok resolved =>
      if projsHaveDowncastV2 resolved then
        match projectMemoryPlaceV2 mem1 mp.allocId mp.offset lt [] resolved with
        | .error k => .error k
        | .ok (leafTy, off) =>
          if !isSupportedV2LocalTy leafTy || !tyNeedsDropV2 leafTy then
            .error .unsupported
          else
            match loadPlaceLeafAtV2 mem1 lt resolved leafTy
                ⟨mp.allocId, off⟩ with
            | .error k => .error k
            | .ok none => .error .unsupported
            | .ok (some v) =>
              match dropGlueV2 mem1 leafTy v with
              | .error k => .error k
              | .ok mem2 => .ok (locals1, mem2)
      else
        match dropDerefPlaceV2 mem1 lt
            ⟨some mp.allocId, 0, .isize⟩ resolved with
        | .ok mem2 => .ok (locals1, mem2)
        | .error k => .error k

/-- The `Drop` of a projected place, returning the locals and memory after it:
- `(*r).rest` with `r : &mut pt` (`rest` possibly empty) is
  `dropDerefPlaceV2`, which leaves the locals unchanged. As `rustc` evaluates
  the place before dropping it, the pointer is read first and then every index
  local in `rest` (`resolveIndexProjsV2`); a dead `r` or index local is
  `.undefined`, as for any read of it. A wide pointer (to a slice, which has
  no layout) is `.unsupported`.
- A field `t.i` of a tuple local held directly in its slot, or a field
  chain `(t.i).rest` of one (`moveTuplePathV2`), is moved out of the tuple as
  `move` of the same place is (`readPlaceV2`, which leaves the other fields
  in place, faults on a field already moved out, and leaves a variant's field
  in place), and then its drop glue runs. Its type must be a supported local
  type with drop glue.
- Every other place rooted at a local is `dropLocalPlaceV2`, which drops it
  through the local's stack allocation.
Every other place is `.unsupported`. -/
noncomputable def dropProjectedV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place) :
    Except FaultKind (List LocalSlot × MemoryState) :=
  match place.projection with
  | .deref :: rest =>
    match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | some (.ref .mut pt), some slot =>
      let ptrRes : Except FaultKind (Option Val) :=
        match slot with
        | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
        | .immediate optVal => .ok optVal
        | .indirect mp => loadIndirectV2 mem (.ref .mut pt) mp
      match ptrRes with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some (.ptr pv)) =>
        match resolveIndexProjsV2 bodyLocals locals mem rest with
        | .error k => .error k
        | .ok resolved =>
          match dropDerefPlaceV2 mem pt pv resolved with
          | .ok mem1 => .ok (locals, mem1)
          | .error k => .error k
      | .ok (some _) => .error .unsupported
    | _, _ => .error .unsupported
  | .field _ _ :: _ =>
    match getElem? bodyLocals place.localId, getElem? locals place.localId with
    | some (.tuple _), some (.immediate _)
    | some (.tuple _), some (.partialTuple _) =>
      match readPlaceV2 bodyLocals locals mem true place with
      | .error k => .error k
      | .ok (_, none, _, _) => .error .unsupported
      | .ok (fTy, some v, locals1, mem1) =>
        if !isSupportedV2LocalTy fTy || !tyNeedsDropV2 fTy then
          .error .unsupported
        else
          match dropGlueV2 mem1 fTy v with
          | .error k => .error k
          | .ok mem2 => .ok (locals1, mem2)
    | _, _ => dropLocalPlaceV2 bodyLocals locals mem place
  | _ :: _ => dropLocalPlaceV2 bodyLocals locals mem place
  | [] => .error .unsupported

/-- Whether a failing `TerminatorKind.assert` with message `msg` initiates a
modeled safe panic under `overflowChecks`, matching `evalAssertFailure`:
non-optional safe panics (`boundsCheck`, `overflow .div`, `overflow .rem`,
`divByZero`, `remByZero`) always qualify, optional overflow checks qualify iff
`overflowChecks = true`, and defined nounwind pointer-dereference check panics
(`misalignedPtrDeref`, `nullPtrDeref`) stay fail-closed (`.unsupported`). -/
noncomputable def assertMsgMayPanicV2 (msg : AssertKind)
    (overflowChecks : Bool) : Bool :=
  match msg with
  | .boundsCheck | .overflow .div | .overflow .rem
  | .divByZero | .remByZero => true
  | .overflow .add | .overflow .sub | .overflow .mul | .overflow .shl
  | .overflow .shr | .overflowNeg => overflowChecks
  | _ => false

/-- Whether call unwind edge `unwind` is admitted under `ps`: non-cleanup
edges reduce definitionally to `true` without inspecting `ps`, while
`.cleanup _` is admitted iff `ps = .unwind`. -/
@[reducible] noncomputable def callUnwindAllowedV2 (ps : PanicStrategy) :
    UnwindAction → Bool
  | .cleanup _ =>
    match ps with
    | .abort => false
    | .unwind => true
  | _ => true

/-- Profile v2 sysroot call admission, matching `callTargetAdmitted` except
permitting calls inside cleanup blocks and admitting `.cleanup _` unwind edges
under `PanicStrategy.unwind` (since pinned `core::num` primitives never
unwind). -/
noncomputable def sysrootCallTargetAdmittedV2 (body : Body)
    (calleeBody : Body) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction)
    (panicStrategy : PanicStrategy) : Bool :=
  (callUnwindAllowedV2 panicStrategy unwind) &&
    (match target with
     | none => true
     | some tgt => Nat.blt tgt body.basicBlocks.length) &&
    dst.projection.isEmpty &&
    moveDefinitelyDisjoint args dst &&
    Nat.beq args.length calleeBody.argumentCount &&
    Nat.blt calleeBody.argumentCount calleeBody.locals.length &&
    (match getElem? body.locals dst.localId, getElem? calleeBody.locals 0 with
     | some dstTy, some retTy =>
       isSupportedScalarOrUnitTy dstTy && MirTy.beq dstTy retTy
     | _, _ => false) &&
    callArgsMatchBody body.locals args
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)

/-- Deallocate the stack allocations of a popped frame's locals
(`deallocateLocal` on every slot). -/
noncomputable def deallocateFrameLocalsV2 (mem : MemoryState) :
    List LocalSlot → Except FaultKind MemoryState
  | [] => .ok mem
  | slot :: rest =>
    match deallocateLocal mem slot with
    | .error k => .error k
    | .ok mem1 => deallocateFrameLocalsV2 mem1 rest

/-- Single-frame panic/unwind dispatch in Profile v2 (`evalTerminatorV2`).
Under `hasLocalPanicHandler = true`, fails closed as `.fault .unsupported`.
Under `panicStrategy = .abort`, aborts on non-cleanup unwind actions and fails
closed on `.cleanup _`. Under `panicStrategy = .unwind`:
- `.cleanup tgt`: transfers control to cleanup block `tgt` (requiring
  `tgt` to be in bounds with `cleanup = true`);
- `.terminate`: aborts the process cleanly (`.done (.aborted callerMem)`);
- `.unreachable`: faults `.undefined` ("unwinding past a frame that does not
  allow unwinding");
- `.continue_`: deallocates the exiting root frame's stack locals and completes
  with `.done (.unwound _)` carrying post-mutation caller memory and live heap
  allocations. -/
noncomputable def evalSingleFrameUnwindPanicV2 (body : Body)
    (frame : FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (panicStrategy : PanicStrategy) (unwind : UnwindAction)
    (hasLocalPanicHandler : Bool) : StepResult State TerminalOut :=
  if hasLocalPanicHandler then
    .fault .unsupported
  else
    match panicStrategy, unwind with
    | .abort, .continue_ | .abort, .unreachable | .abort, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .abort, .cleanup _ => .fault .unsupported
    | .unwind, .cleanup tgt =>
      match getElem? body.basicBlocks tgt with
      | some tgtBb =>
        if tgtBb.cleanup then
          jumpToBlock frame mem callerMem tgt
        else
          .fault .unsupported
      | none => .fault .unsupported
    | .unwind, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .unwind, .unreachable =>
      .fault .undefined
    | .unwind, .continue_ =>
      match deallocateFrameLocalsV2 mem frame.locals with
      | .error k => .fault k
      | .ok mem1 =>
        .done (.unwound (extractReturnMemoryV2 callerMem mem1 []))

/-- Evaluate a basic block's `TerminatorKind` in Profile v2.

`.return_` faults with `.undefined` unless every returned reference is
valid, belongs to caller memory, and has `&mut` spans disjoint from the other
returned spans. A returned value is "produced", so it must be valid
(`src/behavior-considered-undefined.md:69-73`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`):

> "* Producing an [invalid value][invalid-values]. "Producing" a value happens
>   any time a value is assigned to or read from a place, passed to a
>   function/primitive operation or returned from a function/primitive
>   operation."

Returned references are also considered live for the aliasing rules (lines
44-45 there). Popping the frame deallocates the callee's locals
(`compiler/rustc_const_eval/src/interpret/stack.rs:442-453`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so a reference into callee stack
memory would dangle (`refsStayInCallerMem`). Conservative divergence: a
reference to a zero-sized callee local never dangles in Rust, but Lean rejects
it.
Heap buffers that the call created and did not free stay visible to the
caller (`extractReturnMemoryV2`).

`.assert` continues when the condition matches `expected`. Otherwise the
terminator "initiates a panic"
(`compiler/rustc_middle/src/mir/syntax.rs:853-854`). The
`MisalignedPointerDereference` and `NullPointerDereference` asserts are
inserted by the `-Zub-checks` passes
(`compiler/rustc_mir_transform/src/check_pointers.rs:24-42`) in front of
pointer dereferences. In `rustc` / Miri,
`AssertKind::MisalignedPointerDereference` and
`AssertKind::NullPointerDereference` invoke defined non-unwinding panic lang
items rather than raising UB directly, so `evalAssertFailure` fails closed as
`.fault .unsupported` (never `.fault .undefined`) while panic lang-item shims
remain unmodeled. Every failed assert delegates to `evalAssertFailure`: under
`--panic abort` without a crate-local `#[panic_handler]` and with a non-cleanup
unwind action, non-optional safe panics return
`.done (.aborted (extractCallerMemory callerMem mem1))`, and so do optional
overflow checks when `overflowChecks = true`; optional overflow checks without
`overflowChecks`, crates with a crate-local `#[panic_handler]`, cleanup
unwinds, pointer-dereference check panics, and `--panic unwind` stay
`.fault .unsupported`.

A returning `.coreCall op args dst (some target) unwind` validates that `dst`
is unprojected, its operands are admitted by `coreCallOperandsAdmittedV2`
(`.fault .unsupported` otherwise), and `dst` is typed in `body.locals` and live
in `locals1` after evaluating `args` (`none => .fault .unsupported`,
`some .dead => .fault .undefined`, matching `evalCallV2`, so a dead destination
faults UB rather than aborting cleanly). When `execCoreCallOpWithMemOutcome`
reports `.panicked` (a safe unconditional `core`/`alloc` contract panic, such
as an out-of-bounds slice or array range or `Vec` index, `split_at` past
length, `Option::unwrap` on `None`, or `Vec` capacity overflow), it delegates
to `evalCorePanicAbort` carrying `extractCallerMemory callerMem mem1`.

Diverging `.coreCall .panicAbort args dst none unwind` validates `dst`
(`MirTy.never` with a live local slot in `frame.locals`), evaluates `args` via
`evalArgOperandsV2` (`validatePanicAbortArgs`), and delegates to
`evalCorePanicAbort` carrying `extractCallerMemory callerMem mem1`. In
`vendor/lean-miri/Miri/Interpreter/Call.lean:670` and `Place.lean:80-86`,
`evalCallTerminator` evaluates `dest` via `localToPlace`, which does not check
slot liveness on sized locals (`MirTy.never` is sized `⟨0, 0⟩`), and a
diverging call never writes `destPlace`, so Miri aborts rather than raising UB
on a `.dead` destination. Rejecting `none` or `some .dead` on `dst` as
`.fault .unsupported` here is stricter than Miri and fail-closed (`rustc` never
emits a dead destination on a call).

`.sysrootCall` executes `sysrootNumBody op` atomically, which is equivalent to
pushing and returning a frame because `sysrootNumBody` has no memory effects
and `callTargetAdmitted` requires unprojected arguments and destination.
Arguments are evaluated left-to-right before writing the destination, matching
`rustc`; unchecked arithmetic overflow faults `.undefined`, and diverging
(`target = none`) or `-Cpanic=abort` cleanup calls fault `.unsupported`. -/
noncomputable def evalTerminatorV2 (body : Body) (bb : BasicBlock)
    (frame : FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (panicStrategy : PanicStrategy := .unwind)
    (hasLocalPanicHandler : Bool := true)
    (overflowChecks : Bool := false) :
    StepResult State TerminalOut :=
  match bb.terminator with
  | .goto target => jumpToBlock frame mem callerMem target
  | .return_ =>
    if bb.cleanup then
      .fault .unsupported
    else
      match getElem? body.locals 0 with
      | none => .fault .unsupported
      | some retTy =>
        let retRes : Except FaultKind Val :=
          match getElem? frame.locals 0 with
          | some (.immediate (some v)) => .ok v
          | some (.immediate none) | some .dead | some (.partialTuple _)
          | some (.movedEnumDiscr _) => .error .undefined
          | some (.indirect mplace) =>
            match loadIndirectV2 mem retTy mplace with
            | .ok (some v) => .ok v
            | .ok none => .error .undefined
            | .error k => .error k
          | none => .error .unsupported
        match retRes with
        | .error k => .fault k
        | .ok retVal =>
          if hasEscapingRodataPtr callerMem mem retTy retVal then
            .fault .unsupported
          else if !refsStayInCallerMem callerMem retTy retVal ||
              !(if !tyHasDynV2 retTy then
                  refsValidInMem mem retTy retVal
                else
                  refsValidInMemWithVTables body.vtables mem retTy retVal) ||
              !spansPairwiseDisjoint
                (if !tyHasDynV2 retTy then
                  valueAccessSpans mem retTy retVal
                 else
                  valueAccessSpansWithVTables body.vtables mem retTy retVal) then
            .fault .undefined
          else
            .done (.returned
              ⟨retVal, extractReturnMemoryV2 callerMem mem frame.locals⟩)
  | .unreachable => .fault .undefined
  | .switchInt discr targets =>
    match evalPrimitiveOperandV2 body.locals frame.locals mem discr with
    | .error k => .fault k
    | .ok (discrVal, localsAfterDiscr, memAfterDiscr) =>
      let targetRes : Except FaultKind BasicBlockId :=
        match discrVal with
        | .scalar sv =>
          evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches
        | .bool b =>
          evalBoolSwitchBranches b targets.otherwise targets.branches
        | .char c =>
          evalCharSwitchBranches c targets.otherwise targets.branches
        | _ =>
          match targets.branches with
          | [] => .ok targets.otherwise
          | _ :: _ => .error .unsupported
      match targetRes with
      | .error k => .fault k
      | .ok target =>
        jumpToBlock { frame with locals := localsAfterDiscr } memAfterDiscr
          callerMem target
  | .assert cond expected msg target unwind =>
    match evalPrimitiveOperandV2 body.locals frame.locals mem cond with
    | .error k => .fault k
    | .ok (condVal, locals1, mem1) =>
      match condVal with
      | .bool b =>
        if b == expected then
          jumpToBlock { frame with locals := locals1 } mem1 callerMem target
        else if assertMsgMayPanicV2 msg overflowChecks then
          evalSingleFrameUnwindPanicV2 body { frame with locals := locals1 }
            mem1 callerMem panicStrategy unwind hasLocalPanicHandler
        else
          .fault .unsupported
      | _ => .fault .unsupported
  | .coreCall op args dst (some target) unwind =>
    if !dst.projection.isEmpty ||
        !coreCallOperandsAdmittedV2 frame.locals op args dst then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
        match evalArgOperandsV2 body.locals frame.locals mem args with
        | .error k => .fault k
        | .ok (typedArgs, locals1, mem1) =>
          match getElem? locals1 dst.localId with
          | none => .fault .unsupported
          | some .dead => .fault .undefined
          | some _ =>
            match (match op with
              | .memSizeOfVal _ | .memAlignOfVal _
              | .optionUnwrap _ | .tryBranchOption _ =>
                execCoreCallOpWithVTablesOutcome body.vtables mem1 op
                  typedArgs dstTy
              | _ =>
                execCoreCallOpWithMemOutcome mem1 op typedArgs dstTy) with
            | .fault k => .fault k
            | .panicked =>
              evalSingleFrameUnwindPanicV2 body { frame with locals := locals1 }
                mem1 callerMem panicStrategy unwind hasLocalPanicHandler
            | .ok resVal mem2 =>
              match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
              | .error k => .fault k
              | .ok (locals2, mem3) =>
                jumpToBlock { frame with locals := locals2 } mem3 callerMem
                  target
  | .coreCall .panicAbort args dst none unwind =>
    if !dst.projection.isEmpty then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId,
          getElem? frame.locals dst.localId with
      | some .never, some (.immediate _)
      | some .never, some (.indirect _) =>
        match evalArgOperandsV2 body.locals frame.locals mem args with
        | .error k => .fault k
        | .ok (typedArgs, locals1, mem1) =>
          match validatePanicAbortArgs mem1 typedArgs with
          | .error k => .fault k
          | .ok () =>
            evalSingleFrameUnwindPanicV2 body { frame with locals := locals1 }
              mem1 callerMem panicStrategy unwind hasLocalPanicHandler
      | _, _ => .fault .unsupported
  | .drop place target _ =>
    -- A `Drop` of a type without drop glue is a no-op upstream ("After drop
    -- elaboration: `Drop` terminators are a complete nop for types that have
    -- no drop glue."), and `rustc`'s `eval_terminator` jumps straight to
    -- `target` ("This is the branch we enter if and only if the dropped type
    -- has no drop glue whatsoever. ... we do nothing here."). For other types
    -- it runs the drop glue ("`Drop` terminators behave exactly like a call
    -- to `core::mem::drop_glue` with a reference to the given place"), which
    -- `dropGlueV2` models (`compiler/rustc_middle/src/mir/syntax.rs:744-746`,
    -- `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). In both
    -- cases, as with `Operand.move`, Profile v2 then conservatively
    -- deinitializes the dropped place, which can only make later reads fault.
    --
    -- Drop elaboration never leaves a `Drop` on a place that may be
    -- uninitialized: `ElaborateDropsCtxt::drop_style` returns
    -- `(false, _, _) => DropStyle::Dead` for a place that is not maybe-init,
    -- and `elaborate_drop` replaces that `Drop` with a `Goto`; a maybe-init,
    -- maybe-uninit place is guarded by a drop flag
    -- (`compiler/rustc_mir_transform/src/elaborate_drops.rs:187-192` and
    -- `compiler/rustc_mir_transform/src/elaborate_drops.rs:500-506`, same
    -- pin). Dropping an uninitialized value with drop glue therefore cannot
    -- happen in captured MIR and faults with `.unsupported` instead of
    -- silently succeeding.
    --
    -- The admitted places are an unprojected local of a supported local type
    -- (`isSupportedV2LocalTy`, which bounds the owned types `dropGlueV2` can
    -- reach); for types with drop glue, `(*r)` and `(*r).f..` with
    -- `r : &mut T` (the drop half of `*r = new` and `(*r).f = new`): through
    -- the handle readers for `r : &mut Vec<T>` or `r : &mut Box<P>`, and
    -- otherwise `dropProjectedV2`, as are a field `t.i` of a tuple local, whose
    -- value is moved out as by `Operand.move` before its drop glue runs, and
    -- field and element places of a local (`s.f[i]`), dropped in place in the
    -- local's stack allocation. Every other place faults with `.unsupported`.
    match place.projection with
    | [] =>
      match getElem? body.locals place.localId,
          getElem? frame.locals place.localId with
      | some ty, some (.immediate optVal) =>
        if !isSupportedV2LocalTy ty then
          .fault .unsupported
        else
          let glueRes : Except FaultKind MemoryState :=
            if !tyNeedsDropV2 ty then
              .ok mem
            else
              match optVal with
              | none => .error .unsupported
              | some v => dropGlueV2 mem ty v
          match glueRes with
          | .error k => .fault k
          | .ok mem1 =>
            match setElem? frame.locals place.localId (liveUninitSlot ty) with
            | some locals1 =>
              jumpToBlock { frame with locals := locals1 } mem1 callerMem
                target
            | none => .fault .unsupported
      | some ty, some (.indirect mplace) =>
        if !isSupportedV2LocalTy ty then
          .fault .unsupported
        else
          let glueRes : Except FaultKind MemoryState :=
            if !tyNeedsDropV2 ty then
              .ok mem
            else
              match loadIndirectV2 mem ty mplace with
              | .error k => .error k
              | .ok none => .error .unsupported
              | .ok (some v) => dropGlueV2 mem ty v
          match glueRes with
          | .error k => .fault k
          | .ok mem1 =>
            match deinitIndirectV2 mem1 ty mplace with
            | .ok mem2 => jumpToBlock frame mem2 callerMem target
            | .error k => .fault k
      | _, _ => .fault .unsupported
    | [.deref] =>
      if !isDropHandleRefV2 body.locals place.localId then
        match dropProjectedV2 body.locals frame.locals mem place with
        | .ok (locals1, mem1) =>
          jumpToBlock { frame with locals := locals1 } mem1 callerMem target
        | .error k => .fault k
      else
      match getElem? body.locals place.localId,
          getElem? frame.locals place.localId with
      | some (.ref .mut pt), some slot =>
        -- Only `Vec` and `Box` pointees reach this arm (`isDropHandleRefV2`);
        -- any other pointee would fault with `.unsupported` (`handleRes`).
        -- The reference's own type was admitted with the body
        -- (`isSupportedV2LocalTy`), and `readVecFromRef`/`readBoxFromRef`
        -- check the element or pointee type again.
        let ptrRes : Except FaultKind (Option Val) :=
          match slot with
          | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
          | .immediate optVal => .ok optVal
          | .indirect mplace => loadIndirectV2 mem (.ref .mut pt) mplace
        match ptrRes with
        | .error k => .fault k
        | .ok (some (.ptr selfPtr)) =>
          let handleRes : Except FaultKind Val :=
            match pt with
            | .vec elem =>
              match readVecFromRef mem true elem selfPtr with
              | .error k => .error k
              | .ok v => .ok v.toVal
            | .box pointee =>
              match readBoxFromRef mem true pointee selfPtr with
              | .error k => .error k
              | .ok b => .ok (.boxPtr b.ptr b.len)
            | _ => .error .unsupported
          match handleRes, selfPtr.allocId with
          | .error k, _ => .fault k
          | _, none => .fault .undefined
          | .ok v, some aid =>
            match dropGlueV2 mem pt v with
            | .error k => .fault k
            | .ok mem1 =>
              match deinitIndirectV2 mem1 pt
                  ⟨aid, selfPtr.offsetBytes.toNat⟩ with
              | .ok mem2 => jumpToBlock frame mem2 callerMem target
              | .error k => .fault k
        | .ok _ => .fault .undefined
      | _, _ => .fault .unsupported
    | _ =>
      match dropProjectedV2 body.locals frame.locals mem place with
      | .ok (locals1, mem1) =>
        jumpToBlock { frame with locals := locals1 } mem1 callerMem target
      | .error k => .fault k
  | .sysrootCall op args dst (some target) unwind =>
    if !sysrootCallTargetAdmittedV2 body (sysrootNumBody op) args dst
        (some target) unwind panicStrategy then
      .fault .unsupported
    else
      let expectedTy : MirTy := .int op.width op.signed
      match evalArgOperandsV2 body.locals frame.locals mem args with
      | .error k => .fault k
      | .ok (typedArgs, locals1, mem1) =>
        match typedArgs with
        | [(_, v1), (_, v2)] =>
          match evalBinOp (sysrootNumBinOp op.kind) v1 v2 with
          | .error k => .fault k
          | .ok resVal =>
            match writePlaceV2 body.locals locals1 mem1 dst expectedTy
                resVal with
            | .error k => .fault k
            | .ok (locals2, mem2) =>
              jumpToBlock { frame with locals := locals2 } mem2 callerMem
                target
        | _ => .fault .unsupported
  | .unwindResume =>
    if !bb.cleanup || hasLocalPanicHandler then
      .fault .unsupported
    else
      match panicStrategy with
      | .abort => .fault .unsupported
      | .unwind =>
        match deallocateFrameLocalsV2 mem frame.locals with
        | .error k => .fault k
        | .ok mem1 =>
          .done (.unwound (extractReturnMemoryV2 callerMem mem1 []))
  | .coreCall _ _ _ none _ | .sysrootCall _ _ _ none _
  | .call _ _ _ _ _ | .callNe _ _ _ _ _
  | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
  | .callIndirect _ _ _ _ _ _ | .osSync _ _ _ _ _ | .unsupported =>
    .fault .unsupported

/-- Whether a function calling-convention ABI is admitted for execution in
Profile v2 / v3 (`ExternAbi::Rust`, non-unwinding `ExternAbi::C`, and
non-unwinding Linux `ExternAbi::System`). Unwinding foreign ABIs
(`C-unwind`, `system-unwind`) remain fail-closed until cross-ABI unwinding is
modeled. -/
noncomputable def abiAdmittedV2 : AbiKind → Bool
  | .rust => true
  | .c false => true
  | .system false => true
  | .c true => false
  | .system true => false

/-- Static admission of a callee body for a Profile v2 intra-crate call:
the per-body checks of `initStateV2` (non-empty blocks, in-bounds argument
count and storage annotations, well-typed `Discriminant` and `Cast`
destinations and `Assert` conditions, and supported local types) and the
reference/raw-pointer separation, `.fakeAddressOf` discipline, and
`&&int`-free signatures of `Trusted.MirSemantics.BodyStaticAdmittedV2`
(`bodyMixesRefsAndRawPtrsV2`, `bodyFakeAddressOfValidV2`,
`bodyHasNestedRefSignatureV2`), and well-formed self-recursive struct types
(`recTyWfV2`), so every frame on the stack satisfies the same static
invariants as an entry body.

The callee may be either safe (`isUnsafe = false`) or `unsafe`
(`isUnsafe = true`). Executing the callee's body inside the caller's run
catches every modeled UB the callee reaches on the caller's arguments, while
`Trusted.MirSemantics.ProgramVerifiedV2` and `Trusted.Framework.MirProfileV2`
additionally enforce `Trusted.MirSemantics.CallSiteSafetyV2` at every reachable
frame push to an `unsafe fn` callee so the caller must discharge the callee's
declared `SpecsV2.safety` (or structured `VerifiedEntry.contract.safetyPre`)
precondition on the evaluated call-site arguments and memory. -/
noncomputable def bodyCallAdmittedV2 (callee : Body) : Bool :=
  !callee.isExternal &&
    abiAdmittedV2 callee.abi &&
    !callee.basicBlocks.isEmpty &&
    Nat.blt callee.argumentCount callee.locals.length &&
    storageAnnotationsInBounds callee &&
    discriminantTypesValidV2 callee &&
    castTypesValid callee &&
    assertConditionTypesValid callee &&
    callee.locals.all isSupportedV2LocalTy &&
    !bodyMixesRefsAndRawPtrsV2 callee &&
    bodyFakeAddressOfValidV2 callee &&
    !bodyHasNestedRefSignatureV2 callee &&
    callee.locals.all (recTyWfV2 none)

/-- Lift a single-frame `StepResult` onto an ambient `callers` tail stack.
When `callers = []`, return `res` directly so single-frame steps reduce
definitionally to the underlying statement or terminator transition. -/
noncomputable def attachCallers (callers : List FrameState)
    (res : StepResult State TerminalOut) : StepResult State TerminalOut :=
  match callers with
  | [] => res
  | _ :: _ =>
    match res with
    | .step s' => .step { s' with frames := s'.frames ++ callers }
    | .done out => .done out
    | .fault k => .fault k

/-- Check that `calleeBody` is call-admitted and its vtable table agrees with
`p.vtables`. Reduces to `bodyCallAdmittedV2 calleeBody` when both vtable
tables are empty. -/
noncomputable def bodyCallAdmittedWithProgramV2 (p : Program)
    (calleeBody : Body) : Bool :=
  bodyCallAdmittedV2 calleeBody &&
    ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables)
/-- Evaluate a direct intra-crate call `callee(args) -> dst` (and the
`eq` call of `TerminatorKind.callNe`) in Profile v2, matching the `Call` case
of `eval_terminator` in `compiler/rustc_const_eval/src/interpret/step.rs`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "self.eval_callee_and_args(terminator, func, args, &destination)?;"
> "let destination = self.eval_place(destination)?;"
> "self.init_fn_call("

- The call must return (`target = some _`) without a cleanup unwind edge,
  and `dst` must be an unprojected local whose type is the callee's return
  type `locals[0]`.
- The `move` arguments and `dst` must be unprojected, pairwise distinct
  locals (`moveDefinitelyDisjoint`, upstream's `move_definitely_disjoint`
  plus Profile v1's ban on projected moved places), and none of them may
  already live in memory (`callInPlaceArgsV2`, `localIsIndirectV2`), as in
  Profile v1's `evalCallArg` and `evalCallTerminator`. Even for disjoint
  arguments, upstream passes a moved `.indirect` local in place and protects
  it, and protects an `.indirect` destination, for the duration of the call
  (`protectArgument` in `Miri.Interpreter.Call`), so a callee write through
  a raw pointer to either is UB. Profile v2 does not model in-place passing
  or protectors and fails closed (`.unsupported`), also for an `.indirect`
  copied argument when the call moves an argument. Profile v1 also rejects
  a partially moved tuple (`.partialTuple`) destination, but only because
  Profile v1 never creates one; here the return overwrites the whole local
  (`writePlaceV2`), as an assignment does, which is well defined upstream.
- The callee body `p.bodies[callee]` must pass `bodyCallAdmittedWithProgramV2`.
- The arguments are evaluated left to right (`evalArgOperandsV2`, moving out
  of moved caller locals). Then `dst` must be live (`.undefined` otherwise),
  as `eval_place` of a dead local is UB even if the callee never returns.
- The arguments must match the callee's parameter types statically and by
  value, and, as at entry (`initStateV2`), every reference argument must be
  valid and mutable references must not overlap (`.undefined` otherwise).
- The callee frame starts at block 0 with locals initialized like an entry
  frame (`initLocalsLoop`) and records the return place `dst` and
  continuation `target` (`retDst?`/`retTarget?`). The caller frame keeps its
  location at the call terminator, from which `evalReturnToCallerV2` reads
  whether to negate the result (`.callNe`). -/
noncomputable def evalCallV2 (p : Program) (body : Body) (frame : FrameState)
    (callers : List FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  match target with
  | none => .fault .unsupported
  | some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !moveDefinitelyDisjoint args dst then
      .fault .unsupported
    else if callInPlaceArgsV2 frame.locals args then
      .fault .unsupported
    else if localIsIndirectV2 frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId, getElem? p.bodies callee with
      | some dstTy, some calleeBody =>
        if !bodyCallAdmittedWithProgramV2 p calleeBody then
          .fault .unsupported
        else
          let paramTys :=
            (calleeBody.locals.drop 1).take calleeBody.argumentCount
          match getElem? calleeBody.locals 0 with
          | none => .fault .unsupported
          | some retTy =>
            if !MirTy.beq retTy dstTy then
              .fault .unsupported
            else
              match evalArgOperandsV2 body.locals frame.locals mem args with
              | .error k => .fault k
              | .ok (typedArgs, locals1, mem1) =>
                match getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  let argVals := argValues typedArgs
                  if !typedArgsMatchV2 typedArgs paramTys ||
                      !checkArgsMatchV2 argVals paramTys then
                    .fault .unsupported
                  else if !(if !tyListHasDynV2 paramTys then
                              refsValidInMemList mem1 paramTys argVals
                            else
                              refsValidInMemListWithVTables p.vtables mem1 paramTys argVals) ||
                      !spansPairwiseDisjoint
                        (if !tyListHasDynV2 paramTys then
                          valueAccessSpansList mem1 paramTys argVals
                         else
                          valueAccessSpansListWithVTables p.vtables mem1 paramTys argVals) then
                    .fault .undefined
                  else
                    let calleeFrame : FrameState := {
                      defId := callee
                      blockIdx := 0
                      stmtIdx := 0
                      locals :=
                        initLocalsLoop calleeBody argVals 0 calleeBody.locals
                      retDst? := some dst
                      retTarget? := target
                    }
                    .step {
                      frames :=
                        calleeFrame :: { frame with locals := locals1 } :: callers
                      callerMem
                      mem := mem1
                    }
      | _, _ => .fault .unsupported

/-- Look up virtual method entry `slotIdx` in `VTableDesc.methods` without
higher-order combinators. -/
noncomputable def findVTableMethodSlotV2 (slotIdx : Nat) :
    List VTableMethodEntry → Option VTableMethodEntry
  | [] => none
  | e :: rest =>
    if Nat.beq e.slotIdx slotIdx then some e else findVTableMethodSlotV2 slotIdx rest

/-- Static types only from an evaluated argument list. -/
noncomputable def argTypes : List (MirTy × Val) → List MirTy
  | [] => []
  | (t, _) :: rest => t :: argTypes rest

/-- Whether two Profile v2 types have equal computed `(size, alignLog2)`
layouts (returning `none` if either type lacks a layout). Used by
`fnPtrSigCheckV2` to distinguish guaranteed-UB ABI size/alignment mismatches
(`.undefined`) from same-layout cross-type punning (`.unsupported`). -/
noncomputable def layoutEqV2 (t₁ t₂ : MirTy) : Option Bool :=
  match layoutOfTyV2 t₁, layoutOfTyV2 t₂ with
  | some l₁, some l₂ =>
    some (Nat.beq l₁.size l₂.size && Nat.beq l₁.alignLog2 l₂.alignLog2)
  | _, _ => none

/-- Check elementwise layout agreement between call arguments `typedArgs` and
callee parameter types `paramTys`, returning `some false` on any arity or
size/alignment mismatch, `some true` when all layouts match, and `none` when a
layout cannot be computed. -/
noncomputable def argLayoutsMatchV2 :
    List (MirTy × Val) → List MirTy → Option Bool
  | [], [] => some true
  | (argTy, _) :: restArgs, paramTy :: restParams =>
    match layoutEqV2 argTy paramTy, argLayoutsMatchV2 restArgs restParams with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | _, _ => some false

/-- Signature compatibility check for indirect function-pointer calls
(`TerminatorKind.callIndirect`):
- Exact `MirTy` match on return type and all arguments: `.ok ()`.
- Arity mismatch or provable size/alignment layout mismatch between caller and
  callee return/parameter types: `.error .undefined` (matching Miri's
  `AbiMismatch` UB).
- Equal arity and matching layouts with distinct `MirTy`s (e.g. `u32` vs
  `i32`, where Miri may allow ABI-compatible punning): fail closed with
  `.error .unsupported`. -/
noncomputable def fnPtrSigCheckV2 (retTy dstTy : MirTy)
    (typedArgs : List (MirTy × Val)) (paramTys : List MirTy) :
    Except FaultKind Unit :=
  if MirTy.beq retTy dstTy && typedArgsMatchV2 typedArgs paramTys then
    .ok ()
  else
    match layoutEqV2 retTy dstTy, argLayoutsMatchV2 typedArgs paramTys with
    | some false, _ | _, some false => .error .undefined
    | _, _ => .error .unsupported

/-- ABI compatibility check for indirect function-pointer calls
(`TerminatorKind.callIndirect`):
- Equal admitted non-unwinding ABIs (`.rust`/`.rust`, `.c false`/`.c false`,
  `.system false`/`.system false`): `.ok ()`.
- Calling a non-unwinding `extern "C"` or `extern "system"` function through a
  `Rust`-ABI function pointer, or calling a `Rust`-ABI function through a
  non-unwinding `extern "C"` or `extern "system"` function pointer:
  `.error .undefined` (matching Miri's `AbiMismatch` UB).
- Cross-foreign `C` vs `system` (which alias on Linux x86-64 under Miri, so
  claiming UB would be unsound, while on Windows x86-32 they differ) and any
  unwinding foreign ABI (`.c true`, `.system true`): fail closed with
  `.error .unsupported`. -/
noncomputable def fnPtrAbiCheckV2 (callAbi calleeAbi : AbiKind) :
    Except FaultKind Unit :=
  match callAbi, calleeAbi with
  | .rust, .rust => .ok ()
  | .c false, .c false => .ok ()
  | .system false, .system false => .ok ()
  | .rust, .c false | .rust, .system false
  | .c false, .rust | .system false, .rust => .error .undefined
  | _, _ => .error .unsupported

/-- Evaluate an indirect function-pointer call `TerminatorKind.callIndirect`
in Profile v2. Evaluates `func` first, then `args` left to right (matching
`rustc_const_eval`'s `eval_callee_and_args`), verifies `dst` is live, resolves
`funcVal` against `p.bodies` (faulting `.undefined` on forged provenance-free
integer scalars, null pointers, or data-allocation pointers with `aid ≥ 1`;
failing closed with `.unsupported` on out-of-range body ids or unadmitted
callees), enforces calling-convention ABI compatibility (`fnPtrAbiCheckV2`) and
signature compatibility (`fnPtrSigCheckV2`), validates reference arguments and
borrow disjointness, and pushes the callee frame. -/
noncomputable def evalCallIndirectV2 (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (abi : CallAbi) (func : Operand)
    (args : List Operand) (dst : Place) (target : Option BasicBlockId)
    (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  match target with
  | none => .fault .unsupported
  | some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !abiAdmittedV2 abi.toAbiKind ||
        !dst.projection.isEmpty ||
        !moveDefinitelyDisjoint (func :: args) dst ||
        callInPlaceArgsV2 frame.locals (func :: args) ||
        localIsIndirectV2 frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
        match evalOperandToSlotV2 body.locals frame.locals mem func with
        | .error k => .fault k
        | .ok (_, none, _, _) => .fault .undefined
        | .ok (.fnPtr _, some funcVal, locals0, mem0) =>
          match evalArgOperandsV2 body.locals locals0 mem0 args with
          | .error k => .fault k
          | .ok (typedArgs, locals1, mem1) =>
            match getElem? locals1 dst.localId with
            | none => .fault .unsupported
            | some .dead => .fault .undefined
            | some _ =>
              match funcVal with
              | .scalar _ => .fault .undefined
              | .ptr fp =>
                match fp.allocId with
                | none => .fault .undefined
                | some 0 =>
                  match fp.offsetBytes.toNat with
                  | 0 => .fault .undefined
                  | callee + 1 =>
                    match getElem? p.bodies callee with
                    | none => .fault .unsupported
                    | some calleeBody =>
                      if !bodyCallAdmittedWithProgramV2 p calleeBody then
                        .fault .unsupported
                      else
                        match fnPtrAbiCheckV2 abi.toAbiKind calleeBody.abi with
                        | .error k => .fault k
                        | .ok () =>
                          let paramTys :=
                            (calleeBody.locals.drop 1).take calleeBody.argumentCount
                          match getElem? calleeBody.locals 0 with
                          | none => .fault .unsupported
                          | some retTy =>
                            match fnPtrSigCheckV2 retTy dstTy typedArgs paramTys with
                            | .error k => .fault k
                            | .ok () =>
                              let argVals := argValues typedArgs
                              if !checkArgsMatchV2 argVals paramTys then
                                .fault .unsupported
                              else if !(if !tyListHasDynV2 paramTys then
                                          refsValidInMemList mem1 paramTys argVals
                                        else
                                          refsValidInMemListWithVTables p.vtables mem1 paramTys argVals) ||
                                  !spansPairwiseDisjoint
                                    (if !tyListHasDynV2 paramTys then
                                      valueAccessSpansList mem1 paramTys argVals
                                     else
                                      valueAccessSpansListWithVTables p.vtables mem1 paramTys argVals) then
                                .fault .undefined
                              else
                                let calleeFrame : FrameState := {
                                  defId := callee
                                  blockIdx := 0
                                  stmtIdx := 0
                                  locals :=
                                    initLocalsLoop calleeBody argVals 0 calleeBody.locals
                                  retDst? := some dst
                                  retTarget? := target
                                }
                                .step {
                                  frames :=
                                    calleeFrame :: { frame with locals := locals1 } :: callers
                                  callerMem
                                  mem := mem1
                                }
                | some _ => .fault .undefined
              | _ => .fault .unsupported
        | .ok (_, some _, _, _) => .fault .unsupported

/-- Evaluate a virtual trait-object method dispatch `TerminatorKind.vtableCall`
in Profile v2 against `p.vtables`. Validates the caller `&dyn`/`&mut dyn`
receiver and remaining arguments, enforces `vt.traitId == traitId`, enforces
shared-receiver mutability discipline (`entry.requiresMut → recvMut = .mut`),
unpacks `.dynPtr recvPtr vtId` to `.ptr recvPtr` at the concrete callee
receiver type, validates the concrete callee arguments, and pushes the
resolved concrete body frame onto the stack.

Corresponds to `rustc_const_eval`'s `InstanceKind::Virtual` dispatch and
vtable trait-identity UB checks (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

- `compiler/rustc_const_eval/src/interpret/traits.rs#L65-L103`
  (`check_vtable_for_type`):
  > "Check that the given vtable trait is valid for a pointer/reference/place
  > with the given expected trait type."
  > (Rewrapped here.)
  > `if a_pred != b_pred { throw_ub!(InvalidVTableTrait { vtable_dyn_type, expected_dyn_type }); }`
- `compiler/rustc_const_eval/src/interpret/call.rs#L695-L750`
  (`InstanceKind::Virtual(def_id, idx)`):
  > `let dyn_ty = self.get_ptr_vtable_ty(vptr, Some(receiver_trait))?;`
  > `let vtable_entries = self.vtable_entries(receiver_trait.principal(), dyn_ty);`
  > `let Some(ty::VtblEntry::Method(fn_inst)) = vtable_entries.get(idx).copied() else {`
  > `    throw_ub_format!("`dyn` call trying to call something that is not a method");`
  > `};`

`slotIdx` matches `idx` directly against `tcx.vtable_entries(trait_ref)`
(including the three leading `COMMON_VTABLE_ENTRIES`: `MetadataDropInPlace`,
`MetadataSize`, `MetadataAlign` in
`compiler/rustc_middle/src/ty/vtable.rs#L45-L51`). -/
noncomputable def evalVtableCallV2 (p : Program) (body : Body) (frame : FrameState)
    (callers : List FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (traitId slotIdx : Nat) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  match target with
  | none => .fault .unsupported
  | some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !moveDefinitelyDisjoint args dst then
      .fault .unsupported
    else if callInPlaceArgsV2 frame.locals args then
      .fault .unsupported
    else if localIsIndirectV2 frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId with
      | none => .fault .unsupported
      | some dstTy =>
        match evalArgOperandsV2 body.locals frame.locals mem args with
        | .error k => .fault k
        | .ok (typedArgs, locals1, mem1) =>
          match getElem? locals1 dst.localId with
          | none => .fault .unsupported
          | some .dead => .fault .undefined
          | some _ =>
            match typedArgs with
            | (.ref recvMut (.dynTrait argTid), recvVal) :: restTypedArgs =>
              if !Nat.beq argTid traitId then
                .fault .unsupported
              else
                match recvVal with
                | .dynPtr recvPtr vtId =>
                  let allArgTys := argTypes typedArgs
                  let allArgVals := argValues typedArgs
                  if !refsValidInMemListWithVTables p.vtables mem1 allArgTys allArgVals ||
                      !spansPairwiseDisjoint
                        (valueAccessSpansListWithVTables p.vtables mem1 allArgTys allArgVals) then
                    .fault .undefined
                  else
                    match getElem? p.vtables vtId with
                    | none => .fault .undefined
                    | some vt =>
                      if !Nat.beq vt.traitId traitId then
                        .fault .undefined
                      else
                        match findVTableMethodSlotV2 slotIdx vt.methods with
                        | none => .fault .undefined
                        | some entry =>
                          if entry.requiresMut && !Mutability.beq recvMut .mut then
                            .fault .undefined
                          else
                            match getElem? p.bodies entry.callee with
                            | none => .fault .unsupported
                            | some calleeBody =>
                              if !bodyCallAdmittedWithProgramV2 p calleeBody then
                                .fault .unsupported
                              else
                                match getElem? calleeBody.locals 0 with
                                | none => .fault .unsupported
                                | some retTy =>
                                  if !MirTy.beq retTy dstTy then
                                    .fault .unsupported
                                  else
                                    let calleeParamTys :=
                                      (calleeBody.locals.drop 1).take calleeBody.argumentCount
                                    let recvExpectedMut : Mutability :=
                                      if entry.requiresMut then .mut else .shared
                                    let calleeRecvTy : MirTy :=
                                      .ref recvExpectedMut vt.concreteTy
                                    let restArgVals := argValues restTypedArgs
                                    let calleeTypedArgs :=
                                      (calleeRecvTy, .ptr recvPtr) :: restTypedArgs
                                    let calleeArgVals := .ptr recvPtr :: restArgVals
                                    if !Nat.beq calleeBody.argumentCount (restArgVals.length + 1) ||
                                        !typedArgsMatchV2 calleeTypedArgs calleeParamTys ||
                                        !checkArgsMatchV2 calleeArgVals calleeParamTys then
                                      .fault .unsupported
                                    else if !(if !tyListHasDynV2 calleeParamTys then
                                                refsValidInMemList mem1 calleeParamTys calleeArgVals
                                               else
                                                refsValidInMemListWithVTables p.vtables mem1 calleeParamTys calleeArgVals) ||
                                        !spansPairwiseDisjoint
                                          (if !tyListHasDynV2 calleeParamTys then
                                            valueAccessSpansList mem1 calleeParamTys calleeArgVals
                                           else
                                            valueAccessSpansListWithVTables p.vtables mem1 calleeParamTys calleeArgVals) then
                                      .fault .undefined
                                    else
                                      let calleeFrame : FrameState := {
                                        defId := entry.callee
                                        blockIdx := 0
                                        stmtIdx := 0
                                        locals :=
                                          initLocalsLoop calleeBody calleeArgVals 0 calleeBody.locals
                                        retDst? := some dst
                                        retTarget? := target
                                      }
                                      .step {
                                        frames :=
                                          calleeFrame :: { frame with locals := locals1 } :: callers
                                        callerMem
                                        mem := mem1
                                      }
                | _ => .fault .undefined
            | _ => .fault .unsupported

/-- The `&A` values that the evaluated `&&A` arguments `args` of a
`CallVia.refPartialEq` call point to, as `core`'s forwarding body reads them
with `*self` and `*other` (`TerminatorKind.callVia`). Each argument must be a
shared reference to a shared reference, and the loaded inner reference must
be initialized (`.undefined` otherwise). -/
noncomputable def derefSharedRefArgsV2 (mem : MemoryState) :
    List (MirTy × Val) → Except FaultKind (List (MirTy × Val))
  | [] => .ok []
  | (.ref .shared (.ref .shared pt), .ptr p) :: rest =>
    match p.allocId with
    | none => .error .undefined
    | some aid =>
      match loadIndirectV2 mem (.ref .shared pt) ⟨aid, p.offsetBytes.toNat⟩
      with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some inner) =>
        match derefSharedRefArgsV2 mem rest with
        | .error k => .error k
        | .ok vs => .ok ((.ref .shared pt, inner) :: vs)
  | _ :: _ => .error .unsupported

/-- Enter the captured callee `calleeBody` (`callee`) with the evaluated
arguments `typedArgs`, as the tail of `evalCallV2` does: the arguments must
match the callee's parameter types statically and by value, every reference
argument must be valid and mutable references must not overlap
(`.undefined` otherwise), and the callee frame starts at block 0, recording
the return place `dst` and continuation `target`. -/
noncomputable def enterCalleeV2 (frame : FrameState)
    (callers : List FrameState) (callerMem : CallerMemory) (callee : DefId)
    (calleeBody : Body) (typedArgs : List (MirTy × Val))
    (locals1 : List LocalSlot) (mem1 : MemoryState) (dst : Place)
    (target : Option BasicBlockId) : StepResult State TerminalOut :=
  let paramTys := (calleeBody.locals.drop 1).take calleeBody.argumentCount
  let argVals := argValues typedArgs
  if !typedArgsMatchV2 typedArgs paramTys ||
      !checkArgsMatchV2 argVals paramTys then
    .fault .unsupported
  else if !refsValidInMemList mem1 paramTys argVals ||
      !spansPairwiseDisjoint (refAccessSpansList paramTys argVals) then
    .fault .undefined
  else
    let calleeFrame : FrameState := {
      defId := callee
      blockIdx := 0
      stmtIdx := 0
      locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals
      retDst? := some dst
      retTarget? := target
    }
    .step {
      frames := calleeFrame :: { frame with locals := locals1 } :: callers
      callerMem
      mem := mem1
    }

/-- `ty` is `Option<Ordering>`, the return type of `PartialOrd::partial_cmp`,
which `rustc` lays out as a payload enum (`adtOptionShapeV2`). -/
noncomputable def isOptionOrderingTyV2 : MirTy → Bool
  | .adtEnum _ vs => adtOptionShapeV2 .ordering vs
  | _ => false

/-- The `bool` that `PartialOrd`'s provided `lt`, `le`, `gt`, or `ge`
(`CallVia.partialOrd greater orEqual`) returns for the `Option<Ordering>`
`partial_cmp` returned, as `self.partial_cmp(other).is_some_and(Ordering::is_*)`
computes it: `None` (variant 0) gives `false`, and `Some(o)` (variant 1)
gives `!greater` for `Less`, `orEqual` for `Equal`, and `greater` for
`Greater`. Any other value is `.unsupported`. -/
noncomputable def partialOrdResultV2 (greater orEqual : Bool) :
    Val → Except FaultKind Val
  | .adtVal 0 (.tuple []) => .ok (.bool false)
  | .adtVal 1 (.tuple [.ordering .less]) => .ok (.bool !greater)
  | .adtVal 1 (.tuple [.ordering .equal]) => .ok (.bool orEqual)
  | .adtVal 1 (.tuple [.ordering .greater]) => .ok (.bool greater)
  | _ => .error .unsupported

/-- Evaluate `TerminatorKind.callVia via callee args dst target unwind` in
Profile v2: a call of a sysroot function whose body only prepares the
arguments of one call to the captured body `p.bodies[callee]` (`CallVia`),
executed as that call.

As in `evalCallV2`, the call must return without a cleanup unwind edge, the
moved arguments and `dst` must be pairwise distinct unprojected locals, no
argument may trigger unmodeled in-place passing (`callInPlaceArgsV2`), `dst`
must not be an indirect local (`localIsIndirectV2`), the callee must pass
`bodyCallAdmittedV2`, the arguments are evaluated left to right, and `dst`
must be live.

- `.refPartialEq negate`: there are two arguments, and the callee returns
  `bool`, as does `dst`. Entering
  `core`'s forwarding function checks its two `&&A` arguments as any call
  does (`refsValidInMemList` and `spansPairwiseDisjoint`, `.undefined`
  otherwise); its body then reads `*self` and `*other`
  (`derefSharedRefArgsV2`) and calls the callee with them
  (`enterCalleeV2`). `evalReturnToCallerV2` negates the result when
  `negate` holds. The forwarding frame itself has no other effect, so it is
  not materialized.
- `.boxClone pointee`: the callee returns `pointee`, a sized owned data type
  (`isOwnedDataTyV2`), and `dst` is a `Box<pointee>`. `Box::clone`'s frame
  entry checks its `&Box<pointee>` argument as any call does; its body
  borrows `&**self` (`readBoxFromRef`), allocates the box
  (`Box::new_uninit_in`: `allocHeapBuffer`, or a dangling pointer for a
  zero-sized `pointee`), and calls the callee with that borrow
  (`enterCalleeV2`). The new box is held in `dst` until the callee returns,
  when `evalReturnToCallerV2` writes the result into it
  (`storeBoxCloneResultV2`). `rustc` would hold it in `Box::clone`'s frame
  instead, and write it to `dst` on return; since `pointee` is owned data,
  the callee cannot reach `dst` through its argument, so it cannot tell the
  difference.
- `.partialOrd _ _`: there are two arguments, the callee returns
  `Option<Ordering>` (`isOptionOrderingTyV2`), and `dst` is a `bool`. The
  provided method passes its `&A` arguments unchanged to `partial_cmp`, so
  the callee is entered with them (`enterCalleeV2`, which checks them as the
  provided method's own frame entry would). `evalReturnToCallerV2` maps the
  result to a `bool` (`partialOrdResultV2`). The provided method's frame has
  no other effect, so it is not materialized. -/
noncomputable def evalCallViaV2 (p : Program) (body : Body) (frame : FrameState)
    (callers : List FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (via : CallVia) (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  match target with
  | none => .fault .unsupported
  | some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !(moveDefinitelyDisjoint args dst) then
      .fault .unsupported
    else if callInPlaceArgsV2 frame.locals args then
      .fault .unsupported
    else if localIsIndirectV2 frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId, getElem? p.bodies callee with
      | some dstTy, some calleeBody =>
        if !bodyCallAdmittedWithProgramV2 p calleeBody then
          .fault .unsupported
        else
          match getElem? calleeBody.locals 0 with
          | none => .fault .unsupported
          | some retTy =>
            match via with
            | .refPartialEq _ =>
              if !MirTy.beq retTy .bool || !MirTy.beq dstTy .bool ||
                  !Nat.beq args.length 2 then
                .fault .unsupported
              else
                match evalArgOperandsV2 body.locals frame.locals mem args with
                | .error k => .fault k
                | .ok (outerArgs, locals1, mem1) =>
                  match getElem? locals1 dst.localId with
                  | none => .fault .unsupported
                  | some .dead => .fault .undefined
                  | some _ =>
                    let outerTys := argTypes outerArgs
                    let outerVals := argValues outerArgs
                    if !refsValidInMemList mem1 outerTys outerVals ||
                        !spansPairwiseDisjoint
                          (refAccessSpansList outerTys outerVals) then
                      .fault .undefined
                    else
                      match derefSharedRefArgsV2 mem1 outerArgs with
                      | .error k => .fault k
                      | .ok typedArgs =>
                        enterCalleeV2 frame callers callerMem callee
                          calleeBody typedArgs locals1 mem1 dst target
            | .boxClone pointee =>
              if !MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
                  isUnsizedTy pointee || !isOwnedDataTyV2 pointee then
                .fault .unsupported
              else
                match layoutOfTyV2 pointee,
                    evalArgOperandsV2 body.locals frame.locals mem args with
                | none, _ => .fault .unsupported
                | _, .error k => .fault k
                | some lay, .ok (outerArgs, locals1, mem1) =>
                  match getElem? locals1 dst.localId with
                  | none => .fault .unsupported
                  | some .dead => .fault .undefined
                  | some _ =>
                    let outerTys := argTypes outerArgs
                    let outerVals := argValues outerArgs
                    if !refsValidInMemList mem1 outerTys outerVals ||
                        !spansPairwiseDisjoint
                          (refAccessSpansList outerTys outerVals) then
                      .fault .undefined
                    else
                      match outerArgs with
                      | [(.ref .shared (.box pt), .ptr selfPtr)] =>
                        if !MirTy.beq pt pointee then
                          .fault .unsupported
                        else
                          match readBoxFromRef mem1 false pointee selfPtr with
                          | .error k => .fault k
                          | .ok b =>
                            match b.len with
                            | some _ => .fault .unsupported
                            | none =>
                              let (mem2, newPtr) :=
                                if Nat.beq lay.size 0 then
                                  (mem1, danglingAligned lay.alignLog2)
                                else
                                  allocHeapBuffer mem1 lay.size lay.alignLog2
                              match writePlaceV2 body.locals locals1 mem2 dst
                                  (.box pointee) (.boxPtr newPtr none) with
                              | .error k => .fault k
                              | .ok (locals2, mem3) =>
                                enterCalleeV2 frame callers callerMem callee
                                  calleeBody
                                  [(.ref .shared pointee, .ptr b.ptr)]
                                  locals2 mem3 dst target
                      | _ => .fault .unsupported
            | .partialOrd _ _ =>
              if !isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool ||
                  !Nat.beq args.length 2 then
                .fault .unsupported
              else
                match evalArgOperandsV2 body.locals frame.locals mem args with
                | .error k => .fault k
                | .ok (typedArgs, locals1, mem1) =>
                  match getElem? locals1 dst.localId with
                  | none => .fault .unsupported
                  | some .dead => .fault .undefined
                  | some _ =>
                    if tyListHasDynV2 (argTypes typedArgs) then .fault .unsupported else
                    match typedArgs with
                    | [(.ref .shared ty1, _), (.ref .shared ty2, _)] =>
                      if !MirTy.beq ty1 ty2 then
                        .fault .unsupported
                      else
                        enterCalleeV2 frame callers callerMem callee calleeBody
                          typedArgs locals1 mem1 dst target
                    | _ => .fault .unsupported
            | .optionClone optTy inner =>
              let calleeParamTys :=
                (calleeBody.locals.drop 1).take calleeBody.argumentCount
              if !dst.projection.isEmpty || !MirTy.beq retTy inner ||
                  !MirTy.beq dstTy optTy || !Nat.beq args.length 1 ||
                  !MirTy.beqList calleeParamTys [.ref .shared inner] then
                .fault .unsupported
              else
                match optTy with
                | .adtEnum _ [.struct_ noneLay [], .struct_ someLay [elemTy]] =>
                  if !MirTy.beq elemTy inner || !noneLay.fieldOffsets.isEmpty then
                    .fault .unsupported
                  else
                    match someLay.fieldOffsets with
                    | [payloadOff] =>
                      match evalArgOperandsV2 body.locals frame.locals mem args with
                      | .error k => .fault k
                      | .ok (outerArgs, locals1, mem1) =>
                        match getElem? locals1 dst.localId with
                        | none => .fault .unsupported
                        | some .dead => .fault .undefined
                        | some _ =>
                          let outerTys := argTypes outerArgs
                          let outerVals := argValues outerArgs
                          if tyListHasDynV2 outerTys then .fault .unsupported
                          else if !refsValidInMemList mem1 outerTys outerVals ||
                              !spansPairwiseDisjoint
                                (refAccessSpansList outerTys outerVals) then
                            .fault .undefined
                          else
                            match outerArgs with
                            | [(.ref .shared argOptTy, .ptr selfPtr)] =>
                              if !MirTy.beq argOptTy optTy then
                                .fault .unsupported
                              else
                                match loadRefPointeeV2 mem1 optTy selfPtr with
                                | .error k => .fault k
                                | .ok (.adtVal 0 (.tuple [])) =>
                                  match target with
                                  | none => .fault .unsupported
                                  | some tgt =>
                                    match writePlaceV2 body.locals locals1 mem1 dst
                                        dstTy (.adtVal 0 (.tuple [])) with
                                    | .error k => .fault k
                                    | .ok (locals2, mem2) =>
                                      attachCallers callers
                                        (jumpToBlock { frame with locals := locals2 }
                                          mem2 callerMem tgt)
                                | .ok (.adtVal 1 (.tuple [_])) =>
                                  let payloadPtr : PtrVal :=
                                    { selfPtr with
                                      offsetBytes := UInt64.ofNat (selfPtr.offsetBytes.toNat + payloadOff) }
                                  enterCalleeV2 frame callers callerMem callee
                                    calleeBody
                                    [(.ref .shared inner, .ptr payloadPtr)]
                                    locals1 mem1 dst target
                                | .ok _ => .fault .undefined
                            | _ => .fault .unsupported
                    | _ => .fault .unsupported
                | _ => .fault .unsupported
            | .optionPartialEq optTy inner negate =>
              let calleeParamTys :=
                (calleeBody.locals.drop 1).take calleeBody.argumentCount
              if !dst.projection.isEmpty || !MirTy.beq retTy .bool ||
                  !MirTy.beq dstTy .bool || !Nat.beq args.length 2 ||
                  !MirTy.beqList calleeParamTys
                    [.ref .shared inner, .ref .shared inner] then
                .fault .unsupported
              else
                match optTy with
                | .adtEnum _ [.struct_ noneLay [], .struct_ someLay [elemTy]] =>
                  if !MirTy.beq elemTy inner || !noneLay.fieldOffsets.isEmpty then
                    .fault .unsupported
                  else
                    match someLay.fieldOffsets with
                    | [payloadOff] =>
                      match evalArgOperandsV2 body.locals frame.locals mem args with
                      | .error k => .fault k
                      | .ok (outerArgs, locals1, mem1) =>
                        match getElem? locals1 dst.localId with
                        | none => .fault .unsupported
                        | some .dead => .fault .undefined
                        | some _ =>
                          let outerTys := argTypes outerArgs
                          let outerVals := argValues outerArgs
                          if tyListHasDynV2 outerTys then .fault .unsupported
                          else if !refsValidInMemList mem1 outerTys outerVals ||
                              !spansPairwiseDisjoint
                                (refAccessSpansList outerTys outerVals) then
                            .fault .undefined
                          else
                            match outerArgs with
                            | [(.ref .shared t1, .ptr p1),
                               (.ref .shared t2, .ptr p2)] =>
                              if !MirTy.beq t1 optTy || !MirTy.beq t2 optTy then
                                .fault .unsupported
                              else
                                match loadRefPointeeV2 mem1 optTy p1,
                                    loadRefPointeeV2 mem1 optTy p2 with
                                | .error k, _ => .fault k
                                | _, .error k => .fault k
                                | .ok (.adtVal 0 (.tuple [])),
                                  .ok (.adtVal 0 (.tuple [])) =>
                                  match target with
                                  | none => .fault .unsupported
                                  | some tgt =>
                                    match writePlaceV2 body.locals locals1 mem1 dst
                                        dstTy (.bool !negate) with
                                    | .error k => .fault k
                                    | .ok (locals2, mem2) =>
                                      attachCallers callers
                                        (jumpToBlock { frame with locals := locals2 }
                                          mem2 callerMem tgt)
                                | .ok (.adtVal 0 (.tuple [])),
                                  .ok (.adtVal 1 (.tuple [_]))
                                | .ok (.adtVal 1 (.tuple [_])),
                                  .ok (.adtVal 0 (.tuple [])) =>
                                  match target with
                                  | none => .fault .unsupported
                                  | some tgt =>
                                    match writePlaceV2 body.locals locals1 mem1 dst
                                        dstTy (.bool negate) with
                                    | .error k => .fault k
                                    | .ok (locals2, mem2) =>
                                      attachCallers callers
                                        (jumpToBlock { frame with locals := locals2 }
                                          mem2 callerMem tgt)
                                | .ok (.adtVal 1 (.tuple [_])),
                                  .ok (.adtVal 1 (.tuple [_])) =>
                                  let p1' : PtrVal :=
                                    { p1 with
                                      offsetBytes := UInt64.ofNat (p1.offsetBytes.toNat + payloadOff) }
                                  let p2' : PtrVal :=
                                    { p2 with
                                      offsetBytes := UInt64.ofNat (p2.offsetBytes.toNat + payloadOff) }
                                  enterCalleeV2 frame callers callerMem callee
                                    calleeBody
                                    [(.ref .shared inner, .ptr p1'),
                                     (.ref .shared inner, .ptr p2')]
                                    locals1 mem1 dst target
                                | .ok _, .ok _ => .fault .undefined
                            | _ => .fault .unsupported
                    | _ => .fault .unsupported
                | _ => .fault .unsupported
      | _, _ => .fault .unsupported

/-- Extract the caller call terminator's unwind action and any pending
`CallVia.boxClone` buffer to release on unwind. -/
noncomputable def callerUnwindInfoV2 (term : TerminatorKind) :
    Option (UnwindAction × Option (Place × MirTy)) :=
  match term with
  | .call _ _ _ _ uw | .callNe _ _ _ _ uw | .vtableCall _ _ _ _ _ uw
  | .callIndirect _ _ _ _ _ uw =>
    some (uw, none)
  | .callVia (.boxClone pt) _ _ dst _ uw =>
    some (uw, some (dst, pt))
  | .callVia _ _ _ _ _ uw =>
    some (uw, none)
  | _ => none

/-- Release the uninitialized `Box<pointee>` heap buffer allocated by
`evalCallViaV2 (.boxClone pointee)` when `T::clone` unwinds (matching
`Box<MaybeUninit<T>>`'s drop guard in `CopySpec::clone_one`), restoring `dst`
to uninitialized. -/
noncomputable def cleanupBoxCloneOnUnwindV2 (caller : FrameState)
    (mem : MemoryState) (dst : Place) (pointee : MirTy) :
    Except FaultKind (List LocalSlot × MemoryState) :=
  if !dst.projection.isEmpty then .error .unsupported
  else
    match layoutOfTyV2 pointee, getElem? caller.locals dst.localId with
    | some lay, some (.immediate (some (.boxPtr p none))) =>
      let memRes : Except FaultKind MemoryState :=
        if Nat.beq lay.size 0 then .ok mem
        else
          match p.allocId with
          | none => .error .undefined
          | some _ => retireHeapBuffer mem p
      match memRes, setElem? caller.locals dst.localId (liveUninitSlot (.box pointee)) with
      | .error k, _ => .error k
      | .ok _, none => .error .unsupported
      | .ok mem1, some locals1 => .ok (locals1, mem1)
    | _, _ => .error .unsupported

/-- Propagate an active stack unwind across caller frames `callers`, matching
`return_from_current_stack_frame(/* unwinding */ true)` and `unwind_to_block`
in `compiler/rustc_const_eval/src/interpret/{call,eval_context}.rs`:
- empty stack (`[]`): completes with `.done (.unwound _)` carrying post-mutation
  caller memory and live heap allocations;
- `.cleanup tgt`: transfers control in `caller` to cleanup block `tgt`
  (requiring `tgt` to be in bounds with `cleanup = true`);
- `.terminate`: aborts cleanly (`.done (.aborted _)`, unless
  `hasLocalPanicHandler = true`);
- `.unreachable`: faults `.undefined`;
- `.continue_`: deallocates `caller`'s stack locals and continues propagating
  up `rest`. -/
noncomputable def propagateUnwindV2 (p : Program) (mem : MemoryState)
    (callerMem : CallerMemory) :
    List FrameState → StepResult State TerminalOut
  | [] =>
    .done (.unwound (extractReturnMemoryV2 callerMem mem []))
  | caller :: rest =>
    match activeFrameBody p caller with
    | none => .fault .unsupported
    | some callerBody =>
      match getElem? callerBody.basicBlocks caller.blockIdx with
      | none => .fault .unsupported
      | some callerBb =>
        if !Nat.beq caller.stmtIdx callerBb.statements.length then
          .fault .unsupported
        else
          match callerUnwindInfoV2 callerBb.terminator with
          | none => .fault .unsupported
          | some (uw, boxCleanup?) =>
            let afterBox : Except FaultKind (FrameState × MemoryState) :=
              match boxCleanup? with
              | none => .ok (caller, mem)
              | some (dst, pt) =>
                match cleanupBoxCloneOnUnwindV2 caller mem dst pt with
                | .error k => .error k
                | .ok (locals1, mem1) =>
                  .ok ({ caller with locals := locals1 }, mem1)
            match afterBox with
            | .error k => .fault k
            | .ok (caller1, mem1) =>
              match uw with
              | .cleanup tgt =>
                match getElem? callerBody.basicBlocks tgt with
                | some tgtBb =>
                  if tgtBb.cleanup then
                    .step {
                      frames :=
                        { caller1 with blockIdx := tgt, stmtIdx := 0 } :: rest
                      callerMem
                      mem := mem1
                    }
                  else
                    .fault .unsupported
                | none => .fault .unsupported
              | .terminate =>
                if p.hasLocalPanicHandler then .fault .unsupported
                else .done (.aborted (extractCallerMemory callerMem mem1))
              | .unreachable => .fault .undefined
              | .continue_ =>
                match deallocateFrameLocalsV2 mem1 caller1.locals with
                | .error k => .fault k
                | .ok mem2 => propagateUnwindV2 p mem2 callerMem rest

/-- Multi-frame panic/unwind dispatch in Profile v2, agreeing with
`evalSingleFrameUnwindPanicV2` when `callers = []` and propagating `.continue_`
into `callers` when non-empty. -/
noncomputable def evalUnwindPanicV2 (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (unwind : UnwindAction) :
    StepResult State TerminalOut :=
  if p.hasLocalPanicHandler then
    .fault .unsupported
  else
    match p.panicStrategy, unwind with
    | .abort, .continue_ | .abort, .unreachable | .abort, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .abort, .cleanup _ => .fault .unsupported
    | .unwind, .cleanup tgt =>
      match getElem? body.basicBlocks tgt with
      | some tgtBb =>
        if tgtBb.cleanup then
          .step {
            frames := { frame with blockIdx := tgt, stmtIdx := 0 } :: callers
            callerMem
            mem
          }
        else
          .fault .unsupported
      | none => .fault .unsupported
    | .unwind, .terminate =>
      .done (.aborted (extractCallerMemory callerMem mem))
    | .unwind, .unreachable =>
      .fault .undefined
    | .unwind, .continue_ =>
      match deallocateFrameLocalsV2 mem frame.locals with
      | .error k => .fault k
      | .ok mem1 => propagateUnwindV2 p mem1 callerMem callers

/-- Execute `TerminatorKind.unwindResume` in Profile v2: requires `bb.cleanup`,
`p.panicStrategy = .unwind`, and `p.hasLocalPanicHandler = false`, deallocates
the active frame's stack locals, and propagates unwind into `callers`. -/
noncomputable def evalUnwindResumeV2 (p : Program) (bb : BasicBlock)
    (frame : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) : StepResult State TerminalOut :=
  if !bb.cleanup || p.hasLocalPanicHandler then
    .fault .unsupported
  else
    match p.panicStrategy with
    | .abort => .fault .unsupported
    | .unwind =>
      match deallocateFrameLocalsV2 mem frame.locals with
      | .error k => .fault k
      | .ok mem1 => propagateUnwindV2 p mem1 callerMem callers

/-- Evaluate an `.assert` or `.coreCall` terminator in a non-root frame
(`callers ≠ []`) under `p.panicStrategy = .unwind`, routing panics through
`evalUnwindPanicV2` so `.continue_` unwinds into `callers`. -/
noncomputable def evalUnwindableTermWithCallersV2 (p : Program) (body : Body)
    (bb : BasicBlock) (frame : FrameState) (callers : List FrameState)
    (mem : MemoryState) (callerMem : CallerMemory) :
    StepResult State TerminalOut :=
  match p.panicStrategy with
  | .abort =>
    attachCallers callers
      (evalTerminatorV2 body bb frame mem callerMem p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks)
  | .unwind =>
    match bb.terminator with
    | .assert cond expected msg target unwind =>
      match evalPrimitiveOperandV2 body.locals frame.locals mem cond with
      | .error k => .fault k
      | .ok (condVal, locals1, mem1) =>
        match condVal with
        | .bool b =>
          if b == expected then
            attachCallers callers
              (jumpToBlock { frame with locals := locals1 } mem1 callerMem target)
          else if assertMsgMayPanicV2 msg p.overflowChecks then
            evalUnwindPanicV2 p body { frame with locals := locals1 } callers
              mem1 callerMem unwind
          else
            .fault .unsupported
        | _ => .fault .unsupported
    | .coreCall op args dst (some target) unwind =>
      if !dst.projection.isEmpty ||
          !coreCallOperandsAdmittedV2 frame.locals op args dst then
        .fault .unsupported
      else
        match getElem? body.locals dst.localId with
        | none => .fault .unsupported
        | some dstTy =>
          match evalArgOperandsV2 body.locals frame.locals mem args with
          | .error k => .fault k
          | .ok (typedArgs, locals1, mem1) =>
            match getElem? locals1 dst.localId with
            | none => .fault .unsupported
            | some .dead => .fault .undefined
            | some _ =>
              match (match op with
                | .memSizeOfVal _ | .memAlignOfVal _
                | .optionUnwrap _ | .tryBranchOption _ =>
                  execCoreCallOpWithVTablesOutcome body.vtables mem1 op
                    typedArgs dstTy
                | _ =>
                  execCoreCallOpWithMemOutcome mem1 op typedArgs dstTy) with
              | .fault k => .fault k
              | .panicked =>
                evalUnwindPanicV2 p body { frame with locals := locals1 } callers
                  mem1 callerMem unwind
              | .ok resVal mem2 =>
                match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
                | .error k => .fault k
                | .ok (locals2, mem3) =>
                  attachCallers callers
                    (jumpToBlock { frame with locals := locals2 } mem3 callerMem
                      target)
    | .coreCall .panicAbort args dst none unwind =>
      if !dst.projection.isEmpty then
        .fault .unsupported
      else
        match getElem? body.locals dst.localId,
            getElem? frame.locals dst.localId with
        | some .never, some (.immediate _)
        | some .never, some (.indirect _) =>
          match evalArgOperandsV2 body.locals frame.locals mem args with
          | .error k => .fault k
          | .ok (typedArgs, locals1, mem1) =>
            match validatePanicAbortArgs mem1 typedArgs with
            | .error k => .fault k
            | .ok () =>
              evalUnwindPanicV2 p body { frame with locals := locals1 } callers
                mem1 callerMem unwind
        | _, _ => .fault .unsupported
    | _ =>
      attachCallers callers
        (evalTerminatorV2 body bb frame mem callerMem p.panicStrategy
          p.hasLocalPanicHandler p.overflowChecks)

/-- Finish a `CallVia.boxClone pointee` call that the callee has returned
from with `retVal`: write `retVal` into the box that `evalCallViaV2` holds in
the caller's `dst` (`ptr::write(dst, src.clone())` in `CopySpec::clone_one`),
leaving `dst` unchanged, and continue the caller at `t`. `retVal` must be a
valid `pointee`, and nothing is written for a zero-sized `pointee`. -/
noncomputable def storeBoxCloneResultV2 (callerBb : BasicBlock)
    (caller : FrameState) (rest : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (dst : Place) (t : BasicBlockId)
    (pointee : MirTy) (retVal : Val) : StepResult State TerminalOut :=
  if !Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty || !checkValV2 retVal pointee then
    .fault .unsupported
  else
    let boxRes : Except FaultKind (Option Val) :=
      match getElem? caller.locals dst.localId with
      | some (.immediate v) => .ok v
      | some (.indirect mplace) => loadIndirectV2 mem (.box pointee) mplace
      | _ => .error .unsupported
    match boxRes, layoutOfTyV2 pointee with
    | .error k, _ => .fault k
    | .ok (some (.boxPtr p none)), some lay =>
      let memRes : Except FaultKind MemoryState :=
        if Nat.beq lay.size 0 then
          .ok mem
        else
          match p.allocId,
              encodeValV2 profileV2TargetEndian pointee retVal with
          | none, _ => .error .undefined
          | _, .error k => .error k
          | some aid, .ok bytes =>
            writeBytes mem ⟨aid, p.offsetBytes.toNat⟩ lay.alignLog2 bytes
      match memRes with
      | .error k => .fault k
      | .ok mem2 =>
        .step {
          frames := { caller with blockIdx := t, stmtIdx := 0 } :: rest
          callerMem
          mem := mem2
        }
    | .ok _, _ => .fault .unsupported

/-- Return from callee frame `frame` to `caller` in Profile v2, matching
`return_from_current_stack_frame` in
`compiler/rustc_const_eval/src/interpret/call.rs` and `cleanup_stack_frame`
in `compiler/rustc_const_eval/src/interpret/stack.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "// Remove the frame from the stack.
> let frame = self.pop_stack_frame_raw()?;
> // Copy the return value and remember the return continuation.
> if !unwinding {
>     self.copy_op_allow_transmute(&return_op, frame.return_place())?;"
> (`call.rs`)
>
> "// Cleanup: deallocate locals.
> ...
>     for local in &frame.locals {
>         self.deallocate_local(local.value)?;
>     }"
> (`stack.rs`)

The callee's `_0` must be initialized. The callee's stack allocations are
deallocated, after which every reference in the returned value must still be
valid with non-overlapping mutable references (so a reference into the
popped frame faults with `.undefined`). The value is written to the return
place `frame.retDst?` that `evalCallV2` recorded, and the caller continues at
`frame.retTarget?`. The caller frame is still at its call terminator, which
decides how the value is stored: a `.callNe` negates it, a
`.callVia (.refPartialEq negate)` negates it when `negate` is set, a
`.callVia (.partialOrd greater orEqual)` maps the `Option<Ordering>` to a
`bool` (`partialOrdResultV2`), and a `.callVia (.boxClone _)` writes it into
the heap buffer of the pending box held in the return place
(`storeBoxCloneResultV2`). -/
noncomputable def evalReturnToCallerV2 (p : Program) (body : Body)
    (bb : BasicBlock) (frame caller : FrameState) (rest : List FrameState)
    (mem : MemoryState) (callerMem : CallerMemory) :
    StepResult State TerminalOut :=
  if bb.cleanup then
    .fault .unsupported
  else
    match getElem? body.locals 0 with
    | none => .fault .unsupported
    | some retTy =>
      let retRes : Except FaultKind Val :=
        match getElem? frame.locals 0 with
        | some (.immediate (some v)) => .ok v
        | some (.immediate none) | some .dead | some (.partialTuple _)
        | some (.movedEnumDiscr _) =>
          .error .undefined
        | some (.indirect mplace) =>
          match loadIndirectV2 mem retTy mplace with
          | .ok (some v) => .ok v
          | .ok none => .error .undefined
          | .error k => .error k
        | none => .error .unsupported
      match retRes with
      | .error k => .fault k
      | .ok retVal =>
        match deallocateFrameLocalsV2 mem frame.locals with
        | .error k => .fault k
        | .ok mem1 =>
          if !(if !tyHasDynV2 retTy then
                refsValidInMem mem1 retTy retVal
               else
                refsValidInMemWithVTables body.vtables mem1 retTy retVal) ||
              !spansPairwiseDisjoint
                (if !tyHasDynV2 retTy then
                  valueAccessSpans mem1 retTy retVal
                 else
                  valueAccessSpansWithVTables body.vtables mem1 retTy retVal) then
            .fault .undefined
          else
            match frame.retDst?, frame.retTarget? with
            | some dst, some t =>
              match activeFrameBody p caller with
              | none => .fault .unsupported
              | some callerBody =>
                match getElem? callerBody.basicBlocks caller.blockIdx with
                | none => .fault .unsupported
                | some callerBb =>
                  match callerBb.terminator with
                  | .callVia (.boxClone pt) _ _ _ _ _ =>
                    storeBoxCloneResultV2 callerBb caller rest mem1 callerMem
                      dst t pt retVal
                  | _ =>
                  let resRes : Except FaultKind Val :=
                    match callerBb.terminator, retVal with
                    | .call _ _ _ _ _, _ => .ok retVal
                    | .vtableCall _ _ _ _ _ _, _ => .ok retVal
                    | .callIndirect _ _ _ _ _ _, _ => .ok retVal
                    | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                    | .callVia (.refPartialEq negate) _ _ _ _ _, .bool b =>
                      .ok (.bool (if negate then !b else b))
                    | .callVia (.partialOrd greater orEqual) _ _ _ _ _, v =>
                      partialOrdResultV2 greater orEqual v
                    | .callVia (.optionClone _ _) _ _ _ _ _, v =>
                      .ok (.adtVal 1 (.tuple [v]))
                    | .callVia (.optionPartialEq _ _ negate) _ _ _ _ _, .bool b =>
                      .ok (.bool (if negate then !b else b))
                    | _, _ => .error .unsupported
                  match resRes, getElem? callerBody.locals dst.localId with
                  | .error k, _ => .fault k
                  | .ok _, none => .fault .unsupported
                  | .ok resVal, some dstTy =>
                    if !Nat.beq caller.stmtIdx callerBb.statements.length ||
                        !dst.projection.isEmpty then
                      .fault .unsupported
                    else
                      match writePlaceV2 callerBody.locals caller.locals mem1
                          dst dstTy resVal with
                      | .error k => .fault k
                      | .ok (locals2, mem2) =>
                        .step {
                          frames := {
                            caller with
                            blockIdx := t
                            stmtIdx := 0
                            locals := locals2
                          } :: rest
                          callerMem
                          mem := mem2
                        }
            | _, _ => .fault .unsupported

/-- Single small-step transition in Profile v2.

The active frame is the head of `s.frames`, and its body is
`activeFrameBody` (Profile v2 never creates `sysrootOp?` frames). A `.call` or
`.callNe` terminator pushes a callee frame (`evalCallV2`), as does a
`.callVia` terminator (`evalCallViaV2`) or virtual dispatch
(`.vtableCall`, `evalVtableCallV2`). A `.return_`
terminator in the outermost frame finishes the execution (`evalTerminatorV2`),
while in a callee frame it pops the frame and resumes the caller
(`evalReturnToCallerV2`). Every other statement and terminator steps the
active frame alone, with the caller frames unchanged (`attachCallers`). -/
noncomputable def evalStepV2 (p : Program) (s : State) :
    StepResult State TerminalOut :=
  match s.frames with
  | frame :: callers =>
    match activeFrameBody p frame with
    | none => .fault .unsupported
    | some body =>
      match getElem? body.basicBlocks frame.blockIdx with
      | none => .fault .unsupported
      | some bb =>
        match getElem? bb.statements frame.stmtIdx with
        | some stmt =>
          attachCallers callers
            (evalStatementV2 body frame s.mem s.callerMem stmt)
        | none =>
          if Nat.beq frame.stmtIdx bb.statements.length then
            match bb.terminator with
            | .call callee args dst target unwind =>
              evalCallV2 p body frame callers s.mem s.callerMem callee args
                dst target unwind
            | .callNe eqCallee args dst target unwind =>
              evalCallV2 p body frame callers s.mem s.callerMem eqCallee args
                dst target unwind
            | .callVia via callee args dst target unwind =>
              evalCallViaV2 p body frame callers s.mem s.callerMem via callee
                args dst target unwind
            | .vtableCall traitId slotIdx args dst target unwind =>
              evalVtableCallV2 p body frame callers s.mem s.callerMem
                traitId slotIdx args dst target unwind
            | .callIndirect abi func args dst target unwind =>
              evalCallIndirectV2 p body frame callers s.mem s.callerMem
                abi func args dst target unwind
            | .return_ =>
              match callers with
              | [] =>
                evalTerminatorV2 body bb frame s.mem s.callerMem
                  p.panicStrategy p.hasLocalPanicHandler p.overflowChecks
              | caller :: rest =>
                evalReturnToCallerV2 p body bb frame caller rest s.mem
                  s.callerMem
            | .unwindResume =>
              match callers with
              | [] =>
                evalTerminatorV2 body bb frame s.mem s.callerMem
                  p.panicStrategy p.hasLocalPanicHandler p.overflowChecks
              | _ :: _ =>
                evalUnwindResumeV2 p bb frame callers s.mem s.callerMem
            | .assert _ _ _ _ _ | .coreCall _ _ _ _ _ =>
              match callers with
              | [] =>
                evalTerminatorV2 body bb frame s.mem s.callerMem
                  p.panicStrategy p.hasLocalPanicHandler p.overflowChecks
              | _ :: _ =>
                match bb.terminator, p.panicStrategy with
                | .assert _ _ _ _ .continue_, .unwind
                | .coreCall _ _ _ _ .continue_, .unwind =>
                  evalUnwindableTermWithCallersV2 p body bb frame callers s.mem
                    s.callerMem
                | _, _ =>
                  attachCallers callers
                    (evalTerminatorV2 body bb frame s.mem s.callerMem
                      p.panicStrategy p.hasLocalPanicHandler p.overflowChecks)
            | _ =>
              attachCallers callers
                (evalTerminatorV2 body bb frame s.mem s.callerMem
                  p.panicStrategy p.hasLocalPanicHandler p.overflowChecks)
          else
            .fault .unsupported
  | [] => .fault .unsupported

/-- Extract the payload of a returning demonic `core::fmt` terminator
(`fmtWriteStr`, `fmtDebugCall`, `fmtBuilderNew`, or `fmtBuilderStep`). -/
noncomputable def fmtWriteStrTerm? :
    TerminatorKind →
      Option (CoreCallOp × List Operand × Place × BasicBlockId × UnwindAction)
  | .coreCall .fmtWriteStr args dst (some target) unwind =>
    some (.fmtWriteStr, args, dst, target, unwind)
  | .coreCall .fmtDebugCall args dst (some target) unwind =>
    some (.fmtDebugCall, args, dst, target, unwind)
  | .coreCall .fmtBuilderNew args dst (some target) unwind =>
    some (.fmtBuilderNew, args, dst, target, unwind)
  | .coreCall .fmtBuilderStep args dst (some target) unwind =>
    some (.fmtBuilderStep, args, dst, target, unwind)
  | _ => none

/-- Whether state `s` is positioned at a returning `CoreCallOp.fmtWriteStr`
terminator, where Profile v2 branches demonically across `c ∈ {0, 1, 2}`
(`ValidChoiceV2`). -/
noncomputable def isFmtWriteStrStepV2 (p : Program) (s : State) : Bool :=
  match s.frames with
  | frame :: _ =>
    match activeFrameBody p frame with
    | none => false
    | some body =>
      match getElem? body.basicBlocks frame.blockIdx with
      | none => false
      | some bb =>
        if Nat.beq frame.stmtIdx bb.statements.length then
          (fmtWriteStrTerm? bb.terminator).isSome
        else
          false
  | [] => false

/-- Admissible demonic choice predicate for Profile v2 small-step transitions
(`StepV2` / `WellFormedV2`): deterministic (`c = 0`) at every state except a
returning `CoreCallOp.fmtWriteStr` terminator, where `c ∈ {0, 1, 2}` models
`Ok(())`, `Err(core::fmt::Error)`, and an underlying `<dyn fmt::Write>` panic
respectively. Always inhabited by `c = 0`. -/
noncomputable def ValidChoiceV2 (p : Program) (s : State) (c : Choice) : Prop :=
  if isFmtWriteStrStepV2 p s = true then
    c = 0 ∨ c = 1 ∨ c = 2
  else
    c = 0

/-- Execute a returning `CoreCallOp.fmtWriteStr` terminator at demonic choice
`c : Choice`, validating `&mut Formatter`, `&str` (including UTF-8), and the
`Result<(), core::fmt::Error>` destination before branching on `c`. -/
noncomputable def evalFmtWriteStrStepV2 (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (op : CoreCallOp) (args : List Operand)
    (dst : Place) (target : BasicBlockId) (unwind : UnwindAction) (c : Choice) :
    StepResult State TerminalOut :=
  if !dst.projection.isEmpty ||
      !coreCallOperandsAdmittedV2 frame.locals op args dst then
    .fault .unsupported
  else
    match getElem? body.locals dst.localId with
    | none => .fault .unsupported
    | some dstTy =>
      match evalArgOperandsV2 body.locals frame.locals mem args with
      | .error k => .fault k
      | .ok (typedArgs, locals1, mem1) =>
        match getElem? locals1 dst.localId with
        | none => .fault .unsupported
        | some .dead => .fault .undefined
        | some _ =>
          let outcome := match op with
            | .fmtWriteStr => execFmtWriteStrOutcome mem1 typedArgs dstTy c
            | .fmtDebugCall => execFmtDebugCallOutcome p.vtables mem1 typedArgs dstTy c
            | .fmtBuilderNew => execFmtBuilderNewOutcome p.vtables mem1 typedArgs dstTy c
            | .fmtBuilderStep => execFmtBuilderStepOutcome p.vtables mem1 typedArgs dstTy c
            | _ => .fault .unsupported
          match outcome with
          | .fault k => .fault k
          | .panicked =>
            evalUnwindPanicV2 p body { frame with locals := locals1 } callers
              mem1 callerMem unwind
          | .ok resVal mem2 =>
            match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
            | .error k => .fault k
            | .ok (locals2, mem3) =>
              attachCallers callers
                (jumpToBlock { frame with locals := locals2 } mem3 callerMem target)

/-- Choice-indexed Profile v2 small-step evaluator: dispatches returning
demonic `core::fmt` terminators through `evalFmtWriteStrStepV2` at choice
`c` (when deterministic `evalStepV2` fails closed with `.fault .unsupported`)
and agrees with deterministic `evalStepV2` on every other state. -/
noncomputable def evalStepV2Choice (p : Program) (c : Choice) (s : State) :
    StepResult State TerminalOut :=
  match evalStepV2 p s with
  | .fault .unsupported =>
    match s.frames with
    | frame :: callers =>
      match activeFrameBody p frame with
      | some body =>
        match getElem? body.basicBlocks frame.blockIdx with
        | some bb =>
          if Nat.beq frame.stmtIdx bb.statements.length then
            match fmtWriteStrTerm? bb.terminator with
            | some (op, args, dst, target, unwind) =>
              evalFmtWriteStrStepV2 p body frame callers s.mem s.callerMem
                op args dst target unwind c
            | none => .fault .unsupported
          else
            .fault .unsupported
        | none => .fault .unsupported
      | none => .fault .unsupported
    | [] => .fault .unsupported
  | other => other


/-! ### Cluster: CallsTermV2 — Tree Borrows Call & Terminator Hooks -/

/-- Release protector frame `frameId`, deallocate callee stack locals, and
purge freed stack allocations from `memTags`. -/
noncomputable def tbExitFrameAndClean (st : StateTb) (frameId : Nat)
    (slots : List LocalSlot) : Except FaultKind StateTb :=
  match miriExitCallFrame st.mem st.tbState frameId with
  | .err _ _ => .error .undefined
  | .ok tb' =>
    match deallocateFrameLocalsV2 st.mem slots with
    | .error k => .error k
    | .ok mem1 =>
      let tags1 :=
        (frameLocalAllocIds slots).foldl (fun acc aid => tbClearAllocTags aid acc)
          st.memTags
      .ok { st with tbState := tb', mem := mem1, memTags := tags1 }

/-- Static admission of a non-external callee for Tree Borrows calls
(lifts `!bodyMixesRefsAndRawPtrsV2` while enforcing
`!bodyMixesHeapHandleAndRawPtrTb`). Both safe and `unsafe` intra-crate callees
are admitted: `evalCallTb` enforces Tree Borrows retagging and protectors
across the call, and `Trusted.Framework.MirProfileV3Tb` enforces
`Trusted.MirSemantics.CallSiteSafetyTbWith` to discharge the callee's safety
precondition at every reachable call site. -/
noncomputable def bodyCallAdmittedTb (callee : Body) : Bool :=
  !callee.isExternal && abiAdmittedV2 callee.abi && !callee.basicBlocks.isEmpty &&
    Nat.blt callee.argumentCount callee.locals.length &&
    storageAnnotationsInBounds callee && discriminantTypesValidV2 callee &&
    castTypesValid callee && assertConditionTypesValid callee &&
    callee.locals.all isSupportedTbLocalTy &&
    !bodyMixesHeapHandleAndRawPtrTb callee &&
    bodyFakeAddressOfValidV2 callee && !bodyHasNestedRefSignatureV2 callee &&
    callee.locals.all (recTyWfV2 Option.none)

/-- Evaluate intra-crate call under Tree Borrows (pushing protector frame
and retagging arguments with `.fnEntry`). -/
noncomputable def evalCallTb (progMeta : TbProgramMeta) (p : Program)
    (callerBody : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult StateTb TerminalOut :=
  match target with
  | Option.none => .fault .unsupported
  | Option.some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !dst.projection.isEmpty || !moveDefinitelyDisjoint args dst ||
        callInPlaceArgsV2 f.frame.locals args ||
        localIsIndirectV2 f.frame.locals dst.localId then .fault .unsupported
    else
      match getElem? callerBody.locals dst.localId, getElem? p.bodies callee with
      | Option.some dstTy, Option.some calleeBody =>
        if !bodyCallAdmittedTb calleeBody ||
            (bodyHasRawPtrLocalTb calleeBody &&
              (f :: rest).any (fun fr =>
                match getElem? p.bodies fr.frame.defId with
                | Option.some b => b.locals.any tyHasHeapHandleTb
                | Option.none => true)) then
          .fault .unsupported
        else if !((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
              vtableDescListBeq calleeBody.vtables p.vtables) ||
            (bodyHasRawPtrLocalTb calleeBody && vtablesHaveHeapHandleTb p.vtables) ||
            (calleeBody.locals.any tyHasHeapHandleTb &&
              (f :: rest).any (fun fr =>
                match getElem? p.bodies fr.frame.defId with
                | Option.some b => bodyHasRawPtrLocalTb b
                | Option.none => true)) then
          .fault .unsupported
        else
          let paramTys := (calleeBody.locals.drop 1).take calleeBody.argumentCount
          match getElem? calleeBody.locals 0 with
          | Option.none => .fault .unsupported
          | Option.some retTy =>
            if !MirTy.beq retTy dstTy then .fault .unsupported
            else
              match evalArgOperandsTb callerBody.locals f.frame.locals
                  f.localTags st args with
              | .error k => .fault k
              | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
                match getElem? locals1 dst.localId with
                | Option.none => .fault .unsupported
                | Option.some .dead => .fault .undefined
                | Option.some _ =>
                  let argVals := argValues typedArgs
                  let calleeMeta := lookupBodyTbMeta callee progMeta.bodyMeta
                  if !typedArgsMatchV2 typedArgs paramTys ||
                      !checkArgsMatchV2 argVals paramTys then .fault .unsupported
                  else if !entryRefsValidTb calleeMeta st1.mem 1 paramTys argVals p.vtables ||
                      ((calleeMeta.implicitWrites ||
                          paramTys.any (fun t =>
                            tyHasHeapHandleV2 t || tyHasNestedHeapHandleV2 t) ||
                          (tyListHasDynV2 paramTys && vtablesHaveHeapHandleTb p.vtables)) &&
                        !spansPairwiseDisjoint
                          (tbEntryValueSpans calleeMeta st1.mem 1 paramTys argVals p.vtables)) then
                    .fault .undefined
                  else
                    let calleeFid := st1.nextFrameId
                    match miriBeginFrame st1.tbState calleeFid with
                    | .err _ _ => .fault .undefined
                    | .ok tbBegin =>
                      let st2 := { st1 with nextFrameId := calleeFid + 1, tbState := tbBegin }
                      match tbRetagParamsLoop calleeMeta st2 (Option.some calleeFid)
                          1 paramTys argVals argTags p.vtables with
                      | .error k => .fault k
                      | .ok (st3, retaggedArgTags) =>
                        let calleeTb : FrameTb := {
                          frameId := calleeFid
                          frame := {
                            defId := callee, blockIdx := 0, stmtIdx := 0
                            locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals
                            retDst? := Option.some dst, retTarget? := target
                          }
                          localTags := tbInitCallLocalTags calleeBody.argumentCount
                            retaggedArgTags 0 calleeBody.locals
                        }
                        .step { st3 with
                          frames := calleeTb ::
                            { f with
                              frame := { f.frame with locals := locals1 }
                              localTags := lTags1 } :: rest }
      | _, _ => .fault .unsupported

/-- Evaluate virtual trait-object method dispatch `TerminatorKind.vtableCall`
under Tree Borrows (`MirProfileV3Tb`), validating `&dyn`/`&mut dyn` receiver,
`VTableDesc` trait/slot/mutability, unpacking `.dynPtr recvPtr vtId` to
`.ptr recvPtr` at `vt.concreteTy`, pushing a fresh `FnEntry` protector frame
`calleeFid`, and retagging all concrete callee parameters (including `self`)
under `calleeFid`. -/
noncomputable def evalVtableCallTb (progMeta : TbProgramMeta) (p : Program)
    (callerBody : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (traitId slotIdx : Nat) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult StateTb TerminalOut :=
  match target with
  | Option.none => .fault .unsupported
  | Option.some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !dst.projection.isEmpty || !moveDefinitelyDisjoint args dst ||
        callInPlaceArgsV2 f.frame.locals args ||
        localIsIndirectV2 f.frame.locals dst.localId then .fault .unsupported
    else
      match getElem? callerBody.locals dst.localId with
      | Option.none => .fault .unsupported
      | Option.some dstTy =>
        match evalArgOperandsTb callerBody.locals f.frame.locals f.localTags st args with
        | .error k => .fault k
        | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
          match getElem? locals1 dst.localId with
          | Option.none => .fault .unsupported
          | Option.some .dead => .fault .undefined
          | Option.some _ =>
            match typedArgs, argTags with
            | (.ref recvMut (.dynTrait argTid), recvVal) :: restTypedArgs,
              recvTag :: restArgTags =>
              if !Nat.beq argTid traitId then .fault .unsupported
              else match recvVal with
                | .dynPtr recvPtr vtId =>
                  let allArgTys := argTypes typedArgs
                  let allArgVals := argValues typedArgs
                  if !entryRefsValidTb { localFacts := [] } st1.mem 1 allArgTys allArgVals p.vtables then
                    .fault .undefined
                  else match getElem? p.vtables vtId with
                    | Option.none => .fault .undefined
                    | Option.some vt =>
                      if !Nat.beq vt.traitId traitId then .fault .undefined
                      else match findVTableMethodSlotV2 slotIdx vt.methods with
                        | Option.none => .fault .undefined
                        | Option.some entry =>
                          if entry.requiresMut && !Mutability.beq recvMut .mut then .fault .undefined
                          else match getElem? p.bodies entry.callee with
                            | Option.none => .fault .unsupported
                            | Option.some calleeBody =>
                              if !bodyCallAdmittedTb calleeBody ||
                                  !((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
                                    vtableDescListBeq calleeBody.vtables p.vtables) ||
                                  (bodyHasRawPtrLocalTb calleeBody &&
                                    (vtablesHaveHeapHandleTb p.vtables ||
                                      (f :: rest).any (fun fr =>
                                        match getElem? p.bodies fr.frame.defId with
                                        | Option.some b => b.locals.any tyHasHeapHandleTb
                                        | Option.none => true))) ||
                                  (calleeBody.locals.any tyHasHeapHandleTb &&
                                    (f :: rest).any (fun fr =>
                                      match getElem? p.bodies fr.frame.defId with
                                      | Option.some b => bodyHasRawPtrLocalTb b
                                      | Option.none => true)) then
                                .fault .unsupported
                              else match getElem? calleeBody.locals 0 with
                                | Option.none => .fault .unsupported
                                | Option.some retTy =>
                                  if !MirTy.beq retTy dstTy then .fault .unsupported
                                  else
                                    let calleeParamTys :=
                                      (calleeBody.locals.drop 1).take calleeBody.argumentCount
                                    let recvExpectedMut : Mutability :=
                                      if entry.requiresMut then .mut else .shared
                                    let calleeRecvTy : MirTy := .ref recvExpectedMut vt.concreteTy
                                    let restArgVals := argValues restTypedArgs
                                    let calleeTypedArgs := (calleeRecvTy, .ptr recvPtr) :: restTypedArgs
                                    let calleeArgVals := .ptr recvPtr :: restArgVals
                                    let calleeArgTags := recvTag :: restArgTags
                                    let calleeMeta := lookupBodyTbMeta entry.callee progMeta.bodyMeta
                                    if !Nat.beq calleeBody.argumentCount (restArgVals.length + 1) ||
                                        !typedArgsMatchV2 calleeTypedArgs calleeParamTys ||
                                        !checkArgsMatchV2 calleeArgVals calleeParamTys then
                                      .fault .unsupported
                                    else if !entryRefsValidTb calleeMeta st1.mem 1 calleeParamTys calleeArgVals p.vtables ||
                                        ((calleeMeta.implicitWrites ||
                                            calleeParamTys.any (fun t =>
                                              tyHasHeapHandleV2 t || tyHasNestedHeapHandleV2 t) ||
                                            (tyListHasDynV2 calleeParamTys && vtablesHaveHeapHandleTb p.vtables)) &&
                                          !spansPairwiseDisjoint
                                            (tbEntryValueSpans calleeMeta st1.mem 1 calleeParamTys calleeArgVals p.vtables)) then
                                      .fault .undefined
                                    else
                                      let calleeFid := st1.nextFrameId
                                      match miriBeginFrame st1.tbState calleeFid with
                                      | .err _ _ => .fault .undefined
                                      | .ok tbBegin =>
                                        let st2 := { st1 with nextFrameId := calleeFid + 1, tbState := tbBegin }
                                        match tbRetagParamsLoop calleeMeta st2 (Option.some calleeFid)
                                            1 calleeParamTys calleeArgVals calleeArgTags p.vtables with
                                        | .error k => .fault k
                                        | .ok (st3, retaggedArgTags) =>
                                          let calleeTb : FrameTb := {
                                            frameId := calleeFid
                                            frame := {
                                              defId := entry.callee, blockIdx := 0, stmtIdx := 0
                                              locals := initLocalsLoop calleeBody calleeArgVals 0 calleeBody.locals
                                              retDst? := Option.some dst, retTarget? := target
                                            }
                                            localTags := tbInitCallLocalTags calleeBody.argumentCount
                                              retaggedArgTags 0 calleeBody.locals
                                          }
                                          .step { st3 with
                                            frames := calleeTb ::
                                              { f with
                                                frame := { f.frame with locals := locals1 }
                                                localTags := lTags1 } :: rest }
                | _ => .fault .undefined
            | _, _ => .fault .unsupported

/-- Evaluate an indirect function-pointer call `TerminatorKind.callIndirect`
under Tree Borrows (`MirProfileV3Tb`), evaluating `func` then `args`, faulting
`.undefined` on forged integer or data pointers and ABI/layout mismatches,
pushing a fresh `FnEntry` protector frame `calleeFid`, and retagging all
callee parameters under `calleeFid`. -/
noncomputable def evalCallIndirectTb (progMeta : TbProgramMeta) (p : Program)
    (callerBody : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (abi : CallAbi) (func : Operand) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    StepResult StateTb TerminalOut :=
  match target with
  | Option.none => .fault .unsupported
  | Option.some _ =>
    match callUnwindAllowedV2 p.panicStrategy unwind with
    | false => .fault .unsupported
    | true =>
    if !abiAdmittedV2 abi.toAbiKind ||
        !dst.projection.isEmpty ||
        !moveDefinitelyDisjoint (func :: args) dst ||
        callInPlaceArgsV2 f.frame.locals (func :: args) ||
        localIsIndirectV2 f.frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? callerBody.locals dst.localId with
      | Option.none => .fault .unsupported
      | Option.some dstTy =>
        match evalOperandToSlotTb callerBody.locals f.frame.locals f.localTags st func with
        | .error k => .fault k
        | .ok (_, Option.none, _, _, _, _) => .fault .undefined
        | .ok (.fnPtr _, Option.some funcVal, _, locals0, lTags0, st0) =>
          match evalArgOperandsTb callerBody.locals locals0 lTags0 st0 args with
          | .error k => .fault k
          | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
            match getElem? locals1 dst.localId with
            | Option.none => .fault .unsupported
            | Option.some .dead => .fault .undefined
            | Option.some _ =>
              match funcVal with
              | .scalar _ => .fault .undefined
              | .ptr fp =>
                match fp.allocId with
                | Option.none => .fault .undefined
                | Option.some 0 =>
                  match fp.offsetBytes.toNat with
                  | 0 => .fault .undefined
                  | callee + 1 =>
                    match getElem? p.bodies callee with
                    | Option.none => .fault .unsupported
                    | Option.some calleeBody =>
                      if !bodyCallAdmittedTb calleeBody ||
                          (bodyHasRawPtrLocalTb calleeBody &&
                            (f :: rest).any (fun fr =>
                              match getElem? p.bodies fr.frame.defId with
                              | Option.some b => b.locals.any tyHasHeapHandleTb
                              | Option.none => true)) ||
                          !((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
                            vtableDescListBeq calleeBody.vtables p.vtables) ||
                          (bodyHasRawPtrLocalTb calleeBody && vtablesHaveHeapHandleTb p.vtables) ||
                          (calleeBody.locals.any tyHasHeapHandleTb &&
                            (f :: rest).any (fun fr =>
                              match getElem? p.bodies fr.frame.defId with
                              | Option.some b => bodyHasRawPtrLocalTb b
                              | Option.none => true)) then
                        .fault .unsupported
                      else
                        match fnPtrAbiCheckV2 abi.toAbiKind calleeBody.abi with
                        | .error k => .fault k
                        | .ok () =>
                          let paramTys :=
                            (calleeBody.locals.drop 1).take calleeBody.argumentCount
                          match getElem? calleeBody.locals 0 with
                          | Option.none => .fault .unsupported
                          | Option.some retTy =>
                            match fnPtrSigCheckV2 retTy dstTy typedArgs paramTys with
                            | .error k => .fault k
                            | .ok () =>
                              let argVals := argValues typedArgs
                              let calleeMeta := lookupBodyTbMeta callee progMeta.bodyMeta
                              if !checkArgsMatchV2 argVals paramTys then
                                .fault .unsupported
                              else if !entryRefsValidTb calleeMeta st1.mem 1 paramTys argVals p.vtables ||
                                  ((calleeMeta.implicitWrites ||
                                      paramTys.any (fun t =>
                                        tyHasHeapHandleV2 t || tyHasNestedHeapHandleV2 t) ||
                                      (tyListHasDynV2 paramTys && vtablesHaveHeapHandleTb p.vtables)) &&
                                    !spansPairwiseDisjoint
                                      (tbEntryValueSpans calleeMeta st1.mem 1 paramTys argVals p.vtables)) then
                                .fault .undefined
                              else
                                let calleeFid := st1.nextFrameId
                                match miriBeginFrame st1.tbState calleeFid with
                                | .err _ _ => .fault .undefined
                                | .ok tbBegin =>
                                  let st2 := { st1 with nextFrameId := calleeFid + 1, tbState := tbBegin }
                                  match tbRetagParamsLoop calleeMeta st2 (Option.some calleeFid)
                                      1 paramTys argVals argTags p.vtables with
                                  | .error k => .fault k
                                  | .ok (st3, retaggedArgTags) =>
                                    let calleeTb : FrameTb := {
                                      frameId := calleeFid
                                      frame := {
                                        defId := callee, blockIdx := 0, stmtIdx := 0
                                        locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals
                                        retDst? := Option.some dst, retTarget? := target
                                      }
                                      localTags := tbInitCallLocalTags calleeBody.argumentCount
                                        retaggedArgTags 0 calleeBody.locals
                                    }
                                    .step { st3 with
                                      frames := calleeTb ::
                                        { f with
                                          frame := { f.frame with locals := locals1 }
                                          localTags := lTags1 } :: rest }
                | Option.some _ => .fault .undefined
              | _ => .fault .unsupported
        | .ok (_, Option.some _, _, _, _, _) => .fault .unsupported

/-- Read local 0 (`_0`) for function return under Tree Borrows. -/
noncomputable def tbReadRetLocal (st : StateTb) (retTy : MirTy) (f : FrameTb) :
    Except FaultKind (Val × TbTagVal × StateTb) :=
  match getElem? f.frame.locals 0 with
  | Option.some (.immediate (Option.some v)) =>
    .ok (v, (getElem? f.localTags 0).getD .none, st)
  | Option.some (.immediate Option.none) | Option.some .dead
  | Option.some (.partialTuple _) | Option.some (.movedEnumDiscr _) => .error .undefined
  | Option.some (.indirect mplace) =>
    match loadIndirectTb st retTy mplace (tbLookupRootTag mplace.allocId st.allocRootTags) with
    | .ok (st1, Option.some v, tv) => .ok (v, tv, st1)
    | .ok (_, Option.none, _) => .error .undefined
    | .error k => .error k
  | Option.none => .error .unsupported

/-- Return from callee frame to caller under Tree Borrows (forward protector
release on `f.frameId`, stack local cleanup, return tag write). -/
noncomputable def evalReturnToCallerTb (progMeta : TbProgramMeta) (p : Program)
    (body : Body) (bb : BasicBlock) (f caller : FrameTb)
    (rest : List FrameTb) (st : StateTb) : StepResult StateTb TerminalOut :=
  if bb.cleanup then .fault .unsupported
  else match getElem? body.locals 0 with
  | Option.none => .fault .unsupported
  | Option.some retTy =>
    match tbReadRetLocal st retTy f with
    | .error k => .fault k
    | .ok (retVal, retTag, st1) =>
      match tbExitFrameAndClean st1 f.frameId f.frame.locals with
      | .error k => .fault k
      | .ok st2 =>
        let retMeta := lookupBodyTbMeta f.frame.defId progMeta.bodyMeta
        if !entryRefsValidTb retMeta st2.mem 0 [retTy] [retVal] p.vtables ||
            !spansPairwiseDisjoint (tbEntryValueSpans retMeta st2.mem 0 [retTy] [retVal] p.vtables) then
          .fault .undefined
        else
          match tbReborrowVal st2 Option.none .default_ false retTy retVal retTag
              (lookupLocalFacts 0 retMeta.localFacts) (lookupPointeeSize 0 retMeta.pointeeSizes)
              p.vtables retMeta.structFieldFacts with
          | .error k => .fault k
          | .ok (st2', retTag') =>
            match f.frame.retDst?, f.frame.retTarget?, activeFrameBody p caller.frame with
            | Option.some dst, Option.some t, Option.some callerBody =>
              match getElem? callerBody.basicBlocks caller.frame.blockIdx,
                  getElem? callerBody.locals dst.localId with
              | Option.some callerBb, Option.some dstTy =>
                if !Nat.beq caller.frame.stmtIdx callerBb.statements.length ||
                    !dst.projection.isEmpty then .fault .unsupported
                else
                  let resRes : Except FaultKind Val :=
                    match callerBb.terminator, retVal with
                    | .call _ _ _ _ _, _ => .ok retVal
                    | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                    | .vtableCall _ _ _ _ _ _, _ => .ok retVal
                    | .callIndirect _ _ _ _ _ _, _ => .ok retVal
                    | _, _ => .error .unsupported
                  match resRes with
                  | .error k => .fault k
                  | .ok resVal =>
                    match writePlaceTb callerBody.locals caller.frame.locals caller.localTags
                        st2' dst dstTy resVal retTag' with
                    | .error k => .fault k
                    | .ok (locals3, lTags3, st3) =>
                      .step { st3 with
                        frames := { caller with
                          frame := { caller.frame with blockIdx := t, stmtIdx := 0, locals := locals3 }
                          localTags := lTags3 } :: rest }
              | _, _ => .fault .unsupported
            | _, _, _ => .fault .unsupported

/-- Resolve receiver `MiriTypeFacts` for a `CoreCallOp` (failing closed when a
reference receiver is projected and `tmeta.localFacts` is non-empty). -/
noncomputable def tbCoreRecvFacts (tmeta : TbTypeMeta) (args : List Operand)
    (typedArgs : List (MirTy × Val)) : Except FaultKind MiriTypeFacts :=
  match args with
  | .copy ⟨lid, []⟩ :: _ | .move ⟨lid, []⟩ :: _ => .ok (lookupLocalFacts lid tmeta.localFacts)
  | _ =>
    match typedArgs with
    | (.ref _ _, _) :: _ =>
      if tmeta.localFacts.isEmpty then .ok { isFreeze := true } else .error .unsupported
    | _ => .ok { isFreeze := true }

/-- Propagate an active stack unwind across caller frames under Tree Borrows
(`MirProfileV3Tb`), releasing each skipped caller's `FnEntry` protectors and
deallocating its stack locals before entering the first enclosing cleanup block
or terminating the root activation with `.done (.unwound _)`. -/
noncomputable def propagateUnwindTb (p : Program) (st : StateTb) :
    List FrameTb → StepResult StateTb TerminalOut
  | [] =>
    .done (.unwound (extractReturnMemoryV2 st.callerMem st.mem []))
  | caller :: rest =>
    match activeFrameBody p caller.frame with
    | Option.none => .fault .unsupported
    | Option.some callerBody =>
      match getElem? callerBody.basicBlocks caller.frame.blockIdx with
      | Option.none => .fault .unsupported
      | Option.some callerBb =>
        if !Nat.beq caller.frame.stmtIdx callerBb.statements.length then
          .fault .unsupported
        else
          match callerBb.terminator with
          | .call _ _ _ _ uw | .callNe _ _ _ _ uw | .vtableCall _ _ _ _ _ uw
          | .callIndirect _ _ _ _ _ uw =>
            match uw with
            | .cleanup tgt =>
              match getElem? callerBody.basicBlocks tgt with
              | Option.some tgtBb =>
                if tgtBb.cleanup then
                  .step { st with
                    frames := { caller with
                      frame := { caller.frame with blockIdx := tgt, stmtIdx := 0 } } :: rest }
                else .fault .unsupported
              | Option.none => .fault .unsupported
            | .terminate =>
              if p.hasLocalPanicHandler then .fault .unsupported
              else .done (.aborted (extractCallerMemory st.callerMem st.mem))
            | .unreachable => .fault .undefined
            | .continue_ =>
              match tbExitFrameAndClean st caller.frameId caller.frame.locals with
              | .error k => .fault k
              | .ok st1 => propagateUnwindTb p st1 rest
          | _ => .fault .unsupported

/-- Panic/unwind dispatch under Tree Borrows (`MirProfileV3Tb`). When entering
a `.cleanup tgt` block in the current frame `f`, `f` remains on the stack so
its `FnEntry` protectors stay active throughout cleanup; on `.continue_`,
`tbExitFrameAndClean` releases `f`'s protectors and deallocates its stack
locals before unwinding into `rest`. -/
noncomputable def evalUnwindPanicTb (p : Program) (body : Body) (f : FrameTb)
    (rest : List FrameTb) (st : StateTb) (unwind : UnwindAction) :
    StepResult StateTb TerminalOut :=
  if p.hasLocalPanicHandler then
    .fault .unsupported
  else
    match p.panicStrategy, unwind with
    | .abort, .continue_ | .abort, .unreachable | .abort, .terminate =>
      .done (.aborted (extractCallerMemory st.callerMem st.mem))
    | .abort, .cleanup _ => .fault .unsupported
    | .unwind, .cleanup tgt =>
      match getElem? body.basicBlocks tgt with
      | Option.some tgtBb =>
        if tgtBb.cleanup then
          jumpToBlockTb f rest st tgt
        else .fault .unsupported
      | Option.none => .fault .unsupported
    | .unwind, .terminate =>
      .done (.aborted (extractCallerMemory st.callerMem st.mem))
    | .unwind, .unreachable => .fault .undefined
    | .unwind, .continue_ =>
      match tbExitFrameAndClean st f.frameId f.frame.locals with
      | .error k => .fault k
      | .ok st1 => propagateUnwindTb p st1 rest

/-- Execute `TerminatorKind.unwindResume` under Tree Borrows (`MirProfileV3Tb`):
requires `bb.cleanup`, `p.panicStrategy = .unwind`, and
`p.hasLocalPanicHandler = false`, releases `f`'s protectors and stack locals
via `tbExitFrameAndClean`, and propagates unwind into `rest`. -/
noncomputable def evalUnwindResumeTb (p : Program) (bb : BasicBlock)
    (f : FrameTb) (rest : List FrameTb) (st : StateTb) :
    StepResult StateTb TerminalOut :=
  if !bb.cleanup || p.hasLocalPanicHandler then
    .fault .unsupported
  else
    match p.panicStrategy with
    | .abort => .fault .unsupported
    | .unwind =>
      match tbExitFrameAndClean st f.frameId f.frame.locals with
      | .error k => .fault k
      | .ok st1 => propagateUnwindTb p st1 rest

/-- Evaluate non-call terminator under Tree Borrows: handles root `.return_`
(releasing `FnEntry` protectors), `.unwindResume`, `.assert`, and `.coreCall`
(TB tag propagation + unwind/cleanup propagation), delegating remaining
terminators to `evalTerminatorV2` after TB operand checks. -/
noncomputable def evalTerminatorTb (p : Program) (tmeta : TbTypeMeta)
    (body : Body) (bb : BasicBlock) (f : FrameTb) (rest : List FrameTb)
    (st : StateTb) (panicStrategy : PanicStrategy)
    (hasLocalPanicHandler overflowChecks : Bool) :
    StepResult StateTb TerminalOut :=
  let liftV2Step (st' : StateTb) (lTags' : List TbTagVal) (clearDst : Option LocalId) :
      StepResult StateTb TerminalOut :=
    match evalTerminatorV2 body bb f.frame st.mem st.callerMem panicStrategy
        hasLocalPanicHandler overflowChecks with
    | .fault k => .fault k
    | .done out => .done out
    | .step s' =>
      match s'.frames with
      | [frame'] =>
        let lTags2 :=
          match clearDst with
          | Option.some did => (setElem? lTags' did .none).getD lTags'
          | Option.none => lTags'
        .step { st' with
          mem := s'.mem, frames := { f with frame := frame', localTags := lTags2 } :: rest }
      | _ => .fault .unsupported
  match bb.terminator with
  | .return_ =>
    if bb.cleanup then .fault .unsupported
    else
      match getElem? body.locals 0 with
      | Option.none => .fault .unsupported
      | Option.some retTy =>
        match tbReadRetLocal st retTy f with
        | .error k => .fault k
        | .ok (retVal, retTag, st1) =>
          match miriExitCallFrame st1.mem st1.tbState f.frameId with
          | .err _ _ => .fault .undefined
          | .ok tb' =>
            let st2 : StateTb := { st1 with tbState := tb' }
            if hasEscapingRodataPtr st2.callerMem st2.mem retTy retVal then
              .fault .unsupported
            else if !refsStayInCallerMem st2.callerMem retTy retVal ||
                !entryRefsValidTb tmeta st2.mem 0 [retTy] [retVal] body.vtables ||
                !spansPairwiseDisjoint
                  (tbEntryValueSpans tmeta st2.mem 0 [retTy] [retVal] body.vtables) then
              .fault .undefined
            else
              match tbReborrowVal st2 Option.none .default_ false retTy retVal
                  retTag (lookupLocalFacts 0 tmeta.localFacts)
                  (lookupPointeeSize 0 tmeta.pointeeSizes) body.vtables tmeta.structFieldFacts with
              | .error k => .fault k
              | .ok _ =>
                .done (.returned
                  ⟨retVal, extractReturnMemoryV2 st2.callerMem st2.mem f.frame.locals⟩)
  | .unwindResume => evalUnwindResumeTb p bb f rest st
  | .assert d expected msg target unwind =>
    match evalPrimitiveOperandTb body.locals f.frame.locals f.localTags st d with
    | .error k => .fault k
    | .ok (condVal, locals1, lTags1, st1) =>
      match condVal with
      | .bool b =>
        let f1 : FrameTb := {
          f with frame := { f.frame with locals := locals1 }, localTags := lTags1
        }
        if b == expected then
          jumpToBlockTb f1 rest st1 target
        else if assertMsgMayPanicV2 msg overflowChecks then
          evalUnwindPanicTb p body f1 rest st1 unwind
        else
          .fault .unsupported
      | _ => .fault .unsupported
  | .coreCall op args dst (Option.some target) unwind =>
    if !dst.projection.isEmpty ||
        !coreCallOperandsAdmittedV2 f.frame.locals op args dst then
      .fault .unsupported
    else if !moveDefinitelyDisjoint args dst ||
        callInPlaceArgsV2 f.frame.locals args ||
        localIsIndirectV2 f.frame.locals dst.localId then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId with
      | Option.none => .fault .unsupported
      | Option.some dstTy =>
        match evalArgOperandsTb body.locals f.frame.locals f.localTags st args with
        | .error k => .fault k
        | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
          match getElem? locals1 dst.localId with
          | Option.none => .fault .unsupported
          | Option.some .dead => .fault .undefined
          | Option.some _ =>
            match tbCoreRecvFacts tmeta args typedArgs with
            | .error k => .fault k
            | .ok recvFacts =>
            let (out, resTag, st2) :=
              execCoreCallTb tmeta dst.localId recvFacts st1 op typedArgs
                argTags dstTy body.vtables
            match out with
            | .fault k => .fault k
            | .panicked =>
              evalUnwindPanicTb p body
                { f with frame := { f.frame with locals := locals1 }, localTags := lTags1 }
                rest st2 unwind
            | .ok resVal mem2 =>
              match writePlaceTb body.locals locals1 lTags1 { st2 with mem := mem2 }
                  dst dstTy resVal resTag with
              | .error k => .fault k
              | .ok (locals2, lTags2, st3) =>
                jumpToBlockTb
                  { f with
                    frame := { f.frame with locals := locals2 }
                    localTags := lTags2 }
                  rest st3 target
  | .coreCall .panicAbort args dst Option.none unwind =>
    if !dst.projection.isEmpty || callInPlaceArgsV2 f.frame.locals args then
      .fault .unsupported
    else
      match getElem? body.locals dst.localId, getElem? f.frame.locals dst.localId with
      | Option.some .never, Option.some (.immediate _)
      | Option.some .never, Option.some (.indirect _) =>
        match evalArgOperandsTb body.locals f.frame.locals f.localTags st args with
        | .error k => .fault k
        | .ok (typedArgs, argTags, locals1, lTags1, st1) =>
          match tbCoreRecvFacts tmeta args typedArgs with
          | .error k => .fault k
          | .ok recvFacts =>
            let tbCheck : Except FaultKind StateTb :=
              match typedArgs, argTags with
              | [(.ref .shared .str, .slicePtr p len)], t0 :: _ =>
                match tbBeginTransientSliceCall tmeta recvFacts st1
                    (.ref .shared .str) (.slicePtr p len) t0 with
                | .error k => .error k
                | .ok (fid, st2, selfTag) =>
                  match tbAccessMem st2 p.allocId (tbExtractPtrTag? selfTag)
                      p.offsetBytes.toNat len.toNat .read with
                  | .error k => .error k
                  | .ok st3 =>
                    match miriExitCallFrame st3.mem st3.tbState fid with
                    | .err _ _ => .error .undefined
                    | .ok tbEnd => .ok { st3 with tbState := tbEnd }
              | _, _ => .ok st1
            match tbCheck with
            | .error k => .fault k
            | .ok st2 =>
              match validatePanicAbortArgs st2.mem typedArgs with
              | .error k => .fault k
              | .ok () =>
                evalUnwindPanicTb p body
                  { f with frame := { f.frame with locals := locals1 }, localTags := lTags1 }
                  rest st2 unwind
      | _, _ => .fault .unsupported
  | .goto _ | .unreachable => liftV2Step st f.localTags Option.none
  | .switchInt d _ =>
    match evalPrimitiveOperandTb body.locals f.frame.locals f.localTags st d with
    | .error k => .fault k
    | .ok (_, _, lTags1, st1) => liftV2Step st1 lTags1 Option.none
  | .sysrootCall op args dst (Option.some target) unwind =>
    if !dst.projection.isEmpty || localIsIndirectV2 f.frame.locals dst.localId ||
        !moveDefinitelyDisjoint args dst || callInPlaceArgsV2 f.frame.locals args then
      .fault .unsupported
    else if !sysrootCallTargetAdmittedV2 body (sysrootNumBody op) args dst
        (Option.some target) unwind panicStrategy then
      .fault .unsupported
    else
      match evalArgOperandsTb body.locals f.frame.locals f.localTags st args with
      | .error k => .fault k
      | .ok (_, _, _, lTags1, st1) => liftV2Step st1 lTags1 (Option.some dst.localId)
  | .drop _ _ _ | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
  | .callIndirect _ _ _ _ _ _ | .osSync _ _ _ _ _
  | .coreCall _ _ _ Option.none _
  | .sysrootCall _ _ _ Option.none _ | .call _ _ _ _ _ | .callNe _ _ _ _ _
  | .unsupported => .fault .unsupported

end Trusted.MirSemantics

end
