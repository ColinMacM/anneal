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
public import Trusted.MirSemantics.Step.CallsTermV2

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Small-Step Execution Cluster: `EvalStep` (`Trusted.MirSemantics.Step.EvalStep`)

Top-level call helpers, `evalStep`, and `forceAllocation`.
-/

/-- Evaluate a single call argument against its declared callee parameter type
`paramTy`, returning the passed value and updated `(locals, mem)`. Matches
`evalFnCallArgumentAt` (`deinitMovedPlace = true`) and `passArgument`
(`copyRuntimePlace`'s validity check) in `Miri.Interpreter.Call`, which model
`eval_fn_call_argument` in `compiler/rustc_const_eval/src/interpret/step.rs`
and `pass_argument` in `compiler/rustc_const_eval/src/interpret/call.rs`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> /// Evaluate the arguments of a function call
> ...
> mir::Operand::Move(place) => {
>     let place = self.eval_place(*place)?;
>     if move_definitely_disjoint {

> /// Initialize a single callee argument, checking the types for compatibility.

`rustc` passes a moved argument in place (`FnArg::InPlace`) when it already
lives in memory. Profile version 1 has no in-memory argument passing, so an
`.indirect` moved slot (or an `.indirect` copied slot when the call also moves
an argument) fails closed with `.unsupported`. -/
noncomputable def evalCallArg (callerLocalsTys : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (hasMove : Bool)
    (opnd : Operand) (paramTy : MirTy) :
    Except FaultKind (Val × List LocalSlot × MemoryState) :=
  let indirectBlocked : Bool :=
    match opnd with
    | .copy place =>
      hasMove &&
        match getElem? locals place.localId with
        | some (.indirect _) => true
        | _ => false
    | .move place =>
      match getElem? locals place.localId with
      | some (.indirect _) => true
      | _ => false
    | _ => false
  if indirectBlocked then
    .error .unsupported
  else
    match evalOperandToSlot callerLocalsTys locals mem
        (fun srcTy => MirTy.beq srcTy paramTy) opnd with
    | .error k => .error k
    | .ok (srcTy, optVal, locals', mem') =>
      if !MirTy.beq srcTy paramTy then
        .error .unsupported
      else
        match optVal with
        | some v => .ok (v, locals', mem')
        | none => .error .undefined

/-- Evaluate a call's argument operands left-to-right against `paramTys`,
accumulating argument values and threading moved-place deinitialization through
the caller's `locals` and `mem`. -/
noncomputable def evalCallArgs (callerLocalsTys : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (hasMove : Bool) :
    List Operand → List MirTy →
      Except FaultKind (List Val × List LocalSlot × MemoryState)
  | [], [] => .ok ([], locals, mem)
  | opnd :: restArgs, paramTy :: restParams =>
    match evalCallArg callerLocalsTys locals mem hasMove opnd paramTy with
    | .error k => .error k
    | .ok (v, locals₁, mem₁) =>
      match evalCallArgs callerLocalsTys locals₁ mem₁ hasMove restArgs
          restParams with
      | .error k => .error k
      | .ok (vs, locals₂, mem₂) => .ok (v :: vs, locals₂, mem₂)
  | _, _ => .error .unsupported

/-- Execute a direct `.call` or `.sysrootCall` terminator: validate call-site
preconditions (`callTargetAdmitted` and static callee validity), evaluate
arguments left-to-right (deinitializing moved non-ZST caller slots), check that
the caller's destination slot is live (`.dead` -> `.undefined`), initialize the
callee's frame (`initLocalsLoop`), and push it onto `callers`. This follows
`eval_callee_and_args` (`compiler/rustc_const_eval/src/interpret/step.rs`)
and `init_stack_frame` (`compiler/rustc_const_eval/src/interpret/call.rs`) in
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:

> // The first order of business is to figure out the callee signature.

The callee frame records the return place `dst` and continuation `target`
(`retDst?`/`retTarget?`), which `evalNonRootReturn` consumes. -/
noncomputable def evalCallTerminator (callerBody : Body) (bb : BasicBlock)
    (caller : FrameState) (callers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (calleeDefId : DefId)
    (sysrootOp? : Option SysrootNumOp) (calleeBody : Body)
    (args : List Operand) (dst : Place) (target : Option BasicBlockId)
    (unwind : UnwindAction) : StepResult State TerminalOut :=
  if !callTargetAdmitted callerBody bb calleeBody args dst target unwind ||
      calleeBody.isExternal ||
      calleeBody.basicBlocks.isEmpty ||
      !storageAnnotationsInBounds calleeBody ||
      !discriminantTypesValid calleeBody ||
      !castTypesValid calleeBody ||
      !assignTypesValid calleeBody ||
      !calleeBody.locals.all isSupportedScalarOrUnitTy then
    .fault .unsupported
  else
    let hasMove : Bool :=
      args.any (fun a => match a with | .move _ => true | _ => false)
    let paramTys := (calleeBody.locals.drop 1).take calleeBody.argumentCount
    match evalCallArgs callerBody.locals caller.locals mem hasMove args
        paramTys with
    | .error k => .fault k
    | .ok (argVals, callerLocals', mem') =>
      match getElem? callerLocals' dst.localId with
      | none => .fault .unsupported
      | some .dead => .fault .undefined
      | some (.indirect _) => .fault .unsupported
      -- Profile v1 never creates partially moved tuples or moved-enum slots.
      | some (.partialTuple _) | some (.movedEnumDiscr _) => .fault .unsupported
      | some (.immediate _) =>
        let calleeLocals :=
          initLocalsLoop calleeBody argVals 0 calleeBody.locals
        let calleeFrame : FrameState := {
          defId := calleeDefId
          blockIdx := 0
          stmtIdx := 0
          locals := calleeLocals
          sysrootOp? := sysrootOp?
          retDst? := some dst
          retTarget? := target
        }
        let caller' : FrameState := { caller with locals := callerLocals' }
        .step {
          frames := calleeFrame :: caller' :: callers
          callerMem := callerMem
          mem := mem'
        }

/-- Whether any slot in `locals` is an `.indirect` stack allocation. -/
noncomputable def localsHaveIndirect (locals : List LocalSlot) : Bool :=
  locals.any (fun slot => match slot with | .indirect _ => true | _ => false)

/-- Execute a non-root `TerminatorKind.return_`: read callee `_0` (`.dead` or
uninitialized -> `.undefined`), write it into `caller`'s return destination
`dst`, pop the callee frame, and transfer control in `caller` to
`blockIdx := tgt, stmtIdx := 0` (or fault with `.undefined` when
`retTarget? = none`, matching
`Miri.Interpreter.ControlFlow.returnToBlock none`). This follows
`return_from_current_stack_frame` and `return_to_block` in
`compiler/rustc_const_eval/src/interpret/{call,eval_context}.rs`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> // Remove the frame from the stack.
> let frame = self.pop_stack_frame_raw()?;
> // Copy the return value and remember the return continuation.
> if !unwinding {
>     self.copy_op_allow_transmute(&return_op, frame.return_place())?;

> if let Some(target) = target {
>     self.go_to_block(target);
>     interp_ok(())
> } else {
>     throw_ub!(Unreachable)
> }

Popping a frame also deallocates its in-memory locals (`cleanup_stack_frame`
in `compiler/rustc_const_eval/src/interpret/stack.rs`):

> // Cleanup: deallocate locals.
> ...
> if cleanup {
>     for local in &frame.locals {
>         self.deallocate_local(local.value)?;
>     }

$M_{\text{anneal}}$ does not model that deallocation, so a callee frame with
any `.indirect` local (`localsHaveIndirect`) fails closed with `.unsupported`
instead of leaking a live stack allocation. Profile version 1 never creates
such a callee local. -/
noncomputable def evalNonRootReturn (p : Program) (calleeBody : Body)
    (bb : BasicBlock) (callee : FrameState) (caller : FrameState)
    (restCallers : List FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) : StepResult State TerminalOut :=
  if bb.cleanup || localsHaveIndirect callee.locals then
    .fault .unsupported
  else
    let retRead : Except FaultKind Val :=
      match getElem? callee.locals 0 with
      | some (.immediate (some retVal)) => .ok retVal
      | some (.immediate none) | some .dead => .error .undefined
      -- Profile v1 never creates partially moved tuples.
      | some (.partialTuple _) | some (.movedEnumDiscr _) => .error .unsupported
      | some (.indirect mplace) =>
        match getElem? calleeBody.locals 0 with
        | none => .error .unsupported
        | some retTy =>
          match loadIndirect mem retTy mplace with
          | .ok (some retVal) => .ok retVal
          | .ok none => .error .undefined
          | .error k => .error k
      | none => .error .unsupported
    match retRead with
    | .error k => .fault k
    | .ok retVal =>
      match callee.retDst? with
      | none => .fault .unsupported
      | some dst =>
        if !dst.projection.isEmpty then
          .fault .unsupported
        else
          match activeFrameBody p caller with
          | none => .fault .unsupported
          | some callerBody =>
            match getElem? callerBody.locals dst.localId with
            | none => .fault .unsupported
            | some dstTy =>
              match writePlace caller.locals mem dst.localId dstTy retVal with
              | .error k => .fault k
              | .ok (callerLocals', mem') =>
                match callee.retTarget? with
                | none => .fault .undefined
                | some tgt =>
                  .step {
                    frames := {
                      caller with
                      blockIdx := tgt
                      stmtIdx := 0
                      locals := callerLocals'
                    } :: restCallers
                    callerMem := callerMem
                    mem := mem'
                  }

/-- Total single-step evaluator of $M_{\text{anneal}}$ over running `State`s,
matching `InterpCx::step` in `compiler/rustc_const_eval/src/interpret/step.rs`
(`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub fn step(&mut self) -> InterpResult<'tcx, bool> {
>     if self.stack().is_empty() {
>         return interp_ok(false);
>     }
>     ...
>     let basic_block = &self.body().basic_blocks[loc.block];
>     if let Some(stmt) = basic_block.statements.get(loc.statement_index) {
>         ...
>         self.eval_statement(stmt)?;
>         ...
>         self.frame_mut().loc.as_mut().left().unwrap().statement_index += 1;
>         return interp_ok(true);
>     }
>     ...
>     let terminator = basic_block.terminator();
>     self.eval_terminator(terminator)?;
>     ...
>     interp_ok(true)
> }"

Out-of-bounds `frame.blockIdx` faults with `.fault .unsupported` (matching
`Miri.Interpreter.Step.step` `StepError.invalidBlock`). -/
noncomputable def evalStep (p : Program) (_c : Choice) (s : State) :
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
            (evalStatement body frame s.mem s.callerMem stmt)
        | none =>
          if Nat.beq frame.stmtIdx bb.statements.length then
            match bb.terminator with
            | .call callee args dst target unwind =>
              match getElem? p.bodies callee with
              | none => .fault .unsupported
              | some calleeBody =>
                evalCallTerminator body bb frame callers s.mem s.callerMem
                  callee none calleeBody args dst target unwind
            | .sysrootCall op args dst target unwind =>
              evalCallTerminator body bb frame callers s.mem s.callerMem
                0 (some op) (sysrootNumBody op) args dst target unwind
            | .return_ =>
              match callers with
              | [] =>
                evalTerminator body bb frame s.mem s.callerMem p.panicStrategy
                  p.hasLocalPanicHandler
              | caller :: rest =>
                evalNonRootReturn p body bb frame caller rest s.mem s.callerMem
            | _ =>
              attachCallers callers
                (evalTerminator body bb frame s.mem s.callerMem p.panicStrategy
                  p.hasLocalPanicHandler)
          else
            .fault .unsupported
  | [] => .fault .unsupported

/-- Move the immediate local `localId` of the single active frame into a fresh
stack allocation, returning the new state and the local's memory place.
Matches `force_allocation` in
`compiler/rustc_const_eval/src/interpret/place.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.forceAllocation`
(`vendor/lean-miri/Miri/Interpreter/Place.lean`):

> "let whole_local = match self.frame_mut().locals[local].access_mut()? {
>     &mut Operand::Immediate(local_val) => {
>         // We need to make an allocation.
>         ...
>         let local_layout = self.layout_of_local(&self.frame(), local, None)?;
>         assert!(local_layout.is_sized(), \"unsized locals cannot be
>             immediate\");
>         let mplace = self.allocate(local_layout, MemoryKind::Stack)?;
>         // Preserve old value. (As an optimization, we can skip this if it
>         // was uninit.)
>         if !matches!(local_val, Immediate::Uninit) {
>             // We don't have to validate as we can assume the local was
>             // already valid for its type. ...
>             self.write_immediate_to_mplace_no_validate(
>                 local_val,
>                 local_layout,
>                 mplace.mplace,
>             )?;
>         }
>         M::after_local_moved_to_memory(self, local, &mplace)?;
>         ...
>         *self.frame_mut().locals[local].access_mut().unwrap() =
>             Operand::Indirect(mplace.mplace);
>         mplace.mplace
>     }
>     &mut Operand::Indirect(mplace) => mplace, // this already was an indirect
>                                                // local
> };"

- A `.dead` local faults with `.undefined` (`access_mut` raises `DeadLocal`).
- An `.indirect place` local is already in memory and is returned unchanged.
- An `.immediate optVal` local of type `ty` gets a fresh stack allocation of
  layout `layoutOfTy ty` (`allocateStack`). An initialized value is stored
  without validation (`storeIndirect`); an uninitialized value leaves the
  allocation's bytes uninitialized. The slot becomes `.indirect place`.

`rustc` forces an allocation when a place expression needs the local's
address: a projection, a reference or raw pointer to the local, or an argument
or return place passed in memory. Profile version 1 rejects all of these
(`.unsupported`), so no profile-version-1 `evalStep` calls `forceAllocation`;
`CanaryMemoryLifecycleAnnealClaim` applies it between steps to exercise
`.indirect` locals. -/
noncomputable def forceAllocation (p : Program) (s : State)
    (localId : LocalId) : Except FaultKind (State × MemPlace) :=
  match s.frames with
  | [frame] =>
    match getElem? p.bodies frame.defId with
    | none => .error .unsupported
    | some body =>
      match getElem? body.locals localId, getElem? frame.locals localId with
      | some _, some .dead => .error .undefined
      | some _, some (.indirect place) => .ok (s, place)
      | some ty, some (.immediate optVal) =>
        match layoutOfTy ty with
        | none => .error .unsupported
        | some layout =>
          let (mem₁, place) := allocateStack s.mem layout
          let stored : Except FaultKind MemoryState :=
            match optVal with
            | none => .ok mem₁
            | some v => storeIndirect mem₁ ty place v
          match stored with
          | .error k => .error k
          | .ok mem₂ =>
            match setElem? frame.locals localId (.indirect place) with
            | none => .error .unsupported
            | some locals' =>
              .ok ({ s with
                frames := [{ frame with locals := locals' }]
                mem := mem₂ }, place)
      | _, _ => .error .unsupported
  | _ => .error .unsupported


/-! ### Cluster: EvalStep — Tree Borrows Small-Step Driver -/

/-- Deterministic single small-step transition under Tree Borrows
(`MirProfileV3Tb`). `evalStepTbWith` extends it with demonic choice where it
fails closed with `.fault .unsupported`. -/
noncomputable def evalStepTbDet (p : Program) (progMeta : TbProgramMeta)
    (s : StateTb) : StepResult StateTb TerminalOut :=
  match s.frames with
  | f :: rest =>
    match activeFrameBody p f.frame with
    | Option.none => .fault .unsupported
    | Option.some body =>
      match getElem? body.basicBlocks f.frame.blockIdx with
      | Option.none => .fault .unsupported
      | Option.some bb =>
        let bMeta := lookupBodyTbMeta f.frame.defId progMeta.bodyMeta
        match getElem? bb.statements f.frame.stmtIdx with
        | Option.some stmt => evalStatementTb bMeta body f rest s stmt
        | Option.none =>
          if Nat.beq f.frame.stmtIdx bb.statements.length then
            match bb.terminator with
            | .call callee args dst target unwind
            | .callNe callee args dst target unwind =>
              evalCallTb progMeta p body f rest s callee args dst target unwind
            | .vtableCall traitId slotIdx args dst target unwind =>
              evalVtableCallTb progMeta p body f rest s traitId slotIdx args dst target unwind
            | .callIndirect abi func args dst target unwind =>
              evalCallIndirectTb progMeta p body f rest s abi func args dst target unwind
            | .return_ =>
              match rest with
              | [] =>
                evalTerminatorTb p bMeta body bb f rest s p.panicStrategy
                  p.hasLocalPanicHandler p.overflowChecks
              | caller :: callersRest =>
                evalReturnToCallerTb progMeta p body bb f caller callersRest s
            | _ =>
              evalTerminatorTb p bMeta body bb f rest s p.panicStrategy
                p.hasLocalPanicHandler p.overflowChecks
          else .fault .unsupported
  | [] => .fault .unsupported

/-- Whether Tree Borrows state `s` is positioned at a function-pointer
`==`/`!=` statement (`isFnPtrEqNeStmtV2`) whose operands evaluate to
equal-typed initialized function pointers with provenance on at least one side
(`evalFnPtrProvCmpRvalueTb` succeeds). Mirrors `isFnPtrProvCmpStepV2`; depends
only on `(p, s)`, not on `TbProgramMeta`. -/
noncomputable def isFnPtrProvCmpStepTb (p : Program) (s : StateTb) : Bool :=
  match s.frames with
  | f :: _ =>
    match activeFrameBody p f.frame with
    | Option.none => false
    | Option.some body =>
      match getElem? body.basicBlocks f.frame.blockIdx with
      | Option.none => false
      | Option.some bb =>
        match getElem? bb.statements f.frame.stmtIdx with
        | Option.none => false
        | Option.some stmt =>
          if isFnPtrEqNeStmtV2 body.locals stmt then
            match fnPtrEqNeAssign? stmt with
            | Option.some (_, op, lhs, rhs) =>
              match evalFnPtrProvCmpRvalueTb body.locals f.frame.locals
                  f.localTags s .bool op lhs rhs 0 with
              | .ok _ => true
              | .error _ => false
            | Option.none => false
          else
            false
  | [] => false

/-- Whether Tree Borrows state `s` is positioned at a returning
`CoreCallOp.fnAddrEq` terminator (mirroring `isFnAddrEqStepV2`). -/
noncomputable def isFnAddrEqStepTb (p : Program) (s : StateTb) : Bool :=
  match s.frames with
  | f :: _ =>
    match activeFrameBody p f.frame with
    | Option.none => false
    | Option.some body =>
      match getElem? body.basicBlocks f.frame.blockIdx with
      | Option.none => false
      | Option.some bb =>
        if Nat.beq f.frame.stmtIdx bb.statements.length then
          (fnAddrEqTerm? bb.terminator).isSome
        else
          false
  | [] => false

/-- Whether Tree Borrows state `s` is positioned at a function-pointer
comparison resolved by a 2-way demonic choice (`ValidChoiceTb`). -/
noncomputable def isFnPtrChoiceStepTb (p : Program) (s : StateTb) : Bool :=
  isFnPtrProvCmpStepTb p s || isFnAddrEqStepTb p s

/-- Execute a provenance-bearing function-pointer `==`/`!=` statement
`dst = op(lhs, rhs)` at demonic choice `c` under Tree Borrows. This is the
`.assign` arm of `evalStatementTb` with `evalRvalueTb` replaced by
`evalFnPtrProvCmpRvalueTb`. -/
noncomputable def evalFnPtrProvCmpStepTb (tmeta : TbTypeMeta) (body : Body)
    (f : FrameTb) (rest : List FrameTb) (st : StateTb) (dst : Place)
    (op : BinOp) (lhs rhs : Operand) (c : Choice) :
    StepResult StateTb TerminalOut :=
  match placeStaticTyV2 body.locals dst with
  | Option.none => .fault .unsupported
  | Option.some dstTy =>
    match resolvePlaceDestTb body.locals f.frame.locals f.localTags st dst dstTy with
    | .error k => .fault k
    | .ok (dest, st0) =>
      if !dst.projection.isEmpty && tyHasRefV2 dstTy &&
          (!tmeta.localFacts.isEmpty || !tmeta.pointeeSizes.isEmpty) then
        .fault .unsupported
      else
      match evalFnPtrProvCmpRvalueTb body.locals f.frame.locals f.localTags st0
          dstTy op lhs rhs c with
      | .error k => .fault k
      | .ok (val, tval, locals1, lTags1, st1) =>
        match writePlaceDestTb locals1 lTags1 st1 dest dstTy val tval with
        | .error k => .fault k
        | .ok (locals2, lTags2, st2) =>
          match checkAssignCopyHazardV2 body.locals f.frame.locals st.mem
              dest.dest dstTy (.binaryOp op lhs rhs) with
          | .error k => .fault k
          | .ok () =>
            .step { st2 with
              frames := { f with
                frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := locals2 }
                localTags := lTags2 } :: rest }

/-- Execute a returning `CoreCallOp.fnAddrEq` terminator at demonic choice `c`
under Tree Borrows (mirroring `evalFnAddrEqStepV2` and the `.coreCall` arm of
`evalTerminatorTb`), writing an untagged `Val.bool (c == 1)`. -/
noncomputable def evalFnAddrEqStepTb (body : Body) (f : FrameTb)
    (rest : List FrameTb) (st : StateTb) (args : List Operand) (dst : Place)
    (target : BasicBlockId) (c : Choice) : StepResult StateTb TerminalOut :=
  if !dst.projection.isEmpty ||
      !coreCallOperandsAdmittedV2 f.frame.locals .fnAddrEq args dst then
    .fault .unsupported
  else if !moveDefinitelyDisjoint args dst ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst.localId then
    .fault .unsupported
  else
    match getElem? body.locals dst.localId with
    | Option.none => .fault .unsupported
    | Option.some dstTy =>
      if !MirTy.beq dstTy .bool then
        .fault .unsupported
      else
        match evalArgOperandsTb body.locals f.frame.locals f.localTags st args with
        | .error k => .fault k
        | .ok ([(.fnPtr _, lVal), (.fnPtr _, rVal)], _, locals1, lTags1, st1) =>
          if !isFnPtrRuntimeValV2 lVal || !isFnPtrRuntimeValV2 rVal then
            .fault .unsupported
          else
            match getElem? locals1 dst.localId with
            | Option.none => .fault .unsupported
            | Option.some .dead => .fault .undefined
            | Option.some _ =>
              match writePlaceTb body.locals locals1 lTags1 st1 dst dstTy
                  (.bool (Nat.beq c 1)) .none with
              | .error k => .fault k
              | .ok (locals2, lTags2, st2) =>
                jumpToBlockTb
                  { f with
                    frame := { f.frame with locals := locals2 }
                    localTags := lTags2 }
                  rest st2 target
        | .ok _ => .fault .unsupported

/-- Choice-indexed single small-step transition under Tree Borrows
(`MirProfileV3Tb`). It agrees with deterministic `evalStepTbDet` on every
state where `evalStepTbDet` does not fail closed with `.fault .unsupported`.
Where it does, it dispatches a function-pointer `==`/`!=` statement
(`isFnPtrEqNeStmtV2`) through `evalFnPtrProvCmpStepTb` and a returning
`CoreCallOp.fnAddrEq` terminator through `evalFnAddrEqStepTb`, both at choice
`c` (`ValidChoiceTb`). -/
noncomputable def evalStepTbWith (p : Program) (progMeta : TbProgramMeta)
    (c : Choice) (s : StateTb) : StepResult StateTb TerminalOut :=
  match evalStepTbDet p progMeta s with
  | .fault .unsupported =>
    match s.frames with
    | f :: rest =>
      match activeFrameBody p f.frame with
      | Option.none => .fault .unsupported
      | Option.some body =>
        match getElem? body.basicBlocks f.frame.blockIdx with
        | Option.none => .fault .unsupported
        | Option.some bb =>
          match getElem? bb.statements f.frame.stmtIdx with
          | Option.some stmt =>
            if isFnPtrEqNeStmtV2 body.locals stmt then
              match fnPtrEqNeAssign? stmt with
              | Option.some (dst, op, lhs, rhs) =>
                evalFnPtrProvCmpStepTb
                  (lookupBodyTbMeta f.frame.defId progMeta.bodyMeta) body f rest
                  s dst op lhs rhs c
              | Option.none => .fault .unsupported
            else
              .fault .unsupported
          | Option.none =>
            if Nat.beq f.frame.stmtIdx bb.statements.length then
              match fnAddrEqTerm? bb.terminator with
              | Option.some (args, dst, target) =>
                evalFnAddrEqStepTb body f rest s args dst target c
              | Option.none => .fault .unsupported
            else
              .fault .unsupported
    | [] => .fault .unsupported
  | other => other

end Trusted.MirSemantics

end
