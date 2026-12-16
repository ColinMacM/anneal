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
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.TreeBorrows

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Machine State and Entry Initialization (`Trusted.MirSemantics.State`)

Execution frame and machine state types (`FrameState`, `State`), choice
admissibility (`ValidChoice`), storage-marker bounds checks, and entry
initialization (`initState`) for $M_{\text{anneal}}$.
-/

/-- Active execution frame of $M_{\text{anneal}}$, corresponding to
`rustc_const_eval::interpret::Frame`
(`compiler/rustc_const_eval/src/interpret/stack.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`).

- `defId`: index into `Program.bodies` when `sysrootOp? = none`.
- `sysrootOp?`: when `some op`, this frame executes the pinned `core::num`
  sysroot primitive `sysrootNumBody op` rather than a body in `Program.bodies`.
- `retDst?` / `retTarget?`: caller return destination and continuation block for
  non-root callee frames (`none` on the root entry frame). -/
structure FrameState where
  defId : DefId
  blockIdx : BasicBlockId
  stmtIdx : Nat
  locals : List LocalSlot
  sysrootOp? : Option SysrootNumOp := none
  retDst? : Option Place := none
  retTarget? : Option BasicBlockId := none

/-- Running machine state of $M_{\text{anneal}}$: the active execution
frames, caller-visible memory, and the byte-level memory holding the stack
allocations of locals that have been moved into memory (`LocalSlot.indirect`).
`initState` builds the entry state, so `State` has no synthetic pre-entry
variant. -/
structure State where
  frames : List FrameState
  callerMem : CallerMemory := ⟨[]⟩
  mem : MemoryState

/-- Admissible demonic choice predicate at state `s`. -/
noncomputable def ValidChoice (_p : Program) (_s : State) (c : Choice) : Prop :=
  c = 0

/-- Whether statement `stmt` is a `StorageLive` or `StorageDead` marker for
`localId`. -/
noncomputable def stmtHasStorageMarker (localId : LocalId) :
    StatementKind → Bool
  | .storageLive id | .storageDead id => Nat.beq id localId
  | _ => false

/-- Whether any basic block in `body` contains a `StorageLive` or `StorageDead`
annotation for `localId`.

Corresponds to `always_storage_live_locals` in
`compiler/rustc_mir_dataflow/src/impls/storage_liveness.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Some locals have no `StorageLive` or `StorageDead` statements within the
> entire MIR body. These locals are implicitly allocated for the full duration
> of the function."
> (`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

and `Miri.Interpreter.CallMachine.alwaysLiveVarsAndTemps`: locals without any
`StorageLive`/`StorageDead` annotation in the body are live for the entire
function activation, whereas annotated non-argument locals start `.dead`. -/
noncomputable def hasStorageAnnotation (body : Body) (localId : LocalId) :
    Bool :=
  body.basicBlocks.any (fun bb =>
    bb.statements.any (stmtHasStorageMarker localId))

/-- Check that every `StorageLive` and `StorageDead` local index in `body` is
strictly less than `body.locals.length`, matching the entry check in
`Miri.Interpreter.CallMachine.alwaysLiveVarsAndTemps`. -/
noncomputable def storageAnnotationsInBounds (body : Body) : Bool :=
  let numLocals := body.locals.length
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .storageLive id | .storageDead id => Nat.blt id numLocals
      | _ => true))

/-- Check that every unprojected `Assign(dst, Discriminant(src))` in `body`
whose `src` has an admitted fieldless enum type `.enum ety` (or the type
`core::cmp::Ordering`) and whose `dst` is in bounds has destination type
`.int ety.discrWidth ety.discrSigned` (`.int .i8 true` for `Ordering`, whose
discriminant type is its `#[repr(i8)]`),
matching `rustc`'s MIR well-typedness invariant for `Rvalue::Discriminant`
(`compiler/rustc_const_eval/src/interpret/step.rs` and
`compiler/rustc_const_eval/src/interpret/discriminant.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Discriminant(place) => {
>     let op = self.eval_place_to_op(*place, None)?;
>     let variant = self.read_discriminant(&op)?;
>     let discr = self.discriminant_for_variant(op.layout.ty, variant)?;
>     self.write_immediate(*discr, &dest)?;
> }"
> (`compiler/rustc_const_eval/src/interpret/step.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

Because `write_immediate` does not re-check the destination local's `MirTy`
signedness against `op.layout.ty.discriminant_ty(tcx)` (relying on `rustc`'s
MIR typechecker), rejecting ill-typed `Discriminant` destinations statically
at entry keeps both $M_{\text{anneal}}$ and $M_{\text{ref}}$ fail-closed. -/
noncomputable def discriminantTypesValid (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst rv =>
        match rv with
        | .discriminant src =>
          if dst.projection.isEmpty && src.projection.isEmpty then
            match getElem? body.locals src.localId with
            | some srcTy =>
              match srcTy with
              | .enum ety =>
                match getElem? body.locals dst.localId with
                | some dstTy =>
                  if enumAdmitted ety then
                    MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned)
                  else
                    true
                | none => true
              | .ordering =>
                match getElem? body.locals dst.localId with
                | some dstTy => MirTy.beq dstTy (.int .i8 true)
                | none => true
              | _ => true
            | none => true
          else
            true
        | _ => true
      | _ => true))

/-- Check that every `.assert cond ...` terminator in `body` whose condition
is an unprojected in-bounds local or constant literal has type `.bool`,
matching `rustc`'s MIR validator check for `TerminatorKind::Assert` in
`compiler/rustc_mir_transform/src/validate.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "TerminatorKind::Assert { cond, .. } => {
>     let cond_ty = cond.ty(&self.body.local_decls, self.tcx);
>     if cond_ty != self.tcx.types.bool {
>         self.fail(
>             location,
>             format!(
>                 \"encountered non-boolean condition of type {cond_ty} in
>                 `Assert` terminator\"
>             ),
>         );
>     }
> }" -/
noncomputable def assertConditionTypesValid (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    match bb.terminator with
    | .assert cond _ _ _ _ =>
      match cond with
      | .copy p | .move p =>
        if p.projection.isEmpty then
          match getElem? body.locals p.localId with
          | some condTy => MirTy.beq condTy .bool
          | none => true
        else
          true
      | .constant c => MirTy.beq c.ty .bool
    | _ => true)

/-- Profile v2 extension of `discriminantTypesValid`, additionally checking
that `Rvalue.discriminant` on `.option _` writes to `.int .isize true`. -/
noncomputable def discriminantTypesValidV2 (body : Body) : Bool :=
  discriminantTypesValid body &&
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst (.discriminant src) =>
        if dst.projection.isEmpty && src.projection.isEmpty then
          match getElem? body.locals src.localId with
          | some (.option _) =>
            match getElem? body.locals dst.localId with
            | some dstTy => MirTy.beq dstTy (.int .isize true)
            | none => true
          | _ => true
        else
          true
      | _ => true))

/-- Check that every unprojected `Assign(dst, Cast(IntToInt, _, castTy))` in
`body` whose `dst` is in bounds has destination type `castTy`, matching
`rustc`'s MIR well-typedness invariant that an assignment's place and rvalue
have the same type (`StatementKind::Assign` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Assignments in which the types of the place and rvalue differ are not
> well-formed."

`Miri.Interpreter.Cast.cast` resolves the cast target layout from `castTy`
only when it differs from the destination type, and `write_immediate` does
not re-check the destination type, so rejecting ill-typed casts statically at
entry keeps both $M_{\text{anneal}}$ and $M_{\text{ref}}$ fail-closed. -/
noncomputable def castTypesValid (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst rv =>
        match rv with
        | .cast .intToInt _ castTy =>
          if dst.projection.isEmpty then
            match getElem? body.locals dst.localId with
            | some dstTy => MirTy.beq dstTy castTy
            | none => true
          else
            true
        | _ => true
      | _ => true))

/-- Pinned left-homogeneity of `Trusted.MirAst.BinOp`, matching
`Miri.MIR.BinOp.leftHomogeneous` and `binop_left_homogeneous` in
`compiler/rustc_const_eval/src/util/mod.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> /// Classify whether an operator is "left-homogeneous", i.e., the LHS has the
> /// same type as the result.

The arms below list the same `true`/`false` partition of operators as that
function's `match`. -/
noncomputable def binOpLeftHomogeneous : BinOp → Bool
  | .add | .addUnchecked | .sub | .subUnchecked | .mul | .mulUnchecked
  | .div | .rem | .bitXor | .bitAnd | .bitOr | .offset
  | .shl | .shlUnchecked | .shr | .shrUnchecked => true
  | .addWithOverflow | .subWithOverflow | .mulWithOverflow
  | .eq | .ne | .lt | .le | .gt | .ge | .cmp => false

/-- Pinned right-homogeneity of `Trusted.MirAst.BinOp`, matching
`Miri.MIR.BinOp.rightHomogeneous` and `binop_right_homogeneous` in
`compiler/rustc_const_eval/src/util/mod.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> /// Classify whether an operator is "right-homogeneous", i.e., the RHS has the
> /// same type as the LHS.

The arms below list the same `true`/`false` partition of operators as that
function's `match`. -/
noncomputable def binOpRightHomogeneous : BinOp → Bool
  | .add | .addUnchecked | .addWithOverflow | .sub | .subUnchecked
  | .subWithOverflow | .mul | .mulUnchecked | .mulWithOverflow | .div | .rem
  | .bitXor | .bitAnd | .bitOr | .eq | .ne | .lt | .le | .gt | .ge
  | .cmp => true
  | .offset | .shl | .shlUnchecked | .shr | .shrUnchecked => false

/-- Pinned homogeneity of `Trusted.MirAst.UnOp` (operand and result share a
type), matching `Miri.MIR.UnOp.homogeneous`. `rustc` has no `util` helper
for unary operators; the rule is `UnOp::ty` in
`compiler/rustc_middle/src/mir/statement.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> UnOp::Not | UnOp::Neg => arg_ty,
> UnOp::PtrMetadata => arg_ty.pointee_metadata_ty_or_projection(tcx), -/
noncomputable def unOpHomogeneous : UnOp → Bool
  | .not | .neg => true
  | .ptrMetadata => false

/-- Check whether an unprojected, in-bounds local operand agrees structurally
with `expected` (leaving constants and projected/out-of-bounds operands
unconstrained). -/
noncomputable def localOperandMatchesTy (locals : List MirTy)
    (opnd : Operand) (expected : MirTy) : Bool :=
  match opnd with
  | .copy p | .move p =>
    if p.projection.isEmpty then
      match getElem? locals p.localId with
      | some srcTy => MirTy.beq srcTy expected
      | none => true
    else
      true
  | .constant _ => true

/-- Resolve the declared `MirTy` of `opnd` when it is an unprojected in-bounds
local or a constant operand. -/
noncomputable def operandTy? (locals : List MirTy) : Operand → Option MirTy
  | .copy p | .move p =>
    if p.projection.isEmpty then getElem? locals p.localId else none
  | .constant c => some c.ty

/-- Check that every unprojected, in-bounds `Assign(dst, rv)` operand whose
layout hint `Miri` caches directly via `known` (`Use`, `BinaryOp`, `UnaryOp` in
`Miri.Interpreter.Rvalue.evalRvalueIntoPlace`) agrees with the declared local
type, matching `rustc`'s MIR well-typedness invariant
(`StatementKind::Assign` in `compiler/rustc_middle/src/mir/syntax.rs`). -/
noncomputable def assignTypesValid (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst rv =>
        if dst.projection.isEmpty then
          match getElem? body.locals dst.localId with
          | none => true
          | some dstTy =>
            match rv with
            | .use opnd => localOperandMatchesTy body.locals opnd dstTy
            | .binaryOp op lhs rhs =>
              let lhsOk : Bool :=
                if binOpLeftHomogeneous op then
                  localOperandMatchesTy body.locals lhs dstTy
                else
                  true
              let rhsOk : Bool :=
                if binOpRightHomogeneous op then
                  match operandTy? body.locals lhs with
                  | none => true
                  | some lTy => localOperandMatchesTy body.locals rhs lTy
                else
                  true
              lhsOk && rhsOk
            | .unaryOp op opnd =>
              if unOpHomogeneous op then
                localOperandMatchesTy body.locals opnd dstTy
              else
                true
            | _ => true
        else
          true
      | _ => true))

/-- Underlying MIR binary operator implemented by each `SysrootNumKind`. -/
noncomputable def sysrootNumBinOp : SysrootNumKind → BinOp
  | .uncheckedAdd => .addUnchecked
  | .uncheckedSub => .subUnchecked
  | .uncheckedMul => .mulUnchecked
  | .wrappingAdd => .add
  | .wrappingSub => .sub
  | .wrappingMul => .mul

/-- Pinned synthetic MIR `Body` for a verified `core::num` sysroot call
(`_0 = binOp(copy _1, copy _2); return`). Matched 1:1 against `core`'s
`tcx.instance_mir` by `anneal-rustc-capture` and loaded into both
$M_{\text{anneal}}$ and $M_{\text{ref}}$ (`dispatch.loadMir`). The source is
`library/core/src/num/uint_macros.rs` (`int_macros.rs` for signed types) in
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, e.g.:

> pub const unsafe fn unchecked_add(self, rhs: Self) -> Self {
>     assert_unsafe_precondition!(
>         check_language_ub,
>         concat!(stringify!($SelfT), "::unchecked_add cannot overflow"),
> ...
>     // SAFETY: this is guaranteed to be safe by the caller.
>     unsafe {
>         intrinsics::unchecked_add(self, rhs)
>     }
> }

> pub const fn wrapping_add(self, rhs: Self) -> Self {
>     intrinsics::wrapping_add(self, rhs)
> }

The `assert_unsafe_precondition!` branch is dead under capture's flags (UB
checks off; see `verify_sysroot_num_call` in `anneal-rustc-capture`), so the
body reduces to the intrinsic. `unchecked_*` keeps its UB contract through
`.addUnchecked`/`.subUnchecked`/`.mulUnchecked`, which fault `.undefined` on
overflow, and is marked `isUnsafe`. -/
noncomputable def sysrootNumBody (op : SysrootNumOp) : Body :=
  let ty : MirTy := .int op.width op.signed
  let isUnsafe : Bool :=
    match op.kind with
    | .uncheckedAdd | .uncheckedSub | .uncheckedMul => true
    | .wrappingAdd | .wrappingSub | .wrappingMul => false
  {
    identity := "core::num::sysroot"
    isUnsafe := isUnsafe
    argumentCount := 2
    locals := [ty, ty, ty]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩ (.binaryOp (sysrootNumBinOp op.kind)
          (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
      ]
      terminator := .return_
      cleanup := false
    }]
  }

/-- Resolve the `Body` currently executing in `frame` (`sysrootNumBody op` when
`frame.sysrootOp? = some op`, otherwise `p.bodies[frame.defId]`). -/
noncomputable def activeFrameBody (p : Program) (frame : FrameState) :
    Option Body :=
  match frame.sysrootOp? with
  | some op => some (sysrootNumBody op)
  | none => getElem? p.bodies frame.defId

/-- Membership test on a `List Nat` without emitting `._unsafe_rec`. -/
noncomputable def natListContains (x : Nat) : List Nat → Bool
  | [] => false
  | y :: rest => Nat.beq x y || natListContains x rest

/-- Collect the caller places moved by a call's argument list. -/
noncomputable def movePlaceList : List Operand → List Place
  | [] => []
  | .move p :: rest => p :: movePlaceList rest
  | _ :: rest => movePlaceList rest

/-- Pairwise disjointness and empty-projection check across moved argument
places and the call destination place, matching `moveDefinitelyDisjoint` in
`Miri.Interpreter.Call`. -/
noncomputable def placesDisjointAux (seen : List LocalId) : List Place → Bool
  | [] => true
  | p :: rest =>
    if !p.projection.isEmpty || natListContains p.localId seen then
      false
    else
      placesDisjointAux (p.localId :: seen) rest

/-- Pairwise local-disjointness of `.move` call arguments and `dst`, matching
`move_definitely_disjoint` in `eval_callee_and_args`
(`compiler/rustc_const_eval/src/interpret/step.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> // We only have to care about `Move` arguments.
> ...
> if place.is_indirect_first_projection() {
>     // An indirect in-place argument could alias with anything else...
>     break 'move_definitely_disjoint false;
> }
> if !previous_locals.insert(place.local) {
>     // This local is the base for two arguments! They might overlap.
>     break 'move_definitely_disjoint false;
> }

`rustc` then forces possibly-aliasing moved arguments into memory. Profile
version 1 has no in-memory argument passing, so `callTargetAdmitted` requires
this check to succeed and also rejects every projected moved place or
destination. -/
noncomputable def moveDefinitelyDisjoint (args : List Operand) (dst : Place) :
    Bool :=
  placesDisjointAux [] (movePlaceList args ++ [dst])

/-- Static type and constant admissibility of call arguments `args` against
callee parameter types `paramTys`. -/
noncomputable def callArgsMatchBody (bodyLocals : List MirTy) :
    List Operand → List MirTy → Bool
  | [], [] => true
  | opnd :: restArgs, paramTy :: restParams =>
    let argOk : Bool :=
      match opnd with
      | .copy place | .move place =>
        if !place.projection.isEmpty then
          false
        else
          match getElem? bodyLocals place.localId with
          | some argTy => MirTy.beq argTy paramTy
          | none => false
      | .constant c =>
        MirTy.beq c.ty paramTy &&
          match evalConstLit c.ty c.lit with
          | .ok _ => true
          | .error _ => false
    argOk && callArgsMatchBody bodyLocals restArgs restParams
  | _, _ => false

/-- Static admissibility of a single call site inside `body` against resolved
`calleeBody`. It statically over-approximates the dynamic checks that `rustc`
performs when it builds the callee frame (`init_stack_frame` and
`pass_argument` in `compiler/rustc_const_eval/src/interpret/call.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> /// Initialize a single callee argument, checking the types for compatibility.

Here argument, parameter, destination and return types must be identical
supported scalar or unit types, not merely ABI-compatible, and the argument
count must equal the callee's `argumentCount`. -/
noncomputable def callTargetAdmitted (body : Body) (bb : BasicBlock)
    (calleeBody : Body) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) : Bool :=
  !bb.cleanup &&
    (match unwind with | .cleanup _ => false | _ => true) &&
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

/-- Check that every `.call` and `.sysrootCall` terminator in `body` resolves
to a valid target body with matching signature, disjoint moved places and
destination, valid return block, and non-cleanup unwind action.

A `.call` target must also be a safe function (`isUnsafe = false`). Calling an
`unsafe fn` is sound only if the caller establishes the callee's safety
contract, and $M_{\text{anneal}}$ executes the callee's MIR without checking
the callee's `Specs.safety` at the call site, so a caller could otherwise be
verified while violating a contract that the callee's MIR does not enforce.
Such programs fail closed at `initState`. The pinned `core::num` bodies behind
`.sysrootCall` are exempt: their only safety contract (no overflow for
`unchecked_*`) is enforced by `.addUnchecked`/`.subUnchecked`/`.mulUnchecked`
faulting `.undefined`. -/
noncomputable def callsAdmitted (p : Program) (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    match bb.terminator with
    | .call callee args dst target unwind =>
      match getElem? p.bodies callee with
      | none => false
      | some calleeBody =>
        !calleeBody.isExternal &&
          !calleeBody.isUnsafe &&
          callTargetAdmitted body bb calleeBody args dst target unwind
    | .sysrootCall op args dst target unwind =>
      callTargetAdmitted body bb (sysrootNumBody op) args dst target unwind
    | _ => true)

/-- Whether `body` contains any `.call` or `.sysrootCall` terminator. -/
noncomputable def bodyHasAnyCall (body : Body) : Bool :=
  body.basicBlocks.any (fun bb =>
    match bb.terminator with
    | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _ => true
    | _ => false)

/-- Single-body static admission predicate for `(p, body)`. -/
noncomputable def singleBodyStaticAdmitted (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 1 &&
    !stringIsEmpty body.identity &&
    !body.isExternal &&
    !body.basicBlocks.isEmpty &&
    Nat.blt body.argumentCount body.locals.length &&
    storageAnnotationsInBounds body &&
    discriminantTypesValid body &&
    castTypesValid body &&
    assertConditionTypesValid body &&
    body.locals.all isSupportedScalarOrUnitTy &&
    callsAdmitted p body

/-- Static admission predicate for bodies participating in a calling program
(`singleBodyStaticAdmitted` plus `assignTypesValid`). -/
noncomputable def callBodyStaticAdmitted (p : Program) (body : Body) : Bool :=
  singleBodyStaticAdmitted p body && assignTypesValid body

/-- Whenever `body` contains any call terminator, require `assignTypesValid` on
`body` and require every body in `p.bodies` to satisfy
`callBodyStaticAdmitted p` so caller and transitive callees are all admitted at
entry. -/
noncomputable def allCallBodiesStaticAdmitted (p : Program) (body : Body) :
    Bool :=
  if bodyHasAnyCall body then
    assignTypesValid body && p.bodies.all (callBodyStaticAdmitted p)
  else
    true

/-- Initialize the local slots of `body` at function entry (`idx = 0 ..
body.locals.length - 1`), matching `Miri.Interpreter.CallMachine` (`pushRaw`,
`alwaysLiveVarsAndTemps`, `pushDone`) and
`compiler/rustc_const_eval/src/interpret/stack.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "self.storage_live(mir::RETURN_PLACE)?;
> let body = self.body();
> let always_live = always_storage_live_locals(body);
> for local in body.vars_and_temps_iter() {
>     if always_live.contains(local) {
>         self.storage_live(local)?;
>     }
> }"
> (`compiler/rustc_const_eval/src/interpret/stack.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

- `_0` (return place): `liveUninitSlot ty`.
- `_1 .. _argumentCount` (parameters): `.immediate (some arg)`.
- `> argumentCount`: `.dead` if `hasStorageAnnotation body idx`, else
  `liveUninitSlot ty`. -/
noncomputable def initLocalsLoop (body : Body) (args : List Val) :
    Nat → List MirTy → List LocalSlot
  | _, [] => []
  | idx, ty :: rest =>
      let slot : LocalSlot :=
        if Nat.beq idx 0 then
          liveUninitSlot ty
        else if Nat.ble idx body.argumentCount then
          match getElem? args (idx - 1) with
          | some v => .immediate (some v)
          | none => .dead
        else if hasStorageAnnotation body idx then
          .dead
        else
          liveUninitSlot ty
      slot :: initLocalsLoop body args (idx + 1) rest

/-- Entry initialization (`initState p q`):
Validates the 64-bit target layout (`p.pointerWidthBits = 64`), the MIR
semantic profile version (`p.mirProfileVersion = 1`; see
`Trusted.MirAst.Program`), entry body existence, non-empty basic blocks,
in-bounds storage annotations, well-typed `Discriminant` and `Cast`
destinations, supported local types, empty `callerMem`, and
well-typed `q.args`. Returns `.error .unsupported` if any static/entry
precondition fails. The entry state's memory is `entryMemory`. -/
noncomputable def initState (p : Program) (q : Query) :
    Except FaultKind State :=
  if !Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 1 then
    .error .unsupported
  else if !q.callerMem.allocations.isEmpty then
    .error .unsupported
  else
    match getElem? p.bodies p.entryDefId with
    | none => .error .unsupported
    | some body =>
      if body.isExternal || body.basicBlocks.isEmpty then
        .error .unsupported
      else if !Nat.blt body.argumentCount body.locals.length then
        .error .unsupported
      else if !storageAnnotationsInBounds body then
        .error .unsupported
      else if !discriminantTypesValid body then
        .error .unsupported
      else if !castTypesValid body then
        .error .unsupported
      else if !assertConditionTypesValid body then
        .error .unsupported
      else if !body.locals.all isSupportedScalarOrUnitTy then
        .error .unsupported
      else if !callsAdmitted p body then
        .error .unsupported
      else if !allCallBodiesStaticAdmitted p body then
        .error .unsupported
      else
        let paramTys := (body.locals.drop 1).take body.argumentCount
        if !checkArgsMatch q.args paramTys then
          .error .unsupported
        else
          let locals := initLocalsLoop body q.args 0 body.locals
          let frame : FrameState := {
            defId := p.entryDefId
            blockIdx := 0
            stmtIdx := 0
            locals := locals
          }
          .ok {
            frames := [frame]
            callerMem := q.callerMem
            mem := entryMemory
          }

/-- Profile v2 entry initialization (`initStateV2 p q`):
Validates `p.pointerWidthBits = 64`, `p.mirProfileVersion = 2`, caller memory
allocation invariants (`validCallerMemory q.callerMem`), Profile v2 local
types (`isSupportedV2LocalTy`), well-typed arguments (`checkArgsMatchV2`), and
reference validity + mutable-borrow disjointness (`refsValidInMemList`,
`spansPairwiseDisjoint`).

`initStateV2` does not re-check that the body keeps reference and raw-pointer
locals apart (`bodyMixesRefsAndRawPtrsV2`, defined later in this module).
`BodyVerifiedV2` requires `BodyStaticAdmittedV2`, which includes that check,
before it says anything about executions. -/
noncomputable def initStateV2 (p : Program) (q : Query) :
    Except FaultKind State :=
  if !Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 2 then
    .error .unsupported
  else if !validCallerMemory q.callerMem then
    .error .unsupported
  else
    match getElem? p.bodies p.entryDefId with
    | none => .error .unsupported
    | some body =>
      if body.isExternal || body.basicBlocks.isEmpty then
        .error .unsupported
      else if !Nat.blt body.argumentCount body.locals.length then
        .error .unsupported
      else if !storageAnnotationsInBounds body then
        .error .unsupported
      else if !discriminantTypesValidV2 body then
        .error .unsupported
      else if !castTypesValid body then
        .error .unsupported
      else if !assertConditionTypesValid body then
        .error .unsupported
      else if !body.locals.all isSupportedV2LocalTy then
        .error .unsupported
      else if !((p.vtables.isEmpty && body.vtables.isEmpty) ||
          vtableDescListBeq body.vtables p.vtables) then
        .error .unsupported
      else
        let paramTys := (body.locals.drop 1).take body.argumentCount
        if !checkArgsMatchV2 q.args paramTys then
          .error .unsupported
        else
          let entryMem := entryMemoryForArgsV2 q.callerMem paramTys q.args
          if !(if !tyListHasDynV2 paramTys then
                refsValidInMemList entryMem paramTys q.args
               else
                refsValidInMemListWithVTables body.vtables entryMem paramTys q.args) ||
              !spansPairwiseDisjoint
                (if !tyListHasDynV2 paramTys then
                  valueAccessSpansList entryMem paramTys q.args
                 else
                  valueAccessSpansListWithVTables body.vtables entryMem paramTys q.args) then
            .error .undefined
          else
            let locals := initLocalsLoop body q.args 0 body.locals
            let frame : FrameState := {
              defId := p.entryDefId
              blockIdx := 0
              stmtIdx := 0
              locals := locals
            }
            .ok {
              frames := [frame]
              callerMem := q.callerMem
              mem := entryMem
            }

mutual
  /-- Return `true` when `ty` is a reference, a `Box` (which the aliasing
  models treat like a unique reference), or a `Vec` (whose buffer pointer is
  `Unique` too, and whose model-internal handle bytes no raw pointer may
  reach, so no body holding one may also hold a raw pointer), or an option,
  range, tuple, struct, or fixed-size array containing one. Kept exhaustive
  over `MirTy` so adding new aggregate/container constructors forces updating
  reference tracking. -/
  noncomputable def tyHasRefV2 : MirTy → Bool
    | .ref _ _ => true
    | .array elem _ => tyHasRefV2 elem
    | .option e | .rangeTo e | .rangeFrom e | .range e => tyHasRefV2 e
    | .box _ => true
    | .tuple fs => tyListHasRefV2 fs
    | .struct_ _ fs | .adtEnum _ fs => tyListHasRefV2 fs
    | .union_ _ fs => tyListHasRefV2 fs
    | .recAdt _ defn => tyHasRefV2 defn
    | .unsafeCell p => tyHasRefV2 p
    | .atomic _ => false
    | .vec _ => true
    -- A back edge is under a `Box` or `Vec` of its binder, already counted.
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _
    | .unit
    | .never
    | .char
    | .ordering
    | .enum _
    | .rawPtr _ _
    | .slice _
    | .str
    | .recSelf _
    | .dynTrait _
    | .dynMetadata _
    | .fmtFormatter
    | .fnDef _
    | .fnPtr _
    | .unsupported => false

  noncomputable def tyListHasRefV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasRefV2 t || tyListHasRefV2 ts
end

/-- Return `true` when projection element `e` reads local `lid` (an `.index`
projection's index local). -/
noncomputable def projElemMentionsLocalV2 (lid : LocalId) :
    ProjectionElem → Bool
  | .index i => Nat.beq i lid
  | .deref | .field _ _ | .constantIndex _ _ _ | .subslice _ _ _
  | .downcast _ | .unsupported =>
    false

/-- Return `true` when `p` accesses local `lid`, as its base local or as the
index local of an `.index` projection. -/
noncomputable def placeMentionsLocalV2 (lid : LocalId) (p : Place) : Bool :=
  Nat.beq p.localId lid || p.projection.any (projElemMentionsLocalV2 lid)

/-- Return `true` when `opnd` reads or moves from local `lid`. -/
noncomputable def operandMentionsLocalV2 (lid : LocalId) : Operand → Bool
  | .copy p | .move p => placeMentionsLocalV2 lid p
  | .constant _ => false

/-- Return `true` when any operand in `ops` mentions local `lid`. -/
noncomputable def operandListMentionsLocalV2 (lid : LocalId) :
    List Operand → Bool
  | [] => false
  | op :: ops =>
    operandMentionsLocalV2 lid op || operandListMentionsLocalV2 lid ops

/-- Return `true` when `rv` mentions local `lid` in any operand or place. -/
noncomputable def rvalueMentionsLocalV2 (lid : LocalId) : Rvalue → Bool
  | .use op | .useRetag op | .unaryOp _ op | .cast _ op _
  | .reifyFnPtr _ op _
  | .repeat_ op _ _ | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateUnion _ _ op =>
    operandMentionsLocalV2 lid op
  | .binaryOp _ lhs rhs =>
    operandMentionsLocalV2 lid lhs || operandMentionsLocalV2 lid rhs
  | .discriminant p | .ref _ p | .addressOf _ p | .fakeAddressOf p =>
    placeMentionsLocalV2 lid p
  | .aggregateRange _ startOp endOp =>
    operandMentionsLocalV2 lid startOp || operandMentionsLocalV2 lid endOp
  | .aggregateRawPtr _ _ dataOp metaOp =>
    operandMentionsLocalV2 lid dataOp || operandMentionsLocalV2 lid metaOp
  | .aggregateOption _ _ (some op) => operandMentionsLocalV2 lid op
  | .aggregateOption _ _ none | .aggregateOrdering _ => false
  | .aggregateTuple ops | .aggregateArray _ ops | .aggregateStruct _ ops
  | .aggregateAdtEnum _ _ ops =>
    operandListMentionsLocalV2 lid ops
  | .unsupported => false

/-- Return `true` when `term` mentions local `lid` in any operand or
destination place. -/
noncomputable def terminatorMentionsLocalV2 (lid : LocalId) :
    TerminatorKind → Bool
  | .goto _ | .return_ | .unreachable | .unwindResume | .unsupported => false
  | .switchInt discr _ => operandMentionsLocalV2 lid discr
  | .assert cond _ _ _ _ => operandMentionsLocalV2 lid cond
  | .call _ args dst _ _ | .coreCall _ args dst _ _
  | .sysrootCall _ args dst _ _ | .callNe _ args dst _ _
  | .callVia _ _ args dst _ _ | .vtableCall _ _ args dst _ _
  | .osSync _ args dst _ _ =>
    operandListMentionsLocalV2 lid args || placeMentionsLocalV2 lid dst
  | .callIndirect _ func args dst _ _ =>
    operandMentionsLocalV2 lid func ||
      operandListMentionsLocalV2 lid args ||
      placeMentionsLocalV2 lid dst
  | .drop place _ _ => placeMentionsLocalV2 lid place

/-- Check static well-typedness of `.fakeAddressOf src` into unprojected local
`dstId`: `src` must be `⟨baseId, [.deref]⟩` with `baseId != dstId`,
`locals[baseId]?` must be `.ref _ pt` or `.rawPtr _ pt` with
`!isOverflowPairTy pt`, and `locals[dstId]?` must be `.rawPtr .shared pt`. -/
noncomputable def fakeAddressOfTypesMatchV2 (locals : List MirTy)
    (dstId : LocalId) (src : Place) : Bool :=
  !Nat.beq src.localId dstId &&
    match src.projection with
    | [.deref] =>
      match getElem? locals src.localId, getElem? locals dstId with
      | some (.ref _ pt), some dstTy
      | some (.rawPtr _ pt), some dstTy =>
        !isOverflowPairTy pt && MirTy.beq dstTy (.rawPtr .shared pt)
      | _, _ => false
    | _ => false

/-- Return `true` when `stmt` is an unprojected `.fakeAddressOf` assignment to
local `lid`. -/
noncomputable def stmtAssignsFakeAddressOfToV2 (lid : LocalId) :
    StatementKind → Bool
  | .assign dst rv =>
    match rv with
    | .fakeAddressOf _ => Nat.beq dst.localId lid && dst.projection.isEmpty
    | _ => false
  | _ => false

/-- Check that `stmt` uses candidate fake-metadata local `lid` exclusively as
a well-typed unprojected `.fakeAddressOf (*base)` destination (`base != lid`)
or as an unprojected `.unaryOp .ptrMetadata` operand (into a destination other
than `lid`), plus `StorageLive`/`StorageDead` markers and `PlaceMention`s of
places that do not mention `lid`. -/
noncomputable def stmtRespectsFakePtrMetadataLocalV2 (locals : List MirTy)
    (lid : LocalId) : StatementKind → Bool
  | .assign dst rv =>
    if placeMentionsLocalV2 lid dst then
      dst.projection.isEmpty &&
        match rv with
        | .fakeAddressOf src => fakeAddressOfTypesMatchV2 locals lid src
        | _ => false
    else if rvalueMentionsLocalV2 lid rv then
      match rv with
      | .unaryOp .ptrMetadata opnd =>
        match opnd with
        | .copy p | .move p => Nat.beq p.localId lid && p.projection.isEmpty
        | .constant _ => false
      | _ => false
    else
      true
  -- A `PlaceMention` evaluates its place, so it may not read the local.
  | .placeMention p => !placeMentionsLocalV2 lid p
  -- Statement intrinsics evaluate their operands, so they may not read the
  -- fake-metadata local.
  | .intrinsicAssume cond => !operandMentionsLocalV2 lid cond
  | .intrinsicCopyNonoverlapping _ src dst count =>
    !operandMentionsLocalV2 lid src && !operandMentionsLocalV2 lid dst &&
      !operandMentionsLocalV2 lid count
  | .setDiscriminant p _ => !placeMentionsLocalV2 lid p
  | .storageLive _ | .storageDead _ | .nop | .unsupported => true

/-- Return `true` when local `lid` of `body` is a compiler-synthesized
`RawPtrKind::FakeForPtrMetadata` temporary:
1. `lid > body.argumentCount` (neither `_0` nor a caller parameter);
2. `body.locals[lid]? = some (.rawPtr .shared pt)` (top-level `*const` local);
3. at least one statement in `body` assigns `.fakeAddressOf` to `⟨lid, []⟩`;
4. every statement and terminator in `body` uses `lid` exclusively as an
   unprojected `.fakeAddressOf (*base)` destination (`base != lid`) or as an
   unprojected `.unaryOp .ptrMetadata` operand (never dereferenced, reborrowed,
   cast, offset, copied elsewhere, passed to calls, or returned). -/
noncomputable def isFakePtrMetadataLocalV2 (body : Body)
    (lid : LocalId) : Bool :=
  Nat.blt body.argumentCount lid &&
    match getElem? body.locals lid with
    | some (.rawPtr .shared _) =>
      body.basicBlocks.any (fun bb =>
        bb.statements.any (stmtAssignsFakeAddressOfToV2 lid)) &&
        body.basicBlocks.all (fun bb =>
          bb.statements.all
            (stmtRespectsFakePtrMetadataLocalV2 body.locals lid) &&
            !terminatorMentionsLocalV2 lid bb.terminator)
    | _ => false

/-- Check that every `.fakeAddressOf` rvalue in `body` assigns into an
unprojected local satisfying `isFakePtrMetadataLocalV2 body dst.localId` (even
in bodies without reference locals). -/
noncomputable def bodyFakeAddressOfValidV2 (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst rv =>
        match rv with
        | .fakeAddressOf _ =>
          dst.projection.isEmpty && isFakePtrMetadataLocalV2 body dst.localId
        | _ => true
      | _ => true))

/-- Loop over `locals` starting at index `idx`, returning `true` if any local
contains a raw pointer (`tyHasRawPtrV2`) and is not a metadata-only
`FakeForPtrMetadata` temporary (`isFakePtrMetadataLocalV2`). -/
noncomputable def bodyHasRawPtrLocalLoopV2 (body : Body) :
    Nat → List MirTy → Bool
  | _, [] => false
  | idx, ty :: rest =>
    (tyHasRawPtrV2 ty && !isFakePtrMetadataLocalV2 body idx) ||
      bodyHasRawPtrLocalLoopV2 body (idx + 1) rest

/-- Loop over `locals` starting at index `idx`, returning `true` if any local
contains a raw pointer anywhere inside it (`tyHasRawPtrTb`, including behind
`&StructWithRawPtr`) and is not a metadata-only `FakeForPtrMetadata` temporary
(`isFakePtrMetadataLocalV2`). -/
noncomputable def bodyHasRawPtrLocalLoopTb (body : Body) :
    Nat → List MirTy → Bool
  | _, [] => false
  | idx, ty :: rest =>
    (tyHasRawPtrTb ty && !isFakePtrMetadataLocalV2 body idx) ||
      bodyHasRawPtrLocalLoopTb body (idx + 1) rest

/-- Return `true` when `body` declares any non-`FakeForPtrMetadata` local
containing a raw pointer directly or behind a reference (`tyHasRawPtrTb`). -/
noncomputable def bodyHasRawPtrLocalTb (body : Body) : Bool :=
  bodyHasRawPtrLocalLoopTb body 0 body.locals

/-- Return `true` when `body` declares both a `Vec`/`Box`-reaching local
(`tyHasHeapHandleTb`) and a non-`FakeForPtrMetadata` raw-pointer local
(`bodyHasRawPtrLocalTb`). Profile v3 Tree Borrows rejects this combination
fail-closed so sibling-field raw pointers cannot observe or corrupt Anneal's
hardcoded `Vec`/`Box` handle layouts. -/
noncomputable def bodyMixesHeapHandleAndRawPtrTb (body : Body) : Bool :=
  body.locals.any tyHasHeapHandleTb && bodyHasRawPtrLocalTb body

/-- Return `true` when any `VTableDesc` concrete receiver type in `vtables`
reaches a `Vec`/`Box` heap handle (`tyHasHeapHandleTb`). Used by Profile v3
Tree Borrows to prevent bodies with raw pointers from aliasing erased heap
handles behind `&dyn Trait` / `&mut dyn Trait`. -/
noncomputable def vtablesHaveHeapHandleTb (vtables : List VTableDesc) : Bool :=
  vtables.any (fun vt => tyHasHeapHandleTb vt.concreteTy)

/-- Return `true` when `body` declares any non-`FakeForPtrMetadata` raw-pointer
local (including raw pointers nested inside tuples or arrays). -/
noncomputable def bodyHasRawPtrLocalV2 (body : Body) : Bool :=
  bodyHasRawPtrLocalLoopV2 body 0 body.locals

/-- Return `true` when `op` is a constant function pointer (`ConstLit.fnPtr`),
which evaluates to a reified pointer with reserved symbolic provenance
`some 0`. -/
noncomputable def operandIsFnPtrConstV2 : Operand → Bool
  | .constant ⟨_, .fnPtr _⟩ => true
  | _ => false

/-- Return `true` when evaluating `rv` can produce a function pointer that
carries provenance: `Rvalue.reifyFnPtr`, a constant function pointer operand,
or a `transmute` into a type containing `MirTy.fnPtr` (decoding copies the
source bytes' provenance into the function pointer). Every other way of
obtaining a function pointer value copies one that already exists. -/
noncomputable def rvalueHasFnPtrProvSourceV2 : Rvalue → Bool
  | .reifyFnPtr _ _ _ => true
  | .cast .transmute op ty => tyHasFnPtrV2 ty || operandIsFnPtrConstV2 op
  | .use op | .useRetag op | .unaryOp _ op | .cast _ op _
  | .repeat_ op _ _ | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateUnion _ _ op =>
    operandIsFnPtrConstV2 op
  | .binaryOp _ lhs rhs =>
    operandIsFnPtrConstV2 lhs || operandIsFnPtrConstV2 rhs
  | .aggregateRange _ startOp endOp =>
    operandIsFnPtrConstV2 startOp || operandIsFnPtrConstV2 endOp
  | .aggregateRawPtr _ _ dataOp metaOp =>
    operandIsFnPtrConstV2 dataOp || operandIsFnPtrConstV2 metaOp
  | .aggregateOption _ _ (some op) => operandIsFnPtrConstV2 op
  | .aggregateTuple ops | .aggregateArray _ ops | .aggregateStruct _ ops
  | .aggregateAdtEnum _ _ ops =>
    ops.any operandIsFnPtrConstV2
  | .discriminant _ | .ref _ _ | .addressOf _ _ | .fakeAddressOf _
  | .aggregateOption _ _ none | .aggregateOrdering _ | .unsupported => false

/-- Return `true` when a call writing its result to `dst` may store a
provenance-carrying function pointer: the type of `dst`'s base local, or of
that local's pointee when `dst` writes through it, contains `MirTy.fnPtr`. -/
noncomputable def callDstHasFnPtrV2 (locals : List MirTy) (dst : Place) : Bool :=
  match getElem? locals dst.localId with
  | some (.rawPtr _ pt) | some (.ref _ pt) => tyHasFnPtrV2 pt
  | some ty => tyHasFnPtrV2 ty
  | none => false

/-- Return `true` when `term` can introduce a provenance-carrying function
pointer into the body: a constant function pointer operand, or a call whose
destination may hold a function pointer (`callDstHasFnPtrV2`). -/
noncomputable def terminatorHasFnPtrProvSourceV2 (locals : List MirTy) :
    TerminatorKind → Bool
  | .call _ args dst _ _ | .coreCall _ args dst _ _
  | .sysrootCall _ args dst _ _ | .callNe _ args dst _ _
  | .callVia _ _ args dst _ _ | .vtableCall _ _ args dst _ _
  | .osSync _ args dst _ _ =>
    args.any operandIsFnPtrConstV2 || callDstHasFnPtrV2 locals dst
  | .callIndirect _ func args dst _ _ =>
    operandIsFnPtrConstV2 func || args.any operandIsFnPtrConstV2 ||
      callDstHasFnPtrV2 locals dst
  | .switchInt discr _ => operandIsFnPtrConstV2 discr
  | .assert cond _ _ _ _ => operandIsFnPtrConstV2 cond
  | .goto _ | .return_ | .unreachable | .unwindResume | .drop _ _ _
  | .unsupported => false

/-- Return `true` when `body` can obtain a function pointer carrying
provenance (a reified pointer with reserved symbolic provenance `some 0`, or a
data pointer transmuted to a function pointer): from a parameter whose type
contains `MirTy.fnPtr`, from an rvalue (`rvalueHasFnPtrProvSourceV2`), or from a
terminator (`terminatorHasFnPtrProvSourceV2`). -/
noncomputable def bodyHasFnPtrProvSourceV2 (body : Body) : Bool :=
  ((body.locals.drop 1).take body.argumentCount).any tyHasFnPtrV2 ||
    body.basicBlocks.any (fun bb =>
      bb.statements.any (fun stmt =>
        match stmt with
        | .assign _ rv => rvalueHasFnPtrProvSourceV2 rv
        | _ => false) ||
      terminatorHasFnPtrProvSourceV2 body.locals bb.terminator)

/-- Return `true` when `body` has both reference-typed and non-fake
raw-pointer-typed locals.

Profile v2 does not model Rust's pointer aliasing rules. The Rust Reference
(`src/behavior-considered-undefined.md:36-39`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`) lists as undefined behavior:

> "* Breaking the pointer aliasing rules. The exact aliasing rules are not
>   determined yet, but here is an outline of the general principles: `&T`
>   must point to memory that is not mutated while they are live (except for
>   data inside an [`UnsafeCell<U>`]), and `&mut T` must point to memory that
>   is not read or written by any pointer not derived from the reference and
>   that no other reference points to while they are live."

Rather than approximate these rules, Profile v2 admits only bodies that
cannot create or use conflicting references themselves. Every value a body
creates lives in a local of its type, so a body without real raw-pointer locals
creates references only from other references. The borrow checker then rules
out conflicting uses, since Profile v2 has no `UnsafeCell`. A `*const` local
used exclusively for `RawPtrKind::FakeForPtrMetadata` + `UnOp::PtrMetadata`
(`isFakePtrMetadataLocalV2`) never incurs a retag in Miri and can never be
dereferenced, reborrowed, cast, offset, or escaped, so exempting it cannot
derive references from raw pointers or access referenced memory through raw
pointers. A body without reference locals creates no references at all. Mixing
references with any other raw-pointer local would let a body derive overlapping
references from raw pointers, or access referenced memory through raw pointers,
so `BodyStaticAdmittedV2` rejects such bodies.

A `Box<P>` local counts as a reference (`tyHasRefV2`). The aliasing models
retag a `Box` like a unique reference, so a body that also had raw-pointer
locals could derive a raw pointer from the box and use it after the box is
moved or through a cast to `*mut P`, which is undefined behavior that
Profile v2 would not detect. The only `Box` dereference cast is therefore
`boxAsRef`, which yields a validated `&P`. A `Vec<T>` local counts as a
reference too: its buffer pointer is `Unique`, and a body reaches the buffer
only through the contracts in `AllocContracts`, which check the buffer on
every use and return references rather than raw pointers. A body owning a
`Vec` or `Box` therefore has no raw-pointer locals through which to read the
model-internal handle bytes, and raw pointers to `Vec` or `Box` handles are
not admitted local types (`isSupportedV2LocalTy`), so no body can derive an
alias of a heap buffer from raw pointers.

This does not cover the aliasing permission of raw-pointer arguments: a
raw-pointer-only body that writes through a `*mut` argument the caller derived
from a live `&T` is undefined behavior that Profile v2 does not detect. Callers
must pass raw pointers whose provenance permits the accesses the body makes,
which receipts record as an assumption.

A source of provenance-carrying function pointers (`bodyHasFnPtrProvSourceV2`)
counts as a reference too. Raw-addressing a function-pointer local, or
dereferencing a raw pointer to a function pointer, is otherwise admitted
(`tyHasPtrOrRefLeafV2` excludes `MirTy.fnPtr`), so integer bits can round-trip
through a function pointer. If the body could also obtain a reified pointer
(reserved symbolic provenance `some 0`, offset `callee + 1`), it could store
that pointer in raw-addressable memory and read the bytes back as an integer,
observing the symbolic body index instead of the address Miri reports. With
no such source, every function pointer a raw-pointer body stores comes from
provenance-free bits. -/
noncomputable def bodyMixesRefsAndRawPtrsV2 (body : Body) : Bool :=
  (tyListHasRefV2 body.locals || bodyHasFnPtrProvSourceV2 body) &&
    bodyHasRawPtrLocalV2 body

/-- Return `true` when the return place (`_0`) or any parameter local
(`_1..=argumentCount`) of `body` is or contains a two-level `&&T` reference.
`BodyStaticAdmittedV2` and `bodyCallAdmittedV2` reject such signatures so
`&&T` exists only as an intra-body local, keeping 1-level entry and return
reference checks complete. -/
noncomputable def bodyHasNestedRefSignatureV2 (body : Body) : Bool :=
  tyListHasNestedRefV2 (body.locals.take (body.argumentCount + 1))

/-! ## Tree Borrows Machine State, Reborrow & Entry Initialization

Profile v3 (`mirProfileVersion = 3`, `MirProfileV3Tb`) overlays Tree Borrows
aliasing state (`MiriTbState`, per-local `TbTagVal` trees, stored `MemPtrTag`
entries, and per-allocation root tags) onto `FrameState` and `MemoryState`
without altering `State` or `FrameState`, keeping Profile v1 and Profile v2
proofs definitionally intact. -/

-- Re-export `TbTypeMeta` (defined in `Trusted.MirAst.Body` for `Body.tbMeta`)
-- under `Trusted.MirSemantics`.
export Trusted.MirAst (TbTypeMeta)

/-- Program-level Tree Borrows metadata overrides indexed by `DefId`. Entries
in `bodyMeta` override the corresponding body's embedded `Body.tbMeta` (used by
differential and negative-control canaries); when `bodyMeta` omits a `DefId`
(including `MirProfileV3Tb`'s `{ bodyMeta := [] }`), execution reads
`Body.tbMeta` directly. -/
structure TbProgramMeta where
  bodyMeta : List (DefId × TbTypeMeta) := []

/-- Lookup `TbTypeMeta` for `defId` in an explicit `progMeta.bodyMeta`
override list, falling back to `fallback` (typically `body.tbMeta`). -/
noncomputable def lookupBodyTbMeta (defId : DefId) (fallback : TbTypeMeta) :
    List (DefId × TbTypeMeta) → TbTypeMeta
  | [] => fallback
  | (d, m) :: rest =>
    if Nat.beq d defId then m else lookupBodyTbMeta defId fallback rest

/-- Lookup `MiriTypeFacts` for `lid`, defaulting to `Freeze + Unpin`. -/
noncomputable def lookupLocalFacts (lid : LocalId) :
    List (LocalId × MiriTypeFacts) → MiriTypeFacts
  | [] => { isFreeze := true }
  | (i, f) :: rest =>
    if Nat.beq i lid then f else lookupLocalFacts lid rest

/-- Lookup `MiriTypeFacts` for field `fieldIdx` of struct `structId`,
defaulting to `Freeze + Unpin`. -/
noncomputable def lookupStructFieldFacts (structId fieldIdx : Nat) :
    List ((Nat × Nat) × MiriTypeFacts) → MiriTypeFacts
  | [] => { isFreeze := true }
  | ((sid, fi), f) :: rest =>
    if Nat.beq sid structId && Nat.beq fi fieldIdx then f
    else lookupStructFieldFacts structId fieldIdx rest

/-- Lookup explicit unsized pointee byte size (e.g. `&dyn Tr`) for `lid`.
Temporary seam superseded by `VTableDesc.size` in the `D3-A`/`D3-B` Join PR. -/
noncomputable def lookupPointeeSize (lid : LocalId) :
    List (LocalId × Nat) → Option Nat
  | [] => none
  | (i, sz) :: rest =>
    if Nat.beq i lid then some sz else lookupPointeeSize lid rest

/-- Stack frame carrying Tree Borrows protector `frameId` and per-local
provenance tag trees parallel to `frame.locals`. -/
structure FrameTb where
  frameId : Nat
  frame : FrameState
  localTags : List TbTagVal

/-- Whole-machine state under Tree Borrows execution (`MirProfileV3Tb`). -/
structure StateTb where
  frames : List FrameTb
  nextFrameId : Nat
  nextTag : Nat
  tbState : MiriTbState
  memTags : List MemPtrTag
  allocRootTags : List (AllocId × Nat)
  callerMem : CallerMemory := ⟨[]⟩
  mem : MemoryState
  exposedTags : List (AllocId × Nat) := []

/-- Initialize local tag slots from explicit pre-reborrowed `argTags`. -/
noncomputable def tbInitCallLocalTags (argCount : Nat)
    (argTags : List TbTagVal) : Nat → List MirTy → List TbTagVal
  | _, [] => []
  | idx, _ :: rest =>
    let tv : TbTagVal :=
      if Nat.beq idx 0 then .none
      else if Nat.ble idx argCount then (getElem? argTags (idx - 1)).getD .none
      else .none
    tv :: tbInitCallLocalTags argCount argTags (idx + 1) rest

/-- Register root `.unique` borrow trees for every allocation in `allocs` not
yet present in `st.tbState.allocTrees`. -/
noncomputable def tbRegisterMissingAllocs (st : StateTb) :
    List Allocation → StateTb
  | [] => st
  | a :: rest =>
    let st1 :=
      match miriFindAllocTree? a.allocId st.tbState.allocTrees with
      | Option.some _ => st
      | Option.none =>
        let rTag := st.nextTag
        { st with
          nextTag := rTag + 1
          tbState := miriInitAllocTree st.tbState a.allocId rTag a.bytes.length
          allocRootTags := (a.allocId, rTag) :: st.allocRootTags }
    tbRegisterMissingAllocs st1 rest

/-- Execute a Tree Borrows memory access `[off, off + size)` on `(aid?, tagOpt)`
matching Miri's `MachineHooks.memory_read`/`memory_write`. No-op on unbacked
ZST pointers (`aid? = none`). -/
noncomputable def tbAccessMem (st : StateTb) (aid? : Option AllocId)
    (tagOpt : Option Nat) (off size : Nat) (kind : MiriAccessKind) :
    Except FaultKind StateTb :=
  match aid? with
  | Option.none => .ok st
  | Option.some aid =>
    match tagOpt with
    | Option.none => .error .undefined
    | Option.some tag =>
      match miriPerformRangedAccess st.tbState aid tag off size kind
          .visitChildrenOfAccessed with
      | .ok tb' => .ok { st with tbState := tb' }
      | .err _ _ => .error .undefined

/-- Byte size covered by a pointee type and optional dynamic length or
`pointeeSizes` metadata. -/
noncomputable def tbPointeeSize (pt : MirTy) (lenOpt ptSizeOpt : Option Nat) : Option Nat :=
  match ptSizeOpt with
  | Option.some sz => Option.some sz
  | Option.none =>
    match pt, lenOpt with
    | .str, Option.some len => Option.some len
    | .slice elem, Option.some len => (layoutOfTyV2 elem).map (fun lay => len * lay.size)
    | _, _ => if isUnsizedTy pt then Option.none else (layoutOfTyV2 pt).map (·.size)

/-- Resolve dynamic pointee byte size for `(traitId, vtId)` from `vtables`,
failing closed with `none` when `vtId` is out of bounds or
`vt.traitId ≠ traitId`. -/
noncomputable def tbDynPointeeSize (vtables : List VTableDesc)
    (traitId vtId : Nat) : Option Nat :=
  match getElem? vtables vtId with
  | Option.none => Option.none
  | Option.some vt =>
    if Nat.beq vt.traitId traitId then Option.some vt.size else Option.none

/-- Effective `MiriTypeFacts` for reborrowing `.ref reqMut pointee` under Tree
Borrows: maps `RetagPermV2.sharedReadWrite` (shared `&dyn Trait`) to
`isFreeze := false` (`MiriPerm.cell`, preventing spurious freezing across a
trait-object boundary) unless `facts.isDynTrait` is already set explicitly by
`TbTypeMeta`. -/
noncomputable def tbDynRetagFacts (reqMut : Mutability) (pointee : MirTy)
    (facts : MiriTypeFacts) : MiriTypeFacts :=
  match retagPermOfRefV2 reqMut pointee with
  | .sharedReadWrite =>
    if facts.isDynTrait then facts
    else { facts with isFreeze := false, isDynTrait := true }
  | .unique | .frozen => facts

/-- Core single-pointer Tree Borrows reborrow helper shared across `&T`,
`&mut T`, `&[T]`, `&dyn Trait`, `Box<T>`, and `Vec<T>`. -/
noncomputable def tbReborrowOnePtr (st : StateTb) (frameIdOpt : Option Nat)
    (mode : MiriRetagMode) (implicitWrites : Bool) (rk : MiriRefKind)
    (isBox : Bool) (p : PtrVal) (tval : TbTagVal) (facts : MiriTypeFacts)
    (sz : Nat) : Except FaultKind (StateTb × TbTagVal) :=
  match p.allocId with
  | Option.none => .ok (st, .ptrTag Option.none)
  | Option.some aid =>
    match tbExtractPtrTag? tval with
    | Option.none => .error .undefined
    | Option.some pTag =>
      let newTag := st.nextTag
      match miriReborrowTagRanged st.mem st.tbState frameIdOpt aid newTag pTag
          rk isBox mode implicitWrites facts p.offsetBytes.toNat sz with
      | .err _ _ => .error .undefined
      | .ok (tb', actualTag) =>
        let nxt := if Nat.beq actualTag newTag then newTag + 1 else st.nextTag
        .ok ({ st with tbState := tb', nextTag := nxt },
          .ptrTag (Option.some actualTag))

/-- True iff `facts` carries only default `MiriTypeFacts` (required on
composite types until per-field `TbTypeMeta` lands). -/
def tbFactsIsDefault (f : MiriTypeFacts) : Bool :=
  f.isFreeze && f.isUnpin && f.isUnsafeUnpin && f.freezeSpans.isEmpty && !f.isDynTrait

mutual
  /-- Structural core of `tbReborrowVal`, recursing strictly on `val : Val`
  (never well-founded recursion, keeping kernel `whnf` fast). -/
  noncomputable def tbReborrowValCore (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool)
      (val : Val) (st : StateTb) (ty : MirTy) (tval : TbTagVal)
      (facts : MiriTypeFacts) (ptSizeOpt : Option Nat) :
      Except FaultKind (StateTb × TbTagVal) :=
    if !tyHasRefV2 ty then .ok (st, tval)
    else
      let badMeta := ptSizeOpt.isSome || !tbFactsIsDefault facts
      match val, ty with
      | .ptr p, .ref reqMut pt | .slicePtr p _, .ref reqMut pt =>
        let lenOpt := match val with | .slicePtr _ len => Option.some len.toNat | _ => Option.none
        match tbPointeeSize pt lenOpt ptSizeOpt with
        | Option.none => .error .unsupported
        | Option.some sz =>
          let rk := if Mutability.beq reqMut .mut then .mutable else .shared
          tbReborrowOnePtr st frameIdOpt mode implicitWrites rk false p tval facts sz
      | .dynPtr p vtId, .ref reqMut (.dynTrait traitId) =>
        match tbDynPointeeSize vtables traitId vtId with
        | Option.none => .error .undefined
        | Option.some vtSz =>
          let szOk := match ptSizeOpt with
            | Option.none => true
            | Option.some explicitSz => Nat.beq explicitSz vtSz
          if !szOk then .error .undefined
          else
            let rk := if Mutability.beq reqMut .mut then .mutable else .shared
            let effFacts := tbDynRetagFacts reqMut (.dynTrait traitId) facts
            tbReborrowOnePtr st frameIdOpt mode implicitWrites rk false p tval effFacts vtSz
      | .boxPtr p optLen, .box pt =>
        match tbPointeeSize pt (optLen.map UInt64.toNat) ptSizeOpt with
        | Option.none => .error .unsupported
        | Option.some sz =>
          tbReborrowOnePtr st frameIdOpt mode implicitWrites .mutable true p tval facts sz
      | .vec _ _ _, .vec _ => if badMeta then .error .unsupported else .ok (st, tval)
      | .optionVal Option.none, .option _ => if badMeta then .error .unsupported else .ok (st, .none)
      | .optionVal (Option.some iv), .option inner =>
        if badMeta then .error .unsupported
        else match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites iv st inner
            (match tval with | .some x => x | _ => .none) facts Option.none with
          | .error k => .error k | .ok (st1, it') => .ok (st1, .some it')
      | .tuple vs, .tuple ts =>
        if badMeta then .error .unsupported
        else match tbReborrowValList vtables sff frameIdOpt mode implicitWrites vs st ts
            (match tval with | .seq x => x | _ => []) facts with
          | .error k => .error k | .ok (st1, tvs') => .ok (st1, .seq tvs')
      | .tuple vs, .struct_ lay ts =>
        if badMeta then .error .unsupported
        else match tbReborrowStructFields vtables sff frameIdOpt mode implicitWrites lay.id 0 vs st ts
            (match tval with | .seq x => x | _ => []) with
          | .error k => .error k | .ok (st1, tvs') => .ok (st1, .seq tvs')
      | .tuple vs, .recAdt id defn =>
        if badMeta then .error .unsupported
        else match unfoldRecV2 id defn with
          | .struct_ lay ts => match tbReborrowStructFields vtables sff frameIdOpt mode implicitWrites
              lay.id 0 vs st ts (match tval with | .seq x => x | _ => []) with
            | .error k => .error k | .ok (st1, tvs') => .ok (st1, .seq tvs')
          | _ => .error .unsupported
      | .array vs, .array elem _ =>
        if badMeta then .error .unsupported
        else match tbReborrowValArray vtables sff frameIdOpt mode implicitWrites vs st elem
            (match tval with | .seq x => x | _ => []) facts with
          | .error k => .error k | .ok (st1, tvs') => .ok (st1, .seq tvs')
      | .adtVal vi pv, .adtEnum _ variants =>
        if badMeta then .error .unsupported
        else match getElem? variants vi with
          | Option.none => .error .unsupported
          | Option.some vTy => match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites pv st vTy
              (match tval with | .some x => x | _ => .none) facts Option.none with
            | .error k => .error k | .ok (st1, pt') => .ok (st1, .some pt')
      | .adtVal vi pv, .recAdt id defn =>
        if badMeta then .error .unsupported
        else match unfoldRecV2 id defn with
          | .adtEnum _ variants => match getElem? variants vi with
            | Option.none => .error .unsupported
            | Option.some vTy => match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites pv st vTy
                (match tval with | .some x => x | _ => .none) facts Option.none with
              | .error k => .error k | .ok (st1, pt') => .ok (st1, .some pt')
          | _ => .error .unsupported
      | _, _ => .error .unsupported

  noncomputable def tbReborrowValList (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool) :
      List Val → StateTb → List MirTy → List TbTagVal → MiriTypeFacts →
        Except FaultKind (StateTb × List TbTagVal)
    | v :: vs, st, t :: ts, tvals, facts =>
      match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites v st t (tvals.headD .none) facts Option.none with
      | .error k => .error k
      | .ok (st1, tv') => match tbReborrowValList vtables sff frameIdOpt mode implicitWrites vs st1 ts tvals.tail facts with
        | .error k => .error k | .ok (st2, rest') => .ok (st2, tv' :: rest')
    | [], st, [], _, _ => .ok (st, [])
    | _, _, _, _, _ => .error .unsupported

  noncomputable def tbReborrowStructFields (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool)
      (structId : Nat) :
      Nat → List Val → StateTb → List MirTy → List TbTagVal →
        Except FaultKind (StateTb × List TbTagVal)
    | idx, v :: vs, st, t :: ts, tvals =>
      let fFacts := lookupStructFieldFacts structId idx sff
      match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites v st t (tvals.headD .none) fFacts Option.none with
      | .error k => .error k
      | .ok (st1, tv') =>
        match tbReborrowStructFields vtables sff frameIdOpt mode implicitWrites structId (idx + 1) vs st1 ts tvals.tail with
        | .error k => .error k | .ok (st2, rest') => .ok (st2, tv' :: rest')
    | _, [], st, [], _ => .ok (st, [])
    | _, _, _, _, _ => .error .unsupported

  noncomputable def tbReborrowValArray (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool) :
      List Val → StateTb → MirTy → List TbTagVal → MiriTypeFacts →
        Except FaultKind (StateTb × List TbTagVal)
    | v :: vs, st, elem, tvals, facts =>
      match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites v st elem (tvals.headD .none) facts Option.none with
      | .error k => .error k
      | .ok (st1, tv') => match tbReborrowValArray vtables sff frameIdOpt mode implicitWrites vs st1 elem tvals.tail facts with
        | .error k => .error k | .ok (st2, rest') => .ok (st2, tv' :: rest')
    | [], st, _, _, _ => .ok (st, [])
end

/-- Perform a Tree Borrows reborrow over `(ty, val, tval)` matching `mode`,
`facts`, optional `vtables` (resolving `VTableDesc.size` and
`RetagPermV2.sharedReadWrite` for `&dyn Trait` / `&mut dyn Trait`), and
optional per-struct-field `sff`. Fast-paths tag-free values via `!tyHasRefV2`,
recurses structurally on `val` into options, tuples, structs, arrays, payload
enums (`.adtEnum`), and recursive ADTs (`.recAdt`), and fails closed with
`.error .unsupported` on any unmatched reference-bearing `(ty, val)` shape. -/
noncomputable def tbReborrowVal (st : StateTb) (frameIdOpt : Option Nat)
    (mode : MiriRetagMode) (implicitWrites : Bool) (ty : MirTy) (val : Val)
    (tval : TbTagVal) (facts : MiriTypeFacts) (ptSizeOpt : Option Nat)
    (vtables : List VTableDesc := [])
    (sff : List ((Nat × Nat) × MiriTypeFacts) := []) :
    Except FaultKind (StateTb × TbTagVal) :=
  if !tyHasRefV2 ty then
    .ok (st, tval)
  else
    tbReborrowValCore vtables sff frameIdOpt mode implicitWrites val st ty tval facts
      ptSizeOpt

mutual
  /-- Field type admitted inside a Profile v3 TB struct:
  - a raw pointer to a heap-handle-free admitted Profile v2 pointee (e.g.
    `WriteBackOnDrop { copy: T, slf: *mut Unalign<T> }`);
  - a reference to a heap-handle-free `Freeze` Profile v2 pointee, a
    sized-no-ref slice, `str`, or a nested struct or payload enum whose fields
    satisfy this predicate in turn (e.g. `InflateStream { state: &mut State }`
    and `State { head: Option<&mut gz_header> }`), never a reference to a
    reference or raw pointer;
  - heap-handle-free Profile v2 owned data;
  - a nested struct, a fixed-size array of structs, or a payload enum of
    payload structs, provided it contains no `.unsafeCell` or `.atomic` and
    its fields satisfy this predicate in turn.

  A reference field is a memory-resident reference: Tree Borrows tracks its
  tag in `memTags` like a raw-pointer field, and `FnEntry` retags of a
  reference to the enclosing aggregate stay shallow (`tbReborrowValCore`
  reborrows only the outer pointer, matching Miri), so caller-side aliasing
  of the nested reference is an assumption
  (`DisclosedGap.callerNestedRefAliasing`).

  Nested aggregates must be `Freeze` because Tree Borrows execution takes
  freeze facts from `TbProgramMeta`, whose missing entries default to
  `isFreeze := true` (`lookupLocalFacts`, `lookupStructFieldFacts`). Profile
  v3 capture lowers `UnsafeCell<T>` to a plain `.struct_`, which this
  predicate cannot tell apart, so capture also refuses nested aggregates
  containing one (`Ty::has_interior_mutability_tb` in `rustc-capture`). By
  induction on the field type, every admitted field is free of `Vec`/`Box`
  handles. -/
  noncomputable def isSupportedTbStructFieldTy : MirTy → Bool
    | .rawPtr _ (.slice elem) => isSizedNoRefV2Ty elem && !tyHasHeapHandleV2 elem
    | .rawPtr _ pt => isSupportedV2PointeeTy pt && !tyHasHeapHandleV2 pt
    | .ref _ (.slice elem) => isSizedNoRefV2Ty elem && !tyHasHeapHandleV2 elem
    | .ref _ .str => true
    | .ref _ (.struct_ l fs) =>
      !tyListContainsUnsafeCellOrAtomic fs &&
        (isSupportedV2PointeeTy (.struct_ l fs) &&
            !tyHasHeapHandleV2 (.struct_ l fs) ||
          isSupportedTbStructFieldListTy fs)
    | .ref _ (.adtEnum l vs) =>
      !tyListContainsUnsafeCellOrAtomic vs &&
        (isSupportedV2PointeeTy (.adtEnum l vs) &&
            !tyHasHeapHandleV2 (.adtEnum l vs) ||
          isSupportedTbVariantListTy vs)
    | .ref _ (.ref _ _) | .ref _ (.rawPtr _ _) => false
    | .ref _ pt =>
      isSupportedV2PointeeTy pt && !tyHasHeapHandleV2 pt &&
        !tyContainsUnsafeCellOrAtomic pt
    | .struct_ l fs =>
      isOwnedDataTyV2 (.struct_ l fs) && !tyHasHeapHandleV2 (.struct_ l fs) ||
        !tyListContainsUnsafeCellOrAtomic fs && isSupportedTbStructFieldListTy fs
    | .array (.struct_ l fs) n =>
      isOwnedDataTyV2 (.array (.struct_ l fs) n) &&
          !tyHasHeapHandleV2 (.array (.struct_ l fs) n) ||
        !tyListContainsUnsafeCellOrAtomic fs && isSupportedTbStructFieldListTy fs
    | .adtEnum l vs =>
      isOwnedDataTyV2 (.adtEnum l vs) && !tyHasHeapHandleV2 (.adtEnum l vs) ||
        !tyListContainsUnsafeCellOrAtomic vs && isSupportedTbVariantListTy vs
    | ty => isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty

  /-- Every type in the list satisfies `isSupportedTbStructFieldTy`. -/
  noncomputable def isSupportedTbStructFieldListTy : List MirTy → Bool
    | [] => true
    | f :: fs =>
      isSupportedTbStructFieldTy f && isSupportedTbStructFieldListTy fs

  /-- Every variant is a payload struct whose fields satisfy
  `isSupportedTbStructFieldTy`. -/
  noncomputable def isSupportedTbVariantListTy : List MirTy → Bool
    | [] => true
    | .struct_ _ fs :: vs =>
      isSupportedTbStructFieldListTy fs && isSupportedTbVariantListTy vs
    | _ :: _ => false
end

/-- Structs whose fields satisfy `isSupportedTbStructFieldTy`. -/
noncomputable def isSupportedTbStructTy : MirTy → Bool
  | .struct_ _ fs => fs.all isSupportedTbStructFieldTy
  | _ => false

/-- Pointee admitted behind a Profile v3 TB reference or raw-pointer local: an
`isSupportedTbStructTy` struct, a payload enum admitted as a TB struct field
(e.g. `Option<&mut T>` lowered to `.adtEnum`), or a raw pointer or reference
admitted as a TB struct field, so a pointer-to-pointer local is exactly two
pointers deep (`*mut *mut T`, `&mut *const T`, `&mut &mut T`). -/
noncomputable def isSupportedTbPointeeTy : MirTy → Bool
  | .rawPtr m pt => isSupportedTbStructFieldTy (.rawPtr m pt)
  | .ref m pt => isSupportedTbStructFieldTy (.ref m pt)
  | .adtEnum l vs => isSupportedTbStructFieldTy (.adtEnum l vs)
  | ty => isSupportedTbStructTy ty

/-- Profile v3 Tree Borrows local type admission: extends
`isSupportedV2LocalTy` with `isSupportedTbStructTy` structs, payload enums
admitted as TB struct fields (such as `Option<&mut T>` and `Option<*mut T>`
lowered to `.adtEnum`), and references and raw pointers to
`isSupportedTbPointeeTy` pointees, which must be heap-handle-free behind a raw
pointer (preserving Profile v2's `Vec`/`Box` handle encapsulation invariant). -/
noncomputable def isSupportedTbLocalTy (ty : MirTy) : Bool :=
  isSupportedV2LocalTy ty ||
    match ty with
    | .struct_ _ _ => isSupportedTbStructTy ty
    | .adtEnum _ _ => isSupportedTbStructFieldTy ty
    | .ref _ pt => isSupportedTbPointeeTy pt
    | .rawPtr _ pt => isSupportedTbPointeeTy pt && !tyHasHeapHandleV2 pt
    | _ => false

/-- A pointee admitted only under Tree Borrows (`isSupportedTbPointeeTy`)
behind a reference that Profile v2 does not already admit as a local, so
Profile v2 references to references (`& &T`) keep `refValidInMem`'s checks
under `refValidInMemTb`. -/
noncomputable def isTbOnlyPointeeTy (reqMut : Mutability) (pointee : MirTy) : Bool :=
  isSupportedTbPointeeTy pointee && !isSupportedV2LocalTy (.ref reqMut pointee)

/-- Check liveness, bounds, optional alignment, and optional mutability of
allocation `aid` at `[off, off + size)`. -/
noncomputable def checkRefAllocTb (m : MemoryState) (aid : AllocId)
    (off size : Nat) (alignLog2? : Option Nat) (reqMut : Mutability) :
    Except FaultKind Allocation :=
  match findAllocation aid m.allocations with
  | Option.none => .error .undefined
  | Option.some a =>
    let alignOk :=
      match alignLog2? with
      | Option.none => true
      | Option.some al => isAligned a off al
    if !a.live || !isInBounds a off size || !alignOk then .error .undefined
    else if Mutability.beq reqMut .mut && Nat.blt 0 size &&
        !Mutability.beq a.mutability .mut then
      .error .undefined
    else .ok a

/-- Return `true` iff `[off, off + sz)` overlaps a `frozen = false` span. -/
noncomputable def tbSpansHaveUnfrozen (off sz : Nat)
    (spans : List MiriFreezeSpan) : Bool :=
  spans.any (fun sp =>
    !sp.frozen && Nat.blt 0 sz && Nat.blt 0 sp.size &&
      Nat.blt off (sp.offset + sp.size) && Nat.blt sp.offset (off + sz))

/-- Return `true` iff `[off, off + sz)` overlaps a `frozen = true` span. -/
noncomputable def tbSpansHaveFrozen (off sz : Nat)
    (spans : List MiriFreezeSpan) : Bool :=
  spans.any (fun sp =>
    sp.frozen && Nat.blt 0 sz && Nat.blt 0 sp.size &&
      Nat.blt off (sp.offset + sp.size) && Nat.blt sp.offset (off + sz))

/-- Validate `count` contiguous `chunkSize`-byte elements from `baseOff`. -/
noncomputable def tbRefArrayChunksValid
    (check : Nat → List AllocByte → Except FaultKind Unit)
    (chunkSize : Nat) :
    Nat → Nat → List AllocByte → Except FaultKind Unit
  | 0, _, _ => .ok ()
  | n + 1, off, bs =>
    match check off (bs.take chunkSize) with
    | .error k => .error k
    | .ok () =>
      tbRefArrayChunksValid check chunkSize n (off + chunkSize)
        (bs.drop chunkSize)

/-- Decode and validate fully-frozen pointee bytes `bs` at type `ty`. -/
noncomputable def tbDecodeOwnedValid (m : MemoryState) (isMut : Bool)
    (visited : List AllocId) (ty : MirTy) (bs : List AllocByte) :
    Except FaultKind Unit :=
  match decodeValV2 profileV2TargetEndian ty bs with
  | .ok (Option.some decVal) => recOwnedValidFromV2 m isMut visited ty decVal
  | .ok Option.none => .error .undefined
  | .error k => .error k

mutual
  /-- Pointee-byte validation under Tree Borrows freeze spans: skips byte
  decoding for `.unsafeCell`, `.atomic`, and every `frozen = false` span,
  while preserving `decodeValV2` + `recOwnedValidFromV2` on frozen spans. -/
  noncomputable def tbRefBytesValidWithSpans (m : MemoryState) (isMut : Bool)
      (visited : List AllocId) (spans : List MiriFreezeSpan)
      (baseOff sz : Nat) : MirTy → List AllocByte → Except FaultKind Unit
    | .unsafeCell _, _ => .ok ()
    | .atomic _, _ => .ok ()
    | .struct_ l fs, bs =>
      if !tbSpansHaveFrozen baseOff sz spans then .ok ()
      else if !tbSpansHaveUnfrozen baseOff sz spans &&
          !tyContainsUnsafeCellOrAtomic (.struct_ l fs) then
        tbDecodeOwnedValid m isMut visited (.struct_ l fs) bs
      else
        tbRefStructFieldsValidWithSpans m isMut visited spans baseOff bs
          l.fieldOffsets fs
    | .array elem len, bs =>
      if !tbSpansHaveFrozen baseOff sz spans then .ok ()
      else if !tbSpansHaveUnfrozen baseOff sz spans &&
          !tyContainsUnsafeCellOrAtomic elem then
        tbDecodeOwnedValid m isMut visited (.array elem len) bs
      else
        match layoutOfTyV2 elem with
        | Option.none => .error .unsupported
        | Option.some eLay =>
          tbRefArrayChunksValid
            (fun off chunk =>
              tbRefBytesValidWithSpans m isMut visited spans off eLay.size
                elem chunk)
            eLay.size len baseOff bs
    | .recAdt id defn, bs =>
      if !tbSpansHaveFrozen baseOff sz spans then .ok ()
      else if !tbSpansHaveUnfrozen baseOff sz spans &&
          !tyContainsUnsafeCellOrAtomic (.recAdt id defn) then
        tbDecodeOwnedValid m isMut visited (.recAdt id defn) bs
      else
        tbRefBytesValidWithSpans m isMut visited spans baseOff sz defn bs
    | ty, bs =>
      if !tbSpansHaveFrozen baseOff sz spans ||
          tbSpansHaveUnfrozen baseOff sz spans ||
          tyContainsUnsafeCellOrAtomic ty then
        .ok ()
      else
        tbDecodeOwnedValid m isMut visited ty bs

  noncomputable def tbRefStructFieldsValidWithSpans (m : MemoryState)
      (isMut : Bool) (visited : List AllocId) (spans : List MiriFreezeSpan)
      (baseOff : Nat) (bs : List AllocByte) :
      List Nat → List MirTy → Except FaultKind Unit
    | [], [] => .ok ()
    | off :: offs, f :: fs =>
      match layoutOfTyV2 f with
      | Option.none => .error .unsupported
      | Option.some fLay =>
        match tbRefBytesValidWithSpans m isMut visited spans (baseOff + off)
            fLay.size f ((bs.drop off).take fLay.size) with
        | .error k => .error k
        | .ok () =>
          tbRefStructFieldsValidWithSpans m isMut visited spans baseOff bs
            offs fs
    | _, _ => .error .unsupported
end

/-- Validate opaque thin-pointer bounds, liveness, alignment, and mutability
without decoding pointee bytes (for `.unsafeCell` and `.atomic`). -/
noncomputable def tbCheckOpaquePtrValid (m : MemoryState)
    (reqMut : Mutability) (lay : LayoutData) (p : PtrVal) :
    Except FaultKind Unit :=
  match p.allocId with
  | Option.none =>
    if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
        !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0
        then
      .error .undefined
    else .ok ()
  | Option.some aid =>
    match checkRefAllocTb m aid p.offsetBytes.toNat lay.size
        (Option.some lay.alignLog2) reqMut with
    | .error k => .error k
    | .ok _ => .ok ()

/-- Validate reference validity under Tree Borrows: delegates `.dynTrait`
pointees to `refValidInMemWithVTables vtables`, accepts synthetic
`pointeeSizes` when `facts.isDynTrait = true`, treats `.unsafeCell` and
`.atomic` bytes as opaque, skips byte decoding on `frozen = false` freeze
spans, accepts `isTbOnlyPointeeTy` structs, payload enums, raw pointers, and
references, and delegates all other pointees to `refValidInMem`.

The check is shallow, like Miri's retag-time validity check: references
stored inside the pointee are decoded but not followed. Entry and return
validity additionally follow them (`tbEntryNestedRefsValid`). -/
noncomputable def refValidInMemTb (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (v : Val) (facts : MiriTypeFacts)
    (ptSizeOpt : Option Nat) (vtables : List VTableDesc := []) :
    Except FaultKind Unit :=
  match pointee with
  | .dynTrait _ => refValidInMemWithVTables vtables m reqMut pointee v
  | _ =>
  if facts.isDynTrait then
    match v, tbPointeeSize pointee Option.none ptSizeOpt with
    | .ptr p, Option.some sz | .slicePtr p _, Option.some sz =>
      match p.allocId with
      | Option.none =>
        if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 sz then
          .error .undefined
        else .ok ()
      | Option.some aid =>
        match checkRefAllocTb m aid p.offsetBytes.toNat sz
            Option.none reqMut with
        | .error k => .error k
        | .ok _ => .ok ()
    | _, _ => refValidInMem m reqMut pointee v
  else match pointee with
  | .unsafeCell _ | .atomic _ =>
    match v, layoutOfTyV2 pointee with
    | .ptr p, Option.some lay => tbCheckOpaquePtrValid m reqMut lay p
    | _, _ => .error .unsupported
  | _ =>
    if (!facts.isFreeze || !facts.freezeSpans.isEmpty) &&
        (isSupportedV2PointeeTy pointee || isOwnedDataTyV2 pointee ||
          isTbOnlyPointeeTy reqMut pointee) then
      match v, layoutOfTyV2 pointee with
      | .ptr p, Option.some lay =>
        match miriNormalizeFreezeSpans lay.size facts with
        | Option.none => .error .undefined
        | Option.some spans =>
          let isMut := Mutability.beq reqMut .mut
          match p.allocId with
          | Option.none =>
            if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
                !Nat.beq
                  (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2))
                  0 then
              .error .undefined
            else
              tbRefBytesValidWithSpans m isMut [] spans 0 lay.size
                pointee []
          | Option.some aid =>
            match checkRefAllocTb m aid p.offsetBytes.toNat lay.size
                (Option.some lay.alignLog2) reqMut with
            | .error k => .error k
            | .ok a =>
              tbRefBytesValidWithSpans m isMut [aid] spans 0 lay.size
                pointee ((a.bytes.drop p.offsetBytes.toNat).take lay.size)
      | _, _ => refValidInMem m reqMut pointee v
    else if !isSupportedV2PointeeTy pointee && !isOwnedDataTyV2 pointee &&
        isTbOnlyPointeeTy reqMut pointee then
      match v, layoutOfTyV2 pointee with
      | .ptr p, Option.some lay =>
        let isMut := Mutability.beq reqMut .mut
        let spans := [{ offset := 0, size := lay.size, frozen := true }]
        let checkBytes (visited : List AllocId) (bs : List AllocByte) :=
          if tyContainsUnsafeCellOrAtomic pointee then
            tbRefBytesValidWithSpans m isMut visited spans 0 lay.size
              pointee bs
          else tbDecodeOwnedValid m isMut visited pointee bs
        match p.allocId with
        | Option.none =>
          if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
              !Nat.beq
                (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2))
                0 then
            .error .undefined
          else checkBytes [] []
        | Option.some aid =>
          match checkRefAllocTb m aid p.offsetBytes.toNat lay.size
              (Option.some lay.alignLog2) reqMut with
          | .error k => .error k
          | .ok a =>
            checkBytes [aid]
              ((a.bytes.drop p.offsetBytes.toNat).take lay.size)
      | _, _ => .error .unsupported
    else refValidInMem m reqMut pointee v

mutual
  noncomputable def refsValidInMemTbCore (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (m : MemoryState) : Val → MirTy → MiriTypeFacts → Except FaultKind Unit
    | v, .ref reqMut pt, facts => refValidInMemTb m reqMut pt v facts Option.none vtables
    | .dynPtr _ vtId, .rawPtr _ (.dynTrait traitId), _ =>
      match tbDynPointeeSize vtables traitId vtId with
      | Option.some _ => .ok () | Option.none => .error .undefined
    | _, .rawPtr _ (.dynTrait _), _ => .error .unsupported
    | .dynMeta vtId, .dynMetadata traitId, _ =>
      match tbDynPointeeSize vtables traitId vtId with
      | Option.some _ => .ok () | Option.none => .error .undefined
    | _, .dynMetadata _, _ => .error .unsupported
    | .optionVal (Option.some iv), .option inner, _ =>
      refsValidInMemTbCore vtables sff m iv inner { isFreeze := true }
    | .optionVal Option.none, .option _, _ => .ok ()
    | v, .vec elem, _ => ownedValidInMem m true (.vec elem) v
    | v, .box pt, _ => ownedValidInMem m true (.box pt) v
    | .tuple vs, .tuple ts, _ => refsValidInMemTbList vtables sff m vs ts
    | .tuple vs, .struct_ lay ts, _ => refsValidInMemTbStructFields vtables sff m lay.id 0 vs ts
    | .array vs, .array elem n, _ =>
      if tyHasHeapHandleV2 elem then ownedValidInMem m true (.array elem n) (.array vs)
      else refsValidInMemTbArray vtables sff m vs elem
    | v, .recAdt id defn, _ => ownedValidInMem m true (.recAdt id defn) v
    | .adtVal vi pv, .adtEnum l vs, _ =>
      -- Payload enums carrying references or raw pointers (`Result<&T, E>`,
      -- or `Option<&mut T>` / `Option<*mut T>` lowered to `.adtEnum` under
      -- Profile v3) validate only the active variant's payload. Owned-data
      -- enums keep the owned-buffer walk, which skips reference leaves.
      if isRefEnumTyV2 (.adtEnum l vs) ||
          (!isOwnedDataTyV2 (.adtEnum l vs) &&
            isSupportedTbStructFieldTy (.adtEnum l vs)) then match getElem? vs vi with
        | Option.some vTy => refsValidInMemTbCore vtables sff m pv vTy { isFreeze := true }
        | Option.none => .error .unsupported
      else ownedValidInMem m true (.adtEnum l vs) (.adtVal vi pv)
    | _, ty, _ => if !tyHasRefV2 ty && !tyHasDynV2 ty then .ok () else .error .unsupported

  noncomputable def refsValidInMemTbList (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (m : MemoryState) : List Val → List MirTy → Except FaultKind Unit
    | v :: vs, t :: ts => match refsValidInMemTbCore vtables sff m v t { isFreeze := true } with
      | .error k => .error k | .ok () => refsValidInMemTbList vtables sff m vs ts
    | [], [] => .ok () | _, _ => .error .unsupported

  noncomputable def refsValidInMemTbStructFields (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (m : MemoryState) (structId : Nat) :
      Nat → List Val → List MirTy → Except FaultKind Unit
    | idx, v :: vs, t :: ts =>
      let fFacts := lookupStructFieldFacts structId idx sff
      match refsValidInMemTbCore vtables sff m v t fFacts with
      | .error k => .error k
      | .ok () => refsValidInMemTbStructFields vtables sff m structId (idx + 1) vs ts
    | _, [], [] => .ok () | _, _, _ => .error .unsupported

  noncomputable def refsValidInMemTbArray (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (m : MemoryState) : List Val → MirTy → Except FaultKind Unit
    | v :: vs, elem => match refsValidInMemTbCore vtables sff m v elem { isFreeze := true } with
      | .error k => .error k | .ok () => refsValidInMemTbArray vtables sff m vs elem
    | [], _ => .ok ()
end

/-- Validate references, heap handles, and `VTableDesc`-backed trait objects /
`DynMetadata` in `v : ty` under Tree Borrows, preserving `.error .unsupported`
vs `.error .undefined` on nested composites and failing closed on non-default
composite metadata. -/
noncomputable def refsValidInMemTb (m : MemoryState) (ty : MirTy) (v : Val)
    (facts : MiriTypeFacts) (ptSizeOpt : Option Nat)
    (vtables : List VTableDesc := [])
    (sff : List ((Nat × Nat) × MiriTypeFacts) := []) : Except FaultKind Unit :=
  if !tyHasRefV2 ty && !tyHasDynV2 ty then .ok ()
  else match ty with
    | .ref reqMut pt => refValidInMemTb m reqMut pt v facts ptSizeOpt vtables
    | .rawPtr _ (.dynTrait traitId) =>
      match v with
      | .dynPtr _ vtId =>
        match tbDynPointeeSize vtables traitId vtId with
        | Option.some _ => .ok () | Option.none => .error .undefined
      | _ => .error .unsupported
    | .dynMetadata traitId =>
      match v with
      | .dynMeta vtId =>
        match tbDynPointeeSize vtables traitId vtId with
        | Option.some _ => .ok () | Option.none => .error .undefined
      | _ => .error .unsupported
    | .box _ =>
      if ptSizeOpt.isSome || facts.isDynTrait then .error .unsupported
      else ownedValidInMem m true ty v
    | _ =>
      if ptSizeOpt.isSome || !tbFactsIsDefault facts then .error .unsupported
      else refsValidInMemTbCore vtables sff m v ty { isFreeze := true }

/-- Decode the pointee of a validated thin reference `v` to `pt` from `m`
(`none` for a provenance-free pointer, which `refValidInMemTb` admits only for
zero-sized pointees). Uninitialized or undecodable pointee bytes are
`.undefined`. -/
noncomputable def tbLoadRefPointee (m : MemoryState) (pt : MirTy) (v : Val) :
    Except FaultKind (Option Val) :=
  match v, layoutOfTyV2 pt with
  | .ptr p, Option.some lay =>
    match p.allocId with
    | Option.none => .ok Option.none
    | Option.some aid =>
      match findAllocation aid m.allocations with
      | Option.none => .error .undefined
      | Option.some a =>
        match decodeValV2 profileV2TargetEndian pt
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
        | .ok (Option.some dv) => .ok (Option.some dv)
        | .ok Option.none => .error .undefined
        | .error k => .error k
  | _, _ => .error .unsupported

mutual
  /-- Reference nesting depth of `ty`: `1 + depth pt` for `.ref _ pt`, the
  maximum over aggregate components, and `0` otherwise. A type whose depth is
  at least `2` stores a reference behind a reference (`&&T`,
  `&mut StructWithRef`). It bounds how often `tbNestedRefsValidAt` follows a
  stored reference, since each step moves to a proper pointee type. -/
  noncomputable def tyRefNestDepthTb : MirTy → Nat
    | .ref _ pt => tyRefNestDepthTb pt + 1
    | .struct_ _ fs | .tuple fs | .adtEnum _ fs => tyListRefNestDepthTb fs
    | .array elem _ => tyRefNestDepthTb elem
    | _ => 0

  noncomputable def tyListRefNestDepthTb : List MirTy → Nat
    | [] => 0
    | t :: ts => Nat.max (tyRefNestDepthTb t) (tyListRefNestDepthTb ts)
end

mutual
  /-- Walk a value `v : ty` structurally on `v`, and at every reference
  (`.ref reqMut pt`) validate it with `refValidInMemTb` (default facts) when
  `validateRefs` holds and, when `pt` stores references in turn, decode the
  pointee (`tbLoadRefPointee`) and hand it to `follow`. Only the active variant
  of a payload enum is inspected. -/
  noncomputable def tbNestedRefsWalk (m : MemoryState) (validateRefs : Bool)
      (follow : MirTy → Val → Except FaultKind Unit) :
      MirTy → Val → Except FaultKind Unit
    | .ref reqMut pt, v =>
      let here : Except FaultKind Unit :=
        if validateRefs then
          refValidInMemTb m reqMut pt v { isFreeze := true } Option.none
        else .ok ()
      match here with
      | .error k => .error k
      | .ok () =>
        if !tyHasRefV2 pt then .ok ()
        else match tbLoadRefPointee m pt v with
          | .error k => .error k
          | .ok Option.none => .ok ()
          | .ok (Option.some dv) => follow pt dv
    | .struct_ _ fs, .tuple vs | .tuple fs, .tuple vs =>
      tbNestedRefsWalkList m validateRefs follow fs vs
    | .array elem _, .array vs => tbNestedRefsWalkArray m validateRefs follow elem vs
    | .adtEnum _ variants, .adtVal vi pv =>
      match getElem? variants vi with
      | Option.some vTy => tbNestedRefsWalk m validateRefs follow vTy pv
      | Option.none => .error .undefined
    | _, _ => .ok ()

  noncomputable def tbNestedRefsWalkList (m : MemoryState) (validateRefs : Bool)
      (follow : MirTy → Val → Except FaultKind Unit) :
      List MirTy → List Val → Except FaultKind Unit
    | t :: ts, v :: vs =>
      match tbNestedRefsWalk m validateRefs follow t v with
      | .error k => .error k
      | .ok () => tbNestedRefsWalkList m validateRefs follow ts vs
    | [], [] => .ok ()
    | _, _ => .error .undefined

  noncomputable def tbNestedRefsWalkArray (m : MemoryState) (validateRefs : Bool)
      (follow : MirTy → Val → Except FaultKind Unit) (elem : MirTy) :
      List Val → Except FaultKind Unit
    | v :: vs =>
      match tbNestedRefsWalk m validateRefs follow elem v with
      | .error k => .error k
      | .ok () => tbNestedRefsWalkArray m validateRefs follow elem vs
    | [] => .ok ()
end

/-- Validate every reference stored in a decoded pointee value `v : ty`, and,
transitively, the references stored in their pointees, following at most
`fuel` references deep (structural on `fuel`). Fuel `tyRefNestDepthTb ty`
always suffices, so cyclic caller pointer graphs (`a.next = &b`,
`b.next = &a`) terminate without being cut short. -/
noncomputable def tbNestedRefsValidAt (m : MemoryState) :
    Nat → MirTy → Val → Except FaultKind Unit
  | 0 => fun _ _ => .error .unsupported
  | fuel + 1 => tbNestedRefsWalk m true (tbNestedRefsValidAt m fuel)

/-- Follow every reference in an entry or return value `v : ty` (whose own
validity `refsValidInMemTb` has already checked) into its pointee, and
validate the references stored there, transitively (`tbNestedRefsValidAt`).

Rust requires a reference to point to a valid value, and the references in
that value are part of it, so `ValidEntryArgsTbWith` assumes them, and
`ValidMirReturnValTbWith` checks them, transitively. This keeps a returned
`&'a &'a T` or `&'a mut StructWithRef<'a>` from carrying a reference into a
deallocated callee frame. Execution itself retags and validates only the
outer reference (`tbRetagParamsLoop`, `refValidInMemTb`), matching Miri. -/
noncomputable def tbEntryNestedRefsValid (m : MemoryState) (ty : MirTy)
    (v : Val) : Except FaultKind Unit :=
  tbNestedRefsWalk m false (tbNestedRefsValidAt m (tyRefNestDepthTb ty)) ty v

/-- Validate entry/return references under Tree Borrows, following references
stored behind references (`tbEntryNestedRefsValid`). -/
noncomputable def entryRefsValidTb (tmeta : TbTypeMeta) (m : MemoryState)
    (idx : Nat) (tys : List MirTy) (vs : List Val)
    (vtables : List VTableDesc := []) : Bool :=
  match tys, vs with
  | ty :: tys, v :: vs =>
    let okHere := match refsValidInMemTb m ty v (lookupLocalFacts idx tmeta.localFacts)
        (lookupPointeeSize idx tmeta.pointeeSizes) vtables tmeta.structFieldFacts with
      | .ok () =>
        if Nat.ble (tyRefNestDepthTb ty) 1 then true
        else match tbEntryNestedRefsValid m ty v with
          | .ok () => true | .error _ => false
      | .error _ => false
    okHere && entryRefsValidTb tmeta m (idx + 1) tys vs vtables
  | [], [] => true | _, _ => false

/-- Extract mutable/shared access spans for `spansPairwiseDisjoint` under Tree
Borrows. Shared `&UnsafeCell<T>` and `&dyn Trait`
(`RetagPermV2.sharedReadWrite`) overlap is permitted by `spanDisjoint`, while
`&mut UnsafeCell<T>` and `&mut dyn Trait` stay pairwise disjoint; only `!Unpin`
(`!(facts.isUnpin && facts.isUnsafeUnpin)`) exempts mutable spans while
retaining shared spans so they still conflict with `Unpin` `&mut` parameters.
-/
noncomputable def tbEntryValueSpans (tmeta : TbTypeMeta) (m : MemoryState)
    (idx : Nat) (tys : List MirTy) (vs : List Val)
    (vtables : List VTableDesc := []) :
    List (Bool × AllocId × Nat × Nat) :=
  match tys, vs with
  | ty :: tys, v :: vs =>
    let facts := lookupLocalFacts idx tmeta.localFacts
    let spans := match ty, v, lookupPointeeSize idx tmeta.pointeeSizes with
      | .ref reqMut _, .ptr p, Option.some sz | .ref reqMut _, .slicePtr p _, Option.some sz =>
        match p.allocId with
        | Option.some aid => [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat, sz)]
        | Option.none => []
      | _, _, _ => valueAccessSpansWithVTables vtables m ty v
    let here := if facts.isUnpin && facts.isUnsafeUnpin then spans else spans.filter (fun s => !s.1)
    here ++ tbEntryValueSpans tmeta m (idx + 1) tys vs vtables
  | _, _ => []

/-- Retag all call/entry arguments `[1..=argCount]` under `frameIdOpt` with
`.fnEntry` protectors using `tmeta` and `vtables`. -/
noncomputable def tbRetagParamsLoop (tmeta : TbTypeMeta) (st : StateTb)
    (frameIdOpt : Option Nat) (idx : Nat)
    (tys : List MirTy) (vs : List Val) (tvs : List TbTagVal)
    (vtables : List VTableDesc := []) :
    Except FaultKind (StateTb × List TbTagVal) :=
  match tys, vs, tvs with
  | ty :: tys, v :: vs, tv :: tvs =>
    match tbReborrowVal st frameIdOpt .fnEntry tmeta.implicitWrites ty v tv
        (lookupLocalFacts idx tmeta.localFacts) (lookupPointeeSize idx tmeta.pointeeSizes)
        vtables tmeta.structFieldFacts with
    | .error k => .error k
    | .ok (st1, tv') => match tbRetagParamsLoop tmeta st1 frameIdOpt (idx + 1) tys vs tvs vtables with
      | .error k => .error k | .ok (st2, rest') => .ok (st2, tv' :: rest')
  | [], [], [] => .ok (st, []) | _, _, _ => .error .unsupported

/-- `Some` payload byte offset inside `Option<inner>`, matching
`encodeValV2`/`decodeValV2` (`0` for niche refs/`Box`/`Vec` including ZST
elements, `2^align` for direct-tag payloads). -/
noncomputable def tbOptionSomeOffset : MirTy → Option Nat
  | .ref _ _ | .box _ | .vec _ => Option.some 0
  | .bool | .unit => Option.none
  | inner =>
    if !isOptionPayloadSupportedV2 inner then Option.none
    else (layoutOfTyV2 inner).map (fun lay => Nat.pow 2 lay.alignLog2)

/-- Seed `memTags` across `rem` consecutive elements of a caller-supplied
slice or `Vec` buffer at `(aid, off)`. -/
noncomputable def tbSeedEntrySliceElems
    (seedOne : AllocId → Nat → MirTy → List MemPtrTag → List MemPtrTag)
    (aid : AllocId) (elem : MirTy) (elemSize : Nat) :
    Nat → Nat → List MemPtrTag → List MemPtrTag
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    let acc1 := seedOne aid off elem acc
    tbSeedEntrySliceElems seedOne aid elem elemSize rem (off + elemSize) acc1

mutual
  /-- Record root-stamped `MemPtrTag` entries for provenance-bearing raw
  pointers, references, and heap handles (`Box`/`Vec`) inside a decoded
  caller-supplied pointee at `(aid, baseOff)`, invoking `seedNested` into the
  pointees of stored references and inner owned heap allocations when their
  pointee/element types carry references, pointers, or handles. Only the
  active variant of a payload enum is inspected. -/
  noncomputable def tbSeedPointeePtrTags (roots : List (AllocId × Nat))
      (seedNested : AllocId → Nat → MirTy → List MemPtrTag → List MemPtrTag)
      (aid baseOff : Nat) (val : Val) (ty : MirTy) (acc : List MemPtrTag) :
      List MemPtrTag :=
    let seedSlice (elem : MirTy) (p : PtrVal) (len : UInt64) (accIn : List MemPtrTag) :=
      if tyHasRawPtrTb elem || tyHasHeapHandleV2 elem then
        match p.allocId, layoutOfTyV2 elem with
        | Option.some tAid, Option.some lay =>
          tbSeedEntrySliceElems seedNested tAid elem lay.size len.toNat p.offsetBytes.toNat accIn
        | _, _ => accIn
      else accIn
    let stampRoot (targetAid : AllocId) (off : Nat) (accIn : List MemPtrTag) :=
      match tbLookupRootTag targetAid roots with
      | Option.some t => { allocId := aid, byteOffset := off, tag := t } :: accIn
      | Option.none => accIn
    match val, ty with
    | .ptr p, .rawPtr _ _ | .slicePtr p _, .rawPtr _ _ | .dynPtr p _, .rawPtr _ _ =>
      match p.allocId with
      | Option.some targetAid => stampRoot targetAid baseOff acc
      | Option.none => acc
    -- A reference stored in the pointee (`InflateStream.state: &mut State`)
    -- gets its target's root tag, like a raw pointer, and its own pointee is
    -- seeded in turn when it stores references, raw pointers, or handles, so
    -- `(*(*strm).state).head` resolves a tag at every level.
    | .ptr p, .ref _ pt =>
      match p.allocId with
      | Option.none => acc
      | Option.some targetAid =>
        let acc1 := stampRoot targetAid baseOff acc
        if tyHasRefV2 pt || tyHasRawPtrTb pt || tyHasHeapHandleV2 pt then
          seedNested targetAid p.offsetBytes.toNat pt acc1
        else acc1
    | .slicePtr p _, .ref _ _ =>
      match p.allocId with
      | Option.some targetAid => stampRoot targetAid baseOff acc
      | Option.none => acc
    | .boxPtr p optLen, .box pt =>
      match p.allocId with
      | Option.none => acc
      | Option.some targetAid =>
        let acc1 := stampRoot targetAid baseOff acc
        match pt, optLen with
        | .slice elem, Option.some len => seedSlice elem p len acc1
        | _, _ =>
          if tyHasRawPtrTb pt || tyHasHeapHandleV2 pt then
            seedNested targetAid p.offsetBytes.toNat pt acc1
          else acc1
    | .vec p _ len, .vec elem =>
      match p.allocId with
      | Option.none => acc
      | Option.some targetAid => seedSlice elem p len (stampRoot targetAid (baseOff + vecPtrOffsetV2) acc)
    | .tuple vs, .struct_ l fs =>
      tbSeedPointeeFieldTags roots seedNested aid baseOff vs fs l.fieldOffsets acc
    | .tuple vs, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .struct_ l fs => tbSeedPointeeFieldTags roots seedNested aid baseOff vs fs l.fieldOffsets acc
      | _ => acc
    | .array vs, .array elem _ =>
      match layoutOfTyV2 elem with
      | Option.some lay => tbSeedPointeeArrayTags roots seedNested aid baseOff elem lay.size vs acc
      | Option.none => acc
    | .optionVal (Option.some iv), .option inner =>
      match tbOptionSomeOffset inner with
      | Option.some someOff => tbSeedPointeePtrTags roots seedNested aid (baseOff + someOff) iv inner acc
      | Option.none => acc
    | .adtVal vi pv, .adtEnum _ vs =>
      match getElem? vs vi with
      | Option.some vTy => tbSeedPointeePtrTags roots seedNested aid baseOff pv vTy acc
      | Option.none => acc
    | .adtVal vi pv, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .adtEnum _ vs =>
        match getElem? vs vi with
        | Option.some vTy => tbSeedPointeePtrTags roots seedNested aid baseOff pv vTy acc
        | Option.none => acc
      | _ => acc
    | _, _ => acc

  noncomputable def tbSeedPointeeFieldTags (roots : List (AllocId × Nat))
      (seedNested : AllocId → Nat → MirTy → List MemPtrTag → List MemPtrTag)
      (aid baseOff : Nat) :
      List Val → List MirTy → List Nat → List MemPtrTag → List MemPtrTag
    | v :: vs, f :: fs, off :: offs, acc =>
      tbSeedPointeeFieldTags roots seedNested aid baseOff vs fs offs
        (tbSeedPointeePtrTags roots seedNested aid (baseOff + off) v f acc)
    | _, _, _, acc => acc

  noncomputable def tbSeedPointeeArrayTags (roots : List (AllocId × Nat))
      (seedNested : AllocId → Nat → MirTy → List MemPtrTag → List MemPtrTag)
      (aid baseOff : Nat) (elem : MirTy) (elemSize : Nat) :
      List Val → List MemPtrTag → List MemPtrTag
    | v :: vs, acc =>
      tbSeedPointeeArrayTags roots seedNested aid (baseOff + elemSize) elem
        elemSize vs
        (tbSeedPointeePtrTags roots seedNested aid baseOff v elem acc)
    | [], acc => acc
end

/-- Decode one entry pointee at `(aid, off)` with fuel `fuel` (matching
`recOwnedValidAtV2`) and seed root-stamped `MemPtrTag` entries for raw
pointers, stored references, and nested `Box`/`Vec` heap handles inside `pt`.
`visited` holds the pointee locations already entered on the current path, so
a cyclic caller pointer graph (`a.next = &b`, `b.next = &a`) is entered once
per path rather than until the fuel runs out. Skipping a location only omits
tags, and a dereference through a pointer slot without a tag faults
(`tbLookupMemTag`), so the cut can never grant access. -/
noncomputable def tbSeedDecodedPointeeAt (roots : List (AllocId × Nat))
    (m : MemoryState) :
    Nat → List (AllocId × Nat) → AllocId → Nat → MirTy → List MemPtrTag →
      List MemPtrTag
  | 0, _, _, _, _, acc => acc
  | fuel + 1, visited, aid, off, pt, acc =>
    if visited.any (fun x => Nat.beq x.1 aid && Nat.beq x.2 off) then acc
    else
      match layoutOfTyV2 pt, findAllocation aid m.allocations with
      | Option.some lay, Option.some a =>
        let sliceBytes := (a.bytes.drop off).take lay.size
        match decodeValV2 profileV2TargetEndian pt sliceBytes with
        | .ok (Option.some decVal) =>
          tbSeedPointeePtrTags roots
            (tbSeedDecodedPointeeAt roots m fuel ((aid, off) :: visited))
            aid off decVal pt acc
        | _ => acc
      | _, _ => acc

mutual
  /-- Seed `memTags` for a caller-supplied entry argument value `(val, ty)`,
  covering `.ref`/`.rawPtr` pointees (including pointees that store
  references, such as `&mut StructWithRef`), slices, `VTableDesc` concrete
  trait-object pointees, owned `.box`/`.vec` heap allocations, and composite
  entry values.

  Stored references get their target allocation's root tag, not a tag
  derived from the caller's own borrow of them, so the body may use them
  with the caller's full permission: caller-side aliasing of references
  behind references is assumed (`DisclosedGap.callerNestedRefAliasing`), as
  it is for raw pointers (`DisclosedGap.callerRawPtrAliasing`). -/
  noncomputable def tbSeedEntryValMemTags (vtables : List VTableDesc)
      (roots : List (AllocId × Nat)) (m : MemoryState) (fuel : Nat)
      (val : Val) (ty : MirTy) (acc : List MemPtrTag) : List MemPtrTag :=
    let seedOne := tbSeedDecodedPointeeAt roots m fuel []
    let seedSlice (elem : MirTy) (p : PtrVal) (len : UInt64) :=
      if tyHasRawPtrTb elem || tyHasHeapHandleV2 elem then
        match p.allocId, layoutOfTyV2 elem with
        | Option.some aid, Option.some lay =>
          tbSeedEntrySliceElems seedOne aid elem lay.size len.toNat p.offsetBytes.toNat acc
        | _, _ => acc
      else acc
    match val, ty with
    | .ptr p, .ref _ pt | .ptr p, .rawPtr _ pt =>
      if tyHasRefV2 pt || tyHasRawPtrTb pt || tyHasHeapHandleV2 pt then
        match p.allocId with | Option.some aid => seedOne aid p.offsetBytes.toNat pt acc | Option.none => acc
      else acc
    | .dynPtr p vtId, .ref _ (.dynTrait tid) | .dynPtr p vtId, .rawPtr _ (.dynTrait tid) =>
      match getElem? vtables vtId with
      | Option.some vt =>
        if Nat.beq vt.traitId tid && (tyHasRawPtrTb vt.concreteTy || tyHasHeapHandleV2 vt.concreteTy) then
          match p.allocId with
          | Option.some aid => seedOne aid p.offsetBytes.toNat vt.concreteTy acc
          | Option.none => acc
        else acc
      | Option.none => acc
    | .slicePtr p len, .ref _ (.slice elem) | .slicePtr p len, .rawPtr _ (.slice elem)
    | .vec p _ len, .vec elem => seedSlice elem p len
    | .boxPtr p optLen, .box pt =>
      match p.allocId, pt, optLen with
      | Option.some _, .slice elem, Option.some len => seedSlice elem p len
      | Option.some aid, _, _ =>
        if tyHasRawPtrTb pt || tyHasHeapHandleV2 pt then seedOne aid p.offsetBytes.toNat pt acc else acc
      | Option.none, _, _ => acc
    | .optionVal (Option.some iv), .option inner => tbSeedEntryValMemTags vtables roots m fuel iv inner acc
    | .tuple vs, .tuple ts | .tuple vs, .struct_ _ ts => tbSeedEntryMemTagsList vtables roots m fuel vs ts acc
    | .tuple vs, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .struct_ _ ts => tbSeedEntryMemTagsList vtables roots m fuel vs ts acc
      | _ => acc
    | .array vs, .array elem _ => tbSeedEntryMemTagsArray vtables roots m fuel elem vs acc
    | .adtVal vi pv, .adtEnum _ vs =>
      match getElem? vs vi with
      | Option.some vTy => tbSeedEntryValMemTags vtables roots m fuel pv vTy acc
      | Option.none => acc
    | .adtVal vi pv, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .adtEnum _ vs =>
        match getElem? vs vi with
        | Option.some vTy => tbSeedEntryValMemTags vtables roots m fuel pv vTy acc
        | Option.none => acc
      | _ => acc
    | _, _ => acc

  noncomputable def tbSeedEntryMemTagsList (vtables : List VTableDesc)
      (roots : List (AllocId × Nat)) (m : MemoryState) (fuel : Nat) :
      List Val → List MirTy → List MemPtrTag → List MemPtrTag
    | v :: vs, ty :: tys, acc =>
      tbSeedEntryMemTagsList vtables roots m fuel vs tys
        (tbSeedEntryValMemTags vtables roots m fuel v ty acc)
    | _, _, acc => acc

  noncomputable def tbSeedEntryMemTagsArray (vtables : List VTableDesc)
      (roots : List (AllocId × Nat)) (m : MemoryState) (fuel : Nat) (elem : MirTy) :
      List Val → List MemPtrTag → List MemPtrTag
    | v :: vs, acc =>
      tbSeedEntryMemTagsArray vtables roots m fuel elem vs
        (tbSeedEntryValMemTags vtables roots m fuel v elem acc)
    | [], acc => acc
end

/-- Seed `memTags` for caller-supplied entry parameters whose pointees or
owned heap buffers contain raw pointers or heap handles (e.g.
`&mut WriteBackOnDrop`, `*mut WriteBackOnDrop`, `&Box<T>`, `Box<Box<T>>`),
stamping each provenance-bearing pointer with its target allocation's root
tag. -/
noncomputable def tbSeedEntryMemTags (roots : List (AllocId × Nat))
    (m : MemoryState) (tys : List MirTy) (vs : List Val)
    (acc : List MemPtrTag) (vtables : List VTableDesc := []) : List MemPtrTag :=
  tbSeedEntryMemTagsList vtables roots m (m.allocations.length + 2) vs tys acc

/-- Entry state initialization under Tree Borrows (`mirProfileVersion = 3`):
registers root borrow trees for caller allocations, seeds `memTags` for
raw-pointer-bearing entry struct pointees, opens root `FnEntry` frame
`frameId := 1`, stamps caller pointers, and retags entry parameters respecting
`TbProgramMeta` and `p.vtables`. -/
noncomputable def initStateTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) : Except FaultKind StateTb :=
  if !Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 3 then
    .error .unsupported
  else if !validCallerMemory q.callerMem then
    .error .unsupported
  else
    match getElem? p.bodies p.entryDefId with
    | Option.none => .error .unsupported
    | Option.some body =>
      if body.isExternal || body.basicBlocks.isEmpty ||
          !Nat.blt body.argumentCount body.locals.length ||
          !storageAnnotationsInBounds body ||
          !discriminantTypesValidV2 body ||
          !castTypesValid body ||
          !assertConditionTypesValid body ||
          !body.locals.all isSupportedTbLocalTy ||
          bodyMixesHeapHandleAndRawPtrTb body then
        .error .unsupported
      else if !((p.vtables.isEmpty && body.vtables.isEmpty) ||
            vtableDescListBeq body.vtables p.vtables) ||
          (bodyHasRawPtrLocalTb body && vtablesHaveHeapHandleTb p.vtables) then
        .error .unsupported
      else
        let paramTys := (body.locals.drop 1).take body.argumentCount
        if !checkArgsMatchV2 q.args paramTys then .error .unsupported
        else
          let tbEntryMem := entryMemoryForArgsV2 q.callerMem paramTys q.args
          let entryMeta := lookupBodyTbMeta p.entryDefId body.tbMeta progMeta.bodyMeta
          if !entryRefsValidTb entryMeta tbEntryMem 1 paramTys q.args p.vtables then
            .error .undefined
          else if (entryMeta.implicitWrites ||
              paramTys.any (fun t => tyHasHeapHandleV2 t || tyHasNestedHeapHandleV2 t) ||
              (tyListHasDynV2 paramTys && vtablesHaveHeapHandleTb p.vtables)) &&
              !spansPairwiseDisjoint
                (tbEntryValueSpans entryMeta tbEntryMem 1 paramTys q.args p.vtables) then
            .error .undefined
          else
            let baseSt : StateTb :=
              { frames := [], nextFrameId := 1, nextTag := 1,
                tbState := { frames := [], allocTrees := [] }, memTags := [],
                allocRootTags := [], callerMem := q.callerMem, mem := tbEntryMem }
            let stAllocs := tbRegisterMissingAllocs baseSt tbEntryMem.allocations
            let seededTags := tbSeedEntryMemTags stAllocs.allocRootTags tbEntryMem paramTys q.args [] p.vtables
            match miriBeginFrame stAllocs.tbState 1 with
            | .err _ _ => .error .undefined
            | .ok tbBegin =>
              let stFrame : StateTb :=
                { stAllocs with nextFrameId := 2, tbState := tbBegin, memTags := seededTags }
              let rawArgTags := q.args.map (tbStampValFromRoots stFrame.allocRootTags)
              match tbRetagParamsLoop entryMeta stFrame (Option.some 1) 1 paramTys q.args rawArgTags p.vtables with
              | .error k => .error k
              | .ok (stRetagged, argTags') =>
                let locals := initLocalsLoop body q.args 0 body.locals
                let lTags := tbInitCallLocalTags body.argumentCount argTags' 0 body.locals
                let rootFrame : FrameState :=
                  { defId := p.entryDefId, blockIdx := 0, stmtIdx := 0, locals := locals }
                .ok { stRetagged with frames := [{ frameId := 1, frame := rootFrame, localTags := lTags }] }


mutual
  /-- Record pointer tags from `(val, tval)` of type `ty` at `(aid, baseOff)`.
  -/
  noncomputable def tbRecordValTags (aid baseOff : Nat) (ty : MirTy)
      (val : Val) (tval : TbTagVal) (tags : List MemPtrTag) : List MemPtrTag :=
    match val, ty with
    | _, .ref _ _ | _, .rawPtr _ _ | _, .box _ =>
      match tval with
      | .ptrTag (Option.some t) => { allocId := aid, byteOffset := baseOff, tag := t } :: tags
      | _ => tags
    | _, .vec _ =>
      match tval with
      | .ptrTag (Option.some t) =>
        { allocId := aid, byteOffset := baseOff + vecPtrOffsetV2, tag := t } :: tags
      | _ => tags
    | .tuple vs, .struct_ l fs =>
      match tval with
      | .seq ts => tbRecordFieldTags aid baseOff vs fs l.fieldOffsets ts tags
      | _ => tags
    | .tuple vs, .recAdt id defn =>
      match unfoldRecV2 id defn, tval with
      | .struct_ l fs, .seq ts => tbRecordFieldTags aid baseOff vs fs l.fieldOffsets ts tags
      | _, _ => tags
    | .array vs, .array elem _ =>
      match tval, layoutOfTyV2 elem with
      | .seq ts, Option.some elemLay => tbRecordArrayTags aid baseOff elem elemLay.size vs ts tags
      | _, _ => tags
    | .optionVal (Option.some iv), .option inner =>
      match tval, tbOptionSomeOffset inner with
      | .some it, Option.some someOff => tbRecordValTags aid (baseOff + someOff) inner iv it tags
      | _, _ => tags
    | .adtVal vi pv, .adtEnum _ vs =>
      match tval, getElem? vs vi with
      | .some it, Option.some vTy => tbRecordValTags aid baseOff vTy pv it tags
      | _, _ => tags
    | .adtVal vi pv, .recAdt id defn =>
      match unfoldRecV2 id defn, tval with
      | .adtEnum _ vs, .some it =>
        match getElem? vs vi with
        | Option.some vTy => tbRecordValTags aid baseOff vTy pv it tags
        | Option.none => tags
      | _, _ => tags
    | _, _ => tags

  noncomputable def tbRecordFieldTags (aid baseOff : Nat) :
      List Val → List MirTy → List Nat → List TbTagVal →
        List MemPtrTag → List MemPtrTag
    | v :: vs, f :: fs, off :: offs, t :: ts, tags =>
      tbRecordFieldTags aid baseOff vs fs offs ts
        (tbRecordValTags aid (baseOff + off) f v t tags)
    | _, _, _, _, tags => tags

  noncomputable def tbRecordArrayTags (aid baseOff : Nat) (elem : MirTy)
      (elemSize : Nat) :
      List Val → List TbTagVal → List MemPtrTag → List MemPtrTag
    | v :: vs, t :: ts, tags =>
      tbRecordArrayTags aid (baseOff + elemSize) elem elemSize vs ts
        (tbRecordValTags aid baseOff elem v t tags)
    | _, _, tags => tags
end

mutual
  /-- Reconstruct `TbTagVal` for decoded `val` of type `ty` at `(aid, baseOff)`
  from `memTags`. -/
  noncomputable def tbReadValTags (aid baseOff : Nat) (ty : MirTy) (val : Val)
      (tags : List MemPtrTag) : TbTagVal :=
    match val, ty with
    | _, .ref _ _ | _, .rawPtr _ _ | _, .box _ => .ptrTag (tbLookupMemTag aid baseOff tags)
    | _, .vec _ => .ptrTag (tbLookupMemTag aid (baseOff + vecPtrOffsetV2) tags)
    | .tuple vs, .struct_ l fs => .seq (tbReadFieldTags aid baseOff vs fs l.fieldOffsets tags)
    | .tuple vs, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .struct_ l fs => .seq (tbReadFieldTags aid baseOff vs fs l.fieldOffsets tags)
      | _ => .none
    | .array vs, .array elem _ =>
      match layoutOfTyV2 elem with
      | Option.some elemLay => .seq (tbReadArrayTags aid baseOff elem elemLay.size vs tags)
      | Option.none => .none
    | .optionVal (Option.some iv), .option inner =>
      match tbOptionSomeOffset inner with
      | Option.some someOff => .some (tbReadValTags aid (baseOff + someOff) inner iv tags)
      | Option.none => .none
    | .adtVal vi pv, .adtEnum _ vs =>
      match getElem? vs vi with
      | Option.some vTy => .some (tbReadValTags aid baseOff vTy pv tags)
      | Option.none => .none
    | .adtVal vi pv, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .adtEnum _ vs =>
        match getElem? vs vi with
        | Option.some vTy => .some (tbReadValTags aid baseOff vTy pv tags)
        | Option.none => .none
      | _ => .none
    | _, _ => .none

  noncomputable def tbReadFieldTags (aid baseOff : Nat) :
      List Val → List MirTy → List Nat → List MemPtrTag → List TbTagVal
    | v :: vs, f :: fs, off :: offs, tags =>
      tbReadValTags aid (baseOff + off) f v tags ::
        tbReadFieldTags aid baseOff vs fs offs tags
    | _, _, _, _ => []

  noncomputable def tbReadArrayTags (aid baseOff : Nat) (elem : MirTy)
      (elemSize : Nat) : List Val → List MemPtrTag → List TbTagVal
    | v :: vs, tags =>
      tbReadValTags aid baseOff elem v tags ::
        tbReadArrayTags aid (baseOff + elemSize) elem elemSize vs tags
    | _, _ => []
end


/-- Whether every byte in `bs` carries no pointer provenance
(`OFFSET_IS_ADDR = false` CTFE check for non-pointer scalar/length words). -/
noncomputable def tbBytesHaveNoProv (bs : List AllocByte) : Bool :=
  bs.all (fun b => match b with | .init _ (Option.some _) => false | _ => true)

mutual
  /-- Check CTFE `OFFSET_IS_ADDR = false` provenance rule (`Bytes.lean:210`) on
  bytes decoded as `(ty, val)`: non-pointer scalar, discriminant, `Vec`
  capacity/length, and fat-pointer length bytes must carry no provenance. -/
  noncomputable def tbValBytesProvOk (bytes : List AllocByte) (val : Val)
      (ty : MirTy) : Bool :=
    if !tyHasRefV2 ty && !tyHasRawPtrTb ty && !tyHasDynV2 ty && !tyHasFnPtrV2 ty then
      tbBytesHaveNoProv bytes
    else
      match val, ty with
      | .slicePtr _ _, .ref _ _ | .slicePtr _ _, .rawPtr _ _
      | .boxPtr _ (Option.some _), .box _ =>
        tbBytesHaveNoProv ((bytes.drop 8).take 8)
      | .dynPtr _ _, .ref _ (.dynTrait _) | .dynPtr _ _, .rawPtr _ (.dynTrait _)
      | .dynMeta _, .dynMetadata _ =>
        true
      | .ptr _, .ref _ _ | .ptr _, .rawPtr _ _ | .ptr _, .fnPtr _
      | .boxPtr _ Option.none, .box _ =>
        true
      | .tuple vs, .tuple fs => tbTupleBytesProvOk bytes 0 vs fs
      | .vec _ _ _, .vec _ =>
        tbBytesHaveNoProv (bytes.take 8) && tbBytesHaveNoProv ((bytes.drop vecLenOffsetV2).take 8)
      | .tuple vs, .struct_ l fs => tbFieldBytesProvOk bytes vs fs l.fieldOffsets
      | .tuple vs, .recAdt id defn =>
        match unfoldRecV2 id defn with
        | .struct_ l fs => tbFieldBytesProvOk bytes vs fs l.fieldOffsets
        | _ => false
      | .array vs, .array elem _ =>
        match layoutOfTyV2 elem with
        | Option.some lay => tbArrayBytesProvOk bytes 0 elem lay.size vs
        | Option.none => false
      | .optionVal Option.none, .option inner =>
        match inner with
        | .ref _ _ | .box _ | .vec _ => tbBytesHaveNoProv (bytes.take 8)
        | _ =>
          match tbOptionSomeOffset inner with
          | Option.some someOff => tbBytesHaveNoProv (bytes.take someOff)
          | Option.none => tbBytesHaveNoProv bytes
      | .optionVal (Option.some iv), .option inner =>
        match tbOptionSomeOffset inner, layoutOfTyV2 inner with
        | Option.some someOff, Option.some lay =>
          (Nat.beq someOff 0 || tbBytesHaveNoProv (bytes.take someOff)) &&
            tbValBytesProvOk ((bytes.drop someOff).take lay.size) iv inner
        | _, _ => false
      | .adtVal vi pv, .adtEnum l vs =>
        match getElem? vs vi with
        | Option.some vTy =>
          (!adtVariantTaggedV2 l vi ||
            tbBytesHaveNoProv ((bytes.drop l.tagOffset).take (intLayout l.tagWidth).size)) &&
            tbValBytesProvOk bytes pv vTy
        | Option.none => false
      | .adtVal vi pv, .recAdt id defn =>
        match unfoldRecV2 id defn with
        | .adtEnum l vs =>
          match getElem? vs vi with
          | Option.some vTy =>
            (!adtVariantTaggedV2 l vi ||
              tbBytesHaveNoProv ((bytes.drop l.tagOffset).take (intLayout l.tagWidth).size)) &&
              tbValBytesProvOk bytes pv vTy
          | Option.none => false
        | _ => false
      | _, _ => tbBytesHaveNoProv bytes

  noncomputable def tbFieldBytesProvOk (bytes : List AllocByte) :
      List Val → List MirTy → List Nat → Bool
    | v :: vs, f :: fs, off :: offs =>
      match layoutOfTyV2 f with
      | Option.some lay =>
        tbValBytesProvOk ((bytes.drop off).take lay.size) v f &&
          tbFieldBytesProvOk bytes vs fs offs
      | Option.none => false
    | [], [], _ => true
    | _, _, _ => false

  noncomputable def tbArrayBytesProvOk (bytes : List AllocByte) (off : Nat)
      (elem : MirTy) (elemSize : Nat) : List Val → Bool
    | v :: vs =>
      tbValBytesProvOk ((bytes.drop off).take elemSize) v elem &&
        tbArrayBytesProvOk bytes (off + elemSize) elem elemSize vs
    | [] => true

  noncomputable def tbTupleBytesProvOk (bytes : List AllocByte) (off : Nat) :
      List Val → List MirTy → Bool
    | v :: vs, f :: fs =>
      match layoutOfTyV2 f with
      | Option.some lay =>
        let align := Nat.pow 2 lay.alignLog2
        let alignedOff :=
          if Nat.beq align 0 then off
          else Nat.mul (Nat.div (off + align - 1) align) align
        tbValBytesProvOk ((bytes.drop alignedOff).take lay.size) v f &&
          tbTupleBytesProvOk bytes (alignedOff + lay.size) vs fs
      | Option.none => false
    | [], [] => true
    | _, _ => false
end

/-- Verify CTFE `OFFSET_IS_ADDR = false` provenance discipline on memory bytes
at `(aid, off, sz)` decoded into `val` of type `ty`. -/
noncomputable def tbCheckMemProvOk (m : MemoryState) (aid off sz : Nat)
    (ty : MirTy) (val : Val) : Bool :=
  match findAllocation aid m.allocations with
  | Option.none => false
  | Option.some a => tbValBytesProvOk ((a.bytes.drop off).take sz) val ty

end Trusted.MirSemantics

end
