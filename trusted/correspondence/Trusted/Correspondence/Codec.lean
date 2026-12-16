-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Trusted.MirAst
import Trusted.MirModel

namespace Trusted.Correspondence

open Trusted.MirAst Trusted.MirSemantics

/-!
# Reference-Indexed MIR AST and Type Codec (`Trusted.Correspondence.Codec`)

Defines the `TyId`-indexed reference AST (`RefProg`) and total canonical type
interning codec (`encodeProg` / `decodeProg`). Imports only `Trusted.MirAst`
and `Trusted.MirModel`, never `Trusted.MirSemantics`.
-/

/-- Interned type-table index (`Miri.MIR.TyId`). -/
abbrev TyId := Nat

/-! ## Reference-Indexed AST with `TyId` Indirection (`Miri.MIR` Boundary) -/

/-- Reference place projection element indexing `RefProg.types` via `TyId`. -/
inductive RefProjectionElem where
  | deref
  | field (fieldIdx : FieldIdx) (ty : TyId)
  | constantIndex (offset : Nat) (minLength : Nat) (fromEnd : Bool)
  | subslice (fromIdx : Nat) (toIdx : Nat) (fromEnd : Bool)
  | downcast (variantIdx : Nat)
  | index (localId : LocalId)
  | unsupported

/-- Reference MIR place (`Miri.MIR.Place`). -/
structure RefPlace where
  localId : LocalId
  projection : List RefProjectionElem := []

/-- Reference constant operand indexing `RefProg.types` via `TyId`. -/
structure RefConstOperand where
  ty : TyId
  lit : ConstLit

/-- Reference MIR operand (`Miri.MIR.Operand`). -/
inductive RefOperand where
  | copy (place : RefPlace)
  | move (place : RefPlace)
  | constant (c : RefConstOperand)

/-- Reference MIR rvalue (`Miri.MIR.Rvalue`). -/
inductive RefRvalue where
  | use (op : RefOperand)
  | binaryOp (op : BinOp) (lhs rhs : RefOperand)
  | unaryOp (op : UnOp) (opnd : RefOperand)
  | cast (kind : CastKind) (opnd : RefOperand) (ty : TyId)
  | discriminant (place : RefPlace)
  | ref (mutability : Mutability) (place : RefPlace)
  | addressOf (mutability : Mutability) (place : RefPlace)
  | fakeAddressOf (place : RefPlace)
  | aggregateTuple (fields : List RefOperand)
  | aggregateArray (elemTy : TyId) (elems : List RefOperand)
  | repeat_ (op : RefOperand) (elemTy : TyId) (count : Nat)
  | useRetag (op : RefOperand)
  | aggregateRangeTo (elemTy : TyId) (endOp : RefOperand)
  | aggregateRangeFrom (elemTy : TyId) (startOp : RefOperand)
  | aggregateRange (elemTy : TyId) (startOp endOp : RefOperand)
  | aggregateOption (variantIdx : Nat) (innerTy : TyId)
      (payload : Option RefOperand)
  | aggregateStruct (structTy : TyId) (fields : List RefOperand)
  | aggregateUnion (unionTy : TyId) (fieldIdx : FieldIdx) (val : RefOperand)
  | aggregateRawPtr (pointeeTy : TyId) (mutability : Mutability)
      (dataPtr : RefOperand) (metadata : RefOperand)
  | aggregateAdtEnum (enumTy : TyId) (variantIdx : Nat)
      (fields : List RefOperand)
  | aggregateOrdering (tagBits : Nat)
  | reifyFnPtr (callee : DefId) (opnd : RefOperand) (ty : TyId)
  | unsupported

/-- Reference MIR statement (`Miri.MIR.StatementKind`). -/
inductive RefStatementKind where
  | assign (dst : RefPlace) (rvalue : RefRvalue)
  | storageLive (localId : LocalId)
  | storageDead (localId : LocalId)
  | nop
  | placeMention (place : RefPlace)
  | intrinsicAssume (cond : RefOperand)
  | intrinsicCopyNonoverlapping (elemTy : TyId)
      (src : RefOperand) (dst : RefOperand) (count : RefOperand)
  | setDiscriminant (place : RefPlace) (variantIdx : Nat)
  | unsupported

/-- Reference MIR terminator (`Miri.MIR.TerminatorKind`). -/
inductive RefTerminatorKind where
  | goto (target : BasicBlockId)
  | switchInt (discr : RefOperand) (targets : SwitchTargets)
  | return_
  | unreachable
  | unwindResume
  | assert (cond : RefOperand) (expected : Bool) (msg : AssertKind)
      (target : BasicBlockId) (unwind : UnwindAction)
  | call (callee : DefId) (args : List RefOperand) (dst : RefPlace)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | coreCall (op : CoreCallOp) (args : List RefOperand) (dst : RefPlace)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | sysrootCall (op : SysrootNumOp) (args : List RefOperand) (dst : RefPlace)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | callNe (eqCallee : DefId) (args : List RefOperand) (dst : RefPlace)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | callVia (via : CallVia) (callee : DefId) (args : List RefOperand)
      (dst : RefPlace) (target : Option BasicBlockId) (unwind : UnwindAction)
  | vtableCall (traitId : Nat) (slotIdx : Nat) (args : List RefOperand)
      (dst : RefPlace) (target : Option BasicBlockId) (unwind : UnwindAction)
  | callIndirect (abi : CallAbi) (func : RefOperand) (args : List RefOperand)
      (dst : RefPlace) (target : Option BasicBlockId) (unwind : UnwindAction)
  | osSync (eff : FutexEff) (args : List RefOperand) (dst : RefPlace)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | drop (place : RefPlace) (target : BasicBlockId) (unwind : UnwindAction)
  | unsupported

/-- Reference MIR basic block (`Miri.MIR.BasicBlock`). -/
structure RefBasicBlock where
  statements : List RefStatementKind
  terminator : RefTerminatorKind
  cleanup : Bool := false

/-- Reference vtable descriptor carrying `TyId`-interned concrete type. -/
structure RefVTableDesc where
  traitId : Nat
  concreteTy : TyId
  size : Nat
  alignLog2 : Nat
  methods : List VTableMethodEntry

/-- Reference MIR function body (`Miri.MIR.Body`) whose local declarations
store `TyId` indices into `RefProg.types`.

`isUnsafe` and `identity` are preserved by `encodeProg` and `decodeProg` for
structural alignment with `Body`. `evalRefStep` never consults them;
`initRefState` reads them only for entry admission, mirroring
`callsAdmitted`/`singleBodyStaticAdmitted`: `refCallsAdmitted` rejects
`isUnsafe` `.call` targets and `refSingleBodyStaticAdmitted` requires a
non-empty `identity`. -/
structure RefBody where
  argumentCount : Nat
  locals : List TyId
  basicBlocks : List RefBasicBlock
  isUnsafe : Bool := false
  identity : String := ""
  isExternal : Bool := false
  abi : AbiKind := .rust
  vtables : List RefVTableDesc := []

/-- Reference program with a single-source deduplicated `types : List MirTy`
table indexed by `TyId`.

Every `TyId` in a reference program resolves through `types[tyId]?`:
`initRefState` resolves the entry body's local declarations once and caches
each local's `LocalLayout` via `refLocalLayoutForTy` on the real
`Miri.Interpreter.Frame`, while `refExecutionConfig` resolves `TyId`s on demand
through `resolveTy` (`tyIdFor` / `auxTyCode` for built-in layouts such as
`boolLayout` and `usizeLayout`, and `refLocalLayoutForTy` for local, constant,
and discriminant queries). Each frame entry carries its `LocalLayout`
pre-cached so `OperandMachine.localToOp` never mutates `frame.locals` during
read-only accesses.

`pointerWidthBits` and `mirProfileVersion` carry `Program.pointerWidthBits` and
`Program.mirProfileVersion` across the codec so that `initRefState`
independently rejects non-64-bit targets and unsupported MIR profile versions,
matching `Trusted.MirSemantics.initState`. `scope` carries `Program.scope` for
structural round-trip alignment only and is inert in $M_{\text{ref}}$ (never
consulted by `initRefState` or `evalRefStep`). -/
structure RefProg where
  bodies : List RefBody
  entryDefId : DefId := 0
  types : List MirTy
  pointerWidthBits : Nat
  mirProfileVersion : Nat
  scope : VerificationScope
  overflowChecks : Bool := false
  panicStrategy : PanicStrategy := .unwind
  hasLocalPanicHandler : Bool := true
  vtables : List RefVTableDesc := []

/-! ## Canonical Type Interning and Codec (`encodeProg` / `decodeProg`) -/

/-- Return the first index `i` in `ts` where `MirTy.beq ts[i] ty = true`. -/
noncomputable def indexOfTy : List MirTy → MirTy → Option TyId
  | [], _ => none
  | t :: ts, ty =>
    if MirTy.beq t ty then some 0
    else
      match indexOfTy ts ty with
      | some i => some (i + 1)
      | none => none

/-- Append `ty` to `ts` if and only if no structurally equal type is already
present. -/
noncomputable def insertTy (ty : MirTy) : List MirTy → List MirTy
  | [] => [ty]
  | t :: ts => if MirTy.beq t ty then t :: ts else t :: insertTy ty ts

/-- Resolve `ty` to its interned `TyId` in `ts` (defaulting to `0` if
absent). -/
noncomputable def lookupTyId (ts : List MirTy) (ty : MirTy) : TyId :=
  (indexOfTy ts ty).getD 0

/-- Check that `ts` contains no duplicate `MirTy` entries under `MirTy.beq`. -/
noncomputable def typesAreCanonical : List MirTy → Bool
  | [] => true
  | t :: ts => (indexOfTy ts t).isNone && typesAreCanonical ts

mutual
  /-- Recursively intern all structural sub-types (`pointee` in `.ref`/`.rawPtr`
  and `fields` in `.tuple`/`.struct_`) in bottom-up topological order before
  interning the enclosing `MirTy`, guaranteeing that pointee and field layouts
  are always present in `(encodeProg p).types`. -/
  noncomputable def collectTy (acc : List MirTy) : MirTy → List MirTy
    | .bool => insertTy .bool acc
    | .int w s => insertTy (.int w s) acc
    | .unit => insertTy .unit acc
    | .never => insertTy .never acc
    | .char => insertTy .char acc
    | .ordering => insertTy .ordering acc
    | .enum ety => insertTy (.enum ety) acc
    | .str => insertTy .str acc
    | .unsupported => insertTy .unsupported acc
    | .ref m p => insertTy (.ref m p) (collectTy acc p)
    | .rawPtr m p => insertTy (.rawPtr m p) (collectTy acc p)
    | .slice elem => insertTy (.slice elem) (collectTy acc elem)
    | .array elem len => insertTy (.array elem len) (collectTy acc elem)
    | .vec elem => insertTy (.vec elem) (collectTy acc elem)
    | .box pointee => insertTy (.box pointee) (collectTy acc pointee)
    | .rangeTo elem => insertTy (.rangeTo elem) (collectTy acc elem)
    | .rangeFrom elem => insertTy (.rangeFrom elem) (collectTy acc elem)
    | .range elem => insertTy (.range elem) (collectTy acc elem)
    | .option elem => insertTy (.option elem) (collectTy acc elem)
    | .tuple fs => insertTy (.tuple fs) (collectTyList acc fs)
    | .struct_ l fs => insertTy (.struct_ l fs) (collectTyList acc fs)
    | .union_ l fs => insertTy (.union_ l fs) (collectTyList acc fs)
    -- Self-recursive structs are Profile v2 only and have no `lean-miri`
    -- encoding; interning them alone keeps encoding fail-closed.
    | .recAdt i d => insertTy (.recAdt i d) acc
    | .recSelf i => insertTy (.recSelf i) acc
    -- Payload enums are Profile v2 only, likewise interned alone.
    | .adtEnum l vs => insertTy (.adtEnum l vs) acc
    -- `NonZero<Int>` is Profile v2 only, interned alone fail-closed.
    | .nonZero w s => insertTy (.nonZero w s) acc
    -- `f32`/`f64` are Profile v2 only, likewise interned alone.
    | .float w => insertTy (.float w) acc
    | .dynTrait tid => insertTy (.dynTrait tid) acc
    | .dynMetadata tid => insertTy (.dynMetadata tid) acc
    -- `core::fmt::Formatter<'_>` is Profile v2 only, likewise interned alone.
    | .fmtFormatter => insertTy .fmtFormatter acc
    -- Packed SIMD vectors are Profile v2 only, likewise interned alone.
    | .simd e n a => insertTy (.simd e n a) acc
    -- `FnDef`/`FnPtr` are Profile v2 only, likewise interned alone.
    | .fnDef id => insertTy (.fnDef id) acc
    | .fnPtr id => insertTy (.fnPtr id) acc
    -- `UnsafeCell`/`Atomic` are Profile v2 concurrent only, interned alone.
    | .unsafeCell inner => insertTy (.unsafeCell inner) acc
    | .atomic inner => insertTy (.atomic inner) acc
    -- `NonNull<T>` is Profile v2 only, likewise interned alone.
    | .nonNull pointee => insertTy (.nonNull pointee) acc

  /-- Intern a list of `MirTy` descriptors left-to-right. -/
  noncomputable def collectTyList (acc : List MirTy) : List MirTy → List MirTy
    | [] => acc
    | ty :: tys => collectTyList (collectTy acc ty) tys
end

/-- Map a pure function over an `Option`. -/
noncomputable def optMap {α β : Type} (f : α → β) : Option α → Option β
  | some x => some (f x)
  | none => none

/-- Combine two `Option` results with a binary constructor. -/
noncomputable def optMap2 {α β γ : Type} (f : α → β → γ)
    (ox : Option α) (oy : Option β) : Option γ :=
  match ox with
  | some x =>
    match oy with
    | some y => some (f x y)
    | none => none
  | none => none

/-- Traverse a list left-to-right with a fallible element decoder. -/
noncomputable def mapOption {α β : Type} (f : α → Option β) :
    List α → Option (List β)
  | [] => some []
  | x :: xs => optMap2 List.cons (f x) (mapOption f xs)

/-- Intern any `MirTy` carried inside a `ProjectionElem`. -/
noncomputable def collectProjElem (acc : List MirTy) :
    ProjectionElem → List MirTy
  | .field _ ty => collectTy acc ty
  | .deref | .constantIndex _ _ _ | .subslice _ _ _ | .downcast _ | .index _
  | .unsupported =>
    acc

/-- Intern all `MirTy` descriptors carried in `p.projection`. -/
noncomputable def collectPlace (acc : List MirTy) (p : Place) : List MirTy :=
  p.projection.foldl collectProjElem acc

/-- Intern all `MirTy` descriptors carried in an `Operand`. -/
noncomputable def collectOperand (acc : List MirTy) : Operand → List MirTy
  | .copy p | .move p => collectPlace acc p
  | .constant c => collectTy acc c.ty

/-- Intern all `MirTy` descriptors carried in an `Rvalue`. -/
noncomputable def collectRvalue (acc : List MirTy) : Rvalue → List MirTy
  | .use op => collectOperand acc op
  | .binaryOp _ l r => collectOperand (collectOperand acc l) r
  | .unaryOp _ op => collectOperand acc op
  | .cast _ op ty => collectTy (collectOperand acc op) ty
  | .discriminant p | .ref _ p | .addressOf _ p | .fakeAddressOf p =>
    collectPlace acc p
  | .useRetag op => collectOperand acc op
  | .aggregateTuple ops => ops.foldl collectOperand acc
  | .aggregateArray elemTy ops => collectTy (ops.foldl collectOperand acc) elemTy
  | .repeat_ op elemTy _ => collectTy (collectOperand acc op) elemTy
  | .aggregateRangeTo elemTy endOp => collectTy (collectOperand acc endOp) elemTy
  | .aggregateRangeFrom elemTy startOp =>
    collectTy (collectOperand acc startOp) elemTy
  | .aggregateRange elemTy startOp endOp =>
    collectTy (collectOperand (collectOperand acc startOp) endOp) elemTy
  | .aggregateOption _ innerTy payload =>
    let acc1 :=
      match payload with | some op => collectOperand acc op | none => acc
    collectTy acc1 innerTy
  | .aggregateStruct structTy ops =>
    collectTy (ops.foldl collectOperand acc) structTy
  | .aggregateUnion unionTy _ val =>
    collectTy (collectOperand acc val) unionTy
  | .aggregateRawPtr pointeeTy _ dataPtr metadata =>
    collectTy (collectOperand (collectOperand acc dataPtr) metadata) pointeeTy
  | .aggregateAdtEnum enumTy _ ops =>
    collectTy (ops.foldl collectOperand acc) enumTy
  | .aggregateOrdering _ => acc
  | .reifyFnPtr _ opnd ty => collectTy (collectOperand acc opnd) ty
  | .unsupported => acc

/-- Intern all `MirTy` descriptors carried in a `StatementKind`. -/
noncomputable def collectStmt (acc : List MirTy) : StatementKind → List MirTy
  | .assign dst rv => collectRvalue (collectPlace acc dst) rv
  | .placeMention p => collectPlace acc p
  | .intrinsicAssume cond => collectOperand acc cond
  | .intrinsicCopyNonoverlapping elemTy src dst count =>
    collectTy (collectOperand (collectOperand (collectOperand acc src) dst) count) elemTy
  | .setDiscriminant p _ => collectPlace acc p
  | .storageLive _ | .storageDead _ | .nop | .unsupported => acc

/-- Intern all `MirTy` descriptors carried in a `TerminatorKind`. -/
noncomputable def collectTerminator (acc : List MirTy) :
    TerminatorKind → List MirTy
  | .switchInt d _ => collectOperand acc d
  | .assert c _ _ _ _ => collectOperand acc c
  | .call _ args dst _ _ | .coreCall _ args dst _ _ | .callNe _ args dst _ _
  | .callVia _ _ args dst _ _ | .vtableCall _ _ args dst _ _
  | .osSync _ args dst _ _ =>
    collectPlace (args.foldl collectOperand acc) dst
  | .callIndirect _ func args dst _ _ =>
    collectPlace (args.foldl collectOperand (collectOperand acc func)) dst
  | .sysrootCall op args dst _ _ =>
    collectPlace
      (args.foldl collectOperand (collectTy acc (.int op.width op.signed)))
      dst
  | .drop place _ _ => collectPlace acc place
  | .goto _ | .return_ | .unreachable | .unwindResume | .unsupported => acc

/-- Intern all `MirTy` descriptors carried in a `BasicBlock`. -/
noncomputable def collectBasicBlock (acc : List MirTy)
    (bb : BasicBlock) : List MirTy :=
  collectTerminator (bb.statements.foldl collectStmt acc) bb.terminator

/-- Intern all `MirTy` descriptors carried in a `List VTableDesc`. -/
noncomputable def collectVTables (acc : List MirTy) :
    List VTableDesc → List MirTy
  | [] => acc
  | vt :: vts => collectVTables (collectTy acc vt.concreteTy) vts

/-- Intern all `MirTy` descriptors in a function `Body`. -/
noncomputable def collectBody (acc : List MirTy) (b : Body) : List MirTy :=
  collectVTables
    (b.basicBlocks.foldl collectBasicBlock (collectTyList acc b.locals))
    b.vtables

/-- Collect the canonical deduplicated type table for `p : Program`, starting
from `[]` and interning every `MirTy` bottom-up. -/
noncomputable def collectProgTypes (p : Program) : List MirTy :=
  collectVTables (p.bodies.foldl collectBody []) p.vtables

/-- Encode a `ProjectionElem` against type table `ts`. -/
noncomputable def encodeProjElem (ts : List MirTy) :
    ProjectionElem → RefProjectionElem
  | .deref => .deref
  | .field idx ty => .field idx (lookupTyId ts ty)
  | .constantIndex off minLen fromEnd => .constantIndex off minLen fromEnd
  | .subslice fromIdx toIdx fromEnd => .subslice fromIdx toIdx fromEnd
  | .downcast v => .downcast v
  | .index l => .index l
  | .unsupported => .unsupported

/-- Encode a `Place` against type table `ts`. -/
noncomputable def encodePlace (ts : List MirTy) (p : Place) : RefPlace :=
  ⟨p.localId, p.projection.map (encodeProjElem ts)⟩

/-- Encode an `Operand` against type table `ts`. -/
noncomputable def encodeOperand (ts : List MirTy) : Operand → RefOperand
  | .copy p => .copy (encodePlace ts p)
  | .move p => .move (encodePlace ts p)
  | .constant c => .constant ⟨lookupTyId ts c.ty, c.lit⟩

/-- Encode an `Rvalue` against type table `ts`. -/
noncomputable def encodeRvalue (ts : List MirTy) : Rvalue → RefRvalue
  | .use op => .use (encodeOperand ts op)
  | .binaryOp op l r => .binaryOp op (encodeOperand ts l) (encodeOperand ts r)
  | .unaryOp op opnd => .unaryOp op (encodeOperand ts opnd)
  | .cast k opnd ty => .cast k (encodeOperand ts opnd) (lookupTyId ts ty)
  | .discriminant p => .discriminant (encodePlace ts p)
  | .useRetag op => .useRetag (encodeOperand ts op)
  | .ref m p => .ref m (encodePlace ts p)
  | .addressOf m p => .addressOf m (encodePlace ts p)
  | .fakeAddressOf p => .fakeAddressOf (encodePlace ts p)
  | .aggregateTuple ops => .aggregateTuple (ops.map (encodeOperand ts))
  | .aggregateArray elemTy ops =>
    .aggregateArray (lookupTyId ts elemTy) (ops.map (encodeOperand ts))
  | .repeat_ op elemTy count =>
    .repeat_ (encodeOperand ts op) (lookupTyId ts elemTy) count
  | .aggregateRangeTo elemTy endOp =>
    .aggregateRangeTo (lookupTyId ts elemTy) (encodeOperand ts endOp)
  | .aggregateRangeFrom elemTy startOp =>
    .aggregateRangeFrom (lookupTyId ts elemTy) (encodeOperand ts startOp)
  | .aggregateRange elemTy startOp endOp =>
    .aggregateRange (lookupTyId ts elemTy) (encodeOperand ts startOp)
      (encodeOperand ts endOp)
  | .aggregateOption v innerTy payload =>
    .aggregateOption v (lookupTyId ts innerTy)
      (optMap (encodeOperand ts) payload)
  | .aggregateStruct structTy ops =>
    .aggregateStruct (lookupTyId ts structTy) (ops.map (encodeOperand ts))
  | .aggregateUnion unionTy fieldIdx val =>
    .aggregateUnion (lookupTyId ts unionTy) fieldIdx (encodeOperand ts val)
  | .aggregateRawPtr pointeeTy mutability dataPtr metadata =>
    .aggregateRawPtr (lookupTyId ts pointeeTy) mutability
      (encodeOperand ts dataPtr) (encodeOperand ts metadata)
  | .aggregateAdtEnum enumTy vi ops =>
    .aggregateAdtEnum (lookupTyId ts enumTy) vi (ops.map (encodeOperand ts))
  | .aggregateOrdering tagBits => .aggregateOrdering tagBits
  | .reifyFnPtr callee opnd ty =>
    .reifyFnPtr callee (encodeOperand ts opnd) (lookupTyId ts ty)
  | .unsupported => .unsupported

/-- Encode a `StatementKind` against type table `ts`. -/
noncomputable def encodeStmt (ts : List MirTy) :
    StatementKind → RefStatementKind
  | .assign dst rv => .assign (encodePlace ts dst) (encodeRvalue ts rv)
  | .storageLive id => .storageLive id
  | .storageDead id => .storageDead id
  | .nop => .nop
  | .placeMention p => .placeMention (encodePlace ts p)
  | .intrinsicAssume cond => .intrinsicAssume (encodeOperand ts cond)
  | .intrinsicCopyNonoverlapping elemTy src dst count =>
    .intrinsicCopyNonoverlapping (lookupTyId ts elemTy)
      (encodeOperand ts src) (encodeOperand ts dst) (encodeOperand ts count)
  | .setDiscriminant p vi => .setDiscriminant (encodePlace ts p) vi
  | .unsupported => .unsupported

/-- Encode a `TerminatorKind` against type table `ts`. -/
noncomputable def encodeTerminator (ts : List MirTy) :
    TerminatorKind → RefTerminatorKind
  | .goto t => .goto t
  | .switchInt d targets => .switchInt (encodeOperand ts d) targets
  | .return_ => .return_
  | .unreachable => .unreachable
  | .unwindResume => .unwindResume
  | .assert c exp msg t u => .assert (encodeOperand ts c) exp msg t u
  | .call callee args dst t u =>
    .call callee (args.map (encodeOperand ts)) (encodePlace ts dst) t u
  | .coreCall op args dst t u =>
    .coreCall op (args.map (encodeOperand ts)) (encodePlace ts dst) t u
  | .sysrootCall op args dst t u =>
    .sysrootCall op (args.map (encodeOperand ts)) (encodePlace ts dst) t u
  | .callNe callee args dst t u =>
    .callNe callee (args.map (encodeOperand ts)) (encodePlace ts dst) t u
  | .callVia via callee args dst t u =>
    .callVia via callee (args.map (encodeOperand ts)) (encodePlace ts dst) t u
  | .vtableCall tid slot args dst t u =>
    .vtableCall tid slot (args.map (encodeOperand ts)) (encodePlace ts dst) t u
  | .callIndirect abi func args dst t u =>
    .callIndirect abi (encodeOperand ts func) (args.map (encodeOperand ts))
      (encodePlace ts dst) t u
  | .osSync eff args dst t u =>
    .osSync eff (args.map (encodeOperand ts)) (encodePlace ts dst) t u
  | .drop place t u => .drop (encodePlace ts place) t u
  | .unsupported => .unsupported

/-- Encode a `VTableDesc` against type table `ts`. -/
noncomputable def encodeVTableDesc (ts : List MirTy)
    (vt : VTableDesc) : RefVTableDesc :=
  ⟨vt.traitId, lookupTyId ts vt.concreteTy, vt.size, vt.alignLog2, vt.methods⟩

/-- Encode a `BasicBlock` against type table `ts`. -/
noncomputable def encodeBasicBlock (ts : List MirTy)
    (bb : BasicBlock) : RefBasicBlock :=
  ⟨bb.statements.map (encodeStmt ts),
   encodeTerminator ts bb.terminator,
   bb.cleanup⟩

/-- Encode a `Body` against type table `ts`. -/
noncomputable def encodeBody (ts : List MirTy) (b : Body) : RefBody :=
  ⟨b.argumentCount,
   b.locals.map (lookupTyId ts),
   b.basicBlocks.map (encodeBasicBlock ts),
   b.isUnsafe,
   b.identity,
   b.isExternal,
   b.abi,
   b.vtables.map (encodeVTableDesc ts)⟩

/-- Total encoder from `Program` to `RefProg`. -/
noncomputable def encodeProg (p : Program) : RefProg :=
  let ts := collectProgTypes p
  ⟨p.bodies.map (encodeBody ts), p.entryDefId, ts, p.pointerWidthBits,
   p.mirProfileVersion, p.scope, p.overflowChecks, p.panicStrategy,
   p.hasLocalPanicHandler, p.vtables.map (encodeVTableDesc ts)⟩

/-- Decode a `RefProjectionElem` against type table `ts`. -/
noncomputable def decodeProjElem (ts : List MirTy) :
    RefProjectionElem → Option ProjectionElem
  | .deref => some .deref
  | .field idx tyId =>
    optMap (ProjectionElem.field idx) (MirSemantics.getElem? ts tyId)
  | .constantIndex off minLen fromEnd =>
    some (.constantIndex off minLen fromEnd)
  | .subslice fromIdx toIdx fromEnd =>
    some (.subslice fromIdx toIdx fromEnd)
  | .downcast v => some (.downcast v)
  | .index l => some (.index l)
  | .unsupported => some .unsupported

/-- Decode a `RefPlace` against type table `ts`. -/
noncomputable def decodePlace (ts : List MirTy) (p : RefPlace) : Option Place :=
  optMap (Place.mk p.localId) (mapOption (decodeProjElem ts) p.projection)

/-- Decode a `RefOperand` against type table `ts`. -/
noncomputable def decodeOperand (ts : List MirTy) : RefOperand → Option Operand
  | .copy p => optMap Operand.copy (decodePlace ts p)
  | .move p => optMap Operand.move (decodePlace ts p)
  | .constant c =>
    optMap (fun ty => .constant ⟨ty, c.lit⟩) (MirSemantics.getElem? ts c.ty)

/-- Decode a `RefRvalue` against type table `ts`. -/
noncomputable def decodeRvalue (ts : List MirTy) : RefRvalue → Option Rvalue
  | .use op => optMap Rvalue.use (decodeOperand ts op)
  | .binaryOp op l r =>
    optMap2 (Rvalue.binaryOp op) (decodeOperand ts l) (decodeOperand ts r)
  | .unaryOp op opnd => optMap (Rvalue.unaryOp op) (decodeOperand ts opnd)
  | .cast k opnd tyId =>
    optMap2 (Rvalue.cast k) (decodeOperand ts opnd)
      (MirSemantics.getElem? ts tyId)
  | .discriminant p => optMap Rvalue.discriminant (decodePlace ts p)
  | .useRetag op => optMap Rvalue.useRetag (decodeOperand ts op)
  | .ref m p => optMap (Rvalue.ref m) (decodePlace ts p)
  | .addressOf m p => optMap (Rvalue.addressOf m) (decodePlace ts p)
  | .fakeAddressOf p => optMap Rvalue.fakeAddressOf (decodePlace ts p)
  | .aggregateTuple ops =>
    optMap Rvalue.aggregateTuple (mapOption (decodeOperand ts) ops)
  | .aggregateArray tyId ops =>
    optMap2 Rvalue.aggregateArray
      (MirSemantics.getElem? ts tyId) (mapOption (decodeOperand ts) ops)
  | .repeat_ op tyId count =>
    optMap2 (fun op' ty' => .repeat_ op' ty' count)
      (decodeOperand ts op) (MirSemantics.getElem? ts tyId)
  | .aggregateRangeTo tyId endOp =>
    optMap2 Rvalue.aggregateRangeTo
      (MirSemantics.getElem? ts tyId) (decodeOperand ts endOp)
  | .aggregateRangeFrom tyId startOp =>
    optMap2 Rvalue.aggregateRangeFrom
      (MirSemantics.getElem? ts tyId) (decodeOperand ts startOp)
  | .aggregateRange tyId startOp endOp =>
    match MirSemantics.getElem? ts tyId, decodeOperand ts startOp,
        decodeOperand ts endOp with
    | some ty, some sOp, some eOp => some (.aggregateRange ty sOp eOp)
    | _, _, _ => none
  | .aggregateOption v tyId payload =>
    match MirSemantics.getElem? ts tyId, payload with
    | some ty, none => some (.aggregateOption v ty none)
    | some ty, some pOp =>
      optMap (fun op => Rvalue.aggregateOption v ty (some op))
        (decodeOperand ts pOp)
    | none, _ => none
  | .aggregateStruct tyId ops =>
    optMap2 Rvalue.aggregateStruct
      (MirSemantics.getElem? ts tyId) (mapOption (decodeOperand ts) ops)
  | .aggregateUnion tyId fieldIdx val =>
    optMap2 (fun ty v => Rvalue.aggregateUnion ty fieldIdx v)
      (MirSemantics.getElem? ts tyId) (decodeOperand ts val)
  | .aggregateRawPtr tyId mutability dataPtr metadata =>
    match MirSemantics.getElem? ts tyId, decodeOperand ts dataPtr,
        decodeOperand ts metadata with
    | some ty, some d, some m => some (.aggregateRawPtr ty mutability d m)
    | _, _, _ => none
  | .aggregateAdtEnum tyId vi ops =>
    optMap2 (fun ty fs => Rvalue.aggregateAdtEnum ty vi fs)
      (MirSemantics.getElem? ts tyId) (mapOption (decodeOperand ts) ops)
  | .aggregateOrdering tagBits => some (.aggregateOrdering tagBits)
  | .reifyFnPtr callee opnd tyId =>
    optMap2 (Rvalue.reifyFnPtr callee) (decodeOperand ts opnd)
      (MirSemantics.getElem? ts tyId)
  | .unsupported => some .unsupported

/-- Decode a `RefStatementKind` against type table `ts`. -/
noncomputable def decodeStmt (ts : List MirTy) :
    RefStatementKind → Option StatementKind
  | .assign dst rv =>
    optMap2 StatementKind.assign (decodePlace ts dst) (decodeRvalue ts rv)
  | .storageLive id => some (.storageLive id)
  | .storageDead id => some (.storageDead id)
  | .nop => some .nop
  | .placeMention p => optMap StatementKind.placeMention (decodePlace ts p)
  | .intrinsicAssume cond => optMap StatementKind.intrinsicAssume (decodeOperand ts cond)
  | .intrinsicCopyNonoverlapping tyId src dst count =>
    match MirSemantics.getElem? ts tyId, decodeOperand ts src,
        decodeOperand ts dst, decodeOperand ts count with
    | some ty, some sOp, some dOp, some cOp =>
      some (.intrinsicCopyNonoverlapping ty sOp dOp cOp)
    | _, _, _, _ => none
  | .setDiscriminant p vi =>
    optMap (fun p' => .setDiscriminant p' vi) (decodePlace ts p)
  | .unsupported => some .unsupported

/-- Decode a `RefTerminatorKind` against type table `ts`. -/
noncomputable def decodeTerminator (ts : List MirTy) :
    RefTerminatorKind → Option TerminatorKind
  | .goto t => some (.goto t)
  | .switchInt d targets =>
    optMap (fun d' => .switchInt d' targets) (decodeOperand ts d)
  | .return_ => some .return_
  | .unreachable => some .unreachable
  | .unwindResume => some .unwindResume
  | .assert c exp msg t u =>
    optMap (fun c' => .assert c' exp msg t u) (decodeOperand ts c)
  | .call callee args dst t u =>
    optMap2 (fun args' dst' => .call callee args' dst' t u)
      (mapOption (decodeOperand ts) args) (decodePlace ts dst)
  | .coreCall op args dst t u =>
    optMap2 (fun args' dst' => .coreCall op args' dst' t u)
      (mapOption (decodeOperand ts) args) (decodePlace ts dst)
  | .sysrootCall op args dst t u =>
    optMap2 (fun args' dst' => .sysrootCall op args' dst' t u)
      (mapOption (decodeOperand ts) args) (decodePlace ts dst)
  | .callNe callee args dst t u =>
    optMap2 (fun args' dst' => .callNe callee args' dst' t u)
      (mapOption (decodeOperand ts) args) (decodePlace ts dst)
  | .callVia via callee args dst t u =>
    optMap2 (fun args' dst' => .callVia via callee args' dst' t u)
      (mapOption (decodeOperand ts) args) (decodePlace ts dst)
  | .vtableCall tid slot args dst t u =>
    optMap2 (fun args' dst' => .vtableCall tid slot args' dst' t u)
      (mapOption (decodeOperand ts) args) (decodePlace ts dst)
  | .callIndirect abi func args dst t u =>
    match decodeOperand ts func, mapOption (decodeOperand ts) args,
        decodePlace ts dst with
    | some func', some args', some dst' =>
      some (.callIndirect abi func' args' dst' t u)
    | _, _, _ => none
  | .osSync eff args dst t u =>
    optMap2 (fun args' dst' => .osSync eff args' dst' t u)
      (mapOption (decodeOperand ts) args) (decodePlace ts dst)
  | .drop place t u =>
    optMap (fun place' => .drop place' t u) (decodePlace ts place)
  | .unsupported => some .unsupported

/-- Decode a `RefBasicBlock` against type table `ts`. -/
noncomputable def decodeBasicBlock (ts : List MirTy)
    (bb : RefBasicBlock) : Option BasicBlock :=
  optMap2 (fun stmts term => ⟨stmts, term, bb.cleanup⟩)
    (mapOption (decodeStmt ts) bb.statements)
    (decodeTerminator ts bb.terminator)

/-- Resolve a list of `TyId` local declarations against type table `ts`. -/
noncomputable def decodeLocalTys (ts : List MirTy) :
    List TyId → Option (List MirTy) :=
  mapOption (MirSemantics.getElem? ts)

/-- Decode a `RefVTableDesc` against type table `ts`. -/
noncomputable def decodeVTableDesc (ts : List MirTy)
    (rvt : RefVTableDesc) : Option VTableDesc :=
  optMap (fun ty => ⟨rvt.traitId, ty, rvt.size, rvt.alignLog2, rvt.methods⟩)
    (MirSemantics.getElem? ts rvt.concreteTy)

/-- Decode a `RefBody` against type table `ts`. -/
noncomputable def decodeBody (ts : List MirTy) (b : RefBody) : Option Body :=
  match decodeLocalTys ts b.locals,
      mapOption (decodeBasicBlock ts) b.basicBlocks,
      mapOption (decodeVTableDesc ts) b.vtables with
  | some locals, some bbs, some vts =>
    some ⟨b.argumentCount, locals, bbs, b.isUnsafe, b.identity,
      b.isExternal, b.abi, vts⟩
  | _, _, _ => none

/-- Total decoder inverting `encodeProg` (`∀ p, decodeProg (encodeProg p) =
some p`). -/
noncomputable def decodeProg (rp : RefProg) : Option Program :=
  optMap2 (fun bodies vts => ⟨bodies, rp.entryDefId, rp.pointerWidthBits,
      rp.mirProfileVersion, rp.scope, rp.overflowChecks, rp.panicStrategy,
      rp.hasLocalPanicHandler, vts⟩)
    (mapOption (decodeBody rp.types) rp.bodies)
    (mapOption (decodeVTableDesc rp.types) rp.vtables)

end Trusted.Correspondence
