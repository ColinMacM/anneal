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
public import Init.Data.List.Basic
public import Trusted.Framework
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Boundary

@[expose] public section

namespace Trusted.Framework

open Trusted.MirAst Trusted.MirSemantics

/-!
# MIR ExecutionModel Instances (`Trusted.Framework.Instances`)

Connects `Trusted.Framework.ExecutionModel` and `FnContract` directly to
`Trusted.MirSemantics` without wrapping inner small-step transitions:

1. **ABI and signature pinning (`AbiKind`, `MirSignature`):** Binds contract
   entries to explicit `isUnsafe`, calling-convention `AbiKind`, parameter
   `MirTy` list, and return `MirTy`.
2. **Profile-parametric MIR model builder (`mkMirExecutionModel`):** Shares one
   `(Query, Val, CallerMemory)` contract representation across Profile v1
   (`MirProfileV1`, bridged to `vendor/lean-miri` under
   `deinitMovedPlace := true` via
   `.biFaultEquiv "lean_miri_v1_deinit_moved_place"`, requiring
   `.configuredReferenceScope` whenever `existsWitness` is claimed) and
   Profile v2 (`MirProfileV2`, unbridged via `.unbridged "mir_profile_v2"`,
   requiring `.callerMemoryThreadIsolation "mir_profile_v2"` unconditionally
   and `.callerRawPtrAliasing "mir_profile_v2"` whenever a body has non-fake
   raw-pointer locals), with `MirProfileV1` requiring `defaultMirDownstreamGaps`
   (every failing Profile v1 `.assert` fails closed `.fault .unsupported` and
   never reaches `.aborted`) and `MirProfileV2` requiring
   `mirProfileV2ModelGaps` (prepending
   `DisclosedGap.panicRuntimeAbstraction "mir_profile_v2"` to
   `defaultMirDownstreamGaps` because Profile v2 models `--panic abort` panics
   as `.done (.aborted _)`), eliminating per-profile contract duplication while
   projecting `wellFormed` directly to `WellFormed` / `WellFormedV2` with zero
   WHNF overhead.
-/

-- Re-export `Trusted.MirAst.AbiKind` under `Trusted.Framework` for callers
-- importing only `Trusted.Framework.Instances`.
export Trusted.MirAst (AbiKind)

/-- Mandatory MIR signature pinned on every contract, stub, and refutation
entry, checking `isUnsafe`, calling convention `abi`, parameter types
(`locals[1..=argumentCount]`), and return type (`locals[0]`). -/
structure MirSignature where
  isUnsafe : Bool
  abi      : AbiKind
  params   : List MirTy
  ret      : MirTy

/-- Validate a captured `Body` against `sig`, comparing `body.abi` against
`sig.abi` in addition to `isUnsafe`, parameter types, and return type. -/
noncomputable def bodyMatchesMirSignature (body : Body)
    (sig : MirSignature) : Bool :=
  (body.isUnsafe == sig.isUnsafe) &&
    AbiKind.beq body.abi sig.abi &&
    Nat.beq body.argumentCount sig.params.length &&
    MirTy.beqList ((body.locals.drop 1).take body.argumentCount) sig.params &&
    match body.locals with
    | retTy :: _ => MirTy.beq retTy sig.ret
    | [] => false

/-- Project `Trusted.MirSemantics.TerminalOut` into
`TerminalOutcome Val CallerMemory`. -/
noncomputable def mapMirTerminalOut :
    TerminalOut → TerminalOutcome Val CallerMemory
  | .returned out => .returned out.ret out.callerMem
  | .unwound mem => .unwound mem
  | .aborted mem => .aborted mem

/-- Lift a `TerminalOut` behavior relation to
`TerminalOutcome Val CallerMemory`. -/
@[reducible] def MirProduces
    (behaviorFn : Program → Query → TerminalOut → Prop)
    (p : Program) (q : Query) (res : TerminalOutcome Val CallerMemory) : Prop :=
  ∃ out : TerminalOut, behaviorFn p q out ∧ mapMirTerminalOut out = res

/-- Check that a returned Profile v1 `(ret, mem)` matches `body.locals[0]` and
preserves Profile v1's empty caller-memory invariant (`mem = ⟨[]⟩`). -/
def ValidMirReturnVal (body : Body) (ret : Val)
    (mem : CallerMemory) : Prop :=
  match MirSemantics.getElem? body.locals 0 with
  | some retTy => checkVal ret retTy = true ∧ mem = ⟨[]⟩
  | none => False

/-- Return `true` iff `p` is a selected proof-unit capture (`.unit`) rather
than a whole-crate capture (`.crate`). -/
def mirProgramIsPartialScope (p : Program) : Bool :=
  match p.scope with
  | .unit => true
  | .crate => false

/-- Shared program-level static header admission check parameterized by
`profileVersion`. Per-body static admission (`bodyAdmitted`) is checked
directly in `EnvelopeCommonValid` via `M.bodyAt` rather than via a linear-depth
list fold, avoiding `O(bodies.length)` reduction depth on crate-scale captures.
-/
noncomputable def mirProgramAdmitted (profileVersion : Nat)
    (p : Program) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion profileVersion &&
    !p.bodies.isEmpty &&
    Nat.blt p.entryDefId p.bodies.length

/-- Canonical downstream compilation and hardware execution stages outside a
Pass-1 post-cleanup MIR proof. -/
@[reducible] def defaultMirDownstreamGaps : List DisclosedGap :=
  [ .unverifiedDownstream "rustc_mir_opt",
    .unverifiedDownstream "llvm_codegen",
    .unverifiedDownstream "linker",
    .unverifiedDownstream "microarch_timing" ]

/-- Construct a profile-parametric MIR `ExecutionModel` over
`(Program, Body, MirSignature, Query, Val, CallerMemory)`. `MirProfileV1` and
`MirProfileV2` instantiate this builder below, and additional MIR profiles plug
in their per-profile static admission, entry-domain, well-formedness, behavior,
divergence, and required-gap predicates without duplicating contract or
envelope definitions. -/
@[reducible] noncomputable def mkMirExecutionModel
    (profileId : String)
    (profileVersion : Nat)
    (oracleGrade : OracleGrade)
    (bodyAdmitted : Program → Body → Bool)
    (bodyIsExternal : Body → Bool)
    (modelGaps : List DisclosedGap)
    (requiredGaps : Body → List DisclosedGap)
    (claimShapeGaps : ClaimShape → List DisclosedGap)
    (entryDom : Body → Query → Prop)
    (returnValid : Body → Val → CallerMemory → Prop)
    (memValid : CallerMemory → Prop)
    (wellFormedFn : Program → Query → Prop)
    (behaviorFn : Program → Query → TerminalOut → Prop)
    (divergesFn : Program → Query → Prop)
    (faultsUBFn : Program → Query → Prop)
    (hasUnsafeCallFn : Program → Bool := fun _ => false)
    (callSafetyAtFn : Program → (String → Query → Prop) → Query → Prop :=
      fun _ _ _ => True) :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  { profileId := profileId
    oracleGrade := oracleGrade
    programAdmitted := mirProgramAdmitted profileVersion
    bodyAdmitted := bodyAdmitted
    isPartialScope := mirProgramIsPartialScope
    bodyAt := fun p defId => MirSemantics.getElem? p.bodies defId
    uniqueIdentities := fun p => bodiesHaveUniqueIdentities p.bodies
    bodyIdentity := Body.identity
    bodyIsUnsafe := Body.isUnsafe
    bodyIsExternal := bodyIsExternal
    bodyMatchesSig := bodyMatchesMirSignature
    modelGaps := modelGaps
    requiredGaps := requiredGaps
    claimShapeGaps := claimShapeGaps
    entryDom := entryDom
    returnValid := returnValid
    memValid := memValid
    execForBody := entryProgForBody
    wellFormed := wellFormedFn
    produces := MirProduces behaviorFn
    diverges := divergesFn
    faultsUB := faultsUBFn
    hasUnsafeCall := hasUnsafeCallFn
    callSafetyAt := callSafetyAtFn }

/-- Claim-shape gaps required by Profile v1: `Operand.move` deinitialization is
a conservative over-approximation of upstream `rustc_const_eval`
(`Trusted.MirSemantics`), so Pass-2 `FaultEquivalenceClaim` certifies
`existsWitness` refutations only relative to the patched
`deinitMovedPlace := true` `lean-miri` configuration (`docs/trust-model.md`).
Profile v1 `evalTerminator` fails closed as `.fault .unsupported` on every
failing `.assert` terminator and never produces `.aborted`, so Profile v1
carries no `DisclosedGap.panicRuntimeAbstraction` gap. -/
def mirProfileV1ClaimShapeGaps : ClaimShape → List DisclosedGap
  | .existsWitness =>
      [.configuredReferenceScope "lean_miri_v1_deinit_moved_place"]
  | _ => []

/-- Profile v1 MIR `ExecutionModel` projecting directly onto
`BodyStaticAdmitted`, `ValidEntryArgs` (with empty `callerMem := ⟨[]⟩`),
`WellFormed`, `Behavior`, `Diverges`, and
`ReachesResult ... (.fault .undefined)` under bidirectional correspondence
against the `deinitMovedPlace := true` `lean-miri` configuration
(`OracleGrade.biFaultEquiv "lean_miri_v1_deinit_moved_place"`, requiring
`defaultMirDownstreamGaps` unconditionally and
`DisclosedGap.configuredReferenceScope` whenever `existsWitness` is claimed).
-/
@[reducible] noncomputable def MirProfileV1 :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  mkMirExecutionModel
    "mir_profile_v1"
    1
    (.biFaultEquiv "lean_miri_v1_deinit_moved_place")
    BodyStaticAdmitted
    (fun _ => false)
    defaultMirDownstreamGaps
    (fun _ => [])
    mirProfileV1ClaimShapeGaps
    (fun body q => ValidEntryArgs body q.args ∧ q.callerMem = ⟨[]⟩)
    ValidMirReturnVal
    (fun mem => mem = ⟨[]⟩)
    WellFormed
    Behavior
    Diverges
    (fun p q => ReachesResult p q (.fault .undefined))

/-- Check that a returned Profile v2 `(ret, mem)` satisfies `checkValV2` on
`body.locals[0]`, `validCallerMemory`, caller-memory reference confinement
(`refsStayInCallerMem`), pointee validity (`refsValidInMem` or vtable-aware
`refsValidInMemWithVTables body.vtables`), and mutable borrow disjointness
(`spansPairwiseDisjoint`). -/
def ValidMirReturnValV2 (body : Body) (ret : Val)
    (mem : CallerMemory) : Prop :=
  match MirSemantics.getElem? body.locals 0 with
  | some retTy =>
    checkValV2 ret retTy = true ∧
    validCallerMemory mem = true ∧
    refsStayInCallerMem mem retTy ret = true ∧
    (if !tyHasDynV2 retTy then
      refsValidInMem (entryMemoryWithCaller mem) retTy ret
     else
      refsValidInMemWithVTables body.vtables (entryMemoryWithCaller mem)
        retTy ret) = true ∧
    spansPairwiseDisjoint
      (if !tyHasDynV2 retTy then
        valueAccessSpans (entryMemoryWithCaller mem) retTy ret
       else
        valueAccessSpansWithVTables body.vtables (entryMemoryWithCaller mem)
          retTy ret) = true
  | none => False

/-- Return `true` when `body` carries vtable descriptors or mentions any
`MirTy.dynTrait` / `MirTy.dynMetadata` local, requiring the closed-world local
vtable disclosure
`DisclosedGap.unverifiedDownstream "closed_world_dyn_vtables"`. -/
noncomputable def bodyHasDynV2 (body : Body) : Bool :=
  !body.vtables.isEmpty || tyListHasDynV2 body.locals

/-- Per-body semantic gaps required by Profile v2 (`mir_profile_v2`): every
Profile v2 verification assumes every memory location the body touches,
including caller memory, is isolated from other threads for the call's duration
(no foreign writes to memory it reads or writes, and no foreign reads of memory
it writes; see `docs/trust-model.md` §Concurrency,
`DisclosedGap.callerMemoryThreadIsolation "mir_profile_v2"`), and bodies
containing non-fake raw-pointer locals (`bodyHasRawPtrLocalV2`) also omit
intra-body aliasing checks
(`DisclosedGap.callerRawPtrAliasing "mir_profile_v2"`). External stub bodies
(`body.isExternal = true`) are excluded from MIR capture and not inspected for
`unsafe` code or inline assembly, so they additionally require
`DisclosedGap.unverifiedDownstream "uninspected_stub_body"` (which is not
erased by `eraseDischargedStubGap`), recording that stub implementations may
introduce unmodeled effects without any call edge from verified code (such as
load-time `.init_array` constructors or linker-level `.globl` symbol
definitions). Bodies with trait-object types or vtable tables (`bodyHasDynV2`)
quantify `&dyn Trait` / `&mut dyn Trait` only over the closed finite local
`body.vtables` table, so they additionally require
`DisclosedGap.unverifiedDownstream "closed_world_dyn_vtables"`. -/
noncomputable def mirProfileV2RequiredGaps (body : Body) :
    List DisclosedGap :=
  let base : List DisclosedGap :=
    if bodyHasRawPtrLocalV2 body then
      if body.isExternal then
        [.unverifiedDownstream "uninspected_stub_body",
         .callerMemoryThreadIsolation "mir_profile_v2",
         .callerRawPtrAliasing "mir_profile_v2"]
      else
        [.callerMemoryThreadIsolation "mir_profile_v2",
         .callerRawPtrAliasing "mir_profile_v2"]
    else if body.isExternal then
      [.unverifiedDownstream "uninspected_stub_body",
       .callerMemoryThreadIsolation "mir_profile_v2"]
    else
      [.callerMemoryThreadIsolation "mir_profile_v2"]
  if bodyHasDynV2 body then
    .unverifiedDownstream "closed_world_dyn_vtables" :: base
  else
    base

/-- Model-wide gaps required by Profile v2 (`mir_profile_v2`): records both
the unmodeled panic-hook / abort-runtime abstraction
(`DisclosedGap.panicRuntimeAbstraction "mir_profile_v2"`, which also gates
`ClaimShape.termination` on `noAbort = true` in `EnvelopeTheorem`) and
`defaultMirDownstreamGaps`. -/
@[reducible] def mirProfileV2ModelGaps : List DisclosedGap :=
  .panicRuntimeAbstraction "mir_profile_v2" :: defaultMirDownstreamGaps

/-- Claim-shape gaps required by Profile v2 (`mir_profile_v2`): claiming
`termination` discloses `DisclosedGap.panicRuntimeAbstraction "mir_profile_v2"`,
gating `terminates = true` on `noAbort = true`. -/
def mirProfileV2ClaimShapeGaps : ClaimShape → List DisclosedGap
  | .termination =>
      [.panicRuntimeAbstraction "mir_profile_v2"]
  | _ => []

/-- Profile v2 MIR `ExecutionModel` projecting directly onto
`MirBodyAdmittedV2` (`BodyStaticAdmittedV2` for non-external bodies and
`StubBodyStaticAdmittedV2` for `isExternal = true` stubs), `Body.isExternal`,
`ValidEntryArgsV2`, `ValidMirReturnValV2`, `WellFormedV2`, `BehaviorV2`,
`DivergesV2`, and `ReachesResultV2 ... (.fault .undefined)` under
`OracleGrade.unbridged "mir_profile_v2"` (requiring `mirProfileV2ModelGaps`
unconditionally) until Pass-2 Profile v2 `lean-miri` correspondence lands. -/
@[reducible] noncomputable def MirProfileV2 :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  mkMirExecutionModel
    "mir_profile_v2"
    2
    (.unbridged "mir_profile_v2")
    MirBodyAdmittedV2
    Body.isExternal
    mirProfileV2ModelGaps
    mirProfileV2RequiredGaps
    mirProfileV2ClaimShapeGaps
    ValidEntryArgsV2
    ValidMirReturnValV2
    (fun mem => validCallerMemory mem = true)
    WellFormedV2
    BehaviorV2
    DivergesV2
    (fun p q => ReachesResultV2 p q (.fault .undefined))
    programHasUnsafeCallV2
    CallSiteSafetyV2

/-- Check that a returned Profile v3 `(ret, mem)` matches `body.locals[0]`,
satisfies `validCallerMemory`, caller-memory reference confinement
(`refsStayInCallerMem`), TB pointee validity (`entryRefsValidTb`), and mutable
borrow disjointness (`spansPairwiseDisjoint` over `tbEntryValueSpans`). -/
noncomputable def ValidMirReturnValTbWith (retMeta : TbTypeMeta) (body : Body)
    (ret : Val) (mem : CallerMemory) : Prop :=
  match MirSemantics.getElem? body.locals 0 with
  | some retTy =>
    checkValV2 ret retTy = true ∧
    validCallerMemory mem = true ∧
    refsStayInCallerMem mem retTy ret = true ∧
    entryRefsValidTb retMeta (entryMemoryWithCaller mem) 0 [retTy] [ret] body.vtables = true ∧
    spansPairwiseDisjoint
      (tbEntryValueSpans retMeta (entryMemoryWithCaller mem) 0 [retTy] [ret] body.vtables) =
      true
  | none => False

/-- Return value validity predicate used by `MirProfileV3Tb`, reading
per-body Tree Borrows type metadata directly from `body.tbMeta`. -/
noncomputable def ValidMirReturnValTb (body : Body) (ret : Val)
    (mem : CallerMemory) : Prop :=
  ValidMirReturnValTbWith body.tbMeta body ret mem

mutual
  /-- Return `true` when a value of type `ty` can reach a reference (`.ref`, or
  a `.box`/`.vec` handle, which the aliasing models treat like a unique
  reference) anywhere inside it, including behind raw pointers, slices,
  `VTableDesc` concrete receivers of trait objects (`vtables`), and every
  `adtEnum` variant. Over-approximates `tyHasRefV2` so the
  `DisclosedGap.callerNestedRefAliasing` disclosure never misses a reference
  stored in caller memory. Kept exhaustive over `MirTy` so adding new
  constructors forces updating this check. -/
  noncomputable def tyReachesRefTb (vtables : List VTableDesc) : MirTy → Bool
    | .ref _ _ | .box _ | .vec _ => true
    | .rawPtr _ pt => tyReachesRefTb vtables pt
    | .slice e | .array e _ => tyReachesRefTb vtables e
    | .option e | .rangeTo e | .rangeFrom e | .range e => tyReachesRefTb vtables e
    | .unsafeCell e | .atomic e => tyReachesRefTb vtables e
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListReachesRefTb vtables fs
    | .recAdt _ defn => tyReachesRefTb vtables defn
    | .dynTrait tid =>
      vtables.any (fun vt => Nat.beq vt.traitId tid && tyHasRefV2 vt.concreteTy)
    -- A back edge is reached only through its binder, already traversed.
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
    | .str
    | .recSelf _
    | .dynMetadata _
    | .fmtFormatter
    | .fnDef _
    | .fnPtr _
    | .unsupported => false

  noncomputable def tyListReachesRefTb (vtables : List VTableDesc) :
      List MirTy → Bool
    | [] => false
    | t :: ts => tyReachesRefTb vtables t || tyListReachesRefTb vtables ts
end

mutual
  /-- Return `true` when a value of type `ty` holds, at some position reachable
  through tuples, structs, unions, arrays, options, ranges, cells, or any
  `adtEnum` variant, a pointer (`.ref`, `.rawPtr`, `.box`, or `.vec`) whose
  pointee can itself reach a reference (`tyReachesRefTb`), e.g. `&&T`,
  `&StructWithRef`, `&[&T]`, or `&Box<T>`. Kept exhaustive over `MirTy`. -/
  noncomputable def tyHasNestedRefTb (vtables : List VTableDesc) : MirTy → Bool
    | .ref _ pt | .rawPtr _ pt | .box pt | .vec pt => tyReachesRefTb vtables pt
    | .array e _ => tyHasNestedRefTb vtables e
    | .option e | .rangeTo e | .rangeFrom e | .range e => tyHasNestedRefTb vtables e
    | .unsafeCell e | .atomic e => tyHasNestedRefTb vtables e
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasNestedRefTb vtables fs
    | .recAdt _ defn => tyHasNestedRefTb vtables defn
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
    | .slice _
    | .str
    | .recSelf _
    | .dynTrait _
    | .dynMetadata _
    | .fmtFormatter
    | .fnDef _
    | .fnPtr _
    | .unsupported => false

  noncomputable def tyListHasNestedRefTb (vtables : List VTableDesc) :
      List MirTy → Bool
    | [] => false
    | t :: ts => tyHasNestedRefTb vtables t || tyListHasNestedRefTb vtables ts
end

/-- Return `true` when the return local or any argument local of `body`
(`body.locals.take (body.argumentCount + 1)`) holds a reference reachable
behind another pointer (`tyHasNestedRefTb`), so caller-side aliasing of that
nested reference is assumed rather than checked under Profile v3 Tree Borrows
(`DisclosedGap.callerNestedRefAliasing "mir_profile_v3_tb"`). -/
noncomputable def bodyHasNestedRefEntryTb (body : Body) : Bool :=
  (body.locals.take (body.argumentCount + 1)).any (tyHasNestedRefTb body.vtables)

/-- Per-body semantic gaps required by Profile v3 Tree Borrows
(`mir_profile_v3_tb`): assumes single-threaded caller/callee memory isolation
(`DisclosedGap.callerMemoryThreadIsolation "mir_profile_v3_tb"`). While Tree
Borrows enforces intra-body ref/raw-pointer aliasing dynamically,
`initStateTbWith` currently stamps caller-supplied raw pointers with root
allocation tags (`tbStampValFromRoots`), so bodies with non-fake raw-pointer
locals retain `DisclosedGap.callerRawPtrAliasing "mir_profile_v3_tb"` until
caller-side raw-pointer provenance restrictions are modeled. Profile v3 also
keeps `tbEntryValueSpans` and `FnEntry` retags shallow on `&StructWithRef`
(matching Miri), and `initStateTbWith` stamps references stored inside caller
pointees with the target allocation's root tag, so caller-side aliasing of
nested references is assumed, not checked: bodies whose return or argument
locals hold a reference behind another pointer (`bodyHasNestedRefEntryTb`)
additionally retain `DisclosedGap.callerNestedRefAliasing "mir_profile_v3_tb"`,
ordered after `callerRawPtrAliasing`. External stub bodies retain
`DisclosedGap.unverifiedDownstream "uninspected_stub_body"`. -/
noncomputable def mirProfileV3RequiredGaps (body : Body) : List DisclosedGap :=
  let base : List DisclosedGap :=
    if bodyHasRawPtrLocalTb body then
      if body.isExternal then
        [.unverifiedDownstream "uninspected_stub_body",
         .callerMemoryThreadIsolation "mir_profile_v3_tb",
         .callerRawPtrAliasing "mir_profile_v3_tb"]
      else
        [.callerMemoryThreadIsolation "mir_profile_v3_tb",
         .callerRawPtrAliasing "mir_profile_v3_tb"]
    else if body.isExternal then
      [.unverifiedDownstream "uninspected_stub_body",
       .callerMemoryThreadIsolation "mir_profile_v3_tb"]
    else
      [.callerMemoryThreadIsolation "mir_profile_v3_tb"]
  let withNested : List DisclosedGap :=
    if bodyHasNestedRefEntryTb body then
      base ++ [.callerNestedRefAliasing "mir_profile_v3_tb"]
    else
      base
  if bodyHasDynV2 body then
    .unverifiedDownstream "closed_world_dyn_vtables" :: withNested
  else
    withNested

/-- Model-wide gaps required by Profile v3 Tree Borrows (`mir_profile_v3_tb`),
matching `mirProfileV2ModelGaps` for `--panic abort` runtime abstraction. -/
@[reducible] def mirProfileV3ModelGaps : List DisclosedGap :=
  .panicRuntimeAbstraction "mir_profile_v3_tb" :: defaultMirDownstreamGaps

/-- Claim-shape gaps required by Profile v3 Tree Borrows (`mir_profile_v3_tb`):
claiming `termination` discloses `panicRuntimeAbstraction`. -/
def mirProfileV3ClaimShapeGaps : ClaimShape → List DisclosedGap
  | .termination => [.panicRuntimeAbstraction "mir_profile_v3_tb"]
  | _ => []

/-- Profile v3 Tree Borrows `ExecutionModel` used by `mirEnvelopeModel` when
`p.mirProfileVersion = 3`. Reads per-body Tree Borrows type metadata directly
from `Body.tbMeta` consistently across entry (`ValidEntryArgsTb`), small-step
execution (`lookupBodyTbMeta` falling back to `body.tbMeta` when
`progMeta = { bodyMeta := [] }`), and return (`ValidMirReturnValTb`) under
`OracleGrade.unbridged "mir_profile_v3_tb"` until async Pass-2 `lean-miri`
Tree Borrows correspondence lands. Callers needing ad-hoc metadata overrides
without rewriting `Body.tbMeta` can still use `ValidEntryArgsTbWith`,
`ValidMirReturnValTbWith`, `WellFormedTbWith`, `BehaviorTbWith`,
`DivergesTbWith`, `ReachesResultTbWith`, and `CallSiteSafetyTbWith`
directly. -/
@[reducible] noncomputable def MirProfileV3Tb :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  mkMirExecutionModel
    "mir_profile_v3_tb"
    3
    (.unbridged "mir_profile_v3_tb")
    MirBodyAdmittedTb
    Body.isExternal
    mirProfileV3ModelGaps
    mirProfileV3RequiredGaps
    mirProfileV3ClaimShapeGaps
    ValidEntryArgsTb
    ValidMirReturnValTb
    (fun mem => validCallerMemory mem = true)
    (fun p q => WellFormedTbWith p { bodyMeta := [] } q)
    (fun p q out => BehaviorTbWith p { bodyMeta := [] } q out)
    (fun p q => DivergesTbWith p { bodyMeta := [] } q)
    (fun p q => ReachesResultTbWith p { bodyMeta := [] } q (.fault .undefined))
    programHasUnsafeCallV2
    (fun p safetyFn q => CallSiteSafetyTbWith p { bodyMeta := [] } safetyFn q)

/-- Unified MIR verified contract entry alias used by
`MirEnvelopeTheoremV1`/`MirEnvelopeTheoremV2`. -/
abbrev MirVerifiedEntry := VerifiedEntry MirSignature Query Val CallerMemory

/-- Unified MIR external callee stub alias used by
`MirEnvelopeTheoremV1`/`MirEnvelopeTheoremV2`. -/
abbrev MirAssumedStub := AssumedStub MirSignature Query Val CallerMemory

/-- Unified MIR existential UB refutation entry alias used by
`MirEnvelopeTheoremV1`/`MirEnvelopeTheoremV2`. -/
abbrev MirRefutationEntry := RefutationEntry MirSignature Query

/-- Unified MIR verification envelope alias. -/
abbrev MirVerificationEnvelope :=
  VerificationEnvelope Program Body MirSignature Query Val CallerMemory

end Trusted.Framework

end
