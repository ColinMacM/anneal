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
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Step

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Outer Theorem-Stating Boundary (`Trusted.MirSemantics.Boundary`)

Execution predicates (`Step`, `Reaches`, `ReachesResult`, `WellFormed`,
`Behavior`, `Diverges`, `SatisfiesPost`) and top-level verification judgments
(`BodyVerified`, `Specs`, `Crate`, `ProgramVerified`, `CrateTheorem`,
`UnitTheorem`). Isolated from step-rule submodules so changes to the outer
human-audited theorem boundary stay diff-isolated from evolving operational
rules.
-/

/-- Relational small-step transition quantifying over admissible demonic
choices. -/
noncomputable def Step (p : Program) (s : State)
    (res : StepResult State TerminalOut) : Prop :=
  ∃ c : Choice, ValidChoice p s c ∧ evalStep p c s = res

/-- Unbounded finite-step reachability of intermediate states from `s₁` to
`s₂`. -/
inductive Reaches (p : Program) : State → State → Prop where
  | refl (s : State) : Reaches p s s
  | tail {s₁ s₂ s₃ : State} :
      Reaches p s₁ s₂ →
      Step p s₂ (.step s₃) →
      Reaches p s₁ s₃

/-- Outcome `res` is reached from `(p, q)` (either at entry via
`initState p q = .error k` or in finitely many steps from `s₀` when
`initState p q = .ok s₀`). -/
noncomputable def ReachesResult (p : Program) (q : Query)
    (res : StepResult State TerminalOut) : Prop :=
  match initState p q with
  | .error k => res = .fault k
  | .ok s₀ => ∃ s : State, Reaches p s₀ s ∧ Step p s res

/-- All-prefix well-formedness in $M_{\text{anneal}}$:
1. `initState p q = .ok s₀` and every reachable state has at least one
   admissible choice (`ValidChoice p s c`), preventing vacuous demonic choice;
   and
2. No reachable step (including `initState`) faults with `.undefined` or
   `.unsupported`. -/
noncomputable def WellFormed (p : Program) (q : Query) : Prop :=
  (∃ s₀ : State, initState p q = .ok s₀ ∧
    ∀ s : State, Reaches p s₀ s → ∃ c : Choice, ValidChoice p s c) ∧
  (∀ k : FaultKind, ¬ ReachesResult p q (.fault k))

/-- Observable terminal behavior of `(p, q)` in $M_{\text{anneal}}$. -/
noncomputable def Behavior (p : Program) (q : Query) (out : TerminalOut) :
    Prop :=
  ReachesResult p q (.done out)

/-- Divergence of `(p, q)` in $M_{\text{anneal}}$: from the initial state `s₀`,
there exists a single coherent infinite execution trace `trace : Nat → State`
starting at `s₀` (`trace 0 = s₀`) in which every transition
`trace n → trace (n + 1)` is a valid non-terminating step.

`Behavior` and `ReachesResult` describe only finite executions that stop, so
two semantics with the same finite outcomes could still differ in whether an
execution runs forever. `Diverges` makes non-termination observable alongside
finite outcomes so downstream equivalence proofs can relate both. Profile v1
`evalTerminator` fails closed as `.fault .unsupported` on every failing
`.assert` and never produces `.aborted` (the `.aborted` termination caveat
applies to Profile v2 `DivergesV2`). -/
noncomputable def Diverges (p : Program) (q : Query) : Prop :=
  ∃ s₀ : State,
    initState p q = .ok s₀ ∧
    ∃ trace : Nat → State,
      trace 0 = s₀ ∧
      ∀ n : Nat, Step p (trace n) (.step (trace (n + 1)))

/-- Universal partial-correctness contract satisfaction in
$M_{\text{anneal}}$. -/
noncomputable def SatisfiesPost (p : Program) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  WellFormed p q ∧ ∀ out : TerminalOut, Behavior p q out → post out

/-!
## Choice-Coupled Execution Predicates

Choice-indexed versions of reachability, finite prefix admissibility, outcome
reachability, terminal behavior, and divergence in $M_{\text{anneal}}$. These
predicates couple each step's demonic choice `c : Choice` across finite choice
lists `choices : List Choice` and infinite choice streams
`choiceStream : Nat → Choice` so correspondence proofs prevent cross-branch
outcome permutation when nondeterministic choices are introduced.
-/

/-- Choice-coupled finite-step reachability in $M_{\text{anneal}}$ along an
explicit sequence of admissible demonic choices. -/
inductive ReachesAtChoices (p : Program) :
    State → List Choice → State → Prop where
  | nil (s : State) : ReachesAtChoices p s [] s
  | cons {s₁ s₂ s₃ : State} {c : Choice} {cs : List Choice} :
      ValidChoice p s₁ c →
      evalStep p c s₁ = .step s₂ →
      ReachesAtChoices p s₂ cs s₃ →
      ReachesAtChoices p s₁ (c :: cs) s₃

/-- Admissible finite execution prefix in $M_{\text{anneal}}$ along `choices`,
including prefixes that stop before terminating or faulting. -/
def ValidPrefixAtChoices (p : Program) (q : Query)
    (choices : List Choice) : Prop :=
  ∃ s₀ s : State,
    initState p q = .ok s₀ ∧ ReachesAtChoices p s₀ choices s

/-- Choice-coupled outcome reachability in $M_{\text{anneal}}$: entry faults
consume `choices = []`, while post-entry transitions consume `prefixChoices ++
[c]`. -/
def ReachesResultAtChoices (p : Program) (q : Query)
    (choices : List Choice) (res : StepResult State TerminalOut) : Prop :=
  match initState p q with
  | .error k => choices = [] ∧ res = .fault k
  | .ok s₀ =>
    ∃ (prefixChoices : List Choice) (c : Choice) (s : State),
      choices = prefixChoices ++ [c] ∧
      ReachesAtChoices p s₀ prefixChoices s ∧
      ValidChoice p s c ∧
      evalStep p c s = res

/-- Choice-coupled observable terminal behavior of `(p, q)` in
$M_{\text{anneal}}$. -/
def BehaviorAtChoices (p : Program) (q : Query)
    (choices : List Choice) (out : TerminalOut) : Prop :=
  ReachesResultAtChoices p q choices (.done out)

/-- Choice-coupled divergence of `(p, q)` in $M_{\text{anneal}}$ along an
infinite choice stream `choiceStream : Nat → Choice`. -/
def DivergesAtChoices (p : Program) (q : Query)
    (choiceStream : Nat → Choice) : Prop :=
  ∃ s₀ : State,
    initState p q = .ok s₀ ∧
    ∃ trace : Nat → State,
      trace 0 = s₀ ∧
      ∀ n : Nat,
        ValidChoice p (trace n) (choiceStream n) ∧
        evalStep p (choiceStream n) (trace n) = .step (trace (n + 1))

/-!
## Multi-Body Program, Crate, and Proof-Unit Verification Judgments

The definitions below state the top-level per-body (`BodyVerified`),
program-wide (`ProgramVerified`), and captured-artifact (`CrateTheorem` and
`UnitTheorem`) obligations targeted by Anneal's verification pipeline.

Explicit semantic scoping notes for human auditors:
1. **Value-only entry memory (`callerMem = ⟨[]⟩`):** `BodyVerified` and
   `Specs.safety` quantify over value arguments `args : List Val` paired with
   empty caller memory `{ args := args, callerMem := ⟨[]⟩ }`, matching
   `initState`'s rejection of non-empty `callerMem` while pointer and reference
   entry parameters remain outside the supported domain.
2. **Multi-frame intra-crate and pinned-sysroot calls:**
   `TerminatorKind.call` pushes an intra-crate callee frame indexed in
   `p.bodies`. `callsAdmitted` refuses calls to `unsafe fn` callees, so no
   callee's `Specs.safety` is consulted at a call site; only the entry body's
   precondition constrains a run. `TerminatorKind.sysrootCall` steps into the
   pinned `sysrootNumBody op` (`core::num` verified at capture time against
   `tcx.instance_mir`); indirect and unmodeled external calls fault with
   `.fault .unsupported`.
3. **Fault-freedom vs. termination (`WellFormed` vs. `Diverges`):**
   `WellFormed` establishes absence of `.fault .undefined` (UB) and
   `.fault .unsupported` (unmodeled constructs) across all executions while
   permitting infinite loops (`Diverges`); termination or functional
   input-output contracts are expressed in `Specs.property`.
4. **Whole-crate completeness is an external producer obligation:**
   `CrateTheorem` checks `c.program.scope = .crate` and `ProgramVerified` over
   every body in `c.program.bodies`. Guaranteeing that `c.program.bodies`
   actually includes every executable body and reachable callee in the compiled
   crate (apart from the `--exclude-trait` impls described on
   `Trusted.MirAst.VerificationScope`) is an external obligation of the capture
   producer (such as a future `anneal-rustc-capture` emitter), not checked by
   `Trusted.MirSemantics` alone. -/

/-- Override `entryDefId` of `p` to execute body `defId` as the root function in
`initState` / `WellFormed` / `Behavior`. -/
noncomputable def entryProgForBody (p : Program) (defId : DefId) : Program :=
  { p with entryDefId := defId }

/-- Check that `args` matches the parameter types `locals[1..=argumentCount]` of
`body` in length and well-formed `Val.ty?`. -/
noncomputable def ValidEntryArgs (body : Body) (args : List Val) : Prop :=
  checkArgsMatch args ((body.locals.drop 1).take body.argumentCount) = true

/-- Check that all bodies in `bodies` carry non-empty, pairwise-distinct
`identity` keys so two functions can never collide in `Specs.safety`. Uses a
single pass over `bodies` into a balanced Red-Black Tree (`IdentityRbTree`) so
crate-scale captures stay $O(N \log N)$ and shallow within Lean's default
`maxRecDepth`. -/
noncomputable def bodiesHaveUniqueIdentities (bodies : List Body) : Bool :=
  bodiesHaveUniqueIdentitiesAux bodies .empty

/-- Unconditional static admission predicate for `(p, body)`: checks 64-bit
target layout, MIR semantic profile version 1, non-empty `body.identity`,
non-external body (`!body.isExternal`), non-empty basic blocks,
`argumentCount < locals.length`, in-bounds storage annotations, well-typed
`Discriminant` and `Cast` destinations and `Assert` conditions, supported local
types (`isSupportedScalarOrUnitTy`), valid intra-crate and pinned-sysroot
call sites (`callsAdmitted`), and—whenever `body` contains any call—all bodies
in `p.bodies` (`allCallBodiesStaticAdmitted`), even when `body` has
uninhabited (`MirTy.never`) parameters and `ValidEntryArgs body args` is
vacuously empty. -/
noncomputable def BodyStaticAdmitted (p : Program) (body : Body) : Bool :=
  singleBodyStaticAdmitted p body &&
    allCallBodiesStaticAdmitted p body &&
    !body.isExternal

/-- Verification judgment for a single MIR function body `body` at index `defId`
in `p`:
1. `getElem? p.bodies defId = some body` binds `body` to the indexed function
   body in `p` (preventing callers from passing an unrelated `body`—such as an
   uninhabited `MirTy.never`-parameter stub—while executing `p.bodies[defId]`);
2. `BodyStaticAdmitted p body = true` holds unconditionally (independent of
   whether `ValidEntryArgs body args` is inhabited); and
3. For every well-typed argument list `args` (with empty `callerMem := ⟨[]⟩`),
   assuming `safetyPre args` only when `body.isUnsafe = true`, executing
   `entryProgForBody p defId` on `{ args := args }` is `WellFormed` (never
   reaches `.fault .undefined` or `.fault .unsupported`; non-terminating loops
   remain permitted unless ruled out by `Specs.property`). In Profile v1,
   failing `Assert` terminators fail closed as `.fault .unsupported` (matching
   `M_ref`'s `PurePanicHooks` while panic lang-item shims remain unmodeled,
   checked by `CanaryD17AssertPanicAbortClaim`). -/
noncomputable def BodyVerified (p : Program) (defId : DefId) (body : Body)
    (safetyPre : List Val → Prop) : Prop :=
  getElem? p.bodies defId = some body ∧
  BodyStaticAdmitted p body = true ∧
  ∀ args : List Val,
    ValidEntryArgs body args →
    (body.isUnsafe = true → safetyPre args) →
    WellFormed (entryProgForBody p defId) { args := args }

/-- Specification bundle for a captured MIR crate or proof unit:
- `safety identity args`: caller-obligation safety precondition (over value
  arguments `args` with `callerMem = ⟨[]⟩`) for an `unsafe` function with
  canonical path `identity` (ignored on safe functions, where
  `body.isUnsafe = false`);
- `property p`: functional correctness or termination specification over `p`. -/
structure Specs where
  safety : String → List Val → Prop := fun _ _ => True
  property : Program → Prop := fun _ => True

/-- Captured MIR verification subject pairing `program : Program` with its
reviewed specification bundle `specs : Specs`, so top-level obligations
(`CrateTheorem` and `UnitTheorem`) take a single captured `Crate` value. -/
structure Crate where
  program : Program
  specs : Specs := ⟨fun _ _ => True, fun _ => True⟩

/-- Verification judgment for a non-empty program `p` and `specs`:
1. `p.pointerWidthBits = 64` and `p.mirProfileVersion = 1`;
2. `p.bodies` is non-empty and `p.entryDefId < p.bodies.length` (preventing
   vacuous satisfaction on empty body lists or dangling `entryDefId`s);
3. Every body in `p.bodies` has a non-empty, pairwise-distinct `identity`
   (`bodiesHaveUniqueIdentities p.bodies = true`);
4. Every body `(defId, body)` in `p.bodies` satisfies `BodyVerified` under
   `specs.safety body.identity`; and
5. `specs.property p` holds. -/
noncomputable def ProgramVerified (p : Program) (specs : Specs) : Prop :=
  Nat.beq p.pointerWidthBits 64 = true ∧
  Nat.beq p.mirProfileVersion 1 = true ∧
  !p.bodies.isEmpty = true ∧
  Nat.blt p.entryDefId p.bodies.length = true ∧
  bodiesHaveUniqueIdentities p.bodies = true ∧
  (∀ (defId : DefId) (body : Body),
    getElem? p.bodies defId = some body →
    BodyVerified p defId body (specs.safety body.identity)) ∧
  specs.property p

/-- Top-level one-argument verification obligation for a whole-crate capture
(`c.program.scope = .crate`). Completeness of `c.program.bodies` with respect
to the compiled Rust crate (including every executable body and reachable
callee, apart from the `--exclude-trait` impls described on
`Trusted.MirAst.VerificationScope`) is an external obligation of the capture
producer (such as a future `anneal-rustc-capture` emitter), not checked by this
predicate alone. -/
noncomputable def CrateTheorem (c : Crate) : Prop :=
  c.program.scope = .crate ∧ ProgramVerified c.program c.specs

/-- Top-level one-argument verification obligation for a selected proof-unit
capture (`c.program.scope = .unit`). -/
noncomputable def UnitTheorem (c : Crate) : Prop :=
  c.program.scope = .unit ∧ ProgramVerified c.program c.specs

/-!
## Profile v2 Memory- and Pointer-Aware Verification Judgments
-/

/-- Profile v2 small-step transition over `evalStepV2Choice` and
`ValidChoiceV2`. -/
noncomputable def StepV2 (p : Program) (s : State)
    (res : StepResult State TerminalOut) : Prop :=
  ∃ c : Choice, ValidChoiceV2 p s c ∧ evalStepV2Choice p c s = res

/-- Profile v2 unbounded finite-step reachability from `s₁` to `s₂`. -/
inductive ReachesV2 (p : Program) : State → State → Prop where
  | refl (s : State) : ReachesV2 p s s
  | tail {s₁ s₂ s₃ : State} :
      ReachesV2 p s₁ s₂ →
      StepV2 p s₂ (.step s₃) →
      ReachesV2 p s₁ s₃

/-- Profile v2 outcome reachability from `(p, q)` using `initStateV2` and
`StepV2`. -/
noncomputable def ReachesResultV2 (p : Program) (q : Query)
    (res : StepResult State TerminalOut) : Prop :=
  match initStateV2 p q with
  | .error k => res = .fault k
  | .ok s₀ => ∃ s : State, ReachesV2 p s₀ s ∧ StepV2 p s res

/-- Profile v2 all-prefix well-formedness (`initStateV2` succeeds, every
reachable state admits a valid choice, and no reachable step faults). -/
noncomputable def WellFormedV2 (p : Program) (q : Query) : Prop :=
  (∃ s₀ : State, initStateV2 p q = .ok s₀ ∧
    ∀ s : State, ReachesV2 p s₀ s → ∃ c : Choice, ValidChoiceV2 p s c) ∧
  (∀ k : FaultKind, ¬ ReachesResultV2 p q (.fault k))

/-- Profile v2 observable terminal behavior of `(p, q)`. -/
noncomputable def BehaviorV2 (p : Program) (q : Query) (out : TerminalOut) :
    Prop :=
  ReachesResultV2 p q (.done out)

/-- Profile v2 divergence of `(p, q)`: an infinite productive step trace from
`initStateV2 p q`. Note that `.aborted` under `--panic abort` is modeled as a
terminal outcome (`.done (.aborted _)`), not an infinite step trace, even
though the unverified panic runtime or hook may diverge instead of aborting the
process; accordingly, `¬ DivergesV2 p q` makes no termination claim on paths
that reach `.aborted`. -/
noncomputable def DivergesV2 (p : Program) (q : Query) : Prop :=
  ∃ s₀ : State,
    initStateV2 p q = .ok s₀ ∧
    ∃ trace : Nat → State,
      trace 0 = s₀ ∧
      ∀ n : Nat, StepV2 p (trace n) (.step (trace (n + 1)))

/-- Profile v2 universal partial-correctness contract satisfaction. -/
noncomputable def SatisfiesPostV2 (p : Program) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  WellFormedV2 p q ∧ ∀ out : TerminalOut, BehaviorV2 p q out → post out

/-- Profile v2 entry validity predicate over `q : Query`:
1. `q.callerMem` has valid distinct non-zero `allocId`s (`validCallerMemory`);
2. `q.args` matches `locals[1..=argumentCount]` (`checkArgsMatchV2`);
3. every reference (`&T`, `&mut T`, `&[T]`, `&mut [T]`) and owned heap handle
   (`Vec`, `Box`, or self-recursive struct) passed at entry obeys
   `refsValidInMemList` (reference validity plus initialized, `decodeValV2`
   pointee bytes, narrowing quantification for unsafe callers over uninit
   memory, plus owned-buffer validity and handle/buffer self-alias and cycle
   rejection via `ownedValidInMem` and `recOwnedValidFromV2`) and pairwise
   disjointness across mutable borrows and owned heap buffers — both by-value
   (including nested buffers) and reachable behind reference arguments with
   mutability narrowed by reference mutability (`valueAccessSpansList` and
   `spansPairwiseDisjoint`), while thin and slice raw pointers remain
   unconstrained (and wide raw `dyn Trait` pointers enforce valid vtable
   metadata while leaving their data pointers unconstrained, so unsafe
   functions must explicitly discharge raw pointer safety in `SpecsV2.safety`);
4. the heap buffers owned by the arguments, by value or through references,
   form a forest disjoint from every uniquely held argument's storage
   (`ownedTreeOkV2`).

Items 3 and 4 are hypotheses of `BodyVerifiedV2`, not runtime checks, so
anything they require beyond Rust's actual contract narrows the quantified
inputs. Three parts rest on rules that are not settled upstream or are
library rather than language invariants, and receipts record them as
assumptions:
- (i) Every `&T`/`&mut T`/`&[T]` argument points to an initialized, valid
  pointee. The Reference calls this point debated
  (`src/behavior-considered-undefined.md:195-199`, `rust-lang/reference`
  `ad35aca481751a06afeb23820a672b0f3b11a476`):

  > "* A reference or [`Box<T>`] must be aligned and non-null, it cannot be
  >   [dangling], and it must point to a valid value (in case of dynamically
  >   sized types, using the actual dynamic type of the pointee as determined
  >   by the metadata). Note that the last point (about pointing to a valid
  >   value) remains a subject of some debate."

  Miri does not enforce it recursively by default. If Rust relaxes it, a
  caller could legally pass `&mut u8` to uninitialized memory, and a body
  verified under this hypothesis could read it and hit UB that the proof
  never covered.
- (ii) Every non-zero-sized `&mut` argument points into a `.mut` allocation.
  Zero-byte `&mut` spans (`lay.size == 0` or `len * lay.size == 0`, such as
  `&mut ()` or promoted `.rodata` `&mut []`) are accepted in `.shared`
  allocations regardless of the backing allocation's size, because zero-byte
  spans mutate no bytes (`src/behavior-considered-undefined.md:50-57`,
  `rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`). By
  contrast, upstream `rustc` CTFE validity
  (`compiler/rustc_const_eval/src/interpret/validity.rs:778-779,821-838`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) tests the
  allocation's size (`size != Size::ZERO`) rather than the pointee span; gating
  on pointee span is intentionally more permissive for runtime callers and
  strictly widens `ValidEntryArgsV2`.
- (iii) Item 4: owned buffers form a tree. This is the safety invariant of
  `Box` and `Vec`, which own their allocation uniquely through `Unique<T>`
  (`library/core/src/ptr/unique.rs:7-15`, same pin):

  > "A wrapper around a raw non-null `*mut T` that indicates that the
  > possessor of this wrapper owns the referent. Useful for building
  > abstractions like `Box<T>`, `Vec<T>`, `String`, and `HashMap<K, V>`.
  >
  > Unlike `*mut T`, `Unique<T>` behaves "as if" it were an instance of `T`.
  > It implements `Send`/`Sync` if `T` is `Send`/`Sync`. It also implies
  > the kind of strong aliasing guarantees an instance of `T` can expect:
  > the referent of the pointer should not be modified without a unique path
  > to its owning Unique."

  (Rewrapped here.)

  It is not language-level validity, so an `unsafe` caller that passes two
  owners of one buffer, or a buffer that holds its own owner, is outside the
  quantified inputs. Without it the model admits such states, and a body that
  drops the owned value can free the storage it then writes.

  This is stricter than Rust in one case: a `Box` or `Vec` whose pointer
  carries provenance owns that allocation here even when it owns zero bytes
  (a zero-sized element type, or zero capacity), and the tree condition
  applies to it as to any other owned buffer. Rust lets such a handle point
  into storage that something else owns
  (`library/alloc/src/vec/mod.rs:552-553`, same pin):

  > "If `T` is a zero-sized type or the capacity is zero, `ptr` need
  > only be non-null and aligned."

  (Rewrapped here.) Safe code does not build them: `Vec::new` and `Box::new`
  of a zero-sized value use `NonNull::dangling`, which carries no provenance
  and owns nothing. -/
noncomputable def ValidEntryArgsV2 (body : Body) (q : Query) : Prop :=
  let paramTys := (body.locals.drop 1).take body.argumentCount
  let entryMem := entryMemoryWithCaller q.callerMem
  validCallerMemory q.callerMem = true ∧
  checkArgsMatchV2 q.args paramTys = true ∧
  refsValidInMemList entryMem paramTys q.args = true ∧
  spansPairwiseDisjoint (valueAccessSpansList entryMem paramTys q.args) = true ∧
  if !tyListHasDynV2 paramTys then
    ownedTreeOkV2 entryMem paramTys q.args = true
  else
    refsValidInMemListWithVTables body.vtables entryMem paramTys q.args = true ∧
    spansPairwiseDisjoint
      (valueAccessSpansListWithVTables body.vtables entryMem paramTys q.args) = true ∧
    ownedTreeOkWithVTablesV2 body.vtables entryMem paramTys q.args = true

/-- Check that all vtable method slot indices are pairwise distinct. -/
noncomputable def vtableMethodSlotsDistinct :
    List Nat → List VTableMethodEntry → Bool
  | _, [] => true
  | seen, e :: rest =>
    !natListContains e.slotIdx seen &&
      vtableMethodSlotsDistinct (e.slotIdx :: seen) rest

/-- Static well-formedness of one `VTableMethodEntry` against `(p, concreteTy)`:
callee body exists in `p.bodies`, is non-external and safe, takes at least
`self`, and `self` (`locals[1]`) matches `.ref (shared|mut) concreteTy`. -/
noncomputable def vtableMethodEntryAdmittedV2 (p : Program)
    (concreteTy : MirTy) (e : VTableMethodEntry) : Bool :=
  match getElem? p.bodies e.callee with
  | none => false
  | some calleeBody =>
    !calleeBody.isExternal &&
      !calleeBody.isUnsafe &&
      Nat.blt 0 calleeBody.argumentCount &&
      Nat.blt calleeBody.argumentCount calleeBody.locals.length &&
      match getElem? calleeBody.locals 1 with
      | none => false
      | some recvTy =>
        MirTy.beq recvTy
          (.ref (if e.requiresMut then .mut else .shared) concreteTy)

/-- Static well-formedness of one `VTableDesc` against `p`. -/
noncomputable def vtableDescAdmittedV2 (p : Program) (vt : VTableDesc) : Bool :=
  isDynV2ConcreteTyCore vt.concreteTy &&
    (match layoutOfTyV2 vt.concreteTy with
     | none => false
     | some lay => Nat.beq lay.size vt.size && Nat.beq lay.alignLog2 vt.alignLog2) &&
    vtableMethodSlotsDistinct [] vt.methods &&
    vt.methods.all (vtableMethodEntryAdmittedV2 p vt.concreteTy)

/-- Check whether `(traitId, concreteTy)` appears in `seen`. -/
noncomputable def vtableKeyContains (traitId : Nat) (concreteTy : MirTy) :
    List (Nat × MirTy) → Bool
  | [] => false
  | (tid, cty) :: rest =>
    (Nat.beq tid traitId && MirTy.beq cty concreteTy) ||
      vtableKeyContains traitId concreteTy rest

/-- Check that `(vt.traitId, vt.concreteTy)` keys are pairwise distinct across
`vtables`, preventing duplicate entries from silently shadowing later entries
in `findVTableIdV2`. -/
noncomputable def vtableKeysDistinct :
    List (Nat × MirTy) → List VTableDesc → Bool
  | _, [] => true
  | seen, vt :: rest =>
    !vtableKeyContains vt.traitId vt.concreteTy seen &&
      vtableKeysDistinct ((vt.traitId, vt.concreteTy) :: seen) rest

/-- Return `true` when `vtables` contains at least one inhabited `VTableDesc`
matching `traitId`. -/
noncomputable def hasVTableForTraitId (traitId : Nat) : List VTableDesc → Bool
  | [] => false
  | vt :: rest =>
    (Nat.beq vt.traitId traitId && isInhabitedV2Ty vt.concreteTy) ||
      hasVTableForTraitId traitId rest

mutual
  /-- Return `true` when every `MirTy.dynTrait tid` and `MirTy.dynMetadata tid`
  appearing in `ty` has at least one matching `VTableDesc` entry in `vtables`.
  Prevents vacuously uninhabited `ValidEntryArgsV2` domains when a body
  references a trait object or metadata type with zero vtable descriptors. -/
  noncomputable def tyDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
      MirTy → Bool
    | .dynTrait tid | .dynMetadata tid => hasVTableForTraitId tid vtables
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListDynTraitIdsAdmittedV2 vtables fs
    | .ref _ p | .rawPtr _ p | .slice p | .array p _ | .vec p | .box p
    | .rangeTo p | .rangeFrom p | .range p | .option p
    | .unsafeCell p | .atomic p =>
      tyDynTraitIdsAdmittedV2 vtables p
    | .recAdt _ defn => tyDynTraitIdsAdmittedV2 vtables defn
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _ | .unit
    | .never
    | .char
    | .str | .ordering
    | .enum _
    | .recSelf _
    | .unsupported
    | .fmtFormatter
    | .fnDef _
    | .fnPtr _ => true

  /-- Elementwise `tyDynTraitIdsAdmittedV2`. -/
  noncomputable def tyListDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
      List MirTy → Bool
    | [] => true
    | t :: ts =>
      tyDynTraitIdsAdmittedV2 vtables t &&
        tyListDynTraitIdsAdmittedV2 vtables ts
end

/-- Check `tyDynTraitIdsAdmittedV2` on any `MirTy` carried by a projection. -/
noncomputable def projElemDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    ProjectionElem → Bool
  | .field _ ty => tyDynTraitIdsAdmittedV2 vtables ty
  | .deref | .constantIndex _ _ _ | .subslice _ _ _ | .downcast _ | .index _
  | .unsupported =>
    true

/-- Check `tyDynTraitIdsAdmittedV2` across all projections in `place`. -/
noncomputable def placeDynTraitIdsAdmittedV2 (vtables : List VTableDesc)
    (place : Place) : Bool :=
  place.projection.all (projElemDynTraitIdsAdmittedV2 vtables)

/-- Check `tyDynTraitIdsAdmittedV2` on `operand` (constant type or place
projections). -/
noncomputable def operandDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    Operand → Bool
  | .copy p | .move p => placeDynTraitIdsAdmittedV2 vtables p
  | .constant c => tyDynTraitIdsAdmittedV2 vtables c.ty

/-- Elementwise `operandDynTraitIdsAdmittedV2`. -/
noncomputable def operandListDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    List Operand → Bool
  | [] => true
  | op :: ops =>
    operandDynTraitIdsAdmittedV2 vtables op &&
      operandListDynTraitIdsAdmittedV2 vtables ops

/-- Check `tyDynTraitIdsAdmittedV2` on every type, place, and operand in `rv`.
-/
noncomputable def rvalueDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    Rvalue → Bool
  | .use op | .useRetag op | .unaryOp _ op =>
    operandDynTraitIdsAdmittedV2 vtables op
  | .binaryOp _ lhs rhs =>
    operandDynTraitIdsAdmittedV2 vtables lhs &&
      operandDynTraitIdsAdmittedV2 vtables rhs
  | .cast _ op ty =>
    operandDynTraitIdsAdmittedV2 vtables op &&
      tyDynTraitIdsAdmittedV2 vtables ty
  | .discriminant p | .ref _ p | .addressOf _ p | .fakeAddressOf p =>
    placeDynTraitIdsAdmittedV2 vtables p
  | .aggregateTuple fields =>
    operandListDynTraitIdsAdmittedV2 vtables fields
  | .aggregateArray elemTy elems =>
    tyDynTraitIdsAdmittedV2 vtables elemTy &&
      operandListDynTraitIdsAdmittedV2 vtables elems
  | .repeat_ op elemTy _ =>
    operandDynTraitIdsAdmittedV2 vtables op &&
      tyDynTraitIdsAdmittedV2 vtables elemTy
  | .aggregateRangeTo elemTy op | .aggregateRangeFrom elemTy op =>
    tyDynTraitIdsAdmittedV2 vtables elemTy &&
      operandDynTraitIdsAdmittedV2 vtables op
  | .aggregateRange elemTy startOp endOp =>
    tyDynTraitIdsAdmittedV2 vtables elemTy &&
      operandDynTraitIdsAdmittedV2 vtables startOp &&
      operandDynTraitIdsAdmittedV2 vtables endOp
  | .aggregateOption _ innerTy none =>
    tyDynTraitIdsAdmittedV2 vtables innerTy
  | .aggregateOption _ innerTy (some op) =>
    tyDynTraitIdsAdmittedV2 vtables innerTy &&
      operandDynTraitIdsAdmittedV2 vtables op
  | .aggregateStruct structTy fields | .aggregateAdtEnum structTy _ fields =>
    tyDynTraitIdsAdmittedV2 vtables structTy &&
      operandListDynTraitIdsAdmittedV2 vtables fields
  | .aggregateUnion unionTy _ valOp =>
    tyDynTraitIdsAdmittedV2 vtables unionTy &&
      operandDynTraitIdsAdmittedV2 vtables valOp
  | .aggregateRawPtr pointeeTy _ dataOp metaOp =>
    tyDynTraitIdsAdmittedV2 vtables pointeeTy &&
      operandDynTraitIdsAdmittedV2 vtables dataOp &&
      operandDynTraitIdsAdmittedV2 vtables metaOp
  | .reifyFnPtr _ opnd ty =>
    operandDynTraitIdsAdmittedV2 vtables opnd &&
      tyDynTraitIdsAdmittedV2 vtables ty
  | .aggregateOrdering _ | .unsupported => true

/-- Check `tyDynTraitIdsAdmittedV2` on `stmt`. -/
noncomputable def stmtDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    StatementKind → Bool
  | .assign dst rv =>
    placeDynTraitIdsAdmittedV2 vtables dst &&
      rvalueDynTraitIdsAdmittedV2 vtables rv
  | .placeMention p => placeDynTraitIdsAdmittedV2 vtables p
  | .intrinsicAssume cond => operandDynTraitIdsAdmittedV2 vtables cond
  | .intrinsicCopyNonoverlapping elem src dst count =>
    tyDynTraitIdsAdmittedV2 vtables elem &&
      operandDynTraitIdsAdmittedV2 vtables src &&
      operandDynTraitIdsAdmittedV2 vtables dst &&
      operandDynTraitIdsAdmittedV2 vtables count
  | .setDiscriminant p _ => placeDynTraitIdsAdmittedV2 vtables p
  | .storageLive _ | .storageDead _ | .nop | .unsupported => true

/-- Check `tyDynTraitIdsAdmittedV2` on every `MirTy` carried by a
`CoreCallOp`. -/
noncomputable def coreCallOpDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    CoreCallOp → Bool
  | .sliceIndexRange _ ty | .sliceIndexRangeFrom _ ty | .sliceIsEmpty ty
  | .sliceSplitAt _ ty
  | .memReplace ty
  | .memSizeOf ty
  | .memZeroed ty
  | .memSizeOfVal ty
  | .memAlignOfVal ty
  | .optionIsSome ty
  | .optionIsNone ty
  | .optionTake ty
  | .optionUnwrap ty
  | .tryBranchOption ty
  | .fromResidualOption ty
  | .defaultVal ty
  | .ptrAdd _ ty
  | .ptrIsNull _ ty
  | .ptrIsAligned _ ty
  | .ptrReadUnaligned _ ty
  | .ptrWriteUnaligned ty
  | .ptrCopyNonoverlapping _ ty
  | .ptrCopyFromNonoverlapping ty
  | .memSwap ty
  | .ptrOffset _ ty
  | .ptrSub _ ty
  | .ptrWrappingOffset _ ty
  | .ptrWrappingAdd _ ty
  | .ptrWrappingSub _ ty
  | .ptrByteOffset _ ty
  | .ptrByteAdd _ ty
  | .ptrByteSub _ ty
  | .ptrWrappingByteOffset _ ty
  | .ptrWrappingByteAdd _ ty
  | .ptrWrappingByteSub _ ty
  | .ptrNull _ ty
  | .ptrSliceFromRawParts _ ty
  | .ptrRead _ ty
  | .ptrWrite ty
  | .ptrCopy _ ty
  | .ptrCopyFrom ty
  | .ptrSwap ty
  | .sliceAsPtr ty
  | .sliceAsMutPtr ty
  | .sliceFromRawParts ty
  | .sliceFromRawPartsMut ty
  | .manuallyDropNew ty
  | .manuallyDropIntoInner ty
  | .manuallyDropDeref _ ty
  | .nonNullNewUnchecked ty
  | .unsafeCellNew ty | .unsafeCellGet ty | .unsafeCellRawGet ty
  | .unsafeCellGetMut ty | .unsafeCellIntoInner ty
  | .cellNew ty | .cellAsPtr ty | .cellGet ty | .cellSet ty
  | .cellReplace ty | .cellGetMut ty | .cellIntoInner ty
  | .atomicNew ty | .atomicLoad ty | .atomicStore ty | .atomicSwap ty
  | .atomicCompareExchange ty | .atomicCompareExchangeWeak ty
  | .atomicFetchAdd ty | .atomicFetchSub ty | .atomicFetchAnd ty
  | .atomicFetchOr ty | .atomicFetchXor ty | .atomicFetchMax ty
  | .atomicFetchMin ty | .atomicAsPtr ty | .atomicGetMut ty
  | .atomicIntoInner ty
  | .arrayEq ty _ | .vecNew ty | .vecWithCapacity ty | .boxNew ty
  | .partialEqNe ty | .scalarClone ty
  | .simdSplat ty | .simdFromArray ty | .simdToArray ty =>
    tyDynTraitIdsAdmittedV2 vtables ty
  | .tryBranchResult ok err | .fromResidualResult ok err
  | .resultIsOk ok err | .resultIsErr ok err =>
    tyDynTraitIdsAdmittedV2 vtables ok && tyDynTraitIdsAdmittedV2 vtables err
  | .sliceLen | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex
  | .numIsMultipleOf _ _ | .numNextMultipleOf _ _ | .numDivCeil _ _
  | .numCheckedAdd _ _ | .numCheckedMul _ _ | .numCheckedSub _ _
  | .numCheckedShl _ _ | .numSaturatingAdd _ _ | .numSaturatingSub _ _
  | .numSaturatingMul _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numRotateLeft _ _ | .numRotateRight _ _
  | .numLeadingZeros _ _ | .numCountOnes _ _
  | .numTrailingZeros _ _ | .numCountZeros _ _ | .numSwapBytes _ _
  | .numReverseBits _ _ | .numToLe _ _ | .numFromLe _ _ | .numToBe _ _
  | .numFromBe _ _ | .numNextPowerOfTwo _ _ | .numIsPowerOfTwo _
  | .numOverflowingAdd _ _ | .numOverflowingSub _ _ | .numOverflowingMul _ _
  | .nonZeroGet _ _ | .nonZeroNew _ _ | .nonZeroNewUnchecked _ _
  | .cmpMin _ _ | .cmpMax _ _ | .strAsBytes | .ptrCast _ | .cmpClamp _ _ | .fmtWriteStr
  | .refIntPartialEq _ _ _ | .refIntOrdCmp _ _ | .unitPartialEq _
  | .usizeUncheckedSub
  | .intToLeBytes _ _ | .intFromLeBytes _ _ | .intToBeBytes _ _
  | .intFromBeBytes _ _ | .intToNeBytes _ _ | .intFromNeBytes _ _
  | .panicAbort | .vecLen | .vecPush | .vecResize | .vecExtendFromSlice
  | .vecIndex | .vecIndexMut | .vecDeref | .vecDerefMut | .vecReserve
  | .boxFromVec | .boxDeref | .boxDerefMut | .boxClone
  | .atomicFence | .atomicCompilerFence | .spinLoop => true

/-- Check `tyDynTraitIdsAdmittedV2` on any `MirTy` carried by `CallVia`. -/
noncomputable def callViaDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    CallVia → Bool
  | .boxClone pointee => tyDynTraitIdsAdmittedV2 vtables pointee
  | .refPartialEq _ | .partialOrd _ _ => true

/-- Check that every `traitId` referenced in `term` (directly via
`.vtableCall`, or via types in operands, destination place, `CoreCallOp`, or
`CallVia`) has at least one matching `VTableDesc` in `vtables`. -/
noncomputable def terminatorDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    TerminatorKind → Bool
  | .goto _ | .return_ | .unreachable | .unwindResume | .unsupported => true
  | .switchInt discr _ => operandDynTraitIdsAdmittedV2 vtables discr
  | .assert cond _ _ _ _ => operandDynTraitIdsAdmittedV2 vtables cond
  | .call _ args dst _ _ | .sysrootCall _ args dst _ _
  | .callNe _ args dst _ _ =>
    operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .coreCall op args dst _ _ =>
    coreCallOpDynTraitIdsAdmittedV2 vtables op &&
      operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .callVia via _ args dst _ _ =>
    callViaDynTraitIdsAdmittedV2 vtables via &&
      operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .vtableCall traitId _ args dst _ _ =>
    hasVTableForTraitId traitId vtables &&
      operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .callIndirect _ func args dst _ _ =>
    operandDynTraitIdsAdmittedV2 vtables func &&
      operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .osSync _ _ _ _ _ => false
  | .drop place _ _ => placeDynTraitIdsAdmittedV2 vtables place

/-- Check `stmtDynTraitIdsAdmittedV2` and `terminatorDynTraitIdsAdmittedV2` on
one basic block. -/
noncomputable def bbDynTraitIdsAdmittedV2 (vtables : List VTableDesc)
    (bb : BasicBlock) : Bool :=
  bb.statements.all (stmtDynTraitIdsAdmittedV2 vtables) &&
    terminatorDynTraitIdsAdmittedV2 vtables bb.terminator

/-- Return `true` when every `traitId` referenced by any `.dynTrait`,
`.dynMetadata`, or `.vtableCall` in `body` (locals, statements, rvalues, and
terminators) has at least one matching `VTableDesc` entry in `vtables`.
Ensures `Body.vtables := []` / `Program.vtables := []` defaults fail closed on
every body mentioning trait objects and prevents vacuously uninhabited
`ValidEntryArgsV2` domains. -/
noncomputable def bodyDynTraitIdsAdmittedV2 (vtables : List VTableDesc)
    (body : Body) : Bool :=
  tyListDynTraitIdsAdmittedV2 vtables body.locals &&
    body.basicBlocks.all (bbDynTraitIdsAdmittedV2 vtables)

/-- Static admission and body-to-program consistency of `p.vtables` and
`body.vtables` (reduces to `true` by `rfl` when both are empty and `body`
references no `dynTrait`/`dynMetadata`/`vtableCall`). -/
noncomputable def programVTablesAdmittedV2 (p : Program) (body : Body) : Bool :=
  ((p.vtables.isEmpty && body.vtables.isEmpty) ||
      vtableDescListBeq body.vtables p.vtables) &&
    Nat.blt p.vtables.length (Nat.pow 2 64) &&
    vtableKeysDistinct [] p.vtables &&
    p.vtables.all (vtableDescAdmittedV2 p) &&
    bodyDynTraitIdsAdmittedV2 p.vtables body

/-- Combined self-recursive-type and vtable-descriptor static admission (keeps
`BodyStaticAdmittedV2`'s 14-conjunct boolean shape unchanged). -/
noncomputable def programRecTysAndVTablesAdmittedV2 (p : Program) (body : Body) :
    Bool :=
  programRecTysAdmittedV2 p && programVTablesAdmittedV2 p body

/-- Unconditional static admission predicate for executable (non-external)
Profile v2 bodies (`p.mirProfileVersion = 2`, `body.isExternal = false`) and
`(p, body)`, which also rejects bodies that mix reference and non-fake
raw-pointer locals (`bodyMixesRefsAndRawPtrsV2`), misuse
`Rvalue.fakeAddressOf` (`bodyFakeAddressOfValidV2`), expose two-level `&&int`
references in function signatures (`bodyHasNestedRefSignatureV2`), belong to
a program whose self-recursive struct types are ill-formed or incoherent
(`programRecTysAdmittedV2`), or carry incoherent vtable descriptors
(`programVTablesAdmittedV2`). -/
noncomputable def BodyStaticAdmittedV2 (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 2 &&
    !stringIsEmpty body.identity &&
    !(body.isExternal || body.basicBlocks.isEmpty) &&
    Nat.blt body.argumentCount body.locals.length &&
    storageAnnotationsInBounds body &&
    discriminantTypesValidV2 body &&
    castTypesValid body &&
    assertConditionTypesValid body &&
    !bodyMixesRefsAndRawPtrsV2 body &&
    bodyFakeAddressOfValidV2 body &&
    !bodyHasNestedRefSignatureV2 body &&
    body.locals.all isSupportedV2LocalTy &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Static admission predicate for an external stub body
(`body.isExternal = true`) under Profile v2: requires 64-bit target layout,
Profile v2, non-empty `identity`, empty `basicBlocks` (no executable body),
exact signature-only `locals` (`locals.length = argumentCount + 1`), no
reference/raw-pointer mixing or nested `&&int` signature types, all signature
types in `isSupportedV2LocalTy`, and coherent self-recursive struct types and
vtable descriptors in `p`. -/
noncomputable def StubBodyStaticAdmittedV2 (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 2 &&
    !stringIsEmpty body.identity &&
    body.isExternal &&
    body.basicBlocks.isEmpty &&
    Nat.beq body.locals.length (body.argumentCount + 1) &&
    !bodyMixesRefsAndRawPtrsV2 body &&
    !bodyHasNestedRefSignatureV2 body &&
    body.locals.all isSupportedV2LocalTy &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Profile v2 static admission predicate used by `MirProfileV2`: admits
non-external bodies via `BodyStaticAdmittedV2` and external stub declarations
(`body.isExternal = true`) via `StubBodyStaticAdmittedV2`. -/
noncomputable def MirBodyAdmittedV2 (p : Program) (body : Body) : Bool :=
  if body.isExternal then
    StubBodyStaticAdmittedV2 p body
  else
    BodyStaticAdmittedV2 p body

/-- Profile v2 verification judgment for a single body `body` at index `defId`
in `p`, quantifying over both `q.args` and caller-supplied heap/stack memory
`q.callerMem`.

`BodyVerifiedV2` is an internal building block, not a complete per-body
obligation. It establishes that `body` executes without undefined behavior
under its own `safetyPre`, but it does not discharge the safety precondition
of any intra-crate `unsafe fn` that `body` calls: `bodyCallAdmittedV2` admits
such callees, and their bodies run inside the caller's execution without
checking the callee's `specs.safety`. The complete per-body obligation is
`BodyVerifiedWithCallSafetyV2`, which adds `CallSiteSafetyV2` whenever
`programHasUnsafeCallV2 p = true`. `ProgramVerifiedV2` (and through it
`CrateTheoremV2` and `UnitTheoremV2`) quantifies over
`BodyVerifiedWithCallSafetyV2`, never over `BodyVerifiedV2` directly, and the
target audit rejects a canonical root that does otherwise
(`TrustedBoundary.verifyCallSafetyWiring`).

Profile v2 does not model Rust's aliasing rules (Stacked Borrows or Tree
Borrows). Reference validity and mutable-reference disjointness are checked
only for entry arguments (`ValidEntryArgsV2`), for the arguments of
intra-crate calls (`evalCallV2`), and for returned values (`evalTerminatorV2`
and `evalReturnToCallerV2`). References created inside a body are checked
only for liveness, bounds, alignment, mutability, and initialization
(`refValidInMem`). For bodies containing references, excluding non-fake
raw-pointer locals via `BodyStaticAdmittedV2` (and, for every callee frame,
`bodyCallAdmittedV2`) with `bodyMixesRefsAndRawPtrsV2` prevents deriving
conflicting `&mut` references from raw pointers, while raw-pointer-only bodies
omit intra-body aliasing checks (`Stacked` or `Tree Borrows`, recorded in
receipt assumptions).

Under opt-in `--panic abort` (`p.panicStrategy = .abort`,
`p.hasLocalPanicHandler = false`), failed safe `Assert`s, admitted
`core::panicking::{panic, panic_nounwind}` calls (`CoreCallOp.panicAbort`),
and safe panics of admitted `core`/`alloc` contracts
(`execCoreCallOpWithMemOutcome` returning `.panicked`: out-of-bounds slice and
array ranges and `Vec` indices, `slice::{split_at, split_at_mut}` past length,
`Option::unwrap` on `None`, and `Vec` capacity overflow) terminate cleanly as
`.aborted` carrying post-mutation `CallerMemory`, so `BodyVerifiedV2` alone
permits safe-panic aborts; panic-freedom under `--panic abort` requires an
explicit `EffectMaskV2.noAbort` `SafeContractV2` obligation in
`SpecsV2.property`. Crates defining a crate-local `#[panic_handler]`
(`p.hasLocalPanicHandler = true`) keep failing safe `Assert`s,
`CoreCallOp.panicAbort` calls, and safe `core`/`alloc` contract panics
fail-closed as `.fault .unsupported`. Note that Profile v2 `.assert` /
`.panicAbort` / `.coreCall` `.aborted` paths do not yet have a `lean-miri`
simulation proof (both `M_ref` and `ProfileV2RefMachine` fail closed via
`PurePanicHooks` while panic lang-item shims remain unmodeled). -/
noncomputable def BodyVerifiedV2 (p : Program) (defId : DefId) (body : Body)
    (safetyPre : Query → Prop) : Prop :=
  getElem? p.bodies defId = some body ∧
  BodyStaticAdmittedV2 p body = true ∧
  ∀ q : Query,
    ValidEntryArgsV2 body q →
    (body.isUnsafe = true → safetyPre q) →
    WellFormedV2 (entryProgForBody p defId) q

/-- Profile v2 specification bundle pairing query-level `safety` (receiving both
arguments and `callerMem`) with program-wide `property`. -/
structure SpecsV2 where
  safety : String → Query → Prop := fun _ _ => True
  property : Program → Prop := fun _ => True

/-- Profile v2 captured MIR verification subject pairing `program : Program`
with `specs : SpecsV2`. -/
structure CrateV2 where
  program : Program
  specs : SpecsV2 := ⟨fun _ _ => True, fun _ => True⟩

/-- Return `true` when any vtable method in `ms` targets an `unsafe` body in
`p`. -/
noncomputable def vtableMethodsCallUnsafe (p : Program) :
    List VTableMethodEntry → Bool
  | [] => false
  | m :: rest =>
    (match getElem? p.bodies m.callee with
     | some b => b.isUnsafe
     | none => false) || vtableMethodsCallUnsafe p rest

/-- Return `true` when any vtable descriptor in `vts` contains a method
targeting an `unsafe` body in `p`. -/
noncomputable def vtablesCallUnsafe (p : Program) : List VTableDesc → Bool
  | [] => false
  | vt :: rest =>
    vtableMethodsCallUnsafe p vt.methods || vtablesCallUnsafe p rest

/-- Return `true` when terminator `term` can invoke an intra-crate `unsafe fn`
body in `p`. -/
noncomputable def terminatorCallsUnsafeV2 (p : Program) : TerminatorKind → Bool
  | .call callee _ _ _ _
  | .callNe callee _ _ _ _
  | .callVia _ callee _ _ _ _ =>
    match getElem? p.bodies callee with
    | some b => b.isUnsafe
    | none => false
  | .vtableCall _ _ _ _ _ _ => vtablesCallUnsafe p p.vtables
  | .callIndirect _ _ _ _ _ _ => p.bodies.any (fun b => b.isUnsafe)
  | _ => false

/-- Return `true` when any basic block in `bbs` terminates with a call to an
intra-crate `unsafe fn` body in `p`. -/
noncomputable def bbsCallUnsafeV2 (p : Program) : List BasicBlock → Bool
  | [] => false
  | bb :: rest => terminatorCallsUnsafeV2 p bb.terminator || bbsCallUnsafeV2 p rest

/-- Return `true` when any body in `bodies` contains a call to an intra-crate
`unsafe fn` body in `p`. -/
noncomputable def bodiesCallUnsafeV2 (p : Program) : List Body → Bool
  | [] => false
  | b :: rest => bbsCallUnsafeV2 p b.basicBlocks || bodiesCallUnsafeV2 p rest

/-- Return `true` when `p` contains any intra-crate call terminator targeting
an `unsafe fn` body in `p.bodies`. Reduces to `false` by `rfl` on programs
without calls to `unsafe fn` callees. -/
noncomputable def programHasUnsafeCallV2 (p : Program) : Bool :=
  bodiesCallUnsafeV2 p p.bodies

/-- Extract the immediate argument values from a freshly pushed callee frame's
parameter slots (`locals[1 ..= argumentCount]`), returning `none` if any
parameter slot is unexpectedly non-immediate or uninitialized. -/
noncomputable def extractImmediateArgs : List LocalSlot → Option (List Val)
  | [] => some []
  | .immediate (some v) :: rest =>
    match extractImmediateArgs rest with
    | some vs => some (v :: vs)
    | none => none
  | _ :: _ => none

/-- Call-site safety-precondition discharge obligation for Profile v2: whenever
a reachable step `s → s'` from `(p, q)` pushes a new frame `calleeFrame` onto
the call stack for an intra-crate `unsafe fn` body `calleeBody`, the evaluated
call-site argument values and current memory (`⟨s'.mem.allocations⟩`) must
satisfy `safetyFn calleeBody.identity callQ` (failing closed as `False` if
parameter slots are unexpectedly non-immediate). -/
noncomputable def CallSiteSafetyV2 (p : Program)
    (safetyFn : String → Query → Prop) (q : Query) : Prop :=
  ∀ s₀ s s' : State,
    initStateV2 p q = .ok s₀ →
    ReachesV2 p s₀ s →
    StepV2 p s (.step s') →
    Nat.blt s.frames.length s'.frames.length = true →
    ∀ calleeFrame rest,
      s'.frames = calleeFrame :: rest →
      ∀ calleeBody,
        getElem? p.bodies calleeFrame.defId = some calleeBody →
        calleeBody.isUnsafe = true →
        match extractImmediateArgs
            ((calleeFrame.locals.drop 1).take calleeBody.argumentCount) with
        | some argVals =>
          safetyFn calleeBody.identity
            { args := argVals, callerMem := ⟨s'.mem.allocations⟩ }
        | none => False

/-- Per-body Profile v2 verification obligation including call-site
`specs.safety` discharge whenever `p` contains any intra-crate call to an
`unsafe fn` (`programHasUnsafeCallV2 p = true`). Reduces definitionally (`rfl`)
to `BodyVerifiedV2 p defId body (specs.safety body.identity)` on programs with
no calls to `unsafe fn` callees (where `CallSiteSafetyV2` holds vacuously). -/
@[reducible] noncomputable def BodyVerifiedWithCallSafetyV2 (p : Program)
    (defId : DefId) (body : Body) (specs : SpecsV2) : Prop :=
  match programHasUnsafeCallV2 p with
  | false => BodyVerifiedV2 p defId body (specs.safety body.identity)
  | true =>
    BodyVerifiedV2 p defId body (specs.safety body.identity) ∧
    ∀ q : Query,
      ValidEntryArgsV2 body q →
      (body.isUnsafe = true → specs.safety body.identity q) →
      CallSiteSafetyV2 (entryProgForBody p defId) specs.safety q

/-- Profile v2 program-wide verification judgment for `p`
(`mirProfileVersion = 2`) and `specs : SpecsV2`. When `p` calls an intra-crate
`unsafe fn` callee (`programHasUnsafeCallV2 p = true`), every verified body
must additionally discharge the callee's `specs.safety` precondition at every
reachable call site (`CallSiteSafetyV2`). -/
noncomputable def ProgramVerifiedV2 (p : Program) (specs : SpecsV2) : Prop :=
  Nat.beq p.pointerWidthBits 64 = true ∧
  Nat.beq p.mirProfileVersion 2 = true ∧
  !p.bodies.isEmpty = true ∧
  Nat.blt p.entryDefId p.bodies.length = true ∧
  bodiesHaveUniqueIdentities p.bodies = true ∧
  (∀ (defId : DefId) (body : Body),
    getElem? p.bodies defId = some body →
    BodyVerifiedWithCallSafetyV2 p defId body specs) ∧
  specs.property p

/-- Profile v2 top-level one-argument verification obligation for a whole-crate
capture (`c.program.scope = .crate`). Completeness of `c.program.bodies` is the
same external producer obligation as for `CrateTheorem`. -/
noncomputable def CrateTheoremV2 (c : CrateV2) : Prop :=
  c.program.scope = .crate ∧ ProgramVerifiedV2 c.program c.specs

/-- Profile v2 top-level one-argument verification obligation for a selected
proof-unit (`Trusted.MirSemantics.UnitTheoremV2`). -/
noncomputable def UnitTheoremV2 (c : CrateV2) : Prop :=
  c.program.scope = .unit ∧ ProgramVerifiedV2 c.program c.specs

/-- Allowed terminal-effect mask for Profile v2 postcondition contracts
(fail-closed by default: unwinding and aborting paths are forbidden unless
explicitly enabled; termination is expressed separately via `¬ DivergesV2`). -/
structure EffectMaskV2 where
  allowAbort : Bool := false
  noUnwind : Bool := true

/-- Effect mask that rejects unwinding and aborting paths
(`allowAbort := false`, `noUnwind := true`). -/
def EffectMaskV2.noAbort : EffectMaskV2 :=
  { allowAbort := false, noUnwind := true }

/-- Profile v2 contract specification for partial-domain functions. The six
contract vocabulary declarations (`EffectMaskV2`, `EffectMaskV2.noAbort`,
`SafeContractV2`, `SafeContractV2.post`, `SatisfiesSafeContractV2`, and
`BodySatisfiesSafeContractV2`) are rooted in `TrustedBoundary.lean` via
`Trusted.MirSemantics.SafeContractSoundnessClaimV2` and instantiated by user
specifications in `SpecsV2.property`:
- `behaviorPre q`: behavioral / non-panic domain precondition;
- `effects`: terminal-effect mask controlling whether `.unwound` / `.aborted`
  are permitted (defaults fail-closed to `EffectMaskV2.noAbort`);
- `postReturn q out`: postcondition when execution returns `out`;
- `postAbort q callerMem`: postcondition on post-mutation `CallerMemory` when
  execution aborts (defaults fail-closed to `False`);
- `postUnwind q callerMem`: postcondition on post-mutation `CallerMemory` when
  execution unwinds under `--panic unwind` (defaults fail-closed to `False`). -/
structure SafeContractV2 where
  behaviorPre : Query → Prop := fun _ => True
  effects : EffectMaskV2 := { allowAbort := false }
  postReturn : Query → Out → Prop := fun _ _ => True
  postAbort : Query → CallerMemory → Prop := fun _ _ => False
  postUnwind : Query → CallerMemory → Prop := fun _ _ => False

/-- Terminal-outcome predicate induced by `contract : SafeContractV2` on entry
query `q`. -/
noncomputable def SafeContractV2.post (contract : SafeContractV2)
    (q : Query) : TerminalOut → Prop
  | .returned out => contract.postReturn q out
  | .unwound callerMem =>
    contract.effects.noUnwind = false ∧ contract.postUnwind q callerMem
  | .aborted callerMem =>
    contract.effects.allowAbort = true ∧ contract.postAbort q callerMem

/-- Satisfaction of `contract : SafeContractV2` by `p` at entry `q` under
`contract.behaviorPre q`. -/
noncomputable def SatisfiesSafeContractV2 (p : Program) (q : Query)
    (contract : SafeContractV2) : Prop :=
  contract.behaviorPre q → SatisfiesPostV2 p q (contract.post q)

/-- Body-level `SafeContractV2` judgment quantifying over all
`ValidEntryArgsV2` inputs for `body` at `defId` in `p`. -/
noncomputable def BodySatisfiesSafeContractV2 (p : Program) (defId : DefId)
    (body : Body) (contract : SafeContractV2) : Prop :=
  getElem? p.bodies defId = some body ∧
  BodyStaticAdmittedV2 p body = true ∧
  ∀ q : Query,
    ValidEntryArgsV2 body q →
    SatisfiesSafeContractV2 (entryProgForBody p defId) q contract

/-! ## Tree Borrows Execution Predicates (`MirProfileV3Tb`)

Outer theorem-stating boundary for Profile v3 Tree Borrows
(`mirProfileVersion = 3`), lifting Profile v2's static
`!bodyMixesRefsAndRawPtrsV2` prohibition while keeping all other static
well-formedness checks and fail-closed boundaries intact. -/

/-- Static admission for executable Tree Borrows bodies
(`mirProfileVersion = 3`): identical to `BodyStaticAdmittedV2` except lifting
`!bodyMixesRefsAndRawPtrsV2` (while still rejecting
`bodyMixesHeapHandleAndRawPtrTb` for `Vec`/`Box` encapsulation) and permitting
`isSupportedTbLocalTy`. -/
noncomputable def BodyStaticAdmittedTb (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 3 &&
    !stringIsEmpty body.identity &&
    !(body.isExternal || body.basicBlocks.isEmpty) &&
    Nat.blt body.argumentCount body.locals.length &&
    storageAnnotationsInBounds body &&
    discriminantTypesValidV2 body &&
    castTypesValid body &&
    assertConditionTypesValid body &&
    !bodyHasNestedRefSignatureV2 body &&
    bodyFakeAddressOfValidV2 body &&
    body.locals.all isSupportedTbLocalTy &&
    !bodyMixesHeapHandleAndRawPtrTb body &&
    !(bodyHasRawPtrLocalTb body && vtablesHaveHeapHandleTb p.vtables) &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Static admission for external stub bodies under `mirProfileVersion = 3`. -/
noncomputable def StubBodyStaticAdmittedTb (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 3 &&
    !stringIsEmpty body.identity &&
    body.isExternal && body.basicBlocks.isEmpty &&
    Nat.beq body.locals.length (body.argumentCount + 1) &&
    !bodyHasNestedRefSignatureV2 body &&
    body.locals.all isSupportedTbLocalTy &&
    !bodyMixesHeapHandleAndRawPtrTb body &&
    !(bodyHasRawPtrLocalTb body && vtablesHaveHeapHandleTb p.vtables) &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Unified body admission under Tree Borrows (`MirProfileV3Tb`). -/
noncomputable def MirBodyAdmittedTb (p : Program) (body : Body) : Bool :=
  if body.isExternal then StubBodyStaticAdmittedTb p body
  else BodyStaticAdmittedTb p body

/-- Choice admissibility under `StateTb`. -/
noncomputable def ValidChoiceTb (_p : Program) (_s : StateTb)
    (c : Choice) : Prop :=
  c = 0

/-- Single-step relation under `StateTb`. -/
noncomputable def StepTbWith (p : Program) (progMeta : TbProgramMeta)
    (s : StateTb) (res : StepResult StateTb TerminalOut) : Prop :=
  ∃ c : Choice, ValidChoiceTb p s c ∧ evalStepTbWith p progMeta c s = res

/-- Finite-step reachability under `StateTb`. -/
inductive ReachesTbWith (p : Program) (progMeta : TbProgramMeta) :
    StateTb → StateTb → Prop where
  | refl (s : StateTb) : ReachesTbWith p progMeta s s
  | tail {s₁ s₂ s₃ : StateTb} :
      ReachesTbWith p progMeta s₁ s₂ →
      StepTbWith p progMeta s₂ (.step s₃) →
      ReachesTbWith p progMeta s₁ s₃

/-- Outcome reachability under `StateTb`. -/
noncomputable def ReachesResultTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) (res : StepResult StateTb TerminalOut) : Prop :=
  match initStateTbWith p progMeta q with
  | .error k => res = .fault k
  | .ok s₀ =>
    ∃ s : StateTb, ReachesTbWith p progMeta s₀ s ∧ StepTbWith p progMeta s res

/-- All-prefix well-formedness under Tree Borrows. -/
noncomputable def WellFormedTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) : Prop :=
  (∃ s₀ : StateTb, initStateTbWith p progMeta q = .ok s₀ ∧
    ∀ s : StateTb, ReachesTbWith p progMeta s₀ s →
      ∃ c : Choice, ValidChoiceTb p s c) ∧
  (∀ k : FaultKind, ¬ ReachesResultTbWith p progMeta q (.fault k))

/-- Terminal behavior under `StateTb`. -/
noncomputable def BehaviorTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) (out : TerminalOut) : Prop :=
  ReachesResultTbWith p progMeta q (.done out)

/-- Divergence predicate under `StateTb`. -/
noncomputable def DivergesTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) : Prop :=
  ∃ s₀ : StateTb,
    initStateTbWith p progMeta q = .ok s₀ ∧
    ∃ trace : Nat → StateTb,
      trace 0 = s₀ ∧
      ∀ n : Nat, StepTbWith p progMeta (trace n) (.step (trace (n + 1)))

/-- Check that entry arguments match `body`'s parameter list under Tree Borrows
(`ValidEntryArgsTbWith`), supporting `&dyn Tr` pointee sizes and `UnsafeCell`
metadata while enforcing `spansPairwiseDisjoint` over `Unpin` mutable
reference and heap-handle parameters (matching `initStateTbWith`) and
`ownedTreeOkV2` over `Vec`/`Box` heap buffers (matching `ValidEntryArgsV2`). -/
noncomputable def ValidEntryArgsTbWith (entryMeta : TbTypeMeta)
    (body : Body) (q : Query) : Prop :=
  let paramTys := (body.locals.drop 1).take body.argumentCount
  let tbEntryMem := entryMemoryForArgsV2 q.callerMem paramTys q.args
  validCallerMemory q.callerMem = true ∧
  checkArgsMatchV2 q.args paramTys = true ∧
  entryRefsValidTb entryMeta tbEntryMem 1 paramTys q.args body.vtables = true ∧
  ((entryMeta.implicitWrites ||
      paramTys.any (fun t => tyHasHeapHandleV2 t || tyHasNestedHeapHandleV2 t) ||
      (tyListHasDynV2 paramTys && vtablesHaveHeapHandleTb body.vtables)) = true →
    spansPairwiseDisjoint
      (tbEntryValueSpans entryMeta tbEntryMem 1 paramTys q.args body.vtables) = true) ∧
  if !tyListHasDynV2 paramTys then
    ownedTreeOkV2 tbEntryMem paramTys q.args = true
  else
    ownedTreeOkWithVTablesV2 body.vtables tbEntryMem paramTys q.args = true

/-- Zero-meta entry domain predicate used by `MirProfileV3Tb`. -/
noncomputable def ValidEntryArgsTb (body : Body) (q : Query) : Prop :=
  ValidEntryArgsTbWith { localFacts := [] } body q

/-- Call-site safety-precondition discharge obligation for Profile v3 Tree
Borrows (`MirProfileV3Tb`): whenever a reachable step `s → s'` from `(p, q)`
pushes a new frame `calleeTb` for an intra-crate `unsafe fn` body `calleeBody`,
the evaluated call-site arguments and current memory (`⟨s'.mem.allocations⟩`)
must satisfy `safetyFn calleeBody.identity callQ`. -/
noncomputable def CallSiteSafetyTbWith (p : Program) (progMeta : TbProgramMeta)
    (safetyFn : String → Query → Prop) (q : Query) : Prop :=
  ∀ s₀ s s' : StateTb,
    initStateTbWith p progMeta q = .ok s₀ →
    ReachesTbWith p progMeta s₀ s →
    StepTbWith p progMeta s (.step s') →
    Nat.blt s.frames.length s'.frames.length = true →
    ∀ calleeTb rest,
      s'.frames = calleeTb :: rest →
      ∀ calleeBody,
        getElem? p.bodies calleeTb.frame.defId = some calleeBody →
        calleeBody.isUnsafe = true →
        match extractImmediateArgs
            ((calleeTb.frame.locals.drop 1).take calleeBody.argumentCount) with
        | some argVals =>
          safetyFn calleeBody.identity
            { args := argVals, callerMem := ⟨s'.mem.allocations⟩ }
        | none => False

end Trusted.MirSemantics

end
