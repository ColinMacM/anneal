-- anneal-trust-tier: candidate:mir_semantics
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
public import Init.Data.List.Basic
public import Init.Data.Int.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics

@[expose] public section

namespace Anneal.Generics

open Trusted.MirAst Trusted.MirSemantics

/-!
# Generic Body-Family Claim Shapes, Hypothesis Classes, and Scope
(`Anneal.Generics.ClaimShape`)

Zero-TCB (`theory/`) specification and transfer layer for verifying generic
Rust items once over closed `Trusted.MirAst` / `Trusted.MirSemantics`
(`MirProfileV2`), without adding type-parameter constructors to `MirTy`:

1. **Instantiation arguments (`GenArgs`) and body families (`BodyFamily`):**
   Represents generic arguments as four positional lists (`tys`, `consts`,
   `layouts`, `callees`) plus the instance identity `instName : String`.
2. **Claim shapes (`UniversalSafeClaim`, `InstanceScopedClaim`):**
   States universal verification over `(p : Program, a : GenArgs)` at Type 0
   with empty `levelParams`, proves the `∀`-elimination transfer theorem
   (`universal_instantiate`), and defines explicit finite-list instance scope
   membership (`instanceListed`).
3. **Hypothesis vocabulary & anti-vacuity (`HypClass`, `PredicateDisposition`,
   `safetyHypVocabOk`, `UniversalWitness`):** Encodes the seven permitted
   safety-claim hypothesis classes, `predicates_of` disposition mapping, and
   non-vacuity witness obligations, with negative canaries.
-/

/-! ## 1. Instantiation Arguments and Structural Equality -/

/-- Closed instantiation arguments supplying a member of a generic body
family `GenArgs → Body` using only Type-0 `Trusted.MirAst` carriers. -/
structure GenArgs where
  tys : List MirTy
  consts : List Int
  layouts : List StructLayout
  enumLayouts : List AdtEnumLayout := []
  callees : List DefId
  instName : String

/-- Kernel-reducible elementwise equality on `List Int`. -/
noncomputable def intListBeq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && intListBeq xs ys
  | _, _ => false

/-- Elementwise structural equality on `List StructLayout`. -/
noncomputable def structLayoutListBeq :
    List StructLayout → List StructLayout → Bool
  | [], [] => true
  | x :: xs, y :: ys => StructLayout.beq x y && structLayoutListBeq xs ys
  | _, _ => false

/-- Elementwise structural equality on `List AdtEnumLayout`. -/
noncomputable def adtEnumLayoutListBeq :
    List AdtEnumLayout → List AdtEnumLayout → Bool
  | [], [] => true
  | x :: xs, y :: ys => AdtEnumLayout.beq x y && adtEnumLayoutListBeq xs ys
  | _, _ => false

/-- Exact structural equality on `GenArgs`. -/
noncomputable def GenArgs.beq (a b : GenArgs) : Bool :=
  MirTy.beqList a.tys b.tys &&
    intListBeq a.consts b.consts &&
    structLayoutListBeq a.layouts b.layouts &&
    adtEnumLayoutListBeq a.enumLayouts b.enumLayouts &&
    natListBeq a.callees b.callees &&
    (a.instName == b.instName)

/-- Empty `GenArgs` for a non-generic body treated as a singleton family. -/
def GenArgs.empty (instName : String) : GenArgs :=
  { tys := [], consts := [], layouts := [], enumLayouts := [], callees := [],
    instName := instName }

/-! ## 2. Body Families, Program Well-Formedness, and Claim Shapes -/

/-- A generic item lowered once into a family of concrete MIR bodies. -/
abbrev BodyFamily := GenArgs → Body

/-- Instantiation-indexed caller safety precondition. -/
abbrev SpecFamily := GenArgs → Query → Prop

/-- Default unguarded safety specification for whole-crate quantified family
obligations (no caller precondition). -/
def defaultSafetySpec : SpecFamily := fun _ _ => True

/-- Instantiation-indexed hypothesis predicate over `(p, a)`. -/
abbrev HypFamily := Program → GenArgs → Prop

/-- Program-level Profile v2 well-formedness required to instantiate universal
generic claims (`pointerWidthBits = 64`, `mirProfileVersion = 2`, non-empty
`bodies`, valid `entryDefId`, pairwise-distinct `Body.identity`). -/
def ProgramWfV2 (p : Program) : Prop :=
  Nat.beq p.pointerWidthBits 64 = true ∧
  Nat.beq p.mirProfileVersion 2 = true ∧
  !p.bodies.isEmpty = true ∧
  Nat.blt p.entryDefId p.bodies.length = true ∧
  bodiesHaveUniqueIdentities p.bodies = true

/-- Body-level Profile v2 safety judgment at `(p, defId, body)` without
re-asserting list lookup (which `BodyVerifiedV2` conjoins). -/
def BodySafeV2 (p : Program) (defId : DefId) (body : Body)
    (safetyPre : Query → Prop) : Prop :=
  BodyStaticAdmittedV2 p body = true ∧
  ∀ q : Query,
    ValidEntryArgsV2 body q →
    (body.isUnsafe = true → safetyPre q) →
    WellFormedV2 (entryProgForBody p defId) q

/-- Promote `BodySafeV2` plus `p.bodies[defId]? = some body` directly to
`Trusted.MirSemantics.BodyVerifiedV2`. -/
theorem bodyVerifiedV2_of_bodySafeV2 {p : Program} {defId : DefId}
    {body : Body} {safetyPre : Query → Prop}
    (hAt : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hSafe : BodySafeV2 p defId body safetyPre) :
    BodyVerifiedV2 p defId body safetyPre :=
  ⟨hAt, hSafe.1, hSafe.2⟩

/-- Universal generic safety claim over `(p, a)` at Type 0 (empty
`levelParams`). Any closed site proving `ProgramWfV2 p`, `hyp p a`, and
`Trusted.MirSemantics.getElem? p.bodies defId = some (family a)` obtains
`BodyVerifiedV2`. -/
def UniversalSafeClaim (family : BodyFamily) (spec : SpecFamily)
    (hyp : HypFamily) : Prop :=
  ∀ (p : Program) (a : GenArgs) (defId : DefId),
    ProgramWfV2 p →
    Trusted.MirSemantics.getElem? p.bodies defId = some (family a) →
    hyp p a →
    BodySafeV2 p defId (family a) (spec a)

/-- Universal `∀`-elimination transfer: specialize a `UniversalSafeClaim` at
any closed `(p, a, defId)` satisfying `ProgramWfV2 p`, body placement, and
`hyp p a` to obtain `Trusted.MirSemantics.BodyVerifiedV2`. -/
theorem universal_instantiate
    {family : BodyFamily} {spec : SpecFamily} {hyp : HypFamily}
    (hUniv : UniversalSafeClaim family spec hyp)
    {p : Program} {a : GenArgs} {defId : DefId}
    (hWf : ProgramWfV2 p)
    (hAt : Trusted.MirSemantics.getElem? p.bodies defId = some (family a))
    (hHyp : hyp p a) :
    BodyVerifiedV2 p defId (family a) (spec a) :=
  bodyVerifiedV2_of_bodySafeV2 hAt (hUniv p a defId hWf hAt hHyp)

/-- Program-level `ProgramVerifiedV2` assembly from a per-body verification
proof (useful when combining universal instantiations across `p.bodies`). -/
theorem programVerifiedV2_of_wf
    {p : Program} {specs : SpecsV2}
    (hWf : ProgramWfV2 p)
    (hBodies : ∀ (defId : DefId) (body : Body),
      Trusted.MirSemantics.getElem? p.bodies defId = some body →
      BodyVerifiedWithCallSafetyV2 p defId body specs)
    (hProp : specs.property p) :
    ProgramVerifiedV2 p specs :=
  ⟨hWf.1, hWf.2.1, hWf.2.2.1, hWf.2.2.2.1, hWf.2.2.2.2, hBodies, hProp⟩

/-! ## 3. Hypothesis Vocabulary and Anti-Vacuity -/

/-- Closed seven-class hypothesis vocabulary permitted in safety-shaped
universal claims. Behavioral `TraitSpec` hypotheses are excluded from safety
claims. -/
inductive HypClass where
  | admission
  | builtinBound
  | layout
  | programLink
  | unsafeTraitContract
  | containment
  | constAssertion

/-- Disposition of an elaborated `rustc` `predicates_of` predicate during
universal capture (either mapped to a `HypClass` or explicitly irrelevant under
Profile v2 exclusions). -/
inductive PredicateDisposition where
  | mapped (cls : HypClass)
  | erasedLifetime
  | threadIsolation
  | unpinOrAuto
  | maybeSized
  | unusedSafeTraitBound

/-- Tagged hypothesis entry pairing a `HypClass` tag with its `Prop`. -/
structure HypItem where
  cls : HypClass
  prop : Prop

/-- Conjunction of a list of tagged hypotheses. -/
def hypConjunction (items : List HypItem) : Prop :=
  @List.rec HypItem (fun _ => Prop) True (fun item _ ih => item.prop ∧ ih) items

/-- Policy marker indicating whether a list of claim hypothesis kinds belongs
strictly to the seven safety classes (excluding behavioral trait specs). -/
inductive ClaimHypothesisKind where
  | safetyClass (cls : HypClass)
  | behavioralTraitSpec (traitName : String)

/-- Kernel-reducible safety-claim hypothesis vocabulary check: rejects any
`behavioralTraitSpec` entry. -/
noncomputable def safetyHypVocabOk : List ClaimHypothesisKind → Bool
  | [] => true
  | .safetyClass _ :: rest => safetyHypVocabOk rest
  | .behavioralTraitSpec _ :: _ => false

/-- Non-vacuity witness for a universal claim with non-trivial hypotheses:
exhibits one closed program `p₀`, instantiation `a₀`, and body slot `defId₀`
satisfying `ProgramWfV2`, body placement, and `hyp p₀ a₀`. -/
def UniversalWitness (family : BodyFamily) (hyp : HypFamily) : Prop :=
  ∃ (p₀ : Program) (a₀ : GenArgs) (defId₀ : DefId),
    ProgramWfV2 p₀ ∧
    Trusted.MirSemantics.getElem? p₀.bodies defId₀ = some (family a₀) ∧
    hyp p₀ a₀

/-- Witnessed universal safety claim bundling `UniversalSafeClaim` with an
explicit anti-vacuity witness `UniversalWitness`. -/
structure WitnessedUniversalClaim
    (family : BodyFamily) (spec : SpecFamily) (hyp : HypFamily) : Prop where
  claim : UniversalSafeClaim family spec hyp
  witness : UniversalWitness family hyp

/-! ## 4. Instance-Scoped Claims and Citation Boundary -/

/-- One verified closed instantiation entry in an instance-scoped claim. -/
structure InstanceScopeEntry where
  args : GenArgs
  defId : DefId
  body : Body

/-- Check whether `a` is syntactically listed in `listed`. -/
noncomputable def instanceListed (listed : List GenArgs) (a : GenArgs) : Bool :=
  listed.any (fun item => GenArgs.beq item a)

/-- Instance-scoped verification claim over an explicit finite list of closed
instantiations. Callers may cite this claim only when `instanceListed` accepts
their recorded arguments. -/
def InstanceScopedClaim
    (entries : List InstanceScopeEntry)
    (spec : SpecFamily)
    (pOf : InstanceScopeEntry → Program) : Prop :=
  ∀ e : InstanceScopeEntry,
    e ∈ entries →
    ProgramWfV2 (pOf e) ∧
    BodyVerifiedV2 (pOf e) e.defId e.body (spec e.args)

/-- Citing an instance-scoped claim requires membership in `listed`. -/
def canCiteInstanceScoped (listed : List GenArgs) (a : GenArgs) : Prop :=
  instanceListed listed a = true

theorem unlisted_instance_cannot_cite
    {listed : List GenArgs} {a : GenArgs}
    (hNot : instanceListed listed a = false) :
    ¬ canCiteInstanceScoped listed a := by
  intro hCite
  unfold canCiteInstanceScoped at hCite
  rw [hNot] at hCite
  nomatch hCite

/-! ## 5. Kernel-Checked Canaries -/

/-- Negative canary: a behavioral trait spec in a safety claim's hypothesis
list is rejected by `safetyHypVocabOk`. -/
theorem canary_behavioral_spec_rejected_in_safety :
    safetyHypVocabOk
      [.safetyClass .builtinBound, .behavioralTraitSpec "Ord"] = false :=
  rfl

/-- Positive canary: safety hypotheses drawn strictly from the seven permitted
classes pass `safetyHypVocabOk`. -/
theorem canary_safety_vocab_accepted :
    safetyHypVocabOk
      [ .safetyClass .admission,
        .safetyClass .builtinBound,
        .safetyClass .layout,
        .safetyClass .programLink,
        .safetyClass .unsafeTraitContract,
        .safetyClass .containment,
        .safetyClass .constAssertion ] = true :=
  rfl

/-- Negative canary: contradictory hypotheses (`False`) can never satisfy
`UniversalWitness` (no anti-vacuity witness exists). -/
theorem canary_contradictory_hyp_not_witnessed (family : BodyFamily) :
    ¬ UniversalWitness family (fun _ _ => False) := by
  intro h
  cases h with
  | intro _ h1 =>
    cases h1 with
    | intro _ h2 =>
      cases h2 with
      | intro _ h3 =>
        exact h3.2.2

/-- `HypClass.programLink` obligation for a closed monomorphic callee slot in
`GenArgs.callees`: binds `calleeId` to a safe `extern "Rust"`, Profile v2
call-admitted, verified-safe `Body` in `p.bodies` matching `expectedIdentity`,
return local (`locals[0] = some retTy`), and parameter locals
(`locals[1..=argumentCount] = paramTys`). -/
def ClosedCalleeLinkedV2 (p : Program) (calleeId : DefId)
    (expectedIdentity : String)
    (paramTys : List MirTy) (retTy : MirTy) : Prop :=
  ∃ calleeBody : Body,
    Trusted.MirSemantics.getElem? p.bodies calleeId = some calleeBody ∧
    calleeBody.identity = expectedIdentity ∧
    calleeBody.isUnsafe = false ∧
    calleeBody.abi = AbiKind.rust ∧
    calleeBody.argumentCount = paramTys.length ∧
    Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy ∧
    (calleeBody.locals.drop 1).take calleeBody.argumentCount = paramTys ∧
    Trusted.MirSemantics.bodyCallAdmittedV2 calleeBody = true ∧
    BodySafeV2 p calleeId calleeBody (fun _ => True)

/-- `HypClass.programLink` obligation for an open safe trait-method callee slot
in `GenArgs.callees`: binds `calleeId` to a safe `extern "Rust"`, Profile v2
call-admitted, verified-safe `Body` in `p.bodies` whose return local
(`locals[0]`) and parameter locals (`locals[1..=argumentCount]`) match
`(retTy, paramTys)`. -/
def TraitCalleeLinkedV2 (p : Program) (calleeId : DefId)
    (paramTys : List MirTy) (retTy : MirTy) : Prop :=
  ∃ calleeBody : Body,
    Trusted.MirSemantics.getElem? p.bodies calleeId = some calleeBody ∧
    calleeBody.isUnsafe = false ∧
    calleeBody.abi = AbiKind.rust ∧
    calleeBody.argumentCount = paramTys.length ∧
    Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy ∧
    (calleeBody.locals.drop 1).take calleeBody.argumentCount = paramTys ∧
    Trusted.MirSemantics.bodyCallAdmittedV2 calleeBody = true ∧
    BodySafeV2 p calleeId calleeBody (fun _ => True)

/-- Every body linked by `TraitCalleeLinkedV2` has an admitted Profile v2 ABI
and passes `bodyCallAdmittedV2`. -/
theorem traitCalleeLinkedV2_abi_admitted {p : Program} {cid : DefId}
    {paramTys : List MirTy} {retTy : MirTy}
    (h : TraitCalleeLinkedV2 p cid paramTys retTy) :
    ∃ calleeBody : Body,
      Trusted.MirSemantics.getElem? p.bodies cid = some calleeBody ∧
      Trusted.MirSemantics.abiAdmittedV2 calleeBody.abi = true ∧
      Trusted.MirSemantics.bodyCallAdmittedV2 calleeBody = true := by
  cases h with
  | intro b hb =>
    refine ⟨b, hb.1, ?_, hb.2.2.2.2.2.2.1⟩
    rw [hb.2.2.1]
    rfl

/-- Negative canary: an `unsafe fn` body cannot satisfy `TraitCalleeLinkedV2`. -/
theorem canary_traitCalleeLinkedV2_rejects_unsafe
    {p : Program} {cid : DefId} {b : Body}
    {paramTys : List MirTy} {retTy : MirTy}
    (hAt : Trusted.MirSemantics.getElem? p.bodies cid = some b)
    (hUnsafe : b.isUnsafe = true) :
    ¬ TraitCalleeLinkedV2 p cid paramTys retTy := by
  intro h
  cases h with
  | intro b' hb' =>
    have hEq : b' = b := Option.some.inj (Eq.trans hb'.1.symm hAt)
    have hFalse : b'.isUnsafe = false := hb'.2.1
    rw [hEq, hUnsafe] at hFalse
    nomatch hFalse

/-- Negative canary: a closed callee whose arity disagrees with `paramTys`
cannot satisfy `ClosedCalleeLinkedV2` (blocks `PointLink`-style signature
spoofing). -/
theorem canary_closedCalleeLinkedV2_rejects_wrong_arity
    {p : Program} {cid : DefId} {b : Body} {expectedId : String}
    {paramTys : List MirTy} {retTy : MirTy}
    (hAt : Trusted.MirSemantics.getElem? p.bodies cid = some b)
    (hNe : b.argumentCount ≠ paramTys.length) :
    ¬ ClosedCalleeLinkedV2 p cid expectedId paramTys retTy := by
  intro h
  cases h with
  | intro b' hb' =>
    have hEq : b' = b := Option.some.inj (Eq.trans hb'.1.symm hAt)
    have hArity : b'.argumentCount = paramTys.length := hb'.2.2.2.2.1
    rw [hEq] at hArity
    exact hNe hArity

/-- Negative canary: a trait callee that fails `BodySafeV2` (e.g. a reachable
`unreachable` terminator) cannot satisfy `TraitCalleeLinkedV2` (blocks
`BoundsLink`-style faulting-body spoofing). -/
theorem canary_traitCalleeLinkedV2_rejects_unsafe_body
    {p : Program} {cid : DefId} {b : Body}
    {paramTys : List MirTy} {retTy : MirTy}
    (hAt : Trusted.MirSemantics.getElem? p.bodies cid = some b)
    (hNotSafe : ¬ BodySafeV2 p cid b (fun _ => True)) :
    ¬ TraitCalleeLinkedV2 p cid paramTys retTy := by
  intro h
  cases h with
  | intro b' hb' =>
    have hEq : b' = b := Option.some.inj (Eq.trans hb'.1.symm hAt)
    have hSafe : BodySafeV2 p cid b' (fun _ => True) := hb'.2.2.2.2.2.2.2
    rw [hEq] at hSafe
    exact hNotSafe hSafe

/-- Negative canary: an instance-scoped claim over `[u32]` cannot be cited at
`u64`. -/
theorem canary_unlisted_instance_rejected :
    ¬ canCiteInstanceScoped
      [{ tys := [.int .i32 false], consts := [], layouts := [],
         callees := [], instName := "f::<u32>" }]
      { tys := [.int .i64 false], consts := [], layouts := [],
        callees := [], instName := "f::<u64>" } := by
  apply unlisted_instance_cannot_cite
  rfl

end Anneal.Generics

end
