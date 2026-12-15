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
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.Int.Basic
public import Init.SimpLemmas
public import Trusted.Framework
public import Trusted.Framework.Instances
public import Trusted.Framework.Link
public import Trusted.MirAst
public import Trusted.MirSemantics.Boundary
public import Trusted.CppAst
public import Trusted.CppSemantics
public import Anneal.InitLemmas
public import Anneal.ClassicalEm
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.CppEquiv
public import Anneal.ElfX86
public import Anneal.Framework
public import Anneal.Framework.Link
public import Anneal.Framework.ExtensibleLink
public import Anneal.Framework.AssuranceConservation

public section

/-!
# Three-Language Mixed-Binary Composition Canary
(`Anneal.Framework.MixedBinaryCanary`)

Concrete, kernel-checked, Pass-1 (`0`-TCB, `0` `noncomputable`,
`0` `._unsafe_rec`, `0` `partial`, `0` `sorry`) three-language mixed-binary
composition canary complementing the `Unit`-only composition canaries in
`Anneal.Framework.LinkCanaries` (which remain unchanged):

1. **Layer 0 — Rust Wrapper (`Trusted.MirAst`, `MirProfileV2`,
   `AssuranceConservation.withUnbridgedBoundary`):** A concrete `MirProfileV2`
   program containing `mixed_canary::rust_wrapper` (`u32 -> u32`, wrapping
   `+ 1`) and an external C11 callee declaration `c11_scale_helper`, wrapped
   across an `extern "C"` unwind-to-abort trampoline via
   `AssuranceConservation.withUnbridgedBoundary` (`unwindToAbortTransform`) and
   lifted via `AssuranceConservation.withAttributedBoundaryLedger`. Because
   `evalStepV2` does not substitute external stub contracts at MIR call sites
   (calls to `isExternal = true` stubs fault `.unsupported`),
   this `0`-TCB canary overrides `bodyIsExternal` locally on `MBase` to
   register `c11_scale_helper` as an external stub and proves an independent
   concrete body for `rust_wrapper`.
2. **Layer 1 — C11 Helper (`Trusted.CppAst`, `CppProfileRung0`):** A concrete
   Rung-0 C11 program with explicit `CppLangPolicy.littleEndian := true`,
   `CppFieldDecl.isConst := false` on `struct MixedHeader`, and
   `CppLocalDecl.isConst := false` on locals, containing verified local helper
   `c11_scale_helper` (`uint32_t -> uint32_t`, wrapping `+ 4`) and external leaf
   declaration `asm_x86_leaf` (`isExternal := true`). Because `CppProfileRung0`
   calls `bodyRuntimeAdmitted` at `.call` terminators (which rejects
   `isExternal := true` with `.fault .unsupported`), `c11_scale_helper` is an
   independent concrete body linked to `asm_x86_leaf` at the contract-refinement
   level rather than via a live C11 `.call` into an external body.
3. **Layer 2 — x86-64 `.o` Leaf (`Anneal.ElfX86`):** Real x86-64 machine-code
   bytes `[0xF3, 0x0F, 0x1E, 0xFA, 0x8D, 0x47, 0x07, 0xC3]`
   (`endbr64; leal 0x7(%rdi), %eax; retq`), decoded via
   `Anneal.ElfX86.decodeStream`, certified for 1-to-1 coverage
   (`localDecodeCoverageOk`), System V leaf SFI
   (`StraightLineLeafAbiFixedBasesCert`), clean YMM state, and dead status
   flags, with operational evaluation over decoded instructions returning
   `(edi + 7) mod 2^32`.
4. **Contract-Level Composition, Honest Gap Conservation, Non-Vacuity &
   Negative Sanity Checks:** Instantiates
   `ExtensibleLink.ThreeHopLinkedEnvelopes`,
   `ExtensibleLink.DagLinkedEnvelope`, `CrossLangLinkedTheorem`, and
   `AssuranceConservation.AttributedSimLinkTheorem noRing0PinnedSim`. Internal
   stub declarations (`c11_scale_helper`, `asm_x86_leaf`) are discharged by
   contract-level stub refinement (`ExtStubDischarged`) across both ABI
   simulation conventions while every unbridged semantics (`mir_profile_v2`,
   `rust_extern_c_unwind_abort`, `cpp_rung0_c11`, `elf_x86_64_leaf_o`), ABI
   seam, and downstream/post-link assumption stays visible with zero silent gap
   erasure. Includes a sequential per-layer non-vacuity witness
   (`10 -> 11`, `11 -> 15`, `15 -> 22`) exercising each layer's operational
   semantics and both ABI query relations, plus negative checks showing
   undischarged gaps, omitted `cpp_rung0_c11` disclosures, Itanium C++ ABI
   mismatches, contract-value mismatches, uninitialized `rax` returns, live-in
   entry flag reads (`adc`), and unsafe x86-64 bytes are caught fail-closed.

**Scope note:** Because neither `MirProfileV2` nor `CppProfileRung0` currently
implements call-site stub substitution for external declarations in their
trusted small-step evaluators, the three verified entry bodies are independent
and do not invoke their declared external stubs at runtime. This canary tests
concrete per-layer envelopes, ABI simulation inhabitation, contract-level stub
refinement, and gap/plugin conservation; call-site stub-use soundness will be
exercised once external-call semantics land in `trusted/`.
-/

namespace Anneal.Framework.MixedBinaryCanary

open Trusted.Framework
open Trusted.MirAst
open Trusted.MirSemantics
open Trusted.CppAst
open Trusted.CppSemantics
open Anneal.InitLemmas
open Anneal.ClassicalEm
open Anneal.MirWp
open Anneal.CppEquiv
open Anneal.ElfX86
open Anneal.Framework
open Anneal.Framework.Link
open Anneal.Framework.ExtensibleLink
open Anneal.Framework.AssuranceConservation

/-! ## 1. Shared Pass-1 Helpers and `ModelTotal` for Real Profiles -/

/-- Exact 32-bit unsigned modulus (`2^32`). -/
@[expose] def u32Mod : Nat := 4294967296

/-- Explicit `EffectMask` asserting total, unwind-free, abort-free execution. -/
@[expose] def totalCleanEffects : Trusted.Framework.EffectMask :=
  { terminates := true, noUnwind := true, noAbort := true }

private theorem u32Mod_pos : 0 < u32Mod :=
  Nat.zero_lt_succ 4294967295

private theorem intWidthModulus_i32_eq :
    intWidthModulus .i32 = u32Mod := rfl

private theorem pow2_32_eq :
    Trusted.CppSemantics.pow2 32 = u32Mod := rfl

private theorem nat_pow_2_32_eq :
    Nat.pow 2 32 = u32Mod := rfl

/-- String non-emptiness witness from `(s == "") = false`. -/
theorem str_nonEmpty_of_beq_false {s : String}
    (h : (s == "") = false) : s ≠ "" := by
  intro hEq
  rw [hEq] at h
  cases h

/-- String inequality witness from `(a == b) = false`. -/
theorem str_ne_of_beq_false {a b : String}
    (h : (a == b) = false) : a ≠ b := by
  intro hEq
  rw [hEq] at h
  have hRefl : (b == b) = true := decide_eq_true rfl
  rw [hRefl] at h
  cases h

private theorem mem_cons_elim {α : Type} {a b : α} {l : List α}
    (h : a ∈ b :: l) : a = b ∨ a ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ hTl => exact Or.inr hTl

private theorem nat_mod_lt_u32 (n : Nat) : Nat.mod n u32Mod < u32Mod :=
  Nat.mod_lt n u32Mod_pos

private theorem nat_blt_u32_of_mod (n : Nat) :
    Nat.blt (Nat.mod n u32Mod) u32Mod = true :=
  (nat_blt_iff (Nat.mod n u32Mod) u32Mod).2 (nat_mod_lt_u32 n)

private theorem bv128_ofNat_toNat_lt_u32 {n : Nat} (hLt : n < u32Mod) :
    (BitVec.ofNat 128 n).toNat = n := by
  have h128 : u32Mod ≤ Nat.pow 2 128 := by
    exact Nat.le_of_ble_eq_true rfl
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt h128)

private theorem fw_natNotElem_false_of_mem {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : natNotElem x xs = false := by
  induction h with
  | head _ =>
    unfold natNotElem
    rw [Nat.beq_refl]
    rfl
  | tail _ _ ih =>
    unfold natNotElem
    rw [ih, Bool.and_false]

private theorem fw_mem_allocIdsOf {a : Allocation} {l : List Allocation}
    (h : a ∈ l) : a.allocId ∈ allocIdsOf l := by
  induction h with
  | head _ => unfold allocIdsOf; exact .head _
  | tail _ _ ih => unfold allocIdsOf; exact .tail _ ih

private theorem fw_calleeLive_nil_of_sub {ids f : List AllocId} :
    ∀ {l : List Allocation}, (∀ a, a ∈ l → a.allocId ∈ ids) →
      calleeLiveAllocations ids f l = []
  | [], _ => rfl
  | a :: _, h => by
    unfold calleeLiveAllocations
    rw [fw_natNotElem_false_of_mem (h a (.head _)), Bool.and_false,
      Bool.false_and]
    exact fw_calleeLive_nil_of_sub (fun b hb => h b (.tail _ hb))

private theorem fw_extractReturnMemoryV2_of_allocations_eq (cm : CallerMemory)
    {mem : MemoryState}
    (hMem : mem.allocations = (entryMemoryWithCaller cm).allocations)
    (locals : List LocalSlot) :
    extractReturnMemoryV2 cm mem locals = extractCallerMemory cm mem := by
  unfold extractReturnMemoryV2
  rw [fw_calleeLive_nil_of_sub (ids := allocIdsOf cm.allocations)
      (l := mem.allocations)
      (fun _ ha => fw_mem_allocIdsOf (l := cm.allocations)
        (by rw [hMem] at ha; exact ha)),
    List.append_nil]

/-- General outcome totality for `MirProfileV2` (with any `bodyIsExternal`
partition): every well-formed Profile v2 query either reaches a terminal outcome
or diverges along a coherent infinite `StepV2` trace. -/
theorem mirProfileV2_modelTotal_gen (isExt : Body → Bool) :
    ExtensibleLink.ModelTotal
      { MirProfileV2 with bodyIsExternal := isExt } := by
  intro prog defId _body q _ _ _ _ _ hWf
  cases prop_em
      (∃ out, MirProduces BehaviorV2 (entryProgForBody prog defId) q out) with
  | inl hProd => exact Or.inl hProd
  | inr hNoProd =>
    refine Or.inr ?_
    have ⟨⟨s0, hInit, hChoice⟩, hNoFault⟩ := hWf
    let ep := entryProgForBody prog defId
    have hNext :
        ∀ (r : Subtype (ReachesV2 ep s0)),
          ∃ (r' : Subtype (ReachesV2 ep s0)),
            StepV2 ep r.1 (.step r'.1) := by
      intro r
      have ⟨c, hValidC⟩ := hChoice r.1 r.2
      cases hEv : evalStepV2Choice ep c r.1 with
      | step s' =>
        have hStep : StepV2 ep r.1 (.step s') := ⟨c, hValidC, hEv⟩
        exact ⟨⟨s', ReachesV2.tail r.2 hStep⟩, hStep⟩
      | done out =>
        have hBeh : BehaviorV2 ep q out := by
          unfold BehaviorV2 ReachesResultV2
          rw [hInit]
          exact ⟨r.1, r.2, ⟨c, hValidC, hEv⟩⟩
        exact False.elim (hNoProd ⟨mapMirTerminalOut out, out, hBeh, rfl⟩)
      | fault k =>
        have hF : ReachesResultV2 ep q (.fault k) := by
          unfold ReachesResultV2
          rw [hInit]
          exact ⟨r.1, r.2, ⟨c, hValidC, hEv⟩⟩
        exact False.elim (hNoFault k hF)
    let stepFn : Subtype (ReachesV2 ep s0) → Subtype (ReachesV2 ep s0) :=
      fun r => chooseExists (hNext r)
    let traceSub : Nat → Subtype (ReachesV2 ep s0) :=
      @Nat.rec (fun _ => Subtype (ReachesV2 ep s0))
        ⟨s0, ReachesV2.refl s0⟩
        (fun _ prev => stepFn prev)
    exact ⟨s0, hInit, fun n => (traceSub n).1, rfl,
      fun n => chooseExists_spec (hNext (traceSub n))⟩

/-- General outcome totality for `CppProfileRung0`: because `CppWellFormed`
excludes both faults and divergence, every well-formed C11 query produces a
terminal outcome. -/
theorem cppProfileRung0_modelTotal (policy : CppLangPolicy)
    (records : List CppRecordDef) :
    ExtensibleLink.ModelTotal (CppProfileRung0 policy records) := by
  intro prog defId _body q _ _ _ _ _ hWf
  cases prop_em
      (∃ out, CppProduces (cppExecForBody prog defId) q out) with
  | inl hProd => exact Or.inl hProd
  | inr hNoProd =>
    have ⟨⟨s0, hInit⟩, hNoFault, hNoDiv⟩ := hWf
    let ep := cppExecForBody prog defId
    have hNext :
        ∀ (r : Subtype (CppReaches ep s0)),
          ∃ (r' : Subtype (CppReaches ep s0)),
            Trusted.CppSemantics.evalStep ep r.1 = .step r'.1 := by
      intro r
      cases hEv : Trusted.CppSemantics.evalStep ep r.1 with
      | step s' =>
        exact ⟨⟨s', CppReaches.tail r.2 hEv⟩, rfl⟩
      | done out =>
        have hBeh : CppBehavior ep q out := by
          unfold CppBehavior CppReachesResult
          rw [hInit]
          exact ⟨r.1, r.2, hEv⟩
        exact False.elim (hNoProd ⟨mapCppTerminalOut out, out, hBeh, rfl⟩)
      | fault k =>
        have hF : CppReachesResult ep q (.fault k) := by
          unfold CppReachesResult
          rw [hInit]
          exact ⟨r.1, r.2, hEv⟩
        exact False.elim (hNoFault k hF)
    let stepFn : Subtype (CppReaches ep s0) → Subtype (CppReaches ep s0) :=
      fun r => chooseExists (hNext r)
    let traceSub : Nat → Subtype (CppReaches ep s0) :=
      @Nat.rec (fun _ => Subtype (CppReaches ep s0))
        ⟨s0, CppReaches.refl s0⟩
        (fun _ prev => stepFn prev)
    exact False.elim (hNoDiv ⟨s0, hInit, fun n => (traceSub n).1, rfl,
      fun n => chooseExists_spec (hNext (traceSub n))⟩)

/-! ## 2. Layer 0: Concrete Rust Wrapper (`MirProfileV2` + `withUnwindToAbort`)
-/

/-- Computable `u32` MIR type (`MirTy.int .i32 false`). -/
@[expose] def rustU32Ty : MirTy := .int .i32 false

/-- Concrete `Trusted.MirAst.Body` for
`mixed_canary::rust_wrapper(x: u32) -> u32` computing `x.wrapping_add(1)`. -/
@[expose] def rustWrapperBody : Body :=
  { argumentCount := 1
    locals := [rustU32Ty, rustU32Ty]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩
          (.binaryOp .add
            (.copy ⟨1, []⟩)
            (.constant ⟨rustU32Ty, .scalar (BitVec.ofNat 128 1)⟩))
      ]
      terminator := .return_
    }]
    isUnsafe := false
    identity := "mixed_canary::rust_wrapper" }

/-- Concrete external declaration body for
`extern "C" fn c11_scale_helper(x: u32) -> u32` inside the Rust translation
unit. -/
@[expose] def rustC11StubBody : Body :=
  { argumentCount := 1
    locals := [rustU32Ty, rustU32Ty]
    basicBlocks := [{ statements := [], terminator := .unreachable }]
    isUnsafe := true
    identity := "c11_scale_helper" }

/-- Concrete Profile v2 `Trusted.MirAst.Program` pairing the verified Rust
wrapper with its external C11 callee declaration. -/
@[expose] def rustMixedProg : Program :=
  { bodies := [rustWrapperBody, rustC11StubBody]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 2
    scope := .unit
    overflowChecks := false
    panicStrategy := .abort
    hasLocalPanicHandler := false }

/-- Concrete `MirSignature` for `fn(u32) -> u32`. -/
@[expose] def rustU32Sig (isUnsafe : Bool) : MirSignature :=
  { isUnsafe := isUnsafe
    abi := .rust
    params := [rustU32Ty]
    ret := rustU32Ty }

/-- Constructive `u32` scalar helper (`n < 2^32`). -/
@[expose] def mkRustU32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- Verified contract for `mixed_canary::rust_wrapper`: for every valid `u32`
argument `x` and valid `CallerMemory` `cm`, returns `(x + 1) mod 2^32` without
modifying `cm`, terminating with no unwind and no abort. -/
@[expose] def rustWrapperEntry : MirVerifiedEntry :=
  { identity := "mixed_canary::rust_wrapper"
    sig := rustU32Sig false
    contract := {
      safetyPre := fun _ => True
      behaviorPre := fun _ => True
      postReturn := fun q r m =>
        m = q.callerMem ∧
        ∀ bits : BitVec 128,
          q.args = [.scalar ⟨.i32, false, bits⟩] →
          r = mkRustU32Val (Nat.mod (bits.toNat + 1) u32Mod)
      effects := totalCleanEffects
    }
    requireInhabited := true }

/-- External stub contract for `c11_scale_helper` on the Rust side: expects any
valid `u32` `x` and returns `(x + 4) mod 2^32` while preserving `callerMem`. -/
@[expose] def rustC11Stub : MirAssumedStub :=
  { identity := "c11_scale_helper"
    sig := rustU32Sig true
    contract := {
      safetyPre := fun _ => True
      behaviorPre := fun _ => True
      postReturn := fun q r m =>
        m = q.callerMem ∧
        ∀ bits : BitVec 128,
          q.args = [.scalar ⟨.i32, false, bits⟩] →
          r = mkRustU32Val (Nat.mod (bits.toNat + 4) u32Mod)
      effects := totalCleanEffects
    } }

/-- Boundary identifier for the Rust-to-C unwind-to-abort trampoline. -/
@[expose] def rustBoundaryId : String := "rust_extern_c_unwind_abort"

/-- Composite profile identifier produced by `withUnbridgedBoundary` over
`MirProfileV2` and `rustBoundaryId`. -/
@[expose] def rustBoundaryProfileId : String :=
  boundaryProfileId "mir_profile_v2" rustBoundaryId

/-- Caller-supplied unwind-to-abort `BoundaryTransform` for the Rust layer. -/
@[expose] def rustUnwindTransform : BoundaryTransform Val Val :=
  unwindToAbortTransform Val rustBoundaryId

/-- Unpinned `BoundaryProvenance` (`noRing0PinnedBoundary`) for
`rustUnwindTransform`. -/
@[expose] def rustBoundaryProv :
    BoundaryProvenance noRing0PinnedBoundary rustUnwindTransform :=
  .callerAdapter rustBoundaryId "sha256:rust_extern_c_unwind_abort_v1"

/-- Base Rust `MirProfileV2` gaps before applying `withUnbridgedBoundary`. -/
@[expose] def rustBaseGaps : List DisclosedGap :=
  [ .unbridgedSemantics "mir_profile_v2",
    .panicRuntimeAbstraction "mir_profile_v2",
    .unverifiedDownstream "rustc_mir_opt",
    .unverifiedDownstream "llvm_codegen",
    .unverifiedDownstream "linker",
    .unverifiedDownstream "microarch_timing",
    .callerMemoryThreadIsolation "mir_profile_v2",
    .selectedUnitScope,
    .assumedExternalCallee "c11_scale_helper" ]

/-- Disclosed gap ledger for Layer 0 (Rust `MirProfileV2` wrapped in
`AssuranceConservation.withUnbridgedBoundary rustUnwindTransform`). Matches
`(withAttributedBoundaryLedger ... rustBaseAssuranceLedger _).effectiveGaps`
definitionally. -/
@[expose] def rustNodeGaps : List DisclosedGap :=
  [ .unbridgedSemantics rustBoundaryProfileId,
    .unbridgedSemantics rustBoundaryId,
    .unverifiedDownstream rustBoundaryId ] ++ rustBaseGaps

/-- Node 0 `DagNodeSummary` for the Rust wrapper + C11 external stub. -/
@[expose] def rustDagNode : DagNodeSummary :=
  { profileId := rustBoundaryProfileId
    entryIds := ["mixed_canary::rust_wrapper"]
    stubIds := ["c11_scale_helper"]
    refIds := []
    claimShapes := [.forallSafety, .termination]
    gaps := rustNodeGaps }

private theorem rustWrapperBody_static_admitted :
    BodyStaticAdmittedV2 rustMixedProg rustWrapperBody = true := rfl

private theorem rustC11StubBody_static_admitted :
    BodyStaticAdmittedV2 rustMixedProg rustC11StubBody = true := rfl

private theorem rustMixedProg_admitted :
    MirProfileV2.programAdmitted rustMixedProg = true := rfl

private theorem rustMixedProg_unique_ids :
    MirProfileV2.uniqueIdentities rustMixedProg = true := rfl

private theorem rustWrapperBody_matches_sig :
    bodyMatchesMirSignature rustWrapperBody (rustU32Sig false) = true := rfl

private theorem rustC11StubBody_matches_sig :
    bodyMatchesMirSignature rustC11StubBody (rustU32Sig true) = true := rfl

private theorem rustWrapperBody_required_gaps :
    mirProfileV2RequiredGaps rustWrapperBody =
      [.callerMemoryThreadIsolation "mir_profile_v2"] := rfl

private theorem rustC11StubBody_required_gaps :
    mirProfileV2RequiredGaps rustC11StubBody =
      [.callerMemoryThreadIsolation "mir_profile_v2"] := rfl

private theorem valid_rust_u32_query_inv {q : Query}
    (hDom : ValidEntryArgsV2 rustWrapperBody q) :
    validCallerMemory q.callerMem = true ∧
    ∃ bits : BitVec 128,
      q.args = [.scalar ⟨.i32, false, bits⟩] ∧
      bits.toNat < u32Mod := by
  have hValCm : validCallerMemory q.callerMem = true := hDom.1
  have hChk : checkArgsMatchV2 q.args [rustU32Ty] = true := hDom.2.1
  cases hArgs : q.args with
  | nil => rw [hArgs] at hChk; cases hChk
  | cons v rest =>
    cases rest with
    | cons _ _ =>
      rw [hArgs] at hChk
      dsimp only [checkArgsMatchV2] at hChk
      cases hCv : checkValV2 v rustU32Ty <;> rw [hCv] at hChk <;> cases hChk
    | nil =>
      rw [hArgs] at hChk
      dsimp only [checkArgsMatchV2] at hChk
      have hV : checkValV2 v rustU32Ty = true := bool_and_left hChk
      cases v with
      | scalar sv =>
        have ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.1 hV
        injection hEq with hSv
        subst hSv
        have hLt : bits.toNat < u32Mod := by
          rw [← hTrunc, toNat_truncateBits]
          exact nat_mod_lt_u32 bits.toNat
        exact ⟨hValCm, bits, rfl, hLt⟩
      | boxPtr _ optLen => cases optLen <;> cases hV
      | optionVal optV => cases optV <;> cases hV
      | bool _ | char _ | ordering _ | unit | enumVal _ _ | tuple _
      | ptr _ | slicePtr _ _ | array _ | vec _ _ _
      | rangeTo _ | rangeFrom _ | range _ _ | adtVal _ _ | bytes _
      | dynPtr _ _ | dynMeta _ =>
        cases hV

/-- Constructive Profile v2 execution theorem for `mixed_canary::rust_wrapper`:
for every valid `u32` scalar `bits` and valid `CallerMemory` `cm`, executing
`rustMixedProg` at `defId = 0` terminates cleanly in 2 steps returning
`(bits.toNat + 1) mod 2^32` with unchanged `cm`. -/
theorem rust_wrapper_exec_all (bits : BitVec 128) (cm : CallerMemory)
    (hLt : bits.toNat < u32Mod) (hValCm : validCallerMemory cm = true) :
    execProgV2 (entryProgForBody rustMixedProg 0) 2
      { args := [.scalar ⟨.i32, false, bits⟩], callerMem := cm }
      (fun o => o = .returned
        ⟨mkRustU32Val (Nat.mod (bits.toNat + 1) u32Mod), cm⟩) := by
  let vArg : Val := .scalar ⟨.i32, false, bits⟩
  let vRes : Val := mkRustU32Val (Nat.mod (bits.toNat + 1) u32Mod)
  have hChkArg : checkVal vArg rustU32Ty = true :=
    checkVal_scalar_of_toNat_lt hLt
  have hChkArgs : checkArgsMatchV2 [vArg] [rustU32Ty] = true := by
    dsimp only [checkArgsMatchV2, checkValV2, vArg, rustU32Ty]
    dsimp only [vArg, rustU32Ty] at hChkArg
    rw [hChkArg]
    rfl
  have hAllocEq :=
    entryMemoryForArgsV2_allocations_eq cm [rustU32Ty] [vArg]
  have hRefs :
      refsValidInMemList (entryMemoryForArgsV2 cm [rustU32Ty] [vArg])
        [rustU32Ty] [vArg] = true := by
    dsimp only [refsValidInMemList, refsValidInMem, refAccessSpans]
    rfl
  have hDisj :
      spansPairwiseDisjoint
        (valueAccessSpansList (entryMemoryForArgsV2 cm [rustU32Ty] [vArg])
          [rustU32Ty] [vArg]) = true := by
    dsimp only [valueAccessSpansList, valueAccessSpans, spansPairwiseDisjoint]
    rfl
  have hInit :
      initStateV2 (entryProgForBody rustMixedProg 0)
        { args := [vArg], callerMem := cm } =
      Except.ok {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [LocalSlot.immediate none, LocalSlot.immediate (some vArg)]
        }]
        callerMem := cm
        mem := entryMemoryForArgsV2 cm [rustU32Ty] [vArg]
      } := by
    simp only [initStateV2, entryProgForBody, Trusted.MirSemantics.getElem?,
      rustMixedProg, rustWrapperBody, List.drop, List.take,
      hValCm, hChkArgs, hRefs, hDisj]
    rfl
  have hOneLt : (BitVec.ofNat 128 1).toNat < intWidthModulus .i32 :=
    (nat_blt_iff _ _).1 rfl
  have hAdd :
      evalBinOp .add vArg (.scalar ⟨.i32, false, BitVec.ofNat 128 1⟩) =
        .ok vRes := by
    have hEq := evalBinOp_add_unsigned_eq .i32 hLt hOneLt
    have h1ToNat : (BitVec.ofNat 128 1).toNat = 1 := rfl
    rw [h1ToNat] at hEq
    exact hEq
  have hStep1 :
      evalStepV2 (entryProgForBody rustMixedProg 0) {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [LocalSlot.immediate none, LocalSlot.immediate (some vArg)]
        }]
        callerMem := cm
        mem := entryMemoryForArgsV2 cm [rustU32Ty] [vArg]
      } =
      StepResult.step {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 1
          locals := [LocalSlot.immediate (some vRes),
                     LocalSlot.immediate (some vArg)]
        }]
        callerMem := cm
        mem := entryMemoryForArgsV2 cm [rustU32Ty] [vArg]
      } := by
    have hChkRes : checkValV2 vRes rustU32Ty = true := by
      dsimp only [checkValV2, vRes, mkRustU32Val, rustU32Ty]
      have hModLt := nat_mod_lt_u32 (bits.toNat + 1)
      exact checkVal_scalar_of_toNat_lt
        (by rw [bv128_ofNat_toNat_lt_u32 hModLt]; exact hModLt)
    have hOp1 :
        evalPrimitiveOperandV2 [rustU32Ty, rustU32Ty]
          [LocalSlot.immediate none, LocalSlot.immediate (some vArg)]
          (entryMemoryForArgsV2 cm [rustU32Ty] [vArg])
          (.copy { localId := 1 }) =
          .ok (vArg,
            [LocalSlot.immediate none, LocalSlot.immediate (some vArg)],
            entryMemoryForArgsV2 cm [rustU32Ty] [vArg]) := rfl
    have hOp2 :
        evalPrimitiveOperandV2 [rustU32Ty, rustU32Ty]
          [LocalSlot.immediate none, LocalSlot.immediate (some vArg)]
          (entryMemoryForArgsV2 cm [rustU32Ty] [vArg])
          (.constant { ty := rustU32Ty, lit := .scalar (BitVec.ofNat 128 1) }) =
          .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 1⟩,
            [LocalSlot.immediate none, LocalSlot.immediate (some vArg)],
            entryMemoryForArgsV2 cm [rustU32Ty] [vArg]) := rfl
    unfold evalStepV2
    dsimp only [entryProgForBody, rustMixedProg, rustWrapperBody,
      activeFrameBody, Trusted.MirSemantics.getElem?, attachCallers,
      evalStatementV2, placeStaticTyV2, resolvePlaceDestV2, evalRvalueV2,
      writePlaceDestV2, checkAssignCopyHazardV2]
    rw [hOp1]
    dsimp only
    rw [hOp2]
    dsimp only
    rw [hAdd]
    dsimp only
    rw [hChkRes]
    rfl
  have hStep2 :
      evalStepV2 (entryProgForBody rustMixedProg 0) {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 1
          locals := [LocalSlot.immediate (some vRes),
                     LocalSlot.immediate (some vArg)]
        }]
        callerMem := cm
        mem := entryMemoryForArgsV2 cm [rustU32Ty] [vArg]
      } = StepResult.done (TerminalOut.returned ⟨vRes, cm⟩) := by
    have hExt :=
      extractCallerMemory_entryMemoryForArgsV2 cm [rustU32Ty] [vArg] hValCm
    change
      StepResult.done (TerminalOut.returned ⟨vRes,
        extractReturnMemoryV2 cm
          (entryMemoryForArgsV2 cm [rustU32Ty] [vArg])
          [LocalSlot.immediate (some vRes),
           LocalSlot.immediate (some vArg)]⟩) =
      StepResult.done (TerminalOut.returned ⟨vRes, cm⟩)
    rw [fw_extractReturnMemoryV2_of_allocations_eq cm hAllocEq, hExt]
  unfold execProgV2
  rw [hInit]
  change
    match evalStepV2 (entryProgForBody rustMixedProg 0) _ with
    | .step s1 =>
      match evalStepV2 (entryProgForBody rustMixedProg 0) s1 with
      | .step _ => False
      | .done out => out = .returned ⟨vRes, cm⟩
      | .fault _ => False
    | .done out => out = .returned ⟨vRes, cm⟩
    | .fault _ => False
  rw [hStep1]
  dsimp only
  rw [hStep2]

private theorem valid_rust_u32_return (body : Body)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some rustU32Ty)
    (n : Nat) (hLt : n < u32Mod) (cm : CallerMemory)
    (hValCm : validCallerMemory cm = true) :
    ValidMirReturnValV2 body (mkRustU32Val n) cm := by
  unfold ValidMirReturnValV2
  rw [hRetTy]
  have hChk : checkValV2 (mkRustU32Val n) rustU32Ty = true := by
    dsimp only [checkValV2, mkRustU32Val, rustU32Ty]
    exact checkVal_scalar_of_toNat_lt
      (by rw [bv128_ofNat_toNat_lt_u32 hLt]; exact hLt)
  exact ⟨hChk, hValCm, rfl, rfl, rfl⟩

private theorem rust_u32_entryDom_witness (body : Body)
    (hArgCnt : body.argumentCount = 1)
    (hLocs : body.locals = [rustU32Ty, rustU32Ty]) :
    ValidEntryArgsV2 body { args := [mkRustU32Val 10], callerMem := ⟨[]⟩ } := by
  unfold ValidEntryArgsV2
  rw [hArgCnt, hLocs]
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  dsimp only [List.drop, List.take, checkArgsMatchV2, checkValV2, mkRustU32Val,
    rustU32Ty]
  have h10 : (BitVec.ofNat 128 10).toNat < intWidthModulus .i32 :=
    (nat_blt_iff _ _).1 rfl
  rw [checkVal_scalar_of_toNat_lt h10]
  rfl

/-- Layer 0 (`MirProfileV2` wrapped in
`AssuranceConservation.withUnbridgedBoundary rustUnwindTransform`) satisfies
`NodeBackedByEnvelope` on `rustMixedProg` with zero hypotheses. -/
theorem rust_node_backed_by_envelope :
    NodeBackedByEnvelope
      (withUnbridgedBoundary rustUnwindTransform
        { MirProfileV2 with
          bodyIsExternal := fun b => b.identity == "c11_scale_helper" })
      rustMixedProg
      [rustWrapperEntry]
      [rustC11Stub]
      []
      [.forallSafety, .termination]
      rustDagNode := by
  let MBase := { MirProfileV2 with
    bodyIsExternal := fun b => b.identity == "c11_scale_helper" }
  let M0 := withUnbridgedBoundary rustUnwindTransform MBase
  have hTot0 : ExtensibleLink.ModelTotal M0 :=
    modelTotal_withAttributedBoundary noPinnedBoundaryRef MBase
      rustUnwindTransform .unbridged True.intro (mirProfileV2_modelTotal_gen _)
  refine ⟨hTot0, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
  · -- EnvelopeCommonValid M0 rustMixedProg [.forallSafety, .termination]
    --   rustNodeGaps
    refine ⟨str_nonEmpty_of_beq_false rfl, rustMixedProg_admitted, ?_,
      rustMixedProg_unique_ids,
      (fun _ => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _))))))))))),
      ⟨rfl, List.Mem.head _⟩, ?_, ?_⟩
    · intro defId b hAt
      cases defId with
      | zero =>
        injection hAt with hEq
        subst hEq
        exact rustWrapperBody_static_admitted
      | succ k =>
        cases k with
        | zero =>
          injection hAt with hEq
          subst hEq
          exact rustC11StubBody_static_admitted
        | succ _ =>
          dsimp [M0, withUnbridgedBoundary, withAttributedBoundary, MBase,
            MirProfileV2, mkMirExecutionModel, rustMixedProg,
            Trusted.MirSemantics.getElem?] at hAt
          cases hAt
    · intro cs hCs
      cases hCs with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head =>
          refine ⟨rfl, fun g hg => ?_⟩
          cases hg with
          | head =>
            exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.head _))))
          | tail _ hNil => cases hNil
        | tail _ hNil => cases hNil
    · intro g hG
      cases hG with
      | head => exact List.Mem.head _
      | tail _ h1 =>
        cases h1 with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ h2 =>
          cases h2 with
          | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | tail _ h3 =>
            cases h3 with
            | head =>
              exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.head _)))
            | tail _ h4 =>
              cases h4 with
              | head =>
                exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.head _))))
              | tail _ h5 =>
                cases h5 with
                | head =>
                  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
                | tail _ h6 =>
                  cases h6 with
                  | head =>
                    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.head _))))))
                  | tail _ h7 =>
                    cases h7 with
                    | head =>
                      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.head _)))))))
                    | tail _ h8 =>
                      cases h8 with
                      | head =>
                        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
                      | tail _ hNil => cases hNil
  · -- claimShapes cover entries
    intro e hE
    cases hE with
    | head =>
      exact ⟨List.Mem.head _,
        fun _ => ⟨List.Mem.tail _ (List.Mem.head _), rfl⟩⟩
    | tail _ hNil => cases hNil
  · -- NoDupStrings ["mixed_canary::rust_wrapper", "c11_scale_helper"]
    refine ⟨str_nonEmpty_of_beq_false rfl, ?_,
      str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    intro t hT
    cases hT with
    | head => exact str_ne_of_beq_false rfl
    | tail _ hNil => cases hNil
  · -- entries satisfied
    intro e hE
    cases hE with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨0, rustWrapperBody, rfl, rfl, rfl, rustWrapperBody_matches_sig,
        ?_, ?_, ?_, ?_⟩
      · intro g hG
        change g ∈ mirProfileV2RequiredGaps rustWrapperBody at hG
        rw [rustWrapperBody_required_gaps] at hG
        cases hG with
        | head =>
          exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
        | tail _ hNil => cases hNil
      · intro q hDom _
        have ⟨hValCm, bits, hArgs, hLt⟩ := valid_rust_u32_query_inv hDom
        cases q with
        | mk args cm =>
          dsimp only at hValCm hArgs
          subst hArgs
          exact (spec_and_behaviorV2_of_exec_eq
            (rust_wrapper_exec_all bits cm hLt hValCm)).1
      · intro q hDom _
        have ⟨hValCm, bits, hArgs, hLt⟩ := valid_rust_u32_query_inv hDom
        cases q with
        | mk args cm =>
          dsimp only at hValCm hArgs
          subst hArgs
          have hSpec := spec_and_behaviorV2_of_exec_eq
            (rust_wrapper_exec_all bits cm hLt hValCm)
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro _ hDiv
            cases hDiv with
            | inl hDivM => exact hSpec.2.2.1 hDivM
            | inr hRemapAbt => cases hRemapAbt.1
          · intro r m ⟨out, ⟨tout, hBeh, hMap0⟩, hRemap⟩
            have hEqTout := (hSpec.2.2.2 _ rfl).2 tout hBeh
            subst hEqTout
            dsimp only [mapMirTerminalOut] at hMap0
            rw [← hMap0] at hRemap
            dsimp only [rustUnwindTransform, unwindToAbortTransform,
              BoundaryTransform.remap] at hRemap
            injection hRemap with hR hM
            subst hR hM
            refine ⟨Or.inl ⟨_, rfl,
              valid_rust_u32_return rustWrapperBody rfl _
                (nat_mod_lt_u32 _) cm hValCm⟩, rfl, ?_⟩
            intro bits' hEqArgs
            injection hEqArgs with hSc
            injection hSc with hSv
            injection hSv with _ _ hBits
            rw [hBits]
          · intro m ⟨out, ⟨tout, hBeh, hMap0⟩, hRemap⟩
            have hEqTout := (hSpec.2.2.2 _ rfl).2 tout hBeh
            subst hEqTout
            dsimp only [mapMirTerminalOut] at hMap0
            rw [← hMap0] at hRemap
            cases hRemap
          · intro m ⟨out, ⟨tout, hBeh, hMap0⟩, hRemap⟩
            have hEqTout := (hSpec.2.2.2 _ rfl).2 tout hBeh
            subst hEqTout
            dsimp only [mapMirTerminalOut] at hMap0
            rw [← hMap0] at hRemap
            cases hRemap
      · exact Or.inl ⟨rfl,
          Or.inl ⟨{ args := [mkRustU32Val 10], callerMem := ⟨[]⟩ },
          rust_u32_entryDom_witness rustWrapperBody rfl rfl,
          ⟨fun _ => True.intro, True.intro⟩⟩⟩
  · -- stubs satisfied
    intro s hS
    cases hS with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨1, rustC11StubBody, rfl, rfl, rfl, rustC11StubBody_matches_sig,
        ?_,
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))),
        ?_⟩
      · intro g hG
        change g ∈ mirProfileV2RequiredGaps rustC11StubBody at hG
        rw [rustC11StubBody_required_gaps] at hG
        cases hG with
        | head =>
          exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
        | tail _ hNil => cases hNil
      · intro q hDom _
        have ⟨hValCm, bits, hArgs, _⟩ := valid_rust_u32_query_inv hDom
        cases q with
        | mk args cm =>
          dsimp only at hValCm hArgs
          subst hArgs
          refine Or.inr (Or.inl ⟨mkRustU32Val (Nat.mod (bits.toNat + 4) u32Mod),
            cm, Or.inl ⟨_, rfl,
              valid_rust_u32_return rustC11StubBody rfl _
                (nat_mod_lt_u32 _) cm hValCm⟩, rfl, ?_⟩)
          intro bits' hEqArgs
          injection hEqArgs with hSc
          injection hSc with hSv
          injection hSv with _ _ hBits
          rw [hBits]
  · -- every body accounted for
    intro defId b hAt
    cases defId with
    | zero =>
      injection hAt with hEq
      subst hEq
      exact List.Mem.head _
    | succ k =>
      cases k with
      | zero =>
        injection hAt with hEq
        subst hEq
        exact List.Mem.tail _ (List.Mem.head _)
      | succ _ =>
        dsimp [M0, withUnbridgedBoundary, withAttributedBoundary, MBase,
          MirProfileV2, mkMirExecutionModel, rustMixedProg,
          Trusted.MirSemantics.getElem?] at hAt
        cases hAt

/-! ## 3. Layer 1: Concrete C11 Helper (`Trusted.CppAst`, `CppProfileRung0`) -/

/-- Concrete Rung-0 C11 translation-unit policy with explicit
`littleEndian := true` and natural LP64 `intAligns` (all required
`CppLangPolicy` fields populated). -/
@[expose] def c11Policy : CppLangPolicy :=
  { pointerWidthBits := 64
    charIsSigned := true
    strictAliasing := false
    signedOverflow := .isoUB
    exceptionsOff := true
    littleEndian := true
    intAligns := { i8AlignLog2 := 0, i16AlignLog2 := 1, i32AlignLog2 := 2,
                   i64AlignLog2 := 3, i128AlignLog2 := 4, ptrAlignLog2 := 3,
                   aggregateAlignLog2 := 0 } }

/-- Concrete `uint32_t` C11 type. -/
@[expose] def c11U32Ty : CppTy := .int .w32 .unsigned false

/-- Concrete C11 record `struct MixedHeader { uint32_t tag; uint32_t bias; };`
with explicit `CppFieldDecl.isConst := false` on every field. -/
@[expose] def c11MixedHeaderRecord : CppRecordDef :=
  { recordId := "MixedHeader"
    isUnion := false
    sizeBytes := 8
    alignBytes := 4
    fields := [
      { name := "tag"
        offsetBits := 0
        bitWidth := none
        ty := c11U32Ty
        isConst := false },
      { name := "bias"
        offsetBits := 32
        bitWidth := none
        ty := c11U32Ty
        isConst := false }
    ] }

/-- Concrete `CppSignature` for `extern "C" uint32_t f(uint32_t)`. -/
@[expose] def c11U32Sig : CppSignature :=
  { abi := .c
    params := [c11U32Ty]
    ret := c11U32Ty
    paramNonNull := [] }

/-- Concrete Rung-0 C11 helper
`uint32_t c11_scale_helper(uint32_t x) { return x + 4u; }` with explicit
`CppLocalDecl.isConst := false` on every local. -/
@[expose] def c11HelperBody : CppBody :=
  { identity := "c11_scale_helper"
    isExternal := false
    sig := c11U32Sig
    locals := [
      { ty := c11U32Ty, isParam := false, isConst := false },
      { ty := c11U32Ty, isParam := true, isConst := false }
    ]
    blocks := [{
      stmts := [
        .assign { base := 0, projs := [] } c11U32Ty
          (.binary .add c11U32Ty
            (.readPlace { base := 1, projs := [] } c11U32Ty)
            (.constInt .w32 .unsigned false 4))
      ]
      term := .ret
    }]
    entryBlock := 0 }

/-- Concrete external C11 declaration `extern uint32_t asm_x86_leaf(uint32_t);`
(`isExternal := true`). -/
@[expose] def c11AsmStubBody : CppBody :=
  { identity := "asm_x86_leaf"
    isExternal := true
    sig := c11U32Sig
    locals := []
    blocks := []
    entryBlock := 0 }

/-- Concrete Rung-0 C11 program (`Trusted.CppAst.CppProgram`) pairing
`c11_scale_helper` with its external x86-64 leaf declaration `asm_x86_leaf`. -/
@[expose] def c11MixedProg : CppProgram :=
  { policy := c11Policy
    isPartial := true
    records := [c11MixedHeaderRecord]
    bodies := [c11HelperBody, c11AsmStubBody]
    entryDefId := 0 }

/-- Verified contract for `c11_scale_helper`: returns `(x + 4) mod 2^32` with
unchanged `CppMemory`. -/
@[expose] def c11HelperEntry : CppVerifiedEntry :=
  { identity := "c11_scale_helper"
    sig := c11U32Sig
    contract := {
      safetyPre := fun _ => True
      behaviorPre := fun _ => True
      postReturn := fun q r m =>
        m = q.mem ∧
        ∀ n : Nat,
          q.args = [.int .w32 .unsigned n] →
          r = .int .w32 .unsigned (Nat.mod (n + 4) u32Mod)
      effects := totalCleanEffects
    }
    requireInhabited := true }

/-- External stub contract for `asm_x86_leaf` on the C11 side: returns
`(x + 7) mod 2^32` with unchanged `CppMemory`. -/
@[expose] def c11AsmStub : CppAssumedStub :=
  { identity := "asm_x86_leaf"
    sig := c11U32Sig
    contract := {
      safetyPre := fun _ => True
      behaviorPre := fun _ => True
      postReturn := fun q r m =>
        m = q.mem ∧
        ∀ n : Nat,
          q.args = [.int .w32 .unsigned n] →
          r = .int .w32 .unsigned (Nat.mod (n + 7) u32Mod)
      effects := totalCleanEffects
    } }

/-- Disclosed gap ledger for Layer 1 (`CppProfileRung0`). -/
@[expose] def c11NodeGaps : List DisclosedGap :=
  [ .unbridgedSemantics "cpp_rung0_c11",
    .callerMemoryThreadIsolation "cpp_rung0_c11",
    .callerRawPtrAliasing "cpp_rung0_c11",
    .unverifiedDownstream "clang_ast_lowering",
    .unverifiedDownstream "cpp_lang_policy_flags",
    .unverifiedDownstream "clang_opt",
    .unverifiedDownstream "llvm_codegen",
    .unverifiedDownstream "linker",
    .unverifiedDownstream "microarch_timing",
    .selectedUnitScope,
    .assumedExternalCallee "asm_x86_leaf" ]

/-- Node 1 `DagNodeSummary` for the C11 helper + x86-64 external stub. -/
@[expose] def c11DagNode : DagNodeSummary :=
  { profileId := "cpp_rung0_c11"
    entryIds := ["c11_scale_helper"]
    stubIds := ["asm_x86_leaf"]
    refIds := []
    claimShapes := [.forallSafety, .termination]
    gaps := c11NodeGaps }

private theorem c11Records_valid :
    cppRecordsValid c11Policy [c11MixedHeaderRecord] = true := rfl

private theorem c11Helper_runtime_admitted :
    bodyRuntimeAdmitted c11MixedProg c11HelperBody = true := rfl

private theorem c11MixedProg_admitted :
    cppProgramAdmitted c11Policy [c11MixedHeaderRecord] c11MixedProg = true :=
  rfl

private theorem c11HelperBody_admitted :
    cppBodyAdmitted c11MixedProg c11HelperBody = true := rfl

private theorem c11AsmStubBody_admitted :
    cppBodyAdmitted c11MixedProg c11AsmStubBody = true := rfl

private theorem c11MixedProg_unique_ids :
    cppBodiesHaveUniqueIdentities c11MixedProg.bodies = true := rfl

private theorem c11_sig_beq_self :
    CppSignature.beq c11U32Sig c11U32Sig = true := rfl

private theorem valid_c11_u32_query_inv {body : CppBody}
    (hSig : body.sig = c11U32Sig) {q : CppQuery}
    (hDom : CppEntryDom c11Policy [c11MixedHeaderRecord] body q) :
    validCppMemory c11Policy q.mem = true ∧
    ∃ n : Nat, q.args = [.int .w32 .unsigned n] ∧ n < u32Mod := by
  have hValMem : validCppMemory c11Policy q.mem = true := hDom.1
  have hChk :
      checkCppArgs c11Policy [c11MixedHeaderRecord] q.args [c11U32Ty] =
        true := by
    have h := hDom.2.1
    rw [hSig] at h
    exact h
  cases hArgs : q.args with
  | nil => rw [hArgs] at hChk; cases hChk
  | cons v rest =>
    cases rest with
    | cons _ _ =>
      rw [hArgs] at hChk
      dsimp only [checkCppArgs] at hChk
      cases hCv : checkCppVal c11Policy [c11MixedHeaderRecord] v c11U32Ty <;>
        rw [hCv] at hChk <;> cases hChk
    | nil =>
      rw [hArgs] at hChk
      dsimp only [checkCppArgs] at hChk
      have hV := bool_and_left hChk
      cases v with
      | int w s bits =>
        cases w with
        | w8 | w16 | w64 | w128 => cases hV
        | w32 =>
          cases s with
          | signed => cases hV
          | unsigned =>
            dsimp only [checkCppVal, c11U32Ty, CppIntWidth.beq,
              Signedness.beq, CppIntWidth.bitWidth, CppIntWidth.byteSize] at hV
            have hBlt : Nat.blt bits u32Mod = true := hV
            exact ⟨hValMem, bits, rfl, (nat_blt_iff bits u32Mod).1 hBlt⟩
      | void | bool _ | ptr _ _ _ | aggregate _ => cases hV

/-- Constructive Rung-0 C11 execution theorem for `c11_scale_helper`: for every
valid `uint32_t` input `n < 2^32` and every valid `CppMemory` `m`, executing
`c11MixedProg` at `defId = 0` terminates UB-freely in 2 steps returning
`(n + 4) mod 2^32` with unchanged `m`. -/
theorem c11_helper_exec_all (n : Nat) (m : CppMemory)
    (hLt : n < u32Mod) (hValMem : validCppMemory c11Policy m = true) :
    let ep := cppExecForBody c11MixedProg 0
    let q : CppQuery := { args := [.int .w32 .unsigned n], mem := m }
    let out : CppTerminalOut :=
      .returned { ret := .int .w32 .unsigned (Nat.mod (n + 4) u32Mod),
                  mem := m }
    CppWellFormed ep q ∧
    ¬ CppDiverges ep q ∧
    CppBehavior ep q out ∧
    (∀ out', CppBehavior ep q out' → out' = out) := by
  let ep := cppExecForBody c11MixedProg 0
  let q : CppQuery := { args := [.int .w32 .unsigned n], mem := m }
  let resVal : CppVal := .int .w32 .unsigned (Nat.mod (n + 4) u32Mod)
  let out : CppTerminalOut := .returned { ret := resVal, mem := m }
  let f0 : CppFrame := {
    defId := 0
    blockId := 0
    stmtIdx := 0
    locals := [.uninit, .val (.int .w32 .unsigned n)]
    retDst := none
    retBlock := 0
    stackAllocs := []
  }
  let f1 : CppFrame := {
    defId := 0
    blockId := 0
    stmtIdx := 1
    locals := [.val resVal, .val (.int .w32 .unsigned n)]
    retDst := none
    retBlock := 0
    stackAllocs := []
  }
  let s0 : CppState := { frames := [f0], mem := m }
  let s1 : CppState := { frames := [f1], mem := m }
  have hBltIn : Nat.blt n (Nat.pow 2 32) = true :=
    (nat_blt_iff n u32Mod).2 hLt
  have hBltOut : Nat.blt (Nat.mod (n + 4) u32Mod) (Nat.pow 2 32) = true :=
    nat_blt_u32_of_mod (n + 4)
  have hInit : initCppState ep q = .ok s0 := by
    unfold initCppState
    change
      (if !cppPolicyAdmitted c11Policy then Except.error CppFaultKind.unsupported
       else if !validCppMemory c11Policy m ||
               !cppRecordsValid c11Policy [c11MixedHeaderRecord] then
         Except.error CppFaultKind.unsupported
       else if !bodyRuntimeAdmitted c11MixedProg c11HelperBody then
         Except.error CppFaultKind.unsupported
       else if !checkCppArgs c11Policy [c11MixedHeaderRecord]
                  [.int .w32 .unsigned n] [c11U32Ty] ||
               !argsLiveInMem c11Policy [c11MixedHeaderRecord] m
                  [.int .w32 .unsigned n] [c11U32Ty] then
         Except.error CppFaultKind.unsupported
       else if !refArgsOk c11Policy [c11MixedHeaderRecord] m [] [c11U32Ty]
                  [.int .w32 .unsigned n] then
         Except.error CppFaultKind.unsupported
       else Except.ok s0) = Except.ok s0
    have hCheck :
        checkCppArgs c11Policy [c11MixedHeaderRecord]
          [.int .w32 .unsigned n] [c11U32Ty] = true := by
      dsimp only [checkCppArgs, checkCppVal, c11U32Ty, CppIntWidth.beq,
        Signedness.beq, CppIntWidth.bitWidth, CppIntWidth.byteSize]
      rw [hBltIn]
      rfl
    have hLive :
        argsLiveInMem c11Policy [c11MixedHeaderRecord] m
          [.int .w32 .unsigned n] [c11U32Ty] = true := rfl
    have hRef :
        refArgsOk c11Policy [c11MixedHeaderRecord] m [] [c11U32Ty]
          [.int .w32 .unsigned n] = true := rfl
    rw [hValMem, c11Records_valid, c11Helper_runtime_admitted, hCheck, hLive,
      hRef]
    rfl
  have hCheckRes :
      checkCppVal c11Policy [c11MixedHeaderRecord] resVal c11U32Ty = true := by
    dsimp only [checkCppVal, resVal, c11U32Ty, CppIntWidth.beq, Signedness.beq,
      CppIntWidth.bitWidth, CppIntWidth.byteSize]
    rw [hBltOut]
    rfl
  have hStep1 : Trusted.CppSemantics.evalStep ep s0 = .step s1 := by
    have hRead :
        evalExpr ep c11HelperBody f0 m
          (.readPlace { base := 1, projs := [] } c11U32Ty) =
          .ok (.int .w32 .unsigned n, f0, m) := rfl
    have hConst :
        evalExpr ep c11HelperBody f0 m
          (.constInt .w32 .unsigned false 4) =
          .ok (.int .w32 .unsigned 4, f0, m) := rfl
    have hEval :
        evalExpr ep c11HelperBody f0 m
          (.binary .add c11U32Ty
            (.readPlace { base := 1, projs := [] } c11U32Ty)
            (.constInt .w32 .unsigned false 4)) =
          .ok (resVal, f0, m) := by
      unfold evalExpr
      rw [hRead]
      dsimp only
      rw [hConst]
      rfl
    have hWrite :
        writePlaceVal ep c11HelperBody f0 m
          { base := 0, projs := [] } c11U32Ty resVal =
          .ok ({ f0 with
                 locals := [.val resVal, .val (.int .w32 .unsigned n)] },
               m) := rfl
    have hStepEq :
        Trusted.CppSemantics.evalStep ep s0 =
          match evalStmt ep c11HelperBody f0 m
              (.assign { base := 0, projs := [] } c11U32Ty
                (.binary .add c11U32Ty
                  (.readPlace { base := 1, projs := [] } c11U32Ty)
                  (.constInt .w32 .unsigned false 4))) with
          | .error k => .fault k
          | .ok (f', m') => .step { frames := [f'], mem := m' } := rfl
    have hCheckResEp :
        checkCppVal ep.policy ep.records resVal c11U32Ty = true := hCheckRes
    have hPtrCompat :
        exprPtrCompat c11U32Ty
          (.binary .add c11U32Ty
            (.readPlace { base := 1, projs := [] } c11U32Ty)
            (.constInt .w32 .unsigned false 4)) = true := rfl
    have hOverlap :
        assignOverlapCheck ep c11HelperBody f0 m { base := 0, projs := [] }
          c11U32Ty
          (.binary .add c11U32Ty
            (.readPlace { base := 1, projs := [] } c11U32Ty)
            (.constInt .w32 .unsigned false 4)) = .ok (f0, m) := rfl
    rw [hStepEq]
    unfold evalStmt
    dsimp only
    rw [hEval]
    dsimp only
    rw [hPtrCompat, hCheckResEp]
    rw [ite_eq_right (fun h => by cases h)]
    rw [hOverlap]
    dsimp only
    rw [hWrite]
  have hDone : Trusted.CppSemantics.evalStep ep s1 = .done out := by
    have hReadRet :
        readLocalScalar ep c11HelperBody f1 m 0 = .ok resVal := rfl
    have hDoneEq :
        Trusted.CppSemantics.evalStep ep s1 =
          match readLocalScalar ep c11HelperBody f1 m 0 with
          | .error k => .fault k
          | .ok retVal =>
            if !checkCppVal c11Policy [c11MixedHeaderRecord] retVal
                c11U32Ty then
              .fault .unsupported
            else if !valLiveInMem c11Policy [c11MixedHeaderRecord]
                (freeAllocs m []) retVal c11U32Ty then
              .fault .unsupported
            else
              .done (.returned { ret := retVal, mem := freeAllocs m [] }) := rfl
    rw [hDoneEq, hReadRet]
    dsimp only
    rw [hCheckRes]
    rfl
  exact cppTerminates_of_trace ep q s0 s1 out hInit
    (cppReaches_single ep hStep1) hDone

private theorem c11_u32_entryDom_witness (body : CppBody)
    (hSig : body.sig = c11U32Sig) :
    CppEntryDom c11Policy [c11MixedHeaderRecord] body
      { args := [.int .w32 .unsigned 11] } := by
  unfold CppEntryDom
  rw [hSig]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Layer 1 (`Trusted.CppSemantics.CppProfileRung0`) satisfies
`NodeBackedByEnvelope` on `c11MixedProg` with zero hypotheses. -/
theorem c11_node_backed_by_envelope :
    NodeBackedByEnvelope
      (CppProfileRung0 c11Policy [c11MixedHeaderRecord])
      c11MixedProg
      [c11HelperEntry]
      [c11AsmStub]
      []
      [.forallSafety, .termination]
      c11DagNode := by
  refine ⟨cppProfileRung0_modelTotal c11Policy [c11MixedHeaderRecord],
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
  · -- EnvelopeCommonValid
    refine ⟨str_nonEmpty_of_beq_false rfl, c11MixedProg_admitted, ?_,
      c11MixedProg_unique_ids,
      (fun _ => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _)))))))))),
      ⟨rfl, List.Mem.head _⟩, ?_, ?_⟩
    · intro defId b hAt
      cases defId with
      | zero =>
        injection hAt with hEq
        subst hEq
        exact c11HelperBody_admitted
      | succ k =>
        cases k with
        | zero =>
          injection hAt with hEq
          subst hEq
          exact c11AsmStubBody_admitted
        | succ _ =>
          dsimp [CppProfileRung0, c11MixedProg, cppGetElem?] at hAt
          cases hAt
    · intro cs hCs
      cases hCs with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro g hG
      cases hG with
      | head => exact List.Mem.tail _ (List.Mem.head _)
      | tail _ h1 =>
        cases h1 with
        | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | tail _ h2 =>
          cases h2 with
          | head =>
            exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.head _)))
          | tail _ h3 =>
            cases h3 with
            | head =>
              exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.head _))))
            | tail _ h4 =>
              cases h4 with
              | head =>
                exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
              | tail _ h5 =>
                cases h5 with
                | head =>
                  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.head _))))))
                | tail _ h6 =>
                  cases h6 with
                  | head =>
                    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.head _)))))))
                  | tail _ h7 =>
                    cases h7 with
                    | head =>
                      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.head _))))))))
                    | tail _ hNil => cases hNil
  · -- claimShapes cover entries
    intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · -- NoDupStrings ["c11_scale_helper", "asm_x86_leaf"]
    refine ⟨str_nonEmpty_of_beq_false rfl, ?_,
      str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
    intro t hT
    cases hT with
    | head => exact str_ne_of_beq_false rfl
    | tail _ hNil => cases hNil
  · -- entries satisfied
    intro e hE
    cases hE with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨0, c11HelperBody, rfl, rfl, rfl, c11_sig_beq_self,
        (fun _ h => by cases h), ?_, ?_, ?_⟩
      · intro q hDom _
        have ⟨hValMem, n, hArgs, hLt⟩ := valid_c11_u32_query_inv rfl hDom
        cases q with
        | mk args m =>
          dsimp only at hValMem hArgs
          subst hArgs
          exact (c11_helper_exec_all n m hLt hValMem).1
      · intro q hDom _
        have ⟨hValMem, n, hArgs, hLt⟩ := valid_c11_u32_query_inv rfl hDom
        cases q with
        | mk args m =>
          dsimp only at hValMem hArgs
          subst hArgs
          have hExec := c11_helper_exec_all n m hLt hValMem
          refine ⟨fun _ => hExec.2.1, ?_, ?_, ?_⟩
          · intro r m' ⟨tout, hBeh, hMap⟩
            have hEq := hExec.2.2.2 tout hBeh
            subst hEq
            dsimp only [mapCppTerminalOut] at hMap
            injection hMap with hR hM
            subst hR hM
            refine ⟨⟨hValMem, ?_, rfl⟩, rfl, ?_⟩
            · dsimp only [checkCppVal, c11HelperBody, c11U32Sig, c11U32Ty,
                CppIntWidth.beq, Signedness.beq, CppIntWidth.bitWidth,
                CppIntWidth.byteSize]
              exact nat_blt_u32_of_mod (n + 4)
            · intro n' hEqArgs
              injection hEqArgs with hInt
              injection hInt with _ _ hN
              rw [hN]
          · intro m' ⟨tout, hBeh, hMap⟩
            have hEq := hExec.2.2.2 tout hBeh
            subst hEq
            cases hMap
          · intro m' ⟨tout, hBeh, hMap⟩
            have hEq := hExec.2.2.2 tout hBeh
            subst hEq
            cases hMap
      · exact Or.inl ⟨rfl, Or.inl ⟨{ args := [.int .w32 .unsigned 11] },
          c11_u32_entryDom_witness c11HelperBody rfl,
          ⟨fun _ => True.intro, True.intro⟩⟩⟩
  · -- stubs satisfied
    intro s hS
    cases hS with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨1, c11AsmStubBody, rfl, rfl, rfl, c11_sig_beq_self,
        (fun _ h => by cases h),
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))),
        ?_⟩
      intro q hDom _
      have ⟨hValMem, n, hArgs, _⟩ := valid_c11_u32_query_inv rfl hDom
      cases q with
      | mk args m =>
        dsimp only at hValMem hArgs
        subst hArgs
        refine Or.inr (Or.inl ⟨.int .w32 .unsigned (Nat.mod (n + 7) u32Mod),
          m, ⟨hValMem, ?_, rfl⟩, rfl, ?_⟩)
        · dsimp only [checkCppVal, c11AsmStubBody, c11U32Sig, c11U32Ty,
            CppIntWidth.beq, Signedness.beq, CppIntWidth.bitWidth,
            CppIntWidth.byteSize]
          exact nat_blt_u32_of_mod (n + 7)
        · intro n' hEqArgs
          injection hEqArgs with hInt
          injection hInt with _ _ hN
          rw [hN]
  · -- every body accounted for
    intro defId b hAt
    cases defId with
    | zero =>
      injection hAt with hEq
      subst hEq
      exact List.Mem.head _
    | succ k =>
      cases k with
      | zero =>
        injection hAt with hEq
        subst hEq
        exact List.Mem.tail _ (List.Mem.head _)
      | succ _ =>
        dsimp [CppProfileRung0, c11MixedProg, cppGetElem?] at hAt
        cases hAt

/-! ## 4. Layer 2: Concrete x86-64 `.o` Leaf (`Anneal.ElfX86`) -/

/-- Real x86-64 `.o` `.text` bytes assembled from:
```
asm_x86_leaf:
  endbr64             ; F3 0F 1E FA
  leal 0x7(%rdi), %eax ; 8D 47 07
  retq                ; C3
```
-/
@[expose] def asmLeafText : List UInt8 :=
  [0xF3, 0x0F, 0x1E, 0xFA, 0x8D, 0x47, 0x07, 0xC3]

/-- Relocatable-object decode config requiring explicit `R_X86_64_PC32`
relocations for any RIP-relative operand. -/
@[expose] def asmLeafDecodeCfg : DecodeConfig :=
  { requireRelocForRip := true, bmi1 := false }

/-- Extract decoded instructions from `Anneal.ElfX86.decodeStream`. -/
@[expose] def decodeAsmText (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (bytes : List UInt8) : Option (List DecodedInsn) :=
  match decodeStream cfg relocs bytes with
  | some tr => some (tr.map (fun e => e.2.2))
  | none => none

/-- Decoded instruction stream for `asmLeafText`. -/
@[expose] def asmLeafDecoded : List DecodedInsn :=
  match decodeAsmText asmLeafDecodeCfg [] asmLeafText with
  | some insns => insns
  | none => []

/-- Exact `Anneal.ElfX86.decodeStream` result on `asmLeafText`. -/
theorem asm_leaf_decode_exact :
    decodeStream asmLeafDecodeCfg [] asmLeafText =
      some [
        (0, 4, .endbr64),
        (4, 3, .lea .s32 .rax (.gpr none false (some .rdi) none (Int.ofNat 7))),
        (7, 1, .ret)
      ] := rfl

/-- 1-to-1 relocation and instruction-boundary coverage on `asmLeafText`. -/
theorem asm_leaf_coverage_ok :
    localDecodeCoverageOk asmLeafDecodeCfg [] asmLeafText = true := rfl

/-- Straight-line System V AMD64 leaf SFI check on `asmLeafDecoded`. -/
theorem asm_leaf_abi_sfi_ok :
    checkStraightLineAbiSfiFixedBases [] asmLeafDecoded = true := rfl

/-- Kernel-checked `StraightLineLeafAbiFixedBasesCert` proving zero callee-saved
GPR writes (`rbx, rbp, r12..r15`), zero stack/frame touches, zero forbidden
traps/syscalls/branches, and clean return discipline on `asmLeafText`. -/
theorem asm_leaf_abi_sfi_cert :
    StraightLineLeafAbiFixedBasesCert [] asmLeafDecoded :=
  checkStraightLineAbiSfiFixedBases_sound [] asmLeafDecoded asm_leaf_abi_sfi_ok

/-- Clean YMM state before `ret` on `asmLeafDecoded`. -/
theorem asm_leaf_ymm_clean :
    dirtyYmmClearedBeforeRet asmLeafDecoded = true := rfl

/-- Zero live undefined status flags on `asmLeafDecoded`. -/
theorem asm_leaf_dead_flags_ok :
    backwardLiveFlags FlagMask.dead asmLeafDecoded = some FlagMask.dead := rfl

/-- Minimal SysV AMD64 leaf signature (`u32` in `edi`, `u32` out in `eax`). -/
inductive AsmSig where
  | sysV_u32_to_u32

/-- Exhaustive structural equality on `AsmSig`. -/
@[expose] def AsmSig.beq : AsmSig → AsmSig → Bool
  | .sysV_u32_to_u32, .sysV_u32_to_u32 => true

/-- Concrete assembled `.o` leaf body carrying raw `.text` bytes, relocations,
and decoder configuration. -/
structure AsmLeafBody where
  identity  : String
  sig       : AsmSig
  cfg       : DecodeConfig
  relocs    : List PcRelReloc
  textBytes : List UInt8

/-- Single-object `.o` program container for x86-64 leaf symbols. -/
structure AsmObjProg where
  bodies     : List AsmLeafBody
  entryDefId : Nat

/-- Concrete SysV AMD64 scalar leaf query (`edi : u32` plus untouched
callee-saved state token `savedState : Nat`). -/
structure AsmQuery where
  edi        : Nat
  savedState : Nat

/-- Concrete SysV AMD64 scalar leaf return value (`eax : u32`). -/
structure AsmRet where
  eax : Nat

/-- Concrete x86-64 register-file snapshot for straight-line leaf evaluation.
`rax` starts uninitialized (`none`) so a leaf that returns without writing
`rax` fails closed instead of returning a synthetic `0`. -/
structure AsmRegState where
  rax : Option Nat
  rdi : Nat

/-- Evaluate a single decoded x86-64 instruction on `AsmRegState` for admitted
straight-line scalar leaf operations (`endbr64`, `nop`, `lea .s32`, `ret`).
Returns `some (nextState, didRet)` on supported instructions and `none`
fail-closed on any unmodeled opcode. -/
@[expose] def stepAsmDecoded (st : AsmRegState) (ins : DecodedInsn) :
    Option (AsmRegState × Bool) :=
  match ins with
  | .endbr64 => some (st, false)
  | .nop => some (st, false)
  | .lea .s32 .rax (.gpr none false (some .rdi) none (Int.ofNat disp)) =>
    some ({ st with rax := some (Nat.mod (st.rdi + disp) u32Mod) }, false)
  | .ret => some (st, true)
  | .lea _ _ _ | .vbin _ _ _ _ _ | .vshift _ _ _ _ _ | .vload _ _ _ _
  | .vmovhps _ _ _ | .vstore _ _ _ _ | .vpmovzxwd _ _ _ | .vperm2i128 _ _ _ _
  | .vinserti128 _ _ _ _ | .vextracti128 _ _ _ | .vpermq _ _ _
  | .vpshufd _ _ _ _
  | .vpblendd _ _ _ _ _ | .vzeroupper | .movsxd _ _ | .movRegRm _ _ _
  | .movRmReg _ _ _ | .movImm _ _ _ | .aluRmReg _ _ _ _ _ | .aluRegRm _ _ _ _
  | .aluRmImm _ _ _ _ _ | .shiftRmImm _ _ _ _ | .shiftRmCl _ _ _
  | .rotateRmImm _ _ _ _ | .rotateRmCl _ _ _ | .notRm _ _ _
  | .negRm _ _ _ | .imulRegRm _ _ _ | .imulRegRmImm _ _ _ _
  | .bsf _ _ _ | .tzcnt _ _ _ | .popcnt _ _ _ | .lzcnt _ _ _
  | .div _ _ _ _ | .xchgAx _ _ | .pushReg _ _ | .popReg _ _
  | .leave | .syscall | .sysenter | .intImm _ | .int3 | .ud2
  | .jmpRel _ | .jneRel _ | .callRel _ | .jmpInd _ | .callInd _ =>
    none

/-- Total straight-line evaluator over a decoded instruction stream using
`List.foldl` (`0` `._unsafe_rec`). Initializes `rax` to `none` and returns
`st.rax` on `.ret`, so a leaf returning without writing `rax` evaluates to
`none` (fail-closed). -/
@[expose] def evalAsmStream (insns : List DecodedInsn) (edi : Nat) :
    Option Nat :=
  let finalSt : Option (AsmRegState × Bool) :=
    List.foldl
      (fun acc ins =>
        match acc with
        | none => none
        | some (_st, true) => none
        | some (st, false) => stepAsmDecoded st ins)
      (some ({ rax := none, rdi := edi }, false))
      insns
  match finalSt with
  | some (st, true) => st.rax
  | some (_, false) => none
  | none => none

/-- Static admission of an `AsmLeafBody`: verifies 1-to-1 decode coverage,
straight-line System V SFI (`checkStraightLineAbiSfiFixedBases`), clean YMM
state, and exact entry dead flags
(`backwardLiveFlags FlagMask.dead insns = some FlagMask.dead`) on the raw
machine bytes. -/
@[expose] def asmBodyAdmitted (b : AsmLeafBody) : Bool :=
  !(b.identity == "") &&
  localDecodeCoverageOk b.cfg b.relocs b.textBytes &&
  match decodeAsmText b.cfg b.relocs b.textBytes with
  | none => false
  | some insns =>
    checkStraightLineAbiSfiFixedBases [] insns &&
    dirtyYmmClearedBeforeRet insns &&
    match backwardLiveFlags FlagMask.dead insns with
    | some m => !m.cf && !m.pf && !m.af && !m.zf && !m.sf && !m.of
    | none => false

/-- Total list lookup for `AsmObjProg.bodies` via `List.foldr` (`0`
`._unsafe_rec`). -/
@[expose] def asmBodyAt (bodies : List AsmLeafBody) (idx : Nat) :
    Option AsmLeafBody :=
  dagNthOpt bodies idx

/-- Pairwise-distinct non-empty identity check on `List AsmLeafBody` via
`List.foldr` (`0` `._unsafe_rec`). -/
@[expose] def asmBodiesUniqueIds (bodies : List AsmLeafBody) : Bool :=
  let st := List.foldr
    (fun (b : AsmLeafBody) (acc : List String × Bool) =>
      (b.identity :: acc.1,
       acc.2 && !(b.identity == "") && !strListContains b.identity acc.1))
    ([], true) bodies
  st.2

/-- Evaluate an `AsmObjProg` at `prog.entryDefId` by decoding its raw `.text`
bytes with `Anneal.ElfX86.decodeStream` and executing `evalAsmStream`. -/
@[expose] def evalAsmProg (prog : AsmObjProg) (q : AsmQuery) :
    Option AsmRet :=
  match asmBodyAt prog.bodies prog.entryDefId with
  | none => none
  | some b =>
    match decodeAsmText b.cfg b.relocs b.textBytes with
    | none => none
    | some insns =>
      match evalAsmStream insns q.edi with
      | none => none
      | some eax => some { eax := eax }

/-- Downstream gaps honestly disclosed for pre-link x86-64 `.o` leaves. -/
@[expose] def defaultAsmDownstreamGaps : List DisclosedGap :=
  [ .unverifiedDownstream "post_link_elf_relocation",
    .unverifiedDownstream "x86_64_cpu_microarch" ]

/-- Concrete `ExecutionModel` for decoded `Anneal.ElfX86` `.o` leaves. -/
@[expose] def asmLeafModel :
    ExecutionModel AsmObjProg AsmLeafBody AsmSig AsmQuery AsmRet Nat where
  profileId        := "elf_x86_64_leaf_o"
  oracleGrade      := .unbridged "elf_x86_64_leaf_o"
  programAdmitted  := fun p =>
    !p.bodies.isEmpty &&
    Nat.blt p.entryDefId p.bodies.length &&
    List.foldr (fun b acc => asmBodyAdmitted b && acc) true p.bodies
  bodyAdmitted     := fun _ b => asmBodyAdmitted b
  isPartialScope   := fun _ => true
  bodyAt           := fun p idx => asmBodyAt p.bodies idx
  uniqueIdentities := fun p => asmBodiesUniqueIds p.bodies
  bodyIdentity     := AsmLeafBody.identity
  bodyIsUnsafe     := fun _ => true
  bodyIsExternal   := fun _ => false
  bodyMatchesSig   := fun b sig => AsmSig.beq b.sig sig
  modelGaps        := defaultAsmDownstreamGaps
  requiredGaps     := fun _ => []
  claimShapeGaps   := fun _ => []
  entryDom         := fun _ q => q.edi < u32Mod
  returnValid      := fun _ r _ => r.eax < u32Mod
  memValid         := fun _ => True
  execForBody      := fun p defId => { p with entryDefId := defId }
  wellFormed       := fun ep q => ∃ r, evalAsmProg ep q = some r
  produces         := fun ep q out =>
    ∃ r, evalAsmProg ep q = some r ∧ out = .returned r q.savedState
  diverges         := fun _ _ => False
  faultsUB         := fun ep q => evalAsmProg ep q = none
  hasUnsafeCall    := fun _ => false
  callSafetyAt     := fun _ _ _ => True

/-- Constructive `ModelTotal` proof for `asmLeafModel` (`0` axioms). -/
theorem asmLeafModel_modelTotal : ExtensibleLink.ModelTotal asmLeafModel := by
  intro prog defId _body q _ _ _ _ _ hWf
  cases hWf with
  | intro r hEval =>
    exact Or.inl ⟨.returned r q.savedState, r, hEval, rfl⟩

/-- Concrete `AsmLeafBody` for `asm_x86_leaf`. -/
@[expose] def asmLeafBody : AsmLeafBody :=
  { identity := "asm_x86_leaf"
    sig := .sysV_u32_to_u32
    cfg := asmLeafDecodeCfg
    relocs := []
    textBytes := asmLeafText }

/-- Concrete `AsmObjProg` containing `asm_x86_leaf`. -/
@[expose] def asmLeafProg : AsmObjProg :=
  { bodies := [asmLeafBody]
    entryDefId := 0 }

/-- Verified contract for `asm_x86_leaf`: returns `eax = (edi + 7) mod 2^32`
and preserves `savedState`. -/
@[expose] def asmLeafEntry : VerifiedEntry AsmSig AsmQuery AsmRet Nat :=
  { identity := "asm_x86_leaf"
    sig := .sysV_u32_to_u32
    contract := {
      safetyPre := fun _ => True
      behaviorPre := fun _ => True
      postReturn := fun q r m =>
        m = q.savedState ∧ r.eax = Nat.mod (q.edi + 7) u32Mod
      effects := totalCleanEffects
    }
    requireInhabited := true }

/-- Disclosed gap ledger for Layer 2 (`Anneal.ElfX86` `.o` leaf). -/
@[expose] def asmNodeGaps : List DisclosedGap :=
  [ .unbridgedSemantics "elf_x86_64_leaf_o",
    .unverifiedDownstream "post_link_elf_relocation",
    .unverifiedDownstream "x86_64_cpu_microarch",
    .selectedUnitScope ]

/-- Node 2 `DagNodeSummary` for the x86-64 `.o` leaf. -/
@[expose] def asmDagNode : DagNodeSummary :=
  { profileId := "elf_x86_64_leaf_o"
    entryIds := ["asm_x86_leaf"]
    stubIds := []
    refIds := []
    claimShapes := [.forallSafety, .termination]
    gaps := asmNodeGaps }

/-- Exact operational execution theorem for `asmLeafProg` over all `AsmQuery`
inputs: decodes `asmLeafText` via `Anneal.ElfX86.decodeStream` and evaluates
`endbr64; leal 0x7(%rdi), %eax; retq` to `(q.edi + 7) mod 2^32`. -/
theorem asm_leaf_exec_all (q : AsmQuery) :
    evalAsmProg (asmLeafModel.execForBody asmLeafProg 0) q =
      some { eax := Nat.mod (q.edi + 7) u32Mod } := by
  unfold evalAsmProg asmLeafModel asmLeafProg asmLeafBody asmBodyAt
    dagNthOpt decodeAsmText
  dsimp only [List.foldr]
  rw [asm_leaf_decode_exact]
  rfl

/-- Layer 2 (`Anneal.ElfX86` decoded `.o` leaf) satisfies `NodeBackedByEnvelope`
with zero hypotheses. -/
theorem asm_node_backed_by_envelope :
    NodeBackedByEnvelope
      asmLeafModel
      asmLeafProg
      [asmLeafEntry]
      []
      []
      [.forallSafety, .termination]
      asmDagNode := by
  refine ⟨asmLeafModel_modelTotal, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
  · -- EnvelopeCommonValid
    refine ⟨str_nonEmpty_of_beq_false rfl, rfl, ?_, rfl,
      (fun _ => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _)))),
      ⟨rfl, List.Mem.head _⟩, ?_, ?_⟩
    · intro defId b hAt
      cases defId with
      | zero =>
        injection hAt with hEq
        subst hEq
        rfl
      | succ _ =>
        dsimp [asmLeafModel, asmLeafProg, asmBodyAt, dagNthOpt,
          List.foldr] at hAt
        cases hAt
    · intro cs hCs
      cases hCs with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro g hG
      cases hG with
      | head => exact List.Mem.tail _ (List.Mem.head _)
      | tail _ h1 =>
        cases h1 with
        | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | tail _ hNil => cases hNil
  · -- claimShapes cover entries
    intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · -- NoDupStrings ["asm_x86_leaf"]
    exact ⟨str_nonEmpty_of_beq_false rfl, (fun _ h => by cases h), True.intro⟩
  · -- entries satisfied
    intro e hE
    cases hE with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨0, asmLeafBody, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
        ?_, ?_, ?_⟩
      · intro q _ _
        exact ⟨{ eax := Nat.mod (q.edi + 7) u32Mod }, asm_leaf_exec_all q⟩
      · intro q _ _
        refine ⟨fun _ hDiv => hDiv, ?_, ?_, ?_⟩
        · intro r m ⟨r0, hEval, hOut⟩
          rw [asm_leaf_exec_all q] at hEval
          injection hEval with hR0
          subst hR0
          injection hOut with hR hM
          subst hR hM
          exact ⟨nat_mod_lt_u32 (q.edi + 7), rfl, rfl⟩
        · intro m ⟨_, _, hOut⟩
          cases hOut
        · intro m ⟨_, _, hOut⟩
          cases hOut
      · exact Or.inl ⟨rfl, Or.inl ⟨{ edi := 15, savedState := 0 },
          (nat_blt_iff 15 u32Mod).1 rfl,
          ⟨fun _ => True.intro, True.intro⟩⟩⟩
  · -- every body accounted for
    intro defId b hAt
    cases defId with
    | zero =>
      injection hAt with hEq
      subst hEq
      exact List.Mem.head _
    | succ _ =>
      dsimp [asmLeafModel, asmLeafProg, asmBodyAt, dagNthOpt, List.foldr] at hAt
      cases hAt

/-! ## 5. Cross-Language ABI Bridges (`ExtSimConv` & `SimConv`) -/

/-- Computable ABI compatibility check between a Rust `MirSignature`
(`fn(u32) -> u32`) and a C11 `CppSignature` (`extern "C" uint32_t(uint32_t)`),
rejecting `CppAbiKind.cxxItanium` and non-`u32` signatures fail-closed. -/
@[expose] def rustCppU32SigCompat (sa : MirSignature) (sb : CppSignature) :
    Bool :=
  match sa.abi, sa.params, sa.ret, sb.abi, sb.params, sb.ret,
        sb.paramNonNull with
  | .rust, [.int .i32 false], .int .i32 false,
    .c, [.int .w32 .unsigned false], .int .w32 .unsigned false, [] => true
  | _, _, _, _, _, _, _ => false

/-- Computable ABI compatibility check between a C11 `CppSignature`
(`extern "C" uint32_t(uint32_t)`) and a SysV AMD64 leaf `AsmSig`
(`edi -> eax`). -/
@[expose] def cppAsmU32SigCompat (sa : CppSignature) (sb : AsmSig) : Bool :=
  match sa.abi, sa.params, sa.ret, sa.paramNonNull, sb with
  | .c, [.int .w32 .unsigned false], .int .w32 .unsigned false, [],
    .sysV_u32_to_u32 => true
  | _, _, _, _, _ => false

/-- Shared query relation for Hop 0 -> 1 (Rust `MirProfileV2` -> C11
`CppProfileRung0`): relates matching `u32` values (`bits.toNat = n < 2^32`) and
records `(callerMem, cppMem)` in the frame witness. -/
@[expose] def relQueryRustC11 (frame : CallerMemory × CppMemory)
    (qa : Query) (qb : CppQuery) : Prop :=
  frame.1 = qa.callerMem ∧
  frame.2 = qb.mem ∧
  validCppMemory c11Policy qb.mem = true ∧
  ∃ (bits : BitVec 128) (n : Nat),
    qa.args = [.scalar ⟨.i32, false, bits⟩] ∧
    qb.args = [.int .w32 .unsigned n] ∧
    bits.toNat = n ∧
    n < u32Mod

/-- Shared return relation for Hop 0 -> 1 (C11 return -> Rust return). -/
@[expose] def relReturnRustC11 (frame : CallerMemory × CppMemory)
    (rb : CppVal) (mb : CppMemory) (ra : Val) (ma : CallerMemory) : Prop :=
  ma = frame.1 ∧
  mb = frame.2 ∧
  ∃ n : Nat,
    rb = .int .w32 .unsigned n ∧
    ra = mkRustU32Val n ∧
    n < u32Mod

/-- Pass-1 `ExtSimConv` bridging Rust (`MirProfileV2` + `withUnwindToAbort`) to
C11 (`CppProfileRung0`) across the System V AMD64 C ABI. -/
@[expose] def rustToC11ExtSimConv :
    ExtSimConv MirSignature Query Val CallerMemory
      CppSignature CppQuery CppVal CppMemory (CallerMemory × CppMemory) where
  extId      := "sysv_amd64_rust_c11_abi"
  coneSha256 := "sha256:sysv_amd64_rust_c11_u32_abi_v1"
  abiCompat  := rustCppU32SigCompat
  relQuery   := relQueryRustC11
  relReturn  := relReturnRustC11
  relUnwind  := fun frame _ ma => ma = frame.1
  relAbort   := fun frame _ ma => ma = frame.1

/-- Ring-0 `Trusted.Framework.SimConv` for Hop 0 -> 1 (Rust -> C11), honestly
marked `OracleGrade.unbridged "sysv_amd64_rust_c11_abi"`. -/
@[expose] def rustToC11SimConv :
    SimConv MirSignature Query Val CallerMemory
      CppSignature CppQuery CppVal CppMemory (CallerMemory × CppMemory) where
  convId    := "sysv_amd64_rust_c11_abi"
  grade     := .unbridged "sysv_amd64_rust_c11_abi"
  abiCompat := rustCppU32SigCompat
  relQuery  := relQueryRustC11
  relReturn := relReturnRustC11
  relUnwind := fun frame _ ma => ma = frame.1
  relAbort  := fun frame _ ma => ma = frame.1

/-- Shared query relation for Hop 1 -> 2 (C11 `CppProfileRung0` -> x86-64
`Anneal.ElfX86` leaf): relates `uint32_t` argument `n` to SysV `edi = n`. -/
@[expose] def relQueryC11Asm (frame : CppMemory × Nat)
    (qa : CppQuery) (qb : AsmQuery) : Prop :=
  frame.1 = qa.mem ∧
  frame.2 = qb.savedState ∧
  ∃ n : Nat,
    qa.args = [.int .w32 .unsigned n] ∧
    qb.edi = n ∧
    n < u32Mod

/-- Shared return relation for Hop 1 -> 2 (x86-64 `eax` -> C11 `uint32_t`). -/
@[expose] def relReturnC11Asm (frame : CppMemory × Nat)
    (rb : AsmRet) (mb : Nat) (ra : CppVal) (ma : CppMemory) : Prop :=
  ma = frame.1 ∧
  mb = frame.2 ∧
  ra = .int .w32 .unsigned rb.eax ∧
  rb.eax < u32Mod

/-- Pass-1 `ExtSimConv` bridging C11 (`CppProfileRung0`) to decoded x86-64 `.o`
leaves (`Anneal.ElfX86`). -/
@[expose] def c11ToAsmExtSimConv :
    ExtSimConv CppSignature CppQuery CppVal CppMemory
      AsmSig AsmQuery AsmRet Nat (CppMemory × Nat) where
  extId      := "sysv_amd64_c11_x86_leaf_abi"
  coneSha256 := "sha256:sysv_amd64_c11_x86_leaf_u32_abi_v1"
  abiCompat  := cppAsmU32SigCompat
  relQuery   := relQueryC11Asm
  relReturn  := relReturnC11Asm
  relUnwind  := fun frame _ ma => ma = frame.1
  relAbort   := fun frame _ ma => ma = frame.1

/-- Ring-0 `Trusted.Framework.SimConv` for Hop 1 -> 2 (C11 -> x86-64 `.o`),
honestly marked `OracleGrade.unbridged "sysv_amd64_c11_x86_leaf_abi"`. -/
@[expose] def c11ToAsmSimConv :
    SimConv CppSignature CppQuery CppVal CppMemory
      AsmSig AsmQuery AsmRet Nat (CppMemory × Nat) where
  convId    := "sysv_amd64_c11_x86_leaf_abi"
  grade     := .unbridged "sysv_amd64_c11_x86_leaf_abi"
  abiCompat := cppAsmU32SigCompat
  relQuery  := relQueryC11Asm
  relReturn := relReturnC11Asm
  relUnwind := fun frame _ ma => ma = frame.1
  relAbort  := fun frame _ ma => ma = frame.1

/-- DAG edge discharging Rust's `c11_scale_helper` stub against Node 1 (C11). -/
@[expose] def edgeRustToC11 : DagLinkEdge :=
  { callerIdx := 0
    calleeIdx := 1
    sym := "c11_scale_helper"
    simExtId := rustToC11ExtSimConv.extId
    simConeSha256 := rustToC11ExtSimConv.coneSha256 }

/-- DAG edge discharging C11's `asm_x86_leaf` stub against Node 2 (x86-64). -/
@[expose] def edgeC11ToAsm : DagLinkEdge :=
  { callerIdx := 1
    calleeIdx := 2
    sym := "asm_x86_leaf"
    simExtId := c11ToAsmExtSimConv.extId
    simConeSha256 := c11ToAsmExtSimConv.coneSha256 }

/-- Expected exact composed gap ledger across all three layers after internal
call obligations (`c11_scale_helper`, `asm_x86_leaf`) discharge: zero silent gap
erasure across Rust, C11, and x86-64 `.o` boundaries. -/
@[expose] def mixedDagEffectiveGaps : List DisclosedGap :=
  [ .unbridgedSemantics rustBoundaryProfileId,
    .unbridgedSemantics rustBoundaryId,
    .unverifiedDownstream rustBoundaryId,
    .unbridgedSemantics "mir_profile_v2",
    .panicRuntimeAbstraction "mir_profile_v2",
    .unverifiedDownstream "rustc_mir_opt",
    .unverifiedDownstream "llvm_codegen",
    .unverifiedDownstream "linker",
    .unverifiedDownstream "microarch_timing",
    .callerMemoryThreadIsolation "mir_profile_v2",
    .selectedUnitScope,
    .unbridgedSemantics "cpp_rung0_c11",
    .callerMemoryThreadIsolation "cpp_rung0_c11",
    .callerRawPtrAliasing "cpp_rung0_c11",
    .unverifiedDownstream "clang_ast_lowering",
    .unverifiedDownstream "cpp_lang_policy_flags",
    .unverifiedDownstream "clang_opt",
    .unverifiedDownstream "llvm_codegen",
    .unverifiedDownstream "linker",
    .unverifiedDownstream "microarch_timing",
    .selectedUnitScope,
    .unbridgedSemantics "elf_x86_64_leaf_o",
    .unverifiedDownstream "post_link_elf_relocation",
    .unverifiedDownstream "x86_64_cpu_microarch",
    .selectedUnitScope ]

/-- Node-level extension disclosures for both non-core execution models in the
DAG: the Layer-0 attributed unwind-to-abort wrapper (`rustBoundaryProfileId`)
and the Layer-2 x86-64 `.o` execution-model cartridge (`elf_x86_64_leaf_o`).
Both cross-language ABI simulation adapters are appended via
`dagEdgeSimPlugins`. -/
@[expose] def mixedNodePlugins : List ExtPluginDisclosure :=
  [ { kind := .executionModel
      extId := rustBoundaryProfileId
      coneSha256 := "sha256:rust_extern_c_unwind_abort_v1" },
    { kind := .executionModel
      extId := "elf_x86_64_leaf_o"
      coneSha256 := "sha256:anneal_elfx86_leaf_o_v1" } ]

/-- Combined extension-plugin ledger across nodes and both ABI edges. -/
@[expose] def mixedEffectivePlugins : List ExtPluginDisclosure :=
  mixedNodePlugins ++ dagEdgeSimPlugins [edgeRustToC11, edgeC11ToAsm]

private theorem hop01_stub_discharge_core :
    ExtStubDischarged rustToC11ExtSimConv true true
      (ValidEntryArgsV2 rustC11StubBody)
      ((withUnbridgedBoundary rustUnwindTransform
          { MirProfileV2 with
            bodyIsExternal :=
              fun b => b.identity == "c11_scale_helper" }).returnValid
        rustC11StubBody)
      (fun cm => validCallerMemory cm = true)
      (CppEntryDom c11Policy [c11MixedHeaderRecord] c11HelperBody)
      (CppReturnValid c11Policy [c11MixedHeaderRecord] c11HelperBody)
      (fun m => validCppMemory c11Policy m = true)
      rustC11Stub c11HelperEntry := by
  refine ⟨rfl, rfl, ⟨fun h => h, fun h => h, fun h => h⟩, ?_⟩
  intro qa hDomA _
  have ⟨hValCm, bits, hArgs, hLt⟩ := valid_rust_u32_query_inv hDomA
  refine ⟨⟨(qa.callerMem, { allocs := [], nextAllocId := 1, nextAddr := 4096 }),
      { args := [.int .w32 .unsigned bits.toNat] },
      rfl, rfl, rfl, bits, bits.toNat, hArgs, rfl, rfl, hLt⟩, ?_⟩
  intro frame qb hRelQ
  have ⟨hF1, hF2, hValMemB, bits', n, hArgsA', hArgsB, hBitsEq, hNLt⟩ := hRelQ
  have hDomB :
      CppEntryDom c11Policy [c11MixedHeaderRecord] c11HelperBody qb := by
    refine ⟨hValMemB, ?_, ?_, ?_⟩
    · rw [hArgsB]
      change (true && true && Nat.blt n u32Mod && true) = true
      rw [(nat_blt_iff n u32Mod).2 hNLt]
      rfl
    · rw [hArgsB]; rfl
    · rw [hArgsB]; rfl
  refine ⟨hDomB, ⟨fun _ => True.intro, True.intro⟩, ?_,
    (fun h => by cases h), (fun h => by cases h)⟩
  intro rb mb hRetValB hPostB
  have hMbEq : mb = qb.mem := hPostB.1
  have hRbEq : rb = .int .w32 .unsigned (Nat.mod (n + 4) u32Mod) :=
    hPostB.2 n hArgsB
  let resN := Nat.mod (n + 4) u32Mod
  have hResLt : resN < u32Mod := nat_mod_lt_u32 (n + 4)
  refine ⟨⟨mkRustU32Val resN, qa.callerMem, hF1.symm,
      Eq.trans hMbEq hF2.symm, resN, hRbEq, rfl, hResLt⟩, ?_⟩
  intro ra ma hRelR
  have ⟨hMaEq, _, mN, hRbEq2, hRaEq, hMLt⟩ := hRelR
  rw [hRbEq] at hRbEq2
  injection hRbEq2 with _ _ hNEq
  subst hNEq
  have hMaCm : ma = qa.callerMem := Eq.trans hMaEq hF1
  subst hMaCm
  subst hRaEq
  refine ⟨Or.inl ⟨_, rfl,
      valid_rust_u32_return rustC11StubBody rfl resN hResLt
        qa.callerMem hValCm⟩,
    fun _ => ⟨rfl, ?_⟩⟩
  intro bits'' hEqArgs''
  rw [hArgsA'] at hEqArgs''
  injection hEqArgs'' with hSc
  injection hSc with hSv
  injection hSv with _ _ hB
  rw [← hB, hBitsEq]

private theorem hop12_stub_discharge_core :
    ExtStubDischarged c11ToAsmExtSimConv true true
      (CppEntryDom c11Policy [c11MixedHeaderRecord] c11AsmStubBody)
      (CppReturnValid c11Policy [c11MixedHeaderRecord] c11AsmStubBody)
      (fun m => validCppMemory c11Policy m = true)
      (fun q => q.edi < u32Mod)
      (fun r _ => r.eax < u32Mod)
      (fun _ => True)
      c11AsmStub asmLeafEntry := by
  refine ⟨rfl, rfl, ⟨fun h => h, fun h => h, fun h => h⟩, ?_⟩
  intro qa hDomA _
  have ⟨hValMemA, n, hArgsA, hLtA⟩ := valid_c11_u32_query_inv rfl hDomA
  refine ⟨⟨(qa.mem, 0), { edi := n, savedState := 0 },
      rfl, rfl, n, hArgsA, rfl, hLtA⟩, ?_⟩
  intro frame qb hRelQ
  have ⟨hF1, hF2, n', hArgsA', hEdiEq, hNLt⟩ := hRelQ
  have hDomB : qb.edi < u32Mod := by rw [hEdiEq]; exact hNLt
  refine ⟨hDomB, ⟨fun _ => True.intro, True.intro⟩, ?_,
    (fun h => by cases h), (fun h => by cases h)⟩
  intro rb mb hRetValB hPostB
  have hMbEq : mb = qb.savedState := hPostB.1
  have hEaxEq : rb.eax = Nat.mod (qb.edi + 7) u32Mod := hPostB.2
  refine ⟨⟨.int .w32 .unsigned rb.eax, qa.mem, hF1.symm,
      Eq.trans hMbEq hF2.symm, rfl, hRetValB⟩, ?_⟩
  intro ra ma hRelR
  have ⟨hMaEq, _, hRaEq, hEaxLt⟩ := hRelR
  have hMaMem : ma = qa.mem := Eq.trans hMaEq hF1
  subst hMaMem
  subst hRaEq
  refine ⟨⟨hValMemA, ?_, rfl⟩, fun _ => ⟨rfl, ?_⟩⟩
  · dsimp only [checkCppVal, c11AsmStubBody, c11U32Sig, c11U32Ty,
      CppIntWidth.beq, Signedness.beq, CppIntWidth.bitWidth,
      CppIntWidth.byteSize]
    exact (nat_blt_iff rb.eax u32Mod).2 hEaxLt
  · intro n'' hEqArgs''
    rw [hArgsA'] at hEqArgs''
    injection hEqArgs'' with hInt
    injection hInt with _ _ hN''
    rw [← hN'', hEaxEq, hEdiEq]

/-- Proved `EdgeBackedBySimConv` witness for Hop 0 -> 1 (Rust -> C11). -/
theorem edge_rust_to_c11_backed :
    EdgeBackedBySimConv
      (withUnbridgedBoundary rustUnwindTransform
        { MirProfileV2 with
          bodyIsExternal := fun b => b.identity == "c11_scale_helper" })
      rustMixedProg [rustC11Stub] [] [.forallSafety, .termination] rustNodeGaps
      (CppProfileRung0 c11Policy [c11MixedHeaderRecord])
      c11MixedProg [c11HelperEntry] [c11AsmStub]
      [.forallSafety, .termination] c11NodeGaps
      rustToC11ExtSimConv rustC11Stub c11HelperEntry edgeRustToC11 where
  modelTotalB := cppProfileRung0_modelTotal c11Policy [c11MixedHeaderRecord]
  progAdmittedA := rustMixedProg_admitted
  progAdmittedB := c11MixedProg_admitted
  refsA_empty := rfl
  no_existsWitnessA := by
    intro h
    cases h with
    | tail _ h2 =>
      cases h2 with
      | tail _ hNil => cases hNil
  shapes_sub := fun _ h => h
  callee_licenses := by
    intro cs hCs
    cases hCs with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  no_caller_modelGap := by
    intro h
    cases h with
    | tail _ h1 => cases h1 with
    | tail _ h2 => cases h2 with
    | tail _ h3 => cases h3 with
    | tail _ h4 => cases h4 with
    | tail _ h5 => cases h5 with
    | tail _ h6 => cases h6 with
    | tail _ h7 => cases h7 with
    | tail _ h8 => cases h8 with
    | tail _ hNil => cases hNil
  no_caller_shapeGap := fun cs _ h => by
    cases cs with
    | termination =>
      cases h with
      | tail _ hNil => cases hNil
    | _ => cases h
  extId_nonEmpty := str_nonEmpty_of_beq_false rfl
  coneSha_nonEmpty := str_nonEmpty_of_beq_false rfl
  edge_extId := rfl
  edge_coneSha := rfl
  caller_lt_callee := Nat.zero_lt_succ 0
  stub_id := rfl
  callee_id := rfl
  stub_mem := List.Mem.head _
  callee_mem := List.Mem.head _
  callee_no_selfStub := by
    intro h
    cases mem_cons_elim h with
    | inl hEq =>
      exact str_ne_of_beq_false (a := "c11_scale_helper")
        (b := "asm_x86_leaf") rfl hEq
    | inr hNil => cases hNil
  callee_no_selfGap := by
    intro h
    cases h with
    | tail _ h1 => cases h1 with
    | tail _ h2 => cases h2 with
    | tail _ h3 => cases h3 with
    | tail _ h4 => cases h4 with
    | tail _ h5 => cases h5 with
    | tail _ h6 => cases h6 with
    | tail _ h7 => cases h7 with
    | tail _ h8 => cases h8 with
    | tail _ h9 => cases h9 with
    | tail _ h10 =>
      cases mem_cons_elim h10 with
      | inl hEq =>
        injection hEq with hStr
        exact str_ne_of_beq_false (a := "c11_scale_helper")
          (b := "asm_x86_leaf") rfl hStr
      | inr hNil => cases hNil
  witness := by
    have ⟨sId, sB, hAtA, hSatStub⟩ :=
      rust_node_backed_by_envelope.2.2.2.2.2.2.2.2.2.2.1 rustC11Stub
        (List.Mem.head _)
    have ⟨cId, cB, hAtB, hSatCallee⟩ :=
      c11_node_backed_by_envelope.2.2.2.2.2.2.2.2.2.1 c11HelperEntry
        (List.Mem.head _)
    cases sId with
    | zero =>
      dsimp only [withUnbridgedBoundary, withAttributedBoundary, MirProfileV2,
        mkMirExecutionModel, rustMixedProg,
        Trusted.MirSemantics.getElem?] at hAtA
      injection hAtA with hEq
      have hId := hSatStub.2.1
      rw [← hEq] at hId
      exact False.elim (str_ne_of_beq_false rfl hId)
    | succ s1 =>
      cases s1 with
      | succ _ =>
        dsimp only [withUnbridgedBoundary, withAttributedBoundary, MirProfileV2,
          mkMirExecutionModel, rustMixedProg,
          Trusted.MirSemantics.getElem?] at hAtA
        cases hAtA
      | zero =>
        dsimp only [withUnbridgedBoundary, withAttributedBoundary, MirProfileV2,
          mkMirExecutionModel, rustMixedProg,
          Trusted.MirSemantics.getElem?] at hAtA
        injection hAtA with hEqS
        subst hEqS
        cases cId with
        | succ c1 =>
          have hId := hSatCallee.2.1
          cases c1 with
          | zero =>
            dsimp only [CppProfileRung0, c11MixedProg, cppGetElem?] at hAtB
            injection hAtB with hEqC
            rw [← hEqC] at hId
            exact False.elim (str_ne_of_beq_false rfl hId)
          | succ _ =>
            dsimp only [CppProfileRung0, c11MixedProg, cppGetElem?] at hAtB
            cases hAtB
        | zero =>
          dsimp only [CppProfileRung0, c11MixedProg, cppGetElem?] at hAtB
          injection hAtB with hEqC
          subst hEqC
          exact ⟨1, rustC11StubBody, 0, c11HelperBody, rfl,
            rustC11StubBody_static_admitted, rfl, c11HelperBody_admitted,
            hSatStub,
            Or.inl (Or.inl ⟨{ args := [mkRustU32Val 10], callerMem := ⟨[]⟩ },
              rust_u32_entryDom_witness rustC11StubBody rfl rfl,
              ⟨fun _ => True.intro, True.intro⟩⟩),
            hSatCallee, hop01_stub_discharge_core⟩

/-- Proved `EdgeBackedBySimConv` witness for Hop 1 -> 2 (C11 -> x86-64 `.o`).
-/
theorem edge_c11_to_asm_backed :
    EdgeBackedBySimConv
      (CppProfileRung0 c11Policy [c11MixedHeaderRecord])
      c11MixedProg [c11AsmStub] [] [.forallSafety, .termination] c11NodeGaps
      asmLeafModel asmLeafProg [asmLeafEntry] []
      [.forallSafety, .termination] asmNodeGaps
      c11ToAsmExtSimConv c11AsmStub asmLeafEntry edgeC11ToAsm where
  modelTotalB := asmLeafModel_modelTotal
  progAdmittedA := c11MixedProg_admitted
  progAdmittedB := rfl
  refsA_empty := rfl
  no_existsWitnessA := by
    intro h
    cases h with
    | tail _ h2 =>
      cases h2 with
      | tail _ hNil => cases hNil
  shapes_sub := fun _ h => h
  callee_licenses := by
    intro cs hCs
    cases hCs with
    | head => exact ⟨rfl, fun _ h => by cases h⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ hNil => cases hNil
  no_caller_modelGap := by
    intro h
    cases h with
    | tail _ h1 => cases h1 with
    | tail _ h2 => cases h2 with
    | tail _ h3 => cases h3 with
    | tail _ h4 => cases h4 with
    | tail _ h5 => cases h5 with
    | tail _ h6 => cases h6 with
    | tail _ h7 => cases h7 with
    | tail _ hNil => cases hNil
  no_caller_shapeGap := fun _ _ h => by cases h
  extId_nonEmpty := str_nonEmpty_of_beq_false rfl
  coneSha_nonEmpty := str_nonEmpty_of_beq_false rfl
  edge_extId := rfl
  edge_coneSha := rfl
  caller_lt_callee := Nat.succ_lt_succ (Nat.zero_lt_succ 0)
  stub_id := rfl
  callee_id := rfl
  stub_mem := List.Mem.head _
  callee_mem := List.Mem.head _
  callee_no_selfStub := fun h => by cases h
  callee_no_selfGap := by
    intro h
    cases h with
    | tail _ h1 => cases h1 with
    | tail _ h2 => cases h2 with
    | tail _ h3 => cases h3 with
    | tail _ hNil => cases hNil
  witness := by
    have ⟨sId, sB, hAtA, hSatStub⟩ :=
      c11_node_backed_by_envelope.2.2.2.2.2.2.2.2.2.2.1 c11AsmStub
        (List.Mem.head _)
    have ⟨cId, cB, hAtB, hSatCallee⟩ :=
      asm_node_backed_by_envelope.2.2.2.2.2.2.2.2.2.1 asmLeafEntry
        (List.Mem.head _)
    cases sId with
    | zero =>
      dsimp only [CppProfileRung0, c11MixedProg, cppGetElem?] at hAtA
      injection hAtA with hEq
      have hId := hSatStub.2.1
      rw [← hEq] at hId
      exact False.elim (str_ne_of_beq_false rfl hId)
    | succ s1 =>
      cases s1 with
      | succ _ =>
        dsimp only [CppProfileRung0, c11MixedProg, cppGetElem?] at hAtA
        cases hAtA
      | zero =>
        dsimp only [CppProfileRung0, c11MixedProg, cppGetElem?] at hAtA
        injection hAtA with hEqS
        subst hEqS
        cases cId with
        | succ _ =>
          dsimp only [asmLeafModel, asmLeafProg, asmBodyAt, dagNthOpt,
            List.foldr] at hAtB
          cases hAtB
        | zero =>
          dsimp only [asmLeafModel, asmLeafProg, asmBodyAt, dagNthOpt,
            List.foldr] at hAtB
          injection hAtB with hEqC
          subst hEqC
          exact ⟨1, c11AsmStubBody, 0, asmLeafBody, rfl,
            c11AsmStubBody_admitted, rfl, rfl, hSatStub,
            Or.inl (Or.inl ⟨{ args := [.int .w32 .unsigned 15] },
              c11_u32_entryDom_witness c11AsmStubBody rfl,
              ⟨fun _ => True.intro, True.intro⟩⟩),
            hSatCallee, hop12_stub_discharge_core⟩

/-! ## 6. `AssuranceConservation` Boundary & Attributed-Sim Ledgers -/

/-- Base Rust `AssuranceLedger` prior to wrapping the unwind-to-abort boundary.
-/
@[expose] def rustBaseAssuranceLedger : AssuranceLedger :=
  { taintedRun := false
    effectiveGaps := rustBaseGaps
    effectivePlugins := [] }

/-- Every intrinsic gap of the base `MirProfileV2` model (with
`c11_scale_helper` marked external) is present in
`rustBaseAssuranceLedger.effectiveGaps`. -/
theorem rustBase_covers_intrinsicGaps :
    ∀ g,
      g ∈ intrinsicModelGaps
        { MirProfileV2 with
          bodyIsExternal := fun b => b.identity == "c11_scale_helper" } →
      g ∈ rustBaseAssuranceLedger.effectiveGaps := by
  intro g hG
  cases hG with
  | head => exact List.Mem.head _
  | tail _ h1 => cases h1 with
  | head => exact List.Mem.tail _ (List.Mem.head _)
  | tail _ h2 => cases h2 with
  | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | tail _ h3 => cases h3 with
  | head =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _)))
  | tail _ h4 => cases h4 with
  | head =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _))))
  | tail _ h5 => cases h5 with
  | head =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | tail _ hNil => cases hNil

/-- Layer 1 `AssuranceLedger` for C11 (`CppProfileRung0`). -/
@[expose] def c11AssuranceLedger : AssuranceLedger :=
  { taintedRun := false
    effectiveGaps := c11NodeGaps
    effectivePlugins := [] }

/-- Layer 2 `AssuranceLedger` for x86-64 `.o` (`Anneal.ElfX86`). -/
@[expose] def asmAssuranceLedger : AssuranceLedger :=
  { taintedRun := false
    effectiveGaps := asmNodeGaps
    effectivePlugins := [
      { kind := .executionModel
        adapterId := "elf_x86_64_leaf_o"
        coneSha256 := "sha256:anneal_elfx86_leaf_o_v1" }
    ] }

/-- Unpinned `SimProvenance` for Hop 0 -> 1 (`noRing0PinnedSim`). -/
@[expose] def rustToC11SimProv :
    SimProvenance noRing0PinnedSim rustToC11SimConv :=
  .callerAdapter "sysv_amd64_rust_c11_abi"
    "sha256:sysv_amd64_rust_c11_u32_abi_v1"

/-- Unpinned `SimProvenance` for Hop 1 -> 2 (`noRing0PinnedSim`). -/
@[expose] def c11ToAsmSimProv :
    SimProvenance noRing0PinnedSim c11ToAsmSimConv :=
  .callerAdapter "sysv_amd64_c11_x86_leaf_abi"
    "sha256:sysv_amd64_c11_x86_leaf_u32_abi_v1"

/-- Composed `AssuranceLedger` for Hop 0 -> 1 (Rust -> C11). -/
@[expose] def hop01OutLedger : AssuranceLedger :=
  { taintedRun := false
    effectiveGaps :=
      [ .unbridgedSemantics rustBoundaryProfileId,
        .unbridgedSemantics rustBoundaryId,
        .unverifiedDownstream rustBoundaryId,
        .unbridgedSemantics "mir_profile_v2",
        .panicRuntimeAbstraction "mir_profile_v2",
        .unverifiedDownstream "rustc_mir_opt",
        .unverifiedDownstream "llvm_codegen",
        .unverifiedDownstream "linker",
        .unverifiedDownstream "microarch_timing",
        .callerMemoryThreadIsolation "mir_profile_v2",
        .selectedUnitScope ] ++
      c11NodeGaps ++
      [.unbridgedSemantics "sysv_amd64_rust_c11_abi"]
    effectivePlugins :=
      [{ kind := .boundaryAdapter
         adapterId := rustBoundaryId
         coneSha256 := "sha256:rust_extern_c_unwind_abort_v1" },
       { kind := .simAdapter
         adapterId := "sysv_amd64_rust_c11_abi"
         coneSha256 := "sha256:sysv_amd64_rust_c11_u32_abi_v1" }] }

/-- Composed `AssuranceLedger` for Hop 1 -> 2 (C11 -> x86-64 `.o`). -/
@[expose] def hop12OutLedger : AssuranceLedger :=
  { taintedRun := false
    effectiveGaps :=
      [ .unbridgedSemantics "cpp_rung0_c11",
        .callerMemoryThreadIsolation "cpp_rung0_c11",
        .callerRawPtrAliasing "cpp_rung0_c11",
        .unverifiedDownstream "clang_ast_lowering",
        .unverifiedDownstream "cpp_lang_policy_flags",
        .unverifiedDownstream "clang_opt",
        .unverifiedDownstream "llvm_codegen",
        .unverifiedDownstream "linker",
        .unverifiedDownstream "microarch_timing",
        .selectedUnitScope ] ++
      asmNodeGaps ++
      [.unbridgedSemantics "sysv_amd64_c11_x86_leaf_abi"]
    effectivePlugins :=
      asmAssuranceLedger.effectivePlugins ++
      [{ kind := .simAdapter
         adapterId := "sysv_amd64_c11_x86_leaf_abi"
         coneSha256 := "sha256:sysv_amd64_c11_x86_leaf_u32_abi_v1" }] }

/-- `AssuranceConservation.AttributedSimLinkTheorem` for Hop 0 -> 1
(Rust `MirProfileV2 + withUnbridgedBoundary` -> C11 `CppProfileRung0`),
consuming the boundary-lifted ledger produced by `withAttributedBoundaryLedger`
directly with zero manual ledger reconstruction. -/
theorem hop01_attributed_sim_link :
    let MBase := { MirProfileV2 with
      bodyIsExternal := fun b => b.identity == "c11_scale_helper" }
    let boundLedger :=
      withAttributedBoundaryLedger noPinnedBoundaryRef MBase rustUnwindTransform
        .unbridged True.intro rustBoundaryProv
        ⟨rfl, str_nonEmpty_of_beq_false rfl⟩ rustBaseAssuranceLedger
        rustBase_covers_intrinsicGaps
    AttributedSimLinkTheorem noRing0PinnedSim
      (withUnbridgedBoundary rustUnwindTransform MBase)
      rustMixedProg [rustWrapperEntry] [rustC11Stub] []
      [.forallSafety, .termination] boundLedger
      (CppProfileRung0 c11Policy [c11MixedHeaderRecord])
      c11MixedProg [c11HelperEntry] [c11AsmStub] []
      [.forallSafety, .termination] c11AssuranceLedger
      rustToC11SimConv rustToC11SimProv rustC11Stub c11HelperEntry
      hop01OutLedger := by
  intro MBase boundLedger
  have hProv : SimProvenanceValid rustToC11SimProv :=
    ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
  have hBoundGaps : boundLedger.effectiveGaps = rustNodeGaps := rfl
  have hErase :
      eraseDischargedStubGap "c11_scale_helper" rustNodeGaps =
        [ .unbridgedSemantics rustBoundaryProfileId,
          .unbridgedSemantics rustBoundaryId,
          .unverifiedDownstream rustBoundaryId,
          .unbridgedSemantics "mir_profile_v2",
          .panicRuntimeAbstraction "mir_profile_v2",
          .unverifiedDownstream "rustc_mir_opt",
          .unverifiedDownstream "llvm_codegen",
          .unverifiedDownstream "linker",
          .unverifiedDownstream "microarch_timing",
          .callerMemoryThreadIsolation "mir_profile_v2",
          .selectedUnitScope ] := by
    dsimp only [rustNodeGaps, rustBaseGaps, HAppend.hAppend, Append.append,
      List.append, eraseDischargedStubGap]
    rw [string_beq_self "c11_scale_helper"]
    rfl
  refine ⟨cppProfileRung0_modelTotal c11Policy [c11MixedHeaderRecord],
    hProv, ?_, ?_⟩
  · refine ⟨rust_node_backed_by_envelope.2.2.2.2.2.2,
      c11_node_backed_by_envelope.2.2.2.2.2.2,
      rfl, edge_rust_to_c11_backed.no_existsWitnessA,
      str_nonEmpty_of_beq_false rfl, str_ne_of_beq_false rfl,
      str_ne_of_beq_false rfl, ⟨rfl, List.Mem.head _⟩, ?_, (fun _ => rfl),
      edge_rust_to_c11_backed.callee_licenses,
      edge_rust_to_c11_backed.no_caller_modelGap,
      edge_rust_to_c11_backed.no_caller_shapeGap,
      List.Mem.head _, List.Mem.head _,
      edge_rust_to_c11_backed.callee_no_selfStub,
      edge_rust_to_c11_backed.callee_no_selfGap, ?_, ?_⟩
    · intro cs hCs
      cases hCs with
      | head => rfl
      | tail _ h2 =>
        cases h2 with
        | head => rfl
        | tail _ hNil => cases hNil
    · have ⟨sId, sB, cId, cB, hAtA, _, hAtB, _, hStubA, hNonVac, hCalB,
        hDis⟩ := edge_rust_to_c11_backed.witness
      exact ⟨sId, sB, cId, cB, hAtA, hAtB, hStubA, hNonVac, hCalB, hDis⟩
    · rw [hBoundGaps]
      dsimp only [hop01OutLedger, c11AssuranceLedger,
        rustC11Stub, SimConv.disclosedGaps, rustToC11SimConv]
      rw [hErase]
  · unfold withAttributedSimAdapter
    rw [hBoundGaps]
    dsimp only [hop01OutLedger, boundLedger, withAttributedBoundaryLedger,
      rustBaseAssuranceLedger, rustBoundaryProv, boundaryProvenancePlugins,
      c11AssuranceLedger, rustC11Stub, rustToC11SimConv, rustToC11SimProv,
      simProvenancePlugins, SimConv.disclosedGaps]
    rw [hErase]
    rfl

/-- `AssuranceConservation.AttributedSimLinkTheorem` for Hop 1 -> 2
(C11 `CppProfileRung0` -> x86-64 `Anneal.ElfX86` `.o`). -/
theorem hop12_attributed_sim_link :
    AttributedSimLinkTheorem noRing0PinnedSim
      (CppProfileRung0 c11Policy [c11MixedHeaderRecord])
      c11MixedProg [c11HelperEntry] [c11AsmStub] []
      [.forallSafety, .termination] c11AssuranceLedger
      asmLeafModel asmLeafProg [asmLeafEntry] [] []
      [.forallSafety, .termination] asmAssuranceLedger
      c11ToAsmSimConv c11ToAsmSimProv c11AsmStub asmLeafEntry
      hop12OutLedger := by
  have hProv : SimProvenanceValid c11ToAsmSimProv :=
    ⟨rfl, str_nonEmpty_of_beq_false rfl⟩
  have hErase :
      eraseDischargedStubGap "asm_x86_leaf" c11NodeGaps =
        [ .unbridgedSemantics "cpp_rung0_c11",
          .callerMemoryThreadIsolation "cpp_rung0_c11",
          .callerRawPtrAliasing "cpp_rung0_c11",
          .unverifiedDownstream "clang_ast_lowering",
          .unverifiedDownstream "cpp_lang_policy_flags",
          .unverifiedDownstream "clang_opt",
          .unverifiedDownstream "llvm_codegen",
          .unverifiedDownstream "linker",
          .unverifiedDownstream "microarch_timing",
          .selectedUnitScope ] := by
    dsimp only [c11NodeGaps, eraseDischargedStubGap]
    rw [string_beq_self "asm_x86_leaf"]
    rfl
  refine ⟨asmLeafModel_modelTotal, hProv, ?_, ?_⟩
  · refine ⟨c11_node_backed_by_envelope.2.2.2.2.2.2,
      asm_node_backed_by_envelope.2.2.2.2.2.2,
      rfl, edge_c11_to_asm_backed.no_existsWitnessA,
      str_nonEmpty_of_beq_false rfl, str_ne_of_beq_false rfl,
      str_ne_of_beq_false rfl, ⟨rfl, List.Mem.head _⟩, ?_, (fun _ => rfl),
      edge_c11_to_asm_backed.callee_licenses,
      edge_c11_to_asm_backed.no_caller_modelGap,
      edge_c11_to_asm_backed.no_caller_shapeGap,
      List.Mem.head _, List.Mem.head _,
      edge_c11_to_asm_backed.callee_no_selfStub,
      edge_c11_to_asm_backed.callee_no_selfGap, ?_, ?_⟩
    · intro cs hCs
      cases hCs with
      | head => rfl
      | tail _ h2 =>
        cases h2 with
        | head => rfl
        | tail _ hNil => cases hNil
    · have ⟨sId, sB, cId, cB, hAtA, _, hAtB, _, hStubA, hNonVac, hCalB,
        hDis⟩ := edge_c11_to_asm_backed.witness
      exact ⟨sId, sB, cId, cB, hAtA, hAtB, hStubA, hNonVac, hCalB, hDis⟩
    · dsimp only [hop12OutLedger, c11AssuranceLedger, asmAssuranceLedger,
        c11AsmStub, SimConv.disclosedGaps, c11ToAsmSimConv]
      rw [hErase]
  · unfold withAttributedSimAdapter
    dsimp only [hop12OutLedger, c11AssuranceLedger, asmAssuranceLedger,
      c11AsmStub, c11ToAsmSimConv, c11ToAsmSimProv,
      simProvenancePlugins, SimConv.disclosedGaps]
    rw [hErase]
    rfl

/-! ## 7. Master Composed 3-Language Theorem, Non-Vacuity & Negative Checks -/

/-- Three-hop heterogeneous composition witness over Rust (`MirProfileV2` +
`withUnbridgedBoundary`) -> C11 (`CppProfileRung0`) -> x86-64 `.o`
(`Anneal.ElfX86`). -/
theorem mixed_binary_three_hop_envelopes :
    ThreeHopLinkedEnvelopes
      (withUnbridgedBoundary rustUnwindTransform
        { MirProfileV2 with
          bodyIsExternal := fun b => b.identity == "c11_scale_helper" })
      rustMixedProg [rustWrapperEntry] [rustC11Stub] []
      [.forallSafety, .termination]
      (CppProfileRung0 c11Policy [c11MixedHeaderRecord])
      c11MixedProg [c11HelperEntry] [c11AsmStub] []
      [.forallSafety, .termination]
      asmLeafModel asmLeafProg [asmLeafEntry] [] []
      [.forallSafety, .termination]
      rustToC11ExtSimConv rustC11Stub c11HelperEntry
      c11ToAsmExtSimConv c11AsmStub asmLeafEntry
      rustDagNode c11DagNode asmDagNode
      edgeRustToC11 edgeC11ToAsm
      mixedNodePlugins mixedDagEffectiveGaps mixedEffectivePlugins :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   rust_node_backed_by_envelope,
   c11_node_backed_by_envelope,
   asm_node_backed_by_envelope,
   edge_rust_to_c11_backed,
   edge_c11_to_asm_backed,
   rfl, rfl⟩

/-- Master composed three-language contract-refinement theorem (`0` hypotheses):
1. Proves `ThreeHopLinkedEnvelopes` and its induced `DagLinkedEnvelope` across
   concrete independent per-layer envelopes for `MirProfileV2` +
   `withUnbridgedBoundary`, `CppProfileRung0`, and the decoded `Anneal.ElfX86`
   `.o` leaf;
2. Proves `AssuranceConservation.AttributedSimLinkTheorem noRing0PinnedSim` on
   both cross-language contract-refinement hops (feeding `boundLedger` from
   `withAttributedBoundaryLedger` directly into Hop 0 -> 1) and
   `unpinned_boundaryAdapter_blocks_coreVerified` on the Rust unwind-to-abort
   trampoline;
3. Discharges both declared external stubs (`c11_scale_helper`, `asm_x86_leaf`)
   at the contract-refinement level from `mixedDagEffectiveGaps`;
4. Honestly conserves every unbridged semantics (`rustBoundaryProfileId`,
   `rust_extern_c_unwind_abort`, `mir_profile_v2`, `cpp_rung0_c11`,
   `elf_x86_64_leaf_o`), downstream/post-link assumption (`rustc_mir_opt`,
   `clang_ast_lowering`, `post_link_elf_relocation`), and ABI/node plugin
   disclosure (`≠ .coreVerified`);
5. Certifies the real x86-64 `.o` bytes via `StraightLineLeafAbiFixedBasesCert`
   and `localDecodeCoverageOk`. -/
theorem mixed_binary_three_lang_composed_theorem :
    let MBase := { MirProfileV2 with
      bodyIsExternal := fun b => b.identity == "c11_scale_helper" }
    let M0 := withUnbridgedBoundary rustUnwindTransform MBase
    let M1 := CppProfileRung0 c11Policy [c11MixedHeaderRecord]
    let boundLedger :=
      withAttributedBoundaryLedger noPinnedBoundaryRef MBase rustUnwindTransform
        .unbridged True.intro rustBoundaryProv
        ⟨rfl, str_nonEmpty_of_beq_false rfl⟩ rustBaseAssuranceLedger
        rustBase_covers_intrinsicGaps
    DagLinkedEnvelope [rustDagNode, c11DagNode, asmDagNode]
      [edgeRustToC11, edgeC11ToAsm]
      (fun idx nd =>
        match idx with
        | 0 => NodeBackedByEnvelope M0 rustMixedProg [rustWrapperEntry]
                 [rustC11Stub] [] [.forallSafety, .termination] nd
        | 1 => NodeBackedByEnvelope M1 c11MixedProg [c11HelperEntry]
                 [c11AsmStub] [] [.forallSafety, .termination] nd
        | _ => NodeBackedByEnvelope asmLeafModel asmLeafProg [asmLeafEntry]
                 [] [] [.forallSafety, .termination] nd)
      (fun ed =>
        (ed = edgeRustToC11 ∧
          EdgeBackedBySimConv M0 rustMixedProg [rustC11Stub] []
            [.forallSafety, .termination] rustDagNode.gaps
            M1 c11MixedProg [c11HelperEntry] [c11AsmStub]
            [.forallSafety, .termination] c11DagNode.gaps
            rustToC11ExtSimConv rustC11Stub c11HelperEntry ed) ∨
        (ed = edgeC11ToAsm ∧
          EdgeBackedBySimConv M1 c11MixedProg [c11AsmStub] []
            [.forallSafety, .termination] c11DagNode.gaps
            asmLeafModel asmLeafProg [asmLeafEntry] []
            [.forallSafety, .termination] asmDagNode.gaps
            c11ToAsmExtSimConv c11AsmStub asmLeafEntry ed))
      mixedNodePlugins mixedDagEffectiveGaps mixedEffectivePlugins ∧
    AttributedSimLinkTheorem noRing0PinnedSim
      M0 rustMixedProg [rustWrapperEntry] [rustC11Stub] []
      [.forallSafety, .termination] boundLedger
      M1 c11MixedProg [c11HelperEntry] [c11AsmStub] []
      [.forallSafety, .termination] c11AssuranceLedger
      rustToC11SimConv rustToC11SimProv rustC11Stub c11HelperEntry
      hop01OutLedger ∧
    AttributedSimLinkTheorem noRing0PinnedSim
      M1 c11MixedProg [c11HelperEntry] [c11AsmStub] []
      [.forallSafety, .termination] c11AssuranceLedger
      asmLeafModel asmLeafProg [asmLeafEntry] [] []
      [.forallSafety, .termination] asmAssuranceLedger
      c11ToAsmSimConv c11ToAsmSimProv c11AsmStub asmLeafEntry
      hop12OutLedger ∧
    hasBoundaryAssumption mixedDagEffectiveGaps = false ∧
    DisclosedGap.unbridgedSemantics rustBoundaryProfileId ∈
      mixedDagEffectiveGaps ∧
    DisclosedGap.unbridgedSemantics rustBoundaryId ∈ mixedDagEffectiveGaps ∧
    DisclosedGap.unbridgedSemantics "mir_profile_v2" ∈ mixedDagEffectiveGaps ∧
    DisclosedGap.unbridgedSemantics "cpp_rung0_c11" ∈ mixedDagEffectiveGaps ∧
    DisclosedGap.unbridgedSemantics "elf_x86_64_leaf_o" ∈
      mixedDagEffectiveGaps ∧
    DisclosedGap.unverifiedDownstream "rustc_mir_opt" ∈ mixedDagEffectiveGaps ∧
    DisclosedGap.unverifiedDownstream "clang_ast_lowering" ∈
      mixedDagEffectiveGaps ∧
    DisclosedGap.unverifiedDownstream "post_link_elf_relocation" ∈
      mixedDagEffectiveGaps ∧
    classifyExtVerdict false mixedDagEffectiveGaps mixedEffectivePlugins =
      .verifiedWithExtensions ∧
    classifyExtVerdict false mixedDagEffectiveGaps mixedEffectivePlugins ≠
      .coreVerified ∧
    classifyAssurance boundLedger ≠ .coreVerified ∧
    classifyAssurance hop01OutLedger ≠ .coreVerified ∧
    classifyAssurance hop12OutLedger ≠ .coreVerified ∧
    localDecodeCoverageOk asmLeafDecodeCfg [] asmLeafText = true ∧
    StraightLineLeafAbiFixedBasesCert [] asmLeafDecoded := by
  intro MBase M0 M1 boundLedger
  have hDag := threeHopLinkedEnvelopes_to_dag mixed_binary_three_hop_envelopes
  have hDagNotCore :=
    (dagLinkedEnvelope_edge_prevents_core_verified false edgeRustToC11
      (List.Mem.head _) hDag).2
  have hBoundNotCore :=
    (unpinned_boundaryAdapter_blocks_coreVerified noPinnedBoundaryRef MBase
      rustUnwindTransform .unbridged True.intro rustBoundaryProv
      ⟨rfl, str_nonEmpty_of_beq_false rfl⟩ rustBaseAssuranceLedger
      rustBase_covers_intrinsicGaps).2
  have h01NotCore :=
    (unpinned_simLink_blocks_coreVerified hop01_attributed_sim_link).2
  have h12NotCore :=
    (unpinned_simLink_blocks_coreVerified hop12_attributed_sim_link).2
  refine ⟨hDag, hop01_attributed_sim_link, hop12_attributed_sim_link,
    rfl,
    List.Mem.head _,
    List.Mem.tail _ (List.Mem.head _),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))))))))),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _))))),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))),
    rfl, hDagNotCore, hBoundNotCore, h01NotCore, h12NotCore,
    asm_leaf_coverage_ok, asm_leaf_abi_sfi_cert⟩

/-- Constructive per-layer non-vacuity witness (`10 -> 11`, `11 -> 15`,
`15 -> 22`) exercising the operational semantics of the three independent entry
bodies (`MirProfileV2`, `CppProfileRung0`, and decoded `Anneal.ElfX86` machine
code) together with inhabitation of both ABI query simulation relations
(`relQueryRustC11`, `relQueryC11Asm`). Because neither `MirProfileV2` nor
`CppProfileRung0` currently implements call-site stub substitution for external
declarations, this witness executes each layer independently in sequence rather
than through a live cross-language call terminator. -/
theorem mixed_binary_nonvacuous_witness :
    let qRust : Query := { args := [mkRustU32Val 10], callerMem := ⟨[]⟩ }
    let rRust : Val := mkRustU32Val 11
    let qC11 : CppQuery := { args := [.int .w32 .unsigned 11] }
    let rC11 : CppVal := .int .w32 .unsigned 15
    let qAsm : AsmQuery := { edi := 15, savedState := 0 }
    let rAsm : AsmRet := { eax := 22 }
    MirProfileV2.entryDom rustWrapperBody qRust ∧
    MirProfileV2.produces (MirProfileV2.execForBody rustMixedProg 0) qRust
      (.returned rRust ⟨[]⟩) ∧
    relQueryRustC11 (⟨[]⟩, qC11.mem) { args := [rRust], callerMem := ⟨[]⟩ }
      qC11 ∧
    (CppProfileRung0 c11Policy [c11MixedHeaderRecord]).entryDom c11HelperBody
      qC11 ∧
    (CppProfileRung0 c11Policy [c11MixedHeaderRecord]).produces
      (cppExecForBody c11MixedProg 0) qC11 (.returned rC11 qC11.mem) ∧
    relQueryC11Asm (qC11.mem, 0) { args := [rC11], mem := qC11.mem } qAsm ∧
    asmLeafModel.entryDom asmLeafBody qAsm ∧
    asmLeafModel.produces (asmLeafModel.execForBody asmLeafProg 0) qAsm
      (.returned rAsm 0) := by
  intro qRust rRust qC11 rC11 qAsm rAsm
  have h10Lt : (BitVec.ofNat 128 10).toNat < u32Mod :=
    (nat_blt_iff _ _).1 rfl
  have hRustSpec :=
    spec_and_behaviorV2_of_exec_eq (rust_wrapper_exec_all (BitVec.ofNat 128 10)
      ⟨[]⟩ h10Lt rfl)
  have hC11Exec :=
    c11_helper_exec_all 11 qC11.mem ((nat_blt_iff 11 u32Mod).1 rfl) rfl
  refine ⟨rust_u32_entryDom_witness rustWrapperBody rfl rfl,
    ⟨.returned ⟨rRust, ⟨[]⟩⟩, hRustSpec.2.1, rfl⟩,
    ⟨rfl, rfl, rfl, BitVec.ofNat 128 11, 11, rfl, rfl, rfl,
      (nat_blt_iff 11 u32Mod).1 rfl⟩,
    c11_u32_entryDom_witness c11HelperBody rfl,
    ⟨.returned { ret := rC11, mem := qC11.mem }, hC11Exec.2.2.1, rfl⟩,
    ⟨rfl, rfl, 15, rfl, rfl, (nat_blt_iff 15 u32Mod).1 rfl⟩,
    (nat_blt_iff 15 u32Mod).1 rfl,
    ⟨rAsm, asm_leaf_exec_all qAsm, rfl⟩⟩

/-- Negative and fail-closed sanity checks:
1. An extra undischarged external callee (`unverified_libc_hook`) on Node 1
   remains visible in `dagEffectiveGaps` and prevents `.coreVerified`;
2. Omitting the C11 -> x86-64 discharge edge leaves
   `.assumedExternalCallee "asm_x86_leaf"` visible in `dagEffectiveGaps`;
3. Omitting `.unbridgedSemantics "cpp_rung0_c11"` from the C11 envelope gap
   ledger makes `CppEnvelopeTheorem` provably uninhabited;
4. `rustToC11SimConv` rejects a C++ Itanium-mangled callee
   (`CppAbiKind.cxxItanium`) fail-closed;
5. A contract-value mismatch (caller stub requiring `x + 5` vs callee returning
   `x + 4`) makes `ExtStubDischarged` provably uninhabited;
6. An x86-64 `.o` leaf containing `syscall` (`0F 05 C3`), clobbering
   callee-saved `rbx` (`48 31 DB C3`), or reading caller-undefined entry `CF`
   (`adc eax, edi; ret` = `11 F8 C3`) is rejected by
   `asmLeafModel.programAdmitted`;
7. An x86-64 `.o` leaf returning without writing `rax` (`endbr64; ret` =
   `F3 0F 1E FA C3`) fails closed in `evalAsmStream` (`= none`).
-/
theorem mixed_binary_negative_sanity_checks :
    let c11NodeWithExtraGap : DagNodeSummary :=
      { c11DagNode with
        stubIds := ["asm_x86_leaf", "unverified_libc_hook"]
        gaps := c11NodeGaps ++ [.assumedExternalCallee "unverified_libc_hook"] }
    let effWithExtra :=
      dagEffectiveGaps [rustDagNode, c11NodeWithExtraGap, asmDagNode]
        [edgeRustToC11, edgeC11ToAsm]
    let effWithoutHop12 :=
      dagEffectiveGaps [rustDagNode, c11DagNode, asmDagNode] [edgeRustToC11]
    let c11GapsMissingUnbridged : List DisclosedGap :=
      [ .callerMemoryThreadIsolation "cpp_rung0_c11",
        .callerRawPtrAliasing "cpp_rung0_c11",
        .unverifiedDownstream "clang_ast_lowering",
        .unverifiedDownstream "cpp_lang_policy_flags",
        .unverifiedDownstream "clang_opt",
        .unverifiedDownstream "llvm_codegen",
        .unverifiedDownstream "linker",
        .unverifiedDownstream "microarch_timing",
        .selectedUnitScope,
        .assumedExternalCallee "asm_x86_leaf" ]
    let itaniumEntry : CppVerifiedEntry :=
      { c11HelperEntry with sig := { c11U32Sig with abi := .cxxItanium } }
    let wrongValStub :
        AssumedStub MirSignature Query Val CallerMemory :=
      { rustC11Stub with
        contract := {
          rustC11Stub.contract with
          postReturn := fun q r m =>
            m = q.callerMem ∧
            ∀ bits, q.args = [.scalar ⟨.i32, false, bits⟩] →
              r = mkRustU32Val (Nat.mod (bits.toNat + 5) u32Mod)
        } }
    let syscallProg : AsmObjProg :=
      { bodies := [{ asmLeafBody with textBytes := [0x0F, 0x05, 0xC3] }]
        entryDefId := 0 }
    let clobberRbxProg : AsmObjProg :=
      { bodies := [{ asmLeafBody with textBytes := [0x48, 0x31, 0xDB, 0xC3] }]
        entryDefId := 0 }
    let adcLiveInFlagProg : AsmObjProg :=
      { bodies := [{ asmLeafBody with textBytes := [0x11, 0xF8, 0xC3] }]
        entryDefId := 0 }
    let uninitRaxProg : AsmObjProg :=
      { bodies :=
          [{ asmLeafBody with textBytes := [0xF3, 0x0F, 0x1E, 0xFA, 0xC3] }]
        entryDefId := 0 }
    DisclosedGap.assumedExternalCallee "unverified_libc_hook" ∈ effWithExtra ∧
    classifyExtVerdict false effWithExtra [] ≠ .coreVerified ∧
    DisclosedGap.assumedExternalCallee "asm_x86_leaf" ∈ effWithoutHop12 ∧
    ¬ CppEnvelopeTheorem c11Policy c11MixedProg [c11HelperEntry] [c11AsmStub]
        [] [.forallSafety, .termination] c11GapsMissingUnbridged
        [c11MixedHeaderRecord] ∧
    ¬ StubDischargedByVerifiedCallee rustToC11SimConv true true
        (ValidEntryArgsV2 rustC11StubBody)
        (ValidMirReturnValV2 rustC11StubBody)
        (fun cm => validCallerMemory cm = true)
        (CppEntryDom c11Policy [c11MixedHeaderRecord] c11HelperBody)
        (CppReturnValid c11Policy [c11MixedHeaderRecord] c11HelperBody)
        (fun m => validCppMemory c11Policy m = true)
        rustC11Stub itaniumEntry ∧
    ¬ ExtStubDischarged rustToC11ExtSimConv true true
        (ValidEntryArgsV2 rustC11StubBody)
        ((withUnbridgedBoundary rustUnwindTransform
            { MirProfileV2 with
              bodyIsExternal :=
                fun b => b.identity == "c11_scale_helper" }).returnValid
          rustC11StubBody)
        (fun cm => validCallerMemory cm = true)
        (CppEntryDom c11Policy [c11MixedHeaderRecord] c11HelperBody)
        (CppReturnValid c11Policy [c11MixedHeaderRecord] c11HelperBody)
        (fun m => validCppMemory c11Policy m = true)
        wrongValStub c11HelperEntry ∧
    asmLeafModel.programAdmitted syscallProg = false ∧
    asmLeafModel.programAdmitted clobberRbxProg = false ∧
    asmLeafModel.programAdmitted adcLiveInFlagProg = false ∧
    evalAsmProg uninitRaxProg { edi := 15, savedState := 0 } = none := by
  intro c11NodeWithExtraGap effWithExtra effWithoutHop12
    c11GapsMissingUnbridged itaniumEntry wrongValStub
    syscallProg clobberRbxProg adcLiveInFlagProg uninitRaxProg
  have hExtraIn :
      DisclosedGap.assumedExternalCallee "unverified_libc_hook" ∈
        effWithExtra := by
    change DisclosedGap.assumedExternalCallee "unverified_libc_hook" ∈
      mixedDagEffectiveGaps.take 21 ++
        [.assumedExternalCallee "unverified_libc_hook"] ++
        asmNodeGaps
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))
  have hMissingHop12 :
      DisclosedGap.assumedExternalCallee "asm_x86_leaf" ∈ effWithoutHop12 := by
    change DisclosedGap.assumedExternalCallee "asm_x86_leaf" ∈
      mixedDagEffectiveGaps.take 21 ++
        [.assumedExternalCallee "asm_x86_leaf"] ++
        asmNodeGaps
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))
  refine ⟨hExtraIn,
    boundary_gap_prevents_core_verified false effWithExtra []
      (.assumedExternalCallee "unverified_libc_hook") hExtraIn rfl,
    hMissingHop12, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro hEnv
    have hUnb := hEnv.1.2.2.2.2.2.1.2
    dsimp only [c11GapsMissingUnbridged] at hUnb
    cases hUnb with
    | tail _ h1 => cases h1 with
    | tail _ h2 => cases h2 with
    | tail _ h3 => cases h3 with
    | tail _ h4 => cases h4 with
    | tail _ h5 => cases h5 with
    | tail _ h6 => cases h6 with
    | tail _ h7 => cases h7 with
    | tail _ h8 => cases h8 with
    | tail _ h9 => cases h9 with
    | tail _ hNil => cases hNil
  · exact stubDischarge_blocked_of_abiCompat_false rustToC11SimConv true true
      (ValidEntryArgsV2 rustC11StubBody)
      (ValidMirReturnValV2 rustC11StubBody)
      (fun cm => validCallerMemory cm = true)
      (CppEntryDom c11Policy [c11MixedHeaderRecord] c11HelperBody)
      (CppReturnValid c11Policy [c11MixedHeaderRecord] c11HelperBody)
      (fun m => validCppMemory c11Policy m = true)
      rustC11Stub itaniumEntry rfl
  · intro hDis
    let qa : Query := { args := [mkRustU32Val 10], callerMem := ⟨[]⟩ }
    let emptyMem : CppMemory :=
      { allocs := [], nextAllocId := 1, nextAddr := 4096 }
    let qb : CppQuery := { args := [.int .w32 .unsigned 10], mem := emptyMem }
    have hDomA : ValidEntryArgsV2 rustC11StubBody qa :=
      rust_u32_entryDom_witness rustC11StubBody rfl rfl
    have hSim := (hDis.2.2.2 qa hDomA (fun _ => True.intro)).2
      (⟨[]⟩, emptyMem) qb
      ⟨rfl, rfl, rfl, BitVec.ofNat 128 10, 10, rfl, rfl, rfl,
        (nat_blt_iff 10 u32Mod).1 rfl⟩
    have hDomB :
        CppEntryDom c11Policy [c11MixedHeaderRecord] c11HelperBody qb :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hRetValidB :
        CppReturnValid c11Policy [c11MixedHeaderRecord] c11HelperBody
          (.int .w32 .unsigned 14) emptyMem :=
      ⟨rfl, rfl, rfl⟩
    have hPostB :
        c11HelperEntry.contract.postReturn qb (.int .w32 .unsigned 14)
          emptyMem :=
      ⟨rfl, fun n hArgs => by
        injection hArgs with hInt
        injection hInt with _ _ hN
        rw [← hN]
        rfl⟩
    have ⟨_, hBack⟩ :=
      hSim.2.2.1 (.int .w32 .unsigned 14) emptyMem hRetValidB hPostB
    have hPostA :=
      (hBack (mkRustU32Val 14) ⟨[]⟩
        ⟨rfl, rfl, 14, rfl, rfl, (nat_blt_iff 14 u32Mod).1 rfl⟩).2 True.intro
    have hEq14_15 : mkRustU32Val 14 = mkRustU32Val 15 :=
      hPostA.2 (BitVec.ofNat 128 10) rfl
    injection hEq14_15 with hSv
    injection hSv with _ _ hBv
    have hNatEq : (BitVec.ofNat 128 14).toNat = (BitVec.ofNat 128 15).toNat :=
      congrArg BitVec.toNat hBv
    cases hNatEq

end Anneal.Framework.MixedBinaryCanary

end
