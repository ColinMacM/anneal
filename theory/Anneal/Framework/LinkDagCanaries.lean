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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.Framework
public import Trusted.Framework.Link
public import Anneal.InitLemmas
public import Anneal.Framework.Link
public import Anneal.Framework.AssuranceConservation
public import Anneal.Framework.ExtensibleLink
public import Anneal.Framework.LinkDag
public import Anneal.Framework.UnwindCatchLink
public import Anneal.Ffi.UnwindCatch

public section

/-!
# Multi-Hop DAG Linking Pass-1 Canaries (`Anneal.Framework.LinkDagCanaries`)

Zero-hypothesis constructive positive and negative canaries for
`Anneal.Framework.LinkDag`:

1. **Transitive 3-hop chain (`Java -> C++ -> Rust`):** Verifies middle-node
   discharged `.assumedExternalCallee` erasure and per-edge `simGaps`
   propagation (`canary_chain_transitive_erasure_and_simGaps`), paired with a
   negative control preserving undischarged middle-node stubs
   (`canary_chain_undischarged_middle_survives`).
2. **Fail-closed topological guards:** Verifies `composeDagGaps` returns
   `none` on back-edges, in-range back-edges, self-loops, out-of-range callers,
   and empty graphs (`canary_invalid_graphs_fail_closed`).
3. **Diamond DAG 11-constructor deduplication:** Verifies shared-callee
   payload gaps AND nullary gaps (`.selectedUnitScope`, `.rawLegacySpec`)
   deduplicate cleanly (`canary_diamond_dedup_payload_and_nullary`) while
   distinct payloads and constructors are never conflated
   (`canary_dedup_preserves_distinct`).
4. **`ExtensibleLink` bridge diamond canary:** Exercises
   `composeExtensibleDagGaps` on a 4-node forward-indexed diamond DAG
   (`Rust -> {C11_a, C11_b} -> ASM`) carrying per-edge `SimConv.disclosedGaps`
   and verifies back-edge rejection (`canary_extensible_diamond_bridge`,
   `canary_extensible_backedge_fails_closed`).
5. **Constructive `DagLinkedTheorem` positive and negative canaries:**
   Instantiates a full 2-hop `DagLinkedTheorem` backed by concrete
   `ExecutionModel` envelopes and `DagEdgeDischarged`
   (`canary_dagLinkedTheorem_inhabited`), plus a negative refutation showing a
   back-edge blocks `DagLinkedTheorem`
   (`canary_dagLinkedTheorem_blocked_by_backedge`).
6. **Unwind-catching stub-discharge bridge canary:** Exercises
   `Anneal.Framework.UnwindCatchLink.stubDischarged_withUnwindCatch` to
   discharge a `noUnwind = true` caller `AssumedStub` against a potentially
   unwinding `VerifiedEntry` (`noUnwind = false`), mapping normal returns and
   caught unwinds into distinct caller return values
   (`canary_stubDischarged_withUnwindCatch`).
-/

namespace Anneal.Framework.LinkDagCanaries

open Trusted.Framework Anneal.InitLemmas Anneal.Framework.Link
open Anneal.Framework.ExtensibleLink Anneal.Framework.LinkDag
open Anneal.Framework.UnwindCatchLink Anneal.Ffi.UnwindCatch

/-! ## 1. Three-Hop Chain and Undischarged Middle-Node Control -/

@[expose] def chainGaps : Nat → List DisclosedGap
  | 2 => [.assumedExternalCallee "cpp_bridge"]
  | 1 => [.assumedExternalCallee "rust_leaf", .unbridgedSemantics "cpp_rung0"]
  | 0 => [.unverifiedDownstream "external_codec"]
  | _ => []

@[expose] def chainEdges : List DagEdge :=
  [ { caller  := 2
      sym     := "cpp_bridge"
      callee  := 1
      simGaps := [.unbridgedSemantics "jni_abi_v1"] },
    { caller  := 1
      sym     := "rust_leaf"
      callee  := 0
      simGaps := [.unbridgedSemantics "c_abi_v1"] } ]

/-- 3-hop chain (`2 -> 1 -> 0`) transitively erases both discharged stubs while
propagating leaf gaps and per-edge `simGaps` in first-seen order. -/
theorem canary_chain_transitive_erasure_and_simGaps :
    composeDagGaps 3 chainGaps chainEdges =
      some [ .unbridgedSemantics "cpp_rung0",
             .unverifiedDownstream "external_codec",
             .unbridgedSemantics "c_abi_v1",
             .unbridgedSemantics "jni_abi_v1" ] :=
  rfl

@[expose] def chainGapsUndischarged : Nat → List DisclosedGap
  | 1 => [ .assumedExternalCallee "rust_leaf",
           .assumedExternalCallee "external_helper",
           .unbridgedSemantics "cpp_rung0" ]
  | n => chainGaps n

/-- Negative control: an undischarged middle-node `.assumedExternalCallee` gap
survives into the root effective gap ledger. -/
theorem canary_chain_undischarged_middle_survives :
    composeDagGaps 3 chainGapsUndischarged chainEdges =
      some [ .assumedExternalCallee "external_helper",
             .unbridgedSemantics "cpp_rung0",
             .unverifiedDownstream "external_codec",
             .unbridgedSemantics "c_abi_v1",
             .unbridgedSemantics "jni_abi_v1" ] :=
  rfl

/-! ## 2. Fail-Closed Back-Edge, Self-Loop, OOB, and Empty-Graph Guards -/

@[expose] def backGaps : Nat → List DisclosedGap
  | 1 => [.assumedExternalCallee "cpp_bridge"]
  | 2 => [.unverifiedDownstream "must_not_drop"]
  | _ => []

/-- Back-edges (out-of-range and in-range), self-loops, out-of-range callers,
empty graphs, and unreachable orphan nodes all fail closed with `none`. -/
theorem canary_invalid_graphs_fail_closed :
    composeDagGaps 2 backGaps [⟨1, "cpp_bridge", 2, []⟩] = none ∧
    composeDagGaps 3 backGaps [⟨1, "cpp_bridge", 2, []⟩] = none ∧
    composeDagGaps 2 backGaps [⟨1, "cpp_bridge", 1, []⟩] = none ∧
    composeDagGaps 2 chainGaps [⟨2, "cpp_bridge", 1, []⟩] = none ∧
    composeDagGaps 0 chainGaps [] = none ∧
    composeDagGaps 2 backGaps [] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Diamond DAG 11-Constructor Deduplication -/

@[expose] def diamondGaps : Nat → List DisclosedGap
  | 3 => [.assumedExternalCallee "branch_a", .assumedExternalCallee "branch_b"]
  | 2 => [.assumedExternalCallee "shared_leaf"]
  | 1 => [.assumedExternalCallee "shared_leaf"]
  | 0 => [ .selectedUnitScope,
           .rawLegacySpec,
           .unverifiedDownstream "shared_sink",
           .panicRuntimeAbstraction "mir_v2" ]
  | _ => []

@[expose] def diamondEdges : List DagEdge :=
  [ ⟨3, "branch_a", 2, [.unbridgedSemantics "shared_abi"]⟩,
    ⟨3, "branch_b", 1, [.unbridgedSemantics "shared_abi"]⟩,
    ⟨2, "shared_leaf", 0, []⟩,
    ⟨1, "shared_leaf", 0, []⟩ ]

/-- Diamond DAG (`3 -> {2, 1} -> 0`) deduplicates shared-callee nullary gaps
(`.selectedUnitScope`, `.rawLegacySpec`), payload gaps, and identical per-edge
`simGaps` into linear size. -/
theorem canary_diamond_dedup_payload_and_nullary :
    composeDagGaps 4 diamondGaps diamondEdges =
      some [ .selectedUnitScope,
             .rawLegacySpec,
             .unverifiedDownstream "shared_sink",
             .panicRuntimeAbstraction "mir_v2",
             .unbridgedSemantics "shared_abi" ] :=
  rfl

@[expose] def distinctGaps : Nat → List DisclosedGap
  | 0 => [ .assumedExternalCallee "sym_x",
           .assumedExternalCallee "sym_y",
           .unverifiedDownstream "sym_x",
           .selectedUnitScope,
           .rawLegacySpec ]
  | _ => []

/-- Soundness control: distinct constructors and distinct payloads are never
conflated by `dedupGaps`. -/
theorem canary_dedup_preserves_distinct :
    composeDagGaps 1 distinctGaps [] =
      some [ .assumedExternalCallee "sym_x",
             .assumedExternalCallee "sym_y",
             .unverifiedDownstream "sym_x",
             .selectedUnitScope,
             .rawLegacySpec ] :=
  rfl

/-! ## 4. `ExtensibleLink` Forward-Indexed Diamond Bridge Canaries -/

@[expose] def extNode (pid : String) (entries stubs : List String)
    (gaps : List DisclosedGap) : DagNodeSummary :=
  { profileId   := pid
    claimShapes := [.forallSafety]
    entryIds    := entries
    stubIds     := stubs
    refIds      := []
    gaps        := gaps }

@[expose] def extDiamondNodes : List DagNodeSummary :=
  [ extNode "rust_root" ["main_fn"] ["c_left", "c_right"]
      [.assumedExternalCallee "c_left", .assumedExternalCallee "c_right"],
    extNode "c_left_mod" ["c_left"] ["asm_leaf"]
      [.assumedExternalCallee "asm_leaf"],
    extNode "c_right_mod" ["c_right"] ["asm_leaf"]
      [.assumedExternalCallee "asm_leaf"],
    extNode "asm_leaf_mod" ["asm_leaf"] []
      [.selectedUnitScope, .unbridgedSemantics "elf_x86_64"] ]

@[expose] def extDiamondEdges : List (DagLinkEdge × List DisclosedGap) :=
  [ (⟨0, 1, "c_left", "sysv_c", "sha_a"⟩, [.unbridgedSemantics "sysv_c"]),
    (⟨0, 2, "c_right", "sysv_c", "sha_b"⟩, [.unbridgedSemantics "sysv_c"]),
    (⟨1, 3, "asm_leaf", "sysv_asm", "sha_c"⟩, [.unbridgedSemantics "sysv_asm"]),
    (⟨2, 3, "asm_leaf", "sysv_asm", "sha_d"⟩, [.unbridgedSemantics "sysv_asm"]) ]

/-- Forward-indexed `ExtensibleLink` diamond (`0 -> {1, 2} -> 3`) composes via
`composeExtensibleDagGaps` and `composeExtensibleDagLedger`, erasing discharged
stubs, deduplicating shared nullary and payload leaf gaps, propagating
deduplicated per-edge `SimConv.disclosedGaps`, and classifying as
`.verifiedWithExtensions` (never `.coreVerified`) with all 4 `ExtSimConv`
plugin disclosures preserved. -/
theorem canary_extensible_diamond_bridge :
    composeExtensibleDagGaps extDiamondNodes extDiamondEdges =
      some [ .selectedUnitScope,
             .unbridgedSemantics "elf_x86_64",
             .unbridgedSemantics "sysv_asm",
             .unbridgedSemantics "sysv_c" ] ∧
    (match composeExtensibleDagLedger extDiamondNodes extDiamondEdges with
     | none => false
     | some (eff, plugins) =>
       match classifyExtVerdict false eff plugins with
       | .verifiedWithExtensions => Nat.beq plugins.length 4
       | .coreVerified => false
       | .tainted => false) = true :=
  ⟨rfl, rfl⟩

/-- A reversed edge (`callerIdx > calleeIdx`) appended onto a root-reachable
spanning edge set still causes `composeExtensibleDagGaps` to fail closed with
`none`, isolating back-edge rejection from reachability rejection. -/
theorem canary_extensible_backedge_fails_closed :
    allReachableFromRoot
      (extDiamondEdges ++ [(⟨2, 1, "c_left", "sysv_c", "sha_bad"⟩, [])]) 3 =
      true ∧
    composeExtensibleDagGaps extDiamondNodes
      (extDiamondEdges ++ [(⟨2, 1, "c_left", "sysv_c", "sha_bad"⟩, [])]) =
      none :=
  ⟨rfl, rfl⟩

/-! ## 5. Constructive `DagLinkedTheorem` Positive and Negative Canaries -/

private theorem nat_ne_of_beq_false {m n : Nat} (h : Nat.beq m n = false) :
    m ≠ n := by
  intro hEq
  subst hEq
  rw [nat_beq_refl m] at h
  cases h

private theorem ne_str_len {a b : String}
    (h : Nat.beq a.toByteArray.data.toList.length
           b.toByteArray.data.toList.length = false) :
    a ≠ b := by
  intro hEq
  exact nat_ne_of_beq_false h
    (congrArg (fun s => s.toByteArray.data.toList.length) hEq)

@[expose] def dagCallerModel : ExecutionModel Unit Bool Unit Unit Unit Unit :=
  { profileId        := "dag_caller_v1"
    oracleGrade      := .biFaultEquiv "dag_caller_ref"
    programAdmitted  := fun _ => true
    bodyAdmitted     := fun _ _ => true
    isPartialScope   := fun _ => false
    bodyAt           := fun _ n =>
      match n with
      | 0 => some false
      | 1 => some true
      | _ => none
    uniqueIdentities := fun _ => true
    bodyIdentity     := fun b =>
      match b with
      | false => "root_entry"
      | true  => "leaf_callee"
    bodyIsUnsafe     := fun _ => false
    bodyIsExternal   := fun b => b
    bodyMatchesSig   := fun _ _ => true
    modelGaps        := []
    requiredGaps     := fun _ => []
    claimShapeGaps   := fun _ => []
    entryDom         := fun _ _ => True
    returnValid      := fun _ _ _ => True
    memValid         := fun _ => True
    execForBody      := fun p _ => p
    wellFormed       := fun _ _ => True
    produces         := fun _ _ out => out = .returned () ()
    diverges         := fun _ _ => False
    faultsUB         := fun _ _ => False
    hasUnsafeCall    := fun _ => false
    callSafetyAt     := fun _ _ _ => True }

@[expose] def dagCalleeModel : ExecutionModel Unit Unit Unit Unit Unit Unit :=
  { profileId        := "dag_leaf_v1"
    oracleGrade      := .unbridged "dag_leaf_v1"
    programAdmitted  := fun _ => true
    bodyAdmitted     := fun _ _ => true
    isPartialScope   := fun _ => false
    bodyAt           := fun _ n =>
      match n with
      | 0 => some ()
      | _ => none
    uniqueIdentities := fun _ => true
    bodyIdentity     := fun _ => "leaf_callee"
    bodyIsUnsafe     := fun _ => false
    bodyIsExternal   := fun _ => false
    bodyMatchesSig   := fun _ _ => true
    modelGaps        := []
    requiredGaps     := fun _ => []
    claimShapeGaps   := fun _ => []
    entryDom         := fun _ _ => True
    returnValid      := fun _ _ _ => True
    memValid         := fun _ => True
    execForBody      := fun p _ => p
    wellFormed       := fun _ _ => True
    produces         := fun _ _ out => out = .returned () ()
    diverges         := fun _ _ => False
    faultsUB         := fun _ _ => False
    hasUnsafeCall    := fun _ => false
    callSafetyAt     := fun _ _ _ => True }

@[expose] def dagSim : SimConv Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { convId    := "dag_abi_v1"
    grade     := .unbridged "dag_abi_v1"
    abiCompat := fun _ _ => true
    relQuery  := fun _ _ _ => True
    relReturn := fun _ _ _ _ _ => True
    relUnwind := fun _ _ _ => True
    relAbort  := fun _ _ _ => True }

@[expose] def dagRootEntry : VerifiedEntry Unit Unit Unit Unit :=
  { identity := "root_entry"
    sig      := ()
    contract := {
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

@[expose] def dagStub : AssumedStub Unit Unit Unit Unit :=
  { identity := "leaf_callee"
    sig      := ()
    contract := {
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

@[expose] def dagLeafEntry : VerifiedEntry Unit Unit Unit Unit :=
  { identity := "leaf_callee"
    sig      := ()
    contract := {
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

@[expose] def twoNodeGaps : Nat → List DisclosedGap
  | 1 => [.assumedExternalCallee "leaf_callee"]
  | 0 => [.unbridgedSemantics "dag_leaf_v1"]
  | _ => []

@[expose] def twoNodeEdge : DagEdge :=
  { caller  := 1
    sym     := "leaf_callee"
    callee  := 0
    simGaps := dagSim.disclosedGaps }

@[expose] def twoNodeEnvelopes : Nat → DagNodeEnvelope
  | 0 =>
    { Prog    := Unit
      Body    := Unit
      Sig     := Unit
      Q       := Unit
      R       := Unit
      M       := Unit
      model   := dagCalleeModel
      prog    := ()
      entries := [dagLeafEntry]
      stubs   := []
      refs    := []
      shapes  := [.forallSafety, .termination]
      gaps    := twoNodeGaps 0 }
  | _ =>
    { Prog    := Unit
      Body    := Bool
      Sig     := Unit
      Q       := Unit
      R       := Unit
      M       := Unit
      model   := dagCallerModel
      prog    := ()
      entries := [dagRootEntry]
      stubs   := [dagStub]
      refs    := []
      shapes  := [.forallSafety, .termination]
      gaps    := twoNodeGaps 1 }

/-- Zero-hypothesis positive canary proving the concrete node-bound
`DagLinkedTheorem` is jointly satisfiable with `EnvelopeTheorem` and
`DagEdgeDischarged` over `twoNodeEnvelopes`, erasing
`.assumedExternalCallee "leaf_callee"` while preserving the callee and
`SimConv` disclosures. -/
theorem canary_dagLinkedTheorem_inhabited :
    DagLinkedTheorem 2 twoNodeEnvelopes [twoNodeEdge]
      [.unbridgedSemantics "dag_leaf_v1", .unbridgedSemantics "dag_abi_v1"] := by
  refine ⟨Nat.zero_lt_succ 1, ?_, ?_, rfl⟩
  · intro u hLt
    cases u with
    | zero =>
      refine ⟨?_, fun _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨.returned () (), rfl⟩⟩
      refine ⟨⟨ne_str_len rfl, rfl, (fun _ _ _ => rfl), rfl,
               (fun h => Bool.noConfusion h), ⟨rfl, List.Mem.head _⟩,
               ?_, (fun _ h => by cases h)⟩,
              ?_, ⟨ne_str_len rfl, (fun _ h => by cases h), True.intro⟩,
              ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
      · intro cs hM
        cases hM with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ h2 =>
          cases h2 with
          | head => exact ⟨rfl, fun _ h => by cases h⟩
          | tail _ hNil => cases hNil
      · intro _ _
        exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
      · intro e hM
        cases hM with
        | head =>
          refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                  (fun _ _ _ => True.intro), ?_, ?_⟩
          · intro _ _ _
            refine ⟨(fun _ hDiv => hDiv),
                    (fun _ _ _ => ⟨True.intro, True.intro⟩),
                    (fun _ h => by cases h),
                    (fun _ h => by cases h)⟩
          · exact Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
              ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩
        | tail _ hNil => cases hNil
      · intro defId _ hGet
        cases defId with
        | zero => exact List.Mem.head _
        | succ _ => cases hGet
    | succ k =>
      cases k with
      | zero =>
        refine ⟨?_, fun _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨.returned () (), rfl⟩⟩
        refine ⟨⟨ne_str_len rfl, rfl, (fun _ _ _ => rfl), rfl,
                 (fun h => Bool.noConfusion h), ne_str_len rfl,
                 ?_, (fun _ h => by cases h)⟩,
                ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
        · intro cs hM
          cases hM with
          | head => exact ⟨rfl, fun _ h => by cases h⟩
          | tail _ h2 =>
            cases h2 with
            | head => exact ⟨rfl, fun _ h => by cases h⟩
            | tail _ hNil => cases hNil
        · intro _ _
          exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
        · refine ⟨ne_str_len rfl, ?_, ne_str_len rfl,
                  (fun _ h => by cases h), True.intro⟩
          intro t hM
          cases hM with
          | head => exact ne_str_len rfl
          | tail _ hNil => cases hNil
        · intro e hM
          cases hM with
          | head =>
            refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                    (fun _ _ _ => True.intro), ?_, ?_⟩
            · intro _ _ _
              refine ⟨(fun _ hDiv => hDiv),
                      (fun _ _ _ => ⟨True.intro, True.intro⟩),
                      (fun _ h => by cases h),
                      (fun _ h => by cases h)⟩
            · exact Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
                ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩
          | tail _ hNil => cases hNil
        · intro s hM
          cases hM with
          | head =>
            refine ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                    List.Mem.head _, ?_⟩
            intro _ _ _
            exact Or.inr (Or.inl ⟨(), (), True.intro, True.intro⟩)
          | tail _ hNil => cases hNil
        · intro defId _ hGet
          cases defId with
          | zero =>
            injection hGet with hEq
            subst hEq
            exact List.Mem.head _
          | succ m =>
            cases m with
            | zero =>
              injection hGet with hEq
              subst hEq
              exact List.Mem.tail _ (List.Mem.head _)
            | succ _ => cases hGet
      | succ k' =>
        have hGe := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hLt)
        cases hGe
  · intro e hM
    cases hM with
    | tail _ hNil => cases hNil
    | head =>
      refine ⟨Nat.zero_lt_succ 0, Nat.lt_succ_self 1,
              Unit, dagSim, dagStub, dagLeafEntry, ?_⟩
      refine ⟨rfl, (fun _ h => h), rfl, ?_, ne_str_len rfl, ne_str_len rfl,
              ne_str_len rfl, ⟨rfl, List.Mem.head _⟩, ?_, (fun _ => rfl),
              (fun h => by cases h), (fun _ _ h => by cases h),
              List.Mem.head _, List.Mem.head _,
              (fun _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨.returned () (), rfl⟩),
              rfl, rfl,
              ?_, (fun _ h => by cases h), ?_⟩
      · intro hEx
        cases hEx with
        | tail _ h2 =>
          cases h2 with
          | tail _ hNil => cases hNil
      · intro cs hMcs
        cases hMcs with
        | head => exact ⟨List.Mem.head _, rfl, rfl, fun _ h => by cases h⟩
        | tail _ h2 =>
          cases h2 with
          | head =>
            exact ⟨List.Mem.tail _ (List.Mem.head _), rfl, rfl,
              fun _ h => by cases h⟩
          | tail _ hNil => cases hNil
      · intro hIn
        cases hIn with
        | tail _ hNil => cases hNil
      · refine ⟨1, true, 0, (), rfl, rfl, rfl, rfl,
                ⟨rfl, rfl, rfl, (fun _ h => by cases h), List.Mem.head _,
                  fun _ _ _ => Or.inr (Or.inl ⟨(), (), True.intro, True.intro⟩)⟩,
                Or.inl (Or.inl ⟨(), True.intro,
                  ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩),
                ⟨rfl, rfl, rfl, (fun _ h => by cases h),
                  (fun _ _ _ => True.intro), ?_,
                  Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
                    ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩⟩,
                rfl, rfl, ⟨fun h => h, fun h => h, fun h => h⟩, ?_⟩
        · intro _ _ _
          refine ⟨(fun _ hDiv => hDiv),
                  (fun _ _ _ => ⟨True.intro, True.intro⟩),
                  (fun _ h => by cases h),
                  (fun _ h => by cases h)⟩
        · intro _ _ _
          refine ⟨⟨(), (), True.intro⟩, ?_⟩
          intro _ _ _
          refine ⟨True.intro, ⟨(fun h => Bool.noConfusion h), True.intro⟩,
                  ?_, (fun h => by cases h), (fun h => by cases h)⟩
          intro _ _ _ _
          exact ⟨⟨(), (), True.intro⟩, fun _ _ _ => ⟨True.intro, fun _ => True.intro⟩⟩

/-- Negative canaries: `DagEdgeDischarged` provably rejects a dropped `simGaps`
field (`simGaps := []`), a mismatched `edge.sym`, and an empty bridged oracle
identifier (`grade := .forwardSim ""`). -/
theorem canary_dagEdgeDischarged_rejects_unbound_edge_and_empty_oid :
    ¬ DagEdgeDischarged
        dagCallerModel () [dagStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "leaf_callee"]
        dagCalleeModel () [dagLeafEntry] []
        [.forallSafety, .termination] [.unbridgedSemantics "dag_leaf_v1"]
        dagSim dagStub dagLeafEntry ⟨1, "leaf_callee", 0, []⟩ ∧
    ¬ DagEdgeDischarged
        dagCallerModel () [dagStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "leaf_callee"]
        dagCalleeModel () [dagLeafEntry] []
        [.forallSafety, .termination] [.unbridgedSemantics "dag_leaf_v1"]
        dagSim dagStub dagLeafEntry ⟨1, "other_sym", 0, dagSim.disclosedGaps⟩ ∧
    ¬ DagEdgeDischarged
        dagCallerModel () [dagStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "leaf_callee"]
        dagCalleeModel () [dagLeafEntry] []
        [.forallSafety, .termination] [.unbridgedSemantics "dag_leaf_v1"]
        { dagSim with grade := .forwardSim "" } dagStub dagLeafEntry
        ⟨1, "leaf_callee", 0, []⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hIn := h.2.1 (.unbridgedSemantics "dag_abi_v1") (List.Mem.head _)
    cases hIn
  · intro h
    exact ne_str_len rfl h.1
  · intro h
    exact h.2.2.2.2.2.2.2.1 rfl

/-- Negative anti-vacuity canary: `DagEdgeDischarged` provably blocks an
`impossibleTotalContract` callee entry under `ModelTotal`, matching
`ExtensibleLink.edgeBackedBySimConv_blocks_impossible_callee`. -/
theorem canary_dagEdgeDischarged_blocks_impossible_callee :
    ¬ DagEdgeDischarged
        dagCallerModel () [dagStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "leaf_callee"]
        dagCalleeModel ()
        [{ identity := "leaf_callee", sig := (),
           contract := impossibleTotalContract Unit Unit Unit,
           requireInhabited := true }]
        [] [.forallSafety, .termination] [.unbridgedSemantics "dag_leaf_v1"]
        dagSim dagStub
        { identity := "leaf_callee", sig := (),
          contract := impossibleTotalContract Unit Unit Unit,
          requireInhabited := true }
        twoNodeEdge :=
  dagEdgeDischarged_blocks_impossible_callee (fun _ _ _ => ⟨(), True.intro⟩)

/-- Negative canaries: `composeExtensibleDagGaps` fails closed (`none`) on a
root-reachable forward edge whose symbol is missing from `callee.entryIds` or
whose `simExtId` is empty (`checkDagEdgesValid = false`), as well as on a
disconnected non-root node or multi-root graph. -/
theorem canary_extensible_unreachable_rejected :
    composeExtensibleDagGaps
      [ extNode "root_m" ["f"] ["missing_sym"]
          [.assumedExternalCallee "missing_sym"],
        extNode "leaf_m" ["other_fn"] [] [] ]
      [ (⟨0, 1, "missing_sym", "c_abi", "sha"⟩, []) ] = none ∧
    composeExtensibleDagGaps
      [ extNode "root_m" ["f"] ["g"] [.assumedExternalCallee "g"],
        extNode "leaf_m" ["g"] [] [] ]
      [ (⟨0, 1, "g", "", "sha"⟩, []) ] = none ∧
    composeExtensibleDagGaps
      [ extNode "root_m" ["f"] [] [],
        extNode "orphan_m" ["g"] [] [.unverifiedDownstream "orphan_gap"] ]
      [] = none ∧
    composeExtensibleDagGaps
      [ extNode "root_a" ["f"] [] [],
        extNode "root_b" ["g"] ["h"] [.assumedExternalCallee "h"],
        extNode "leaf_h" ["h"] [] [.unverifiedDownstream "hidden_gap"] ]
      [ (⟨1, 2, "h", "c_abi", "sha"⟩, []) ] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative canaries: a back-edge (`caller = 0, callee = 1`) OR an
unreachable node (`es = []` for `k = 2`) provably blocks `DagLinkedTheorem` for
any concrete `DagNodeEnvelope` assignment and any claimed gap ledger. -/
theorem canary_dagLinkedTheorem_blocked_by_backedge
    (nodes : Nat → DagNodeEnvelope)
    (eff : List DisclosedGap) :
    ¬ DagLinkedTheorem 2 nodes [⟨0, "leaf_callee", 1, []⟩] eff ∧
    ¬ DagLinkedTheorem 2 nodes [] eff :=
  ⟨dagLinkedTheorem_blocked_of_invalid_edge (List.Mem.head _) rfl,
   dagLinkedTheorem_blocked_of_unreachable rfl⟩

@[expose] def nonTotalRootModel : ExecutionModel Unit Unit Unit Unit Unit Unit :=
  { dagCalleeModel with
    profileId   := "non_total_root"
    oracleGrade := .unbridged "non_total_root"
    produces    := fun _ _ _ => False
    diverges    := fun _ _ => False }

/-- Negative anti-vacuity canary: a root node whose `ExecutionModel` has empty
`produces := False` and `diverges := False` fails `ModelTotal` and provably
blocks `DagLinkedTheorem` (preventing vacuous root claims). -/
theorem canary_dagLinkedTheorem_blocks_non_total_root
    (eff : List DisclosedGap) :
    ¬ DagLinkedTheorem 1
        (fun _ =>
          { Prog    := Unit
            Body    := Unit
            Sig     := Unit
            Q       := Unit
            R       := Unit
            M       := Unit
            model   := nonTotalRootModel
            prog    := ()
            entries := [dagRootEntry]
            stubs   := []
            refs    := []
            shapes  := [.forallSafety, .termination]
            gaps    := [.unbridgedSemantics "non_total_root"] })
        [] eff := by
  intro hDag
  have hTotRoot := (hDag.2.1 0 (Nat.zero_lt_succ 0)).2
  cases hTotRoot () 0 () () rfl rfl rfl rfl True.intro True.intro with
  | inl hProd =>
    cases hProd with
    | intro _ hF => exact hF
  | inr hDiv => exact hDiv

/-! ## 6. Unwind-Catching Stub-Discharge Bridge Canary -/

@[expose] def unwindCatchBaseSim :
    SimConv Unit Unit Nat Unit Unit Unit Nat Unit Unit :=
  { convId    := "unwind_base_abi"
    grade     := .biFaultEquiv "pass2_abi_cert"
    abiCompat := fun _ _ => true
    relQuery  := fun _ _ _ => True
    relReturn := fun _ rb _ ra _ => ra = rb
    relUnwind := fun _ _ _ => True
    relAbort  := fun _ _ _ => True }

@[expose] def unwindCatchForwardSimBase :
    SimConv Unit Unit Nat Unit Unit Unit Nat Unit Unit :=
  { unwindCatchBaseSim with grade := .forwardSim "pass2_abi_cert" }

@[expose] def unwindCatchCallerStub : AssumedStub Unit Unit Nat Unit :=
  { identity := "throwing_upcall"
    sig      := ()
    contract := {
      postReturn := fun _ ra _ => ra = 0 ∨ ra = 1
      effects    := { terminates := true, noUnwind := true, noAbort := true } } }

@[expose] def unwindCatchCalleeEntry : VerifiedEntry Unit Unit Nat Unit :=
  { identity := "throwing_upcall"
    sig      := ()
    contract := {
      postReturn := fun _ rb _ => rb = 0
      postUnwind := fun _ _ => True
      effects    := { terminates := true, noUnwind := false, noAbort := true } } }

/-- Zero-hypothesis positive canary exercising
`Anneal.Framework.UnwindCatchLink.stubDischarged_withUnwindCatch`: discharges a
`noUnwind = true` caller `AssumedStub` against a potentially unwinding
`VerifiedEntry` (`noUnwind = false`) by translating normal returns (`0`) via
`unwindCatchBaseSim.relReturn` and caught unwinds into error code `1`. -/
theorem canary_stubDischarged_withUnwindCatch :
    StubDischargedByVerifiedCallee
      (simConvWithUnwindCatch unwindCatchBaseSim "unwind_catch_v1"
        (fun _ _ ra _ => ra = 1))
      false false
      (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ => True)
      (caughtReturnValid (fun (_ : Nat) (_ : Unit) => True) (fun _ => True))
      (fun _ => True)
      unwindCatchCallerStub
      { identity         := unwindCatchCalleeEntry.identity
        sig              := unwindCatchCalleeEntry.sig
        contract         := caughtCalleeContract unwindCatchCalleeEntry.contract
        requireInhabited := unwindCatchCalleeEntry.requireInhabited } := by
  refine stubDischarged_withUnwindCatch
    unwindCatchBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
    false false
    (fun _ => True) (fun _ _ => True) (fun _ => True)
    (fun _ => True) (fun _ _ => True) (fun _ => True)
    unwindCatchCallerStub unwindCatchCalleeEntry
    rfl rfl (fun _ => rfl) (fun _ => rfl) ?_
  intro _ _ _
  refine ⟨⟨(), (), True.intro⟩, ?_⟩
  intro _ _ _
  refine ⟨True.intro, ⟨(fun h => Bool.noConfusion h), True.intro⟩, ?_, ?_, ?_⟩
  · intro rb _ _ hPost
    refine ⟨⟨rb, (), rfl⟩, ?_⟩
    intro ra _ hRel
    exact ⟨True.intro, fun _ => Or.inl (Eq.trans hRel hPost)⟩
  · intro _ _ _ _
    refine ⟨⟨1, (), rfl⟩, ?_⟩
    intro ra _ hRel
    exact ⟨True.intro, fun _ => Or.inr hRel⟩
  · intro hNoAbt
    cases hNoAbt

@[expose] def unwindCatchUnbridgedBaseSim :
    SimConv Unit Unit Nat Unit Unit Unit Nat Unit Unit :=
  { convId    := "base_jni_abi"
    grade     := .unbridged "base_jni_abi"
    abiCompat := fun _ _ => true
    relQuery  := fun _ _ _ => True
    relReturn := fun _ rb _ ra _ => ra = rb
    relUnwind := fun _ _ _ => True
    relAbort  := fun _ _ _ => True }

@[expose] def unwindCatchRawCalleeModel :
    ExecutionModel Unit Unit Unit Unit Nat Unit :=
  { profileId        := "dag_unwind_raw_callee_model"
    oracleGrade      := .unbridged "dag_unwind_raw_callee_model"
    programAdmitted  := fun _ => true
    bodyAdmitted     := fun _ _ => true
    isPartialScope   := fun _ => false
    bodyAt           := fun _ n =>
      match n with
      | 0 => some ()
      | _ => none
    uniqueIdentities := fun _ => true
    bodyIdentity     := fun _ => "throwing_upcall"
    bodyIsUnsafe     := fun _ => false
    bodyIsExternal   := fun _ => false
    bodyMatchesSig   := fun _ _ => true
    modelGaps        := []
    requiredGaps     := fun _ => []
    claimShapeGaps   := fun _ => []
    entryDom         := fun _ _ => True
    returnValid      := fun _ _ _ => True
    memValid         := fun _ => True
    execForBody      := fun p _ => p
    wellFormed       := fun _ _ => True
    produces         := fun _ _ out => out = .returned 0 () ∨ out = .unwound ()
    diverges         := fun _ _ => False
    faultsUB         := fun _ _ => False
    hasUnsafeCall    := fun _ => false
    callSafetyAt     := fun _ _ _ => True }

@[expose] def unwindCatchCallerModel :
    ExecutionModel Unit Unit Unit Unit Nat Unit :=
  { profileId        := "dag_unwind_caller_model"
    oracleGrade      := .unbridged "dag_unwind_caller_model"
    programAdmitted  := fun _ => true
    bodyAdmitted     := fun _ _ => true
    isPartialScope   := fun _ => false
    bodyAt           := fun _ n =>
      match n with
      | 0 => some ()
      | _ => none
    uniqueIdentities := fun _ => true
    bodyIdentity     := fun _ => "throwing_upcall"
    bodyIsUnsafe     := fun _ => false
    bodyIsExternal   := fun _ => true
    bodyMatchesSig   := fun _ _ => true
    modelGaps        := []
    requiredGaps     := fun _ => []
    claimShapeGaps   := fun _ => []
    entryDom         := fun _ _ => True
    returnValid      := fun _ _ _ => True
    memValid         := fun _ => True
    execForBody      := fun p _ => p
    wellFormed       := fun _ _ => True
    produces         := fun _ _ out => out = .returned 0 ()
    diverges         := fun _ _ => False
    faultsUB         := fun _ _ => False
    hasUnsafeCall    := fun _ => false
    callSafetyAt     := fun _ _ _ => True }

private theorem not_mem_singleton_of_ne {α : Type} {a b : α} (hNe : a ≠ b) :
    ¬ (a ∈ [b]) := by
  intro h
  cases h with
  | head => exact hNe rfl
  | tail _ hTail => cases hTail

private theorem not_mem_cons_of_ne {α : Type} {a b : α} {xs : List α}
    (hNe : a ≠ b) (hRest : ¬ (a ∈ xs)) : ¬ (a ∈ b :: xs) := by
  intro h
  cases h with
  | head => exact hNe rfl
  | tail _ hTail => exact hRest hTail

/-- Positive transport canary: a potentially unwinding callee
(`unwindCatchRawCalleeModel` producing `.returned 0 () ∨ .unwound ()`)
satisfying `BodySatisfiesEntry` lifts mechanically via
`bodySatisfiesEntry_modelWithUnwindCatch` to
`modelWithUnwindCatch unwindCatchRawCalleeModel "dag_unwind_adapter_model"`,
`modelWithUnwindCatch` never retains a bridged grade, and its attributed
`profileId` never collides with `MB0.profileId` even when
`adapterId = MB0.profileId`. -/
theorem canary_bodySatisfiesEntry_modelWithUnwindCatch :
    BodySatisfiesEntry
      (modelWithUnwindCatch unwindCatchRawCalleeModel
        "dag_unwind_adapter_model")
      () 0
      [.unbridgedSemantics "dag_unwind_raw_callee_model",
       .unbridgedSemantics
         (unwindCatchModelProfileId unwindCatchRawCalleeModel
           "dag_unwind_adapter_model")]
      ()
      (caughtVerifiedEntry unwindCatchCalleeEntry) ∧
    (modelWithUnwindCatch
      { unwindCatchRawCalleeModel with
        oracleGrade := .forwardSim "pass2_cert" }
      "dag_unwind_adapter_model").oracleGrade =
      .unbridged
        (unwindCatchModelProfileId unwindCatchRawCalleeModel
          "dag_unwind_adapter_model") ∧
    (modelWithUnwindCatch unwindCatchRawCalleeModel
      "dag_unwind_raw_callee_model").profileId ≠
      unwindCatchRawCalleeModel.profileId := by
  refine ⟨?_, rfl,
    modelWithUnwindCatch_profileId_ne_base unwindCatchRawCalleeModel
      "dag_unwind_raw_callee_model"⟩
  apply bodySatisfiesEntry_modelWithUnwindCatch "dag_unwind_adapter_model"
    (gaps := [.unbridgedSemantics "dag_unwind_raw_callee_model"])
    (fun _ h => by
      cases h with
      | head => exact List.Mem.head _
      | tail _ hNil => cases hNil)
  refine ⟨rfl, rfl, rfl, (fun _ h => by cases h),
          (fun _ _ _ => True.intro), ?_,
          Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
            ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩⟩
  intro _ _ _
  refine ⟨(fun _ hDiv => hDiv), ?_, ?_, ?_⟩
  · intro r m hP
    cases hP with
    | inl hRet =>
      injection hRet with hR _
      exact ⟨True.intro, hR⟩
    | inr hUnw => cases hUnw
  · intro _ hP
    cases hP with
    | inl hRet => cases hRet
    | inr _ => exact ⟨True.intro, rfl, True.intro⟩
  · intro _ hP
    cases hP with
    | inl hRet => cases hRet
    | inr hUnw => cases hUnw

/-- Positive and negative canaries for `unwindCatchEdgeGaps` and
`DagEdgeDischargedWithUnwindCatch`:
1. Wrapping an unbridged base convention (`"base_jni_abi"`) preserves BOTH
   `.unbridgedSemantics "base_jni_abi"` AND the composite adapter gap
   (`.unbridgedSemantics (unwindCatchConvId ...)`) through `composeDagGaps`;
2. `DagEdgeDischargedWithUnwindCatch` (lifted from `unwindCatchRawCalleeModel`)
   provably rejects an edge whose `simGaps` drops the unbridged base's gap and
   records only the composite adapter gap. -/
theorem canary_unwindCatch_unbridged_base_gaps_survive :
    unwindCatchEdgeGaps unwindCatchUnbridgedBaseSim "unwind_catch_v1" =
      [ .unbridgedSemantics "base_jni_abi",
        .unbridgedSemantics
          (unwindCatchConvId unwindCatchUnbridgedBaseSim "unwind_catch_v1") ] ∧
    composeDagGaps 2 twoNodeGaps
      [⟨1, "leaf_callee", 0,
        unwindCatchEdgeGaps unwindCatchUnbridgedBaseSim "unwind_catch_v1"⟩] =
      some [ .unbridgedSemantics "dag_leaf_v1",
             .unbridgedSemantics "base_jni_abi",
             .unbridgedSemantics
               (unwindCatchConvId unwindCatchUnbridgedBaseSim
                 "unwind_catch_v1") ] ∧
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCallerModel () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        ⟨1, "throwing_upcall", 0,
          [.unbridgedSemantics
            (unwindCatchConvId unwindCatchUnbridgedBaseSim
              "unwind_catch_v1")]⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  intro hEdge
  have hBaseIn :=
    hEdge.1 (.unbridgedSemantics "base_jni_abi") (List.Mem.head _)
  exact not_mem_singleton_of_ne
    (fun h => by
      injection h with hS
      exact (unwindCatchConvId_ne_of_len_ne unwindCatchUnbridgedBaseSim
        "unwind_catch_v1" "base_jni_abi" rfl rfl).symm hS)
    hBaseIn

@[expose] def unwindCatchCaller2Model :
    ExecutionModel Unit Bool Unit Unit Nat Unit :=
  { profileId        := "dag_unwind_caller2"
    oracleGrade      := .biFaultEquiv "dag_unwind_caller2_ref"
    programAdmitted  := fun _ => true
    bodyAdmitted     := fun _ _ => true
    isPartialScope   := fun _ => false
    bodyAt           := fun _ n =>
      match n with
      | 0 => some false
      | 1 => some true
      | _ => none
    uniqueIdentities := fun _ => true
    bodyIdentity     := fun b =>
      match b with
      | false => "caller_root"
      | true  => "throwing_upcall"
    bodyIsUnsafe     := fun _ => false
    bodyIsExternal   := fun b => b
    bodyMatchesSig   := fun _ _ => true
    modelGaps        := []
    requiredGaps     := fun _ => []
    claimShapeGaps   := fun _ => []
    entryDom         := fun _ _ => True
    returnValid      := fun _ _ _ => True
    memValid         := fun _ => True
    execForBody      := fun p _ => p
    wellFormed       := fun _ _ => True
    produces         := fun _ _ out => out = .returned 0 ()
    diverges         := fun _ _ => False
    faultsUB         := fun _ _ => False
    hasUnsafeCall    := fun _ => false
    callSafetyAt     := fun _ _ _ => True }

@[expose] def unwindCatchRootEntry : VerifiedEntry Unit Unit Nat Unit :=
  { identity := "caller_root"
    sig      := ()
    contract := {
      postReturn := fun _ r _ => r = 0
      effects    := { terminates := true, noUnwind := true, noAbort := true } } }

@[expose] def unwindCatchDagEdge : DagEdge :=
  { caller  := 1
    sym     := "throwing_upcall"
    callee  := 0
    simGaps :=
      unwindCatchEdgeGaps unwindCatchUnbridgedBaseSim "unwind_catch_v1" }

@[expose] def unwindCatchEndToEndGaps : List DisclosedGap :=
  [.unbridgedSemantics "dag_unwind_raw_callee_model",
   .unbridgedSemantics
     (unwindCatchModelProfileId unwindCatchRawCalleeModel
       "dag_unwind_adapter_model"),
   .unbridgedSemantics "base_jni_abi",
   .unbridgedSemantics
     (unwindCatchConvId unwindCatchUnbridgedBaseSim "unwind_catch_v1")]

/-- Positive end-to-end canary instantiating `dagLinkedTheorem_of_unwindCatch`
to build a concrete `DagLinkedTheorem 2` linking a `noUnwind = true` caller
against a potentially unwinding callee (`unwindCatchRawCalleeModel`) through
`modelWithUnwindCatch` and `DagEdgeDischargedWithUnwindCatch`, proving all
three disclosures (collision-free `unwindCatchModelProfileId`, `base_jni_abi`,
and `unwindCatchConvId`) survive into the root `effectiveGaps`. -/
theorem canary_unwindCatch_dagLinkedTheorem_end_to_end :
    DagLinkedTheorem 2
      (fun u => match u with
        | 0 =>
          { Prog    := Unit
            Body    := Unit
            Sig     := Unit
            Q       := Unit
            R       := TerminalOutcome Nat Unit
            M       := Unit
            model   :=
              modelWithUnwindCatch unwindCatchRawCalleeModel
                "dag_unwind_adapter_model"
            prog    := ()
            entries := [caughtVerifiedEntry unwindCatchCalleeEntry]
            stubs   := []
            refs    := []
            shapes  := [.forallSafety, .termination]
            gaps    :=
              [.unbridgedSemantics "dag_unwind_raw_callee_model",
               .unbridgedSemantics
                 (unwindCatchModelProfileId unwindCatchRawCalleeModel
                   "dag_unwind_adapter_model")] }
        | _ =>
          { Prog    := Unit
            Body    := Bool
            Sig     := Unit
            Q       := Unit
            R       := Nat
            M       := Unit
            model   := unwindCatchCaller2Model
            prog    := ()
            entries := [unwindCatchRootEntry]
            stubs   := [unwindCatchCallerStub]
            refs    := []
            shapes  := [.forallSafety, .termination]
            gaps    := [.assumedExternalCallee "throwing_upcall"] })
      [unwindCatchDagEdge]
      unwindCatchEndToEndGaps ∧
    .unbridgedSemantics "base_jni_abi" ∈ unwindCatchEndToEndGaps ∧
    .unbridgedSemantics
      (unwindCatchConvId unwindCatchUnbridgedBaseSim "unwind_catch_v1") ∈
      unwindCatchEndToEndGaps ∧
    .unbridgedSemantics
      (unwindCatchModelProfileId unwindCatchRawCalleeModel
        "dag_unwind_adapter_model") ∈ unwindCatchEndToEndGaps := by
  have hRes := dagLinkedTheorem_of_unwindCatch
    unwindCatchCaller2Model () [unwindCatchRootEntry] [unwindCatchCallerStub]
    [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
    unwindCatchRawCalleeModel "dag_unwind_adapter_model"
    () [unwindCatchCalleeEntry] [.forallSafety, .termination]
    [.unbridgedSemantics "dag_unwind_raw_callee_model"]
    unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
    unwindCatchCallerStub unwindCatchCalleeEntry
    unwindCatchDagEdge
    unwindCatchEndToEndGaps
    rfl rfl ?_ ?_
    (fun _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨.returned 0 (), rfl⟩)
    ?_
    (fun _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨.returned 0 (), Or.inl rfl⟩)
    ?_ rfl
  · exact ⟨hRes.1, hRes.2.1 _ (List.Mem.head _), hRes.2.2.1, hRes.2.2.2⟩
  · intro cs hM
    cases hM with
    | head => rfl
    | tail _ h2 =>
      cases h2 with
      | head => rfl
      | tail _ hNil => cases hNil
  · refine ⟨⟨ne_str_len rfl, rfl, (fun _ _ _ => rfl), rfl,
             (fun h => Bool.noConfusion h), ne_str_len rfl,
             ?_, (fun _ h => by cases h)⟩,
            ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
    · intro cs hM
      cases hM with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    · refine ⟨ne_str_len rfl, ?_, ne_str_len rfl,
              (fun _ h => by cases h), True.intro⟩
      intro t hM
      cases hM with
      | head => exact ne_str_len rfl
      | tail _ hNil => cases hNil
    · intro e hM
      cases hM with
      | tail _ hNil => cases hNil
      | head =>
        refine ⟨0, false, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                (fun _ _ _ => True.intro), ?_,
                Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
                  ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩⟩
        intro _ _ _
        refine ⟨(fun _ hDiv => hDiv), ?_, (fun _ h => by cases h),
                (fun _ h => by cases h)⟩
        intro r _ hP
        injection hP with hR _
        exact ⟨True.intro, hR⟩
    · intro s hM
      cases hM with
      | tail _ hNil => cases hNil
      | head =>
        refine ⟨1, true, rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                List.Mem.head _, ?_⟩
        intro _ _ _
        exact Or.inr (Or.inl ⟨0, (), True.intro, Or.inl rfl⟩)
    · intro defId body hGet
      cases defId with
      | zero =>
        injection hGet with hEq
        subst hEq
        exact List.Mem.head _
      | succ m =>
        cases m with
        | zero =>
          injection hGet with hEq
          subst hEq
          exact List.Mem.tail _ (List.Mem.head _)
        | succ _ => cases hGet
  · refine ⟨⟨ne_str_len rfl, rfl, (fun _ _ _ => rfl), rfl,
             (fun h => Bool.noConfusion h), ⟨rfl, List.Mem.head _⟩,
             ?_, (fun _ h => by cases h)⟩,
            ?_, ⟨ne_str_len rfl, (fun _ h => by cases h), True.intro⟩,
            ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    · intro cs hM
      cases hM with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro _ _
      exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
    · intro e hM
      cases hM with
      | tail _ hNil => cases hNil
      | head =>
        refine ⟨0, (), rfl, rfl, rfl, rfl, (fun _ h => by cases h),
                (fun _ _ _ => True.intro), ?_,
                Or.inl ⟨rfl, Or.inl ⟨(), True.intro,
                  ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩⟩⟩
        intro _ _ _
        refine ⟨(fun _ hDiv => hDiv), ?_, ?_, ?_⟩
        · intro r _ hP
          cases hP with
          | inl hRet => injection hRet with hR _; exact ⟨True.intro, hR⟩
          | inr hUnw => cases hUnw
        · intro _ hP
          cases hP with
          | inl hRet => cases hRet
          | inr _ => exact ⟨True.intro, rfl, True.intro⟩
        · intro _ hP
          cases hP with
          | inl hRet => cases hRet
          | inr hUnw => cases hUnw
    · intro defId _ hGet
      cases defId with
      | zero => exact List.Mem.head _
      | succ _ => cases hGet
  · refine ⟨(fun _ h => h),
            ⟨ne_str_len rfl, ne_str_len rfl, ne_str_len rfl,
             (fun hS => by
               have hLen :=
                 congrArg (fun s : String => s.toByteArray.data.toList.length) hS
               unfold unwindCatchModelProfileId at hLen
               rw [AssuranceConservation.boundaryProfileId_byteLen] at hLen
               cases hLen),
             unwindCatchConvId_ne_of_len_ne unwindCatchUnbridgedBaseSim
               "unwind_catch_v1" "dag_unwind_raw_callee_model" rfl rfl,
             ⟨rfl, List.Mem.head _⟩,
             (fun _ => rfl), ?_, ne_str_len rfl, (fun _ => rfl), ?_, ?_,
             ⟨rfl, List.Mem.head _⟩⟩,
            rfl, ?_, rfl, ?_,
            unwindCatchConvId_ne_empty unwindCatchUnbridgedBaseSim
              "unwind_catch_v1",
            unwindCatchConvId_ne_of_len_ne unwindCatchUnbridgedBaseSim
              "unwind_catch_v1" "dag_unwind_caller2" rfl rfl,
            unwindCatchConvId_ne_of_len_ne unwindCatchUnbridgedBaseSim
              "unwind_catch_v1"
              (unwindCatchModelProfileId unwindCatchRawCalleeModel
                "dag_unwind_adapter_model")
              (AssuranceConservation.boundaryProfileId_byteLen _ _) rfl,
            ⟨rfl, List.Mem.head _⟩, ?_, (fun _ => rfl),
            (fun h => by cases h), (fun _ _ h => by cases h),
            List.Mem.head _, List.Mem.head _, ?_, rfl, rfl, ?_,
            (fun _ h => by cases h), ?_⟩
    · intro cs hMcs
      cases hMcs with
      | head => rfl
      | tail _ h2 =>
        cases h2 with
        | head => rfl
        | tail _ hNil => cases hNil
    · intro cs hMcs
      cases hMcs with
      | head => rfl
      | tail _ h2 =>
        cases h2 with
        | head => rfl
        | tail _ hNil => cases hNil
    · intro cs hMcs
      cases hMcs with
      | head => rfl
      | tail _ h2 =>
        cases h2 with
        | head => rfl
        | tail _ hNil => cases hNil
    · intro g hSim
      cases hSim with
      | head => exact List.Mem.tail _ (List.Mem.head _)
      | tail _ hNil => cases hNil
    · intro hEx
      cases hEx with
      | tail _ h2 =>
        cases h2 with
        | tail _ hNil => cases hNil
    · intro cs hMcs
      cases hMcs with
      | head => exact ⟨List.Mem.head _, rfl, rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head =>
          exact ⟨List.Mem.tail _ (List.Mem.head _), rfl, rfl,
            fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · exact modelWithUnwindCatch_preserves_modelTotal "dag_unwind_adapter_model"
        (fun _ _ _ _ _ _ _ _ _ _ => Or.inl ⟨.returned 0 (), Or.inl rfl⟩)
    · intro hIn
      cases hIn with
      | tail _ h2 =>
        cases h2 with
        | tail _ hNil => cases hNil
    · refine ⟨1, true, 0, (), rfl, rfl, rfl, rfl,
              ⟨rfl, rfl, rfl, (fun _ h => by cases h), List.Mem.head _,
                fun _ _ _ => Or.inr (Or.inl ⟨0, (), True.intro, Or.inl rfl⟩)⟩,
              Or.inl (Or.inl ⟨(), True.intro,
                ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩),
              canary_bodySatisfiesEntry_modelWithUnwindCatch.1, ?_⟩
      refine stubDischarged_withUnwindCatch
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        false false
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        unwindCatchCallerStub unwindCatchCalleeEntry
        rfl rfl (fun _ => rfl) (fun _ => rfl) ?_
      intro _ _ _
      refine ⟨⟨(), (), True.intro⟩, ?_⟩
      intro _ _ _
      refine ⟨True.intro, ⟨(fun h => Bool.noConfusion h), True.intro⟩,
              ?_, ?_, (fun h => by cases h)⟩
      · intro rb _ _ hPost
        refine ⟨⟨rb, (), rfl⟩, ?_⟩
        intro ra _ hRel
        exact ⟨True.intro, fun _ => Or.inl (Eq.trans hRel hPost)⟩
      · intro _ _ _ _
        refine ⟨⟨1, (), rfl⟩, ?_⟩
        intro ra _ hRel
        exact ⟨True.intro, fun _ => Or.inr hRel⟩

@[expose] def unwindCatchCrossLangRawGaps : List DisclosedGap :=
  [.unbridgedSemantics "dag_unwind_raw_callee_model",
   .unbridgedSemantics
     (unwindCatchModelProfileId unwindCatchRawCalleeModel
       "dag_unwind_adapter_model"),
   .unbridgedSemantics
     (unwindCatchConvId unwindCatchUnbridgedBaseSim "unwind_catch_v1")]

@[expose] def unwindCatchCrossLangGaps : List DisclosedGap :=
  unwindCatchCrossLangRawGaps ++ [.unbridgedSemantics "base_jni_abi"]

/-- Positive and negative canaries for `CrossLangLinkedWithUnwindCatch`
(non-DAG):
1. Constructively inhabits `CrossLangLinkedWithUnwindCatch` on
   `unwindCatchCrossLangGaps` (preserving both the composite adapter gap and
   `base.disclosedGaps = [.unbridgedSemantics "base_jni_abi"]` as separate
   structured entries without injecting `base.disclosedGaps` into `gapsA` or
   `gapsB`);
2. On the exact same satisfiable caller/callee/base arguments, replacing
   `unwindCatchCrossLangGaps` with `unwindCatchCrossLangRawGaps` (the
   underlying `CrossLangLinkedTheorem` ledger without `base.disclosedGaps`) is
   provably rejected. -/
theorem canary_crossLangLinkedWithUnwindCatch_positive :
    CrossLangLinkedWithUnwindCatch
      unwindCatchCaller2Model () [unwindCatchRootEntry]
      [unwindCatchCallerStub] []
      [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
      unwindCatchRawCalleeModel "dag_unwind_adapter_model"
      () [unwindCatchCalleeEntry] [] []
      [.forallSafety, .termination]
      [.unbridgedSemantics "dag_unwind_raw_callee_model",
       .unbridgedSemantics
         (unwindCatchModelProfileId unwindCatchRawCalleeModel
           "dag_unwind_adapter_model")]
      unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
      unwindCatchCallerStub unwindCatchCalleeEntry
      unwindCatchCrossLangGaps ∧
    ¬ CrossLangLinkedWithUnwindCatch
      unwindCatchCaller2Model () [unwindCatchRootEntry]
      [unwindCatchCallerStub] []
      [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
      unwindCatchRawCalleeModel "dag_unwind_adapter_model"
      () [unwindCatchCalleeEntry] [] []
      [.forallSafety, .termination]
      [.unbridgedSemantics "dag_unwind_raw_callee_model",
       .unbridgedSemantics
         (unwindCatchModelProfileId unwindCatchRawCalleeModel
           "dag_unwind_adapter_model")]
      unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
      unwindCatchCallerStub unwindCatchCalleeEntry
      unwindCatchCrossLangRawGaps := by
  have hDag := canary_unwindCatch_dagLinkedTheorem_end_to_end.1
  have hEnvA := (hDag.2.1 1 (Nat.lt_succ_self 1)).1
  have hEnvB := (hDag.2.1 0 (Nat.zero_lt_succ 1)).1
  refine ⟨⟨⟨ne_str_len rfl, ne_str_len rfl, ne_str_len rfl,
            (fun hS => by
              have hLen :=
                congrArg (fun s : String => s.toByteArray.data.toList.length) hS
              unfold unwindCatchModelProfileId at hLen
              rw [AssuranceConservation.boundaryProfileId_byteLen] at hLen
              cases hLen),
            unwindCatchConvId_ne_of_len_ne unwindCatchUnbridgedBaseSim
              "unwind_catch_v1" "dag_unwind_raw_callee_model" rfl rfl,
            ⟨rfl, List.Mem.head _⟩,
            (fun _ => rfl), ?_, ne_str_len rfl, (fun _ => rfl), ?_, ?_,
            ⟨rfl, List.Mem.head _⟩⟩,
           ⟨unwindCatchCrossLangRawGaps, ?_, rfl⟩⟩, ?_⟩
  · intro cs hMcs
    cases hMcs with
    | head => rfl
    | tail _ h2 =>
      cases h2 with
      | head => rfl
      | tail _ hNil => cases hNil
  · intro cs hMcs
    cases hMcs with
    | head => rfl
    | tail _ h2 =>
      cases h2 with
      | head => rfl
      | tail _ hNil => cases hNil
  · intro cs hMcs
    cases hMcs with
    | head => rfl
    | tail _ h2 =>
      cases h2 with
      | head => rfl
      | tail _ hNil => cases hNil
  · refine ⟨hEnvA, hEnvB, rfl, ?_,
            unwindCatchConvId_ne_empty unwindCatchUnbridgedBaseSim
              "unwind_catch_v1",
            unwindCatchConvId_ne_of_len_ne unwindCatchUnbridgedBaseSim
              "unwind_catch_v1" "dag_unwind_caller2" rfl rfl,
            unwindCatchConvId_ne_of_len_ne unwindCatchUnbridgedBaseSim
              "unwind_catch_v1"
              (unwindCatchModelProfileId unwindCatchRawCalleeModel
                "dag_unwind_adapter_model")
              (AssuranceConservation.boundaryProfileId_byteLen _ _) rfl,
            ⟨rfl, List.Mem.head _⟩, ?_, (fun _ => rfl), ?_,
            (fun h => by cases h), (fun _ _ h => by cases h),
            List.Mem.head _, List.Mem.head _, (fun h => by cases h), ?_, ?_,
            rfl⟩
    · intro hEx
      cases hEx with
      | tail _ h2 =>
        cases h2 with
        | tail _ hNil => cases hNil
    · intro cs hMcs
      cases hMcs with
      | head => rfl
      | tail _ h2 =>
        cases h2 with
        | head => rfl
        | tail _ hNil => cases hNil
    · intro cs hMcs
      cases hMcs with
      | head => exact ⟨rfl, fun _ h => by cases h⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨rfl, fun _ h => by cases h⟩
        | tail _ hNil => cases hNil
    · intro hIn
      cases hIn with
      | tail _ h2 =>
        cases h2 with
        | tail _ hNil => cases hNil
    · refine ⟨1, true, 0, (), rfl, rfl,
              ⟨rfl, rfl, rfl, (fun _ h => by cases h), List.Mem.head _,
                fun _ _ _ => Or.inr (Or.inl ⟨0, (), True.intro, Or.inl rfl⟩)⟩,
              Or.inl (Or.inl ⟨(), True.intro,
                ⟨(fun h => Bool.noConfusion h), True.intro⟩⟩),
              canary_bodySatisfiesEntry_modelWithUnwindCatch.1, ?_⟩
      refine stubDischarged_withUnwindCatch
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        false false
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        (fun _ => True) (fun _ _ => True) (fun _ => True)
        unwindCatchCallerStub unwindCatchCalleeEntry
        rfl rfl (fun _ => rfl) (fun _ => rfl) ?_
      intro _ _ _
      refine ⟨⟨(), (), True.intro⟩, ?_⟩
      intro _ _ _
      refine ⟨True.intro, ⟨(fun h => Bool.noConfusion h), True.intro⟩,
              ?_, ?_, (fun h => by cases h)⟩
      · intro rb _ _ hPost
        refine ⟨⟨rb, (), rfl⟩, ?_⟩
        intro ra _ hRel
        exact ⟨True.intro, fun _ => Or.inl (Eq.trans hRel hPost)⟩
      · intro _ _ _ _
        refine ⟨⟨1, (), rfl⟩, ?_⟩
        intro ra _ hRel
        exact ⟨True.intro, fun _ => Or.inr hRel⟩
  · refine crossLangLinkedWithUnwindCatch_rejects_missing_base_gap
      (List.Mem.head _) ?_
    refine not_mem_cons_of_ne
      (fun h => by injection h with hS; exact ne_str_len rfl hS) ?_
    refine not_mem_cons_of_ne (fun h => by
      injection h with hS
      have hLen :=
        congrArg (fun s : String => s.toByteArray.data.toList.length) hS
      unfold unwindCatchModelProfileId at hLen
      rw [AssuranceConservation.boundaryProfileId_byteLen] at hLen
      cases hLen) ?_
    exact not_mem_singleton_of_ne (fun h => by
      injection h with hS
      exact (unwindCatchConvId_ne_of_len_ne unwindCatchUnbridgedBaseSim
        "unwind_catch_v1" "base_jni_abi" rfl rfl).symm hS)

@[expose] def unwindCatchForwardSimCalleeModel :
    ExecutionModel Unit Unit Unit Unit Nat Unit :=
  { unwindCatchRawCalleeModel with oracleGrade := .forwardSim "pass2_callee" }

/-- Negative canaries: both `DagEdgeDischargedWithUnwindCatch` (DAG) and
`CrossLangLinkedWithUnwindCatch` (non-DAG, using the exact matching
`CrossLangLinkedTheorem` ledgers so only the grade-licensing guard fails)
reject a terminating caller stub (`terminates = true`) over EITHER a
`.forwardSim` base convention (`unwindCatchForwardSimBase`) OR a `.forwardSim`
original callee model (`unwindCatchForwardSimCalleeModel`), preventing either
`.forwardSim -> .unbridged` downgrade from newly licensing `.termination`. -/
theorem canary_unwindCatch_forwardSim_terminating_rejected :
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        unwindCatchForwardSimBase "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        ⟨1, "throwing_upcall", 0,
          unwindCatchEdgeGaps unwindCatchForwardSimBase "unwind_catch_v1"⟩ ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        unwindCatchForwardSimBase "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId unwindCatchForwardSimBase "unwind_catch_v1")] ∧
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchForwardSimCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchForwardSimCalleeModel
             "dag_unwind_adapter_model")]
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        unwindCatchDagEdge ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchForwardSimCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchForwardSimCalleeModel
             "dag_unwind_adapter_model")]
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchForwardSimCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId unwindCatchUnbridgedBaseSim "unwind_catch_v1"),
         .unbridgedSemantics "base_jni_abi"] :=
  ⟨dagEdgeDischargedWithUnwindCatch_rejects_forwardSim_termination rfl rfl,
   crossLangLinkedWithUnwindCatch_rejects_forwardSim_termination rfl rfl,
   dagEdgeDischargedWithUnwindCatch_rejects_forwardSim_callee_termination
     rfl rfl,
   crossLangLinkedWithUnwindCatch_rejects_forwardSim_callee_termination
     rfl rfl⟩

@[expose] def unwindCatchNonTermCallerStub : AssumedStub Unit Unit Nat Unit :=
  { unwindCatchCallerStub with
    contract := {
      unwindCatchCallerStub.contract with
      effects := { terminates := false, noUnwind := true, noAbort := true } } }

/-- Negative canaries: even when caller `shapesA = [.forallSafety]` and the
caller stub has `terminates = false`, both `DagEdgeDischargedWithUnwindCatch`
and `CrossLangLinkedWithUnwindCatch` reject a `.forwardSim` original callee
model `MB0` whose callee envelope claims `.termination ∈ shapesB`. -/
theorem canary_unwindCatch_forwardSim_callee_shapesB_rejected :
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchNonTermCallerStub] []
        [.forallSafety] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchForwardSimCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchForwardSimCalleeModel
             "dag_unwind_adapter_model")]
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchNonTermCallerStub unwindCatchCalleeEntry
        unwindCatchDagEdge ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchNonTermCallerStub] []
        [.forallSafety] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchForwardSimCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchForwardSimCalleeModel
             "dag_unwind_adapter_model")]
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchNonTermCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchForwardSimCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId unwindCatchUnbridgedBaseSim "unwind_catch_v1"),
         .unbridgedSemantics "base_jni_abi"] :=
  ⟨dagEdgeDischargedWithUnwindCatch_rejects_forwardSim_callee_shapesB rfl
     (List.Mem.tail _ (List.Mem.head _)),
   crossLangLinkedWithUnwindCatch_rejects_forwardSim_callee_shapesB rfl
     (List.Mem.tail _ (List.Mem.head _))⟩

/-- Negative canaries covering all three grade-disclosure and identity triggers
across BOTH `DagEdgeDischargedWithUnwindCatch` and
`CrossLangLinkedWithUnwindCatch`:
1. Bridged base convention with an empty oracle ID (`grade := .biFaultEquiv ""`
   on a terminating stub, and `grade := .forwardSim ""` on a non-terminating
   stub);
2. Unbridged base convention whose grade profile ID collides with
   `MB0.profileId` or is empty (`grade := .unbridged MB0.profileId`,
   `grade := .unbridged ""`, `convId := MB0.profileId` with
   `grade := .unbridged MB0.profileId`, or `convId := ""` with
   `grade := .unbridged ""`);
3. Original callee model `MB0` with empty `profileId := ""` and
   `oracleGrade := .unbridged ""` even when `.unbridgedSemantics "" ∈ gapsB`. -/
theorem canary_unwindCatch_grade_disclosure_and_empty_ids_rejected :
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchBaseSim with grade := .biFaultEquiv "" }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        ⟨1, "throwing_upcall", 0,
          unwindCatchEdgeGaps
            { unwindCatchBaseSim with grade := .biFaultEquiv "" }
            "unwind_catch_v1"⟩ ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchBaseSim with grade := .biFaultEquiv "" }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId
             { unwindCatchBaseSim with grade := .biFaultEquiv "" }
             "unwind_catch_v1")] ∧
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchNonTermCallerStub] []
        [.forallSafety] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchBaseSim with grade := .forwardSim "" }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchNonTermCallerStub unwindCatchCalleeEntry
        ⟨1, "throwing_upcall", 0,
          unwindCatchEdgeGaps
            { unwindCatchBaseSim with grade := .forwardSim "" }
            "unwind_catch_v1"⟩ ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchNonTermCallerStub] []
        [.forallSafety] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchBaseSim with grade := .forwardSim "" }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchNonTermCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId
             { unwindCatchBaseSim with grade := .forwardSim "" }
             "unwind_catch_v1")] ∧
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchUnbridgedBaseSim with
          grade := .unbridged unwindCatchRawCalleeModel.profileId }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        ⟨1, "throwing_upcall", 0,
          unwindCatchEdgeGaps
            { unwindCatchUnbridgedBaseSim with
              grade := .unbridged unwindCatchRawCalleeModel.profileId }
            "unwind_catch_v1"⟩ ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchUnbridgedBaseSim with
          grade := .unbridged unwindCatchRawCalleeModel.profileId }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId
             { unwindCatchUnbridgedBaseSim with
               grade := .unbridged unwindCatchRawCalleeModel.profileId }
             "unwind_catch_v1"),
         .unbridgedSemantics unwindCatchRawCalleeModel.profileId] ∧
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchUnbridgedBaseSim with grade := .unbridged "" }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        ⟨1, "throwing_upcall", 0,
          unwindCatchEdgeGaps
            { unwindCatchUnbridgedBaseSim with grade := .unbridged "" }
            "unwind_catch_v1"⟩ ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchUnbridgedBaseSim with grade := .unbridged "" }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId
             { unwindCatchUnbridgedBaseSim with grade := .unbridged "" }
             "unwind_catch_v1"),
         .unbridgedSemantics ""] ∧
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchUnbridgedBaseSim with
          convId := unwindCatchRawCalleeModel.profileId
          grade  := .unbridged unwindCatchRawCalleeModel.profileId }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        ⟨1, "throwing_upcall", 0,
          unwindCatchEdgeGaps
            { unwindCatchUnbridgedBaseSim with
              convId := unwindCatchRawCalleeModel.profileId
              grade  := .unbridged unwindCatchRawCalleeModel.profileId }
            "unwind_catch_v1"⟩ ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchUnbridgedBaseSim with
          convId := unwindCatchRawCalleeModel.profileId
          grade  := .unbridged unwindCatchRawCalleeModel.profileId }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId
             { unwindCatchUnbridgedBaseSim with
               convId := unwindCatchRawCalleeModel.profileId
               grade  := .unbridged unwindCatchRawCalleeModel.profileId }
             "unwind_catch_v1"),
         .unbridgedSemantics unwindCatchRawCalleeModel.profileId] ∧
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchUnbridgedBaseSim with convId := "", grade := .unbridged "" }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        ⟨1, "throwing_upcall", 0,
          unwindCatchEdgeGaps
            { unwindCatchUnbridgedBaseSim with
              convId := "", grade := .unbridged "" }
            "unwind_catch_v1"⟩ ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        unwindCatchRawCalleeModel "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model")]
        { unwindCatchUnbridgedBaseSim with convId := "", grade := .unbridged "" }
        "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics "dag_unwind_raw_callee_model",
         .unbridgedSemantics
           (unwindCatchModelProfileId unwindCatchRawCalleeModel
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId
             { unwindCatchUnbridgedBaseSim with
               convId := "", grade := .unbridged "" }
             "unwind_catch_v1"),
         .unbridgedSemantics ""] ∧
    ¬ DagEdgeDischargedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        { unwindCatchRawCalleeModel with
          profileId := "", oracleGrade := .unbridged "" }
        "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "",
         .unbridgedSemantics
           (unwindCatchModelProfileId
             { unwindCatchRawCalleeModel with
               profileId := "", oracleGrade := .unbridged "" }
             "dag_unwind_adapter_model")]
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        unwindCatchDagEdge ∧
    ¬ CrossLangLinkedWithUnwindCatch
        unwindCatchCaller2Model () [unwindCatchRootEntry]
        [unwindCatchCallerStub] []
        [.forallSafety, .termination] [.assumedExternalCallee "throwing_upcall"]
        { unwindCatchRawCalleeModel with
          profileId := "", oracleGrade := .unbridged "" }
        "dag_unwind_adapter_model"
        () [unwindCatchCalleeEntry] [] []
        [.forallSafety, .termination]
        [.unbridgedSemantics "",
         .unbridgedSemantics
           (unwindCatchModelProfileId
             { unwindCatchRawCalleeModel with
               profileId := "", oracleGrade := .unbridged "" }
             "dag_unwind_adapter_model")]
        unwindCatchUnbridgedBaseSim "unwind_catch_v1" (fun _ _ ra _ => ra = 1)
        unwindCatchCallerStub unwindCatchCalleeEntry
        [.unbridgedSemantics "",
         .unbridgedSemantics
           (unwindCatchModelProfileId
             { unwindCatchRawCalleeModel with
               profileId := "", oracleGrade := .unbridged "" }
             "dag_unwind_adapter_model"),
         .unbridgedSemantics
           (unwindCatchConvId unwindCatchUnbridgedBaseSim "unwind_catch_v1"),
         .unbridgedSemantics "base_jni_abi"] :=
  ⟨dagEdgeDischargedWithUnwindCatch_rejects_empty_base_biFaultEquiv rfl,
   crossLangLinkedWithUnwindCatch_rejects_empty_base_biFaultEquiv rfl,
   dagEdgeDischargedWithUnwindCatch_rejects_empty_base_forwardSim rfl,
   crossLangLinkedWithUnwindCatch_rejects_empty_base_forwardSim rfl,
   dagEdgeDischargedWithUnwindCatch_rejects_base_unbridged_mismatch rfl
     (ne_str_len rfl),
   crossLangLinkedWithUnwindCatch_rejects_base_unbridged_mismatch rfl
     (ne_str_len rfl),
   dagEdgeDischargedWithUnwindCatch_rejects_base_unbridged_mismatch rfl
     (ne_str_len rfl),
   crossLangLinkedWithUnwindCatch_rejects_base_unbridged_mismatch rfl
     (ne_str_len rfl),
   dagEdgeDischargedWithUnwindCatch_rejects_base_convId_eq_callee rfl,
   crossLangLinkedWithUnwindCatch_rejects_base_convId_eq_callee rfl,
   dagEdgeDischargedWithUnwindCatch_rejects_empty_base_convId rfl,
   crossLangLinkedWithUnwindCatch_rejects_empty_base_convId rfl,
   dagEdgeDischargedWithUnwindCatch_rejects_empty_callee_profileId rfl,
   crossLangLinkedWithUnwindCatch_rejects_empty_callee_profileId rfl⟩

end Anneal.Framework.LinkDagCanaries

end
