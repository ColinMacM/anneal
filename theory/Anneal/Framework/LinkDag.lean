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
public import Anneal.Framework.ExtensibleLink

public section

/-!
# Fail-Closed, Deduplicated Multi-Hop DAG Gap Composition and Linking
(`Anneal.Framework.LinkDag`)

Zero-TCB Pass-1 multi-hop DAG linking theory extending
`Trusted.Framework.Link`, `Anneal.Framework.Link`, and
`Anneal.Framework.ExtensibleLink`:

1. **Exhaustive 12-constructor `DisclosedGap` equality and deduplication
   (`disclosedGapEq`, `dedupGaps`, `NoDupGaps`):** Compares all 11
   `DisclosedGap` constructors (including both nullary constructors
   `.selectedUnitScope` and `.rawLegacySpec`) via exhaustive tag/payload
   projections (`0` `_sparseCasesOn`), deduplicating diamond-DAG shared-callee
   gaps in first-seen order while preserving exact set membership
   (`mem_dedupGaps_iff`), duplicate-freedom (`dedupGaps_nodup`), and
   `ExtensibleLink.hasBoundaryAssumption` invariance
   (`hasBoundaryAssumption_dedupGaps`).
2. **Fail-closed `Option`-returning `composeDagGaps` with per-edge
   `SimConv.disclosedGaps` propagation:** Computes bottom-up effective gaps
   over a topologically ordered, root-reachable call graph
   (`callee < caller < k`) using structural `@Nat.rec` and `Option` table
   lookup (`0` `._unsafe_rec`):
   - Returns `none` fail-closed whenever `k = 0` (`composeDagGaps_zero`), any
     edge violates `callee < caller ∧ caller < k`
     (`composeDagGaps_none_of_invalid_edge`, blocking back-edges, self-loops,
     and out-of-range callers), or any node is unreachable from root `k - 1`
     (`composeDagGaps_none_of_unreachable`, preventing silent drop of orphan
     node gaps);
   - Transitively erases discharged middle-node `.assumedExternalCallee` gaps
     via `eraseAllStubGaps` while preserving every reachable node's undischarged
     gaps and every reachable edge's `simGaps` at arbitrary depth
     (`composeDagGaps_preserves_reachable_undischarged`,
     `composeDagGaps_preserves_reachable_simGaps`) and deduplicating at every
     node (`composeDagGaps_nodup`);
   - Bridges directly to `ExtensibleLink` (`composeExtensibleDagGaps` and
     `composeExtensibleDagLedger`), upgrading forward-indexed
     (`callerIdx < calleeIdx < n`) multi-hop DAGs with fail-closed `Option`
     back-edge and unreachability rejection, 12-constructor deduplication,
     caller-supplied per-edge gap annotation propagation, and
     `dagEdgeSimPlugins` tracking proving non-empty `ExtSimConv` edges never
     classify as `.coreVerified`
     (`composeExtensibleDagLedger_never_coreVerified_of_edge`). Unlike
     `DagEdgeDischarged` / `DagLinkedTheorem` (which formally enforce
     `sim.disclosedGaps ⊆ edge.simGaps` against a backing `SimConv`),
     `composeExtensibleDagGaps` propagates its `List DisclosedGap` edge
     annotations without checking them against an `ExtSimConv`.
3. **Concrete node-bound multi-hop linking judgment (`DagNodeEnvelope`,
   `DagEdgeDischarged`, `DagLinkedTheorem`):** Binds every node `u < k`
   directly to its `EnvelopeTheorem` and `ModelTotal` anti-vacuity proof, and
   every edge `e ∈ es` to an existential `DagEdgeDischarged` over the exact
   same caller and callee `DagNodeEnvelope` records alongside `composeDagGaps`,
   proving acyclicity and fail-closed rejection of empty, invalid, and
   unreachable graphs.

Every recursive helper uses `List.foldr`, `List.foldl`, or `@Nat.rec` (`0`
`._unsafe_rec`), exhaustive constructor matching (`0` `_sparseCasesOn`), and
`axioms ⊆ [propext]`.
-/

namespace Anneal.Framework.LinkDag

open Trusted.Framework Anneal.InitLemmas Anneal.Framework.Link
open Anneal.Framework.ExtensibleLink

/-! ## 1. Exhaustive 12-Constructor `DisclosedGap` Equality and Deduplication -/

/-- Exhaustive 12-arm constructor tag projection for `DisclosedGap` (`0`
`_sparseCasesOn`). -/
@[expose] def disclosedGapTag : DisclosedGap → Nat
  | .unbridgedSemantics _          => 0
  | .callerRawPtrAliasing _        => 1
  | .callerNestedRefAliasing _     => 11
  | .callerMemoryThreadIsolation _ => 2
  | .configuredReferenceScope _    => 3
  | .assumedExternalCallee _       => 4
  | .waivedInhabitation _          => 5
  | .selectedUnitScope             => 6
  | .rawLegacySpec                 => 7
  | .unverifiedDownstream _        => 8
  | .targetProfileScope _          => 9
  | .panicRuntimeAbstraction _     => 10

/-- Exhaustive 12-arm payload projection for `DisclosedGap` (`""` for nullary
constructors; `0` `_sparseCasesOn`). -/
@[expose] def disclosedGapPayload : DisclosedGap → String
  | .unbridgedSemantics p          => p
  | .callerRawPtrAliasing p        => p
  | .callerNestedRefAliasing p     => p
  | .callerMemoryThreadIsolation p => p
  | .configuredReferenceScope o    => o
  | .assumedExternalCallee id      => id
  | .waivedInhabitation id         => id
  | .selectedUnitScope             => ""
  | .rawLegacySpec                 => ""
  | .unverifiedDownstream s        => s
  | .targetProfileScope s          => s
  | .panicRuntimeAbstraction p     => p

/-- Exact 12-constructor boolean equality on `DisclosedGap` (handles all 10
payload-carrying and 2 nullary constructors with `0` `_sparseCasesOn`). -/
@[expose] def disclosedGapEq (g1 g2 : DisclosedGap) : Bool :=
  Nat.beq (disclosedGapTag g1) (disclosedGapTag g2) &&
  (disclosedGapPayload g1 == disclosedGapPayload g2)

/-- `disclosedGapEq` is reflexive for all 12 constructors. -/
theorem disclosedGapEq_refl (g : DisclosedGap) :
    disclosedGapEq g g = true := by
  dsimp only [disclosedGapEq]
  rw [nat_beq_refl, string_beq_self]
  rfl

/-- `disclosedGapEq` reflects propositional equality `g1 = g2` across all 12
constructors of `DisclosedGap`. -/
theorem disclosedGapEq_eq_true_iff (g1 g2 : DisclosedGap) :
    disclosedGapEq g1 g2 = true ↔ g1 = g2 := by
  constructor
  · intro hEq
    dsimp only [disclosedGapEq] at hEq
    have hTag := bool_and_left hEq
    have hPay : disclosedGapPayload g1 = disclosedGapPayload g2 :=
      eq_of_beq (bool_and_right hEq)
    cases g1 <;> cases g2 <;>
      first
      | exact Bool.noConfusion hTag
      | rfl
      | exact congrArg _ hPay
  · intro hEq
    subst hEq
    exact disclosedGapEq_refl g1

/-- Boolean membership in a `List DisclosedGap` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] def gapMemB (g : DisclosedGap) (gs : List DisclosedGap) : Bool :=
  List.foldr (fun h acc => disclosedGapEq h g || acc) false gs

/-- `gapMemB` reflects list membership `g ∈ gs`. -/
theorem gapMemB_eq_true_iff (g : DisclosedGap) :
    ∀ (gs : List DisclosedGap), gapMemB g gs = true ↔ g ∈ gs
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | hd :: tl => by
    change (disclosedGapEq hd g || gapMemB g tl) = true ↔ g ∈ hd :: tl
    constructor
    · intro hOr
      cases (bool_or_eq_true_iff _ _).1 hOr with
      | inl hEq =>
        have hG : hd = g := (disclosedGapEq_eq_true_iff hd g).1 hEq
        subst hG
        exact List.Mem.head _
      | inr hTl =>
        exact List.Mem.tail _ ((gapMemB_eq_true_iff g tl).1 hTl)
    · intro hMem
      cases hMem with
      | head _ =>
        rw [disclosedGapEq_refl g]
        rfl
      | tail _ hTl =>
        rw [(gapMemB_eq_true_iff g tl).2 hTl]
        cases disclosedGapEq hd g <;> rfl

/-- Accumulate distinct gaps in reverse first-seen order (`List.foldl`, `0`
`._unsafe_rec`). -/
@[expose] def dedupGapsRev (seen : List DisclosedGap)
    (gs : List DisclosedGap) : List DisclosedGap :=
  gs.foldl
    (fun acc g =>
      match gapMemB g acc with
      | true => acc
      | false => g :: acc)
    seen

/-- First-seen-order deduplication of `List DisclosedGap` using 12-constructor
`disclosedGapEq`. -/
@[expose] def dedupGaps (gs : List DisclosedGap) : List DisclosedGap :=
  (dedupGapsRev [] gs).reverse

/-- Pairwise distinctness predicate for `List DisclosedGap`. -/
inductive NoDupGaps : List DisclosedGap → Prop where
  | nil : NoDupGaps []
  | cons {g : DisclosedGap} {gs : List DisclosedGap} :
      ¬ (g ∈ gs) → NoDupGaps gs → NoDupGaps (g :: gs)

private theorem mem_append_left' {α : Type} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 → x ∈ l1 ++ l2
  | [], _, h => by cases h
  | _ :: _, _, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ hTl => exact List.Mem.tail _ (mem_append_left' hTl)

private theorem mem_append_right' {α : Type} {x : α} :
    ∀ (l1 : List α) {l2 : List α}, x ∈ l2 → x ∈ l1 ++ l2
  | [], _, h => h
  | _ :: tl, _, h => List.Mem.tail _ (mem_append_right' tl h)

private theorem mem_of_mem_append' {α : Type} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
    cases h with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ hTl =>
      cases mem_of_mem_append' hTl with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

private theorem mem_reverse_iff {α : Type} (x : α) :
    ∀ (xs : List α), x ∈ xs.reverse ↔ x ∈ xs
  | [] => ⟨id, id⟩
  | hd :: tl => by
    rw [List.reverse_cons]
    constructor
    · intro hMem
      cases mem_of_mem_append' hMem with
      | inl hTl => exact List.Mem.tail _ ((mem_reverse_iff x tl).1 hTl)
      | inr hHd =>
        cases hHd with
        | head _ => exact List.Mem.head _
        | tail _ hNil => cases hNil
    · intro hMem
      cases hMem with
      | head _ => exact mem_append_right' tl.reverse (List.Mem.head _)
      | tail _ hTl => exact mem_append_left' ((mem_reverse_iff x tl).2 hTl)

private theorem mem_dedupGapsRev_iff (x : DisclosedGap) :
    ∀ (gs seen : List DisclosedGap),
      x ∈ dedupGapsRev seen gs ↔ x ∈ seen ∨ x ∈ gs
  | [], seen =>
    ⟨Or.inl, fun h => by
      cases h with
      | inl hS => exact hS
      | inr hNil => cases hNil⟩
  | g :: rest, seen => by
    change x ∈ dedupGapsRev
      (match gapMemB g seen with | true => seen | false => g :: seen) rest ↔
      x ∈ seen ∨ x ∈ g :: rest
    cases hIn : gapMemB g seen with
    | true =>
      dsimp only
      have hGSeen : g ∈ seen := (gapMemB_eq_true_iff g seen).1 hIn
      rw [mem_dedupGapsRev_iff x rest seen]
      constructor
      · intro h
        cases h with
        | inl hS => exact Or.inl hS
        | inr hR => exact Or.inr (List.Mem.tail _ hR)
      · intro h
        cases h with
        | inl hS => exact Or.inl hS
        | inr hGR =>
          cases hGR with
          | head _ => exact Or.inl hGSeen
          | tail _ hR => exact Or.inr hR
    | false =>
      dsimp only
      rw [mem_dedupGapsRev_iff x rest (g :: seen)]
      constructor
      · intro h
        cases h with
        | inl hGS =>
          cases hGS with
          | head _ => exact Or.inr (List.Mem.head _)
          | tail _ hS => exact Or.inl hS
        | inr hR => exact Or.inr (List.Mem.tail _ hR)
      · intro h
        cases h with
        | inl hS => exact Or.inl (List.Mem.tail _ hS)
        | inr hGR =>
          cases hGR with
          | head _ => exact Or.inl (List.Mem.head _)
          | tail _ hR => exact Or.inr hR

/-- `dedupGaps` preserves exact gap membership: no gap is ever dropped or
fabricated. -/
theorem mem_dedupGaps_iff (x : DisclosedGap) (gs : List DisclosedGap) :
    x ∈ dedupGaps gs ↔ x ∈ gs := by
  dsimp only [dedupGaps]
  rw [mem_reverse_iff, mem_dedupGapsRev_iff]
  constructor
  · intro h
    cases h with
    | inl hNil => cases hNil
    | inr hG => exact hG
  · exact Or.inr

private theorem noDupGaps_append_singleton {x : DisclosedGap} :
    ∀ {xs : List DisclosedGap},
      NoDupGaps xs → ¬ (x ∈ xs) → NoDupGaps (xs ++ [x])
  | [], _, _ => NoDupGaps.cons (fun h => by cases h) NoDupGaps.nil
  | hd :: tl, NoDupGaps.cons hNotInTl hNdTl, hNotIn => by
    refine NoDupGaps.cons ?_
      (noDupGaps_append_singleton hNdTl (fun h => hNotIn (List.Mem.tail _ h)))
    intro hMem
    cases mem_of_mem_append' hMem with
    | inl hInTl => exact hNotInTl hInTl
    | inr hInX =>
      cases hInX with
      | head _ => exact hNotIn (List.Mem.head _)
      | tail _ hNil => cases hNil

private theorem noDupGaps_reverse :
    ∀ {xs : List DisclosedGap}, NoDupGaps xs → NoDupGaps xs.reverse
  | [], _ => NoDupGaps.nil
  | hd :: tl, NoDupGaps.cons hNotIn hNdTl => by
    rw [List.reverse_cons]
    exact noDupGaps_append_singleton (noDupGaps_reverse hNdTl)
      (fun h => hNotIn ((mem_reverse_iff hd tl).1 h))

private theorem noDupGaps_dedupGapsRev :
    ∀ (gs seen : List DisclosedGap),
      NoDupGaps seen → NoDupGaps (dedupGapsRev seen gs)
  | [], _, hNd => hNd
  | g :: rest, seen, hNd => by
    change NoDupGaps (dedupGapsRev
      (match gapMemB g seen with | true => seen | false => g :: seen) rest)
    cases hIn : gapMemB g seen with
    | true =>
      dsimp only
      exact noDupGaps_dedupGapsRev rest seen hNd
    | false =>
      dsimp only
      have hNotIn : ¬ (g ∈ seen) := by
        intro hMem
        have hT := (gapMemB_eq_true_iff g seen).2 hMem
        rw [hIn] at hT
        cases hT
      exact noDupGaps_dedupGapsRev rest (g :: seen) (NoDupGaps.cons hNotIn hNd)

/-- `dedupGaps gs` contains no duplicate `DisclosedGap` entries. -/
theorem dedupGaps_nodup (gs : List DisclosedGap) :
    NoDupGaps (dedupGaps gs) :=
  noDupGaps_reverse (noDupGaps_dedupGapsRev gs [] NoDupGaps.nil)

private theorem exists_mem_of_hasBoundaryAssumption :
    ∀ {gs : List DisclosedGap},
      hasBoundaryAssumption gs = true →
      ∃ g, g ∈ gs ∧ isBoundaryAssumption g = true
  | [], h => by cases h
  | hd :: tl, h => by
    change (isBoundaryAssumption hd || hasBoundaryAssumption tl) = true at h
    cases (bool_or_eq_true_iff _ _).1 h with
    | inl hHd => exact ⟨hd, List.Mem.head _, hHd⟩
    | inr hTl =>
      have ⟨g, hMem, hB⟩ := exists_mem_of_hasBoundaryAssumption hTl
      exact ⟨g, List.Mem.tail _ hMem, hB⟩

/-- Deduplication preserves `ExtensibleLink.hasBoundaryAssumption` exactly,
so `classifyExtVerdict` is invariant under `dedupGaps`. -/
theorem hasBoundaryAssumption_dedupGaps (gs : List DisclosedGap) :
    hasBoundaryAssumption (dedupGaps gs) = hasBoundaryAssumption gs := by
  cases hD : hasBoundaryAssumption (dedupGaps gs) with
  | true =>
    have ⟨g, hMemD, hB⟩ := exists_mem_of_hasBoundaryAssumption hD
    have hMem := (mem_dedupGaps_iff g gs).1 hMemD
    exact (hasBoundaryAssumption_of_mem hMem hB).symm
  | false =>
    cases hG : hasBoundaryAssumption gs with
    | false => rfl
    | true =>
      have ⟨g, hMem, hB⟩ := exists_mem_of_hasBoundaryAssumption hG
      have hMemD := (mem_dedupGaps_iff g gs).2 hMem
      have hTrue := hasBoundaryAssumption_of_mem hMemD hB
      rw [hD] at hTrue
      cases hTrue

/-! ## 2. Fail-Closed `Option`-Returning Multi-Hop `composeDagGaps` -/

/-- Erase `.assumedExternalCallee s` for every `s ∈ syms` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] noncomputable def eraseAllStubGaps (syms : List String)
    (gs : List DisclosedGap) : List DisclosedGap :=
  List.foldr (fun s acc => eraseDischargedStubGap s acc) gs syms

private theorem mem_of_mem_eraseDischargedStubGap {sym : String}
    {g : DisclosedGap} :
    ∀ {gs : List DisclosedGap},
      g ∈ eraseDischargedStubGap sym gs → g ∈ gs
  | [], h => by cases h
  | hd :: tl, h => by
    cases hd with
    | assumedExternalCallee id =>
      unfold eraseDischargedStubGap at h
      cases hEq : (id == sym) with
      | true =>
        rw [hEq] at h
        exact List.Mem.tail _ (mem_of_mem_eraseDischargedStubGap h)
      | false =>
        rw [hEq] at h
        cases h with
        | head _ => exact List.Mem.head _
        | tail _ hTl =>
          exact List.Mem.tail _ (mem_of_mem_eraseDischargedStubGap hTl)
    | unbridgedSemantics _
    | callerRawPtrAliasing _
    | callerNestedRefAliasing _
    | callerMemoryThreadIsolation _
    | configuredReferenceScope _
    | waivedInhabitation _
    | selectedUnitScope
    | rawLegacySpec
    | unverifiedDownstream _
    | targetProfileScope _
    | panicRuntimeAbstraction _ =>
      unfold eraseDischargedStubGap at h
      cases h with
      | head _ => exact List.Mem.head _
      | tail _ hTl =>
        exact List.Mem.tail _ (mem_of_mem_eraseDischargedStubGap hTl)

/-- If `sym ∈ syms`, then `.assumedExternalCallee sym` is eliminated by
`eraseAllStubGaps syms gs`. -/
theorem eraseAllStubGaps_not_mem {sym : String} :
    ∀ {syms : List String} (gs : List DisclosedGap),
      sym ∈ syms →
      ¬ (DisclosedGap.assumedExternalCallee sym ∈ eraseAllStubGaps syms gs)
  | [], _, hMem => by cases hMem
  | s :: rest, gs, hMem => by
    change ¬ (DisclosedGap.assumedExternalCallee sym ∈
      eraseDischargedStubGap s (eraseAllStubGaps rest gs))
    cases hMem with
    | head _ =>
      exact eraseDischargedStubGap_not_mem sym (eraseAllStubGaps rest gs)
    | tail _ hTl =>
      intro hIn
      exact eraseAllStubGaps_not_mem gs hTl
        (mem_of_mem_eraseDischargedStubGap hIn)

/-- Every gap in `gs` that is not `.assumedExternalCallee s` for any `s ∈ syms`
survives `eraseAllStubGaps syms gs`. -/
theorem eraseAllStubGaps_preserves_other {g : DisclosedGap} :
    ∀ {syms : List String} {gs : List DisclosedGap},
      g ∈ gs →
      (∀ s, s ∈ syms → g ≠ .assumedExternalCallee s) →
      g ∈ eraseAllStubGaps syms gs
  | [], _, hIn, _ => hIn
  | s :: rest, gs, hIn, hNe => by
    change g ∈ eraseDischargedStubGap s (eraseAllStubGaps rest gs)
    exact eraseDischargedStubGap_preserves_other s (eraseAllStubGaps rest gs) g
      (eraseAllStubGaps_preserves_other hIn
        (fun s' hM => hNe s' (List.Mem.tail _ hM)))
      (hNe s (List.Mem.head _))

/-- Directed call-graph edge in a topologically ordered verification DAG
(`callee < caller < k`), carrying the discharged symbol `sym` and per-edge
simulation-convention gaps `simGaps` (`SimConv.disclosedGaps`). -/
structure DagEdge where
  caller  : Nat
  sym     : String
  callee  : Nat
  simGaps : List DisclosedGap

/-- Filter edges originating at caller index `u` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] def outEdges (es : List DagEdge) (u : Nat) : List DagEdge :=
  List.foldr
    (fun e acc =>
      match Nat.beq e.caller u with
      | true => e :: acc
      | false => acc)
    [] es

/-- Extract the discharged symbol list from `es` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] def edgeSyms (es : List DagEdge) : List String :=
  List.foldr (fun e acc => e.sym :: acc) [] es

/-- Strict topological validity of a single `DagEdge` in a `k`-node graph:
`e.callee < e.caller ∧ e.caller < k`. -/
@[expose] def dagEdgeValid (k : Nat) (e : DagEdge) : Bool :=
  Nat.blt e.callee e.caller && Nat.blt e.caller k

/-- Strict topological validity of every edge in `es` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] def dagEdgesValid (k : Nat) (es : List DagEdge) : Bool :=
  List.foldr (fun e acc => dagEdgeValid k e && acc) true es

/-- Total `Option` table lookup via `List.foldr` (`0` `._unsafe_rec`); a
missing index returns `none`, never `[]`. -/
@[expose] def lookupEffOpt (t : List (List DisclosedGap)) (v : Nat) :
    Option (List DisclosedGap) :=
  List.foldr
    (fun x ih n =>
      match n with
      | 0 => some x
      | k + 1 => ih k)
    (fun _ => none)
    t v

/-- Collect `(calleeEff ++ e.simGaps)` across outgoing edges `es` using
fail-closed `Option` table lookup (`List.foldr`, `0` `._unsafe_rec`, `0`
`_sparseCasesOn`). -/
@[expose] def concatEdgesEff (t : List (List DisclosedGap))
    (es : List DagEdge) : Option (List DisclosedGap) :=
  List.foldr
    (fun e acc =>
      match lookupEffOpt t e.callee with
      | none => none
      | some g =>
        match acc with
        | none => none
        | some r => some (g ++ e.simGaps ++ r))
    (some []) es

/-- Compute the deduplicated effective gaps for node `u` given the bottom-up
table `t` of effective gaps for indices `0 .. u - 1`. -/
@[expose] noncomputable def effStep (gaps : Nat → List DisclosedGap)
    (es : List DagEdge) (t : List (List DisclosedGap)) (u : Nat) :
    Option (List DisclosedGap) :=
  let outs := outEdges es u
  match concatEdgesEff t outs with
  | none => none
  | some downstream =>
    some (dedupGaps (eraseAllStubGaps (edgeSyms outs) (gaps u) ++ downstream))

/-- Build the bottom-up effective-gap table for nodes `0 .. n - 1` using
structural `@Nat.rec` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def effTable (gaps : Nat → List DisclosedGap)
    (es : List DagEdge) (n : Nat) : Option (List (List DisclosedGap)) :=
  @Nat.rec (fun _ => Option (List (List DisclosedGap)))
    (some [])
    (fun u ih =>
      match ih with
      | none => none
      | some t =>
        match effStep gaps es t u with
        | none => none
        | some g => some (t ++ [g]))
    n

/-- Look up node `u` in a memoized reachability table (`List.foldr`, `0`
`._unsafe_rec`), returning `false` if absent. -/
@[expose] def lookupReachBool (tbl : List (Nat × Bool)) (u : Nat) : Bool :=
  List.foldr
    (fun pair acc =>
      match Nat.beq pair.1 u with
      | true => pair.2
      | false => acc)
    false tbl

/-- Build a memoized top-down reachability table from bottom-up root `k'` down
to `0` (`u = k' - d` for `d = 0 .. k'`) using `@Nat.rec` (`0` `._unsafe_rec`).
For any valid topological graph (`e.callee < e.caller ≤ k'`), every caller
`e.caller` of `u` has already been populated before step `d`. -/
@[expose] def dagReachTable (k' : Nat) (es : List DagEdge) :
    Nat → List (Nat × Bool) :=
  @Nat.rec (fun _ => List (Nat × Bool))
    [(k', true)]
    (fun d tbl =>
      let u := k' - (d + 1)
      let rU :=
        List.foldr
          (fun e acc =>
            (Nat.beq e.callee u && lookupReachBool tbl e.caller) || acc)
          false es
      (u, rU) :: tbl)

/-- Return `true` iff every node in `0..k'` is reachable from bottom-up root
`k'` in `dagReachTable k' es k'` (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def allReachableFromDagRoot (k' : Nat) (es : List DagEdge) : Bool :=
  List.foldr (fun pair acc => pair.2 && acc) true (dagReachTable k' es k')

/-- Fail-closed, 12-constructor-deduplicated multi-hop DAG gap composition:
returns `none` whenever `k = 0`, any edge violates `callee < caller < k`
(back-edge, self-loop, or out-of-range caller), or any node in `0..k-1` is
unreachable from root `k - 1`, and otherwise returns `some (eff (k - 1))` with
middle-node discharged `.assumedExternalCallee` gaps transitively erased,
per-edge `simGaps` propagated, and shared-callee gaps deduplicated at every
node. -/
@[expose] noncomputable def composeDagGaps (k : Nat)
    (gaps : Nat → List DisclosedGap) (es : List DagEdge) :
    Option (List DisclosedGap) :=
  match k with
  | 0 => none
  | k' + 1 =>
    match dagEdgesValid (k' + 1) es with
    | false => none
    | true =>
      match allReachableFromDagRoot k' es with
      | false => none
      | true =>
        match effTable gaps es (k' + 1) with
        | none => none
        | some t => lookupEffOpt t k'

/-! ## 3. Core Soundness, Fail-Closed, and Acyclicity Theorems -/

/-- `composeDagGaps` fails closed (`none`) on an empty graph (`k = 0`). -/
theorem composeDagGaps_zero (gaps : Nat → List DisclosedGap)
    (es : List DagEdge) :
    composeDagGaps 0 gaps es = none :=
  rfl

theorem dagEdgeValid_of_mem {k : Nat} :
    ∀ {es : List DagEdge} {e : DagEdge},
      dagEdgesValid k es = true → e ∈ es → dagEdgeValid k e = true
  | [], _, _, hMem => by cases hMem
  | _ :: _, _, hAll, hMem => by
    cases hMem with
    | head _ => exact bool_and_left hAll
    | tail _ hTl => exact dagEdgeValid_of_mem (bool_and_right hAll) hTl

theorem dagEdge_bounds_of_valid {k : Nat} {e : DagEdge}
    (hVal : dagEdgeValid k e = true) :
    e.callee < e.caller ∧ e.caller < k :=
  ⟨(nat_blt_iff _ _).1 (bool_and_left hVal),
   (nat_blt_iff _ _).1 (bool_and_right hVal)⟩

/-- Any edge failing `e.callee < e.caller ∧ e.caller < k` (including back-edges
`e.caller ≤ e.callee`, self-loops `e.callee = e.caller`, or out-of-range
callers `k ≤ e.caller`) forces `composeDagGaps k gaps es = none`. -/
theorem composeDagGaps_none_of_invalid_edge {k : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge} {e : DagEdge}
    (hMem : e ∈ es) (hInv : dagEdgeValid k e = false) :
    composeDagGaps k gaps es = none := by
  cases k with
  | zero => rfl
  | succ k' =>
    dsimp only [composeDagGaps]
    cases hAll : dagEdgesValid (k' + 1) es with
    | false => rfl
    | true =>
      have hTrue := dagEdgeValid_of_mem hAll hMem
      rw [hInv] at hTrue
      cases hTrue

/-- Any unreachable node (`allReachableFromDagRoot k' es = false`) forces
`composeDagGaps (k' + 1) gaps es = none`, preventing silent drop of orphan node
gaps. -/
theorem composeDagGaps_none_of_unreachable {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    (hUnreach : allReachableFromDagRoot k' es = false) :
    composeDagGaps (k' + 1) gaps es = none := by
  dsimp only [composeDagGaps]
  cases dagEdgesValid (k' + 1) es with
  | false => rfl
  | true =>
    dsimp only
    rw [hUnreach]

/-- Strict topological ordering `callee < caller` rules out any 2-hop mutual
stub-discharge cycle (`u -> v -> u`). -/
theorem no_two_cycle_of_dagEdgesValid {k : Nat} {es : List DagEdge}
    {e1 e2 : DagEdge}
    (hValid : dagEdgesValid k es = true)
    (hMem1 : e1 ∈ es) (hMem2 : e2 ∈ es)
    (h12 : e1.callee = e2.caller) (h21 : e2.callee = e1.caller) :
    False := by
  have h1 := (dagEdge_bounds_of_valid (dagEdgeValid_of_mem hValid hMem1)).1
  have h2 := (dagEdge_bounds_of_valid (dagEdgeValid_of_mem hValid hMem2)).1
  rw [h12] at h1
  rw [h21] at h2
  exact Nat.lt_irrefl e1.caller (Nat.lt_trans h2 h1)

/-- Strict topological ordering `callee < caller` rules out any 3-hop circular
stub-discharge chain (`u -> v -> w -> u`). -/
theorem no_three_cycle_of_dagEdgesValid {k : Nat} {es : List DagEdge}
    {e1 e2 e3 : DagEdge}
    (hValid : dagEdgesValid k es = true)
    (hMem1 : e1 ∈ es) (hMem2 : e2 ∈ es) (hMem3 : e3 ∈ es)
    (h12 : e1.callee = e2.caller)
    (h23 : e2.callee = e3.caller)
    (h31 : e3.callee = e1.caller) :
    False := by
  have h1 := (dagEdge_bounds_of_valid (dagEdgeValid_of_mem hValid hMem1)).1
  have h2 := (dagEdge_bounds_of_valid (dagEdgeValid_of_mem hValid hMem2)).1
  have h3 := (dagEdge_bounds_of_valid (dagEdgeValid_of_mem hValid hMem3)).1
  rw [h12] at h1
  rw [h23] at h2
  rw [h31] at h3
  exact Nat.lt_irrefl e1.caller (Nat.lt_trans (Nat.lt_trans h3 h2) h1)

private theorem lookupEffOpt_isSome_of_lt :
    ∀ {t : List (List DisclosedGap)} {v : Nat},
      v < t.length → ∃ g, lookupEffOpt t v = some g
  | [], _, hLt => by cases hLt
  | hd :: _, 0, _ => ⟨hd, rfl⟩
  | _ :: tl, k + 1, hLt => by
    change ∃ g, lookupEffOpt tl k = some g
    exact lookupEffOpt_isSome_of_lt
      (Nat.lt_of_succ_lt_succ (n := k) (m := tl.length) hLt)

private theorem lookupEffOpt_append_last :
    ∀ (t : List (List DisclosedGap)) (g : List DisclosedGap),
      lookupEffOpt (t ++ [g]) t.length = some g
  | [], _ => rfl
  | _ :: tl, g => lookupEffOpt_append_last tl g

private theorem lookupEffOpt_append_left :
    ∀ {t : List (List DisclosedGap)} {v : Nat} (extra : List (List DisclosedGap)),
      v < t.length →
      lookupEffOpt (t ++ extra) v = lookupEffOpt t v
  | [], _, _, hLt => by cases hLt
  | _ :: _, 0, _, _ => rfl
  | _ :: tl, k + 1, extra, hLt => by
    change lookupEffOpt (tl ++ extra) k = lookupEffOpt tl k
    exact lookupEffOpt_append_left extra
      (Nat.lt_of_succ_lt_succ (n := k) (m := tl.length) hLt)

private theorem mem_outEdges_iff (u : Nat) (e : DagEdge) :
    ∀ (es : List DagEdge), e ∈ outEdges es u ↔ e ∈ es ∧ e.caller = u
  | [] =>
    ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  | hd :: tl => by
    change e ∈ (match Nat.beq hd.caller u with
      | true => hd :: outEdges tl u
      | false => outEdges tl u) ↔ e ∈ hd :: tl ∧ e.caller = u
    cases hEq : Nat.beq hd.caller u with
    | true =>
      dsimp only
      have hCall : hd.caller = u := (nat_beq_iff _ _).1 hEq
      constructor
      · intro hMem
        cases hMem with
        | head _ => exact ⟨List.Mem.head _, hCall⟩
        | tail _ hTl =>
          have ⟨hM, hC⟩ := (mem_outEdges_iff u e tl).1 hTl
          exact ⟨List.Mem.tail _ hM, hC⟩
      · intro hBoth
        cases hBoth.1 with
        | head _ => exact List.Mem.head _
        | tail _ hTl =>
          exact List.Mem.tail _ ((mem_outEdges_iff u e tl).2 ⟨hTl, hBoth.2⟩)
    | false =>
      dsimp only
      constructor
      · intro hMem
        have ⟨hM, hC⟩ := (mem_outEdges_iff u e tl).1 hMem
        exact ⟨List.Mem.tail _ hM, hC⟩
      · intro hBoth
        cases hBoth.1 with
        | head _ =>
          rw [hBoth.2, nat_beq_refl] at hEq
          cases hEq
        | tail _ hTl =>
          exact (mem_outEdges_iff u e tl).2 ⟨hTl, hBoth.2⟩

private theorem concatEdgesEff_isSome_of_bounds {t : List (List DisclosedGap)} :
    ∀ {outs : List DagEdge},
      (∀ e, e ∈ outs → e.callee < t.length) →
      ∃ c, concatEdgesEff t outs = some c
  | [], _ => ⟨[], rfl⟩
  | e :: rest, hB => by
    have ⟨g, hG⟩ := lookupEffOpt_isSome_of_lt (hB e (List.Mem.head _))
    have ⟨r, hR⟩ := concatEdgesEff_isSome_of_bounds
      (fun e' hM => hB e' (List.Mem.tail _ hM))
    change ∃ c, (match lookupEffOpt t e.callee with
      | none => none
      | some g =>
        match concatEdgesEff t rest with
        | none => none
        | some r => some (g ++ e.simGaps ++ r)) = some c
    rw [hG]; dsimp only
    rw [hR]
    exact ⟨g ++ e.simGaps ++ r, rfl⟩

private theorem effTable_succ (gaps : Nat → List DisclosedGap)
    (es : List DagEdge) (u : Nat) :
    effTable gaps es (u + 1) =
      match effTable gaps es u with
      | none => none
      | some t =>
        match effStep gaps es t u with
        | none => none
        | some g => some (t ++ [g]) :=
  rfl

private theorem effTable_isSome_of_valid {k : Nat}
    (gaps : Nat → List DisclosedGap) {es : List DagEdge}
    (hValid : dagEdgesValid k es = true) :
    ∀ (n : Nat), n ≤ k →
      ∃ t, effTable gaps es n = some t ∧ t.length = n
  | 0, _ => ⟨[], rfl, rfl⟩
  | u + 1, hLe => by
    have ⟨t, hTab, hLen⟩ :=
      effTable_isSome_of_valid gaps hValid u (Nat.le_of_succ_le hLe)
    have hOutsLt : ∀ e, e ∈ outEdges es u → e.callee < t.length := by
      intro e hIn
      have ⟨hMemE, hCall⟩ := (mem_outEdges_iff u e es).1 hIn
      have hLt := (dagEdge_bounds_of_valid (dagEdgeValid_of_mem hValid hMemE)).1
      rw [hCall] at hLt
      rw [hLen]
      exact hLt
    have ⟨c, hC⟩ := concatEdgesEff_isSome_of_bounds hOutsLt
    rw [effTable_succ, hTab]
    dsimp only [effStep]
    rw [hC]
    refine ⟨t ++ [dedupGaps
        (eraseAllStubGaps (edgeSyms (outEdges es u)) (gaps u) ++ c)], rfl, ?_⟩
    rw [List.length_append, hLen]
    rfl

/-- Completeness for valid, root-reachable topological graphs: whenever
`k > 0`, `dagEdgesValid k es = true`, and
`allReachableFromDagRoot k' es = true`, `composeDagGaps k gaps es` succeeds
(`some eff`). -/
theorem composeDagGaps_isSome_of_valid {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    (hValid : dagEdgesValid (k' + 1) es = true)
    (hReach : allReachableFromDagRoot k' es = true) :
    ∃ eff, composeDagGaps (k' + 1) gaps es = some eff := by
  have ⟨t, hTab, hLen⟩ :=
    effTable_isSome_of_valid gaps hValid (k' + 1) (Nat.le_refl (k' + 1))
  have hLt : k' < t.length := by
    rw [hLen]
    exact Nat.lt_succ_self k'
  have ⟨eff, hLook⟩ := lookupEffOpt_isSome_of_lt hLt
  dsimp only [composeDagGaps]
  rw [hValid]; dsimp only
  rw [hReach]; dsimp only
  rw [hTab]; dsimp only
  rw [hLook]
  exact ⟨eff, rfl⟩

private theorem effTable_all_nodup {gaps : Nat → List DisclosedGap}
    {es : List DagEdge} :
    ∀ {n : Nat} {t : List (List DisclosedGap)},
      effTable gaps es n = some t →
      ∀ {v : Nat} {g : List DisclosedGap},
        lookupEffOpt t v = some g → NoDupGaps g
  | 0, t, hTab, v, g, hLook => by
    dsimp only [effTable] at hTab
    injection hTab with hEq
    rw [← hEq] at hLook
    cases hLook
  | u + 1, t, hTab, v, g, hLook => by
    rw [effTable_succ] at hTab
    cases hPrev : effTable gaps es u with
    | none =>
      rw [hPrev] at hTab
      cases hTab
    | some tPrev =>
      rw [hPrev] at hTab
      dsimp only at hTab
      cases hStep : effStep gaps es tPrev u with
      | none =>
        rw [hStep] at hTab
        cases hTab
      | some gNew =>
        rw [hStep] at hTab
        dsimp only at hTab
        injection hTab with hEq
        rw [← hEq] at hLook
        cases Nat.lt_or_ge v tPrev.length with
        | inl hLt =>
          rw [lookupEffOpt_append_left [gNew] hLt] at hLook
          exact effTable_all_nodup hPrev hLook
        | inr hGe =>
          cases Nat.eq_or_lt_of_le hGe with
          | inl hAt =>
            rw [← hAt, lookupEffOpt_append_last] at hLook
            injection hLook with hG
            rw [← hG]
            dsimp only [effStep] at hStep
            cases hC : concatEdgesEff tPrev (outEdges es u) with
            | none =>
              rw [hC] at hStep
              cases hStep
            | some c =>
              rw [hC] at hStep
              dsimp only at hStep
              injection hStep with hS
              rw [← hS]
              exact dedupGaps_nodup _
          | inr hGt =>
            have hNone :
                ∀ (xs : List (List DisclosedGap)) (idx : Nat),
                  xs.length ≤ idx → lookupEffOpt xs idx = none := by
              intro xs
              induction xs with
              | nil => intro _ _; rfl
              | cons _ tl ih =>
                intro idx hLe
                cases idx with
                | zero => cases hLe
                | succ m => exact ih m (Nat.le_of_succ_le_succ hLe)
            have hLenNew : (tPrev ++ [gNew]).length ≤ v := by
              rw [List.length_append]
              exact hGt
            rw [hNone (tPrev ++ [gNew]) v hLenNew] at hLook
            cases hLook

/-- Every `composeDagGaps` result is duplicate-free (`NoDupGaps`). -/
theorem composeDagGaps_nodup {k : Nat} {gaps : Nat → List DisclosedGap}
    {es : List DagEdge} {eff : List DisclosedGap}
    (hComp : composeDagGaps k gaps es = some eff) :
    NoDupGaps eff := by
  cases k with
  | zero => cases hComp
  | succ k' =>
    dsimp only [composeDagGaps] at hComp
    cases hVal : dagEdgesValid (k' + 1) es with
    | false =>
      rw [hVal] at hComp
      cases hComp
    | true =>
      rw [hVal] at hComp
      dsimp only at hComp
      cases hReach : allReachableFromDagRoot k' es with
      | false =>
        rw [hReach] at hComp
        cases hComp
      | true =>
        rw [hReach] at hComp
        dsimp only at hComp
        cases hTab : effTable gaps es (k' + 1) with
        | none =>
          rw [hTab] at hComp
          cases hComp
        | some t =>
          rw [hTab] at hComp
          dsimp only at hComp
          exact effTable_all_nodup hTab hComp

private theorem effTable_length_eq {gaps : Nat → List DisclosedGap}
    {es : List DagEdge} :
    ∀ {n : Nat} {t : List (List DisclosedGap)},
      effTable gaps es n = some t → t.length = n
  | 0, t, hTab => by
    dsimp only [effTable] at hTab
    injection hTab with hEq
    rw [← hEq]
    rfl
  | u + 1, t, hTab => by
    rw [effTable_succ] at hTab
    cases hPrev : effTable gaps es u with
    | none =>
      rw [hPrev] at hTab
      cases hTab
    | some tPrev =>
      rw [hPrev] at hTab
      dsimp only at hTab
      cases hStep : effStep gaps es tPrev u with
      | none =>
        rw [hStep] at hTab
        cases hTab
      | some gNew =>
        rw [hStep] at hTab
        dsimp only at hTab
        injection hTab with hEq
        rw [← hEq, List.length_append, effTable_length_eq hPrev]
        rfl

private theorem composeDagGaps_root_decomp {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff) :
    ∃ tPrev c,
      dagEdgesValid (k' + 1) es = true ∧
      effTable gaps es k' = some tPrev ∧
      concatEdgesEff tPrev (outEdges es k') = some c ∧
      eff = dedupGaps
        (eraseAllStubGaps (edgeSyms (outEdges es k')) (gaps k') ++ c) := by
  dsimp only [composeDagGaps] at hComp
  have hVal : dagEdgesValid (k' + 1) es = true := by
    cases h : dagEdgesValid (k' + 1) es with
    | true => rfl
    | false =>
      rw [h] at hComp
      cases hComp
  rw [hVal] at hComp
  dsimp only at hComp
  have hReach : allReachableFromDagRoot k' es = true := by
    cases h : allReachableFromDagRoot k' es with
    | true => rfl
    | false =>
      rw [h] at hComp
      cases hComp
  rw [hReach] at hComp
  dsimp only at hComp
  rw [effTable_succ] at hComp
  have hPrevEx : ∃ tPrev, effTable gaps es k' = some tPrev := by
    cases h : effTable gaps es k' with
    | some tPrev => exact ⟨tPrev, rfl⟩
    | none =>
      rw [h] at hComp
      cases hComp
  have ⟨tPrev, hPrev⟩ := hPrevEx
  rw [hPrev] at hComp
  dsimp only [effStep] at hComp
  have hCEx : ∃ c, concatEdgesEff tPrev (outEdges es k') = some c := by
    cases h : concatEdgesEff tPrev (outEdges es k') with
    | some c => exact ⟨c, rfl⟩
    | none =>
      rw [h] at hComp
      cases hComp
  have ⟨c, hC⟩ := hCEx
  rw [hC] at hComp
  dsimp only at hComp
  have hLen : tPrev.length = k' := effTable_length_eq hPrev
  have hAt :
      lookupEffOpt
        (tPrev ++ [dedupGaps
          (eraseAllStubGaps (edgeSyms (outEdges es k')) (gaps k') ++ c)])
        k' =
      some (dedupGaps
        (eraseAllStubGaps (edgeSyms (outEdges es k')) (gaps k') ++ c)) := by
    rw [← hLen]
    exact lookupEffOpt_append_last tPrev _
  rw [hAt] at hComp
  injection hComp with hEq
  exact ⟨tPrev, c, hVal, hPrev, hC, hEq.symm⟩

private theorem mem_concatEdgesEff_of_mem {t : List (List DisclosedGap)} :
    ∀ {outs : List DagEdge} {c : List DisclosedGap} {e : DagEdge},
      concatEdgesEff t outs = some c →
      e ∈ outs →
      ∃ gCallee,
        lookupEffOpt t e.callee = some gCallee ∧
        (∀ x, x ∈ gCallee → x ∈ c) ∧
        (∀ x, x ∈ e.simGaps → x ∈ c)
  | [], _, _, _, hMem => by cases hMem
  | hd :: tl, c, e, hC, hMem => by
    change (match lookupEffOpt t hd.callee with
      | none => none
      | some g =>
        match concatEdgesEff t tl with
        | none => none
        | some r => some (g ++ hd.simGaps ++ r)) = some c at hC
    cases hLook : lookupEffOpt t hd.callee with
    | none =>
      rw [hLook] at hC
      cases hC
    | some gHd =>
      rw [hLook] at hC
      dsimp only at hC
      cases hRest : concatEdgesEff t tl with
      | none =>
        rw [hRest] at hC
        cases hC
      | some r =>
        rw [hRest] at hC
        dsimp only at hC
        injection hC with hEq
        rw [← hEq]
        cases hMem with
        | head _ =>
          refine ⟨gHd, hLook, ?_, ?_⟩
          · intro x hX
            exact mem_append_left' (mem_append_left' hX)
          · intro x hX
            exact mem_append_left' (mem_append_right' gHd hX)
        | tail _ hTl =>
          have ⟨gCal, hLookC, hSubCal, hSubSim⟩ :=
            mem_concatEdgesEff_of_mem hRest hTl
          exact ⟨gCal, hLookC,
            fun x hX => mem_append_right' (gHd ++ hd.simGaps) (hSubCal x hX),
            fun x hX => mem_append_right' (gHd ++ hd.simGaps) (hSubSim x hX)⟩

/-- Every per-edge `simGaps` entry on an outgoing root edge is preserved in the
composed effective gap list (`composeDagGaps`). -/
theorem composeDagGaps_preserves_root_simGaps {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap} {e : DagEdge} {g : DisclosedGap}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff)
    (hMemE : e ∈ es) (hCaller : e.caller = k') (hSim : g ∈ e.simGaps) :
    g ∈ eff := by
  have ⟨tPrev, c, _, _, hC, hEq⟩ := composeDagGaps_root_decomp hComp
  have hInOuts : e ∈ outEdges es k' := (mem_outEdges_iff k' e es).2 ⟨hMemE, hCaller⟩
  have ⟨_, _, _, hSubSim⟩ := mem_concatEdgesEff_of_mem hC hInOuts
  rw [hEq]
  exact (mem_dedupGaps_iff g _).2 (mem_append_right' _ (hSubSim g hSim))

/-- Every effective gap of a direct callee of the root node is preserved in the
composed effective gap list (`composeDagGaps`). -/
theorem composeDagGaps_preserves_callee_eff {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap} {e : DagEdge} {g : DisclosedGap}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff)
    (hMemE : e ∈ es) (hCaller : e.caller = k') :
    ∃ tPrev gCallee,
      effTable gaps es k' = some tPrev ∧
      lookupEffOpt tPrev e.callee = some gCallee ∧
      (g ∈ gCallee → g ∈ eff) := by
  have ⟨tPrev, c, _, hPrev, hC, hEq⟩ := composeDagGaps_root_decomp hComp
  have hInOuts : e ∈ outEdges es k' := (mem_outEdges_iff k' e es).2 ⟨hMemE, hCaller⟩
  have ⟨gCallee, hLook, hSubCal, _⟩ := mem_concatEdgesEff_of_mem hC hInOuts
  refine ⟨tPrev, gCallee, hPrev, hLook, fun hInCal => ?_⟩
  rw [hEq]
  exact (mem_dedupGaps_iff g _).2 (mem_append_right' _ (hSubCal g hInCal))

private theorem mem_edgeSyms_iff (s : String) :
    ∀ (es : List DagEdge), s ∈ edgeSyms es ↔ ∃ e, e ∈ es ∧ e.sym = s
  | [] =>
    ⟨(fun h => by cases h),
     (fun h => by cases h with | intro _ hB => cases hB.1)⟩
  | hd :: tl => by
    change s ∈ hd.sym :: edgeSyms tl ↔ ∃ e, e ∈ hd :: tl ∧ e.sym = s
    constructor
    · intro hMem
      cases hMem with
      | head _ => exact ⟨hd, List.Mem.head _, rfl⟩
      | tail _ hTl =>
        have ⟨e, hE, hS⟩ := (mem_edgeSyms_iff s tl).1 hTl
        exact ⟨e, List.Mem.tail _ hE, hS⟩
    · intro hEx
      cases hEx with
      | intro e hBoth =>
        cases hBoth.1 with
        | head _ =>
          rw [hBoth.2]
          exact List.Mem.head _
        | tail _ hTl =>
          exact List.Mem.tail _ ((mem_edgeSyms_iff s tl).2 ⟨e, hTl, hBoth.2⟩)

/-- Every root-node gap not discharged by an outgoing root edge survives
`composeDagGaps`. -/
theorem composeDagGaps_preserves_root_undischarged {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap} {g : DisclosedGap}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff)
    (hInRoot : g ∈ gaps k')
    (hUndis : ∀ e, e ∈ es → e.caller = k' →
      g ≠ .assumedExternalCallee e.sym) :
    g ∈ eff := by
  have ⟨_, _, _, _, _, hEq⟩ := composeDagGaps_root_decomp hComp
  rw [hEq]
  refine (mem_dedupGaps_iff g _).2 (mem_append_left' ?_)
  refine eraseAllStubGaps_preserves_other hInRoot ?_
  intro s hInSyms
  have ⟨e, hInOuts, hSym⟩ := (mem_edgeSyms_iff s (outEdges es k')).1 hInSyms
  have ⟨hInEs, hCall⟩ := (mem_outEdges_iff k' e es).1 hInOuts
  rw [← hSym]
  exact hUndis e hInEs hCall

/-- A discharged root `.assumedExternalCallee sym` gap is eliminated from the
composed effective gap list whenever it does not re-enter via any downstream
callee or edge `simGaps`. -/
theorem composeDagGaps_erases_discharged_stub {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap} {e : DagEdge}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff)
    (hMemE : e ∈ es) (hCaller : e.caller = k')
    (hNotDownstream : ∀ tPrev c,
      effTable gaps es k' = some tPrev →
      concatEdgesEff tPrev (outEdges es k') = some c →
      ¬ (DisclosedGap.assumedExternalCallee e.sym ∈ c)) :
    ¬ (DisclosedGap.assumedExternalCallee e.sym ∈ eff) := by
  have ⟨tPrev, c, _, hPrev, hC, hEq⟩ := composeDagGaps_root_decomp hComp
  rw [hEq]
  intro hInDedup
  have hInApp := (mem_dedupGaps_iff _ _).1 hInDedup
  cases mem_of_mem_append' hInApp with
  | inl hInErased =>
    have hInOuts : e ∈ outEdges es k' :=
      (mem_outEdges_iff k' e es).2 ⟨hMemE, hCaller⟩
    have hInSyms : e.sym ∈ edgeSyms (outEdges es k') :=
      (mem_edgeSyms_iff e.sym (outEdges es k')).2 ⟨e, hInOuts, rfl⟩
    exact eraseAllStubGaps_not_mem (gaps k') hInSyms hInErased
  | inr hInC =>
    exact hNotDownstream tPrev c hPrev hC hInC

/-- Directed reachability along `es` from caller node `u` to node `v`. -/
inductive DagReachable (es : List DagEdge) : Nat → Nat → Prop where
  | refl (u : Nat) : DagReachable es u u
  | step {u v : Nat} (e : DagEdge) :
      e ∈ es → e.caller = u → DagReachable es e.callee v → DagReachable es u v

/-- Every prefix entry of `effTable` is preserved unchanged as later nodes are
appended. -/
theorem effTable_prefix_lookup {gaps : Nat → List DisclosedGap}
    {es : List DagEdge} :
    ∀ {n u : Nat} {t : List (List DisclosedGap)},
      u < n →
      effTable gaps es n = some t →
      ∃ tPrev c gU,
        effTable gaps es u = some tPrev ∧
        concatEdgesEff tPrev (outEdges es u) = some c ∧
        lookupEffOpt t u = some gU ∧
        gU = dedupGaps
          (eraseAllStubGaps (edgeSyms (outEdges es u)) (gaps u) ++ c) ∧
        (∀ v, v < u → lookupEffOpt t v = lookupEffOpt tPrev v)
  | 0, _, _, hLt, _ => by cases hLt
  | m + 1, u, t, hLt, hTab => by
    rw [effTable_succ] at hTab
    cases hPrev : effTable gaps es m with
    | none =>
      rw [hPrev] at hTab
      cases hTab
    | some tPrev =>
      rw [hPrev] at hTab
      dsimp only [effStep] at hTab
      cases hC : concatEdgesEff tPrev (outEdges es m) with
      | none =>
        rw [hC] at hTab
        cases hTab
      | some c =>
        rw [hC] at hTab
        dsimp only at hTab
        injection hTab with hEq
        let gM := dedupGaps
          (eraseAllStubGaps (edgeSyms (outEdges es m)) (gaps m) ++ c)
        have hLenPrev : tPrev.length = m := effTable_length_eq hPrev
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hLt) with
        | inl hEqM =>
          subst hEqM
          refine ⟨tPrev, c, gM, hPrev, hC, ?_, rfl, ?_⟩
          · rw [← hEq]
            have hAt : lookupEffOpt (tPrev ++ [gM]) tPrev.length = some gM :=
              lookupEffOpt_append_last tPrev gM
            rw [hLenPrev] at hAt
            exact hAt
          · intro v hVLt
            rw [← hEq]
            have hVLtLen : v < tPrev.length := by rw [hLenPrev]; exact hVLt
            exact lookupEffOpt_append_left [gM] hVLtLen
        | inr hULtM =>
          have ⟨tU, cU, gU, hTabU, hCU, hLookPrev, hEqU, hPreU⟩ :=
            effTable_prefix_lookup hULtM hPrev
          have hULtLen : u < tPrev.length := by rw [hLenPrev]; exact hULtM
          refine ⟨tU, cU, gU, hTabU, hCU, ?_, hEqU, ?_⟩
          · rw [← hEq, lookupEffOpt_append_left [gM] hULtLen]
            exact hLookPrev
          · intro v hVLt
            have hVLtLen : v < tPrev.length := by
              rw [hLenPrev]
              exact Nat.lt_trans hVLt hULtM
            rw [← hEq, lookupEffOpt_append_left [gM] hVLtLen]
            exact hPreU v hVLt

/-- Transitive multi-hop monotonicity along `DagReachable`: if `u` can reach `v`
in a valid `effTable`, every effective gap of `v` survives in `u`'s effective
gap list. -/
theorem effTable_preserves_reachable {n : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {t : List (List DisclosedGap)}
    (hValid : dagEdgesValid n es = true)
    (hTab : effTable gaps es n = some t)
    {u v : Nat} (hReach : DagReachable es u v) :
    ∀ {gU : List DisclosedGap},
      u < n →
      lookupEffOpt t u = some gU →
      ∃ gV, v < n ∧ lookupEffOpt t v = some gV ∧ (∀ g, g ∈ gV → g ∈ gU) := by
  induction hReach with
  | refl w =>
    intro gW hWLt hLookW
    exact ⟨gW, hWLt, hLookW, fun _ h => h⟩
  | @step u0 _ e hMemE hCaller _ ih =>
    intro gU hULt hLookU
    have ⟨tPrev, c, gU', _, hC, hLookU', hEqU, hPreU⟩ :=
      effTable_prefix_lookup hULt hTab
    rw [hLookU] at hLookU'
    injection hLookU' with hGeq
    have hInOuts : e ∈ outEdges es u0 :=
      (mem_outEdges_iff u0 e es).2 ⟨hMemE, hCaller⟩
    have ⟨gCallee, hLookCalPrev, hSubCal, _⟩ :=
      mem_concatEdgesEff_of_mem hC hInOuts
    have hBounds := dagEdge_bounds_of_valid (dagEdgeValid_of_mem hValid hMemE)
    have hCalLtU : e.callee < u0 := by rw [← hCaller]; exact hBounds.1
    have hCalLtN : e.callee < n := Nat.lt_trans hCalLtU hULt
    have hLookCalT : lookupEffOpt t e.callee = some gCallee := by
      rw [hPreU e.callee hCalLtU]
      exact hLookCalPrev
    have ⟨gV, hVLt, hLookV, hSubV⟩ := ih hCalLtN hLookCalT
    refine ⟨gV, hVLt, hLookV, fun g hInV => ?_⟩
    rw [hGeq, hEqU]
    exact (mem_dedupGaps_iff g _).2 (mem_append_right' _ (hSubCal g (hSubV g hInV)))

/-- Transitive multi-hop no-drop theorem for node gaps: for EVERY node `v`
reachable from root `k'` in `composeDagGaps (k' + 1) gaps es = some eff`, every
gap `g ∈ gaps v` not discharged by an outgoing edge of `v` survives into `eff`.
-/
theorem composeDagGaps_preserves_reachable_undischarged {k' v : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap} {g : DisclosedGap}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff)
    (hReach : DagReachable es k' v)
    (hInV : g ∈ gaps v)
    (hUndis : ∀ e, e ∈ es → e.caller = v → g ≠ .assumedExternalCallee e.sym) :
    g ∈ eff := by
  dsimp only [composeDagGaps] at hComp
  have hVal : dagEdgesValid (k' + 1) es = true := by
    cases h : dagEdgesValid (k' + 1) es with
    | true => rfl
    | false => rw [h] at hComp; cases hComp
  rw [hVal] at hComp
  dsimp only at hComp
  have hAllR : allReachableFromDagRoot k' es = true := by
    cases h : allReachableFromDagRoot k' es with
    | true => rfl
    | false => rw [h] at hComp; cases hComp
  rw [hAllR] at hComp
  dsimp only at hComp
  cases hTab : effTable gaps es (k' + 1) with
  | none => rw [hTab] at hComp; cases hComp
  | some t =>
    rw [hTab] at hComp
    dsimp only at hComp
    have ⟨gV, hVLt, hLookV, hSubRoot⟩ :=
      effTable_preserves_reachable hVal hTab hReach (Nat.lt_succ_self k') hComp
    have ⟨_, _, gV', _, _, hLookV', hEqV, _⟩ :=
      effTable_prefix_lookup hVLt hTab
    rw [hLookV] at hLookV'
    injection hLookV' with hGeq
    apply hSubRoot g
    rw [hGeq, hEqV]
    refine (mem_dedupGaps_iff g _).2 (mem_append_left' ?_)
    refine eraseAllStubGaps_preserves_other hInV ?_
    intro s hInSyms
    have ⟨e, hInOuts, hSym⟩ := (mem_edgeSyms_iff s (outEdges es v)).1 hInSyms
    have ⟨hInEs, hCall⟩ := (mem_outEdges_iff v e es).1 hInOuts
    rw [← hSym]
    exact hUndis e hInEs hCall

/-- Transitive multi-hop no-drop theorem for per-edge `simGaps`: for EVERY edge
`e ∈ es` whose caller `e.caller` is reachable from root `k'`, every
`g ∈ e.simGaps` survives into `eff`. -/
theorem composeDagGaps_preserves_reachable_simGaps {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap} {e : DagEdge} {g : DisclosedGap}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff)
    (hMemE : e ∈ es)
    (hReachCaller : DagReachable es k' e.caller)
    (hSim : g ∈ e.simGaps) :
    g ∈ eff := by
  dsimp only [composeDagGaps] at hComp
  have hVal : dagEdgesValid (k' + 1) es = true := by
    cases h : dagEdgesValid (k' + 1) es with
    | true => rfl
    | false => rw [h] at hComp; cases hComp
  rw [hVal] at hComp
  dsimp only at hComp
  have hAllR : allReachableFromDagRoot k' es = true := by
    cases h : allReachableFromDagRoot k' es with
    | true => rfl
    | false => rw [h] at hComp; cases hComp
  rw [hAllR] at hComp
  dsimp only at hComp
  cases hTab : effTable gaps es (k' + 1) with
  | none => rw [hTab] at hComp; cases hComp
  | some t =>
    rw [hTab] at hComp
    dsimp only at hComp
    have ⟨gCaller, hCallerLt, hLookCaller, hSubRoot⟩ :=
      effTable_preserves_reachable hVal hTab hReachCaller
        (Nat.lt_succ_self k') hComp
    have ⟨_, c, gCaller', _, hC, hLookCaller', hEqCaller, _⟩ :=
      effTable_prefix_lookup hCallerLt hTab
    rw [hLookCaller] at hLookCaller'
    injection hLookCaller' with hGeq
    have hInOuts : e ∈ outEdges es e.caller :=
      (mem_outEdges_iff e.caller e es).2 ⟨hMemE, rfl⟩
    have ⟨_, _, _, hSubSim⟩ := mem_concatEdgesEff_of_mem hC hInOuts
    apply hSubRoot g
    rw [hGeq, hEqCaller]
    exact (mem_dedupGaps_iff g _).2 (mem_append_right' _ (hSubSim g hSim))

private theorem dagReachable_snoc {es : List DagEdge} {a b : Nat}
    (hReach : DagReachable es a b) {e : DagEdge}
    (hMem : e ∈ es) (hCall : e.caller = b) :
    DagReachable es a e.callee := by
  induction hReach with
  | refl u => exact DagReachable.step e hMem hCall (DagReachable.refl _)
  | step e0 hM0 hC0 _ ih =>
    exact DagReachable.step e0 hM0 hC0 (ih hCall)

private theorem mem_of_lookupReachBool_true {u : Nat} :
    ∀ {tbl : List (Nat × Bool)},
      lookupReachBool tbl u = true → (u, true) ∈ tbl
  | [], h => by cases h
  | (k, b) :: tl, h => by
    change (match Nat.beq k u with | true => b | false => lookupReachBool tl u) =
      true at h
    cases hEq : Nat.beq k u with
    | true =>
      rw [hEq] at h
      dsimp only at h
      have hKu : k = u := (nat_beq_iff k u).1 hEq
      subst hKu
      subst h
      exact List.Mem.head _
    | false =>
      rw [hEq] at h
      dsimp only at h
      exact List.Mem.tail _ (mem_of_lookupReachBool_true h)

private theorem foldr_snd_and_mem {pair : Nat × Bool} :
    ∀ {tbl : List (Nat × Bool)},
      List.foldr (fun p acc => p.2 && acc) true tbl = true →
      pair ∈ tbl →
      pair.2 = true
  | [], _, hMem => by cases hMem
  | hd :: tl, hAll, hMem => by
    change (hd.2 && List.foldr (fun p acc => p.2 && acc) true tl) = true at hAll
    cases hMem with
    | head _ => exact bool_and_left hAll
    | tail _ hTl => exact foldr_snd_and_mem (bool_and_right hAll) hTl

private theorem foldr_or_edge_true {tbl : List (Nat × Bool)} {u : Nat} :
    ∀ {es : List DagEdge},
      List.foldr
        (fun e acc => (Nat.beq e.callee u && lookupReachBool tbl e.caller) || acc)
        false es = true →
      ∃ e, e ∈ es ∧ e.callee = u ∧ lookupReachBool tbl e.caller = true
  | [], h => by cases h
  | hd :: tl, h => by
    change ((Nat.beq hd.callee u && lookupReachBool tbl hd.caller) ||
      List.foldr
        (fun e acc => (Nat.beq e.callee u && lookupReachBool tbl e.caller) || acc)
        false tl) = true at h
    cases hHd : (Nat.beq hd.callee u && lookupReachBool tbl hd.caller) with
    | true =>
      exact ⟨hd, List.Mem.head _,
        (nat_beq_iff hd.callee u).1 (bool_and_left hHd),
        bool_and_right hHd⟩
    | false =>
      rw [hHd] at h
      have ⟨e, hM, hCal, hL⟩ := foldr_or_edge_true h
      exact ⟨e, List.Mem.tail _ hM, hCal, hL⟩

private theorem dagReachTable_succ (k' : Nat) (es : List DagEdge) (d : Nat) :
    dagReachTable k' es (d + 1) =
      (k' - (d + 1),
        List.foldr
          (fun e acc =>
            (Nat.beq e.callee (k' - (d + 1)) &&
              lookupReachBool (dagReachTable k' es d) e.caller) || acc)
          false es) :: dagReachTable k' es d :=
  rfl

private theorem dagReachTable_sound_and_covers (k' : Nat) (es : List DagEdge) :
    ∀ (d : Nat), d ≤ k' →
      (∀ pair, pair ∈ dagReachTable k' es d → pair.2 = true →
        DagReachable es k' pair.1) ∧
      (∀ v, k' - d ≤ v → v ≤ k' → ∃ b, (v, b) ∈ dagReachTable k' es d)
  | 0, _ => by
    refine ⟨?_, ?_⟩
    · intro pair hMem _
      cases hMem with
      | head _ => exact DagReachable.refl k'
      | tail _ hNil => cases hNil
    · intro v hGe hLe
      have hEq : v = k' := Nat.le_antisymm hLe hGe
      subst hEq
      exact ⟨true, List.Mem.head _⟩
  | d + 1, hLeK => by
    have hDLe : d ≤ k' := Nat.le_of_succ_le hLeK
    have ⟨ihSound, ihCov⟩ := dagReachTable_sound_and_covers k' es d hDLe
    refine ⟨?_, ?_⟩
    · intro pair hMem hTrue
      rw [dagReachTable_succ] at hMem
      cases hMem with
      | head _ =>
        dsimp only at hTrue
        have ⟨e, hE, hCal, hLook⟩ := foldr_or_edge_true hTrue
        have hCallMem := mem_of_lookupReachBool_true hLook
        have hReachCall := ihSound (e.caller, true) hCallMem rfl
        dsimp only
        rw [← hCal]
        exact dagReachable_snoc hReachCall hE rfl
      | tail _ hTl => exact ihSound pair hTl hTrue
    · intro v hGe hLe
      rw [dagReachTable_succ]
      cases Nat.eq_or_lt_of_le hGe with
      | inl hAt =>
        subst hAt
        exact ⟨_, List.Mem.head _⟩
      | inr hGt =>
        have hSuccLe : k' - (d + 1) + 1 ≤ v := hGt
        have hSum : (k' - (d + 1)) + (d + 1) = k' := Nat.sub_add_cancel hLeK
        have hSum2 : (k' - (d + 1) + 1) + d = k' := by
          rw [Nat.add_right_comm, Nat.add_assoc]
          exact hSum
        have hSubEq : k' - d = k' - (d + 1) + 1 :=
          Eq.trans (congrArg (fun x => x - d) hSum2.symm)
            (Nat.add_sub_cancel _ d)
        have hSubStep : k' - d ≤ k' - (d + 1) + 1 := by
          rw [hSubEq]
          exact Nat.le_refl _
        have ⟨b, hIn⟩ := ihCov v (Nat.le_trans hSubStep hSuccLe) hLe
        exact ⟨b, List.Mem.tail _ hIn⟩

/-- Soundness of the Boolean reachability check `allReachableFromDagRoot`: when
`allReachableFromDagRoot k' es = true`, EVERY node `v ≤ k'` is formally
reachable from root `k'` along `es` (`DagReachable es k' v`). -/
theorem allReachableFromDagRoot_sound {k' : Nat} {es : List DagEdge}
    (hReach : allReachableFromDagRoot k' es = true) :
    ∀ v, v ≤ k' → DagReachable es k' v := by
  have ⟨hSound, hCov⟩ := dagReachTable_sound_and_covers k' es k' (Nat.le_refl k')
  intro v hVLe
  have hZero : k' - k' ≤ v := by rw [Nat.sub_self]; exact Nat.zero_le v
  have ⟨b, hMem⟩ := hCov v hZero hVLe
  have hB : b = true := foldr_snd_and_mem hReach hMem
  exact hSound (v, b) hMem hB

/-- Unconditional no-drop soundness for `composeDagGaps`: EVERY node `v ≤ k'`
has all of its undischarged gaps preserved in `eff` (no caller-supplied
`DagReachable` hypothesis needed). -/
theorem composeDagGaps_preserves_all_undischarged {k' v : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap} {g : DisclosedGap}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff)
    (hVLe : v ≤ k')
    (hInV : g ∈ gaps v)
    (hUndis : ∀ e, e ∈ es → e.caller = v → g ≠ .assumedExternalCallee e.sym) :
    g ∈ eff := by
  have hAllR : allReachableFromDagRoot k' es = true := by
    dsimp only [composeDagGaps] at hComp
    cases hVal : dagEdgesValid (k' + 1) es with
    | false => rw [hVal] at hComp; cases hComp
    | true =>
      rw [hVal] at hComp
      dsimp only at hComp
      cases hR : allReachableFromDagRoot k' es with
      | false => rw [hR] at hComp; cases hComp
      | true => rfl
  exact composeDagGaps_preserves_reachable_undischarged hComp
    (allReachableFromDagRoot_sound hAllR v hVLe) hInV hUndis

/-- Unconditional no-drop soundness for per-edge `simGaps`: EVERY edge `e ∈ es`
in a successful `composeDagGaps` has all of its `e.simGaps` preserved in `eff`.
-/
theorem composeDagGaps_preserves_all_simGaps {k' : Nat}
    {gaps : Nat → List DisclosedGap} {es : List DagEdge}
    {eff : List DisclosedGap} {e : DagEdge} {g : DisclosedGap}
    (hComp : composeDagGaps (k' + 1) gaps es = some eff)
    (hMemE : e ∈ es) (hSim : g ∈ e.simGaps) :
    g ∈ eff := by
  have hVal : dagEdgesValid (k' + 1) es = true := by
    dsimp only [composeDagGaps] at hComp
    cases h : dagEdgesValid (k' + 1) es with
    | true => rfl
    | false => rw [h] at hComp; cases hComp
  have hAllR : allReachableFromDagRoot k' es = true := by
    dsimp only [composeDagGaps] at hComp
    rw [hVal] at hComp
    dsimp only at hComp
    cases h : allReachableFromDagRoot k' es with
    | true => rfl
    | false => rw [h] at hComp; cases hComp
  have hCallerLt := (dagEdge_bounds_of_valid (dagEdgeValid_of_mem hVal hMemE)).2
  exact composeDagGaps_preserves_reachable_simGaps hComp hMemE
    (allReachableFromDagRoot_sound hAllR e.caller (Nat.le_of_lt_succ hCallerLt))
    hSim

/-! ## 4. Bridge to `Anneal.Framework.ExtensibleLink` -/

/-- Convert an `ExtensibleLink` forward-indexed edge
(`callerIdx < calleeIdx < n`, root at `0`, leaves at `n - 1`) paired with its
`SimConv.disclosedGaps` into a bottom-up `DagEdge` (`callee < caller < n`,
root at `n - 1`, leaves at `0`) by reversing node indices
`idx ↦ (n - 1) - idx`. Out-of-range indices map to `n` so `dagEdgeValid n`
rejects them fail-closed. -/
@[expose] def extensibleEdgeToDagEdge (n : Nat)
    (pair : DagLinkEdge × List DisclosedGap) : DagEdge :=
  let e := pair.1
  let revCaller :=
    match Nat.blt e.callerIdx n with
    | true => (n - 1) - e.callerIdx
    | false => n
  let revCallee :=
    match Nat.blt e.calleeIdx n with
    | true => (n - 1) - e.calleeIdx
    | false => n
  { caller  := revCaller
    sym     := e.sym
    callee  := revCallee
    simGaps := pair.2 }

/-- Build a bottom-up memoized reachability table `[(m, r m), ..., (0, true)]`
from root `0` in a forward-indexed topological graph (`callerIdx < calleeIdx`)
via `@Nat.rec` (`0` `._unsafe_rec`), computing each node `0..m` once. -/
@[expose] def fwdReachTable (edges : List (DagLinkEdge × List DisclosedGap)) :
    Nat → List (Nat × Bool) :=
  @Nat.rec (fun _ => List (Nat × Bool))
    [(0, true)]
    (fun m tbl =>
      let rNext :=
        List.foldr
          (fun p acc =>
            (Nat.beq p.1.calleeIdx (m + 1) &&
              lookupReachBool tbl p.1.callerIdx) || acc)
          false edges
      (m + 1, rNext) :: tbl)

/-- Return `true` iff every node in `0..m` is reachable from root `0` in the
memoized table `fwdReachTable edges m` (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def allReachableFromRoot
    (edges : List (DagLinkEdge × List DisclosedGap)) (m : Nat) : Bool :=
  List.foldr (fun pair acc => pair.2 && acc) true (fwdReachTable edges m)

/-- Fail-closed, 12-constructor-deduplicated upgrade to
`ExtensibleLink.dagEffectiveGaps` propagating caller-supplied per-edge
`List DisclosedGap` annotations (unlike `DagEdgeDischarged` /
`DagLinkedTheorem`, which formally bind `sim.disclosedGaps ⊆ edge.simGaps`,
these per-edge lists are unvalidated annotations because `ExtSimConv` carries
no grade or `disclosedGaps` field). Returns `none` on empty node lists, any
edge failing `ExtensibleLink.checkDagEdgesValid` (including back/self/
out-of-range edges, symbol/stub/entry mismatches, non-empty `refIds`,
`.existsWitness` claims, missing `claimShapes` containment, or empty
`simExtId`/`simConeSha256`), or any node in `1..n-1` unreachable from root
`nodes[0]`, and otherwise returns the deduplicated root-node effective gap
ledger. -/
@[expose] noncomputable def composeExtensibleDagGaps
    (nodes : List DagNodeSummary)
    (edges : List (DagLinkEdge × List DisclosedGap)) :
    Option (List DisclosedGap) :=
  match nodes with
  | [] => none
  | _ :: tl =>
    let m := tl.length
    let n := m + 1
    let rawEdges := List.foldr (fun p acc => p.1 :: acc) [] edges
    match allReachableFromRoot edges m with
    | false => none
    | true =>
      match checkDagEdgesValid nodes rawEdges with
      | false => none
      | true =>
        let nodeGaps : Nat → List DisclosedGap := fun u =>
          match dagNthOpt nodes (m - u) with
          | some nd => nd.gaps
          | none => []
        let dagEs := List.foldr
          (fun p acc => extensibleEdgeToDagEdge n p :: acc)
          [] edges
        composeDagGaps n nodeGaps dagEs

/-- `composeExtensibleDagGaps` fails closed (`none`) on an empty node list. -/
theorem composeExtensibleDagGaps_empty
    (edges : List (DagLinkEdge × List DisclosedGap)) :
    composeExtensibleDagGaps [] edges = none :=
  rfl

/-- `composeExtensibleDagGaps` fails closed (`none`) whenever any non-root
node is unreachable from root `nodes[0]`. -/
theorem composeExtensibleDagGaps_none_of_unreachable
    {hd : DagNodeSummary} {tl : List DagNodeSummary}
    {edges : List (DagLinkEdge × List DisclosedGap)}
    (hUnreach : allReachableFromRoot edges tl.length = false) :
    composeExtensibleDagGaps (hd :: tl) edges = none := by
  dsimp only [composeExtensibleDagGaps]
  rw [hUnreach]

/-- `composeExtensibleDagGaps` fails closed (`none`) whenever any edge fails
`ExtensibleLink.checkDagEdgesValid`. -/
theorem composeExtensibleDagGaps_none_of_invalid_edges
    {nodes : List DagNodeSummary}
    {edges : List (DagLinkEdge × List DisclosedGap)}
    (hInv :
      checkDagEdgesValid nodes
        (List.foldr (fun p acc => p.1 :: acc) [] edges) = false) :
    composeExtensibleDagGaps nodes edges = none := by
  cases nodes with
  | nil => rfl
  | cons hd tl =>
    dsimp only [composeExtensibleDagGaps]
    cases allReachableFromRoot edges tl.length with
    | false => rfl
    | true =>
      dsimp only
      rw [hInv]

/-- Every result produced by `composeExtensibleDagGaps` is duplicate-free. -/
theorem composeExtensibleDagGaps_nodup
    {nodes : List DagNodeSummary}
    {edges : List (DagLinkEdge × List DisclosedGap)}
    {eff : List DisclosedGap}
    (hComp : composeExtensibleDagGaps nodes edges = some eff) :
    NoDupGaps eff := by
  cases nodes with
  | nil => cases hComp
  | cons hd tl =>
    dsimp only [composeExtensibleDagGaps] at hComp
    cases hR : allReachableFromRoot edges tl.length with
    | false =>
      rw [hR] at hComp
      cases hComp
    | true =>
      rw [hR] at hComp
      dsimp only at hComp
      cases hV :
          checkDagEdgesValid (hd :: tl)
            (List.foldr (fun p acc => p.1 :: acc) [] edges) with
      | false =>
        rw [hV] at hComp
        cases hComp
      | true =>
        rw [hV] at hComp
        exact composeDagGaps_nodup hComp

/-- Full extensible-DAG ledger upgrade returning BOTH the fail-closed,
12-constructor-deduplicated effective gap list AND the `dagEdgeSimPlugins`
`ExtPluginDisclosure` ledger for every `ExtSimConv` edge, preserving
`ExtensibleLink.classifyExtVerdict` parity (non-empty `ExtSimConv` edges can
never classify as `.coreVerified`). -/
@[expose] noncomputable def composeExtensibleDagLedger
    (nodes : List DagNodeSummary)
    (edges : List (DagLinkEdge × List DisclosedGap)) :
    Option (List DisclosedGap × List ExtPluginDisclosure) :=
  match composeExtensibleDagGaps nodes edges with
  | none => none
  | some eff =>
    let rawEdges := List.foldr (fun p acc => p.1 :: acc) [] edges
    some (eff, dagEdgeSimPlugins rawEdges)

/-- Whenever `composeExtensibleDagLedger` succeeds on a graph with at least one
`ExtSimConv` edge, the resulting `plugins` ledger is non-empty and
`ExtensibleLink.classifyExtVerdict false eff plugins` is strictly
`.verifiedWithExtensions` (never `.coreVerified`). -/
theorem composeExtensibleDagLedger_never_coreVerified_of_edge
    {nodes : List DagNodeSummary}
    {hd : DagLinkEdge × List DisclosedGap}
    {tl : List (DagLinkEdge × List DisclosedGap)}
    {eff : List DisclosedGap} {plugins : List ExtPluginDisclosure}
    (hLedger : composeExtensibleDagLedger nodes (hd :: tl) =
      some (eff, plugins)) :
    classifyExtVerdict false eff plugins = .verifiedWithExtensions ∧
    classifyExtVerdict false eff plugins ≠ .coreVerified := by
  dsimp only [composeExtensibleDagLedger] at hLedger
  cases hG : composeExtensibleDagGaps nodes (hd :: tl) with
  | none =>
    rw [hG] at hLedger
    cases hLedger
  | some eff' =>
    rw [hG] at hLedger
    dsimp only at hLedger
    injection hLedger with hPair
    injection hPair with _ hPlug
    rw [← hPlug]
    dsimp only [classifyExtVerdict, dagEdgeSimPlugins, List.foldr, List.isEmpty]
    cases hasBoundaryAssumption eff with
    | false => exact ⟨rfl, fun h => ExtVerdict.noConfusion h⟩
    | true => exact ⟨rfl, fun h => ExtVerdict.noConfusion h⟩

/-- Multi-hop correspondence to `ExtensibleLink`: for any
`composeExtensibleDagGaps` result on `hd :: tl` and any reversed node index `v`
reachable from root `tl.length` in the translated `DagEdge` graph, every
undischarged gap of `dagNthOpt (hd :: tl) (tl.length - v)` survives into `eff`.
-/
theorem composeExtensibleDagGaps_preserves_reachable_node_gaps
    {hd : DagNodeSummary} {tl : List DagNodeSummary}
    {edges : List (DagLinkEdge × List DisclosedGap)}
    {eff : List DisclosedGap} {v : Nat} {nd : DagNodeSummary}
    {g : DisclosedGap}
    (hComp : composeExtensibleDagGaps (hd :: tl) edges = some eff)
    (hNd : dagNthOpt (hd :: tl) (tl.length - v) = some nd)
    (hReach : DagReachable
      (List.foldr (fun p acc => extensibleEdgeToDagEdge (tl.length + 1) p :: acc)
        [] edges)
      tl.length v)
    (hInNd : g ∈ nd.gaps)
    (hUndis : ∀ e,
      e ∈ List.foldr
        (fun p acc => extensibleEdgeToDagEdge (tl.length + 1) p :: acc)
        [] edges →
      e.caller = v → g ≠ .assumedExternalCallee e.sym) :
    g ∈ eff := by
  dsimp only [composeExtensibleDagGaps] at hComp
  cases hR : allReachableFromRoot edges tl.length with
  | false => rw [hR] at hComp; cases hComp
  | true =>
    rw [hR] at hComp
    dsimp only at hComp
    cases hV :
        checkDagEdgesValid (hd :: tl)
          (List.foldr (fun p acc => p.1 :: acc) [] edges) with
    | false => rw [hV] at hComp; cases hComp
    | true =>
      rw [hV] at hComp
      dsimp only at hComp
      refine composeDagGaps_preserves_reachable_undischarged hComp hReach ?_ hUndis
      rw [hNd]
      exact hInNd

/-- Unconditional correspondence to `ExtensibleLink`: for ANY
`composeExtensibleDagGaps (hd :: tl) edges = some eff` and ANY node `nd` at
reversed index `v ≤ tl.length`
(`dagNthOpt (hd :: tl) (tl.length - v) = some nd`), every undischarged gap of
`nd.gaps` survives into `eff` without needing any caller-supplied reachability
witness. -/
theorem composeExtensibleDagGaps_preserves_all_node_gaps
    {hd : DagNodeSummary} {tl : List DagNodeSummary}
    {edges : List (DagLinkEdge × List DisclosedGap)}
    {eff : List DisclosedGap} {v : Nat} {nd : DagNodeSummary}
    {g : DisclosedGap}
    (hComp : composeExtensibleDagGaps (hd :: tl) edges = some eff)
    (hVLe : v ≤ tl.length)
    (hNd : dagNthOpt (hd :: tl) (tl.length - v) = some nd)
    (hInNd : g ∈ nd.gaps)
    (hUndis : ∀ e,
      e ∈ List.foldr
        (fun p acc => extensibleEdgeToDagEdge (tl.length + 1) p :: acc)
        [] edges →
      e.caller = v → g ≠ .assumedExternalCallee e.sym) :
    g ∈ eff := by
  dsimp only [composeExtensibleDagGaps] at hComp
  cases hR : allReachableFromRoot edges tl.length with
  | false => rw [hR] at hComp; cases hComp
  | true =>
    rw [hR] at hComp
    dsimp only at hComp
    cases hV :
        checkDagEdgesValid (hd :: tl)
          (List.foldr (fun p acc => p.1 :: acc) [] edges) with
    | false => rw [hV] at hComp; cases hComp
    | true =>
      rw [hV] at hComp
      dsimp only at hComp
      refine composeDagGaps_preserves_all_undischarged hComp hVLe ?_ hUndis
      rw [hNd]
      exact hInNd

/-! ## 5. Acyclic Multi-Hop `DagLinkedTheorem` Judgment -/

/-- Per-edge discharge predicate binding `edge : DagEdge` (`edge.sym` and
inclusion of `sim.disclosedGaps` in `edge.simGaps`, permitting conservative
supersets such as composite unwind-catch ledgers) and uniting
`StubDischargedByVerifiedCallee` with all `CrossLangLinkedTheorem`
caller/callee/convention side conditions (`EnvelopeGradeDisclosed`,
`BodySatisfiesStub`, and `BodySatisfiesEntry`). -/
@[expose] def DagEdgeDischarged
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape) (gapsA : List DisclosedGap)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (shapesB : List ClaimShape) (gapsB : List DisclosedGap)
    (sim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (edge : DagEdge) : Prop :=
  edge.sym = stub.identity ∧
  (∀ g, g ∈ sim.disclosedGaps → g ∈ edge.simGaps) ∧
  refsA = [] ∧
  ¬ (ClaimShape.existsWitness ∈ shapesA) ∧
  sim.convId ≠ "" ∧
  sim.convId ≠ MA.profileId ∧
  sim.convId ≠ MB.profileId ∧
  EnvelopeGradeDisclosed sim.convId sim.grade sim.disclosedGaps ∧
  (∀ cs, cs ∈ shapesA →
    cs ∈ shapesB ∧
    sim.grade.licenses cs = true ∧
    MB.oracleGrade.licenses cs = true ∧
    (∀ g, g ∈ MB.claimShapeGaps cs → g ∈ gapsB)) ∧
  (stub.contract.effects.terminates = true →
    sim.grade.licenses .termination = true) ∧
  ¬ (DisclosedGap.assumedExternalCallee stub.identity ∈ MA.modelGaps) ∧
  (∀ cs, cs ∈ shapesA →
    ¬ (DisclosedGap.assumedExternalCallee stub.identity ∈
        MA.claimShapeGaps cs)) ∧
  stub ∈ stubsA ∧
  calleeEntry ∈ entriesB ∧
  ModelTotal MB ∧
  MA.programAdmitted progA = true ∧
  MB.programAdmitted progB = true ∧
  ¬ (DisclosedGap.assumedExternalCallee stub.identity ∈ gapsB) ∧
  (∀ sb, sb ∈ stubsB → sb.identity ≠ stub.identity) ∧
  (∃ (stubDefId : Nat) (stubBody : BodyA) (calleeDefId : Nat) (calleeBody : BodyB),
    MA.bodyAt progA stubDefId = some stubBody ∧
    MB.bodyAt progB calleeDefId = some calleeBody ∧
    MA.bodyAdmitted progA stubBody = true ∧
    MB.bodyAdmitted progB calleeBody = true ∧
    BodySatisfiesStub MA gapsA stubBody stub ∧
    (NonVacuousEntry MA stubBody
        (stub.contract.effectiveBehaviorPre (MA.bodyIsUnsafe stubBody)) ∨
      DisclosedGap.waivedInhabitation stub.identity ∈ gapsA) ∧
    BodySatisfiesEntry MB progB calleeDefId gapsB calleeBody calleeEntry ∧
    StubDischargedByVerifiedCallee sim
      (MA.bodyIsUnsafe stubBody)
      (MB.bodyIsUnsafe calleeBody)
      (MA.entryDom stubBody)
      (MA.returnValid stubBody)
      MA.memValid
      (MB.entryDom calleeBody)
      (MB.returnValid calleeBody)
      MB.memValid
      stub calleeEntry)

/-- Anti-vacuity theorem: under `ModelTotal MB` and caller/callee program and
body admission (all enforced directly inside `DagEdgeDischarged`), an
`impossibleTotalContract` callee entry with `requireInhabited = true` provably
blocks `DagEdgeDischarged` without external admission hypotheses, mirroring
`ExtensibleLink.edgeBackedBySimConv_blocks_impossible_callee`. -/
theorem dagEdgeDischarged_blocks_impossible_callee
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)}
    {shapesA : List ClaimShape} {gapsA : List DisclosedGap}
    {MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem} {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB RB MB_Mem)}
    {shapesB : List ClaimShape} {gapsB : List DisclosedGap}
    {sim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeId : String} {calleeSig : SigB} {edge : DagEdge}
    (hDomInhB : ∀ defId body, MB.bodyAt progB defId = some body →
      ∃ q, MB.entryDom body q) :
    ¬ DagEdgeDischarged MA progA stubsA refsA shapesA gapsA
        MB progB entriesB stubsB shapesB gapsB sim stub
        { identity         := calleeId
          sig              := calleeSig
          contract         := impossibleTotalContract QB RB MB_Mem
          requireInhabited := true }
        edge := by
  intro hEdge
  have hTotal : ModelTotal MB := hEdge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProgAdm : MB.programAdmitted progB = true :=
    hEdge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWit := hEdge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases hWit with
  | intro _ h1 =>
    cases h1 with
    | intro _ h2 =>
      cases h2 with
      | intro calleeDefId h3 =>
        cases h3 with
        | intro calleeBody h4 =>
          have hAtB := h4.2.1
          have hBodyAdm := h4.2.2.2.1
          have hEntry := h4.2.2.2.2.2.2.1
          have hNotExt := hEntry.1
          have hWf := hEntry.2.2.2.2.1
          have hBeh := hEntry.2.2.2.2.2.1
          have hInh := hEntry.2.2.2.2.2.2
          cases hInh with
          | inr hWaived => cases hWaived.1
          | inl hNonVac =>
            cases hNonVac.2 with
            | inr hEmpty =>
              have ⟨q0, hDom0⟩ := hDomInhB calleeDefId calleeBody hAtB
              exact hEmpty q0 hDom0
            | inl hQEx =>
              cases hQEx with
              | intro q hQ =>
                have hDom := hQ.1
                have hBehPre := hQ.2
                have hWfQ := hWf q hDom hBehPre.1
                have hStep := hTotal progB calleeDefId calleeBody q
                  hProgAdm hAtB hBodyAdm
                  hNotExt hDom hWfQ
                have hOut := hBeh q hDom hBehPre
                cases hStep with
                | inr hDiv => exact hOut.1 rfl hDiv
                | inl hProdEx =>
                  cases hProdEx with
                  | intro out hProd =>
                    cases out with
                    | returned r m => exact (hOut.2.1 r m hProd).2
                    | unwound m => cases (hOut.2.2.1 m hProd).2.1
                    | aborted m => cases (hOut.2.2.2 m hProd).2.1

/-- Concrete per-node envelope record binding a DAG node's `ExecutionModel`,
program, verified entries, assumed stubs, refutations, claim shapes, and
disclosed gaps so `DagLinkedTheorem` enforces shared node/edge identity with
zero unconstrained predicates. -/
structure DagNodeEnvelope where
  Prog    : Type
  Body    : Type
  Sig     : Type
  Q       : Type
  R       : Type
  M       : Type
  model   : ExecutionModel Prog Body Sig Q R M
  prog    : Prog
  entries : List (VerifiedEntry Sig Q R M)
  stubs   : List (AssumedStub Sig Q R M)
  refs    : List (RefutationEntry Sig Q)
  shapes  : List ClaimShape
  gaps    : List DisclosedGap

/-- Concrete, fail-closed acyclic multi-hop cross-language linking theorem
uniting:
1. A non-empty `k`-node topological graph (`k > 0`),
2. Per-node `EnvelopeTheorem` AND `ModelTotal` anti-vacuity bound directly to
   each node's `DagNodeEnvelope` (`nodes u`) for every `u < k` (including root
   `k - 1`),
3. Strict topological edge ordering (`e.callee < e.caller ∧ e.caller < k`) and
   per-edge existential `DagEdgeDischarged` bound directly to the exact same
   caller (`nodes e.caller`) and callee (`nodes e.callee`) envelopes,
4. Exact fail-closed, root-reachable, 12-constructor-deduplicated effective gap
   composition
   (`composeDagGaps k (fun u => (nodes u).gaps) es = some effectiveGaps`).
-/
@[expose] def DagLinkedTheorem (k : Nat)
    (nodes : Nat → DagNodeEnvelope)
    (es : List DagEdge)
    (effectiveGaps : List DisclosedGap) : Prop :=
  0 < k ∧
  (∀ u, u < k →
    EnvelopeTheorem
      (mkEnvelope (nodes u).model (nodes u).prog (nodes u).entries
        (nodes u).stubs (nodes u).refs (nodes u).shapes (nodes u).gaps) ∧
    ModelTotal (nodes u).model) ∧
  (∀ e, e ∈ es →
    e.callee < e.caller ∧ e.caller < k ∧
    ∃ (Frame : Type)
      (sim : SimConv (nodes e.caller).Sig (nodes e.caller).Q
        (nodes e.caller).R (nodes e.caller).M
        (nodes e.callee).Sig (nodes e.callee).Q
        (nodes e.callee).R (nodes e.callee).M Frame)
      (stub : AssumedStub (nodes e.caller).Sig (nodes e.caller).Q
        (nodes e.caller).R (nodes e.caller).M)
      (calleeEntry : VerifiedEntry (nodes e.callee).Sig (nodes e.callee).Q
        (nodes e.callee).R (nodes e.callee).M),
      DagEdgeDischarged
        (nodes e.caller).model (nodes e.caller).prog (nodes e.caller).stubs
        (nodes e.caller).refs (nodes e.caller).shapes (nodes e.caller).gaps
        (nodes e.callee).model (nodes e.callee).prog (nodes e.callee).entries
        (nodes e.callee).stubs (nodes e.callee).shapes (nodes e.callee).gaps
        sim stub calleeEntry e) ∧
  composeDagGaps k (fun u => (nodes u).gaps) es = some effectiveGaps

/-- Every `DagLinkedTheorem` produces a duplicate-free `effectiveGaps` list. -/
theorem dagLinkedTheorem_nodup {k : Nat}
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap}
    (hDag : DagLinkedTheorem k nodes es effectiveGaps) :
    NoDupGaps effectiveGaps :=
  composeDagGaps_nodup hDag.2.2.2

/-- No `DagLinkedTheorem` can be constructed for an empty graph (`k = 0`). -/
theorem dagLinkedTheorem_blocked_of_empty
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap} :
    ¬ DagLinkedTheorem 0 nodes es effectiveGaps :=
  fun h => Nat.lt_irrefl 0 h.1

/-- Any invalid or back-edge (`dagEdgeValid k e = false`) blocks
`DagLinkedTheorem`. -/
theorem dagLinkedTheorem_blocked_of_invalid_edge {k : Nat}
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap} {e : DagEdge}
    (hMem : e ∈ es) (hInv : dagEdgeValid k e = false) :
    ¬ DagLinkedTheorem k nodes es effectiveGaps := by
  intro hDag
  have hComp := hDag.2.2.2
  have hNone := composeDagGaps_none_of_invalid_edge
    (gaps := fun u => (nodes u).gaps) hMem hInv
  rw [hNone] at hComp
  cases hComp

/-- Any unreachable node (`allReachableFromDagRoot k' es = false`) blocks
`DagLinkedTheorem`. -/
theorem dagLinkedTheorem_blocked_of_unreachable {k' : Nat}
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap}
    (hUnreach : allReachableFromDagRoot k' es = false) :
    ¬ DagLinkedTheorem (k' + 1) nodes es effectiveGaps := by
  intro hDag
  have hComp := hDag.2.2.2
  have hNone := composeDagGaps_none_of_unreachable
    (gaps := fun u => (nodes u).gaps) hUnreach
  rw [hNone] at hComp
  cases hComp

/-- Strict topological ordering in `DagLinkedTheorem` rules out mutual 2-hop
discharge cycles (`u -> v -> u`). -/
theorem dagLinkedTheorem_no_two_cycle {k : Nat}
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap} {e1 e2 : DagEdge}
    (hDag : DagLinkedTheorem k nodes es effectiveGaps)
    (hMem1 : e1 ∈ es) (hMem2 : e2 ∈ es)
    (h12 : e1.callee = e2.caller) (h21 : e2.callee = e1.caller) :
    False := by
  have h1 := (hDag.2.2.1 e1 hMem1).1
  have h2 := (hDag.2.2.1 e2 hMem2).1
  rw [h12] at h1
  rw [h21] at h2
  exact Nat.lt_irrefl e1.caller (Nat.lt_trans h2 h1)

/-- Every per-edge `simGaps` disclosure on a root outgoing edge of a
`DagLinkedTheorem` survives into `effectiveGaps`. -/
theorem dagLinkedTheorem_preserves_root_simGaps {k' : Nat}
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap} {e : DagEdge} {g : DisclosedGap}
    (hDag : DagLinkedTheorem (k' + 1) nodes es effectiveGaps)
    (hMemE : e ∈ es) (hCaller : e.caller = k') (hSim : g ∈ e.simGaps) :
    g ∈ effectiveGaps :=
  composeDagGaps_preserves_root_simGaps hDag.2.2.2 hMemE hCaller hSim

/-- Every node `v ≤ k'` in a `DagLinkedTheorem` has every undischarged gap of
`(nodes v).gaps` preserved unconditionally in `effectiveGaps`. -/
theorem dagLinkedTheorem_preserves_all_undischarged {k' v : Nat}
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap} {g : DisclosedGap}
    (hDag : DagLinkedTheorem (k' + 1) nodes es effectiveGaps)
    (hVLe : v ≤ k')
    (hInV : g ∈ (nodes v).gaps)
    (hUndis : ∀ e, e ∈ es → e.caller = v → g ≠ .assumedExternalCallee e.sym) :
    g ∈ effectiveGaps :=
  composeDagGaps_preserves_all_undischarged hDag.2.2.2 hVLe hInV hUndis

/-- Every per-edge `simGaps` disclosure on ANY edge `e ∈ es` in a
`DagLinkedTheorem` survives unconditionally into `effectiveGaps`. -/
theorem dagLinkedTheorem_preserves_all_simGaps {k' : Nat}
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap} {e : DagEdge} {g : DisclosedGap}
    (hDag : DagLinkedTheorem (k' + 1) nodes es effectiveGaps)
    (hMemE : e ∈ es) (hSim : g ∈ e.simGaps) :
    g ∈ effectiveGaps :=
  composeDagGaps_preserves_all_simGaps hDag.2.2.2 hMemE hSim

/-- Every per-edge `simGaps` disclosure on ANY edge whose caller is reachable
from root `k'` in a `DagLinkedTheorem` survives into `effectiveGaps`. -/
theorem dagLinkedTheorem_preserves_reachable_simGaps {k' : Nat}
    {nodes : Nat → DagNodeEnvelope} {es : List DagEdge}
    {effectiveGaps : List DisclosedGap} {e : DagEdge} {g : DisclosedGap}
    (hDag : DagLinkedTheorem (k' + 1) nodes es effectiveGaps)
    (hMemE : e ∈ es)
    (hReachCaller : DagReachable es k' e.caller)
    (hSim : g ∈ e.simGaps) :
    g ∈ effectiveGaps :=
  composeDagGaps_preserves_reachable_simGaps hDag.2.2.2 hMemE hReachCaller hSim

end Anneal.Framework.LinkDag

end
