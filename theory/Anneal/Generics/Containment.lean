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
public import Init.Data.Nat.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics

@[expose] public section

namespace Anneal.Generics

open Trusted.MirAst Trusted.MirSemantics

/-!
# Unknown-Call Containment Vocabulary and Frame (`Anneal.Generics.Containment`)

Zero-TCB (`theory/`) specification of the `UnknownSafeCall` / `Contained`
footprint relation for calls reached through generic parameters:

1. **Provenance reachability (`allocIdsInVal`, `reachStar`):** Computes
   `Reach*(args ∪ Pre)` through pointer provenance stored in arguments and
   `MemoryState` allocations.
2. **Conservative frame (`FramePreserved`):** Every allocation in `memAtCall`
   outside `Pre ∪ Reach*(args) ∪ Esc` (where `Esc` are newly created
   allocations reachable from `args` or `Pre`) must remain byte-identical
   across the call.
3. **Containment judgment (`Contained`):** Quantifies over valid calls to body
   `p.bodies[d]`, paired with a negative canary rejecting mutations to an
   unescaped caller-created allocation.
-/

/-! ## 1. Provenance Collection and Transitive Reachability -/

/-- Check whether `x` appears in a `List AllocId`. -/
noncomputable def memAllocId (x : AllocId) : List AllocId → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memAllocId x ys

/-- Append `ys` onto `xs` deduplicating against `xs`. -/
noncomputable def dedupAppendAllocIds (xs : List AllocId) :
    List AllocId → List AllocId
  | [] => xs
  | y :: ys =>
    if memAllocId y xs then dedupAppendAllocIds xs ys
    else dedupAppendAllocIds (y :: xs) ys

/-- Collect every `AllocId` provenance tag stored inside `bytes`. -/
noncomputable def allocIdsInBytes : List AllocByte → List AllocId
  | [] => []
  | .uninit :: rest => allocIdsInBytes rest
  | .init _ none :: rest => allocIdsInBytes rest
  | .init _ (some aid) :: rest => aid :: allocIdsInBytes rest

mutual
  /-- Collect every `AllocId` provenance tag carried directly by `v`. -/
  noncomputable def allocIdsInVal : Val → List AllocId
    | .ptr p | .slicePtr p _ | .vec p _ _ | .boxPtr p _ =>
      match p.allocId with
      | none => []
      | some aid => [aid]
    | .optionVal (some inner) => allocIdsInVal inner
    | .adtVal _ payload => allocIdsInVal payload
    | .tuple fs | .array fs => allocIdsInValList fs
    | .bytes bs => allocIdsInBytes bs
    | _ => []

  /-- Collect `AllocId` provenance tags across a list of `Val`s. -/
  noncomputable def allocIdsInValList : List Val → List AllocId
    | [] => []
    | v :: vs => allocIdsInVal v ++ allocIdsInValList vs
end

/-- Collect one hop of provenance `AllocId`s stored inside the bytes of every
allocation listed in `seeds`. -/
noncomputable def oneStepReachIds (m : MemoryState) :
    List AllocId → List AllocId
  | [] => []
  | aid :: rest =>
    let here :=
      match findAllocation aid m.allocations with
      | none => []
      | some a => allocIdsInBytes a.bytes
    here ++ oneStepReachIds m rest

/-- Fuel-bounded transitive provenance closure `Reach*(seeds)` in `m`. -/
noncomputable def reachStar (fuel : Nat) (m : MemoryState)
    (seeds : List AllocId) : List AllocId :=
  @Nat.rec (fun _ => List AllocId → List AllocId)
    (fun acc => acc)
    (fun _ ih acc =>
      let next := dedupAppendAllocIds acc (oneStepReachIds m acc)
      ih next)
    fuel seeds

/-! ## 2. Conservative Frame and `Contained` Judgment -/

/-- Allocation `aid` exists in `m.allocations` and lies outside both `Pre` and
`Reach*(args ∪ Pre)` (computed to exact transitive closure at fuel
`m.allocations.length`, covering both `Reach*(args)` and escaped allocations
`Esc`), so fresh callee-created allocations absent from `m.allocations` return
`false`. -/
noncomputable def isUnescapedCallerAlloc (m : MemoryState)
    (preIds : List AllocId) (args : List Val) (aid : AllocId) : Bool :=
  let reachable :=
    reachStar m.allocations.length m (allocIdsInValList args ++ preIds)
  (findAllocation aid m.allocations).isSome &&
    !memAllocId aid preIds && !memAllocId aid reachable

/-- Every unescaped caller-created allocation in `memAtCall` (neither in `Pre`
nor reachable from `args` or `Pre`) is byte-identical in `memPost`. -/
def FramePreserved (preIds : List AllocId)
    (args : List Val) (memAtCall memPost : MemoryState) : Prop :=
  ∀ a : Allocation,
    a ∈ memAtCall.allocations →
    isUnescapedCallerAlloc memAtCall preIds args a.allocId = true →
    findAllocation a.allocId memPost.allocations = some a

/-- Monotonicity and freshness of allocation IDs across an unknown safe call:
`Trusted.MirSemantics.maxAllocId` does not decrease, every existing allocation
ID in `memPre` remains tracked in `memPost`, and every newly created allocation
in `memPost` has `allocId ≥ memPre.nextAllocId` (excluding reserved ID `1`, gap
IDs below `memPre.nextAllocId`, and dangling provenance IDs stored in caller
bytes). -/
def AllocsMonotonic (memPre memPost : MemoryState) : Prop :=
  Trusted.MirSemantics.maxAllocId memPre.allocations ≤
    Trusted.MirSemantics.maxAllocId memPost.allocations ∧
  (∀ a : Allocation,
    a ∈ memPre.allocations →
    ∃ a' : Allocation,
      findAllocation a.allocId memPost.allocations = some a') ∧
  (∀ a' : Allocation,
    a' ∈ memPost.allocations →
    findAllocation a'.allocId memPre.allocations = none →
    memPre.nextAllocId ≤ a'.allocId)

/-- Post-call `UnknownSafeCall` summary over `preIds`, `args`, `memAtCall`,
`retTy`, and `out`, enforcing frame preservation, allocation monotonicity and
freshness (including past any dangling provenance carried in `args`, matching
`entryMemoryForArgsV2`), `validCallerMemory` preservation, return value
validity/disjointness, and provenance confinement (no unescaped caller-owned
allocation becomes reachable via `rout.ret` or `args`/`Pre`). -/
def UnknownSafeCallPost (preIds : List AllocId)
    (args : List Val) (memAtCall : MemoryState) (retTy : MirTy)
    (out : TerminalOut) : Prop :=
  match out with
  | .returned rout =>
    let memPost := entryMemoryWithCaller rout.callerMem
    FramePreserved preIds args memAtCall memPost ∧
    AllocsMonotonic memAtCall memPost ∧
    (∀ a' : Allocation,
      a' ∈ memPost.allocations →
      findAllocation a'.allocId memAtCall.allocations = none →
      maxValPtrAllocIdList args < a'.allocId) ∧
    validCallerMemory rout.callerMem = true ∧
    checkValV2 rout.ret retTy = true ∧
    refsValidInMem memPost retTy rout.ret = true ∧
    spansPairwiseDisjoint (valueAccessSpans memPost retTy rout.ret) = true ∧
    (∀ aid : AllocId,
      memAllocId aid
        (reachStar memPost.allocations.length memPost
          (allocIdsInVal rout.ret ++ allocIdsInValList args ++ preIds)) =
        true →
      isUnescapedCallerAlloc memAtCall preIds args aid = false)
  | .aborted cm =>
    let memPost := entryMemoryWithCaller cm
    FramePreserved preIds args memAtCall memPost ∧
    AllocsMonotonic memAtCall memPost ∧
    (∀ a' : Allocation,
      a' ∈ memPost.allocations →
      findAllocation a'.allocId memAtCall.allocations = none →
      maxValPtrAllocIdList args < a'.allocId) ∧
    validCallerMemory cm = true ∧
    (∀ aid : AllocId,
      memAllocId aid
        (reachStar memPost.allocations.length memPost
          (allocIdsInValList args ++ preIds)) = true →
      isUnescapedCallerAlloc memAtCall preIds args aid = false)
  | .unwound _ => False

/-- Containment judgment `Contained p d`: safe (`body.isUnsafe = false`),
statically admitted body `p.bodies[d]` such that every valid entry is
`WellFormedV2` (`SatisfiesPostV2`) and preserves `UnknownSafeCallPost` relative
to any pre-existing allocation set `preIds`. -/
def Contained (p : Program) (d : DefId) : Prop :=
  ∃ body : Body,
    Trusted.MirSemantics.getElem? p.bodies d = some body ∧
    body.isUnsafe = false ∧
    BodyStaticAdmittedV2 p body = true ∧
    ∀ (preIds : List AllocId) (q : Query),
      ValidEntryArgsV2 body q →
      SatisfiesPostV2 (entryProgForBody p d) q (fun out =>
        match Trusted.MirSemantics.getElem? body.locals 0 with
        | some retTy =>
          let paramTys := (body.locals.drop 1).take body.argumentCount
          UnknownSafeCallPost preIds q.args
            (entryMemoryForArgsV2 q.callerMem paramTys q.args) retTy out
        | none => False)

/-! ## 3. Kernel-Checked Canaries -/

/-- Positive canary: overwriting a provenance-carrying caller byte
(`[.init 7 (some 999)]` -> `[.init 0 none]`) preserves `AllocsMonotonic`. -/
theorem canary_allocsMonotonic_prov_overwrite :
    let allocPre : Allocation := {
      allocId := 1
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 (some 999)]
      live := true
    }
    let allocPost : Allocation := {
      allocId := 1
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 0 none]
      live := true
    }
    AllocsMonotonic
      (entryMemoryWithCaller ⟨[allocPre]⟩)
      (entryMemoryWithCaller ⟨[allocPost]⟩) := by
  intro allocPre allocPost
  refine ⟨Nat.le_refl 1, ?_, ?_⟩
  · intro a ha
    change a ∈ [allocPre] at ha
    cases ha with
    | head => exact ⟨allocPost, rfl⟩
    | tail _ hTail => cases hTail
  · intro a' ha' hFresh
    change a' ∈ [allocPost] at ha'
    cases ha' with
    | head =>
      change some allocPre = none at hFresh
      nomatch hFresh
    | tail _ hTail => cases hTail

/-- Negative canary: mutating a fresh caller-created allocation (`allocId = 2`)
that is neither in `Pre` (`[1]`) nor reachable from `args` (`[]`) falsifies
`FramePreserved`. -/
theorem canary_frame_rejects_unescaped_caller_alloc_write :
    let allocPre : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 0 none]
      live := true
    }
    let allocMutated : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 99 none]
      live := true
    }
    let memAtCall : MemoryState :=
      { nextAllocId := 3, allocations := [allocPre] }
    let memPost : MemoryState :=
      { nextAllocId := 3, allocations := [allocMutated] }
    ¬ FramePreserved [1] [] memAtCall memPost := by
  intro allocPre allocMutated memAtCall memPost hFrame
  have hMem : allocPre ∈ memAtCall.allocations := by
    change allocPre ∈ [allocPre]
    exact List.Mem.head []
  have hUnesc :
      isUnescapedCallerAlloc memAtCall [1] [] allocPre.allocId = true :=
    rfl
  have hFind := hFrame allocPre hMem hUnesc
  change some allocMutated = some allocPre at hFind
  injection hFind with hEq
  have hByte : allocMutated.bytes = allocPre.bytes :=
    congrArg Allocation.bytes hEq
  nomatch hByte

/-- Negative canary: `UnknownSafeCallPost` rejects returning a mutable
reference pointing into an unescaped caller-owned allocation (`allocId = 2`),
even when frame, monotonicity, validity, and disjointness all pass. -/
theorem canary_unknownSafeCallPost_rejects_unescaped_ret :
    let alloc2 : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none]
      live := true
    }
    let memAtCall : MemoryState := entryMemoryWithCaller ⟨[alloc2]⟩
    let rout : Out := {
      ret := .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩
      callerMem := ⟨[alloc2]⟩
    }
    ¬ UnknownSafeCallPost [1] [] memAtCall (.ref .mut (.int .i8 false))
      (.returned rout) := by
  intro alloc2 memAtCall rout hPost
  have hConf := hPost.2.2.2.2.2.2.2 2 rfl
  change true = false at hConf
  nomatch hConf

/-- Positive canary: `UnknownSafeCallPost` accepts returning a freshly
allocated `Box<u8>` (`allocId = 3`) absent from `memAtCall.allocations` while
preserving an unescaped caller allocation (`allocId = 2`). -/
theorem canary_unknownSafeCallPost_accepts_fresh_box :
    let allocCaller : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none]
      live := true
    }
    let allocFresh : Allocation := {
      allocId := 3
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 42 none]
      live := true
    }
    let memAtCall : MemoryState := entryMemoryWithCaller ⟨[allocCaller]⟩
    let rout : Out := {
      ret := .boxPtr ⟨some 3, UInt64.ofNat 0, .isize⟩ none
      callerMem := ⟨[allocCaller, allocFresh]⟩
    }
    UnknownSafeCallPost [1] [] memAtCall (.box (.int .i8 false))
      (.returned rout) := by
  intro allocCaller allocFresh memAtCall rout
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro a ha _
    change a ∈ [allocCaller] at ha
    cases ha with
    | head => rfl
    | tail _ hTail => cases hTail
  · refine ⟨by decide, ?_, ?_⟩
    · intro a ha
      change a ∈ [allocCaller] at ha
      cases ha with
      | head => exact ⟨allocCaller, rfl⟩
      | tail _ hTail => cases hTail
    · intro a' ha' hFresh
      change a' ∈ [allocCaller, allocFresh] at ha'
      cases ha' with
      | head =>
        change some allocCaller = none at hFresh
        nomatch hFresh
      | tail _ hTail =>
        cases hTail with
        | head => exact Nat.le_refl 3
        | tail _ hNil => cases hNil
  · intro a' ha' hFresh
    change a' ∈ [allocCaller, allocFresh] at ha'
    cases ha' with
    | head =>
      change some allocCaller = none at hFresh
      nomatch hFresh
    | tail _ hTail =>
      cases hTail with
      | head =>
        change 0 < 3
        decide
      | tail _ hNil => cases hNil
  · intro aid hMem
    change (Nat.beq aid 3 || (Nat.beq aid 1 || false)) = true at hMem
    cases h3 : Nat.beq aid 3 with
    | true =>
      have hEq : aid = 3 := Nat.eq_of_beq_eq_true h3
      subst hEq
      rfl
    | false =>
      rw [h3] at hMem
      cases h1 : Nat.beq aid 1 with
      | true =>
        have hEq : aid = 1 := Nat.eq_of_beq_eq_true h1
        subst hEq
        rfl
      | false =>
        rw [h1] at hMem
        nomatch hMem

/-- Negative canary: `UnknownSafeCallPost` rejects post-call `callerMem` with
duplicate or zero `allocId`s (`validCallerMemory` violation). -/
theorem canary_unknownSafeCallPost_rejects_invalid_callerMem :
    let allocCaller : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none]
      live := true
    }
    let allocZero : Allocation := {
      allocId := 0
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 0 none]
      live := true
    }
    let memAtCall : MemoryState := entryMemoryWithCaller ⟨[allocCaller]⟩
    let routDup : Out := {
      ret := .unit
      callerMem := ⟨[allocCaller, allocCaller]⟩
    }
    let routZero : Out := {
      ret := .unit
      callerMem := ⟨[allocCaller, allocZero]⟩
    }
    ¬ UnknownSafeCallPost [1] [] memAtCall .unit (.returned routDup) ∧
    ¬ UnknownSafeCallPost [1] [] memAtCall .unit (.returned routZero) := by
  intro allocCaller allocZero memAtCall routDup routZero
  refine ⟨?_, ?_⟩
  · intro hPost
    have hValid := hPost.2.2.2.1
    change false = true at hValid
    nomatch hValid
  · intro hPost
    have hValid := hPost.2.2.2.1
    change false = true at hValid
    nomatch hValid

/-- Negative canary: `AllocsMonotonic` rejects fresh callee reuse of reserved
allocation ID `1` (below `memAtCall.nextAllocId = 3`). -/
theorem canary_allocsMonotonic_rejects_reserved_id_1_reuse :
    let allocCaller : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none]
      live := true
    }
    let allocReserved : Allocation := {
      allocId := 1
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 0 none]
      live := true
    }
    let memAtCall : MemoryState := entryMemoryWithCaller ⟨[allocCaller]⟩
    let memPost : MemoryState :=
      entryMemoryWithCaller ⟨[allocCaller, allocReserved]⟩
    ¬ AllocsMonotonic memAtCall memPost := by
  intro allocCaller allocReserved memAtCall memPost hMono
  have hMem : allocReserved ∈ memPost.allocations :=
    List.Mem.tail _ (List.Mem.head _)
  have hGe := hMono.2.2 allocReserved hMem rfl
  change 3 ≤ 1 at hGe
  have hFalse : ¬ (3 ≤ 1) := by decide
  exact hFalse hGe

/-- Negative canary: `AllocsMonotonic` and `UnknownSafeCallPost` reject
resurrecting a dangling provenance ID (`99`), whether stored inside an
unescaped caller allocation or carried in a raw-pointer argument. -/
theorem canary_containment_rejects_dangling_prov_99_resurrection :
    let allocWithProv : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 (some 99)]
      live := true
    }
    let allocPlain : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none]
      live := true
    }
    let alloc99 : Allocation := {
      allocId := 99
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 42 none]
      live := true
    }
    let rawArg : List Val := [.ptr ⟨some 99, UInt64.ofNat 0, .isize⟩]
    let memProv : MemoryState := entryMemoryWithCaller ⟨[allocWithProv]⟩
    let memPlain : MemoryState := entryMemoryWithCaller ⟨[allocPlain]⟩
    let memPostProv : MemoryState :=
      entryMemoryWithCaller ⟨[allocWithProv, alloc99]⟩
    let routArg : Out := {
      ret := .unit
      callerMem := ⟨[allocPlain, alloc99]⟩
    }
    ¬ AllocsMonotonic memProv memPostProv ∧
    ¬ UnknownSafeCallPost [1] rawArg memPlain .unit (.returned routArg) := by
  intro allocWithProv allocPlain alloc99 rawArg memProv memPlain
    memPostProv routArg
  refine ⟨?_, ?_⟩
  · intro hMono
    have hMem : alloc99 ∈ memPostProv.allocations :=
      List.Mem.tail _ (List.Mem.head _)
    have hGe := hMono.2.2 alloc99 hMem rfl
    change 100 ≤ 99 at hGe
    have hFalse : ¬ (100 ≤ 99) := by decide
    exact hFalse hGe
  · intro hPost
    have hMem :
        alloc99 ∈ (entryMemoryWithCaller routArg.callerMem).allocations :=
      List.Mem.tail _ (List.Mem.head _)
    have hGt := hPost.2.2.1 alloc99 hMem rfl
    change 99 < 99 at hGt
    have hFalse : ¬ (99 < 99) := by decide
    exact hFalse hGt

/-- Negative canary: `Contained` rejects a safe, statically admitted body whose
only basic block faults via `TerminatorKind.unreachable`. -/
theorem canary_contained_rejects_unreachable :
    let bodyUnreach : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .unreachable }]
      isUnsafe := false
      identity := "canary_contained_unreach"
    }
    let progUnreach : Program := {
      bodies := [bodyUnreach]
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .unit
      entryDefId := 0
    }
    ¬ Contained progUnreach 0 := by
  intro bodyUnreach progUnreach hCont
  cases hCont with
  | intro body hBody =>
    have hGet := hBody.1
    change some bodyUnreach = some body at hGet
    injection hGet with hEq
    subst hEq
    let q : Query := { args := [], callerMem := ⟨[]⟩ }
    have hValid : ValidEntryArgsV2 bodyUnreach q := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hWf := (hBody.2.2.2 [1] q hValid).1
    have hFault :
        ∃ s₀ : State,
          initStateV2 (entryProgForBody progUnreach 0) q = .ok s₀ ∧
          evalStepV2Choice (entryProgForBody progUnreach 0) 0 s₀ =
            .fault .undefined :=
      ⟨_, rfl, rfl⟩
    cases hFault with
    | intro s₀ hPair =>
      have hReach :
          ReachesResultV2 (entryProgForBody progUnreach 0) q
            (.fault .undefined) := by
        unfold ReachesResultV2
        rw [hPair.1]
        have hVc : ValidChoiceV2 (entryProgForBody progUnreach 0) s₀ 0 := by
          unfold ValidChoiceV2
          cases isFmtWriteStrStepV2 (entryProgForBody progUnreach 0) s₀ with
          | true => exact Or.inl rfl
          | false =>
            cases isFnPtrChoiceStepV2 (entryProgForBody progUnreach 0) s₀ with
            | true => exact Or.inl rfl
            | false => rfl
        exact ⟨s₀, ReachesV2.refl s₀, 0, hVc, hPair.2⟩
      exact hWf.2 .undefined hReach

end Anneal.Generics

end
