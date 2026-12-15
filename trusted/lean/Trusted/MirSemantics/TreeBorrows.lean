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
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.SimpLemmas
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Memory

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Ring-0 Miri Tree Borrows Model (`Trusted.MirSemantics.TreeBorrows`)

Promoted computable Tree Borrows permission, traversal, ranged-segment,
protector, reborrow, `!Unpin` policy, `&dyn Tr` `.cell`/`.frozen` selection,
and per-range `UnsafeCell` freeze-map engine aligned with pinned
`vendor/lean-miri/Miri/TreeBorrows/`
(`c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`: `Permissions`, `LocationState`,
`Traversal`, `NormalTree`, `RangedNormalTree`, `RetagPolicy`, `RetagPipeline`,
`TreeState`, `GlobalState`),
`vendor/lean-miri/Miri/Interpreter/MachineHooks.lean`, and upstream Miri
`src/tools/miri/src/borrow_tracker/tree_borrows/` in `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

All authored definitions are computable, tactic-free, and zero-`._unsafe_rec`
so this module satisfies `TrustedBoundary` Pass-1 inspection under
`-- anneal-trust-tier: candidate:mir_semantics`.
-/

/-- Fuel-bounded structural `Nat.rec` fold helper (avoids `._unsafe_rec`). -/
def natFold {α : Type} (init : α) (step : Nat → α → α) : Nat → α :=
  @Nat.rec (fun _ => α) init (fun n acc => step n acc)

/-- Computable boolean membership check on `List Nat`. -/
def miriNatListMem (x : Nat) (xs : List Nat) : Bool :=
  xs.foldl (fun acc y => acc || Nat.beq x y) false

/-- Computable allocation lookup matching `Trusted.MirSemantics.findAllocation`.
-/
def miriFindAllocation (allocId : AllocId) : List Allocation → Option Allocation
  | [] => none
  | a :: rest => if Nat.beq a.allocId allocId then some a else miriFindAllocation allocId rest

/-- Returns `true` iff `allocId` exists in `allocs` with `live = true`. -/
def miriIsAllocLiveIn (allocId : AllocId) (allocs : List Allocation) : Bool :=
  match miriFindAllocation allocId allocs with | none => false | some a => a.live

/-- Miri 6-state Tree Borrows permission (`Permissions.lean:19-32`). -/
inductive MiriPerm where
  | cell
  | reservedFrz (conflicted : Bool)
  | reservedIM
  | unique
  | frozen
  | disabled

/-- Miri `AccessKind` (`Permissions.lean:35-38`). -/
inductive MiriAccessKind where
  | read
  | write

/-- Miri `AccessRelatedness` (`Permissions.lean:40-45`). -/
inductive MiriRelatedness where
  | localAccess
  | foreignAccess

/-- Miri `IdempotentForeignAccess` (`Permissions.lean:165-169`). -/
inductive MiriSifa where
  | none
  | read
  | write

/-- Shared vs mutable reference kind for `RetagPolicy.selectedPermission`
(`RetagPolicy.lean:22-26`). -/
inductive MiriRefKind where
  | shared
  | mutable

/-- Miri `RetagMode` (`RetagPolicy.lean:14-20`). -/
inductive MiriRetagMode where
  | none
  | default_
  | twoPhase
  | fnEntry
  | raw

-- Re-export `MiriFreezeSpan` and `MiriTypeFacts` (defined in
-- `Trusted.MirAst.Body` so `Body.tbMeta` carries Tree Borrows type metadata
-- directly inside `Trusted.MirAst`) under `Trusted.MirSemantics`.
export Trusted.MirAst (MiriFreezeSpan MiriTypeFacts)

/-- Miri `ChildrenVisitMode` (`Traversal.lean:17-20`). -/
inductive MiriVisitMode where
  | visitChildrenOfAccessed
  | skipChildrenOfAccessed

/-- Per-permission transition outcome (`Permissions.lean:56-60`). -/
inductive MiriPermOutcome where
  | transition (next : MiriPerm)
  | undefinedBehavior
  | impossibleProtectedReservedIM

/-- Tree Borrows transition, reborrow, frame, and coverage errors. -/
inductive MiriTbError where
  | childAccessForbidden (tag : Nat) (perm : MiriPerm)
  | protectedDisabled (tag : Nat) (perm : MiriPerm)
  | impossibleProtectedReservedIM (tag : Nat)
  | invalidLazyState (tag : Nat)
  | nonInitialPerm (tag : Nat) (perm : MiriPerm)
  | duplicateTag (tag : Nat)
  | missingFrame (frameId : Nat)
  | deadOrMissingAlloc (allocId : AllocId)
  | writeToReadOnly (allocId : AllocId)
  | missingTag (tag : Nat)
  | uncoveredRange (allocId : AllocId)
  | duplicateFrame (frameId : Nat)
  | multipleRoots (tag : Nat)

/-- State-retaining Tree Borrows outcome (`LocationState.lean:108-122`). -/
inductive MiriTbResult (α : Type) where
  | ok (val : α)
  | err (partialState : α) (error : MiriTbError)

/-- Returns `true` iff `p` is `.disabled`. -/
def miriPermIsDisabled : MiriPerm → Bool
  | .disabled => true | _ => false

/-- Returns `true` iff `p` is `.frozen`. -/
def miriPermIsFrozen : MiriPerm → Bool
  | .frozen => true | _ => false

/-- Returns `true` iff `p` is `.unique`. -/
def miriPermIsUnique : MiriPerm → Bool
  | .unique => true | _ => false

/-- Returns `true` iff `p` is a valid initial permission
(`Permissions.lean:114-116`). -/
def miriPermIsInitial : MiriPerm → Bool
  | .reservedFrz conflicted => !conflicted | .disabled => false | _ => true

/-- Returns `true` iff `k` is `.read`. -/
def miriKindIsRead : MiriAccessKind → Bool | .read => true | .write => false

/-- Returns `true` iff `r` is `.foreignAccess`. -/
def miriRelIsForeign : MiriRelatedness → Bool
  | .localAccess => false | .foreignAccess => true

/-- Returns `true` iff `m` is `.visitChildrenOfAccessed`. -/
def miriIsVisitChildren : MiriVisitMode → Bool
  | .visitChildrenOfAccessed => true | .skipChildrenOfAccessed => false

/-- Exact 3-arm Miri `Permission.associatedAccess` (`Permissions.lean:268-271`):
- `.cell => none`
- `.unique => some .write`
- `.reservedFrz _`, `.reservedIM`, `.frozen`, `.disabled => some .read`. -/
def miriAssociatedAccess : MiriPerm → Option MiriAccessKind
  | .cell => none | .unique => some .write | _ => some .read

/-- Total order rank on `MiriSifa` (`.none < .read < .write`). -/
def miriSifaRank : MiriSifa → Nat | .none => 0 | .read => 1 | .write => 2

/-- Maps a foreign `MiriAccessKind` to its `MiriSifa` level. -/
def miriSifaFromForeign : MiriAccessKind → MiriSifa | .read => .read | .write => .write

/-- Returns `true` iff `happeningNow ≤ recorded` (`Permissions.lean:227-230`).
-/
def miriSifaCanSkipForeign (recorded happeningNow : MiriSifa) : Bool :=
  Nat.ble (miriSifaRank happeningNow) (miriSifaRank recorded)

/-- Updates SIFA after an access (`Permissions.lean:231-233`). -/
def miriSifaRecordNew (recorded : MiriSifa) (kind : MiriAccessKind) (rel : MiriRelatedness) : MiriSifa :=
  match rel with
  | .localAccess => .none
  | .foreignAccess =>
    let h := miriSifaFromForeign kind
    if Nat.ble (miriSifaRank recorded) (miriSifaRank h) then h else recorded

/-- Weakens `recorded` so it is no stronger than `strongestAllowed`
(`Permissions.lean:235-238`). -/
def miriSifaEnsureNoStrongerThan (recorded strongestAllowed : MiriSifa) : MiriSifa :=
  if Nat.blt (miriSifaRank strongestAllowed) (miriSifaRank recorded) then strongestAllowed else recorded

/-- Exact Miri `Permission.strongestIdempotentForeignAccess`
(`Permissions.lean:299-309`), returning `none` for
`ImpossibleProtectedReservedIM`. -/
def miriStrongestSifa (perm : MiriPerm) (isProtected : Bool) : Option MiriSifa :=
  match perm with
  | .cell => some .write
  | .reservedFrz conflicted =>
    match conflicted with
    | false => if isProtected then some .none else some .read
    | true => some .read
  | .reservedIM => if isProtected then none else some .write
  | .unique => some .none
  | .frozen => some .read
  | .disabled => some .write

/-- Miri `childRead` (`Permissions.lean:62-65`). -/
def miriChildReadPerm (state : MiriPerm) : MiriPermOutcome :=
  match state with
  | .cell => .transition .cell | .reservedFrz c => .transition (.reservedFrz c)
  | .reservedIM => .transition .reservedIM | .unique => .transition .unique
  | .frozen => .transition .frozen | .disabled => .undefinedBehavior

/-- Miri `foreignRead` (`Permissions.lean:67-80`). -/
def miriForeignReadPerm (state : MiriPerm) (isProtected : Bool) : MiriPermOutcome :=
  match state with
  | .cell => .transition .cell | .frozen => .transition .frozen | .disabled => .transition .disabled
  | .reservedFrz c => if isProtected then .transition (.reservedFrz true) else .transition (.reservedFrz c)
  | .reservedIM => if isProtected then .impossibleProtectedReservedIM else .transition .reservedIM
  | .unique =>
    if isProtected then .transition .disabled
    else .transition .frozen

/-- Miri `childWrite` (`Permissions.lean:82-91`). -/
def miriChildWritePerm (state : MiriPerm) (isProtected : Bool) : MiriPermOutcome :=
  match state with
  | .cell => .transition .cell
  | .reservedFrz conflicted =>
    match conflicted with
    | true =>
      if isProtected then .undefinedBehavior
      else .transition .unique
    | false => .transition .unique
  | .reservedIM => .transition .unique
  | .unique => .transition .unique
  | .frozen => .undefinedBehavior
  | .disabled => .undefinedBehavior

/-- Miri `foreignWrite` (`Permissions.lean:93-100`). -/
def miriForeignWritePerm (state : MiriPerm) (isProtected : Bool) : MiriPermOutcome :=
  match state with
  | .cell => .transition .cell
  | .reservedIM => if isProtected then .impossibleProtectedReservedIM else .transition .reservedIM
  | .reservedFrz _ => .transition .disabled | .unique => .transition .disabled
  | .frozen => .transition .disabled | .disabled => .transition .disabled

/-- 4-way permission transition dispatch (`Permissions.lean:102-111`). -/
def miriPerformPermAccess (kind : MiriAccessKind) (rel : MiriRelatedness)
    (old : MiriPerm) (isProtected : Bool) : MiriPermOutcome :=
  match kind with
  | .write =>
    match rel with
    | .foreignAccess => miriForeignWritePerm old isProtected
    | .localAccess => miriChildWritePerm old isProtected
  | .read =>
    match rel with
    | .foreignAccess => miriForeignReadPerm old isProtected
    | .localAccess => miriChildReadPerm old

/-- Per-node state at one allocation byte range (`LocationState.lean:36-40`).
-/
structure MiriLocState where
  perm : MiriPerm
  accessed : Bool
  sifa : MiriSifa

/-- `LocationState.newNonAccessed` (`LocationState.lean:53-58`): rejects
non-initial/non-disabled permissions and lazy `.unique`. -/
def miriNewNonAccessed (tag : Nat) (perm : MiriPerm) (sifa : MiriSifa) :
    Except MiriTbError MiriLocState :=
  if (miriPermIsInitial perm || miriPermIsDisabled perm) && !miriPermIsUnique perm then
    .ok ⟨perm, false, sifa⟩
  else .error (.invalidLazyState tag)

/-- `LocationState.newAccessed` (`LocationState.lean:61-62`). -/
def miriNewAccessed (perm : MiriPerm) (sifa : MiriSifa) : MiriLocState :=
  ⟨perm, true, sifa⟩

/-- Exact `RetagPolicy.selectedPermission` (`RetagPolicy.lean:52-59`). -/
def miriSelectRetagPerm (kind : MiriRefKind)
    (isInsideRange frozen isProtected implicitWrites : Bool) : MiriPerm :=
  match kind with
  | .shared => if frozen then .frozen else .cell
  | .mutable =>
    if implicitWrites && isInsideRange then .unique
    else if isProtected || frozen then .reservedFrz false
    else .reservedIM

/-- `RetagPolicy.create` retag-eligibility check (`RetagPolicy.lean:70-76`):
returns `false` (no-op retag) for `.none` / `.raw`, and for `.mutable` or
`isBox = true` whenever `!(facts.isUnpin && facts.isUnsafeUnpin)` (shared `&T`
is never exempted). -/
def miriShouldRetag (kind : MiriRefKind) (isBox : Bool)
    (mode : MiriRetagMode) (facts : MiriTypeFacts) : Bool :=
  match mode with
  | .none | .raw => false
  | .default_ | .twoPhase | .fnEntry =>
    match kind, isBox with
    | .mutable, _ | _, true => facts.isUnpin && facts.isUnsafeUnpin
    | .shared, false => true

/-- Inside-range initial location state (`RetagPolicy.lean:104-118`,
`TreeState.lean:719-728`). -/
def miriInitialInsideLoc (tag : Nat) (perm : MiriPerm) (isProtected : Bool) :
    Except MiriTbError MiriLocState :=
  match miriPermIsInitial perm with
  | false => .error (.nonInitialPerm tag perm)
  | true =>
    match miriStrongestSifa perm isProtected with
    | none => .error (.impossibleProtectedReservedIM tag)
    | some sifa =>
      match miriAssociatedAccess perm with
      | some _ => .ok (miriNewAccessed perm sifa)
      | none => miriNewNonAccessed tag perm sifa

/-- Outside-range initial location state (`TreeState.lean:691-699`,
`accessed = false`). -/
def miriInitialOutsideLoc (tag : Nat) (outsidePerm : MiriPerm)
    (isProtected : Bool) : Except MiriTbError MiriLocState :=
  match miriPermIsInitial outsidePerm with
  | false => .error (.nonInitialPerm tag outsidePerm)
  | true =>
    match miriStrongestSifa outsidePerm isProtected with
    | none => .error (.impossibleProtectedReservedIM tag)
    | some sifa => miriNewNonAccessed tag outsidePerm sifa

/-- `LocationState.skipIfKnownNoop` (`LocationState.lean:76-88`). -/
def miriSkipIfKnownNoop (st : MiriLocState) (kind : MiriAccessKind) (rel : MiriRelatedness) : Bool :=
  miriRelIsForeign rel &&
    (miriSifaCanSkipForeign st.sifa (miriSifaFromForeign kind) ||
      miriPermIsDisabled st.perm || (miriPermIsFrozen st.perm && miriKindIsRead kind))

/-- `LocationState.performAccess` (`LocationState.lean:128-149`) preceded by
`recordNewAccess` (`NormalTree.lean:77-93`). -/
def miriPerformLocAccess (tag : Nat) (st : MiriLocState)
    (kind : MiriAccessKind) (rel : MiriRelatedness) (isProtected : Bool) :
    MiriTbResult MiriLocState :=
  let recordedSifa := miriSifaRecordNew st.sifa kind rel
  let recordedState : MiriLocState := ⟨st.perm, st.accessed, recordedSifa⟩
  match miriPerformPermAccess kind rel recordedState.perm isProtected with
  | .undefinedBehavior =>
    .err recordedState (.childAccessForbidden tag recordedState.perm)
  | .impossibleProtectedReservedIM =>
    .err recordedState (.impossibleProtectedReservedIM tag)
  | .transition nextPerm =>
    let nextAccessed := recordedState.accessed || !miriRelIsForeign rel
    let nextState : MiriLocState := ⟨nextPerm, nextAccessed, recordedState.sifa⟩
    if isProtected && nextAccessed && miriPermIsDisabled nextPerm then
      .err nextState (.protectedDisabled tag recordedState.perm)
    else
      .ok nextState

/-- Ordered tree topology node (`Traversal.lean:23-26`). -/
structure MiriTopoNode where
  tag : Nat
  parent : Option Nat
  children : List Nat

/-- Tag-to-location-state entry inside a byte segment. -/
structure MiriTagEntry where
  tag : Nat
  loc : MiriLocState

/-- Uniform byte-range segment `[offset, offset + size)` across all tags. -/
structure MiriSegment where
  offset : Nat
  size : Nat
  entries : List MiriTagEntry

/-- Scheduled traversal event `(tag, relatedness)`. -/
structure MiriTraversalEvent where
  tag : Nat
  rel : MiriRelatedness

/-- Call-frame protector registration list in forward registration order. -/
structure MiriFrameProtectors where
  frameId : Nat
  protectedTags : List (AllocId × Nat)

/-- Per-allocation borrow tree (`tree` topology + disjoint positive-size
`segments`). -/
structure MiriAllocTree where
  allocId : AllocId
  tree : List MiriTopoNode
  segments : List MiriSegment

/-- Whole-machine Tree Borrows state (`frames` + per-allocation trees). -/
structure MiriTbState where
  frames : List MiriFrameProtectors
  allocTrees : List MiriAllocTree

/-- Looks up a topology node by `tag`. -/
def miriFindTopoNode? (tag : Nat) (tree : List MiriTopoNode) : Option MiriTopoNode :=
  tree.foldl (fun acc n => if Nat.beq n.tag tag then some n else acc) none

/-- Returns the ordered child tags of `tag` in `tree`. -/
def miriChildrenOfTag (tag : Nat) (tree : List MiriTopoNode) : List Nat :=
  match miriFindTopoNode? tag tree with | none => [] | some n => n.children

/-- Appends `newTag` as a child of `parentTag` in `tree`. -/
def miriInsertChildTopo (tree : List MiriTopoNode) (parentTag newTag : Nat) : List MiriTopoNode :=
  let updated := tree.map (fun n =>
    if Nat.beq n.tag parentTag then
      { tag := n.tag, parent := n.parent, children := n.children ++ [newTag] }
    else n)
  updated ++ [{ tag := newTag, parent := some parentTag, children := [] }]

/-- `TraversalTree.ancestorPath` (`Traversal.lean:45-52`):
`[startTag, parent, ..., root]`. -/
def miriAncestorPath (tree : List MiriTopoNode) (startTag : Nat) : List Nat :=
  let pair := natFold ([], some startTag) (fun _ acc =>
    match acc.2 with
    | none => acc
    | some cur =>
      match miriFindTopoNode? cur tree with
      | none => (cur :: acc.1, none) | some n => (cur :: acc.1, n.parent)) tree.length
  let fullRev := match pair.2 with | none => pair.1 | some rem => rem :: pair.1
  fullRev.reverse

/-- Filters out an optional tag `skip?` from `xs`, preserving list order. -/
def filterOutOpt (skip? : Option Nat) (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x =>
    match skip? with
    | none => acc ++ [x] | some s => if Nat.beq x s then acc else acc ++ [x]) []

/-- `TraversalTree.initialForeignRoots` (`Traversal.lean:70-85`). -/
def miriInitialForeignRoots (tree : List MiriTopoNode) (path : List Nat)
    (mode : MiriVisitMode) : List Nat :=
  let triple := path.foldl (fun (st : List Nat × Option Nat × Bool) current =>
    let shouldVisitChildren := (!st.2.2) || miriIsVisitChildren mode
    let siblings :=
      if shouldVisitChildren then filterOutOpt st.2.1 (miriChildrenOfTag current tree).reverse
      else []
    (st.1 ++ siblings, some current, false)) ([], none, true)
  triple.1

/-- `NormalTreeState.skippedForeignNodes` (`NormalTree.lean:62-69`). -/
def miriSkippedForeignNodes (seg : MiriSegment) (kind : MiriAccessKind) : List Nat :=
  seg.entries.foldl (fun acc e =>
    if miriSkipIfKnownNoop e.loc kind .foreignAccess then acc ++ [e.tag] else acc) []

/-- `TraversalTree.foreignPostorder` (`Traversal.lean:89-98`): bottom-up
foreign subtree schedule pruning any node in `skipNodes` and all descendants.
-/
def miriForeignPostorder (tree : List MiriTopoNode) (skipNodes : List Nat)
    (rootTag : Nat) : List MiriTraversalEvent :=
  let stepFn := natFold (fun (_ : Nat) => ([] : List MiriTraversalEvent)) (fun _ recFn idx =>
    if miriNatListMem idx skipNodes then []
    else
      let chEvents := (miriChildrenOfTag idx tree).reverse.foldl (fun acc c => acc ++ recFn c) []
      chEvents ++ [{ tag := idx, rel := .foreignAccess }]) tree.length
  stepFn rootTag

/-- `TraversalTree.traverse` (`Traversal.lean:102-111`):
`localEvents ++ foreignEvents`. -/
def miriTraverseSegmentEvents (tree : List MiriTopoNode) (seg : MiriSegment)
    (startTag : Nat) (kind : MiriAccessKind) (mode : MiriVisitMode) : List MiriTraversalEvent :=
  let path := miriAncestorPath tree startTag
  let localEvents := path.map (fun idx => { tag := idx, rel := .localAccess })
  let skipped := miriSkippedForeignNodes seg kind
  let foreignEvents := (miriInitialForeignRoots tree path mode).foldl
    (fun acc r => acc ++ miriForeignPostorder tree skipped r) []
  localEvents ++ foreignEvents

/-- Looks up a tag entry in a segment. -/
def miriFindTagEntry? (tag : Nat) (entries : List MiriTagEntry) : Option MiriTagEntry :=
  entries.foldl (fun acc e => if Nat.beq e.tag tag then some e else acc) none

/-- Updates or appends `entry` in `entries`. -/
def miriUpsertTagEntry (entry : MiriTagEntry) (entries : List MiriTagEntry) : List MiriTagEntry :=
  let res := entries.foldl (fun (acc : Bool × List MiriTagEntry) e =>
    if Nat.beq e.tag entry.tag then (true, acc.2 ++ [entry]) else (acc.1, acc.2 ++ [e])) (false, [])
  if res.1 then res.2 else res.2 ++ [entry]

/-- Collects all protected tags registered on `allocId` across active `frames`.
-/
def miriProtectedTagsOnAlloc (allocId : AllocId) (frames : List MiriFrameProtectors) : List Nat :=
  frames.foldl (fun acc f =>
    f.protectedTags.foldl (fun acc2 p => if Nat.beq p.1 allocId then acc2 ++ [p.2] else acc2) acc) []

/-- `NormalTreeState.processEvents` (`NormalTree.lean:70-103`). -/
def miriProcessSegmentEvents (protectedOnAlloc : List Nat) (kind : MiriAccessKind)
    (seg : MiriSegment) (events : List MiriTraversalEvent) : MiriTbResult MiriSegment :=
  events.foldl (fun acc ev =>
    match acc with
    | .err partialSeg err => .err partialSeg err
    | .ok curSeg =>
      match miriFindTagEntry? ev.tag curSeg.entries with
      | none => .err curSeg (.missingTag ev.tag)
      | some e =>
        match miriPerformLocAccess ev.tag e.loc kind ev.rel (miriNatListMem ev.tag protectedOnAlloc) with
        | .ok nextLoc => .ok { curSeg with
            entries := miriUpsertTagEntry { tag := ev.tag, loc := nextLoc } curSeg.entries }
        | .err nextLoc err => .err { curSeg with
            entries := miriUpsertTagEntry { tag := ev.tag, loc := nextLoc } curSeg.entries } err) (.ok seg)

/-- Returns `true` iff `tree` has two or more roots (`parent = none`). -/
def miriTreeHasMultipleRoots (tree : List MiriTopoNode) : Bool :=
  Nat.blt 1 (tree.foldl (fun acc n => match n.parent with | none => acc + 1 | some _ => acc) 0)

/-- Single-segment Tree Borrows access (`NormalTree.lean` + `Traversal.lean`).
-/
def miriPerformSegmentAccess (tree : List MiriTopoNode) (protectedOnAlloc : List Nat)
    (accessedTag : Nat) (kind : MiriAccessKind) (mode : MiriVisitMode)
    (seg : MiriSegment) : MiriTbResult MiriSegment :=
  match miriFindTopoNode? accessedTag tree, miriFindTagEntry? accessedTag seg.entries with
  | none, _ | _, none => .err seg (.missingTag accessedTag)
  | some _, some selfEntry =>
    let isSelfProt := miriNatListMem accessedTag protectedOnAlloc
    match miriPerformLocAccess accessedTag selfEntry.loc kind .localAccess isSelfProt with
    | .err nextSelfLoc err => .err { seg with
        entries := miriUpsertTagEntry { tag := accessedTag, loc := nextSelfLoc } seg.entries } err
    | .ok nextSelfLoc =>
      let segAfterSelf : MiriSegment := { seg with
        entries := miriUpsertTagEntry { tag := accessedTag, loc := nextSelfLoc } seg.entries }
      let tailEvents := (miriTraverseSegmentEvents tree seg accessedTag kind mode).drop 1
      match miriProcessSegmentEvents protectedOnAlloc kind segAfterSelf tailEvents with
      | .err partialSeg err => .err partialSeg err
      | .ok segNormal =>
        if miriTreeHasMultipleRoots tree then .err segNormal (.multipleRoots accessedTag) else .ok segNormal

/-- Splits a single segment along `[cutStart, cutEnd)`. -/
def miriSplitOneSegment (cutStart cutEnd : Nat) (seg : MiriSegment) : List MiriSegment :=
  let a := seg.offset
  let b := seg.offset + seg.size
  if Nat.ble cutEnd cutStart || Nat.ble b cutStart || Nat.ble cutEnd a then [seg]
  else
    let midStart := if Nat.ble a cutStart then cutStart else a
    let midEnd := if Nat.ble cutEnd b then cutEnd else b
    let mkSeg (s e : Nat) : List MiriSegment :=
      if Nat.blt s e then [{ offset := s, size := e - s, entries := seg.entries }] else []
    mkSeg a midStart ++ mkSeg midStart midEnd ++ mkSeg midEnd b

/-- Forward byte-range segment splitter preserving segment order. -/
def miriSplitSegmentsAt (off size : Nat) (segs : List MiriSegment) : List MiriSegment :=
  segs.foldl (fun acc seg => acc ++ miriSplitOneSegment off (off + size) seg) []

/-- Returns `true` iff `seg` overlaps `[off, off + size)`. -/
def miriSegmentOverlaps (off size : Nat) (seg : MiriSegment) : Bool :=
  Nat.blt 0 size && Nat.blt 0 seg.size &&
    Nat.blt seg.offset (off + size) && Nat.blt off (seg.offset + seg.size)

/-- Returns `true` iff `[off, off + size)` is contiguously tiled by `segs`. -/
def miriRangeIsCovered (off size : Nat) (segs : List MiriSegment) : Bool :=
  let res := (miriSplitSegmentsAt off size segs).foldl (fun (acc : Nat × Bool) seg =>
    if !acc.2 then acc
    else if miriSegmentOverlaps off size seg then
      if Nat.beq seg.offset (off + acc.1) then (acc.1 + seg.size, true) else (acc.1, false)
    else acc) (0, true)
  res.2 && Nat.beq res.1 size

/-- Looks up an allocation's borrow tree by `allocId`. -/
def miriFindAllocTree? (allocId : AllocId) (trees : List MiriAllocTree) : Option MiriAllocTree :=
  trees.foldl (fun acc t => if Nat.beq t.allocId allocId then some t else acc) none

/-- Replaces an allocation's borrow tree in `trees`. -/
def miriReplaceAllocTree (t' : MiriAllocTree) (trees : List MiriAllocTree) : List MiriAllocTree :=
  trees.map (fun t => if Nat.beq t.allocId t'.allocId then t' else t)

/-- Upserts (replaces or inserts) an allocation's borrow tree in `trees`. -/
def miriUpsertAllocTree (t' : MiriAllocTree) (trees : List MiriAllocTree) : List MiriAllocTree :=
  match miriFindAllocTree? t'.allocId trees with | some _ => miriReplaceAllocTree t' trees | none => trees ++ [t']

/-- Forward ranged Tree Borrows access over `[off, off + size)`
(`RangedNormalTree.lean:84-115`). -/
def miriPerformRangedAccess (st : MiriTbState) (allocId : AllocId)
    (accessedTag off size : Nat) (kind : MiriAccessKind) (mode : MiriVisitMode) :
    MiriTbResult MiriTbState :=
  match miriFindAllocTree? allocId st.allocTrees with
  | none => .err st (.uncoveredRange allocId)
  | some atree =>
    match miriFindTopoNode? accessedTag atree.tree with
    | none => .err st (.missingTag accessedTag)
    | some _ =>
      let prot := miriProtectedTagsOnAlloc allocId st.frames
      let foldRes := (miriSplitSegmentsAt off size atree.segments).foldl
        (fun (acc : List MiriSegment × Nat × Option MiriTbError) seg =>
          match acc.2.2 with
          | some err => (acc.1 ++ [seg], acc.2.1, some err)
          | none =>
            if miriSegmentOverlaps off size seg then
              if !Nat.beq seg.offset (off + acc.2.1) then
                (acc.1 ++ [seg], acc.2.1, some (.uncoveredRange allocId))
              else match miriPerformSegmentAccess atree.tree prot accessedTag kind mode seg with
                | .ok seg' => (acc.1 ++ [seg'], acc.2.1 + seg.size, none)
                | .err partialSeg err => (acc.1 ++ [partialSeg], acc.2.1, some err)
            else (acc.1 ++ [seg], acc.2.1, none)) ([], 0, none)
      let atree' : MiriAllocTree := { allocId := allocId, tree := atree.tree, segments := foldRes.1 }
      let st' : MiriTbState := { frames := st.frames, allocTrees := miriReplaceAllocTree atree' st.allocTrees }
      match foldRes.2.2 with
      | some err => .err st' err
      | none => if Nat.beq foldRes.2.1 size then .ok st' else .err st' (.uncoveredRange allocId)

/-- Weakens ancestor SIFA caches along `ancPath` across `seg`. -/
def miriWeakenSegmentAncestors (ancPath : List Nat) (strongestAllowed : MiriSifa)
    (seg : MiriSegment) : MiriSegment :=
  let entries' := seg.entries.map (fun e =>
    if miriNatListMem e.tag ancPath then
      { e with loc := { e.loc with
          sifa := miriSifaEnsureNoStrongerThan e.loc.sifa strongestAllowed } }
    else e)
  { offset := seg.offset, size := seg.size, entries := entries' }

/-- Looks up a protector frame record by `frameId`. -/
def miriFindFrame? (frameId : Nat) (frames : List MiriFrameProtectors) : Option MiriFrameProtectors :=
  frames.foldl (fun acc f => if Nat.beq f.frameId frameId then some f else acc) none

/-- Validates an optional protector `frameId` against `frames`. -/
def miriCheckFrameOpt (frameIdOpt : Option Nat) (frames : List MiriFrameProtectors) :
    Except MiriTbError Unit :=
  match frameIdOpt with
  | none => .ok ()
  | some fid => match miriFindFrame? fid frames with | none => .error (.missingFrame fid) | some _ => .ok ()

/-- Pushes a new empty protector frame onto `st.frames`, failing closed with
`.duplicateFrame frameId` when `frameId` is already registered. -/
def miriBeginFrame (st : MiriTbState) (frameId : Nat) : MiriTbResult MiriTbState :=
  match miriFindFrame? frameId st.frames with
  | some _ => .err st (.duplicateFrame frameId)
  | none => .ok { frames := { frameId := frameId, protectedTags := [] } :: st.frames, allocTrees := st.allocTrees }

/-- Appends `(allocId, newTag)` to the protected tags of frame `fid` when
`frameIdOpt = some fid`. -/
def miriRegisterProtectorOpt (st : MiriTbState) (frameIdOpt : Option Nat)
    (allocId : AllocId) (newTag : Nat) : MiriTbState :=
  match frameIdOpt with
  | none => st
  | some fid =>
    { frames := st.frames.map (fun f =>
        if Nat.beq f.frameId fid then
          { frameId := f.frameId, protectedTags := f.protectedTags ++ [(allocId, newTag)] }
        else f)
      allocTrees := st.allocTrees }

/-- Registers a fresh root allocation borrow tree with `rootTag` initialized as
`.unique` (accessed) over `[0, allocSize)`. For zero-byte allocations
(`allocSize = 0`), stores an empty segment list (`segments := []`). -/
def miriInitAllocTree (st : MiriTbState) (allocId : AllocId) (rootTag allocSize : Nat) : MiriTbState :=
  let segs := if Nat.beq allocSize 0 then []
    else [{ offset := 0, size := allocSize, entries := [{ tag := rootTag, loc := miriNewAccessed .unique .none }] }]
  let atree : MiriAllocTree :=
    { allocId := allocId, tree := [{ tag := rootTag, parent := none, children := [] }], segments := segs }
  { frames := st.frames, allocTrees := miriUpsertAllocTree atree st.allocTrees }

/-- Per-range initial reborrow entry prepared from a `MiriFreezeSpan`. -/
structure MiriPreparedSpan where
  absOff : Nat
  size : Nat
  perm : MiriPerm
  loc : MiriLocState

/-- Normalize `facts.freezeSpans` into contiguous `[0, size)` freeze spans,
falling back to a single uniform interval using `facts.isFreeze` when
`freezeSpans` is empty. Rejects malformed (zero-gap/non-contiguous) span lists
with `none`. -/
def miriNormalizeFreezeSpans (size : Nat) (facts : MiriTypeFacts) : Option (List MiriFreezeSpan) :=
  if Nat.beq size 0 then some []
  else if facts.freezeSpans.isEmpty then some [{ offset := 0, size := size, frozen := facts.isFreeze }]
  else
    let res := facts.freezeSpans.foldl (fun (acc : Nat × Bool) sp =>
      if !acc.2 then acc
      else if Nat.beq sp.size 0 || !Nat.beq sp.offset acc.1 then (acc.1, false)
      else (acc.1 + sp.size, true)) (0, true)
    if res.2 && Nat.beq res.1 size then some facts.freezeSpans else none

/-- Validate and build initial `MiriPreparedSpan`s across `spans` using
`miriSelectRetagPerm` and `miriInitialInsideLoc`. -/
def miriPrepareInsideSpans (baseOff newTag : Nat) (refKind : MiriRefKind)
    (isProtected implicitWrites : Bool) : List MiriFreezeSpan → Except MiriTbError (List MiriPreparedSpan)
  | [] => .ok []
  | sp :: rest =>
    let perm := miriSelectRetagPerm refKind true sp.frozen isProtected implicitWrites
    match miriInitialInsideLoc newTag perm isProtected with
    | .error err => .error err
    | .ok loc =>
      match miriPrepareInsideSpans baseOff newTag refKind isProtected implicitWrites rest with
      | .error err => .error err
      | .ok tail => .ok ({ absOff := baseOff + sp.offset, size := sp.size, perm := perm, loc := loc } :: tail)

/-- Split `segs` along every boundary of `spans`. -/
def miriSplitSegmentsAll (spans : List MiriPreparedSpan) (segs : List MiriSegment) : List MiriSegment :=
  spans.foldl (fun cur s => miriSplitSegmentsAt s.absOff s.size cur) segs

/-- Compute the minimum SIFA rank across `init` and all `spans`. -/
def miriMinInsideOutsideSifa (init : MiriSifa) (spans : List MiriPreparedSpan) : MiriSifa :=
  spans.foldl (fun acc s => miriSifaEnsureNoStrongerThan acc s.loc.sifa) init

/-- Select the `MiriLocState` for `seg` matching the covering `insideSpan`,
or `outsideLoc` when `seg` lies outside every inside span. -/
def miriSelectChildLocForSeg (seg : MiriSegment) (outsideLoc : MiriLocState) :
    List MiriPreparedSpan → MiriLocState
  | [] => outsideLoc
  | sp :: rest =>
    if miriSegmentOverlaps sp.absOff sp.size seg then sp.loc
    else miriSelectChildLocForSeg seg outsideLoc rest

/-- Execute parent `miriAssociatedAccess` for each inside span in order
(`RetagPipeline.lean:199-247`), halting on the first error with accumulated
partial state. -/
def miriRunInsideParentAccesses (st : MiriTbState) (allocId : AllocId)
    (parentTag : Nat) (isShared : Bool) : List MiriPreparedSpan → MiriTbResult MiriTbState
  | [] => .ok st
  | sp :: rest =>
    let stepRes : MiriTbResult MiriTbState :=
      match Nat.beq sp.size 0 with
      | true => .ok st
      | false =>
        match miriAssociatedAccess sp.perm with
        | none =>
          match miriFindAllocTree? allocId st.allocTrees with
          | none => .err st (.uncoveredRange allocId)
          | some atreeCur =>
            if miriRangeIsCovered sp.absOff sp.size atreeCur.segments then .ok st
            else .err st (.uncoveredRange allocId)
        | some pKind =>
          match !miriKindIsRead pKind && isShared with
          | true => .err st (.writeToReadOnly allocId)
          | false => miriPerformRangedAccess st allocId parentTag sp.absOff sp.size pKind .visitChildrenOfAccessed
    match stepRes with
    | .err partialSt err => .err partialSt err
    | .ok stNext => miriRunInsideParentAccesses stNext allocId parentTag isShared rest

/-- Common child-insertion helper shared by `miriReborrowTag` and
`miriReborrowTagRanged`. -/
def miriReborrowPrepared (mem : MemoryState) (st : MiriTbState)
    (frameIdOpt : Option Nat) (allocId : AllocId) (newTag parentTag : Nat)
    (spans : List MiriPreparedSpan) (outsideLoc : MiriLocState) (size : Nat) :
    MiriTbResult MiriTbState :=
  match miriCheckFrameOpt frameIdOpt st.frames with
  | .error err => .err st err
  | .ok () =>
    let stReg := miriRegisterProtectorOpt st frameIdOpt allocId newTag
    match miriIsAllocLiveIn allocId mem.allocations with
    | false => .err stReg (.deadOrMissingAlloc allocId)
    | true =>
      match miriFindAllocation allocId mem.allocations with
      | none => .err stReg (.deadOrMissingAlloc allocId)
      | some a =>
        match miriFindAllocTree? allocId st.allocTrees with
        | none => .err stReg (.uncoveredRange allocId)
        | some atree0 =>
          match miriFindTopoNode? newTag atree0.tree with
          | some _ => .err stReg (.duplicateTag newTag)
          | none =>
            match miriFindTopoNode? parentTag atree0.tree with
            | none => .err stReg (.missingTag parentTag)
            | some _ =>
              let isShared : Bool := match a.mutability with | .shared => true | .mut => false
              match miriRunInsideParentAccesses stReg allocId parentTag isShared spans with
              | .err partialSt err => .err partialSt err
              | .ok stAfterParent =>
                match miriFindAllocTree? allocId stAfterParent.allocTrees with
                | none => .err stAfterParent (.uncoveredRange allocId)
                | some atree =>
                  let ancPath := miriAncestorPath atree.tree parentTag
                  let tree' := miriInsertChildTopo atree.tree parentTag newTag
                  let minSifa :=
                    if Nat.beq size 0 then outsideLoc.sifa
                    else miriMinInsideOutsideSifa outsideLoc.sifa spans
                  let segs' := (miriSplitSegmentsAll spans atree.segments).map (fun seg =>
                    let wSeg := miriWeakenSegmentAncestors ancPath minSifa seg
                    let childLoc := miriSelectChildLocForSeg seg outsideLoc spans
                    { offset := wSeg.offset, size := wSeg.size,
                      entries := wSeg.entries ++ [{ tag := newTag, loc := childLoc }] })
                  let atree' : MiriAllocTree := { allocId := allocId, tree := tree', segments := segs' }
                  .ok { frames := stAfterParent.frames,
                        allocTrees := miriReplaceAllocTree atree' stAfterParent.allocTrees }

/-- Extract protector presence from `frameIdOpt` as a named helper so
cross-module rewrites share a canonical term instead of fresh match
auxiliaries. -/
def miriIsProtectedOpt : Option Nat → Bool | some _ => true | none => false

/-- Whether retag `mode` agrees with protector presence `isProtected`
(`.fnEntry` iff protected). -/
def miriModeMatchesProt (mode : MiriRetagMode) (isProtected : Bool) : Bool :=
  match mode with | .fnEntry => isProtected | _ => !isProtected

/-- Ranged, type-fact-driven child reborrow supporting per-byte `UnsafeCell`
maps, `!Unpin` no-op exemptions, and `&dyn Tr` `.cell`/`.frozen` selection
(`RetagPolicy.lean` + `RetagPipeline.lean:180-320`).

When `miriShouldRetag refKind isBox mode facts = false` (`!Unpin` `&mut`/`Box`,
or `.raw`/`.none` mode), preserves `parentTag` unchanged by returning
`.ok (st, parentTag)`. Otherwise allocates `newTag` and returns
`.ok (st', newTag)`. -/
def miriReborrowTagRanged (mem : MemoryState) (st : MiriTbState)
    (frameIdOpt : Option Nat) (allocId : AllocId) (newTag parentTag : Nat)
    (refKind : MiriRefKind) (isBox : Bool) (mode : MiriRetagMode)
    (implicitWrites : Bool) (facts : MiriTypeFacts) (off size : Nat) :
    MiriTbResult (MiriTbState × Nat) :=
  if !miriShouldRetag refKind isBox mode facts then .ok (st, parentTag)
  else
    let isProtected := miriIsProtectedOpt frameIdOpt
    if !miriModeMatchesProt mode isProtected then .err (st, newTag) (.uncoveredRange allocId)
    else
      let effImplicitWrites := isProtected && implicitWrites
      match miriNormalizeFreezeSpans size facts with
      | none => .err (st, newTag) (.uncoveredRange allocId)
      | some normSpans =>
        match miriPrepareInsideSpans off newTag refKind isProtected effImplicitWrites normSpans with
        | .error err => .err (st, newTag) err
        | .ok prepSpans =>
          let outsidePerm := miriSelectRetagPerm refKind false facts.isFreeze isProtected effImplicitWrites
          match miriInitialOutsideLoc newTag outsidePerm isProtected with
          | .error err => .err (st, newTag) err
          | .ok outsideLoc =>
            let spansForZero := if Nat.beq size 0 then [] else prepSpans
            match miriReborrowPrepared mem st frameIdOpt allocId newTag parentTag
                spansForZero outsideLoc size with
            | .ok st' => .ok (st', newTag)
            | .err partialSt err => .err (partialSt, newTag) err

/-- Fail-closed `BorrowTree.releaseProtector` (`TreeState.lean:1036-1070`,
`MachineHooks.lean:430-431`). -/
def miriReleaseOneProtector (st : MiriTbState) (allocId : AllocId) (tag : Nat) : MiriTbResult MiriTbState :=
  match miriFindAllocTree? allocId st.allocTrees with
  | none => .err st (.uncoveredRange allocId)
  | some atree =>
    match miriFindTopoNode? tag atree.tree with
    | none => .err st (.missingTag tag)
    | some _ =>
      let prot := miriProtectedTagsOnAlloc allocId st.frames
      let foldRes := atree.segments.foldl (fun (acc : List MiriSegment × Option MiriTbError) seg =>
        match acc.2 with
        | some err => (acc.1 ++ [seg], some err)
        | none =>
          match miriFindTagEntry? tag seg.entries with
          | none => (acc.1 ++ [seg], some (.missingTag tag))
          | some e =>
            match miriAssociatedAccess e.loc.perm with
            | none => (acc.1 ++ [seg], none)
            | some rKind =>
              if e.loc.accessed then
                match miriPerformSegmentAccess atree.tree prot tag rKind .skipChildrenOfAccessed seg with
                | .ok seg' => (acc.1 ++ [seg'], none)
                | .err partialSeg err => (acc.1 ++ [partialSeg], some err)
              else (acc.1 ++ [seg], none)) ([], none)
      let atree' : MiriAllocTree := { allocId := allocId, tree := atree.tree, segments := foldRes.1 }
      let st' : MiriTbState := { frames := st.frames, allocTrees := miriReplaceAllocTree atree' st.allocTrees }
      match foldRes.2 with | none => .ok st' | some err => .err st' err

/-- Forward protector release loop (`MachineHooks.lean:422-445`). -/
def miriReleaseTagListForward (mem : MemoryState) (st : MiriTbState)
    (tags : List (AllocId × Nat)) : MiriTbResult MiriTbState :=
  tags.foldl (fun acc pair =>
    match acc with
    | .err partialSt err => .err partialSt err
    | .ok curSt =>
      match miriFindAllocation pair.1 mem.allocations with
      | none => .err curSt (.deadOrMissingAlloc pair.1)
      | some a => if a.live then miriReleaseOneProtector curSt pair.1 pair.2 else .ok curSt) (.ok st)

/-- `GlobalState.endCall` (`TreeBorrows/GlobalState.lean:146-148`). -/
def miriEndCall (st : MiriTbState) (frameId : Nat) : MiriTbState :=
  let frames' := st.frames.foldl (fun acc f => if Nat.beq f.frameId frameId then acc else acc ++ [f]) []
  { frames := frames', allocTrees := st.allocTrees }

/-- Fail-closed Miri `beforeStackPopWithEnsure` + `endCall`
(`MachineHooks.lean:414-450`). -/
def miriExitCallFrame (mem : MemoryState) (st : MiriTbState) (frameId : Nat) : MiriTbResult MiriTbState :=
  match miriFindFrame? frameId st.frames with
  | none => .err st (.missingFrame frameId)
  | some frame =>
    match miriReleaseTagListForward mem st frame.protectedTags with
    | .err partialSt err => .err partialSt err
    | .ok releasedSt => .ok (miriEndCall releasedSt frameId)

/-! ### Synthetic Tree Borrows Memory Access Extraction (`T3a`)

Pure, tactic-free extraction of the synthetic non-`.cell` memory accesses
performed by Tree Borrows `FnEntry` reborrows (`miriRunInsideParentAccesses`)
and `FnExit` protector releases (`miriExitCallFrame`), so concurrent weak-memory
data-race checking updates `MemoryCellClocks` for protector reads and writes
while emitting `[]` on `.cell` (`UnsafeCell` / `Atomic`) ranges. -/

/-- Synthetic memory access emitted by a Tree Borrows reborrow or protector
release over `[offset, offset + size)` of `allocId`. -/
structure TbMemAccess where
  allocId : AllocId
  offset : Nat
  size : Nat
  kind : MiriAccessKind

/-- Synthetic non-`.cell` parent accesses performed across `spans` on a
reborrow (mirroring `miriRunInsideParentAccesses`): `.cell` spans emit `[]`,
`.unique` spans emit `.write`, and frozen/reserved spans emit `.read`. -/
def tbInsideParentAccesses (allocId : AllocId) :
    List MiriPreparedSpan → List TbMemAccess
  | [] => []
  | sp :: rest =>
    let here : List TbMemAccess :=
      if Nat.beq sp.size 0 then []
      else match miriAssociatedAccess sp.perm with
        | none => []
        | some pKind =>
          [{ allocId := allocId, offset := sp.absOff,
             size := sp.size, kind := pKind }]
    here ++ tbInsideParentAccesses allocId rest

/-- Synthetic non-`.cell` parent accesses performed by `miriReborrowTagRanged`
for a single pointer reborrow (empty when `miriShouldRetag = false`, when
`size = 0`, or on `.cell` spans). -/
def tbReborrowTagRangedAccesses (frameIdOpt : Option Nat) (allocId : AllocId)
    (newTag : Nat) (refKind : MiriRefKind) (isBox : Bool)
    (mode : MiriRetagMode) (implicitWrites : Bool) (facts : MiriTypeFacts)
    (off size : Nat) : List TbMemAccess :=
  if !miriShouldRetag refKind isBox mode facts || Nat.beq size 0 then []
  else
    let isProtected := miriIsProtectedOpt frameIdOpt
    if !miriModeMatchesProt mode isProtected then []
    else
      let effImplicitWrites := isProtected && implicitWrites
      match miriNormalizeFreezeSpans size facts with
      | none => []
      | some normSpans =>
        match miriPrepareInsideSpans off newTag refKind isProtected
            effImplicitWrites normSpans with
        | .error _ => []
        | .ok prepSpans => tbInsideParentAccesses allocId prepSpans

/-- Synthetic non-`.cell` accesses performed by `miriReleaseOneProtector` for
`(allocId, tag)` across all accessed segments of `allocId` (`.cell` segments
always emit `[]`). -/
def tbReleaseOneProtectorAccesses (st : MiriTbState) (allocId : AllocId)
    (tag : Nat) : List TbMemAccess :=
  match miriFindAllocTree? allocId st.allocTrees with
  | none => []
  | some atree =>
    match miriFindTopoNode? tag atree.tree with
    | none => []
    | some _ =>
      atree.segments.foldl (fun acc seg =>
        match miriFindTagEntry? tag seg.entries with
        | none => acc
        | some e =>
          match miriAssociatedAccess e.loc.perm with
          | none => acc
          | some rKind =>
            if e.loc.accessed && !Nat.beq seg.size 0 then
              acc ++ [{ allocId := allocId, offset := seg.offset,
                        size := seg.size, kind := rKind }]
            else acc) []

/-- Synthetic non-`.cell` accesses performed by `miriReleaseTagListForward`
over live allocations in `tags`. -/
def tbReleaseTagListAccesses (mem : MemoryState) (st : MiriTbState)
    (tags : List (AllocId × Nat)) : List TbMemAccess :=
  tags.foldl (fun acc pair =>
    match miriFindAllocation pair.1 mem.allocations with
    | none => acc
    | some a =>
      if a.live then acc ++ tbReleaseOneProtectorAccesses st pair.1 pair.2
      else acc) []

/-- Synthetic non-`.cell` accesses performed by `miriExitCallFrame` when
releasing `frameId`'s `FnEntry` protectors (`FnExit`). -/
def tbExitCallFrameAccesses (mem : MemoryState) (st : MiriTbState)
    (frameId : Nat) : List TbMemAccess :=
  match miriFindFrame? frameId st.frames with
  | none => []
  | some frame => tbReleaseTagListAccesses mem st frame.protectedTags

end Trusted.MirSemantics

end
