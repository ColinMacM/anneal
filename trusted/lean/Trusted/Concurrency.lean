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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.Framework
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics

@[expose] public section

namespace Trusted.Concurrency

open Trusted.MirAst
open Trusted.MirSemantics

/-!
# Core Weak-Memory Concurrency Machine (`Trusted.Concurrency`)

Standalone Ring-0 operational weak-memory foundation (Wave 1, Layer 1
`T1a`–`T1d`):
- `ORC11` + `Op-SC2'` orderings (`Relaxed`/`Acquire`/`Release`/`AcqRel`/`SeqCst`
  and fences, C++20 `P0668R5` + `P0982R1` `MoView`-valued `S`-bounds).
- Quotient-free dense timestamps (`PosDyadic`/`DenseTime`), coherence views
  (`MoView`), `Op-SC2'` `S`-bound views (`sRel`, `sHbCur`, `sHbAcq`, `sHbRel`,
  `sGlobalSc`), and happens-before vector clocks (`HbClock`, `ThreadClockSet`).
- Symmetric per-byte race clocks (`MemoryCellClocks`), atomic word pools, and
  monotone `moHighWater` re-seeding (`(hw, stepRight hw]`).
- Core `ConcurrentState` and `ORC11` + `Op-SC2'` fence/load/store/RMW/CAS
  transitions plus fail-closed stuck-thread step and reachability predicates
  (`ConcStepCore`, `ConcReachesCore`, `ConcAllFinished`).
- Fail-closed `SeqCst` gate (`scGate`, `applyAtomic{Load,Store,Rmw,Cas}Gated`):
  `Op-SC2'` is exact while every atomic access is `SeqCst`; once `SeqCst` is
  mixed with other orderings, a rejection that may stem from tying the
  `SeqCst` order to execution order faults (`.unsupported`) instead of
  silently dropping an RC11-consistent execution.
- Closed concurrent client claim root (`ConcurrentClientClaim`) over a
  thread-count-indexed harness family, with cross-thread entry validity
  (`ValidConcurrentEntryArgsV2`), constructive anti-vacuity
  (`NonVacuousConcurrentEntry`), and an unbridged reference-oracle grade
  (`concurrentMirV2OracleGrade`).
- OS `futex` synchronization (`T2`): per-address `FutexSlot`s holding a
  `(MoView, HbClock)` pair and a FIFO waiter queue, `futex_wait` /
  `futex_wake` transitions (`evalOsSyncConcV2`) with demonic spurious
  wakeups, and the `waitEpisodeDepth` ghost field with the deadlock
  predicates built on it (`IsDeadlockedSubsystem*`, `DeadlockFree*`). There
  is no global futex clock: a wake synchronizes only with waiters of the same
  futex word.

Pure tactic-free kernel definitions: zero `by`, zero `termination_by`, zero
`partial`, zero `sorry`, zero `._unsafe_rec`, and zero `Anneal.*`/`Miri.*`
imports.
-/

/-! ## 1. Shared Identifiers, List Primitives, and `ORC11` Orderings -/

/-- Thread identifier (`0`-based index into `ConcurrentState.threads`). -/
abbrev ThreadId := Nat

/-- Physical byte address `(allocId, byteOffset)` inside `MemoryState`. -/
abbrev AllocAddr := AllocId × Nat

noncomputable def allocAddrBeq (a b : AllocAddr) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2 b.2

/-- Total `0`-based list lookup (structural on `xs`). -/
noncomputable def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Total `0`-based list update (no-op if out of bounds). -/
noncomputable def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, n + 1, val => x :: listSet xs n val

/-- Kind of atomic synchronization operation. -/
inductive AtomicOpKind where
  | load | store | rmw | fence

/-- Valid Rust/C++20 memory-ordering combinations per `AtomicOpKind`. -/
noncomputable def atomicOpValidOrderings : AtomicOpKind → AtomicOrdering → Bool
  | .load, .relaxed | .load, .acquire | .load, .seqCst => true
  | .store, .relaxed | .store, .release | .store, .seqCst => true
  | .rmw, .relaxed | .rmw, .acquire | .rmw, .release
  | .rmw, .acqRel | .rmw, .seqCst => true
  | .fence, .acquire | .fence, .release | .fence, .acqRel | .fence, .seqCst => true
  | _, _ => false

/-- Combined `ORC11` + `Op-SC2'` validity & support (including `.seqCst`). -/
noncomputable def orc11OpAdmitted (op : AtomicOpKind) (ord : AtomicOrdering) : Bool :=
  atomicOpValidOrderings op ord

theorem orc11_admits_seqCst : ∀ op : AtomicOpKind, orc11OpAdmitted op .seqCst = true
  | .load => rfl
  | .store => rfl
  | .rmw => rfl
  | .fence => rfl

/-! ## 2. Countable Dense Timestamps (`DenseTime`), `MoView`, and `HbClock` -/

/-- Positive dyadic timestamps (`left < mid < right`, zero quotients). -/
inductive PosDyadic where
  | mid | left (p : PosDyadic) | right (p : PosDyadic)

/-- Modification-order timestamp with least element `.bot`. -/
inductive DenseTime where
  | bot | pos (p : PosDyadic)

noncomputable def PosDyadic.beq : PosDyadic → PosDyadic → Bool
  | .mid, .mid => true
  | .left a, .left b => PosDyadic.beq a b
  | .right a, .right b => PosDyadic.beq a b
  | _, _ => false

noncomputable def PosDyadic.lt : PosDyadic → PosDyadic → Bool
  | .left a, .left b => PosDyadic.lt a b
  | .left _, .mid | .left _, .right _ | .mid, .right _ => true
  | .right a, .right b => PosDyadic.lt a b
  | _, _ => false

/-- Midpoint witness strictly between `a` and `b` when `PosDyadic.lt a b`. -/
noncomputable def PosDyadic.between : PosDyadic → PosDyadic → PosDyadic
  | .left a, .left b => .left (PosDyadic.between a b)
  | .left a, .mid => .left (.right a)
  | .left _, .right _ => .mid
  | .mid, .right b => .right (.left b)
  | .right a, .right b => .right (PosDyadic.between a b)
  | _, _ => .mid

noncomputable def DenseTime.beq : DenseTime → DenseTime → Bool
  | .bot, .bot => true
  | .pos a, .pos b => PosDyadic.beq a b
  | _, _ => false
noncomputable def DenseTime.lt : DenseTime → DenseTime → Bool
  | .bot, .pos _ => true
  | .pos a, .pos b => PosDyadic.lt a b
  | _, _ => false
noncomputable def DenseTime.le (a b : DenseTime) : Bool := DenseTime.lt a b || DenseTime.beq a b
noncomputable def DenseTime.max (a b : DenseTime) : DenseTime := if DenseTime.lt a b then b else a
/-- Strict right successor (`a < DenseTime.stepRight a`). -/
noncomputable def DenseTime.stepRight : DenseTime → DenseTime
  | .bot => .pos .mid
  | .pos p => .pos (.right p)
/-- Witness strictly between `a` and `b` whenever `DenseTime.lt a b = true`. -/
noncomputable def DenseTime.between : DenseTime → DenseTime → DenseTime
  | .bot, .pos b => .pos (.left b)
  | .pos a, .pos b => .pos (PosDyadic.between a b)
  | _, _ => .bot

/-- Finite association list mapping atomic addresses to observed `DenseTime`
coherence views (absent entries default to `.bot`). -/
abbrev MoView := List (AllocAddr × DenseTime)

noncomputable def moViewGet (v : MoView) (addr : AllocAddr) : DenseTime :=
  match v with
  | [] => .bot
  | (k, t) :: rest =>
    if allocAddrBeq k addr then DenseTime.max t (moViewGet rest addr) else moViewGet rest addr
noncomputable def moViewSet (v : MoView) (addr : AllocAddr) (t : DenseTime) : MoView :=
  match v with
  | [] => [(addr, t)]
  | (k, old) :: rest =>
    if allocAddrBeq k addr then (k, DenseTime.max old t) :: moViewSet rest addr t
    else (k, old) :: moViewSet rest addr t
noncomputable def moViewJoin : MoView → MoView → MoView
  | [], v2 => v2
  | (k, t) :: rest, v2 => moViewJoin rest (moViewSet v2 k t)
noncomputable def moViewLe (v1 v2 : MoView) : Bool :=
  v1.all (fun entry => DenseTime.le entry.2 (moViewGet v2 entry.1))

/-- Thread-indexed happens-before vector clock (absent entries are `0`). -/
abbrev HbClock := List Nat

noncomputable def hbGet (clk : HbClock) (tid : ThreadId) : Nat := (listGet? clk tid).getD 0
/-- Update thread `tid`'s entry in `clk` to `val` (structural on `tid`). -/
noncomputable def hbSet (clk : HbClock) (tid val : Nat) : HbClock :=
  match tid with
  | 0 => match clk with | [] => [val] | _ :: xs => val :: xs
  | n + 1 => match clk with | [] => 0 :: hbSet [] n val | x :: xs => x :: hbSet xs n val
noncomputable def hbJoin : HbClock → HbClock → HbClock
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => Nat.max x y :: hbJoin xs ys
noncomputable def hbLeAux : HbClock → HbClock → Bool
  | [], _ => true
  | x :: xs, [] => Nat.beq x 0 && hbLeAux xs []
  | x :: xs, y :: ys => Nat.ble x y && hbLeAux xs ys
noncomputable def hbLe (c1 c2 : HbClock) : Bool := hbLeAux c1 c2
noncomputable def hbTick (clk : HbClock) (tid : ThreadId) : HbClock :=
  hbSet clk tid (hbGet clk tid + 1)
noncomputable def hbPairLe (pair : ThreadId × Nat) (hbCur : HbClock) : Bool :=
  Nat.ble pair.2 (hbGet hbCur pair.1)

/-- Per-thread happens-before clocks (`hbCur`, `hbFenceAcq`, `hbFenceRel`). -/
structure ThreadClockSet where
  hbCur : HbClock
  hbFenceAcq : HbClock
  hbFenceRel : HbClock

/-- Initial `ThreadClockSet` for `tid` (`hbCur[tid] := 1` > `(0, 0)`). -/
noncomputable def initThreadClockSet (tid : ThreadId) : ThreadClockSet :=
  { hbCur := hbSet [] tid 1, hbFenceAcq := [], hbFenceRel := [] }

/-! ## 3. Symmetric `MemoryCellClocks`, Atomic Pools, and `moHighWater` -/

/-- Per-byte atomic race metadata and active frame `(wordBase, byteSize)`. -/
structure AtomicOpsMeta where
  readVec : HbClock
  writeVec : HbClock
  byteSize : Option Nat
  wordBase : Nat

/-- Symmetric per-byte race clock for non-atomic and atomic accesses. -/
structure MemoryCellClocks where
  naWrite : ThreadId × Nat
  naRead : HbClock
  atomicOps : Option AtomicOpsMeta

noncomputable def MemoryCellClocks.empty : MemoryCellClocks :=
  { naWrite := (0, 0), naRead := [], atomicOps := none }

/-- Half-open modification-order message interval `(fromTs, toTs]`. -/
structure AtomicMsgInterval where
  fromTs : DenseTime
  toTs : DenseTime
  bytes : List AllocByte
  relMoView : MoView
  relHbClock : HbClock
  sRel : MoView

/-- Modification-order message pool for atomic word `[off .. off + size)`. -/
structure AtomicPoolEntry where
  off : Nat
  size : Nat
  msgs : List AtomicMsgInterval

/-- Per-allocation concurrency shadow metadata paired with `MemoryState`.
`moHighWater` stays monotonically non-decreasing per byte even when overlapping
`atomicPools` are cleared by non-atomic writes or mixed-size reframing. -/
structure AllocConcExtra where
  allocId : AllocId
  initCell : MemoryCellClocks
  cellClocks : List (Nat × MemoryCellClocks)
  atomicPools : List AtomicPoolEntry
  moHighWater : List (Nat × DenseTime)

noncomputable def AllocConcExtra.emptyFor (aid : AllocId) : AllocConcExtra :=
  { allocId := aid, initCell := MemoryCellClocks.empty
    cellClocks := [], atomicPools := [], moHighWater := [] }

noncomputable def getCellClock (extra : AllocConcExtra) (b : Nat) : MemoryCellClocks :=
  match extra.cellClocks.find? (fun p => Nat.beq p.1 b) with | some (_, c) => c | none => extra.initCell
noncomputable def setCellClock (extra : AllocConcExtra) (b : Nat) (c : MemoryCellClocks) : AllocConcExtra :=
  { extra with cellClocks := (b, c) :: extra.cellClocks.filter (fun p => !Nat.beq p.1 b) }
noncomputable def getHighWater (extra : AllocConcExtra) (b : Nat) : DenseTime :=
  match extra.moHighWater.find? (fun p => Nat.beq p.1 b) with | some (_, ts) => ts | none => .bot
noncomputable def bumpHighWaterByte (extra : AllocConcExtra) (b : Nat) (ts : DenseTime) : AllocConcExtra :=
  let next := DenseTime.max (getHighWater extra b) ts
  { extra with moHighWater := (b, next) :: extra.moHighWater.filter (fun p => !Nat.beq p.1 b) }

/-- Structurally recursive range fold over `[off .. off + sz)`. -/
noncomputable def natLoop {α : Type} (f : Nat → α → Except FaultKind α) :
    Nat → Nat → α → Except FaultKind α
  | _, 0, st => .ok st
  | off, n + 1, st =>
    match f off st with
    | .error k => .error k
    | .ok st' => natLoop f (off + 1) n st'

noncomputable def rangeOverlaps (off1 sz1 off2 sz2 : Nat) : Bool :=
  Nat.blt 0 sz1 && Nat.blt 0 sz2 &&
    Nat.blt off1 (off2 + sz2) && Nat.blt off2 (off1 + sz1)

/-- Drop pools overlapping `[off .. off + sz)` while keeping `moHighWater`. -/
noncomputable def removeOverlappingPools (extra : AllocConcExtra)
    (off sz : Nat) : AllocConcExtra :=
  { extra with
    atomicPools := extra.atomicPools.filter (fun p => !rangeOverlaps p.off p.size off sz) }

noncomputable def maxHighWaterRange (extra : AllocConcExtra) : Nat → Nat → DenseTime
  | _, 0 => .bot
  | off, n + 1 => DenseTime.max (getHighWater extra off) (maxHighWaterRange extra (off + 1) n)

noncomputable def bumpHighWaterRange (extra : AllocConcExtra) (off sz : Nat)
    (ts : DenseTime) : AllocConcExtra :=
  match sz with
  | 0 => extra
  | n + 1 => bumpHighWaterRange (bumpHighWaterByte extra off ts) (off + 1) n ts

noncomputable def sameAtomicFrame (ao : AtomicOpsMeta) (off sz : Nat) : Bool :=
  match ao.byteSize with
  | some prevSz => Nat.beq prevSz sz && Nat.beq ao.wordBase off
  | none => false

/-- Non-atomic read race check and clock update across `[off .. off + sz)`. -/
noncomputable def applyNaReadRange (tid : ThreadId) (hbCur : HbClock)
    (off sz : Nat) (extra : AllocConcExtra) : Except FaultKind AllocConcExtra :=
  natLoop (fun b ex =>
    let cell := getCellClock ex b
    let atomicWriteOk := match cell.atomicOps with
      | none => true | some ao => hbLe ao.writeVec hbCur
    if !hbPairLe cell.naWrite hbCur || !atomicWriteOk then .error .undefined
    else .ok (setCellClock ex b
      { cell with naRead := hbSet cell.naRead tid (hbGet hbCur tid) }))
    off sz extra

/-- Non-atomic write / dealloc race check across `[off .. off + sz)`, clearing
overlapping atomic pools while preserving `moHighWater`. -/
noncomputable def applyNaWriteRange (tid : ThreadId) (hbCur : HbClock)
    (off sz : Nat) (extra : AllocConcExtra) : Except FaultKind AllocConcExtra :=
  match natLoop (fun b ex =>
    let cell := getCellClock ex b
    let atomicOk := match cell.atomicOps with
      | none => true | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur
    if !hbPairLe cell.naWrite hbCur || !hbLe cell.naRead hbCur || !atomicOk then
      .error .undefined
    else .ok (setCellClock ex b
      { naWrite := (tid, hbGet hbCur tid), naRead := [], atomicOps := none }))
    off sz extra with
  | .error k => .error k
  | .ok ex' => .ok (removeOverlappingPools ex' off sz)

/-- Atomic read race and mixed-size framing check across `[off .. off + sz)`. -/
noncomputable def applyAtomicReadRange (tid : ThreadId) (hbCur : HbClock)
    (off sz : Nat) (extra : AllocConcExtra) : Except FaultKind (AllocConcExtra × Bool) :=
  natLoop (fun b (ex, reframed) =>
    let cell := getCellClock ex b
    if !hbPairLe cell.naWrite hbCur then .error .undefined
    else
      let selfVec := hbSet [] tid (hbGet hbCur tid)
      let freshAo : AtomicOpsMeta :=
        { readVec := selfVec, writeVec := [], byteSize := some sz, wordBase := off }
      match cell.atomicOps with
      | none => .ok (setCellClock ex b { cell with atomicOps := some freshAo }, reframed)
      | some ao =>
        if sameAtomicFrame ao off sz then
          let ao' := { ao with readVec := hbSet ao.readVec tid (hbGet hbCur tid) }
          .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
        else if hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur then
          .ok (setCellClock ex b { cell with atomicOps := some freshAo }, true)
        else if hbLe ao.writeVec hbCur then
          let ao' := { ao with
            readVec := hbSet ao.readVec tid (hbGet hbCur tid), byteSize := none }
          .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
        else .error .undefined)
    off sz (extra, false)

/-- Atomic write/RMW race & mixed-size check across `[off .. off + sz)`. -/
noncomputable def applyAtomicWriteRange (tid : ThreadId) (isRmw : Bool)
    (hbCur : HbClock) (off sz : Nat) (extra : AllocConcExtra) :
    Except FaultKind (AllocConcExtra × Bool) :=
  natLoop (fun b (ex, reframed) =>
    let cell := getCellClock ex b
    if !hbPairLe cell.naWrite hbCur || !hbLe cell.naRead hbCur then .error .undefined
    else
      let selfVec := hbSet [] tid (hbGet hbCur tid)
      let freshAo : AtomicOpsMeta :=
        { readVec := if isRmw then selfVec else [], writeVec := selfVec
          byteSize := some sz, wordBase := off }
      match cell.atomicOps with
      | none => .ok (setCellClock ex b { cell with atomicOps := some freshAo }, reframed)
      | some ao =>
        if sameAtomicFrame ao off sz then
          let ao' := { ao with
            readVec := if isRmw then hbSet ao.readVec tid (hbGet hbCur tid) else ao.readVec
            writeVec := hbSet ao.writeVec tid (hbGet hbCur tid) }
          .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
        else if hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur then
          .ok (setCellClock ex b { cell with atomicOps := some freshAo }, true)
        else .error .undefined)
    off sz (extra, false)

noncomputable def findPool (extra : AllocConcExtra) (off sz : Nat) :
    Option AtomicPoolEntry :=
  extra.atomicPools.find? (fun p => Nat.beq p.off off && Nat.beq p.size sz)

noncomputable def setPool (extra : AllocConcExtra) (entry : AtomicPoolEntry) :
    AllocConcExtra :=
  let rest := extra.atomicPools.filter
    (fun p => !(Nat.beq p.off entry.off && Nat.beq p.size entry.size))
  { extra with atomicPools := entry :: rest }

/-- Ensure an `AtomicPoolEntry` exists for `[off .. off + sz)`, seeding from
`alloc.bytes` at `(hw, stepRight hw]` whenever absent so re-seeded timestamps
stay strictly above all prior modification-order history. -/
noncomputable def ensureSeededPool (alloc : Allocation)
    (extra : AllocConcExtra) (off sz : Nat) : AllocConcExtra × AtomicPoolEntry :=
  match findPool extra off sz with
  | some p => (extra, p)
  | none =>
    let hw := maxHighWaterRange extra off sz
    let seedTo := DenseTime.stepRight hw
    let msg : AtomicMsgInterval :=
      { fromTs := hw, toTs := seedTo, bytes := (alloc.bytes.drop off).take sz
        relMoView := [], relHbClock := [], sRel := [] }
    let pool : AtomicPoolEntry := { off := off, size := sz, msgs := [msg] }
    (bumpHighWaterRange (setPool extra pool) off sz seedTo, pool)

noncomputable def prepareAtomicPool (alloc : Allocation)
    (extra : AllocConcExtra) (reframed : Bool) (off sz : Nat) :
    AllocConcExtra × AtomicPoolEntry :=
  ensureSeededPool alloc (if reframed then removeOverlappingPools extra off sz else extra) off sz

noncomputable def intervalsOverlap (a1 b1 a2 b2 : DenseTime) : Bool :=
  DenseTime.lt a1 b2 && DenseTime.lt a2 b1
noncomputable def disjointFromPool (fromTs toTs : DenseTime) (msgs : List AtomicMsgInterval) : Bool :=
  msgs.all (fun m => !intervalsOverlap fromTs toTs m.fromTs m.toTs)
noncomputable def maxPoolToTs : List AtomicMsgInterval → DenseTime
  | [] => .bot
  | m :: ms => DenseTime.max m.toTs (maxPoolToTs ms)
noncomputable def spliceBytes (orig : List AllocByte) (off : Nat) (rep : List AllocByte) : List AllocByte :=
  orig.take off ++ rep ++ orig.drop (off + rep.length)
noncomputable def updateAllocBytes (m : MemoryState) (aid : AllocId) (off : Nat) (rep : List AllocByte) : MemoryState :=
  { m with allocations := m.allocations.map (fun a =>
      if Nat.beq a.allocId aid then { a with bytes := spliceBytes a.bytes off rep } else a) }
noncomputable def getExtra (extras : List AllocConcExtra) (aid : AllocId) : AllocConcExtra :=
  match extras.find? (fun e => Nat.beq e.allocId aid) with | some e => e | none => AllocConcExtra.emptyFor aid
noncomputable def setExtra (extras : List AllocConcExtra) (ex : AllocConcExtra) : List AllocConcExtra :=
  ex :: extras.filter (fun e => !Nat.beq e.allocId ex.allocId)
noncomputable def syncExtrasWithMem (m : MemoryState) (extras : List AllocConcExtra) : List AllocConcExtra :=
  m.allocations.map (fun a => getExtra extras a.allocId)

inductive MemAccessKind where
  | read | write | dealloc

structure MemAccess where
  kind : MemAccessKind
  allocId : AllocId
  offset : Nat
  size : Nat

/-- Check and record non-atomic accesses against `extras` under `hbCur`. -/
noncomputable def applyMemAccesses (tid : ThreadId) (hbCur : HbClock) :
    List MemAccess → List AllocConcExtra → Except FaultKind (List AllocConcExtra)
  | [], extras => .ok extras
  | acc :: rest, extras =>
    let ex := getExtra extras acc.allocId
    let stepRes := match acc.kind with
      | .read => applyNaReadRange tid hbCur acc.offset acc.size ex
      | .write | .dealloc => applyNaWriteRange tid hbCur acc.offset acc.size ex
    match stepRes with
    | .error k => .error k
    | .ok ex' => applyMemAccesses tid hbCur rest (setExtra extras ex')

/-! ## 4. Core `ConcurrentState` Machine & `ORC11` Transition Primitives -/

/-- Per-futex OS synchronization slot keyed by the address of the futex word.

`moView` and `hbClock` hold the views published by the most recent
`futex_wake` on this address; a waiter woken by that wake joins them into its
own views. `waiters` is the FIFO queue of threads blocked in `futex_wait`.
Slots of distinct addresses never exchange views. -/
structure FutexSlot where
  moView : MoView
  hbClock : HbClock
  waiters : List ThreadId

noncomputable def FutexSlot.empty : FutexSlot :=
  { moView := [], hbClock := [], waiters := [] }

/-- Slot of `addr` in a futex table (absent entries are `FutexSlot.empty`). -/
noncomputable def getFutexSlot :
    List (AllocAddr × FutexSlot) → AllocAddr → FutexSlot
  | [], _ => FutexSlot.empty
  | (k, slot) :: rest, addr =>
    if allocAddrBeq k addr then slot else getFutexSlot rest addr

/-- Replace the slot of `addr` in a futex table (inserting it if absent). -/
noncomputable def setFutexSlot :
    List (AllocAddr × FutexSlot) → AllocAddr → FutexSlot →
    List (AllocAddr × FutexSlot)
  | [], addr, slot => [(addr, slot)]
  | (k, old) :: rest, addr, slot =>
    if allocAddrBeq k addr then (addr, slot) :: rest
    else (k, old) :: setFutexSlot rest addr slot

/-- Thread status. `.waiting addr` is a thread blocked in `futex_wait` on the
futex word at `addr`; its top frame stays at the `.osSync .futexWait`
terminator until a `futex_wake` or a spurious wakeup resumes it. -/
inductive ConcThreadStatus where
  | active
  | waiting (addr : AllocAddr)
  | finished (out : TerminalOut)

/-- Per-thread machine state in `ConcurrentState`.

`scMixed` and `scFenced` are monotone fail-closed `SeqCst` gate flags (see
`scGate`): `scMixed` records that this thread executed a non-`SeqCst` atomic
access, and `scFenced` records that it executed a `SeqCst` fence whose
`sGlobalSc` join exceeded its own `moCur ⊔ moAcq` view.

`waitEpisodeDepth` is ghost bookkeeping read only by the deadlock predicates
(`IsDeadlockedSubsystemWaitEpisode`): no transition or fault depends on it.
It is `some d` from the first time the thread blocks in `futex_wait` with a
call stack of depth `d` until its stack becomes shallower than `d`, so it
stays set across the spurious wakeups and retries of one logical wait. -/
structure ConcThreadState where
  tid : ThreadId
  frames : List FrameState
  moCur : MoView
  moAcq : MoView
  moRel : MoView
  sHbCur : MoView
  sHbAcq : MoView
  sHbRel : MoView
  hbClocks : ThreadClockSet
  status : ConcThreadStatus
  scMixed : Bool
  scFenced : Bool
  -- Settled WM-D2 Ring-0 boundary: `waitEpisodeDepth` is definition-only
  -- ghost bookkeeping for standardized claim vocabulary; operational
  -- transitions and UB checks never branch on it (witnessed by
  -- `waitEpisodeDepth_non_interference` in
  -- `Anneal.WeakMem.VisConeContractProof`).
  waitEpisodeDepth : Option Nat

/-- Core multi-thread weak-memory state combining Profile v2 `MemoryState`
with per-allocation `ORC11` race/pool metadata, per-thread views/clocks,
global `Op-SC2'` `SeqCst` bound `sGlobalSc`, and the per-address futex slots
`futexTable`. -/
structure ConcurrentState where
  mem : MemoryState
  callerMem : CallerMemory
  concExtras : List AllocConcExtra
  threads : List ConcThreadState
  sGlobalSc : MoView
  futexTable : List (AllocAddr × FutexSlot)

/-- Nondeterministic thread-action choice payload for core `ORC11` steps. -/
inductive ConcThreadAction where
  | stepNormal
  | atomicSelect (msgIdx : Nat) (fromTs toTs : DenseTime) (spuriousFail : Bool)

/-- Scheduler step choice: target thread `tid` and action `action`. -/
structure ConcChoice where
  tid : ThreadId
  action : ConcThreadAction

noncomputable def tickThreadHb (th : ConcThreadState) : ConcThreadState :=
  { th with hbClocks := { th.hbClocks with hbCur := hbTick th.hbClocks.hbCur th.tid } }

noncomputable def initConcThreadState (tid : ThreadId)
    (frames : List FrameState) : ConcThreadState :=
  { tid := tid, frames := frames, moCur := [], moAcq := [], moRel := []
    sHbCur := [], sHbAcq := [], sHbRel := []
    hbClocks := initThreadClockSet tid, status := .active
    scMixed := false, scFenced := false, waitEpisodeDepth := none }

noncomputable def initConcThreadsAux : Nat → List (List FrameState) → List ConcThreadState
  | _, [] => []
  | tid, fs :: rest => initConcThreadState tid fs :: initConcThreadsAux (tid + 1) rest

/-- Construct initial `ConcurrentState` from `CallerMemory` and frames. -/
noncomputable def initConcStateCore (cm : CallerMemory)
    (threadFrames : List (List FrameState)) : Except FaultKind ConcurrentState :=
  if !validCallerMemory cm || threadFrames.isEmpty then .error .unsupported
  else
    let mem0 := entryMemoryWithCaller cm
    .ok { mem := mem0, callerMem := cm, concExtras := syncExtrasWithMem mem0 []
          threads := initConcThreadsAux 0 threadFrames, sGlobalSc := []
          futexTable := [] }

noncomputable def lookupLiveAllocRange (m : MemoryState) (aid : AllocId)
    (off sz : Nat) : Option Allocation :=
  match findAllocation aid m.allocations with
  | none => none
  | some alloc => if alloc.live && isInBounds alloc off sz then some alloc else none

/-- Core `ORC11` + `Op-SC2'` hardware fence (`core::sync::atomic::fence`):
rejects `.relaxed` (`.undefined`) and updates `mo`/`sHb`/`hb` views plus
`sGlobalSc` on `.seqCst`. A `.seqCst` fence whose `sGlobalSc` join exceeds the
thread's own `moCur ⊔ moAcq` view sets `scFenced` (see `scGate`). -/
noncomputable def applyFenceOrc11 (ord : AtomicOrdering) (sGlobalSc : MoView)
    (th : ConcThreadState) : Except FaultKind (ConcThreadState × MoView) :=
  match ord with
  | .relaxed => .error .undefined
  | .acquire =>
    .ok ({ th with
      moCur := moViewJoin th.moCur th.moAcq
      sHbCur := moViewJoin th.sHbCur th.sHbAcq
      hbClocks := { th.hbClocks with hbCur := hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq } },
      sGlobalSc)
  | .release =>
    .ok ({ th with
      moRel := th.moCur
      sHbRel := th.sHbCur
      hbClocks := { th.hbClocks with hbFenceRel := th.hbClocks.hbCur } },
      sGlobalSc)
  | .acqRel =>
    let mc := moViewJoin th.moCur th.moAcq
    let sc := moViewJoin th.sHbCur th.sHbAcq
    let hc := hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq
    .ok ({ th with
      moCur := mc, moRel := mc
      sHbCur := sc, sHbRel := sc
      hbClocks := { th.hbClocks with hbCur := hc, hbFenceRel := hc } },
      sGlobalSc)
  | .seqCst =>
    let mc := moViewJoin th.moCur th.moAcq
    let g' := moViewJoin sGlobalSc mc
    let sc := moViewJoin (moViewJoin th.sHbCur th.sHbAcq) g'
    let hc := hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq
    .ok ({ th with
      moCur := g', moRel := g'
      sHbCur := sc, sHbRel := sc
      hbClocks := { th.hbClocks with hbCur := hc, hbFenceRel := hc }
      scFenced := th.scFenced || !moViewLe sGlobalSc mc },
      g')

/-- Core `ORC11` + `Op-SC2'` compiler fence: validates ordering, no
cross-thread sync. -/
noncomputable def applyCompilerFenceOrc11 (ord : AtomicOrdering)
    (th : ConcThreadState) : Except FaultKind ConcThreadState :=
  match ord with
  | .relaxed => .error .undefined
  | .acquire | .release | .acqRel | .seqCst => .ok th

/-- Apply `ORC11` + `Op-SC2'` load view/clock/`sGlobalSc` update after reading
`msg` at `addr`. -/
noncomputable def applyLoadViewUpdate (ord : AtomicOrdering) (addr : AllocAddr)
    (msg : AtomicMsgInterval) (sGlobalSc : MoView) (th : ConcThreadState) :
    ConcThreadState × MoView :=
  let isSc := AtomicOrdering.beq ord .seqCst
  let readsAcq := AtomicOrdering.beq ord .acquire || isSc
  let moCur0 := moViewSet th.moCur addr msg.toTs
  let moAcq' := moViewJoin th.moAcq msg.relMoView
  let hbAcq' := hbJoin th.hbClocks.hbFenceAcq msg.relHbClock
  let sHbAcq' := moViewJoin th.sHbAcq msg.sRel
  let (moCur', hbCur', sHbCur0) :=
    if readsAcq then
      (moViewJoin moCur0 msg.relMoView,
       hbJoin th.hbClocks.hbCur msg.relHbClock,
       moViewJoin th.sHbCur msg.sRel)
    else (moCur0, th.hbClocks.hbCur, th.sHbCur)
  let sHbCur' :=
    if isSc then moViewSet (moViewJoin sHbCur0 sGlobalSc) addr msg.toTs
    else sHbCur0
  let sGlobalSc' :=
    if isSc then moViewSet sGlobalSc addr msg.toTs
    else sGlobalSc
  ({ th with
     moCur := moCur', moAcq := moAcq'
     sHbCur := sHbCur', sHbAcq := sHbAcq'
     hbClocks := { th.hbClocks with hbCur := hbCur', hbFenceAcq := hbAcq' }
     scMixed := th.scMixed || !isSc },
   sGlobalSc')

/-- Append `newMsg` to `pool`, sync flat bytes if MO max, bump high-water. -/
noncomputable def appendAtomicMsg (aid : AllocId) (off sz : Nat)
    (newMsg : AtomicMsgInterval) (mem : MemoryState) (ex : AllocConcExtra)
    (pool : AtomicPoolEntry) : MemoryState × AllocConcExtra :=
  let mem' :=
    if DenseTime.lt (maxPoolToTs pool.msgs) newMsg.toTs then
      updateAllocBytes mem aid off newMsg.bytes
    else mem
  let pool' := { pool with msgs := pool.msgs ++ [newMsg] }
  (mem', bumpHighWaterRange (setPool ex pool') off sz newMsg.toTs)

/-- Commit an `ORC11` + `Op-SC2'` atomic store message `(fromTs, toTs]` at
`ord`. -/
noncomputable def commitAtomicStoreMsg (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (sGlobalSc : MoView) (th : ConcThreadState) :
    MemoryState × AllocConcExtra × ConcThreadState × MoView :=
  let isSc := AtomicOrdering.beq ord .seqCst
  let writesRel := AtomicOrdering.beq ord .release || isSc
  let moCur' := moViewSet th.moCur (aid, off) toTs
  let sGlobalSc' :=
    if isSc then moViewSet sGlobalSc (aid, off) toTs
    else sGlobalSc
  let sHbCur' :=
    if isSc then moViewSet (moViewJoin th.sHbCur sGlobalSc') (aid, off) toTs
    else th.sHbCur
  let (pubMo, pubHb, pubSRel) :=
    if writesRel then (moCur', th.hbClocks.hbCur, sHbCur')
    else (th.moRel, th.hbClocks.hbFenceRel, th.sHbRel)
  let newMsg : AtomicMsgInterval :=
    { fromTs := fromTs, toTs := toTs, bytes := newBytes
      relMoView := pubMo, relHbClock := pubHb, sRel := pubSRel }
  let (mem', ex') := appendAtomicMsg aid off sz newMsg mem ex pool
  (mem', ex',
   { th with moCur := moCur', sHbCur := sHbCur', scMixed := th.scMixed || !isSc },
   sGlobalSc')

/-- Commit an `ORC11` + `Op-SC2'` atomic RMW extending `msg` at
`(msg.toTs, toTs]` with `P0982R1` release-sequence preservation. -/
noncomputable def commitAtomicRmwMsg (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (toTs : DenseTime) (msg : AtomicMsgInterval)
    (newBytes : List AllocByte) (mem : MemoryState) (ex : AllocConcExtra)
    (pool : AtomicPoolEntry) (sGlobalSc : MoView) (th : ConcThreadState) :
    MemoryState × AllocConcExtra × ConcThreadState × MoView :=
  let isSc := AtomicOrdering.beq ord .seqCst
  let readsAcq := AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel || isSc
  let writesRel := AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel || isSc
  let moAcq' := moViewJoin th.moAcq msg.relMoView
  let hbAcq' := hbJoin th.hbClocks.hbFenceAcq msg.relHbClock
  let sHbAcq' := moViewJoin th.sHbAcq msg.sRel
  let moCurRead := if readsAcq then moViewJoin th.moCur msg.relMoView else th.moCur
  let hbCurRead := if readsAcq then hbJoin th.hbClocks.hbCur msg.relHbClock else th.hbClocks.hbCur
  let sHbCurRead := if readsAcq then moViewJoin th.sHbCur msg.sRel else th.sHbCur
  let moCur' := moViewSet moCurRead (aid, off) toTs
  let sGlobalSc' :=
    if isSc then moViewSet sGlobalSc (aid, off) toTs
    else sGlobalSc
  let sHbCur' :=
    if isSc then moViewSet (moViewJoin sHbCurRead sGlobalSc') (aid, off) toTs
    else sHbCurRead
  let relMo' := moViewJoin msg.relMoView (if writesRel then moCur' else th.moRel)
  let relHb' := hbJoin msg.relHbClock (if writesRel then hbCurRead else th.hbClocks.hbFenceRel)
  let sRel' := moViewJoin msg.sRel (if writesRel then sHbCur' else th.sHbRel)
  let newMsg : AtomicMsgInterval :=
    { fromTs := msg.toTs, toTs := toTs, bytes := newBytes
      relMoView := relMo', relHbClock := relHb', sRel := sRel' }
  let (mem', ex') := appendAtomicMsg aid off sz newMsg mem ex pool
  (mem', ex',
   { th with
     moCur := moCur', moAcq := moAcq'
     sHbCur := sHbCur', sHbAcq := sHbAcq'
     hbClocks := { th.hbClocks with hbCur := hbCurRead, hbFenceAcq := hbAcq' }
     scMixed := th.scMixed || !isSc },
   sGlobalSc')

/-- Core `ORC11` + `Op-SC2'` atomic load on `[aid, off .. off + sz)` selecting
`msgIdx`. -/
noncomputable def applyAtomicLoadOrc11 (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz msgIdx : Nat) (s : ConcurrentState)
    (th : ConcThreadState) :
    Option (Except FaultKind (List AllocByte × List AllocConcExtra × ConcThreadState × MoView)) :=
  match ord with
  | .release | .acqRel => some (.error .undefined)
  | .relaxed | .acquire | .seqCst =>
    match lookupLiveAllocRange s.mem aid off sz with
    | none => some (.error .undefined)
    | some alloc =>
      match applyAtomicReadRange tid th.hbClocks.hbCur off sz (getExtra s.concExtras aid) with
      | .error k => some (.error k)
      | .ok (ex1, reframed) =>
        let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
        match listGet? pool.msgs msgIdx with
        | none => none
        | some msg =>
          let scOk :=
            if AtomicOrdering.beq ord .seqCst then
              DenseTime.le (moViewGet s.sGlobalSc (aid, off)) msg.toTs &&
                DenseTime.le (moViewGet th.sHbCur (aid, off)) msg.toTs
            else true
          if !DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs || !scOk then none
          else
            let (th', sGlobalSc') := applyLoadViewUpdate ord (aid, off) msg s.sGlobalSc th
            some (.ok (msg.bytes,
              setExtra s.concExtras (bumpHighWaterRange ex2 off sz msg.toTs),
              th', sGlobalSc'))

/-- Core `ORC11` + `Op-SC2'` atomic store on `[aid, off..off+sz)` at
`(fromTs, toTs]`. -/
noncomputable def applyAtomicStoreOrc11 (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz : Nat) (fromTs toTs : DenseTime)
    (newBytes : List AllocByte) (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind (MemoryState × List AllocConcExtra × ConcThreadState × MoView)) :=
  match ord with
  | .acquire | .acqRel => some (.error .undefined)
  | .relaxed | .release | .seqCst =>
    if !Nat.beq newBytes.length sz then some (.error .unsupported)
    else match lookupLiveAllocRange s.mem aid off sz with
    | none => some (.error .undefined)
    | some alloc =>
      match applyAtomicWriteRange tid false th.hbClocks.hbCur off sz (getExtra s.concExtras aid) with
      | .error k => some (.error k)
      | .ok (ex1, reframed) =>
        let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
        let scOk :=
          if AtomicOrdering.beq ord .seqCst then
            DenseTime.lt (moViewGet s.sGlobalSc (aid, off)) toTs
          else true
        if !DenseTime.lt fromTs toTs || !DenseTime.lt (moViewGet th.moCur (aid, off)) toTs ||
           !disjointFromPool fromTs toTs pool.msgs || !scOk then none
        else
          let (mem', ex3, th', sGlobalSc') :=
            commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th
          some (.ok (mem', setExtra s.concExtras ex3, th', sGlobalSc'))

/-- Core `ORC11` + `Op-SC2'` atomic RMW extending `pool.msgs[msgIdx]` at
`toTs`. -/
noncomputable def applyAtomicRmwOrc11 (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz msgIdx : Nat) (toTs : DenseTime)
    (computeNext : List AllocByte → Except FaultKind (List AllocByte))
    (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (List AllocByte × MemoryState × List AllocConcExtra × ConcThreadState × MoView)) :=
  match lookupLiveAllocRange s.mem aid off sz with
  | none => some (.error .undefined)
  | some alloc =>
    match applyAtomicWriteRange tid true th.hbClocks.hbCur off sz (getExtra s.concExtras aid) with
    | .error k => some (.error k)
    | .ok (ex1, reframed) =>
      let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
      match listGet? pool.msgs msgIdx with
      | none => none
      | some msg =>
        let scOk :=
          if AtomicOrdering.beq ord .seqCst then
            DenseTime.le (moViewGet s.sGlobalSc (aid, off)) msg.toTs &&
              DenseTime.le (moViewGet th.sHbCur (aid, off)) msg.toTs &&
              DenseTime.lt (moViewGet s.sGlobalSc (aid, off)) toTs
          else true
        if !DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs ||
           !DenseTime.lt msg.toTs toTs ||
           !disjointFromPool msg.toTs toTs pool.msgs || !scOk then none
        else match computeNext msg.bytes with
        | .error k => some (.error k)
        | .ok newBytes =>
          if !Nat.beq newBytes.length sz then some (.error .unsupported)
          else
            let (mem', ex3, th', sGlobalSc') :=
              commitAtomicRmwMsg ord aid off sz toTs msg newBytes s.mem ex2 pool s.sGlobalSc th
            some (.ok (msg.bytes, mem', setExtra s.concExtras ex3, th', sGlobalSc'))

/-- Core `ORC11` + `Op-SC2'` atomic compare-exchange (strong when
`isWeak = false`). -/
noncomputable def applyAtomicCasOrc11 (isWeak : Bool) (tid : ThreadId)
    (succOrd failOrd : AtomicOrdering) (aid : AllocId) (off sz msgIdx : Nat)
    (toTs : DenseTime) (spuriousFail : Bool)
    (bytesMatch : List AllocByte → Except FaultKind Bool)
    (newBytes : List AllocByte) (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (Bool × List AllocByte × MemoryState × List AllocConcExtra × ConcThreadState × MoView)) :=
  match failOrd with
  | .release | .acqRel => some (.error .undefined)
  | .relaxed | .acquire | .seqCst =>
    if !Nat.beq newBytes.length sz then some (.error .unsupported)
    else if !isWeak && spuriousFail then none
    else match lookupLiveAllocRange s.mem aid off sz with
    | none => some (.error .undefined)
    | some alloc =>
      let ex0 := getExtra s.concExtras aid
      match applyAtomicReadRange tid th.hbClocks.hbCur off sz ex0 with
      | .error k => some (.error k)
      | .ok (ex1r, reframedR) =>
        let (ex2r, pool) := prepareAtomicPool alloc ex1r reframedR off sz
        match listGet? pool.msgs msgIdx with
        | none => none
        | some msg =>
          if !DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs then none
          else match bytesMatch msg.bytes with
          | .error k => some (.error k)
          | .ok matched =>
            if matched && !spuriousFail then
              let scSuccOk :=
                if AtomicOrdering.beq succOrd .seqCst then
                  DenseTime.le (moViewGet s.sGlobalSc (aid, off)) msg.toTs &&
                    DenseTime.le (moViewGet th.sHbCur (aid, off)) msg.toTs &&
                    DenseTime.lt (moViewGet s.sGlobalSc (aid, off)) toTs
                else true
              if !scSuccOk then none
              else match applyAtomicWriteRange tid true th.hbClocks.hbCur off sz ex2r with
              | .error k => some (.error k)
              | .ok (ex1w, reframedW) =>
                let (ex2w, poolW) := prepareAtomicPool alloc ex1w reframedW off sz
                if !DenseTime.lt msg.toTs toTs ||
                   !disjointFromPool msg.toTs toTs poolW.msgs then none
                else
                  let (mem', ex3, th', sGlobalSc') :=
                    commitAtomicRmwMsg succOrd aid off sz toTs msg newBytes s.mem ex2w poolW s.sGlobalSc th
                  some (.ok (true, msg.bytes, mem', setExtra s.concExtras ex3, th', sGlobalSc'))
            else
              let scFailOk :=
                if AtomicOrdering.beq failOrd .seqCst then
                  DenseTime.le (moViewGet s.sGlobalSc (aid, off)) msg.toTs &&
                    DenseTime.le (moViewGet th.sHbCur (aid, off)) msg.toTs
                else true
              if !scFailOk then none
              else
                let (th', sGlobalSc') := applyLoadViewUpdate failOrd (aid, off) msg s.sGlobalSc th
                some (.ok (false, msg.bytes, s.mem,
                  setExtra s.concExtras (bumpHighWaterRange ex2r off sz msg.toTs),
                  th', sGlobalSc'))

/-! ### Fail-Closed `SeqCst` Gate (`scGate`)

`Op-SC2'` realizes the `SeqCst` total order `S` as the machine's own execution
order (`sGlobalSc`). RC11 only requires `S` to extend `psc`, while execution
order must also extend `po ∪ rf`. For race-free executions whose atomic
accesses are all `SeqCst`, the two orders can be chosen equal (argument
below) and `Op-SC2'` is exact. Once a non-`SeqCst` atomic access
exists, `po ∪ rf ∪ psc` can be cyclic while `psc` is acyclic, and then some
RC11-consistent executions have no execution order in which every `SeqCst`
bound passes. Example (`x = y = 0`):
`T0: x.store(1, SeqCst); y.store(1, Relaxed)` and
`T1: r0 = y.load(Relaxed); r1 = x.load(SeqCst)` may end with
`r0 = 1, r1 = 0` under RC11, yet the core transitions reject the stale
`SeqCst` load.

The gated entry points below (`applyAtomic{Load,Store,Rmw,Cas}Gated`) never
drop such an execution silently. They report `.error .unsupported` whenever a
core rejection may come from the execution-order tie rather than from RC11
coherence:

1. *Mixed `SeqCst` rejection.* Some thread has executed a non-`SeqCst` atomic
   access (`scAnyMixed`), the core transition rejects, and the same
   transition with `SeqCst` demoted to `Acquire`/`Release`/`AcqRel` is not
   rejected. Only a `SeqCst` bound separates the two.
2. *Mixed view-raising `SeqCst` fence.* A `SeqCst` fence has raised a thread's
   `moCur` above its own `moCur ⊔ moAcq` view (`scAnyFenced`), and a
   non-`SeqCst` atomic access has executed or is being attempted. The raised
   view then rejects through the ordinary coherence checks, which the core
   transitions cannot tell apart from RC11 coherence, so every atomic access
   faults.

Why no RC11-consistent execution is dropped (informal; not kernel-checked,
and relative to the `ORC11` machine realizing every race-free execution once
`SeqCst` is demoted): in a race-free execution whose atomic accesses are all
`SeqCst`, every `po ∪ rf` path between `SeqCst` events is a `psc` path, and
every `SeqCst` bound the machine checks follows a `psc` path, so running the
events in a `po ∪ rf ∪ psc` order rejects nothing. For a mixed execution, run
first, in such an order, the events that do not depend through `po ∪ rf` on a
non-`SeqCst` atomic access; they form an all-`SeqCst` execution. Every
remaining event runs after a non-`SeqCst` access. From then on a thread's
coherence views equal the demoted machine's views unless a `SeqCst` fence
raised one, so a rejection is either a `SeqCst` bound (rule 1) or follows a
view-raising fence (rule 2), and both fault.

While every executed atomic access is `SeqCst` the gate is the identity, so
all-`SeqCst` programs keep the exact `Op-SC2'` behavior and never fault here.
The gate never adds a successful transition. It is deliberately coarse: mixed
programs fault on executions that a machine tracking `psc` itself would
accept or reject precisely. -/

/-- Whether any thread has executed a non-`SeqCst` atomic access. -/
noncomputable def scAnyMixed (threads : List ConcThreadState) : Bool :=
  threads.any (fun t => t.scMixed)

/-- Whether any thread has executed a view-raising `SeqCst` fence. -/
noncomputable def scAnyFenced (threads : List ConcThreadState) : Bool :=
  threads.any (fun t => t.scFenced)

/-- Load ordering with `SeqCst` demoted to its `ORC11` strength (`Acquire`). -/
noncomputable def scDemoteLoadOrd : AtomicOrdering → AtomicOrdering
  | .relaxed => .relaxed
  | .release => .release
  | .acquire => .acquire
  | .acqRel => .acqRel
  | .seqCst => .acquire

/-- Store ordering with `SeqCst` demoted to its `ORC11` strength (`Release`). -/
noncomputable def scDemoteStoreOrd : AtomicOrdering → AtomicOrdering
  | .relaxed => .relaxed
  | .release => .release
  | .acquire => .acquire
  | .acqRel => .acqRel
  | .seqCst => .release

/-- RMW ordering with `SeqCst` demoted to its `ORC11` strength (`AcqRel`). -/
noncomputable def scDemoteRmwOrd : AtomicOrdering → AtomicOrdering
  | .relaxed => .relaxed
  | .release => .release
  | .acquire => .acquire
  | .acqRel => .acqRel
  | .seqCst => .acqRel

/-- Fail-closed `SeqCst` gate over a `core` transition result and the result
`demoted` of the same transition with `SeqCst` demoted. -/
noncomputable def scGate {α : Type} (mixed fenced : Bool)
    (core demoted : Option (Except FaultKind α)) : Option (Except FaultKind α) :=
  if mixed && fenced then some (.error .unsupported)
  else match core with
    | some r => some r
    | none => if mixed && demoted.isSome then some (.error .unsupported) else none

/-- Fail-closed `SeqCst`-gated atomic load (`scGate` over
`applyAtomicLoadOrc11`). -/
noncomputable def applyAtomicLoadGated (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz msgIdx : Nat) (s : ConcurrentState)
    (th : ConcThreadState) :
    Option (Except FaultKind (List AllocByte × List AllocConcExtra × ConcThreadState × MoView)) :=
  scGate (scAnyMixed s.threads || th.scMixed || !AtomicOrdering.beq ord .seqCst)
    (scAnyFenced s.threads || th.scFenced)
    (applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th)
    (applyAtomicLoadOrc11 tid (scDemoteLoadOrd ord) aid off sz msgIdx s th)

/-- Fail-closed `SeqCst`-gated atomic store (`scGate` over
`applyAtomicStoreOrc11`). -/
noncomputable def applyAtomicStoreGated (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz : Nat) (fromTs toTs : DenseTime)
    (newBytes : List AllocByte) (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind (MemoryState × List AllocConcExtra × ConcThreadState × MoView)) :=
  scGate (scAnyMixed s.threads || th.scMixed || !AtomicOrdering.beq ord .seqCst)
    (scAnyFenced s.threads || th.scFenced)
    (applyAtomicStoreOrc11 tid ord aid off sz fromTs toTs newBytes s th)
    (applyAtomicStoreOrc11 tid (scDemoteStoreOrd ord) aid off sz fromTs toTs newBytes s th)

/-- Fail-closed `SeqCst`-gated atomic RMW (`scGate` over
`applyAtomicRmwOrc11`). -/
noncomputable def applyAtomicRmwGated (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz msgIdx : Nat) (toTs : DenseTime)
    (computeNext : List AllocByte → Except FaultKind (List AllocByte))
    (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (List AllocByte × MemoryState × List AllocConcExtra × ConcThreadState × MoView)) :=
  scGate (scAnyMixed s.threads || th.scMixed || !AtomicOrdering.beq ord .seqCst)
    (scAnyFenced s.threads || th.scFenced)
    (applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th)
    (applyAtomicRmwOrc11 tid (scDemoteRmwOrd ord) aid off sz msgIdx toTs computeNext s th)

/-- Fail-closed `SeqCst`-gated atomic compare-exchange (`scGate` over
`applyAtomicCasOrc11`). -/
noncomputable def applyAtomicCasGated (isWeak : Bool) (tid : ThreadId)
    (succOrd failOrd : AtomicOrdering) (aid : AllocId) (off sz msgIdx : Nat)
    (toTs : DenseTime) (spuriousFail : Bool)
    (bytesMatch : List AllocByte → Except FaultKind Bool)
    (newBytes : List AllocByte) (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (Bool × List AllocByte × MemoryState × List AllocConcExtra × ConcThreadState × MoView)) :=
  scGate
    (scAnyMixed s.threads || th.scMixed ||
      !(AtomicOrdering.beq succOrd .seqCst && AtomicOrdering.beq failOrd .seqCst))
    (scAnyFenced s.threads || th.scFenced)
    (applyAtomicCasOrc11 isWeak tid succOrd failOrd aid off sz msgIdx toTs spuriousFail
      bytesMatch newBytes s th)
    (applyAtomicCasOrc11 isWeak tid (scDemoteRmwOrd succOrd) (scDemoteLoadOrd failOrd)
      aid off sz msgIdx toTs spuriousFail bytesMatch newBytes s th)

/-! ## 5. Fail-Closed Core Scheduler Step & Reachability Relations -/

/-- Whether thread `tid` has an enabled `ConcThreadAction` at `s`. -/
def HasEnabledConcAction
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (tid : ThreadId) : Prop :=
  ∃ act : ConcThreadAction, (tryStep s ⟨tid, act⟩).isSome = true

/-- Admissible scheduler choice at `s`: either `tryStep` accepts `c`, or an
`.active` thread has zero enabled transitions (failing closed to
`.fault .unsupported`). -/
def ValidConcChoice
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (c : ConcChoice) : Prop :=
  (tryStep s c).isSome = true ∨
  (∃ th, listGet? s.threads c.tid = some th ∧ th.status = .active ∧
    ¬ HasEnabledConcAction tryStep s c.tid ∧ c.action = .stepNormal)

/-- Totalized choice evaluator: maps stuck choices to `.fault .unsupported`. -/
noncomputable def evalConcChoiceCore
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (c : ConcChoice) (s : ConcurrentState) : StepResult ConcurrentState TerminalOut :=
  match tryStep s c with
  | some res => res
  | none => .fault .unsupported

/-- Single-step concurrent relation with fail-closed stuck-thread check. -/
def ConcStepCore
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (res : StepResult ConcurrentState TerminalOut) : Prop :=
  ∃ c : ConcChoice, ValidConcChoice tryStep s c ∧ evalConcChoiceCore tryStep c s = res

/-- All threads in `s` have terminated with outputs `outs` in thread order. -/
def ConcAllFinished (s : ConcurrentState) (outs : List TerminalOut) : Prop :=
  s.threads.map (fun th =>
    match th.status with
    | .finished o => some o
    | .active | .waiting _ => none) = outs.map some

/-- Reflexive-transitive closure of `.step` transitions under `step`. -/
inductive ConcReachesCore
    (step : ConcurrentState → StepResult ConcurrentState TerminalOut → Prop) :
    ConcurrentState → ConcurrentState → Prop where
  | refl (s : ConcurrentState) : ConcReachesCore step s s
  | tail {s₁ s₂ s₃ : ConcurrentState} :
      ConcReachesCore step s₁ s₂ →
      step s₂ (.step s₃) →
      ConcReachesCore step s₁ s₃

/-! ## 6. Non-Atomic Memory Access Collection (`stepAccessesV2`) -/

noncomputable def refValAccessesFold (f : Val → List MemAccess) :
    List Val → List MemAccess
  | [] => []
  | v :: vs => f v ++ refValAccessesFold f vs

mutual
  /-- Non-atomic byte reads performed by `refsValidInMem m ty v`, stopping at
  `.unsafeCell` and `.atomic` subtrees whose interior bytes are opaque. -/
  noncomputable def refValAccesses (m : MemoryState) :
      MirTy → Val → List MemAccess
    | .ref _ (.slice elem), .slicePtr p len =>
      if tyContainsUnsafeCellOrAtomic elem then []
      else
        match p.allocId, layoutOfTyV2 elem with
        | some aid, some lay =>
          [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
             size := len.toNat * lay.size }]
        | _, _ => []
    | .ref _ pt, .ptr p =>
      if tyContainsUnsafeCellOrAtomic pt then []
      else
        match p.allocId, layoutOfTyV2 pt with
        | some aid, some lay =>
          [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
             size := lay.size }]
        | _, _ => []
    | .option inner, .optionVal (some iv) => refValAccesses m inner iv
    | .tuple ts, .tuple vs => refValAccessesList m ts vs
    | .struct_ _ ts, .tuple vs => refValAccessesList m ts vs
    | .array elem _, .array vs => refValAccessesFold (refValAccesses m elem) vs
    | .unsafeCell inner, v => refValAccesses m inner v
    | _, _ => []

  noncomputable def refValAccessesList (m : MemoryState) :
      List MirTy → List Val → List MemAccess
    | [], [] => []
    | t :: ts, v :: vs => refValAccesses m t v ++ refValAccessesList m ts vs
    | _, _ => []
end

noncomputable def localSlotReadAccess (bodyLocals : List MirTy)
    (locals : List LocalSlot) (id : LocalId) : List MemAccess :=
  match Trusted.MirSemantics.getElem? bodyLocals id,
        Trusted.MirSemantics.getElem? locals id with
  | some ty, some (.indirect mp) =>
    match layoutOfTyV2 ty with
    | some lay =>
      [{ kind := .read, allocId := mp.allocId, offset := mp.offset, size := lay.size }]
    | none => []
  | _, _ => []

noncomputable def indexProjReadAccesses (bodyLocals : List MirTy)
    (locals : List LocalSlot) : List ProjectionElem → List MemAccess
  | [] => []
  | .index id :: rest =>
    localSlotReadAccess bodyLocals locals id ++
      indexProjReadAccesses bodyLocals locals rest
  | _ :: rest => indexProjReadAccesses bodyLocals locals rest

noncomputable def loadSlotPtrVal (mem : MemoryState) (ty : MirTy) :
    LocalSlot → Option Val
  | .immediate optV => optV
  | .indirect mp =>
    match loadIndirectV2 mem ty mp with
    | .ok optV => optV
    | .error _ => none
  | _ => none

noncomputable def placeReadAccesses (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place) :
    List MemAccess :=
  let idxReads := indexProjReadAccesses bodyLocals locals place.projection
  let bodyReads :=
    match Trusted.MirSemantics.getElem? bodyLocals place.localId,
          Trusted.MirSemantics.getElem? locals place.localId with
    | some baseTy, some slot =>
      match place.projection with
      | [] => localSlotReadAccess bodyLocals locals place.localId
      | .deref :: rest =>
        let ptrSlotRead := localSlotReadAccess bodyLocals locals place.localId
        let targetRead :=
          match baseTy, loadSlotPtrVal mem baseTy slot with
          | .ref _ (.slice elem), some (.slicePtr p len)
          | .rawPtr _ (.slice elem), some (.slicePtr p len) =>
            match resolveIndexProjsV2 bodyLocals locals mem rest, p.allocId with
            | .ok rest', some aid =>
              match sliceElemAddrV2 mem elem p len.toNat rest' with
              | .ok (leafTy, _, off) =>
                match layoutOfTyV2 leafTy with
                | some lay =>
                  [{ kind := .read, allocId := aid, offset := off, size := lay.size }]
                | none => []
              | .error _ =>
                match layoutOfTyV2 elem with
                | some lay =>
                  [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
                     size := lay.size }]
                | none => []
            | _, _ => []
          | .ref _ pt, some (.ptr p)
          | .rawPtr _ pt, some (.ptr p) =>
            match resolveIndexProjsV2 bodyLocals locals mem rest, p.allocId with
            | .ok [], some aid =>
              match layoutOfTyV2 pt with
              | some lay =>
                [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
                   size := lay.size }]
              | none => []
            | .ok rest', some aid =>
              match projectMemoryLayoutV2 pt rest' with
              | .ok (leafTy, subOff) =>
                match layoutOfTyV2 leafTy with
                | some lay =>
                  [{ kind := .read, allocId := aid
                     offset := p.offsetBytes.toNat + subOff, size := lay.size }]
                | none => []
              | .error _ => []
            | _, _ => []
          | _, _ => []
        ptrSlotRead ++ targetRead
      | projs =>
        match slot with
        | .indirect mp =>
          match resolveIndexProjsV2 bodyLocals locals mem projs with
          | .ok projs' =>
            match projectMemoryLayoutV2 baseTy projs' with
            | .ok (leafTy, subOff) =>
              match layoutOfTyV2 leafTy with
              | some lay =>
                [{ kind := .read, allocId := mp.allocId
                   offset := mp.offset + subOff, size := lay.size }]
              | none => []
            | .error _ => []
          | .error _ => []
        | _ => []
    | _, _ => []
  idxReads ++ bodyReads

noncomputable def operandReadAccesses (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) : Operand → List MemAccess
  | .copy p | .move p => placeReadAccesses bodyLocals locals mem p
  | .constant _ => []

noncomputable def operandsReadAccesses (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) : List Operand → List MemAccess
  | [] => []
  | op :: ops =>
    operandReadAccesses bodyLocals locals mem op ++
      operandsReadAccesses bodyLocals locals mem ops

noncomputable def destReadAndWriteAccesses (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dst : Place) (dstTy : MirTy) :
    List MemAccess :=
  let idxReads := indexProjReadAccesses bodyLocals locals dst.projection
  let ptrReads :=
    match dst.projection with
    | .deref :: _ => localSlotReadAccess bodyLocals locals dst.localId
    | _ => []
  let writes :=
    match resolvePlaceDestV2 bodyLocals locals mem dst dstTy with
    | .error _ => []
    | .ok (.local id) =>
      match Trusted.MirSemantics.getElem? locals id, layoutOfTyV2 dstTy with
      | some (.indirect mp), some lay =>
        [{ kind := .write, allocId := mp.allocId, offset := mp.offset, size := lay.size }]
      | _, _ => []
    | .ok (.localProj id baseTy projs) =>
      match Trusted.MirSemantics.getElem? locals id,
            projectMemoryLayoutV2 baseTy projs with
      | some (.indirect mp), .ok (leafTy, subOff) =>
        match layoutOfTyV2 leafTy with
        | some lay =>
          [{ kind := .write, allocId := mp.allocId
             offset := mp.offset + subOff, size := lay.size }]
        | none => []
      | _, _ => []
    | .ok (.indirectProj leafTy mp subOff)
    | .ok (.indirectProjAt leafTy mp subOff _) =>
      match layoutOfTyV2 leafTy with
      | some lay =>
        [{ kind := .write, allocId := mp.allocId
           offset := mp.offset + subOff, size := lay.size }]
      | none => []
    | .ok (.deref _ lay pv) =>
      match pv.allocId with
      | some aid =>
        [{ kind := .write, allocId := aid, offset := pv.offsetBytes.toNat
           size := lay.size }]
      | none => []
    | .ok (.derefProjected _ _ leafTy subOff pv)
    | .ok (.derefProjectedAt _ _ leafTy subOff _ pv) =>
      match pv.allocId, layoutOfTyV2 leafTy with
      | some aid, some lay =>
        [{ kind := .write, allocId := aid
           offset := pv.offsetBytes.toNat + subOff, size := lay.size }]
      | _, _ => []
    | .ok (.derefSlice leafTy aid off)
    | .ok (.derefSliceAt leafTy aid off _) =>
      match layoutOfTyV2 leafTy with
      | some lay => [{ kind := .write, allocId := aid, offset := off, size := lay.size }]
      | none => []
  idxReads ++ ptrReads ++ writes

noncomputable def rvalueReadAccesses (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy) (rv : Rvalue) :
    List MemAccess :=
  match rv with
  | .use op => operandReadAccesses bodyLocals locals mem op
  | .useRetag op =>
    let baseReads := operandReadAccesses bodyLocals locals mem op
    let retagReads :=
      match evalOperandToSlotV2 bodyLocals locals mem op with
      | .ok (ty, some v, _, _) => refValAccesses mem ty v
      | _ => []
    baseReads ++ retagReads
  | .binaryOp _ lhs rhs =>
    operandReadAccesses bodyLocals locals mem lhs ++
      operandReadAccesses bodyLocals locals mem rhs
  | .unaryOp .ptrMetadata op =>
    let baseReads := operandReadAccesses bodyLocals locals mem op
    let metaReads :=
      match evalOperandToSlotV2 bodyLocals locals mem op with
      | .ok (ty, some v, _, _) => refValAccesses mem ty v
      | _ => []
    baseReads ++ metaReads
  | .unaryOp _ op => operandReadAccesses bodyLocals locals mem op
  | .cast .unsize op _ =>
    let baseReads := operandReadAccesses bodyLocals locals mem op
    let refReads :=
      match evalOperandToSlotV2 bodyLocals locals mem op with
      | .ok (ty, some v, _, _) => refValAccesses mem ty v
      | _ => []
    baseReads ++ refReads
  | .cast _ op _ | .reifyFnPtr _ op _ =>
    operandReadAccesses bodyLocals locals mem op
  | .discriminant p => placeReadAccesses bodyLocals locals mem p
  | .ref reqMut p =>
    let baseReads :=
      match p.projection with
      | .deref :: _ =>
        localSlotReadAccess bodyLocals locals p.localId ++
          indexProjReadAccesses bodyLocals locals p.projection
      | projs => indexProjReadAccesses bodyLocals locals projs
    let refReads :=
      match evalRefRvalueV2 bodyLocals locals mem dstTy reqMut p with
      | .ok (v, _, mem1) => refValAccesses mem1 dstTy v
      | .error _ => []
    baseReads ++ refReads
  | .addressOf _ p | .fakeAddressOf p =>
    match p.projection with
    | .deref :: _ =>
      localSlotReadAccess bodyLocals locals p.localId ++
        indexProjReadAccesses bodyLocals locals p.projection
    | projs => indexProjReadAccesses bodyLocals locals projs
  | .aggregateTuple fs | .aggregateArray _ fs | .aggregateStruct _ fs
  | .aggregateAdtEnum _ _ fs => operandsReadAccesses bodyLocals locals mem fs
  | .repeat_ op _ _ | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateUnion _ _ op =>
    operandReadAccesses bodyLocals locals mem op
  | .aggregateRange _ s e | .aggregateRawPtr _ _ s e =>
    operandReadAccesses bodyLocals locals mem s ++
      operandReadAccesses bodyLocals locals mem e
  | .aggregateOption _ _ (some op) => operandReadAccesses bodyLocals locals mem op
  | .aggregateOption _ _ none | .aggregateOrdering _ | .unsupported => []

noncomputable def deallocateLocalAccess (mem : MemoryState) :
    LocalSlot → List MemAccess
  | .indirect mp =>
    match findAllocation mp.allocId mem.allocations with
    | some a =>
      [{ kind := .dealloc, allocId := mp.allocId, offset := 0
         size := a.bytes.length }]
    | none => []
  | _ => []

noncomputable def deallocateFrameAccesses (mem : MemoryState) :
    List LocalSlot → List MemAccess
  | [] => []
  | s :: rest => deallocateLocalAccess mem s ++ deallocateFrameAccesses mem rest

/-- Whether `op` is a synchronizing atomic operation executed by
`evalAtomicConcCallV2` rather than `evalNonAtomicConcStepV2`. -/
noncomputable def isAtomicCoreOp : CoreCallOp → Bool
  | .atomicLoad _ | .atomicStore _ | .atomicSwap _
  | .atomicCompareExchange _ | .atomicCompareExchangeWeak _
  | .atomicFetchAdd _ | .atomicFetchSub _ | .atomicFetchAnd _
  | .atomicFetchOr _ | .atomicFetchXor _ | .atomicFetchMax _
  | .atomicFetchMin _ | .atomicFence | .atomicCompilerFence => true
  | _ => false

noncomputable def argRefValAccesses (mem : MemoryState) :
    List (MirTy × Val) → List MemAccess
  | [] => []
  | (ty, v) :: rest => refValAccesses mem ty v ++ argRefValAccesses mem rest

noncomputable def nonAtomicCoreOpAccesses (mem : MemoryState) (op : CoreCallOp)
    (argVals : List (MirTy × Val)) : Except FaultKind (List MemAccess) :=
  match op, argVals with
  | .unsafeCellNew _, _ | .unsafeCellIntoInner _, _
  | .unsafeCellGet _, _ | .unsafeCellRawGet _, _
  | .atomicNew _, _ | .atomicIntoInner _, _
  | .atomicAsPtr _, _ | .spinLoop, _
  | .defaultVal _, _ | .unitPartialEq _, _ | .scalarClone _, _
  | .numIsMultipleOf _ _, _ | .numNextMultipleOf _ _, _ | .numDivCeil _ _, _
  | .numCheckedAdd _ _, _ | .numCheckedMul _ _, _ | .numCheckedSub _ _, _
  | .numCheckedShl _ _, _ | .numSaturatingAdd _ _, _ | .numSaturatingSub _ _, _
  | .numSaturatingMul _ _, _ | .numWrappingShl _ _, _ | .numWrappingShr _ _, _
  | .numRotateLeft _ _, _ | .numRotateRight _ _, _
  | .numLeadingZeros _ _, _ | .numCountOnes _ _, _
  | .numTrailingZeros _ _, _ | .numCountZeros _ _, _
  | .numSwapBytes _ _, _ | .numReverseBits _ _, _
  | .numToLe _ _, _ | .numFromLe _ _, _ | .numToBe _ _, _ | .numFromBe _ _, _
  | .numNextPowerOfTwo _ _, _ | .numIsPowerOfTwo _, _
  | .nonZeroGet _ _, _ | .nonZeroNew _ _, _ | .nonZeroNewUnchecked _ _, _
  | .numOverflowingAdd _ _, _ | .numOverflowingSub _ _, _
  | .numOverflowingMul _ _, _
  | .cmpMin _ _, _ | .cmpMax _ _, _ | .cmpClamp _ _, _
  | .usizeUncheckedSub, _ | .memSizeOf _, _ | .memZeroed _, _
  | .intToLeBytes _ _, _ | .intFromLeBytes _ _, _
  | .intToBeBytes _ _, _ | .intFromBeBytes _ _, _
  | .intToNeBytes _ _, _ | .intFromNeBytes _ _, _
  | .arrayEq _ _, _ | .partialEqNe _, _ | .ptrCast _, _
  | .ptrNull _ _, _ | .ptrIsNull _ _, _ | .ptrIsAligned _ _, _
  | .ptrSliceFromRawParts _ _, _ | .nonNullNewUnchecked _, _
  | .manuallyDropNew _, _ | .manuallyDropIntoInner _, _
  | .optionUnwrap _, _ | .optionOkOr _ _, _ | .optionUnwrapOr _, _
  | .intFromInt _ _ _ _, _ | .intFromBool _ _, _
  | .floatAbs _, _ | .floatToBits _, _ | .floatFromBits _, _
  | .floatMin _, _ | .floatMax _, _ | .floatClamp _, _
  | .floatNextDown _, _ | .floatNextUp _, _ | .floatCopysign _, _
  | .tryBranchOption _, _ | .fromResidualOption _, _
  | .tryBranchResult _ _, _ | .fromResidualResult _ _, _
  | .simdSplat _, _ | .simdFromArray _, _ | .simdToArray _, _ =>
    .ok []
  | .unsafeCellGetMut inner, [(.ref .mut (.unsafeCell _), .ptr p)]
  | .atomicGetMut inner, [(.ref .mut (.atomic _), .ptr p)] =>
    if tyContainsUnsafeCellOrAtomic inner then .ok []
    else
      match p.allocId, layoutOfTyV2 inner with
      | some aid, some lay =>
        .ok [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
               size := lay.size }]
      | _, _ => .ok []
  | .resultIsOk _ _, [(.ref _ ty, .ptr p)]
  | .resultIsErr _ _, [(.ref _ ty, .ptr p)]
  | .optionIsSome _, [(.ref _ ty, .ptr p)]
  | .optionIsNone _, [(.ref _ ty, .ptr p)] =>
    match p.allocId, layoutOfTyV2 ty with
    | some aid, some lay =>
      .ok [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
             size := lay.size }]
    | _, _ => .ok []
  | .memReplace ty, [(.ref _ _, .ptr p), _]
  | .optionTake ty, [(.ref _ _, .ptr p)] =>
    match p.allocId, layoutOfTyV2 ty with
    | some aid, some lay =>
      .ok [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
             size := lay.size },
           { kind := .write, allocId := aid, offset := p.offsetBytes.toNat
             size := lay.size }]
    | _, _ => .ok []
  | .ptrRead _ ty, [(.rawPtr _ _, .ptr p)]
  | .ptrReadUnaligned _ ty, [(.rawPtr _ _, .ptr p)] =>
    match p.allocId, layoutOfTyV2 ty with
    | some aid, some lay =>
      .ok [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
             size := lay.size }]
    | _, _ => .ok []
  | .ptrWrite ty, [(.rawPtr _ _, .ptr p), _]
  | .ptrWriteUnaligned ty, [(.rawPtr _ _, .ptr p), _] =>
    match p.allocId, layoutOfTyV2 ty with
    | some aid, some lay =>
      .ok [{ kind := .write, allocId := aid, offset := p.offsetBytes.toNat
             size := lay.size }]
    | _, _ => .ok []
  | .sliceLen, _ | .sliceGetUncheckedRangeTo, _ | .sliceGetUncheckedRangeFrom, _
  | .sliceGetUncheckedRange, _ | .sliceGetUncheckedIndex, _ | .sliceGet _, _
  | .sliceIterNew _, _
  | .sliceIndexRange _ _, _ | .sliceIndexRangeFrom _ _, _
  | .sliceIsEmpty _, _ | .sliceSplitAt _ _, _
  | .sliceAsPtr _, _ | .sliceAsMutPtr _, _
  | .refIntPartialEq _ _ _, _ | .refValPartialEq _ _, _ | .optionPartialEq _ _ _, _ | .structuralArrayEq _ _, _ | .refIntOrdCmp _ _, _ | .refClone _, _
  | .manuallyDropDeref _ _, _ | .strAsBytes, _ =>
    .ok (argRefValAccesses mem argVals)
  | .refSlicePartialEq elem _,
      [(.ref .shared (.ref .shared (.slice _)), .ptr p1),
       (.ref .shared (.ref .shared (.slice _)), .ptr p2)] =>
    let outer := argRefValAccesses mem argVals
    let inner1 := match loadRefPointeeV2 mem (.ref .shared (.slice elem)) p1 with
      | .ok v => refValAccesses mem (.ref .shared (.slice elem)) v
      | .error _ => []
    let inner2 := match loadRefPointeeV2 mem (.ref .shared (.slice elem)) p2 with
      | .ok v => refValAccesses mem (.ref .shared (.slice elem)) v
      | .error _ => []
    .ok (outer ++ inner1 ++ inner2)
  | .refSlicePartialEq _ _, _ =>
    .ok (argRefValAccesses mem argVals)
  | .sliceIterNext elem, [(.ref .mut iterTy, .ptr p)] =>
    let iterAccesses :=
      match p.allocId, layoutOfTyV2 iterTy with
      | some aid, some lay =>
        [{ kind := .read, allocId := aid, offset := p.offsetBytes.toNat
           size := lay.size },
         { kind := .write, allocId := aid, offset := p.offsetBytes.toNat
           size := lay.size }]
      | _, _ => []
    let sliceAccesses :=
      match loadRefPointeeV2 mem iterTy p with
      | .ok (.tuple [.slicePtr sp len]) =>
        refValAccesses mem (.ref .shared (.slice elem)) (.slicePtr sp len)
      | _ => []
    .ok (iterAccesses ++ sliceAccesses)
  | _, _ => .error .unsupported

noncomputable def stepAccessesV2 (p : Program) (body : Body) (frame : FrameState)
    (callerFrames : List FrameState) (mem : MemoryState) :
    Except FaultKind (List MemAccess) :=
  match Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
  | none => .error .unsupported
  | some bb =>
    match Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx with
    | some .nop => .ok []
    | some (.storageLive id) | some (.storageDead id) =>
      match Trusted.MirSemantics.getElem? frame.locals id with
      | some slot => .ok (deallocateLocalAccess mem slot)
      | none => .error .unsupported
    | some (.assign dst rvalue) =>
      match placeStaticTyV2 body.locals dst with
      | none => .error .unsupported
      | some dstTy =>
        .ok (rvalueReadAccesses body.locals frame.locals mem dstTy rvalue ++
             destReadAndWriteAccesses body.locals frame.locals mem dst dstTy)
    | some (.placeMention place) =>
      .ok (indexProjReadAccesses body.locals frame.locals place.projection ++
        match place.projection with
        | .deref :: _ => localSlotReadAccess body.locals frame.locals place.localId
        | _ => [])
    | some (.intrinsicAssume cond) =>
      .ok (operandReadAccesses body.locals frame.locals mem cond)
    | some (.intrinsicCopyNonoverlapping _ _ _ _)
    | some (.setDiscriminant _ _)
    | some .unsupported => .error .unsupported
    | none =>
      if Nat.beq frame.stmtIdx bb.statements.length then
        match bb.terminator with
        | .goto _ | .unreachable | .unwindResume => .ok []
        | .switchInt discr _ =>
          .ok (operandReadAccesses body.locals frame.locals mem discr)
        | .assert cond _ _ _ _ =>
          .ok (operandReadAccesses body.locals frame.locals mem cond)
        | .return_ =>
          let retRead := localSlotReadAccess body.locals frame.locals 0
          let refReads :=
            match Trusted.MirSemantics.getElem? body.locals 0,
                  Trusted.MirSemantics.getElem? frame.locals 0 with
            | some retTy, some slot =>
              match loadSlotPtrVal mem retTy slot with
              | some v => refValAccesses mem retTy v
              | none => []
            | _, _ => []
          let frameDeallocs := deallocateFrameAccesses mem frame.locals
          let callerWrites :=
            match callerFrames, frame.retDst? with
            | caller :: _, some dst =>
              match Trusted.MirSemantics.getElem? p.bodies caller.defId,
                    Trusted.MirSemantics.getElem? body.locals 0 with
              | some cBody, some retTy =>
                destReadAndWriteAccesses cBody.locals caller.locals mem dst retTy
              | _, _ => []
            | _, _ => []
          .ok (retRead ++ refReads ++ callerWrites ++ frameDeallocs)
        | .call _ args dst _ _ | .sysrootCall _ args dst _ _
        | .callNe _ args dst _ _ =>
          let argReads := operandsReadAccesses body.locals frame.locals mem args
          let refReads :=
            match evalArgOperandsV2 body.locals frame.locals mem args with
            | .ok (typedVals, _, mem1) => argRefValAccesses mem1 typedVals
            | .error _ => []
          let dstReads :=
            match placeStaticTyV2 body.locals dst with
            | some dstTy =>
              destReadAndWriteAccesses body.locals frame.locals mem dst dstTy
            | none => []
          .ok (argReads ++ refReads ++ dstReads)
        | .coreCall op args dst _ _ =>
          let argReads := operandsReadAccesses body.locals frame.locals mem args
          let opAccessesRes :=
            match evalArgOperandsV2 body.locals frame.locals mem args with
            | .ok (typedVals, _, mem1) => nonAtomicCoreOpAccesses mem1 op typedVals
            | .error _ => .ok []
          match opAccessesRes with
          | .error k => .error k
          | .ok opAccs =>
            let dstAccs :=
              match placeStaticTyV2 body.locals dst with
              | some dstTy =>
                destReadAndWriteAccesses body.locals frame.locals mem dst dstTy
              | none => []
            .ok (argReads ++ opAccs ++ dstAccs)
        | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
        | .callIndirect _ _ _ _ _ _ | .osSync _ _ _ _ _ | .drop _ _ _
        | .unsupported =>
          .error .unsupported
      else
        .error .unsupported

/-! ## 7. Concurrent Operational Stepping (`evalConcStepV2`, `T1b`) -/

noncomputable def writeCallResultV2 (body : Body) (frame : FrameState)
    (mem : MemoryState) (locals1 : List LocalSlot) (dst : Place) (val : Val)
    (target : Option BasicBlockId) :
    Except FaultKind (FrameState × MemoryState × List MemAccess) :=
  match placeStaticTyV2 body.locals dst, target with
  | some dstTy, some bbNext =>
    if !Nat.blt bbNext body.basicBlocks.length then
      .error .unsupported
    else
      match resolvePlaceDestV2 body.locals locals1 mem dst dstTy with
      | .error k => .error k
      | .ok dest =>
        let accs := destReadAndWriteAccesses body.locals locals1 mem dst dstTy
        match writePlaceDestV2 locals1 mem dest dstTy val with
        | .error k => .error k
        | .ok (locals2, mem2) =>
          .ok ({ frame with blockIdx := bbNext, stmtIdx := 0, locals := locals2 },
               mem2, accs)
  | _, _ => .error .unsupported

noncomputable def finishAtomicConcStepV2 (tid : ThreadId) (body : Body)
    (frame : FrameState) (s : ConcurrentState) (th : ConcThreadState)
    (locals1 : List LocalSlot) (argReadAccs : List MemAccess)
    (dst : Place) (target : Option BasicBlockId) (retVal : Val)
    (memPost : MemoryState) (extrasPost : List AllocConcExtra)
    (thPost : ConcThreadState) (sGlobalScPost : MoView) :
    StepResult ConcurrentState TerminalOut :=
  match applyMemAccesses tid th.hbClocks.hbCur argReadAccs extrasPost with
  | .error k => .fault k
  | .ok ex1 =>
    match writeCallResultV2 body frame memPost locals1 dst retVal target with
    | .error k => .fault k
    | .ok (frame', memFinal, dstAccs) =>
      match applyMemAccesses tid thPost.hbClocks.hbCur dstAccs ex1 with
      | .error k => .fault k
      | .ok ex2 =>
        let thFinal := tickThreadHb { thPost with frames := frame' :: th.frames.drop 1 }
        .step { s with
          mem := memFinal
          concExtras := syncExtrasWithMem memFinal ex2
          threads := listSet s.threads tid thFinal
          sGlobalSc := sGlobalScPost }

/-- Execute one atomic fetch-RMW (`fetch_{add,sub,and,or,xor,max,min}`) step
via `applyAtomicRmwGated` (supporting all `ORC11` + `Op-SC2'` orderings). -/
noncomputable def evalAtomicFetchRmwConc (rmwOp : AtomicRmwBinOp)
    (tid : ThreadId) (body : Body) (frame : FrameState) (s : ConcurrentState)
    (th : ConcThreadState) (act : ConcThreadAction) (locals1 : List LocalSlot)
    (mem1 : MemoryState) (argReadAccs : List MemAccess) (dst : Place)
    (target : Option BasicBlockId) (inner argInner : MirTy) (p : PtrVal)
    (rhsTy : MirTy) (rhsVal ordVal : Val) :
    Option (StepResult ConcurrentState TerminalOut) :=
  match inner, rhsVal, placeStaticTyV2 body.locals dst with
  | .int w sgn, .scalar rhsSv, some dstTy =>
    if !MirTy.beq inner argInner || !MirTy.beq rhsTy inner ||
        !MirTy.beq dstTy inner then
      some (.fault .unsupported)
    else match decodeAtomicOrdV2 ordVal with
    | .error k => some (.fault k)
    | .ok ord =>
      match refValidInMem mem1 .shared (.atomic inner) (.ptr p), p.allocId,
            layoutOfTyV2 inner with
      | .error k, _, _ => some (.fault k)
      | .ok (), none, _ => some (.fault .undefined)
      | .ok (), _, none => some (.fault .unsupported)
      | .ok (), some aid, some lay =>
        match act with
        | .atomicSelect msgIdx _ toTs _ =>
          let computeNext (bs : List AllocByte) : Except FaultKind (List AllocByte) :=
            match decodeValV2 profileV2TargetEndian inner bs with
            | .error k => .error k
            | .ok none => .error .undefined
            | .ok (some (.scalar curSv)) =>
              match evalAtomicRmwIntVal rmwOp w sgn curSv rhsSv with
              | .error k => .error k
              | .ok nextSv =>
                encodeValV2 profileV2TargetEndian inner (.scalar nextSv)
            | .ok (some _) => .error .undefined
          let s1 := { s with mem := mem1 }
          match applyAtomicRmwGated tid ord aid p.offsetBytes.toNat lay.size
              msgIdx toTs computeNext s1 th with
          | none => none
          | some (.error k) => some (.fault k)
          | some (.ok (oldBs, mem2, ex2, th', sGlobalSc')) =>
            match decodeValV2 profileV2TargetEndian inner oldBs with
            | .error k => some (.fault k)
            | .ok none => some (.fault .undefined)
            | .ok (some curVal) =>
              some (finishAtomicConcStepV2 tid body frame s th locals1
                argReadAccs dst target curVal mem2 ex2 th' sGlobalSc')
        | _ => none
  | _, _, _ => some (.fault .unsupported)

/-- Execute one synchronizing `CoreCallOp` (`atomicLoad`, `atomicStore`,
`atomicSwap`, `atomicCompareExchange`, `atomicCompareExchangeWeak`,
`atomicFetch*`, `atomicFence`, `atomicCompilerFence`) via `ORC11` + `Op-SC2'`
primitives (including `Ordering::SeqCst`) behind the fail-closed `scGate`. -/
noncomputable def evalAtomicConcCallV2 (tid : ThreadId) (body : Body)
    (frame : FrameState) (s : ConcurrentState) (th : ConcThreadState)
    (act : ConcThreadAction) (op : CoreCallOp) (args : List Operand)
    (dst : Place) (target : Option BasicBlockId) :
    Option (StepResult ConcurrentState TerminalOut) :=
  match evalArgOperandsV2 body.locals frame.locals s.mem args,
        placeStaticTyV2 body.locals dst with
  | .error k, _ => some (.fault k)
  | .ok _, none => some (.fault .unsupported)
  | .ok (argVals, locals1, mem1), some dstTy =>
    let argReadAccs := operandsReadAccesses body.locals frame.locals s.mem args
    let s1 := { s with mem := mem1 }
    match op, argVals with
    | .atomicFence, [(.enum _, ordVal)] =>
      if !MirTy.beq dstTy .unit then some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match act with
        | .stepNormal | .atomicSelect _ _ _ _ =>
          match applyFenceOrc11 ord s.sGlobalSc th with
          | .error k => some (.fault k)
          | .ok (th', sGlobalSc') =>
            some (finishAtomicConcStepV2 tid body frame s th locals1
              argReadAccs dst target .unit mem1 s.concExtras th' sGlobalSc')
    | .atomicCompilerFence, [(.enum _, ordVal)] =>
      if !MirTy.beq dstTy .unit then some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match act with
        | .stepNormal | .atomicSelect _ _ _ _ =>
          match applyCompilerFenceOrc11 ord th with
          | .error k => some (.fault k)
          | .ok th' =>
            some (finishAtomicConcStepV2 tid body frame s th locals1
              argReadAccs dst target .unit mem1 s.concExtras th' s.sGlobalSc)
    | .atomicLoad inner, [(.ref .shared (.atomic argInner), .ptr p), (.enum _, ordVal)] =>
      if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
          !MirTy.beq dstTy inner then
        some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match refValidInMem mem1 .shared (.atomic inner) (.ptr p), p.allocId,
              layoutOfTyV2 inner with
        | .error k, _, _ => some (.fault k)
        | .ok (), none, _ => some (.fault .undefined)
        | .ok (), _, none => some (.fault .unsupported)
        | .ok (), some aid, some lay =>
          match act with
          | .atomicSelect msgIdx _ _ _ =>
            match applyAtomicLoadGated tid ord aid p.offsetBytes.toNat
                lay.size msgIdx s1 th with
            | none => none
            | some (.error k) => some (.fault k)
            | some (.ok (bs, ex2, th', sGlobalSc')) =>
              match decodeValV2 profileV2TargetEndian inner bs with
              | .error k => some (.fault k)
              | .ok none => some (.fault .undefined)
              | .ok (some v) =>
                some (finishAtomicConcStepV2 tid body frame s th locals1
                  argReadAccs dst target v mem1 ex2 th' sGlobalSc')
          | _ => none
    | .atomicStore inner,
        [(.ref .shared (.atomic argInner), .ptr p), (valTy, newVal), (.enum _, ordVal)] =>
      if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
          !MirTy.beq valTy inner || !MirTy.beq dstTy .unit then
        some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match refValidInMem mem1 .shared (.atomic inner) (.ptr p), p.allocId,
              layoutOfTyV2 inner, encodeValV2 profileV2TargetEndian inner newVal with
        | .error k, _, _, _ => some (.fault k)
        | .ok (), none, _, _ => some (.fault .undefined)
        | .ok (), _, none, _ => some (.fault .unsupported)
        | _, _, _, .error k => some (.fault k)
        | .ok (), some aid, some lay, .ok newBytes =>
          match act with
          | .atomicSelect _ fromTs toTs _ =>
            match applyAtomicStoreGated tid ord aid p.offsetBytes.toNat
                lay.size fromTs toTs newBytes s1 th with
            | none => none
            | some (.error k) => some (.fault k)
            | some (.ok (mem2, ex2, th', sGlobalSc')) =>
              some (finishAtomicConcStepV2 tid body frame s th locals1
                argReadAccs dst target .unit mem2 ex2 th' sGlobalSc')
          | _ => none
    | .atomicSwap inner,
        [(.ref .shared (.atomic argInner), .ptr p), (valTy, newVal), (.enum _, ordVal)] =>
      if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
          !MirTy.beq valTy inner || !MirTy.beq dstTy inner then
        some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match refValidInMem mem1 .shared (.atomic inner) (.ptr p), p.allocId,
              layoutOfTyV2 inner, encodeValV2 profileV2TargetEndian inner newVal with
        | .error k, _, _, _ => some (.fault k)
        | .ok (), none, _, _ => some (.fault .undefined)
        | .ok (), _, none, _ => some (.fault .unsupported)
        | _, _, _, .error k => some (.fault k)
        | .ok (), some aid, some lay, .ok newBytes =>
          match act with
          | .atomicSelect msgIdx _ toTs _ =>
            match applyAtomicRmwGated tid ord aid p.offsetBytes.toNat lay.size
                msgIdx toTs (fun _ => .ok newBytes) s1 th with
            | none => none
            | some (.error k) => some (.fault k)
            | some (.ok (oldBs, mem2, ex2, th', sGlobalSc')) =>
              match decodeValV2 profileV2TargetEndian inner oldBs with
              | .error k => some (.fault k)
              | .ok none => some (.fault .undefined)
              | .ok (some curVal) =>
                some (finishAtomicConcStepV2 tid body frame s th locals1
                  argReadAccs dst target curVal mem2 ex2 th' sGlobalSc')
          | _ => none
    | .atomicCompareExchange inner,
        [(.ref .shared (.atomic argInner), .ptr p), (expTy, expVal),
         (newTy, newVal), (.enum _, succVal), (.enum _, failVal)]
    | .atomicCompareExchangeWeak inner,
        [(.ref .shared (.atomic argInner), .ptr p), (expTy, expVal),
         (newTy, newVal), (.enum _, succVal), (.enum _, failVal)] =>
      let isWeak := match op with | .atomicCompareExchangeWeak _ => true | _ => false
      let dstResultOk := match dstTy with
        | .adtEnum _ vs => adtResultShapeV2 inner inner vs
        | _ => false
      if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
          !MirTy.beq expTy inner || !MirTy.beq newTy inner || !dstResultOk then
        some (.fault .unsupported)
      else match decodeAtomicOrdV2 succVal, decodeAtomicOrdV2 failVal with
      | .error k, _ => some (.fault k)
      | _, .error k => some (.fault k)
      | .ok succOrd, .ok failOrd =>
        match refValidInMem mem1 .shared (.atomic inner) (.ptr p), p.allocId,
              layoutOfTyV2 inner, encodeValV2 profileV2TargetEndian inner newVal with
        | .error k, _, _, _ => some (.fault k)
        | .ok (), none, _, _ => some (.fault .undefined)
        | .ok (), _, none, _ => some (.fault .unsupported)
        | _, _, _, .error k => some (.fault k)
        | .ok (), some aid, some lay, .ok newBytes =>
          match act with
          | .atomicSelect msgIdx _ toTs spuriousFail =>
            let bytesMatch (bs : List AllocByte) : Except FaultKind Bool :=
              match decodeValV2 profileV2TargetEndian inner bs with
              | .error k => .error k
              | .ok none => .error .undefined
              | .ok (some curVal) =>
                match atomicValsEqual curVal expVal with
                | none => .error .unsupported
                | some matched => .ok matched
            match applyAtomicCasGated isWeak tid succOrd failOrd aid
                p.offsetBytes.toNat lay.size msgIdx toTs spuriousFail
                bytesMatch newBytes s1 th with
            | none => none
            | some (.error k) => some (.fault k)
            | some (.ok (succeeded, oldBs, mem2, ex2, th', sGlobalSc')) =>
              match decodeValV2 profileV2TargetEndian inner oldBs with
              | .error k => some (.fault k)
              | .ok none => some (.fault .undefined)
              | .ok (some curVal) =>
                let retVal : Val :=
                  if succeeded then .adtVal 0 (.tuple [curVal])
                  else .adtVal 1 (.tuple [curVal])
                some (finishAtomicConcStepV2 tid body frame s th locals1
                  argReadAccs dst target retVal mem2 ex2 th' sGlobalSc')
          | _ => none
    | .atomicFetchAdd inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal), (.enum _, ordVal)] =>
      evalAtomicFetchRmwConc .add tid body frame s th act locals1 mem1
        argReadAccs dst target inner argInner p rhsTy rhsVal ordVal
    | .atomicFetchSub inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal), (.enum _, ordVal)] =>
      evalAtomicFetchRmwConc .sub tid body frame s th act locals1 mem1
        argReadAccs dst target inner argInner p rhsTy rhsVal ordVal
    | .atomicFetchAnd inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal), (.enum _, ordVal)] =>
      evalAtomicFetchRmwConc .bitAnd tid body frame s th act locals1 mem1
        argReadAccs dst target inner argInner p rhsTy rhsVal ordVal
    | .atomicFetchOr inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal), (.enum _, ordVal)] =>
      evalAtomicFetchRmwConc .bitOr tid body frame s th act locals1 mem1
        argReadAccs dst target inner argInner p rhsTy rhsVal ordVal
    | .atomicFetchXor inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal), (.enum _, ordVal)] =>
      evalAtomicFetchRmwConc .bitXor tid body frame s th act locals1 mem1
        argReadAccs dst target inner argInner p rhsTy rhsVal ordVal
    | .atomicFetchMax inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal), (.enum _, ordVal)] =>
      evalAtomicFetchRmwConc .max tid body frame s th act locals1 mem1
        argReadAccs dst target inner argInner p rhsTy rhsVal ordVal
    | .atomicFetchMin inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal), (.enum _, ordVal)] =>
      evalAtomicFetchRmwConc .min tid body frame s th act locals1 mem1
        argReadAccs dst target inner argInner p rhsTy rhsVal ordVal
    | _, _ => some (.fault .unsupported)

/-! ## 7a. OS Futex Transitions (`evalOsSyncConcV2`, `T2`) -/

/-- Static type of a futex word (`u32`). -/
noncomputable def futexWordTyV2 : MirTy := .int .i32 false

/-- Clear `waitEpisodeDepth` once the call stack of `th` is shallower than the
depth recorded when it first blocked in `futex_wait`. -/
noncomputable def settleWaitEpisode (th : ConcThreadState) :
    ConcThreadState :=
  match th.waitEpisodeDepth with
  | none => th
  | some d =>
    if Nat.blt th.frames.length d then { th with waitEpisodeDepth := none }
    else th

/-- Join the views published in `slot` into `th`, as an acquire of the
matching `futex_wake`. -/
noncomputable def futexAcquireSlot (slot : FutexSlot)
    (th : ConcThreadState) : ConcThreadState :=
  { th with
    moCur := moViewJoin th.moCur slot.moView
    moAcq := moViewJoin th.moAcq slot.moView
    hbClocks := { th.hbClocks with
      hbCur := hbJoin th.hbClocks.hbCur slot.hbClock
      hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq slot.hbClock } }

/-- Resume the blocked `futex_wait` of `wth`: write `ret` to the call's
destination, jump to its target, and make the thread `.active` again. Faults
`.unsupported` unless `wth` is `.waiting` with its top frame at an
`.osSync .futexWait` terminator. -/
noncomputable def resumeFutexWaitV2 (p : Program) (wth : ConcThreadState)
    (ret : Bool) (mem : MemoryState) (extras : List AllocConcExtra) :
    Except FaultKind
      (ConcThreadState × MemoryState × List AllocConcExtra) :=
  match wth.status, wth.frames with
  | .waiting _, frame :: rest =>
    match Trusted.MirSemantics.getElem? p.bodies frame.defId with
    | none => .error .unsupported
    | some body =>
      match Trusted.MirSemantics.getElem? body.basicBlocks
          frame.blockIdx with
      | none => .error .unsupported
      | some bb =>
        if !Nat.beq frame.stmtIdx bb.statements.length then
          .error .unsupported
        else
          match bb.terminator with
          | .osSync .futexWait _ dst target _ =>
            match writeCallResultV2 body frame mem frame.locals dst
                (.bool ret) target with
            | .error k => .error k
            | .ok (frame', mem', accs) =>
              match applyMemAccesses wth.tid wth.hbClocks.hbCur accs
                  extras with
              | .error k => .error k
              | .ok extras' =>
                .ok (tickThreadHb { wth with
                       frames := frame' :: rest, status := .active },
                     mem', extras')
          | _ => .error .unsupported
  | _, _ => .error .unsupported

/-- Block thread `tid` in `futex_wait` on `addr` after its `Relaxed` load
observed the expected value: commit the load (`memPost`, `extrasPost`,
`thPost`, `sGlobalScPost`) and the evaluated arguments (`locals1`), append
`tid` to the waiter queue of `addr`, and start a wait episode if none is
running. No view is read from or written to the futex slot. -/
noncomputable def blockFutexWaitV2 (tid : ThreadId) (frame : FrameState)
    (s : ConcurrentState) (th : ConcThreadState) (locals1 : List LocalSlot)
    (argReadAccs : List MemAccess) (addr : AllocAddr)
    (memPost : MemoryState) (extrasPost : List AllocConcExtra)
    (thPost : ConcThreadState) (sGlobalScPost : MoView) :
    StepResult ConcurrentState TerminalOut :=
  match applyMemAccesses tid th.hbClocks.hbCur argReadAccs extrasPost with
  | .error k => .fault k
  | .ok ex1 =>
    let slot := getFutexSlot s.futexTable addr
    let depth :=
      match thPost.waitEpisodeDepth with
      | some d => d
      | none => th.frames.length
    let thWait := tickThreadHb { thPost with
      frames := { frame with locals := locals1 } :: th.frames.drop 1
      status := .waiting addr
      waitEpisodeDepth := some depth }
    .step { s with
      mem := memPost
      concExtras := syncExtrasWithMem memPost ex1
      threads := listSet s.threads tid thWait
      sGlobalSc := sGlobalScPost
      futexTable := setFutexSlot s.futexTable addr
        { slot with waiters := slot.waiters ++ [tid] } }

/-- Spurious wakeup or timeout of thread `tid` blocked on `addr`: remove it
from the waiter queue and return `false` from its `futex_wait`. The futex
slot's views are neither read nor written, so the thread gains no
synchronization with any waker. -/
noncomputable def futexSpuriousWakeV2 (p : Program) (tid : ThreadId)
    (s : ConcurrentState) (th : ConcThreadState) (addr : AllocAddr) :
    StepResult ConcurrentState TerminalOut :=
  match resumeFutexWaitV2 p th false s.mem s.concExtras with
  | .error k => .fault k
  | .ok (th', mem', extras') =>
    let slot := getFutexSlot s.futexTable addr
    .step { s with
      mem := mem'
      concExtras := syncExtrasWithMem mem' extras'
      threads := listSet s.threads tid th'
      futexTable := setFutexSlot s.futexTable addr
        { slot with
          waiters := slot.waiters.filter (fun w => !Nat.beq w tid) } }

/-- `futex_wake` by thread `tid` on `addr`. It first overwrites the slot's
views with the waker's current `(moCur, hbCur)`, even when no thread waits
(Miri `concurrency/sync.rs` `futex_wake` releases the clock before it
extracts waiters). It then wakes the longest-waiting thread, if any: that
thread joins the slot's views into its own, returns `true` from its
`futex_wait`, and leaves the queue. The waker returns whether a thread was
woken, and its own clock entry advances when the step completes. -/
noncomputable def evalFutexWakeV2 (p : Program) (tid : ThreadId) (body : Body)
    (frame : FrameState) (s : ConcurrentState) (th : ConcThreadState)
    (locals1 : List LocalSlot) (argReadAccs : List MemAccess) (dst : Place)
    (target : Option BasicBlockId) (mem1 : MemoryState) (addr : AllocAddr) :
    StepResult ConcurrentState TerminalOut :=
  let slot0 := getFutexSlot s.futexTable addr
  let slotRel : FutexSlot :=
    { slot0 with
      moView := moViewJoin slot0.moView th.moCur
      hbClock := th.hbClocks.hbCur }
  match slotRel.waiters with
  | [] =>
    finishAtomicConcStepV2 tid body frame
      { s with futexTable := setFutexSlot s.futexTable addr slotRel }
      th locals1 argReadAccs dst target (.bool false) mem1 s.concExtras th
      s.sGlobalSc
  | w :: restWaiters =>
    match Nat.beq w tid, listGet? s.threads w with
    | false, some wth =>
      match resumeFutexWaitV2 p (futexAcquireSlot slotRel wth) true mem1
          s.concExtras with
      | .error k => .fault k
      | .ok (wth', mem2, ex2) =>
        finishAtomicConcStepV2 tid body frame
          { s with
            threads := listSet s.threads w wth'
            futexTable := setFutexSlot s.futexTable addr
              { slotRel with waiters := restWaiters } }
          th locals1 argReadAccs dst target (.bool true) mem2 ex2 th
          s.sGlobalSc
    | _, _ => .fault .unsupported

/-- Execute one `.osSync` terminator (`futex_wait` or `futex_wake`) of the
`.active` thread `tid`.

`futex_wait(futex, expected, timeout)` takes an `.atomicSelect` action that
picks the message its `Relaxed` load of the futex word reads. Under the
per-futex bucket lock (`hb->lock`), the load observes at least the
modification-order frontier `slot.moView(addr)` published by prior
`futex_wake` calls on `addr`, preventing stale-read lost wakes while
transferring zero `hbClock` and zero views of any other location. If the
loaded value differs from `expected` the call returns `false` at once;
otherwise the thread blocks (`blockFutexWaitV2`). The timeout value is not
interpreted: a timeout is indistinguishable from the spurious wakeup that
`tryConcStepV2` enables for every `.waiting` thread.

`futex_wake(futex)` takes a `.stepNormal` action (`evalFutexWakeV2`).

Both require `futex` to be a valid shared reference to a live `Atomic<u32>`
and the destination to have type `bool`; an unwind edge is never taken. -/
noncomputable def evalOsSyncConcV2 (p : Program) (tid : ThreadId)
    (body : Body) (frame : FrameState) (s : ConcurrentState)
    (th : ConcThreadState) (act : ConcThreadAction) (eff : FutexEff)
    (args : List Operand) (dst : Place) (target : Option BasicBlockId) :
    Option (StepResult ConcurrentState TerminalOut) :=
  match evalArgOperandsV2 body.locals frame.locals s.mem args,
        placeStaticTyV2 body.locals dst with
  | .error k, _ => some (.fault k)
  | .ok _, none => some (.fault .unsupported)
  | .ok (argVals, locals1, mem1), some dstTy =>
    let argReadAccs := operandsReadAccesses body.locals frame.locals s.mem args
    let s1 := { s with mem := mem1 }
    match eff, argVals with
    | .futexWait,
        [(.ref .shared (.atomic inner), .ptr ptr), (expTy, expVal), _] =>
      if !MirTy.beq inner futexWordTyV2 || !MirTy.beq expTy inner ||
          !MirTy.beq dstTy .bool then
        some (.fault .unsupported)
      else
        match refValidInMem mem1 .shared (.atomic inner) (.ptr ptr),
              ptr.allocId, layoutOfTyV2 inner with
        | .error k, _, _ => some (.fault k)
        | .ok (), none, _ => some (.fault .undefined)
        | .ok (), _, none => some (.fault .unsupported)
        | .ok (), some aid, some lay =>
          let addr : AllocAddr := (aid, ptr.offsetBytes.toNat)
          let slot := getFutexSlot s1.futexTable addr
          let thWaitView : ConcThreadState :=
            { th with
              moCur := moViewSet th.moCur addr
                (DenseTime.max (moViewGet th.moCur addr)
                  (moViewGet slot.moView addr)) }
          match act with
          | .atomicSelect msgIdx _ _ _ =>
            match applyAtomicLoadGated tid .relaxed aid
                ptr.offsetBytes.toNat lay.size msgIdx s1 thWaitView with
            | none => none
            | some (.error k) => some (.fault k)
            | some (.ok (bs, ex2, th', sGlobalSc')) =>
              match decodeValV2 profileV2TargetEndian inner bs with
              | .error k => some (.fault k)
              | .ok none => some (.fault .undefined)
              | .ok (some curVal) =>
                match atomicValsEqual curVal expVal with
                | none => some (.fault .unsupported)
                | some false =>
                  some (finishAtomicConcStepV2 tid body frame s th locals1
                    argReadAccs dst target (.bool false) mem1 ex2 th'
                    sGlobalSc')
                | some true =>
                  some (blockFutexWaitV2 tid frame s th locals1 argReadAccs
                    (aid, ptr.offsetBytes.toNat) mem1 ex2 th' sGlobalSc')
          | _ => none
    | .futexWake, [(.ref .shared (.atomic inner), .ptr ptr)] =>
      if !MirTy.beq inner futexWordTyV2 || !MirTy.beq dstTy .bool then
        some (.fault .unsupported)
      else
        match refValidInMem mem1 .shared (.atomic inner) (.ptr ptr),
              ptr.allocId, layoutOfTyV2 inner with
        | .error k, _, _ => some (.fault k)
        | .ok (), none, _ => some (.fault .undefined)
        | .ok (), _, none => some (.fault .unsupported)
        | .ok (), some aid, some lay =>
          match act with
          | .stepNormal =>
            match lookupLiveAllocRange mem1 aid ptr.offsetBytes.toNat
                lay.size with
            | none => some (.fault .undefined)
            | some _ =>
              some (evalFutexWakeV2 p tid body frame s th locals1
                argReadAccs dst target mem1 (aid, ptr.offsetBytes.toNat))
          | _ => none
    | _, _ => some (.fault .unsupported)

/-- Static well-typedness of every `.osSync` terminator in `body`: the
destination is a `bool` place, the return target is a block of `body`, and
the arguments are `(&Atomic<u32>, u32, Option<u64>)` for `futex_wait` and
`(&Atomic<u32>)` for `futex_wake`. These are the signatures that capture
requires of a futex declaration (`FutexEff::arg_tys` in
`trusted/rustc-capture/src/ir/terminators.rs`). -/
noncomputable def osSyncTerminatorsWellTypedV2 (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    match bb.terminator with
    | .osSync eff args dst target _ =>
      let dstOk :=
        match placeStaticTyV2 body.locals dst with
        | some ty => MirTy.beq ty .bool
        | none => false
      let targetOk :=
        match target with
        | some tgt => Nat.blt tgt body.basicBlocks.length
        | none => false
      let refTy : MirTy := .ref .shared (.atomic futexWordTyV2)
      let argsOk :=
        match eff, args.map (operandTy? body.locals) with
        | .futexWait, [some futexTy, some expTy, some timeoutTy] =>
          MirTy.beq futexTy refTy && MirTy.beq expTy futexWordTyV2 &&
            MirTy.beq timeoutTy (.option (.int .i64 false))
        | .futexWake, [some futexTy] => MirTy.beq futexTy refTy
        | _, _ => false
      dstOk && targetOk && argsOk
    | _ => true)

/-- Check that all intra-body `& -> *` raw-pointer derivations stay confined to
`CoreCallOp.{unsafeCellGet, atomicAsPtr}` without pointer-offset arithmetic,
`intToPtr`, or size-widening `ptrToPtr` casts. -/
noncomputable def rawPtrsConfinedToUnsafeCellV2 (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    let stmtsOk := bb.statements.all (fun stmt =>
      match stmt with
      | .assign _ rv =>
        match rv with
        | .binaryOp .offset _ _ => false
        | .cast .intToPtr _ _ => false
        | .cast .ptrToPtr opnd dstTy =>
          match operandTy? body.locals opnd, dstTy with
          | some (.rawPtr _ srcPt), .rawPtr _ dstPt =>
            match layoutOfTyV2 srcPt, layoutOfTyV2 dstPt with
            | some srcLay, some dstLay => Nat.ble dstLay.size srcLay.size
            | _, _ => false
          | _, _ => false
        | .addressOf _ place =>
          match Trusted.MirSemantics.getElem? body.locals place.localId with
          | some rootTy => !tyHasRefV2 rootTy
          | none => false
        | _ => true
      | _ => true)
    let termOk :=
      match bb.terminator with
      | .coreCall (.ptrAdd _ _) _ _ _ _
      | .coreCall (.ptrOffset _ _) _ _ _ _
      | .coreCall (.ptrSub _ _) _ _ _ _
      | .coreCall (.ptrWrappingOffset _ _) _ _ _ _
      | .coreCall (.ptrWrappingAdd _ _) _ _ _ _
      | .coreCall (.ptrWrappingSub _ _) _ _ _ _
      | .coreCall (.ptrByteOffset _ _) _ _ _ _
      | .coreCall (.ptrByteAdd _ _) _ _ _ _
      | .coreCall (.ptrByteSub _ _) _ _ _ _
      | .coreCall (.ptrWrappingByteOffset _ _) _ _ _ _
      | .coreCall (.ptrWrappingByteAdd _ _) _ _ _ _
      | .coreCall (.ptrWrappingByteSub _ _) _ _ _ _ => false
      | _ => true
    stmtsOk && termOk)

/-- Closed-world callee admission predicate for concurrent MIR execution:
permits `unsafe fn` callees (discharged jointly in closed-world traces),
replaces `!bodyMixesRefsAndRawPtrsV2` with `rawPtrsConfinedToUnsafeCellV2`,
and admits `.osSync` terminators only when well typed
(`osSyncTerminatorsWellTypedV2`). -/
noncomputable def bodyCallConcurrentAdmittedV2 (callee : Body) : Bool :=
  !callee.basicBlocks.isEmpty &&
    Nat.blt callee.argumentCount callee.locals.length &&
    storageAnnotationsInBounds callee &&
    discriminantTypesValidV2 callee &&
    castTypesValid callee &&
    assertConditionTypesValid callee &&
    callee.locals.all isSupportedV2LocalTy &&
    rawPtrsConfinedToUnsafeCellV2 callee &&
    osSyncTerminatorsWellTypedV2 callee &&
    !bodyHasNestedRefSignatureV2 callee &&
    callee.locals.all (recTyWfV2 none)

/-- Concurrent intra-crate `.call` transition matching `evalCallV2` while using
closed-world `bodyCallConcurrentAdmittedV2` on the callee. -/
noncomputable def evalConcDirectCallV2 (p : Program) (body : Body)
    (bb : BasicBlock) (frame : FrameState) (callers : List FrameState)
    (callerMem : CallerMemory) (mem : MemoryState) (callee : DefId)
    (args : List Operand) (dst : Place) (target : Option BasicBlockId)
    (unwind : UnwindAction) : StepResult State TerminalOut :=
  let unwindOk := match unwind with | .cleanup _ => false | _ => true
  if bb.cleanup || !unwindOk || !dst.projection.isEmpty ||
      !moveDefinitelyDisjoint args dst then
    .fault .unsupported
  else
    match Trusted.MirSemantics.getElem? body.locals dst.localId,
          Trusted.MirSemantics.getElem? p.bodies callee with
    | some dstTy, some calleeBody =>
      if !bodyCallConcurrentAdmittedV2 calleeBody then
        .fault .unsupported
      else
        let paramTys := (calleeBody.locals.drop 1).take calleeBody.argumentCount
        match Trusted.MirSemantics.getElem? calleeBody.locals 0, target with
        | some retTy, some tgt =>
          if !MirTy.beq dstTy retTy || !Nat.blt tgt body.basicBlocks.length then
            .fault .unsupported
          else
            match evalArgOperandsV2 body.locals frame.locals mem args with
            | .error k => .fault k
            | .ok (typedArgs, locals1, mem1) =>
              match Trusted.MirSemantics.getElem? locals1 dst.localId with
              | none => .fault .unsupported
              | some .dead => .fault .undefined
              | some _ =>
                let argVals := argValues typedArgs
                if !typedArgsMatchV2 typedArgs paramTys ||
                    !checkArgsMatchV2 argVals paramTys then
                  .fault .unsupported
                else if !refsValidInMemList mem1 paramTys argVals ||
                    !spansPairwiseDisjoint (refAccessSpansList paramTys argVals) then
                  .fault .undefined
                else
                  let calleeFrame : FrameState :=
                    { defId := callee, blockIdx := 0, stmtIdx := 0
                      locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals
                      retDst? := some dst, retTarget? := target }
                  .step
                    { frames := calleeFrame :: { frame with locals := locals1 } :: callers
                      callerMem := callerMem, mem := mem1 }
        | _, _ => .fault .unsupported
    | _, _ => .fault .unsupported

/-- Execute one non-atomic MIR step for thread `tid` via `evalStepV2` while
enforcing symmetric `MemoryCellClocks` data-race checks. -/
noncomputable def evalNonAtomicConcStepV2 (p : Program) (tid : ThreadId)
    (s : ConcurrentState) (th : ConcThreadState) :
    StepResult ConcurrentState TerminalOut :=
  match th.frames with
  | [] => .fault .unsupported
  | frame :: restFrames =>
    match Trusted.MirSemantics.getElem? p.bodies frame.defId with
    | none => .fault .unsupported
    | some body =>
      let directCallInfo? :=
        match Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
        | some bb =>
          if Nat.beq frame.stmtIdx bb.statements.length then
            match bb.terminator with
            | .call callee args dst target unwind =>
              some (bb, callee, args, dst, target, unwind)
            | _ => none
          else none
        | none => none
      match stepAccessesV2 p body frame restFrames s.mem with
      | .error k => .fault k
      | .ok accs =>
        match applyMemAccesses tid th.hbClocks.hbCur accs s.concExtras with
        | .error k => .fault k
        | .ok ex1 =>
          let seqRes :=
            match directCallInfo? with
            | some (bb, callee, args, dst, target, unwind) =>
              evalConcDirectCallV2 p body bb frame restFrames s.callerMem
                s.mem callee args dst target unwind
            | none =>
              evalStepV2 p { frames := th.frames, callerMem := s.callerMem
                             mem := s.mem }
          match seqRes with
          | .fault k => .fault k
          | .done out =>
            let thDone := tickThreadHb (settleWaitEpisode
              { th with frames := [], status := .finished out })
            .step { s with
              concExtras := syncExtrasWithMem s.mem ex1
              threads := listSet s.threads tid thDone }
          | .step seqNext =>
            let thNext := tickThreadHb (settleWaitEpisode
              { th with frames := seqNext.frames })
            .step { s with
              mem := seqNext.mem
              callerMem := seqNext.callerMem
              concExtras := syncExtrasWithMem seqNext.mem ex1
              threads := listSet s.threads tid thNext }

/-- Raw single-thread concurrent step attempt (`none` iff `c.action` is not
enabled for `c.tid` at `s`). A `.waiting` thread enables exactly
`.stepNormal`, which is its spurious wakeup or timeout
(`futexSpuriousWakeV2`); the scheduler may take it at any time. -/
noncomputable def tryConcStepV2 (p : Program) (s : ConcurrentState)
    (c : ConcChoice) : Option (StepResult ConcurrentState TerminalOut) :=
  match listGet? s.threads c.tid with
  | none => none
  | some th =>
    match th.status with
    | .finished _ => none
    | .waiting addr =>
      match c.action with
      | .stepNormal => some (futexSpuriousWakeV2 p c.tid s th addr)
      | _ => none
    | .active =>
      match th.frames with
      | [] => some (.fault .unsupported)
      | frame :: _ =>
        match Trusted.MirSemantics.getElem? p.bodies frame.defId with
        | none => some (.fault .unsupported)
        | some body =>
          match Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx with
          | none => some (.fault .unsupported)
          | some bb =>
            if Nat.beq frame.stmtIdx bb.statements.length then
              match bb.terminator with
              | .coreCall op args dst target _ =>
                if isAtomicCoreOp op then
                  evalAtomicConcCallV2 c.tid body frame s th c.action op args
                    dst target
                else
                  match c.action with
                  | .stepNormal => some (evalNonAtomicConcStepV2 p c.tid s th)
                  | _ => none
              | .osSync eff args dst target _ =>
                evalOsSyncConcV2 p c.tid body frame s th c.action eff args
                  dst target
              | _ =>
                match c.action with
                | .stepNormal => some (evalNonAtomicConcStepV2 p c.tid s th)
                | _ => none
            else
              match c.action with
              | .stepNormal => some (evalNonAtomicConcStepV2 p c.tid s th)
              | _ => none

/-- Totalized concurrent Profile v2 small-step evaluator (`evalConcChoiceCore`
instantiated on `tryConcStepV2`). -/
noncomputable def evalConcStepV2 (p : Program) (c : ConcChoice)
    (s : ConcurrentState) : StepResult ConcurrentState TerminalOut :=
  evalConcChoiceCore (tryConcStepV2 p) c s

/-- Single-step concurrent Profile v2 relation with fail-closed stuck-thread
check (`ConcStepCore (tryConcStepV2 p)`). -/
def ConcStepV2 (p : Program) (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  ConcStepCore (tryConcStepV2 p) s res

/-- Reflexive-transitive closure of `ConcStepV2`. -/
def ConcReachesV2 (p : Program) (s₁ s₂ : ConcurrentState) : Prop :=
  ConcReachesCore (ConcStepV2 p) s₁ s₂

/-! ## 8. Closed Concurrent Client Claim Root (`ConcurrentClientClaim`) -/

/-- Reference-oracle grade of the concurrent Profile v2 machine (`ConcStepV2`):
unbridged, because no Pass-2 correspondence proof relates this machine to a
reference weak-memory semantics. By `Trusted.Framework.OracleGrade.licenses`
it licenses only `forallSafety` and `termination` claims inside this model,
and `ConcurrentClientClaim` requires the specification to disclose
`.unbridgedSemantics "concurrent_mir_v2"`. -/
@[reducible] def concurrentMirV2OracleGrade : Trusted.Framework.OracleGrade :=
  .unbridged "concurrent_mir_v2"

/-- Specification of one closed concurrent harness instance with exactly `n`
threads. Thread `tid < n` enters the body `threadEntry tid` of the captured
program, and `pre` is the client precondition over the shared initial caller
memory and the per-thread entry argument lists (in thread order). A harness
for one fixed thread count `N` states `n = N` inside `pre`. -/
structure ConcurrentHarnessSpec (n : Nat) where
  threadEntry : ThreadId → DefId
  pre : CallerMemory → List (List Val) → Prop

/-- Resolved entry of one harness thread: its entry `DefId`, the body that
`DefId` names in `Program.bodies`, and the thread's entry argument values. -/
structure ConcThreadEntry where
  defId : DefId
  body : Body
  args : List Val

/-- Resolve the entries of threads `tid`, `tid + 1`, and so on, for the
per-thread argument lists `argss` against `p.bodies` (`none` when any
`threadEntry` index is out of bounds). -/
noncomputable def resolveConcEntries (p : Program)
    (threadEntry : ThreadId → DefId) :
    ThreadId → List (List Val) → Option (List ConcThreadEntry)
  | _, [] => some []
  | tid, args :: rest =>
    match Trusted.MirSemantics.getElem? p.bodies (threadEntry tid) with
    | none => none
    | some body =>
      match resolveConcEntries p threadEntry (tid + 1) rest with
      | none => none
      | some tl =>
        let entry : ConcThreadEntry :=
          { defId := threadEntry tid, body := body, args := args }
        some (entry :: tl)

/-- Parameter types (`locals[1 ..= argumentCount]`) of all thread entries,
concatenated in thread order. -/
noncomputable def concEntriesParamTys : List ConcThreadEntry → List MirTy
  | [] => []
  | e :: rest =>
    (e.body.locals.drop 1).take e.body.argumentCount ++ concEntriesParamTys rest

/-- Entry argument values of all thread entries, concatenated in thread
order. -/
noncomputable def concEntriesArgs : List ConcThreadEntry → List Val
  | [] => []
  | e :: rest => e.args ++ concEntriesArgs rest

/-- Check that every thread's argument list matches its entry body's parameter
types (`checkArgsMatchV2`), so the concatenations `concEntriesParamTys` and
`concEntriesArgs` stay aligned thread by thread. -/
noncomputable def concEntriesArgsMatchV2 : List ConcThreadEntry → Bool
  | [] => true
  | e :: rest =>
    checkArgsMatchV2 e.args
        ((e.body.locals.drop 1).take e.body.argumentCount) &&
      concEntriesArgsMatchV2 rest

/-- Static admission of a thread entry body for the concurrent machine: the
checks of `Trusted.MirSemantics.BodyStaticAdmittedV2`, with its refusal of
bodies mixing reference and raw-pointer locals replaced by the confinement of
raw pointers to `UnsafeCell`/atomic interiors that
`bodyCallConcurrentAdmittedV2` also requires of every callee. -/
noncomputable def concEntryBodyAdmittedV2 (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 2 &&
    !stringIsEmpty body.identity &&
    !body.isExternal &&
    bodyCallConcurrentAdmittedV2 body &&
    bodyFakeAddressOfValidV2 body &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Elementwise `concEntryBodyAdmittedV2` over all thread entries. -/
noncomputable def concEntriesAdmittedV2 (p : Program) :
    List ConcThreadEntry → Bool
  | [] => true
  | e :: rest =>
    concEntryBodyAdmittedV2 p e.body && concEntriesAdmittedV2 p rest

/-- Entry frame stacks of all threads: one fresh frame per thread at block
`0`, statement `0`, with `initLocalsLoop` locals (as in `initStateV2`). -/
noncomputable def concEntryFrames :
    List ConcThreadEntry → List (List FrameState)
  | [] => []
  | e :: rest =>
    let frame : FrameState :=
      { defId := e.defId, blockIdx := 0, stmtIdx := 0
        locals := initLocalsLoop e.body e.args 0 e.body.locals }
    [frame] :: concEntryFrames rest

/-- Initial `ConcurrentState` of the resolved thread entries `entries` over
the shared caller memory `initMem` (`initConcStateCore`). -/
noncomputable def initConcStateV2 (initMem : CallerMemory)
    (entries : List ConcThreadEntry) : Except FaultKind ConcurrentState :=
  initConcStateCore initMem (concEntryFrames entries)

/-- Cross-thread entry validity of the per-thread argument lists `argss` over
the shared initial caller memory `initMem`, for an `n`-thread harness `h`.

`argss` supplies exactly `n` argument lists, every `h.threadEntry` index
resolves in `p.bodies`, and each list matches its entry body's parameter
types. The remaining conditions are those of
`Trusted.MirSemantics.ValidEntryArgsV2`, applied to the argument lists of all
threads concatenated in thread order as if they were one argument list:

- every reference and owned heap handle is valid in `initMem`
  (`refsValidInMemList`, which keeps `UnsafeCell` and atomic interiors opaque
  at each of its validation sites);
- access spans are pairwise disjoint across all threads
  (`spansPairwiseDisjoint`), which forbids a `&mut` argument of one thread
  from aliasing any reference argument of another thread, while shared
  references (such as `&Atomic*` or `&UnsafeCell<T>`) may alias freely;
- owned heap buffers form a forest across all threads (`ownedTreeOkV2`).

Trait-object and raw-pointer parameter types are refused (`tyListHasDynV2`,
`tyListHasRawPtrV2`): `ValidEntryArgsV2` leaves raw-pointer arguments
unconstrained, which would let one thread's raw pointer alias another
thread's `&mut` argument, and `initConcStateCore` does not reserve the
provenance ids that raw-pointer arguments carry.

Like `ValidEntryArgsV2`, this predicate is a hypothesis of the claim rather
than a runtime check, so everything it requires narrows the quantified
inputs. -/
def ValidConcurrentEntryArgsV2 (p : Program) {n : Nat}
    (h : ConcurrentHarnessSpec n) (initMem : CallerMemory)
    (argss : List (List Val)) : Prop :=
  argss.length = n ∧
  match resolveConcEntries p h.threadEntry 0 argss with
  | none => False
  | some entries =>
    let tys := concEntriesParamTys entries
    let vals := concEntriesArgs entries
    let entryMem := entryMemoryWithCaller initMem
    validCallerMemory initMem = true ∧
    concEntriesArgsMatchV2 entries = true ∧
    tyListHasDynV2 tys = false ∧
    tyListHasRawPtrV2 tys = false ∧
    refsValidInMemList entryMem tys vals = true ∧
    spansPairwiseDisjoint (valueAccessSpansList entryMem tys vals) = true ∧
    ownedTreeOkV2 entryMem tys vals = true

/-- All-prefix safety of the concurrent Profile v2 machine from `s₀`: no state
reachable under `ConcStepV2` has a faulting step. `ValidConcChoice` admits the
`.stepNormal` choice of an `.active` thread that has no enabled action, and
`evalConcChoiceCore` evaluates that choice to `.fault .unsupported`, so this
predicate also rules out stuck runnable threads instead of pruning them. -/
def ConcWellFormedFromV2 (p : Program) (s₀ : ConcurrentState) : Prop :=
  ∀ s : ConcurrentState, ConcReachesV2 p s₀ s →
    ∀ k : FaultKind, ¬ ConcStepV2 p s (.fault k)

/-- A choice that `tryStep` does not accept evaluates to `.fault .unsupported`
under `evalConcChoiceCore`. -/
theorem evalConcChoiceCore_of_not_isSome
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (c : ConcChoice) (s : ConcurrentState) :
    ∀ o : Option (StepResult ConcurrentState TerminalOut),
      tryStep s c = o → ¬ o.isSome = true →
      evalConcChoiceCore tryStep c s = .fault .unsupported
  | none, ho, _ =>
    congrArg
      (fun o : Option (StepResult ConcurrentState TerminalOut) =>
        match o with
        | some res => res
        | none => StepResult.fault FaultKind.unsupported)
      ho
  | some _, _, hno => absurd rfl hno

/-- Fail-closed stuck-thread rule of `ConcStepCore`: an `.active` thread with
no enabled action has a `.fault .unsupported` step, so the scheduler never
silently prunes a runnable thread that cannot move. -/
theorem concStepCore_stuck_thread_faults
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (tid : ThreadId) (th : ConcThreadState)
    (hth : listGet? s.threads tid = some th) (hact : th.status = .active)
    (hstuck : ¬ HasEnabledConcAction tryStep s tid) :
    ConcStepCore tryStep s (.fault .unsupported) :=
  ⟨⟨tid, .stepNormal⟩, Or.inr ⟨th, hth, hact, hstuck, rfl⟩,
    evalConcChoiceCore_of_not_isSome tryStep ⟨tid, .stepNormal⟩ s
      (tryStep s ⟨tid, .stepNormal⟩) rfl
      (fun hsome => hstuck ⟨.stepNormal, hsome⟩)⟩

/-- `ConcWellFormedFromV2` rules out stuck runnable threads: in every state
reachable from `s₀`, no `.active` thread lacks an enabled action (stated as a
double negation to stay constructive). -/
theorem concWellFormedFromV2_no_stuck_thread (p : Program)
    (s₀ s : ConcurrentState) (hwf : ConcWellFormedFromV2 p s₀)
    (hreach : ConcReachesV2 p s₀ s) (tid : ThreadId) (th : ConcThreadState)
    (hth : listGet? s.threads tid = some th) (hact : th.status = .active) :
    ¬ ¬ HasEnabledConcAction (tryConcStepV2 p) s tid :=
  fun hstuck =>
    hwf s hreach .unsupported
      (concStepCore_stuck_thread_faults (tryConcStepV2 p) s tid th hth hact
        hstuck)

/-- Verification obligation of one `n`-thread harness instance `h` over the
closed program `p`. For every shared initial caller memory and `n` per-thread
argument lists that satisfy the client precondition `h.pre`:

- every thread entry resolves to a statically admitted body
  (`concEntriesAdmittedV2`), whether or not the entry arguments are valid, so
  a harness instance whose precondition is satisfiable cannot name an
  unadmitted body; and
- if the entry arguments are valid (`ValidConcurrentEntryArgsV2`), the initial
  state exists and every interleaving and weak-memory behavior from it is
  fault-free (`ConcWellFormedFromV2`), covering data races, modeled undefined
  behavior, and unsupported constructs.

The judgment is closed-world: it covers only the `n` threads of the harness,
and says nothing about threads outside the harness touching `initMem`. -/
def ConcurrentHarnessVerified (p : Program) {n : Nat}
    (h : ConcurrentHarnessSpec n) : Prop :=
  ∀ (initMem : CallerMemory) (argss : List (List Val)),
    argss.length = n →
    h.pre initMem argss →
    ∃ entries : List ConcThreadEntry,
      resolveConcEntries p h.threadEntry 0 argss = some entries ∧
      concEntriesAdmittedV2 p entries = true ∧
      (ValidConcurrentEntryArgsV2 p h initMem argss →
        ∃ s₀ : ConcurrentState,
          initConcStateV2 initMem entries = .ok s₀ ∧
          ConcWellFormedFromV2 p s₀)

/-- Constructive anti-vacuity of an `n`-thread harness instance `h`: some
shared initial caller memory and per-thread argument lists are valid entries
(`ValidConcurrentEntryArgsV2`) and satisfy the client precondition `h.pre`.
Rejects contradictory preconditions without `Classical.choice`. -/
def NonVacuousConcurrentEntry (p : Program) {n : Nat}
    (h : ConcurrentHarnessSpec n) : Prop :=
  ∃ (initMem : CallerMemory) (argss : List (List Val)),
    ValidConcurrentEntryArgsV2 p h initMem argss ∧ h.pre initMem argss

/-- Specification of a closed concurrent client: a harness family indexed by
thread count, defined for every `n` with `minThreads ≤ n`, and the disclosed
gap ledger `gaps`. An unbounded harness (such as every `N ≥ 2`) gives a
satisfiable `pre` at every admitted `n`; a harness for one fixed `N` gives a
`pre` that requires `n = N`. -/
structure ConcurrentClientSpec where
  minThreads : Nat
  harness : ∀ (n : Nat), minThreads ≤ n → ConcurrentHarnessSpec n
  gaps : List Trusted.Framework.DisclosedGap

/-- Canonical 2-field concurrent verification subject
(`ConcurrentClient.mk Captured.program Spec.specs`). -/
structure ConcurrentClient where
  program : Program
  spec : ConcurrentClientSpec

/-- Top-level one-argument verification obligation for a closed concurrent
client over the concurrent Profile v2 machine:

1. the specification discloses the unbridged reference-oracle grade
   `concurrentMirV2OracleGrade` (`.unbridgedSemantics "concurrent_mir_v2"` in
   `c.spec.gaps`), and that grade licenses the `forallSafety` claim shape;
2. every harness instance with `c.spec.minThreads ≤ n` threads is verified
   (`ConcurrentHarnessVerified`); and
3. at least one admitted thread count has a valid entry that satisfies its
   precondition (`NonVacuousConcurrentEntry`). Non-vacuity is existential
   over `n` because a fixed-`N` harness has no valid entry at other thread
   counts; reviewers must read each `pre` to see which thread counts the
   claim covers. -/
def ConcurrentClientClaim (c : ConcurrentClient) : Prop :=
  Trusted.Framework.EnvelopeGradeDisclosed "concurrent_mir_v2"
    concurrentMirV2OracleGrade c.spec.gaps ∧
  Trusted.Framework.OracleGrade.licenses concurrentMirV2OracleGrade
    Trusted.Framework.ClaimShape.forallSafety = true ∧
  (∀ (n : Nat) (hn : c.spec.minThreads ≤ n),
    ConcurrentHarnessVerified c.program (c.spec.harness n hn)) ∧
  (∃ (n : Nat) (hn : c.spec.minThreads ≤ n),
    NonVacuousConcurrentEntry c.program (c.spec.harness n hn))

/-- Anti-vacuity of `ConcurrentClientClaim`: a specification whose
precondition is unsatisfiable at every admitted thread count refutes the
claim, so a contradictory precondition can never discharge it. -/
theorem concurrentClientClaim_rejects_vacuous_pre (c : ConcurrentClient)
    (hvac : ∀ (n : Nat) (hn : c.spec.minThreads ≤ n) (initMem : CallerMemory)
      (argss : List (List Val)), ¬ (c.spec.harness n hn).pre initMem argss) :
    ¬ ConcurrentClientClaim c :=
  fun hclaim =>
    Exists.elim (And.right (And.right (And.right hclaim))) fun n hex =>
      Exists.elim hex fun hn hnv =>
        Exists.elim hnv fun initMem hargs =>
          Exists.elim hargs fun argss hboth =>
            hvac n hn initMem argss (And.right hboth)

/-! ## 9. Deadlock Predicates (`WM-D2`) -/

/-- Thread `tid` is blocked in `futex_wait` at `s`. -/
def IsFutexWaiting (s : ConcurrentState) (tid : ThreadId) : Prop :=
  ∃ th addr, listGet? s.threads tid = some th ∧ th.status = .waiting addr

/-- Thread `tid` is inside a wait episode at `s` (see
`ConcThreadState.waitEpisodeDepth`). -/
def InWaitEpisode (s : ConcurrentState) (tid : ThreadId) : Prop :=
  ∃ th d, listGet? s.threads tid = some th ∧ th.waitEpisodeDepth = some d

/-- Single-step relation restricted to scheduler choices of threads outside
`tids`. While every thread of `tids` is `.waiting`, these are exactly the
steps other than spurious wakeups of `tids`. -/
def ConcStepOutside
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (tids : List ThreadId) (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  ∃ c : ConcChoice, ¬ c.tid ∈ tids ∧ ValidConcChoice tryStep s c ∧
    evalConcChoiceCore tryStep c s = res

-- Settled WM-D2 Ring-0 boundary: definition-only spec vocabulary
-- (`waitEpisodeDepth`, `IsDeadlockedSubsystem*`, `VisCone`, and
-- `ConcurrentFnContract`) lives in Ring-0 purely as standardized claim
-- vocabulary with zero effect on operational transitions or UB (witnessed by
-- `waitEpisodeDepth_non_interference` in
-- `Anneal.WeakMem.VisConeContractProof`).

/-- Progress deadlock: `tids` is non-empty and, however the threads outside
`tids` run from `s`, every thread of `tids` stays blocked in `futex_wait`.
Only a spurious wakeup or timeout can then resume a thread of `tids`. -/
def IsDeadlockedSubsystemProgress
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (tids : List ThreadId) : Prop :=
  tids ≠ [] ∧
  ∀ s', ConcReachesCore (ConcStepOutside tryStep tids) s s' →
    ∀ tid, tid ∈ tids → IsFutexWaiting s' tid

/-- Wait-episode deadlock: `tids` is non-empty and, in every state reachable
from `s` (spurious wakeups included), every thread of `tids` is still inside
a wait episode. No schedule lets any of their logical waits complete, even
though each thread may wake spuriously and retry forever. -/
def IsDeadlockedSubsystemWaitEpisode
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (tids : List ThreadId) : Prop :=
  tids ≠ [] ∧
  ∀ s', ConcReachesCore (ConcStepCore tryStep) s s' →
    ∀ tid, tid ∈ tids → InWaitEpisode s' tid

/-- `tids` is a deadlocked subsystem at `s` in either sense. -/
def IsDeadlockedSubsystem
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (tids : List ThreadId) : Prop :=
  IsDeadlockedSubsystemProgress tryStep s tids ∨
    IsDeadlockedSubsystemWaitEpisode tryStep s tids

/-- No state reachable from `s₀` has a progress-deadlocked subsystem. -/
def DeadlockFreeProgress
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s₀ : ConcurrentState) : Prop :=
  ∀ s tids, ConcReachesCore (ConcStepCore tryStep) s₀ s →
    ¬ IsDeadlockedSubsystemProgress tryStep s tids

/-- No state reachable from `s₀` has a wait-episode-deadlocked subsystem. -/
def DeadlockFreeWaitEpisode
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s₀ : ConcurrentState) : Prop :=
  ∀ s tids, ConcReachesCore (ConcStepCore tryStep) s₀ s →
    ¬ IsDeadlockedSubsystemWaitEpisode tryStep s tids

/-- No state reachable from `s₀` has a deadlocked subsystem. -/
def DeadlockFree
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s₀ : ConcurrentState) : Prop :=
  ∀ s tids, ConcReachesCore (ConcStepCore tryStep) s₀ s →
    ¬ IsDeadlockedSubsystem tryStep s tids

/-- `DeadlockFree` for concurrent Profile v2 execution of `p`. -/
def DeadlockFreeV2 (p : Program) (s₀ : ConcurrentState) : Prop :=
  DeadlockFree (tryConcStepV2 p) s₀

/-! ## 10. Concurrent Tree Borrows Machine (`T3a`)

Purely additive unification of weak-memory `ORC11` + `Op-SC2'` + `futex`
execution with Profile v3 Tree Borrows (`StateTb`, `FrameTb`, `MiriTbState`),
enforcing happens-before data-race checks on both normal MIR memory accesses
and synthetic Tree Borrows `FnEntry` reborrow / `FnExit` protector-release
accesses (`tbInsideParentAccesses`, `tbExitCallFrameAccesses`) while emitting
zero synthetic accesses on `.cell` (`UnsafeCell` / `Atomic`) ranges. -/

/-- Per-thread state for the concurrent Tree Borrows machine (`T3a`). -/
structure ConcThreadStateTb where
  tid : ThreadId
  frames : List FrameTb
  moCur : MoView
  moAcq : MoView
  moRel : MoView
  sHbCur : MoView
  sHbAcq : MoView
  sHbRel : MoView
  hbClocks : ThreadClockSet
  status : ConcThreadStatus
  scMixed : Bool
  scFenced : Bool
  waitEpisodeDepth : Option Nat

/-- Multi-thread weak-memory + Tree Borrows machine state (`T3a`). -/
structure ConcurrentStateTb where
  mem : MemoryState
  callerMem : CallerMemory
  tbState : MiriTbState
  nextFrameId : Nat
  nextTag : Nat
  memTags : List MemPtrTag
  allocRootTags : List (AllocId × Nat)
  exposedTags : List (AllocId × Nat)
  concExtras : List AllocConcExtra
  threads : List ConcThreadStateTb
  sGlobalSc : MoView
  futexTable : List (AllocAddr × FutexSlot)

/-- Initialize one active `ConcThreadStateTb` with `frames`. -/
noncomputable def initConcThreadStateTb (tid : ThreadId)
    (frames : List FrameTb) : ConcThreadStateTb :=
  { tid := tid, frames := frames, moCur := [], moAcq := [], moRel := []
    sHbCur := [], sHbAcq := [], sHbRel := []
    hbClocks := initThreadClockSet tid, status := .active
    scMixed := false, scFenced := false, waitEpisodeDepth := none }

/-- Advance thread `th`'s own `hbCur` clock entry by `1`. -/
noncomputable def tickThreadHbTb (th : ConcThreadStateTb) :
    ConcThreadStateTb :=
  { th with
    hbClocks := { th.hbClocks with
      hbCur := hbTick th.hbClocks.hbCur th.tid } }

/-- Clear `waitEpisodeDepth` once `th.frames` is shallower than its depth. -/
noncomputable def settleWaitEpisodeTb (th : ConcThreadStateTb) :
    ConcThreadStateTb :=
  match th.waitEpisodeDepth with
  | none => th
  | some d =>
    if Nat.blt th.frames.length d then { th with waitEpisodeDepth := none }
    else th

/-- Project `ConcThreadStateTb` to `ConcThreadState` for reusing `ORC11` /
`Op-SC2'` / `FutexSlot` clock helpers. -/
noncomputable def ConcThreadStateTb.toV2 (th : ConcThreadStateTb) :
    ConcThreadState :=
  { tid := th.tid
    frames := th.frames.map (fun f => f.frame)
    moCur := th.moCur, moAcq := th.moAcq, moRel := th.moRel
    sHbCur := th.sHbCur, sHbAcq := th.sHbAcq, sHbRel := th.sHbRel
    hbClocks := th.hbClocks, status := th.status
    scMixed := th.scMixed, scFenced := th.scFenced
    waitEpisodeDepth := th.waitEpisodeDepth }

/-- Project `ConcurrentStateTb` to `ConcurrentState` for reusing `ORC11` /
`Op-SC2'` / `scGate` transition primitives. -/
noncomputable def ConcurrentStateTb.toV2 (s : ConcurrentStateTb) :
    ConcurrentState :=
  { mem := s.mem
    callerMem := s.callerMem
    concExtras := s.concExtras
    threads := s.threads.map ConcThreadStateTb.toV2
    sGlobalSc := s.sGlobalSc
    futexTable := s.futexTable }

/-- Copy updated views, clocks, status, and gate flags from `thV2` into
`th` while setting `frames`. -/
noncomputable def ConcThreadStateTb.withV2Views (th : ConcThreadStateTb)
    (thV2 : ConcThreadState) (frames : List FrameTb) : ConcThreadStateTb :=
  { th with
    frames := frames
    moCur := thV2.moCur, moAcq := thV2.moAcq, moRel := thV2.moRel
    sHbCur := thV2.sHbCur, sHbAcq := thV2.sHbAcq, sHbRel := thV2.sHbRel
    hbClocks := thV2.hbClocks, status := thV2.status
    scMixed := thV2.scMixed, scFenced := thV2.scFenced
    waitEpisodeDepth := thV2.waitEpisodeDepth }

/-- Project thread `th`'s sequential `StateTb` view from `s`. -/
noncomputable def ConcurrentStateTb.toStateTb (s : ConcurrentStateTb)
    (th : ConcThreadStateTb) : StateTb :=
  { frames := th.frames
    nextFrameId := s.nextFrameId
    nextTag := s.nextTag
    tbState := s.tbState
    memTags := s.memTags
    allocRootTags := s.allocRootTags
    callerMem := s.callerMem
    mem := s.mem
    exposedTags := s.exposedTags }

/-- Map one `TbMemAccess` to a non-atomic `MemAccess`. -/
noncomputable def tbAccessToMemAccess (a : TbMemAccess) : MemAccess :=
  { kind := match a.kind with | .read => .read | .write => .write
    allocId := a.allocId
    offset := a.offset
    size := a.size }

/-- Map a list of Tree Borrows synthetic accesses to `MemAccess` entries. -/
noncomputable def tbAccessesToMemAccesses :
    List TbMemAccess → List MemAccess
  | [] => []
  | a :: rest => tbAccessToMemAccess a :: tbAccessesToMemAccesses rest

/-- Check weak-memory data-race freedom for Tree Borrows synthetic accesses
`tbAccs` under thread `tid`'s happens-before clock `hbCur` and record them
into `concExtras`, failing closed with `.error .undefined` on any race. -/
noncomputable def checkAndApplyTbAccesses (tid : ThreadId)
    (hbCur : HbClock) (tbAccs : List TbMemAccess)
    (extras : List AllocConcExtra) :
    Except FaultKind (List AllocConcExtra) :=
  applyMemAccesses tid hbCur (tbAccessesToMemAccesses tbAccs) extras

mutual
  /-- Synthetic non-`.cell` parent accesses emitted by `tbReborrowValCore`
  over `(val, ty)` under `mode`, `implicitWrites`, and `facts`. -/
  noncomputable def tbReborrowValAccessesCore (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode)
      (implicitWrites : Bool) (val : Val) (ty : MirTy)
      (facts : MiriTypeFacts) (ptSizeOpt : Option Nat) :
      List TbMemAccess :=
    if !tyHasRefV2 ty then []
    else
      match val, ty with
      | .ptr p, .ref reqMut pt | .slicePtr p _, .ref reqMut pt =>
        let lenOpt :=
          match val with
          | .slicePtr _ len => Option.some len.toNat
          | _ => Option.none
        match p.allocId, tbPointeeSize pt lenOpt ptSizeOpt with
        | Option.some aid, Option.some sz =>
          let rk :=
            if Mutability.beq reqMut .mut then MiriRefKind.mutable
            else MiriRefKind.shared
          tbReborrowTagRangedAccesses frameIdOpt aid 0 rk false mode
            implicitWrites facts p.offsetBytes.toNat sz
        | _, _ => []
      | .dynPtr p vtId, .ref reqMut (.dynTrait traitId) =>
        match p.allocId, tbDynPointeeSize vtables traitId vtId with
        | Option.some aid, Option.some vtSz =>
          let rk :=
            if Mutability.beq reqMut .mut then MiriRefKind.mutable
            else MiriRefKind.shared
          let effFacts := tbDynRetagFacts reqMut (.dynTrait traitId) facts
          tbReborrowTagRangedAccesses frameIdOpt aid 0 rk false mode
            implicitWrites effFacts p.offsetBytes.toNat vtSz
        | _, _ => []
      | .boxPtr p optLen, .box pt =>
        match p.allocId,
              tbPointeeSize pt (optLen.map UInt64.toNat) ptSizeOpt with
        | Option.some aid, Option.some sz =>
          tbReborrowTagRangedAccesses frameIdOpt aid 0 .mutable true mode
            implicitWrites facts p.offsetBytes.toNat sz
        | _, _ => []
      | .optionVal (Option.some iv), .option inner =>
        tbReborrowValAccessesCore vtables sff frameIdOpt mode
          implicitWrites iv inner facts Option.none
      | .tuple vs, .tuple ts =>
        tbReborrowValAccessesList vtables sff frameIdOpt mode
          implicitWrites vs ts facts
      | .tuple vs, .struct_ lay ts =>
        tbReborrowStructFieldAccesses vtables sff frameIdOpt mode
          implicitWrites lay.id 0 vs ts
      | .tuple vs, .recAdt id defn =>
        match unfoldRecV2 id defn with
        | .struct_ lay ts =>
          tbReborrowStructFieldAccesses vtables sff frameIdOpt mode
            implicitWrites lay.id 0 vs ts
        | _ => []
      | .array vs, .array elem _ =>
        tbReborrowValAccessesArray vtables sff frameIdOpt mode
          implicitWrites vs elem facts
      | .adtVal vi pv, .adtEnum _ variants =>
        match Trusted.MirSemantics.getElem? variants vi with
        | Option.some vTy =>
          tbReborrowValAccessesCore vtables sff frameIdOpt mode
            implicitWrites pv vTy facts Option.none
        | Option.none => []
      | .adtVal vi pv, .recAdt id defn =>
        match unfoldRecV2 id defn with
        | .adtEnum _ variants =>
          match Trusted.MirSemantics.getElem? variants vi with
          | Option.some vTy =>
            tbReborrowValAccessesCore vtables sff frameIdOpt mode
              implicitWrites pv vTy facts Option.none
          | Option.none => []
        | _ => []
      | _, _ => []

  noncomputable def tbReborrowValAccessesList (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode)
      (implicitWrites : Bool) :
      List Val → List MirTy → MiriTypeFacts → List TbMemAccess
    | v :: vs, t :: ts, facts =>
      tbReborrowValAccessesCore vtables sff frameIdOpt mode
        implicitWrites v t facts Option.none ++
      tbReborrowValAccessesList vtables sff frameIdOpt mode
        implicitWrites vs ts facts
    | _, _, _ => []

  noncomputable def tbReborrowStructFieldAccesses
      (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode)
      (implicitWrites : Bool) (structId : Nat) :
      Nat → List Val → List MirTy → List TbMemAccess
    | idx, v :: vs, t :: ts =>
      let fFacts := lookupStructFieldFacts structId idx sff
      tbReborrowValAccessesCore vtables sff frameIdOpt mode
        implicitWrites v t fFacts Option.none ++
      tbReborrowStructFieldAccesses vtables sff frameIdOpt mode
        implicitWrites structId (idx + 1) vs ts
    | _, _, _ => []

  noncomputable def tbReborrowValAccessesArray (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode)
      (implicitWrites : Bool) :
      List Val → MirTy → MiriTypeFacts → List TbMemAccess
    | v :: vs, elem, facts =>
      tbReborrowValAccessesCore vtables sff frameIdOpt mode
        implicitWrites v elem facts Option.none ++
      tbReborrowValAccessesArray vtables sff frameIdOpt mode
        implicitWrites vs elem facts
    | [], _, _ => []
end

/-- Synthetic non-`.cell` parent accesses emitted by `tbReborrowVal`. -/
noncomputable def tbReborrowValAccesses (vtables : List VTableDesc)
    (sff : List ((Nat × Nat) × MiriTypeFacts)) (frameIdOpt : Option Nat)
    (mode : MiriRetagMode) (implicitWrites : Bool) (ty : MirTy) (val : Val)
    (facts : MiriTypeFacts) (ptSizeOpt : Option Nat) : List TbMemAccess :=
  if !tyHasRefV2 ty then []
  else
    tbReborrowValAccessesCore vtables sff frameIdOpt mode implicitWrites
      val ty facts ptSizeOpt

/-- Synthetic non-`.cell` `FnEntry` accesses across callee parameters
`[1..=argCount]` (mirroring `tbRetagParamsLoop`). -/
noncomputable def tbRetagParamsAccesses (vtables : List VTableDesc)
    (tmeta : TbTypeMeta) :
    Nat → List MirTy → List Val → List TbMemAccess
  | idx, ty :: tys, v :: vs =>
    tbReborrowValAccesses vtables tmeta.structFieldFacts (Option.some 1)
      .fnEntry tmeta.implicitWrites ty v
      (lookupLocalFacts idx tmeta.localFacts)
      (lookupPointeeSize idx tmeta.pointeeSizes) ++
    tbRetagParamsAccesses vtables tmeta (idx + 1) tys vs
  | _, _, _ => []

/-- Collect normal deallocation and TB `FnExit` accesses across caller frames
skipped by `.continue_` during stack unwind (`propagateUnwindTb`). -/
noncomputable def tbPropagateUnwindAccesses (p : Program)
    (mem : MemoryState) (tb : MiriTbState) :
    List FrameTb → List MemAccess × List TbMemAccess
  | [] => ([], [])
  | caller :: rest =>
    match activeFrameBody p caller.frame with
    | none => ([], [])
    | some cBody =>
      match Trusted.MirSemantics.getElem? cBody.basicBlocks
          caller.frame.blockIdx with
      | none => ([], [])
      | some cBb =>
        if !Nat.beq caller.frame.stmtIdx cBb.statements.length then ([], [])
        else
          match cBb.terminator with
          | .call _ _ _ _ .continue_ | .callNe _ _ _ _ .continue_
          | .vtableCall _ _ _ _ _ .continue_
          | .callIndirect _ _ _ _ _ .continue_ =>
            let normHere := deallocateFrameAccesses mem caller.frame.locals
            let tbHere := tbExitCallFrameAccesses mem tb caller.frameId
            let (normRest, tbRest) :=
              tbPropagateUnwindAccesses p mem tb rest
            (normHere ++ normRest, tbHere ++ tbRest)
          | _ => ([], [])

/-- Normal and TB synthetic accesses for non-atomic `Rvalue` evaluation
under `TbTypeMeta` (using TB-aware operand and raw-pointer reborrow
resolution). -/
noncomputable def rvalueAccessesTb (vtables : List VTableDesc)
    (tmeta : TbTypeMeta) (dstIdOpt : Option LocalId)
    (bodyLocals : List MirTy) (locals : List LocalSlot)
    (lTags : List TbTagVal) (st : StateTb) (dstTy : MirTy) (rv : Rvalue) :
    List MemAccess × List TbMemAccess :=
  let mem := st.mem
  let dstFacts :=
    match dstIdOpt with
    | Option.some id => lookupLocalFacts id tmeta.localFacts
    | Option.none => { isFreeze := true }
  let dstPtSize :=
    match dstIdOpt with
    | Option.some id => lookupPointeeSize id tmeta.pointeeSizes
    | Option.none => Option.none
  match rv with
  | .use op => (operandReadAccesses bodyLocals locals mem op, [])
  | .useRetag op =>
    let baseReads := operandReadAccesses bodyLocals locals mem op
    let tbAccs :=
      if !tmeta.retagSafeUse then []
      else
        match evalOperandToSlotTb bodyLocals locals lTags st op with
        | .ok (ty, Option.some v, _, _, _, _) =>
          tbReborrowValAccesses vtables tmeta.structFieldFacts Option.none
            .default_ false ty v dstFacts dstPtSize
        | _ => []
    (baseReads, tbAccs)
  | .binaryOp _ lhs rhs =>
    (operandReadAccesses bodyLocals locals mem lhs ++
      operandReadAccesses bodyLocals locals mem rhs, [])
  | .unaryOp _ op => (operandReadAccesses bodyLocals locals mem op, [])
  | .cast .unsize op castTy | .cast .boxAsRef op castTy =>
    let baseReads := operandReadAccesses bodyLocals locals mem op
    let tbAccs :=
      match evalOperandToSlotTb bodyLocals locals lTags st op with
      | .ok (_, Option.some v, _, _, _, _) =>
        tbReborrowValAccesses vtables tmeta.structFieldFacts Option.none
          .default_ false castTy v dstFacts dstPtSize
      | _ => []
    (baseReads, tbAccs)
  | .cast _ op _ | .reifyFnPtr _ op _ =>
    (operandReadAccesses bodyLocals locals mem op, [])
  | .discriminant p => (placeReadAccesses bodyLocals locals mem p, [])
  | .ref reqMut p =>
    let baseReads :=
      match p.projection with
      | .deref :: _ =>
        localSlotReadAccess bodyLocals locals p.localId ++
          indexProjReadAccesses bodyLocals locals p.projection
      | projs => indexProjReadAccesses bodyLocals locals projs
    let refDstId := dstIdOpt.getD 0
    let tbAccs :=
      match p.projection with
      | [] =>
        match Trusted.MirSemantics.getElem? locals p.localId with
        | some (.indirect _) =>
          match evalRefRvalueTb tmeta refDstId bodyLocals locals lTags st
              dstTy reqMut p vtables with
          | .ok (v, _, _, _, _) =>
            tbReborrowValAccesses vtables tmeta.structFieldFacts
              Option.none .default_ false dstTy v dstFacts dstPtSize
          | .error _ => []
        | _ => []
      | _ =>
        match evalRefRvalueTb tmeta refDstId bodyLocals locals lTags st
            dstTy reqMut p vtables with
        | .ok (v, _, _, _, _) =>
          tbReborrowValAccesses vtables tmeta.structFieldFacts Option.none
            .default_ false dstTy v dstFacts dstPtSize
        | .error _ => []
    (baseReads, tbAccs)
  | .addressOf _ p | .fakeAddressOf p =>
    (match p.projection with
     | .deref :: _ =>
       localSlotReadAccess bodyLocals locals p.localId ++
         indexProjReadAccesses bodyLocals locals p.projection
     | projs => indexProjReadAccesses bodyLocals locals projs, [])
  | .aggregateTuple fs | .aggregateArray _ fs | .aggregateStruct _ fs
  | .aggregateAdtEnum _ _ fs =>
    (operandsReadAccesses bodyLocals locals mem fs, [])
  | .repeat_ op _ _ | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateUnion _ _ op =>
    (operandReadAccesses bodyLocals locals mem op, [])
  | .aggregateRange _ s e | .aggregateRawPtr _ _ s e =>
    (operandReadAccesses bodyLocals locals mem s ++
      operandReadAccesses bodyLocals locals mem e, [])
  | .aggregateOption _ _ (some op) =>
    (operandReadAccesses bodyLocals locals mem op, [])
  | .aggregateOption _ _ none | .aggregateOrdering _ | .unsupported =>
    ([], [])

/-- Normal and TB transient-protector accesses for non-atomic `CoreCallOp`s
under `MirProfileV3Tb`. -/
noncomputable def nonAtomicCoreOpAccessesTb (vtables : List VTableDesc)
    (tmeta : TbTypeMeta) (mem : MemoryState) (op : CoreCallOp)
    (args : List Operand) (argVals : List (MirTy × Val)) :
    Except FaultKind (List MemAccess × List TbMemAccess) :=
  let recvFacts :=
    match tbCoreRecvFacts tmeta args argVals with
    | .ok rf => rf
    | .error _ => { isFreeze := true }
  let sliceRetag (reqMut : Mutability) (pt : MirTy) (inVal : Val)
      (impW : Bool) : List TbMemAccess :=
    tbReborrowValAccesses vtables tmeta.structFieldFacts (Option.some 1)
      .fnEntry impW (.ref reqMut pt) inVal recvFacts Option.none
  match op, argVals with
  | .memSizeOfVal ty, [(.ref .shared _, argVal)]
  | .memAlignOfVal ty, [(.ref .shared _, argVal)] =>
    .ok ([], sliceRetag .shared ty argVal tmeta.implicitWrites)
  | .sliceSplitAt reqMut elem, [(.ref _ (.slice _), argVal), _] =>
    .ok ([], sliceRetag reqMut (.slice elem) argVal tmeta.implicitWrites)
  | .sliceLen, [(.ref _ pt, argVal)]
  | .sliceAsPtr _, [(.ref .shared pt, argVal)]
  | .sliceIsEmpty _, [(.ref _ pt, argVal)] =>
    .ok ([], sliceRetag .shared pt argVal tmeta.implicitWrites)
  | .sliceLen, [(.rawPtr _ (.slice _), _)] => .ok ([], [])
  | .sliceAsMutPtr elem, [(.ref .mut (.slice _), argVal)] =>
    .ok ([], sliceRetag .mut (.slice elem) argVal false)
  | .sliceGetUncheckedRangeTo, [(.ref inMut pt, argVal), _]
  | .sliceGetUncheckedRangeFrom, [(.ref inMut pt, argVal), _]
  | .sliceGetUncheckedRange, [(.ref inMut pt, argVal), _]
  | .sliceGetUncheckedIndex, [(.ref inMut pt, argVal), _] =>
    .ok ([], sliceRetag inMut pt argVal tmeta.implicitWrites)
  | .sliceGet elem, [(.ref .shared (.slice _), argVal), _] =>
    .ok ([], sliceRetag .shared (.slice elem) argVal tmeta.implicitWrites)
  | .sliceIndexRange reqMut elem, [(.ref _ (.slice _), argVal), _]
  | .sliceIndexRangeFrom reqMut elem, [(.ref _ (.slice _), argVal), _] =>
    .ok ([], sliceRetag reqMut (.slice elem) argVal tmeta.implicitWrites)
  | .sliceFromRawParts _, _ | .sliceFromRawPartsMut _, _
  | .cellNew _, _ | .cellIntoInner _, _ => .ok ([], [])
  | .unsafeCellGet _, [(.ref .shared wrapperTy, argVal)]
  | .cellAsPtr _, [(.ref .shared wrapperTy, argVal)] =>
    .ok ([], sliceRetag .shared wrapperTy argVal tmeta.implicitWrites)
  | .unsafeCellGetMut _, [(.ref .mut wrapperTy, argVal)]
  | .cellGetMut _, [(.ref .mut wrapperTy, argVal)] =>
    .ok ([], sliceRetag .mut wrapperTy argVal tmeta.implicitWrites)
  | .cellGet inner, [(.ref .shared wrapperTy, .ptr p)] =>
    let tbA := sliceRetag .shared wrapperTy (.ptr p) tmeta.implicitWrites
    match p.allocId, layoutOfTyV2 inner with
    | some aid, some lay =>
      .ok ([{ kind := .read, allocId := aid,
              offset := p.offsetBytes.toNat, size := lay.size }], tbA)
    | _, _ => .ok ([], tbA)
  | .cellSet inner, [(.ref .shared wrapperTy, .ptr p), _]
  | .cellReplace inner, [(.ref .shared wrapperTy, .ptr p), _] =>
    let tbA := sliceRetag .shared wrapperTy (.ptr p) tmeta.implicitWrites
    match p.allocId, layoutOfTyV2 inner with
    | some aid, some lay =>
      .ok ([{ kind := .read, allocId := aid,
              offset := p.offsetBytes.toNat, size := lay.size },
            { kind := .write, allocId := aid,
              offset := p.offsetBytes.toNat, size := lay.size }], tbA)
    | _, _ => .ok ([], tbA)
  | .ptrCopyNonoverlapping _ elem,
      [(.rawPtr _ _, .ptr srcP), (.rawPtr .mut _, .ptr dstP),
       (.int .isize false, .scalar countSv)] =>
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      let tot := (truncateBits .isize countSv.bits).toNat * lay.size
      if Nat.beq tot 0 then .ok ([], [])
      else
        let rA := match srcP.allocId with
          | some aid => [{ kind := .read, allocId := aid,
                           offset := srcP.offsetBytes.toNat, size := tot }]
          | none => []
        let wA := match dstP.allocId with
          | some aid => [{ kind := .write, allocId := aid,
                           offset := dstP.offsetBytes.toNat, size := tot }]
          | none => []
        .ok (rA ++ wA, [])
  | .ptrCopyFromNonoverlapping elem,
      [(.rawPtr .mut _, .ptr dstP), (.rawPtr .shared _, .ptr srcP),
       (.int .isize false, .scalar countSv)] =>
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      let tot := (truncateBits .isize countSv.bits).toNat * lay.size
      if Nat.beq tot 0 then .ok ([], [])
      else
        let rA := match srcP.allocId with
          | some aid => [{ kind := .read, allocId := aid,
                           offset := srcP.offsetBytes.toNat, size := tot }]
          | none => []
        let wA := match dstP.allocId with
          | some aid => [{ kind := .write, allocId := aid,
                           offset := dstP.offsetBytes.toNat, size := tot }]
          | none => []
        .ok (rA ++ wA, [])
  | .panicAbort, [(.ref .shared .str, .slicePtr p len)] =>
    let tbA := sliceRetag .shared .str (.slicePtr p len) tmeta.implicitWrites
    match p.allocId with
    | some aid =>
      .ok ([{ kind := .read, allocId := aid,
              offset := p.offsetBytes.toNat, size := len.toNat }], tbA)
    | none => .ok ([], tbA)
  | .panicAbort, _ => .ok ([], [])
  | _, _ =>
    match nonAtomicCoreOpAccesses mem op argVals with
    | .error k => .error k
    | .ok accs => .ok (accs, [])

/-- Collect both normal MIR memory accesses and Tree Borrows synthetic
`FnEntry` / `FnExit` / reborrow accesses for the current step of `f`. -/
noncomputable def stepAccessesV3Tb (p : Program) (progMeta : TbProgramMeta)
    (body : Body) (f : FrameTb) (rest : List FrameTb) (st : StateTb) :
    Except FaultKind (List MemAccess × List TbMemAccess) :=
  let bMeta := lookupBodyTbMeta f.frame.defId progMeta.bodyMeta
  match Trusted.MirSemantics.getElem? body.basicBlocks f.frame.blockIdx with
  | none => .error .unsupported
  | some bb =>
    match Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx with
    | some .nop => .ok ([], [])
    | some (.storageLive id) | some (.storageDead id) =>
      match Trusted.MirSemantics.getElem? f.frame.locals id with
      | some slot => .ok (deallocateLocalAccess st.mem slot, [])
      | none => .error .unsupported
    | some (.assign dst rvalue) =>
      match placeStaticTyV2 body.locals dst with
      | none => .error .unsupported
      | some dstTy =>
        let dstIdOpt :=
          if dst.projection.isEmpty then Option.some dst.localId
          else Option.none
        let (rvNorm, rvTb) :=
          rvalueAccessesTb body.vtables bMeta dstIdOpt body.locals
            f.frame.locals f.localTags st dstTy rvalue
        let dstAccs :=
          destReadAndWriteAccesses body.locals f.frame.locals st.mem dst
            dstTy
        .ok (rvNorm ++ dstAccs, rvTb)
    | some (.placeMention place) =>
      .ok (indexProjReadAccesses body.locals f.frame.locals
             place.projection ++
        match place.projection with
        | .deref :: _ =>
          localSlotReadAccess body.locals f.frame.locals place.localId
        | _ => [], [])
    | some (.intrinsicAssume cond) =>
      .ok (operandReadAccesses body.locals f.frame.locals st.mem cond, [])
    | some (.intrinsicCopyNonoverlapping elem src dst count) =>
      let argReads :=
        operandsReadAccesses body.locals f.frame.locals st.mem
          [src, dst, count]
      match evalArgOperandsTb body.locals f.frame.locals f.localTags st
          [src, dst, count] with
      | .ok ([(.rawPtr .shared _, .ptr srcP),
              (.rawPtr .mut _, .ptr dstP),
              (.int .isize false, .scalar countSv)], _, _, _, _) =>
        match layoutOfTyV2 elem with
        | none => .error .unsupported
        | some lay =>
          let tot := (truncateBits .isize countSv.bits).toNat * lay.size
          if Nat.beq tot 0 then .ok (argReads, [])
          else
            let rA := match srcP.allocId with
              | some aid => [{ kind := .read, allocId := aid,
                               offset := srcP.offsetBytes.toNat,
                               size := tot }]
              | none => []
            let wA := match dstP.allocId with
              | some aid => [{ kind := .write, allocId := aid,
                               offset := dstP.offsetBytes.toNat,
                               size := tot }]
              | none => []
            .ok (argReads ++ rA ++ wA, [])
      | _ => .ok (argReads, [])
    | some (.setDiscriminant place _) =>
      match placeStaticTyV2 body.locals place with
      | none => .error .unsupported
      | some dstTy =>
        .ok (destReadAndWriteAccesses body.locals f.frame.locals st.mem
               place dstTy, [])
    | some .unsupported => .error .unsupported
    | none =>
      if Nat.beq f.frame.stmtIdx bb.statements.length then
        match bb.terminator with
        | .goto _ | .unreachable => .ok ([], [])
        | .switchInt discr _ =>
          .ok (operandReadAccesses body.locals f.frame.locals st.mem
                 discr, [])
        | .assert cond expected msg _ unwind =>
          let condReads :=
            operandReadAccesses body.locals f.frame.locals st.mem cond
          let unwindAccs :=
            match evalOperandToSlotTb body.locals f.frame.locals
                f.localTags st cond with
            | .ok (.bool, some (.bool b), _, _, _, _) =>
              if b != expected && assertMsgMayPanicV2 msg p.overflowChecks
                  && !p.hasLocalPanicHandler then
                match p.panicStrategy, unwind with
                | .unwind, .continue_ =>
                  let (uNorm, uTb) :=
                    tbPropagateUnwindAccesses p st.mem st.tbState rest
                  (deallocateFrameAccesses st.mem f.frame.locals ++ uNorm,
                   tbExitCallFrameAccesses st.mem st.tbState f.frameId ++
                     uTb)
                | _, _ => ([], [])
              else ([], [])
            | _ => ([], [])
          .ok (condReads ++ unwindAccs.1, unwindAccs.2)
        | .return_ =>
          let retRead :=
            localSlotReadAccess body.locals f.frame.locals 0
          let tbExitAccs :=
            tbExitCallFrameAccesses st.mem st.tbState f.frameId
          let frameDeallocs :=
            deallocateFrameAccesses st.mem f.frame.locals
          let retReborrowAccs :=
            match Trusted.MirSemantics.getElem? body.locals 0,
                  Trusted.MirSemantics.getElem? f.frame.locals 0 with
            | some retTy, some slot =>
              match loadSlotPtrVal st.mem retTy slot with
              | some v =>
                tbReborrowValAccesses p.vtables bMeta.structFieldFacts
                  Option.none .default_ false retTy v
                  (lookupLocalFacts 0 bMeta.localFacts)
                  (lookupPointeeSize 0 bMeta.pointeeSizes)
              | none => []
            | _, _ => []
          let callerWrites :=
            match rest, f.frame.retDst? with
            | caller :: _, some dst =>
              match activeFrameBody p caller.frame,
                    Trusted.MirSemantics.getElem? body.locals 0 with
              | some cBody, some retTy =>
                destReadAndWriteAccesses cBody.locals caller.frame.locals
                  st.mem dst retTy
              | _, _ => []
            | _, _ => []
          .ok (retRead ++ callerWrites ++ frameDeallocs,
               tbExitAccs ++ retReborrowAccs)
        | .unwindResume =>
          if !bb.cleanup || p.hasLocalPanicHandler then .ok ([], [])
          else match p.panicStrategy with
          | .abort => .ok ([], [])
          | .unwind =>
            let (uNorm, uTb) :=
              tbPropagateUnwindAccesses p st.mem st.tbState rest
            .ok (deallocateFrameAccesses st.mem f.frame.locals ++ uNorm,
                 tbExitCallFrameAccesses st.mem st.tbState f.frameId ++ uTb)
        | .call callee args dst _ _ | .callNe callee args dst _ _ =>
          let argReads :=
            operandsReadAccesses body.locals f.frame.locals st.mem args
          let tbEntryAccs :=
            match Trusted.MirSemantics.getElem? p.bodies callee,
                  evalArgOperandsTb body.locals f.frame.locals f.localTags
                    st args with
            | some calleeBody, .ok (typedArgs, _, _, _, _) =>
              let paramTys :=
                (calleeBody.locals.drop 1).take calleeBody.argumentCount
              let calleeMeta := lookupBodyTbMeta callee progMeta.bodyMeta
              tbRetagParamsAccesses p.vtables calleeMeta 1 paramTys
                (argValues typedArgs)
            | _, _ => []
          let dstReads :=
            match placeStaticTyV2 body.locals dst with
            | some dstTy =>
              destReadAndWriteAccesses body.locals f.frame.locals st.mem
                dst dstTy
            | none => []
          .ok (argReads ++ dstReads, tbEntryAccs)
        | .vtableCall _ slotIdx args dst _ _ =>
          let argReads :=
            operandsReadAccesses body.locals f.frame.locals st.mem args
          let tbEntryAccs :=
            match evalArgOperandsTb body.locals f.frame.locals f.localTags
                st args with
            | .ok ((.ref _ (.dynTrait _), .dynPtr recvPtr vtId) :: restT,
                   _, _, _, _) =>
              match Trusted.MirSemantics.getElem? p.vtables vtId with
              | some vt =>
                match findVTableMethodSlotV2 slotIdx vt.methods with
                | some entry =>
                  match Trusted.MirSemantics.getElem? p.bodies
                      entry.callee with
                  | some calleeBody =>
                    let paramTys :=
                      (calleeBody.locals.drop 1).take
                        calleeBody.argumentCount
                    let calleeMeta :=
                      lookupBodyTbMeta entry.callee progMeta.bodyMeta
                    let calleeArgs := .ptr recvPtr :: argValues restT
                    tbRetagParamsAccesses p.vtables calleeMeta 1 paramTys
                      calleeArgs
                  | none => []
                | none => []
              | none => []
            | _ => []
          let dstReads :=
            match placeStaticTyV2 body.locals dst with
            | some dstTy =>
              destReadAndWriteAccesses body.locals f.frame.locals st.mem
                dst dstTy
            | none => []
          .ok (argReads ++ dstReads, tbEntryAccs)
        | .callIndirect _ func args dst _ _ =>
          let argReads :=
            operandReadAccesses body.locals f.frame.locals st.mem func ++
            operandsReadAccesses body.locals f.frame.locals st.mem args
          let tbEntryAccs :=
            match evalOperandToSlotTb body.locals f.frame.locals
                f.localTags st func with
            | .ok (.fnPtr _, some (.ptr fp), _, locals0, lTags0, st0) =>
              match fp.allocId, fp.offsetBytes.toNat with
              | some 0, callee + 1 =>
                match Trusted.MirSemantics.getElem? p.bodies callee,
                      evalArgOperandsTb body.locals locals0 lTags0 st0
                        args with
                | some calleeBody, .ok (typedArgs, _, _, _, _) =>
                  let paramTys :=
                    (calleeBody.locals.drop 1).take calleeBody.argumentCount
                  let calleeMeta :=
                    lookupBodyTbMeta callee progMeta.bodyMeta
                  tbRetagParamsAccesses p.vtables calleeMeta 1 paramTys
                    (argValues typedArgs)
                | _, _ => []
              | _, _ => []
            | _ => []
          let dstReads :=
            match placeStaticTyV2 body.locals dst with
            | some dstTy =>
              destReadAndWriteAccesses body.locals f.frame.locals st.mem
                dst dstTy
            | none => []
          .ok (argReads ++ dstReads, tbEntryAccs)
        | .sysrootCall _ args dst _ _ =>
          let argReads :=
            operandsReadAccesses body.locals f.frame.locals st.mem args
          let dstReads :=
            match placeStaticTyV2 body.locals dst with
            | some dstTy =>
              destReadAndWriteAccesses body.locals f.frame.locals st.mem
                dst dstTy
            | none => []
          .ok (argReads ++ dstReads, [])
        | .coreCall op args dst target unwind =>
          let argReads :=
            operandsReadAccesses body.locals f.frame.locals st.mem args
          let opRes :=
            match evalArgOperandsTb body.locals f.frame.locals f.localTags
                st args with
            | .ok (typedVals, _, _, _, st1) =>
              nonAtomicCoreOpAccessesTb body.vtables bMeta st1.mem op args
                typedVals
            | .error _ => .ok ([], [])
          match opRes with
          | .error k => .error k
          | .ok (opNorm, opTb) =>
            let dstAccs :=
              match placeStaticTyV2 body.locals dst with
              | some dstTy =>
                destReadAndWriteAccesses body.locals f.frame.locals st.mem
                  dst dstTy
              | none => []
            let unwindAccs :=
              match op, target, p.panicStrategy, unwind with
              | .panicAbort, none, .unwind, .continue_ =>
                if p.hasLocalPanicHandler then ([], [])
                else
                  let (uNorm, uTb) :=
                    tbPropagateUnwindAccesses p st.mem st.tbState rest
                  (deallocateFrameAccesses st.mem f.frame.locals ++ uNorm,
                   tbExitCallFrameAccesses st.mem st.tbState f.frameId ++
                     uTb)
              | _, _, _, _ => ([], [])
            .ok (argReads ++ opNorm ++ dstAccs ++ unwindAccs.1,
                 opTb ++ unwindAccs.2)
        | .callVia _ _ _ _ _ _ | .osSync _ _ _ _ _ | .drop _ _ _
        | .unsupported =>
          .error .unsupported
      else
        .error .unsupported

/-- Release protector frames when a thread finishes (`.done`). -/
noncomputable def tbReleaseFramesOnDone (mem : MemoryState)
    (tb : MiriTbState) : List FrameTb → MiriTbState
  | [] => tb
  | fr :: rest =>
    let tb1 :=
      match miriExitCallFrame mem tb fr.frameId with
      | .ok tb' => tb'
      | .err _ _ => tb
    tbReleaseFramesOnDone mem tb1 rest

/-- Execute one non-atomic MIR + Tree Borrows step for thread `tid` via
`evalStepTbWith`, checking weak-memory data-race freedom and updating
`MemoryCellClocks` for BOTH normal MIR memory accesses and synthetic Tree
Borrows `FnEntry` reborrow / `FnExit` protector-release accesses. -/
noncomputable def evalNonAtomicConcStepV3Tb (p : Program)
    (progMeta : TbProgramMeta) (tid : ThreadId) (s : ConcurrentStateTb)
    (th : ConcThreadStateTb) : StepResult ConcurrentStateTb TerminalOut :=
  match th.frames with
  | [] => .fault .unsupported
  | f :: restFrames =>
    match activeFrameBody p f.frame with
    | none => .fault .unsupported
    | some body =>
      let st0 := s.toStateTb th
      match stepAccessesV3Tb p progMeta body f restFrames st0 with
      | .error k => .fault k
      | .ok (normAccs, tbAccs) =>
        match applyMemAccesses tid th.hbClocks.hbCur normAccs
            s.concExtras with
        | .error k => .fault k
        | .ok ex1 =>
          match checkAndApplyTbAccesses tid th.hbClocks.hbCur tbAccs
              ex1 with
          | .error k => .fault k
          | .ok ex2 =>
            match evalStepTbWith p progMeta 0 st0 with
            | .fault k => .fault k
            | .done out =>
              let tbDone :=
                match out with
                | .returned _ | .unwound _ =>
                  tbReleaseFramesOnDone s.mem s.tbState th.frames
                | .aborted _ => s.tbState
              let thDone := tickThreadHbTb (settleWaitEpisodeTb
                { th with frames := [], status := .finished out })
              .step { s with
                tbState := tbDone
                concExtras := syncExtrasWithMem s.mem ex2
                threads := listSet s.threads tid thDone }
            | .step seqNext =>
              let thNext := tickThreadHbTb (settleWaitEpisodeTb
                { th with frames := seqNext.frames })
              .step { s with
                mem := seqNext.mem
                callerMem := seqNext.callerMem
                tbState := seqNext.tbState
                nextFrameId := seqNext.nextFrameId
                nextTag := seqNext.nextTag
                memTags := seqNext.memTags
                allocRootTags := seqNext.allocRootTags
                exposedTags := seqNext.exposedTags
                concExtras := syncExtrasWithMem seqNext.mem ex2
                threads := listSet s.threads tid thNext }

/-- Reconstruct tag for an atomic load/RMW result value of type `inner` at
`(aid, off)`. Returns `.none` for scalar/bool atomics and the stored or
root-stamped pointer tag for `AtomicPtr`. -/
noncomputable def tbAtomicReadValTag (st : StateTb) (aid off : Nat)
    (inner : MirTy) (v : Val) : TbTagVal :=
  match inner with
  | .rawPtr _ _ =>
    match tbLookupMemTag aid off st.memTags with
    | some t => .ptrTag (some t)
    | none => tbStampValFromRoots st.allocRootTags v
  | _ => .none

/-- Commit an atomic/futex call result to `dst` in `f : FrameTb`, keeping
`localTags` and all `StateTb` fields consistent while applying clock/view
updates from `thV2Post`. -/
noncomputable def finishAtomicConcStepV3Tb (tid : ThreadId) (body : Body)
    (f : FrameTb) (s : ConcurrentStateTb) (th : ConcThreadStateTb)
    (locals1 : List LocalSlot) (lTags1 : List TbTagVal) (st1 : StateTb)
    (argReadAccs : List MemAccess) (dst : Place)
    (target : Option BasicBlockId) (retVal : Val) (retTag : TbTagVal)
    (memPost : MemoryState) (extrasPost : List AllocConcExtra)
    (thV2Post : ConcThreadState) (sGlobalScPost : MoView) :
    StepResult ConcurrentStateTb TerminalOut :=
  match applyMemAccesses tid th.hbClocks.hbCur argReadAccs extrasPost with
  | .error k => .fault k
  | .ok ex1 =>
    match placeStaticTyV2 body.locals dst, target with
    | some dstTy, some bbNext =>
      if !Nat.blt bbNext body.basicBlocks.length then .fault .unsupported
      else
        let dstAccs :=
          destReadAndWriteAccesses body.locals locals1 memPost dst dstTy
        match writePlaceTb body.locals locals1 lTags1
            { st1 with mem := memPost } dst dstTy retVal retTag with
        | .error k => .fault k
        | .ok (locals2, lTags2, stFinal) =>
          match applyMemAccesses tid thV2Post.hbClocks.hbCur dstAccs ex1 with
          | .error k => .fault k
          | .ok ex2 =>
            let f' : FrameTb :=
              { f with
                frame := { f.frame with
                  blockIdx := bbNext, stmtIdx := 0, locals := locals2 }
                localTags := lTags2 }
            let thFinal := tickThreadHbTb
              (th.withV2Views thV2Post (f' :: th.frames.drop 1))
            .step { s with
              mem := stFinal.mem
              tbState := stFinal.tbState
              nextFrameId := stFinal.nextFrameId
              nextTag := stFinal.nextTag
              memTags := stFinal.memTags
              allocRootTags := stFinal.allocRootTags
              exposedTags := stFinal.exposedTags
              concExtras := syncExtrasWithMem stFinal.mem ex2
              threads := listSet s.threads tid thFinal
              sGlobalSc := sGlobalScPost }
    | _, _ => .fault .unsupported

/-- Execute one atomic fetch-RMW step on `ConcurrentStateTb` via
`applyAtomicRmwGated` and Tree Borrows access checking. -/
noncomputable def evalAtomicFetchRmwConcTb (rmwOp : AtomicRmwBinOp)
    (tid : ThreadId) (body : Body) (f : FrameTb) (s : ConcurrentStateTb)
    (th : ConcThreadStateTb) (act : ConcThreadAction)
    (locals1 : List LocalSlot) (lTags1 : List TbTagVal) (st1 : StateTb)
    (argReadAccs : List MemAccess) (dst : Place)
    (target : Option BasicBlockId) (inner argInner : MirTy) (p : PtrVal)
    (t0 : TbTagVal) (rhsTy : MirTy) (rhsVal ordVal : Val) :
    Option (StepResult ConcurrentStateTb TerminalOut) :=
  match inner, rhsVal, placeStaticTyV2 body.locals dst with
  | .int w sgn, .scalar rhsSv, some dstTy =>
    if !MirTy.beq inner argInner || !MirTy.beq rhsTy inner ||
        !MirTy.beq dstTy inner then
      some (.fault .unsupported)
    else match decodeAtomicOrdV2 ordVal with
    | .error k => some (.fault k)
    | .ok ord =>
      match refValidInMemTb st1.mem .shared (.atomic inner) (.ptr p)
              { isFreeze := false } Option.none,
            p.allocId, layoutOfTyV2 inner with
      | .error k, _, _ => some (.fault k)
      | .ok (), none, _ => some (.fault .undefined)
      | .ok (), _, none => some (.fault .unsupported)
      | .ok (), some aid, some lay =>
        match tbAccessMem st1 (some aid) (tbExtractPtrTag? t0)
            p.offsetBytes.toNat lay.size .write with
        | .error k => some (.fault k)
        | .ok st2 =>
          match act with
          | .atomicSelect msgIdx _ toTs _ =>
            let computeNext (bs : List AllocByte) :
                Except FaultKind (List AllocByte) :=
              match decodeValV2 profileV2TargetEndian inner bs with
              | .error k => .error k
              | .ok none => .error .undefined
              | .ok (some (.scalar curSv)) =>
                match evalAtomicRmwIntVal rmwOp w sgn curSv rhsSv with
                | .error k => .error k
                | .ok nextSv =>
                  encodeValV2 profileV2TargetEndian inner (.scalar nextSv)
              | .ok (some _) => .error .undefined
            let sV2 := { s.toV2 with mem := st2.mem }
            match applyAtomicRmwGated tid ord aid p.offsetBytes.toNat
                lay.size msgIdx toTs computeNext sV2 th.toV2 with
            | none => none
            | some (.error k) => some (.fault k)
            | some (.ok (oldBs, mem2, ex2, thV2', sGlobalSc')) =>
              match decodeValV2 profileV2TargetEndian inner oldBs with
              | .error k => some (.fault k)
              | .ok none => some (.fault .undefined)
              | .ok (some curVal) =>
                some (finishAtomicConcStepV3Tb tid body f s th locals1
                  lTags1 st2 argReadAccs dst target curVal .none mem2 ex2
                  thV2' sGlobalSc')
          | _ => none
  | _, _, _ => some (.fault .unsupported)

/-- Execute one synchronizing atomic `CoreCallOp` on `ConcurrentStateTb`,
reusing `ORC11` + `Op-SC2'` + `scGate` primitives while enforcing Tree
Borrows tag permissions and preserving `StateTb` / `localTags`. -/
noncomputable def evalAtomicConcCallV3Tb (tid : ThreadId) (body : Body)
    (f : FrameTb) (s : ConcurrentStateTb) (th : ConcThreadStateTb)
    (act : ConcThreadAction) (op : CoreCallOp) (args : List Operand)
    (dst : Place) (target : Option BasicBlockId) :
    Option (StepResult ConcurrentStateTb TerminalOut) :=
  match evalArgOperandsTb body.locals f.frame.locals f.localTags
          (s.toStateTb th) args,
        placeStaticTyV2 body.locals dst with
  | .error k, _ => some (.fault k)
  | .ok _, none => some (.fault .unsupported)
  | .ok (argVals, argTags, locals1, lTags1, st1), some dstTy =>
    let argReadAccs :=
      operandsReadAccesses body.locals f.frame.locals s.mem args
    let sV2 := { s.toV2 with mem := st1.mem }
    let thV2 := th.toV2
    match op, argVals, argTags with
    | .atomicFence, [(.enum _, ordVal)], _ =>
      if !MirTy.beq dstTy .unit then some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match act with
        | .stepNormal | .atomicSelect _ _ _ _ =>
          match applyFenceOrc11 ord s.sGlobalSc thV2 with
          | .error k => some (.fault k)
          | .ok (thV2', sGlobalSc') =>
            some (finishAtomicConcStepV3Tb tid body f s th locals1 lTags1
              st1 argReadAccs dst target .unit .none st1.mem s.concExtras
              thV2' sGlobalSc')
    | .atomicCompilerFence, [(.enum _, ordVal)], _ =>
      if !MirTy.beq dstTy .unit then some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match act with
        | .stepNormal | .atomicSelect _ _ _ _ =>
          match applyCompilerFenceOrc11 ord thV2 with
          | .error k => some (.fault k)
          | .ok thV2' =>
            some (finishAtomicConcStepV3Tb tid body f s th locals1 lTags1
              st1 argReadAccs dst target .unit .none st1.mem s.concExtras
              thV2' s.sGlobalSc)
    | .atomicLoad inner,
        [(.ref .shared (.atomic argInner), .ptr p), (.enum _, ordVal)],
        t0 :: _ =>
      if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
          !MirTy.beq dstTy inner then
        some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match refValidInMemTb st1.mem .shared (.atomic inner) (.ptr p)
                { isFreeze := false } Option.none,
              p.allocId, layoutOfTyV2 inner with
        | .error k, _, _ => some (.fault k)
        | .ok (), none, _ => some (.fault .undefined)
        | .ok (), _, none => some (.fault .unsupported)
        | .ok (), some aid, some lay =>
          match tbAccessMem st1 (some aid) (tbExtractPtrTag? t0)
              p.offsetBytes.toNat lay.size .read with
          | .error k => some (.fault k)
          | .ok st2 =>
            match act with
            | .atomicSelect msgIdx _ _ _ =>
              match applyAtomicLoadGated tid ord aid p.offsetBytes.toNat
                  lay.size msgIdx { sV2 with mem := st2.mem } thV2 with
              | none => none
              | some (.error k) => some (.fault k)
              | some (.ok (bs, ex2, thV2', sGlobalSc')) =>
                match decodeValV2 profileV2TargetEndian inner bs with
                | .error k => some (.fault k)
                | .ok none => some (.fault .undefined)
                | .ok (some v) =>
                  let rTag :=
                    tbAtomicReadValTag st2 aid p.offsetBytes.toNat inner v
                  some (finishAtomicConcStepV3Tb tid body f s th locals1
                    lTags1 st2 argReadAccs dst target v rTag st2.mem ex2
                    thV2' sGlobalSc')
            | _ => none
    | .atomicStore inner,
        [(.ref .shared (.atomic argInner), .ptr p), (valTy, newVal),
         (.enum _, ordVal)],
        t0 :: tVal :: _ =>
      if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
          !MirTy.beq valTy inner || !MirTy.beq dstTy .unit then
        some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match refValidInMemTb st1.mem .shared (.atomic inner) (.ptr p)
                { isFreeze := false } Option.none,
              p.allocId, layoutOfTyV2 inner,
              encodeValV2 profileV2TargetEndian inner newVal with
        | .error k, _, _, _ => some (.fault k)
        | .ok (), none, _, _ => some (.fault .undefined)
        | .ok (), _, none, _ => some (.fault .unsupported)
        | _, _, _, .error k => some (.fault k)
        | .ok (), some aid, some lay, .ok newBytes =>
          match tbAccessMem st1 (some aid) (tbExtractPtrTag? t0)
              p.offsetBytes.toNat lay.size .write with
          | .error k => some (.fault k)
          | .ok st2 =>
            match act with
            | .atomicSelect _ fromTs toTs _ =>
              match applyAtomicStoreGated tid ord aid p.offsetBytes.toNat
                  lay.size fromTs toTs newBytes
                  { sV2 with mem := st2.mem } thV2 with
              | none => none
              | some (.error k) => some (.fault k)
              | some (.ok (mem2, ex2, thV2', sGlobalSc')) =>
                let off := p.offsetBytes.toNat
                let cleared := tbClearMemTagsRange aid off lay.size
                  st2.memTags
                let tags2 :=
                  tbRecordValTags aid off inner newVal tVal cleared
                let st3 := { st2 with memTags := tags2 }
                some (finishAtomicConcStepV3Tb tid body f s th locals1
                  lTags1 st3 argReadAccs dst target .unit .none mem2 ex2
                  thV2' sGlobalSc')
            | _ => none
    | .atomicSwap inner,
        [(.ref .shared (.atomic argInner), .ptr p), (valTy, newVal),
         (.enum _, ordVal)],
        t0 :: tVal :: _ =>
      if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
          !MirTy.beq valTy inner || !MirTy.beq dstTy inner then
        some (.fault .unsupported)
      else match decodeAtomicOrdV2 ordVal with
      | .error k => some (.fault k)
      | .ok ord =>
        match refValidInMemTb st1.mem .shared (.atomic inner) (.ptr p)
                { isFreeze := false } Option.none,
              p.allocId, layoutOfTyV2 inner,
              encodeValV2 profileV2TargetEndian inner newVal with
        | .error k, _, _, _ => some (.fault k)
        | .ok (), none, _, _ => some (.fault .undefined)
        | .ok (), _, none, _ => some (.fault .unsupported)
        | _, _, _, .error k => some (.fault k)
        | .ok (), some aid, some lay, .ok newBytes =>
          match tbAccessMem st1 (some aid) (tbExtractPtrTag? t0)
              p.offsetBytes.toNat lay.size .write with
          | .error k => some (.fault k)
          | .ok st2 =>
            match act with
            | .atomicSelect msgIdx _ toTs _ =>
              match applyAtomicRmwGated tid ord aid p.offsetBytes.toNat
                  lay.size msgIdx toTs (fun _ => .ok newBytes)
                  { sV2 with mem := st2.mem } thV2 with
              | none => none
              | some (.error k) => some (.fault k)
              | some (.ok (oldBs, mem2, ex2, thV2', sGlobalSc')) =>
                match decodeValV2 profileV2TargetEndian inner oldBs with
                | .error k => some (.fault k)
                | .ok none => some (.fault .undefined)
                | .ok (some curVal) =>
                  let off := p.offsetBytes.toNat
                  let oldTag := tbAtomicReadValTag st2 aid off inner curVal
                  let cleared := tbClearMemTagsRange aid off lay.size
                    st2.memTags
                  let tags2 :=
                    tbRecordValTags aid off inner newVal tVal cleared
                  let st3 := { st2 with memTags := tags2 }
                  some (finishAtomicConcStepV3Tb tid body f s th locals1
                    lTags1 st3 argReadAccs dst target curVal oldTag mem2
                    ex2 thV2' sGlobalSc')
            | _ => none
    | .atomicCompareExchange inner,
        [(.ref .shared (.atomic argInner), .ptr p), (expTy, expVal),
         (newTy, newVal), (.enum _, succVal), (.enum _, failVal)],
        t0 :: _ :: tNew :: _
    | .atomicCompareExchangeWeak inner,
        [(.ref .shared (.atomic argInner), .ptr p), (expTy, expVal),
         (newTy, newVal), (.enum _, succVal), (.enum _, failVal)],
        t0 :: _ :: tNew :: _ =>
      let isWeak :=
        match op with
        | .atomicCompareExchangeWeak _ => true
        | _ => false
      let dstResultOk :=
        match dstTy with
        | .adtEnum _ vs => adtResultShapeV2 inner inner vs
        | _ => false
      if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
          !MirTy.beq expTy inner || !MirTy.beq newTy inner ||
          !dstResultOk then
        some (.fault .unsupported)
      else match decodeAtomicOrdV2 succVal, decodeAtomicOrdV2 failVal with
      | .error k, _ => some (.fault k)
      | _, .error k => some (.fault k)
      | .ok succOrd, .ok failOrd =>
        match refValidInMemTb st1.mem .shared (.atomic inner) (.ptr p)
                { isFreeze := false } Option.none,
              p.allocId, layoutOfTyV2 inner,
              encodeValV2 profileV2TargetEndian inner newVal with
        | .error k, _, _, _ => some (.fault k)
        | .ok (), none, _, _ => some (.fault .undefined)
        | .ok (), _, none, _ => some (.fault .unsupported)
        | _, _, _, .error k => some (.fault k)
        | .ok (), some aid, some lay, .ok newBytes =>
          match tbAccessMem st1 (some aid) (tbExtractPtrTag? t0)
              p.offsetBytes.toNat lay.size .read with
          | .error k => some (.fault k)
          | .ok st2 =>
            match act with
            | .atomicSelect msgIdx _ toTs spuriousFail =>
              let bytesMatch (bs : List AllocByte) :
                  Except FaultKind Bool :=
                match decodeValV2 profileV2TargetEndian inner bs with
                | .error k => .error k
                | .ok none => .error .undefined
                | .ok (some curVal) =>
                  match atomicValsEqual curVal expVal with
                  | none => .error .unsupported
                  | some matched => .ok matched
              match applyAtomicCasGated isWeak tid succOrd failOrd aid
                  p.offsetBytes.toNat lay.size msgIdx toTs spuriousFail
                  bytesMatch newBytes { sV2 with mem := st2.mem } thV2 with
              | none => none
              | some (.error k) => some (.fault k)
              | some (.ok (succ, oldBs, mem2, ex2, thV2', sGlobalSc')) =>
                match decodeValV2 profileV2TargetEndian inner oldBs with
                | .error k => some (.fault k)
                | .ok none => some (.fault .undefined)
                | .ok (some curVal) =>
                  let off := p.offsetBytes.toNat
                  let oldTag := tbAtomicReadValTag st2 aid off inner curVal
                  let resSt : Except FaultKind StateTb :=
                    if succ then
                      match tbAccessMem st2 (some aid)
                          (tbExtractPtrTag? t0) off lay.size .write with
                      | .error k => .error k
                      | .ok stW =>
                        let cleared := tbClearMemTagsRange aid off lay.size
                          stW.memTags
                        let tags2 :=
                          tbRecordValTags aid off inner newVal tNew cleared
                        .ok { stW with memTags := tags2 }
                    else .ok st2
                  match resSt with
                  | .error k => some (.fault k)
                  | .ok st3 =>
                    let retVal : Val :=
                      if succ then .adtVal 0 (.tuple [curVal])
                      else .adtVal 1 (.tuple [curVal])
                    let retTag : TbTagVal :=
                      match inner with
                      | .rawPtr _ _ => .some (.seq [oldTag])
                      | _ => .none
                    some (finishAtomicConcStepV3Tb tid body f s th locals1
                      lTags1 st3 argReadAccs dst target retVal retTag mem2
                      ex2 thV2' sGlobalSc')
            | _ => none
    | .atomicFetchAdd inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal),
         (.enum _, ordVal)], t0 :: _ =>
      evalAtomicFetchRmwConcTb .add tid body f s th act locals1 lTags1 st1
        argReadAccs dst target inner argInner p t0 rhsTy rhsVal ordVal
    | .atomicFetchSub inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal),
         (.enum _, ordVal)], t0 :: _ =>
      evalAtomicFetchRmwConcTb .sub tid body f s th act locals1 lTags1 st1
        argReadAccs dst target inner argInner p t0 rhsTy rhsVal ordVal
    | .atomicFetchAnd inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal),
         (.enum _, ordVal)], t0 :: _ =>
      evalAtomicFetchRmwConcTb .bitAnd tid body f s th act locals1 lTags1
        st1 argReadAccs dst target inner argInner p t0 rhsTy rhsVal ordVal
    | .atomicFetchOr inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal),
         (.enum _, ordVal)], t0 :: _ =>
      evalAtomicFetchRmwConcTb .bitOr tid body f s th act locals1 lTags1
        st1 argReadAccs dst target inner argInner p t0 rhsTy rhsVal ordVal
    | .atomicFetchXor inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal),
         (.enum _, ordVal)], t0 :: _ =>
      evalAtomicFetchRmwConcTb .bitXor tid body f s th act locals1 lTags1
        st1 argReadAccs dst target inner argInner p t0 rhsTy rhsVal ordVal
    | .atomicFetchMax inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal),
         (.enum _, ordVal)], t0 :: _ =>
      evalAtomicFetchRmwConcTb .max tid body f s th act locals1 lTags1 st1
        argReadAccs dst target inner argInner p t0 rhsTy rhsVal ordVal
    | .atomicFetchMin inner,
        [(.ref .shared (.atomic argInner), .ptr p), (rhsTy, rhsVal),
         (.enum _, ordVal)], t0 :: _ =>
      evalAtomicFetchRmwConcTb .min tid body f s th act locals1 lTags1 st1
        argReadAccs dst target inner argInner p t0 rhsTy rhsVal ordVal
    | _, _, _ => some (.fault .unsupported)

/-- Join `slot`'s published views into `th : ConcThreadStateTb`. -/
noncomputable def futexAcquireSlotTb (slot : FutexSlot)
    (th : ConcThreadStateTb) : ConcThreadStateTb :=
  th.withV2Views (futexAcquireSlot slot th.toV2) th.frames

/-- Resume blocked `futex_wait` of `wth : ConcThreadStateTb`, updating its
frame destination, `localTags`, and `StateTb`. -/
noncomputable def resumeFutexWaitV3Tb (p : Program)
    (wth : ConcThreadStateTb) (ret : Bool) (st : StateTb)
    (extras : List AllocConcExtra) :
    Except FaultKind
      (ConcThreadStateTb × StateTb × List AllocConcExtra) :=
  match wth.status, wth.frames with
  | .waiting _, f :: rest =>
    match activeFrameBody p f.frame with
    | none => .error .unsupported
    | some body =>
      match Trusted.MirSemantics.getElem? body.basicBlocks
          f.frame.blockIdx with
      | none => .error .unsupported
      | some bb =>
        if !Nat.beq f.frame.stmtIdx bb.statements.length then
          .error .unsupported
        else
          match bb.terminator with
          | .osSync .futexWait _ dst (some bbNext) _ =>
            match placeStaticTyV2 body.locals dst with
            | none => .error .unsupported
            | some dstTy =>
              if !Nat.blt bbNext body.basicBlocks.length then
                .error .unsupported
              else
                let dstAccs :=
                  destReadAndWriteAccesses body.locals f.frame.locals
                    st.mem dst dstTy
                match writePlaceTb body.locals f.frame.locals f.localTags
                    st dst dstTy (.bool ret) .none with
                | .error k => .error k
                | .ok (locals2, lTags2, st') =>
                  match applyMemAccesses wth.tid wth.hbClocks.hbCur dstAccs
                      extras with
                  | .error k => .error k
                  | .ok extras' =>
                    let f' : FrameTb :=
                      { f with
                        frame := { f.frame with
                          blockIdx := bbNext, stmtIdx := 0
                          locals := locals2 }
                        localTags := lTags2 }
                    .ok (tickThreadHbTb { wth with
                           frames := f' :: rest, status := .active },
                         st', extras')
          | _ => .error .unsupported
  | _, _ => .error .unsupported

/-- Block thread `tid` in `futex_wait` on `addr` in `ConcurrentStateTb`. -/
noncomputable def blockFutexWaitV3Tb (tid : ThreadId) (f : FrameTb)
    (s : ConcurrentStateTb) (th : ConcThreadStateTb)
    (locals1 : List LocalSlot) (lTags1 : List TbTagVal) (st1 : StateTb)
    (argReadAccs : List MemAccess) (addr : AllocAddr)
    (memPost : MemoryState) (extrasPost : List AllocConcExtra)
    (thV2Post : ConcThreadState) (sGlobalScPost : MoView) :
    StepResult ConcurrentStateTb TerminalOut :=
  match applyMemAccesses tid th.hbClocks.hbCur argReadAccs extrasPost with
  | .error k => .fault k
  | .ok ex1 =>
    let slot := getFutexSlot s.futexTable addr
    let depth :=
      match thV2Post.waitEpisodeDepth with
      | some d => d
      | none => th.frames.length
    let fWait : FrameTb :=
      { f with frame := { f.frame with locals := locals1 }
               localTags := lTags1 }
    let thWait := tickThreadHbTb
      { (th.withV2Views thV2Post (fWait :: th.frames.drop 1)) with
        status := .waiting addr
        waitEpisodeDepth := some depth }
    .step { s with
      mem := memPost
      tbState := st1.tbState
      nextFrameId := st1.nextFrameId
      nextTag := st1.nextTag
      memTags := st1.memTags
      allocRootTags := st1.allocRootTags
      exposedTags := st1.exposedTags
      concExtras := syncExtrasWithMem memPost ex1
      threads := listSet s.threads tid thWait
      sGlobalSc := sGlobalScPost
      futexTable := setFutexSlot s.futexTable addr
        { slot with waiters := slot.waiters ++ [tid] } }

/-- Spurious wakeup or timeout of `tid` blocked on `addr` in
`ConcurrentStateTb`. -/
noncomputable def futexSpuriousWakeV3Tb (p : Program) (tid : ThreadId)
    (s : ConcurrentStateTb) (th : ConcThreadStateTb) (addr : AllocAddr) :
    StepResult ConcurrentStateTb TerminalOut :=
  match resumeFutexWaitV3Tb p th false (s.toStateTb th) s.concExtras with
  | .error k => .fault k
  | .ok (th', st', extras') =>
    let slot := getFutexSlot s.futexTable addr
    .step { s with
      mem := st'.mem
      tbState := st'.tbState
      nextFrameId := st'.nextFrameId
      nextTag := st'.nextTag
      memTags := st'.memTags
      allocRootTags := st'.allocRootTags
      exposedTags := st'.exposedTags
      concExtras := syncExtrasWithMem st'.mem extras'
      threads := listSet s.threads tid th'
      futexTable := setFutexSlot s.futexTable addr
        { slot with
          waiters := slot.waiters.filter (fun w => !Nat.beq w tid) } }

/-- `futex_wake` by thread `tid` on `addr` in `ConcurrentStateTb`. -/
noncomputable def evalFutexWakeV3Tb (p : Program) (tid : ThreadId)
    (body : Body) (f : FrameTb) (s : ConcurrentStateTb)
    (th : ConcThreadStateTb) (locals1 : List LocalSlot)
    (lTags1 : List TbTagVal) (st1 : StateTb)
    (argReadAccs : List MemAccess) (dst : Place)
    (target : Option BasicBlockId) (addr : AllocAddr) :
    StepResult ConcurrentStateTb TerminalOut :=
  let slot0 := getFutexSlot s.futexTable addr
  let slotRel : FutexSlot :=
    { slot0 with
      moView := moViewJoin slot0.moView th.moCur
      hbClock := th.hbClocks.hbCur }
  match slotRel.waiters with
  | [] =>
    finishAtomicConcStepV3Tb tid body f
      { s with futexTable := setFutexSlot s.futexTable addr slotRel }
      th locals1 lTags1 st1 argReadAccs dst target (.bool false) .none
      st1.mem s.concExtras th.toV2 s.sGlobalSc
  | w :: restWaiters =>
    match Nat.beq w tid, listGet? s.threads w with
    | false, some wth =>
      match resumeFutexWaitV3Tb p (futexAcquireSlotTb slotRel wth) true
          st1 s.concExtras with
      | .error k => .fault k
      | .ok (wth', st2, ex2) =>
        finishAtomicConcStepV3Tb tid body f
          { s with
            threads := listSet s.threads w wth'
            futexTable := setFutexSlot s.futexTable addr
              { slotRel with waiters := restWaiters } }
          th locals1 lTags1 st2 argReadAccs dst target (.bool true) .none
          st2.mem ex2 th.toV2 s.sGlobalSc
    | _, _ => .fault .unsupported

/-- Execute one `.osSync` terminator (`futex_wait` or `futex_wake`) on
`ConcurrentStateTb`, reusing `FutexSlot` and `applyAtomicLoadGated`. -/
noncomputable def evalOsSyncConcV3Tb (p : Program) (tid : ThreadId)
    (body : Body) (f : FrameTb) (s : ConcurrentStateTb)
    (th : ConcThreadStateTb) (act : ConcThreadAction) (eff : FutexEff)
    (args : List Operand) (dst : Place) (target : Option BasicBlockId) :
    Option (StepResult ConcurrentStateTb TerminalOut) :=
  match evalArgOperandsTb body.locals f.frame.locals f.localTags
          (s.toStateTb th) args,
        placeStaticTyV2 body.locals dst with
  | .error k, _ => some (.fault k)
  | .ok _, none => some (.fault .unsupported)
  | .ok (argVals, argTags, locals1, lTags1, st1), some dstTy =>
    let argReadAccs :=
      operandsReadAccesses body.locals f.frame.locals s.mem args
    let sV2 := { s.toV2 with mem := st1.mem }
    match eff, argVals, argTags with
    | .futexWait,
        [(.ref .shared (.atomic inner), .ptr ptr), (expTy, expVal), _],
        t0 :: _ =>
      if !MirTy.beq inner futexWordTyV2 || !MirTy.beq expTy inner ||
          !MirTy.beq dstTy .bool then
        some (.fault .unsupported)
      else
        match refValidInMemTb st1.mem .shared (.atomic inner) (.ptr ptr)
                { isFreeze := false } Option.none,
              ptr.allocId, layoutOfTyV2 inner with
        | .error k, _, _ => some (.fault k)
        | .ok (), none, _ => some (.fault .undefined)
        | .ok (), _, none => some (.fault .unsupported)
        | .ok (), some aid, some lay =>
          match tbAccessMem st1 (some aid) (tbExtractPtrTag? t0)
              ptr.offsetBytes.toNat lay.size .read with
          | .error k => some (.fault k)
          | .ok st2 =>
            let addr : AllocAddr := (aid, ptr.offsetBytes.toNat)
            let slot := getFutexSlot s.futexTable addr
            let thV2 := th.toV2
            let thWaitView : ConcThreadState :=
              { thV2 with
                moCur := moViewSet thV2.moCur addr
                  (DenseTime.max (moViewGet thV2.moCur addr)
                    (moViewGet slot.moView addr)) }
            match act with
            | .atomicSelect msgIdx _ _ _ =>
              match applyAtomicLoadGated tid .relaxed aid
                  ptr.offsetBytes.toNat lay.size msgIdx
                  { sV2 with mem := st2.mem } thWaitView with
              | none => none
              | some (.error k) => some (.fault k)
              | some (.ok (bs, ex2, thV2', sGlobalSc')) =>
                match decodeValV2 profileV2TargetEndian inner bs with
                | .error k => some (.fault k)
                | .ok none => some (.fault .undefined)
                | .ok (some curVal) =>
                  match atomicValsEqual curVal expVal with
                  | none => some (.fault .unsupported)
                  | some false =>
                    some (finishAtomicConcStepV3Tb tid body f s th locals1
                      lTags1 st2 argReadAccs dst target (.bool false) .none
                      st2.mem ex2 thV2' sGlobalSc')
                  | some true =>
                    some (blockFutexWaitV3Tb tid f s th locals1 lTags1 st2
                      argReadAccs addr st2.mem ex2 thV2' sGlobalSc')
            | _ => none
    | .futexWake, [(.ref .shared (.atomic inner), .ptr ptr)], t0 :: _ =>
      if !MirTy.beq inner futexWordTyV2 || !MirTy.beq dstTy .bool then
        some (.fault .unsupported)
      else
        match refValidInMemTb st1.mem .shared (.atomic inner) (.ptr ptr)
                { isFreeze := false } Option.none,
              ptr.allocId, layoutOfTyV2 inner with
        | .error k, _, _ => some (.fault k)
        | .ok (), none, _ => some (.fault .undefined)
        | .ok (), _, none => some (.fault .unsupported)
        | .ok (), some aid, some lay =>
          match act with
          | .stepNormal =>
            match lookupLiveAllocRange st1.mem aid ptr.offsetBytes.toNat
                lay.size with
            | none => some (.fault .undefined)
            | some _ =>
              match tbAccessMem st1 (some aid) (tbExtractPtrTag? t0)
                  ptr.offsetBytes.toNat lay.size .read with
              | .error k => some (.fault k)
              | .ok st2 =>
                some (evalFutexWakeV3Tb p tid body f s th locals1 lTags1
                  st2 argReadAccs dst target (aid, ptr.offsetBytes.toNat))
          | _ => none
    | _, _, _ => some (.fault .unsupported)

/-- Raw single-thread concurrent Tree Borrows step attempt (`none` iff
`c.action` is not enabled for `c.tid` at `s`). Dispatches atomic
`CoreCallOp`s, `.osSync` futex ops, spurious wakeups, and non-atomic Tree
Borrows steps with `FnEntry`/`FnExit` protector clock checking. -/
noncomputable def tryConcStepV3Tb (p : Program) (progMeta : TbProgramMeta)
    (s : ConcurrentStateTb) (c : ConcChoice) :
    Option (StepResult ConcurrentStateTb TerminalOut) :=
  match listGet? s.threads c.tid with
  | none => none
  | some th =>
    match th.status with
    | .finished _ => none
    | .waiting addr =>
      match c.action with
      | .stepNormal => some (futexSpuriousWakeV3Tb p c.tid s th addr)
      | _ => none
    | .active =>
      match th.frames with
      | [] => some (.fault .unsupported)
      | f :: _ =>
        match activeFrameBody p f.frame with
        | none => some (.fault .unsupported)
        | some body =>
          match Trusted.MirSemantics.getElem? body.basicBlocks
              f.frame.blockIdx with
          | none => some (.fault .unsupported)
          | some bb =>
            if Nat.beq f.frame.stmtIdx bb.statements.length then
              match bb.terminator with
              | .coreCall op args dst target _ =>
                if isAtomicCoreOp op then
                  evalAtomicConcCallV3Tb c.tid body f s th c.action op
                    args dst target
                else
                  match c.action with
                  | .stepNormal =>
                    some (evalNonAtomicConcStepV3Tb p progMeta c.tid s th)
                  | _ => none
              | .osSync eff args dst target _ =>
                evalOsSyncConcV3Tb p c.tid body f s th c.action eff args
                  dst target
              | _ =>
                match c.action with
                | .stepNormal =>
                  some (evalNonAtomicConcStepV3Tb p progMeta c.tid s th)
                | _ => none
            else
              match c.action with
              | .stepNormal =>
                some (evalNonAtomicConcStepV3Tb p progMeta c.tid s th)
              | _ => none

/-- Totalized concurrent Tree Borrows small-step evaluator (`T3a`): maps
disabled choices to `.fault .unsupported`. -/
noncomputable def evalConcStepV3Tb (p : Program) (progMeta : TbProgramMeta)
    (c : ConcChoice) (s : ConcurrentStateTb) :
    StepResult ConcurrentStateTb TerminalOut :=
  match tryConcStepV3Tb p progMeta s c with
  | some res => res
  | none => .fault .unsupported

/-- Whether thread `tid` has an enabled `ConcThreadAction` at `s`. -/
def HasEnabledConcActionTb
    (tryStep : ConcurrentStateTb → ConcChoice →
      Option (StepResult ConcurrentStateTb TerminalOut))
    (s : ConcurrentStateTb) (tid : ThreadId) : Prop :=
  ∃ act : ConcThreadAction, (tryStep s ⟨tid, act⟩).isSome = true

/-- Admissible scheduler choice at `s` for `ConcurrentStateTb`: either
`tryStep` accepts `c`, or an `.active` thread has zero enabled transitions
(failing closed to `.fault .unsupported`). -/
def ValidConcChoiceTb
    (tryStep : ConcurrentStateTb → ConcChoice →
      Option (StepResult ConcurrentStateTb TerminalOut))
    (s : ConcurrentStateTb) (c : ConcChoice) : Prop :=
  (tryStep s c).isSome = true ∨
  (∃ th, listGet? s.threads c.tid = some th ∧ th.status = .active ∧
    ¬ HasEnabledConcActionTb tryStep s c.tid ∧ c.action = .stepNormal)

/-- Single-step concurrent Tree Borrows relation with fail-closed
stuck-thread check (`T3a`). -/
def ConcStepV3Tb (p : Program) (progMeta : TbProgramMeta)
    (s : ConcurrentStateTb)
    (res : StepResult ConcurrentStateTb TerminalOut) : Prop :=
  ∃ c : ConcChoice,
    ValidConcChoiceTb (tryConcStepV3Tb p progMeta) s c ∧
    evalConcStepV3Tb p progMeta c s = res

/-- Reflexive-transitive closure of `ConcStepV3Tb`. -/
inductive ConcReachesV3Tb (p : Program) (progMeta : TbProgramMeta) :
    ConcurrentStateTb → ConcurrentStateTb → Prop where
  | refl (s : ConcurrentStateTb) : ConcReachesV3Tb p progMeta s s
  | tail {s₁ s₂ s₃ : ConcurrentStateTb} :
      ConcReachesV3Tb p progMeta s₁ s₂ →
      ConcStepV3Tb p progMeta s₂ (.step s₃) →
      ConcReachesV3Tb p progMeta s₁ s₃

/-! ## 11. Thread Spawn, Join, and Scoped Threads (`T3b`)

Purely additive Ring-0 operational semantics for `std::thread::spawn`,
`JoinHandle::join`, and `std::thread::scope` (`scopeEnter`, `scopeSpawn`,
`scopeExit` implicit join barrier) with lockstep `(MoView, sHb, HbClock)`
transfer across both `ConcurrentState` (V2) and `ConcurrentStateTb` (V3Tb).

- Spawning transfers the parent's current `(moCur, sHbCur, hbCur)` into the
  child (initializing all child `mo*`/`sHb*`/`hbFence*` views from it and
  ticking the child's own `hbCur` coordinate), then ticks the parent's own
  `hbCur` coordinate so post-spawn parent accesses do not falsely
  happen-before the child.
- Joining a finished child merges the child's `(moCur, sHbCur, hbCur)` into
  the joiner's current and acquire views/clocks in lockstep and ticks the
  joiner's `hbCur`. Self-join, out-of-bounds join, and double-join fail
  closed with `.fault .undefined`; joining an `.active` or `.waiting` child
  blocks (`none`).
- Scoped threads record each child spawned inside an open `ThreadScopeRecord`;
  `scopeExit` blocks (`none`) while any unjoined scoped child is not
  `.finished`, and otherwise folds `threadJoinParentThread` over all unjoined
  scoped children before marking the scope closed. -/

/-- Pure lockstep `(MoView, sHb, HbClock)` initialization for a newly spawned
child thread `childTid` inheriting `parent`'s current views and clocks. -/
noncomputable def threadSpawnChildThread (parent : ConcThreadState)
    (childTid : ThreadId) (childFrames : List FrameState) :
    ConcThreadState :=
  { tid := childTid
    frames := childFrames
    moCur := parent.moCur
    moAcq := parent.moCur
    moRel := parent.moCur
    sHbCur := parent.sHbCur
    sHbAcq := parent.sHbCur
    sHbRel := parent.sHbCur
    hbClocks :=
      { hbCur := hbTick parent.hbClocks.hbCur childTid
        hbFenceAcq := parent.hbClocks.hbCur
        hbFenceRel := parent.hbClocks.hbCur }
    status := .active
    scMixed := false
    scFenced := false
    waitEpisodeDepth := none }

/-- Pure lockstep `(MoView, sHb, HbClock)` acquire transfer when `joiner`
joins a finished `child` thread. -/
noncomputable def threadJoinParentThread (joiner child : ConcThreadState) :
    ConcThreadState :=
  { joiner with
    moCur := moViewJoin joiner.moCur child.moCur
    moAcq := moViewJoin joiner.moAcq child.moCur
    sHbCur := moViewJoin joiner.sHbCur child.sHbCur
    sHbAcq := moViewJoin joiner.sHbAcq child.sHbCur
    hbClocks :=
      { joiner.hbClocks with
        hbCur := hbTick
          (hbJoin joiner.hbClocks.hbCur child.hbClocks.hbCur) joiner.tid
        hbFenceAcq :=
          hbJoin joiner.hbClocks.hbFenceAcq child.hbClocks.hbCur } }

/-- Pure lockstep `(MoView, sHb, HbClock)` initialization for a newly spawned
Tree Borrows child thread `childTid` (`ConcThreadStateTb`). -/
noncomputable def threadSpawnChildThreadTb (parent : ConcThreadStateTb)
    (childTid : ThreadId) (childFrames : List FrameTb) :
    ConcThreadStateTb :=
  { tid := childTid
    frames := childFrames
    moCur := parent.moCur
    moAcq := parent.moCur
    moRel := parent.moCur
    sHbCur := parent.sHbCur
    sHbAcq := parent.sHbCur
    sHbRel := parent.sHbCur
    hbClocks :=
      { hbCur := hbTick parent.hbClocks.hbCur childTid
        hbFenceAcq := parent.hbClocks.hbCur
        hbFenceRel := parent.hbClocks.hbCur }
    status := .active
    scMixed := false
    scFenced := false
    waitEpisodeDepth := none }

/-- Pure lockstep `(MoView, sHb, HbClock)` acquire transfer when `joiner`
joins a finished `child` thread under Tree Borrows (`ConcThreadStateTb`),
preserving `joiner.frames` and `joiner.waitEpisodeDepth`. -/
noncomputable def threadJoinParentThreadTb
    (joiner child : ConcThreadStateTb) : ConcThreadStateTb :=
  { joiner with
    moCur := moViewJoin joiner.moCur child.moCur
    moAcq := moViewJoin joiner.moAcq child.moCur
    sHbCur := moViewJoin joiner.sHbCur child.sHbCur
    sHbAcq := moViewJoin joiner.sHbAcq child.sHbCur
    hbClocks :=
      { joiner.hbClocks with
        hbCur := hbTick
          (hbJoin joiner.hbClocks.hbCur child.hbClocks.hbCur) joiner.tid
        hbFenceAcq :=
          hbJoin joiner.hbClocks.hbFenceAcq child.hbClocks.hbCur } }

/-- Scope identifier allocated monotonically by `ThreadLifecycleMeta`. -/
abbrev ScopeId := Nat

/-- Record of one `std::thread::scope` lexical region owned by `ownerTid`. -/
structure ThreadScopeRecord where
  scopeId : ScopeId
  ownerTid : ThreadId
  parentFrameDepth : Nat
  childTids : List ThreadId
  closed : Bool

/-- Auxiliary thread-lifecycle metadata tracking joined thread IDs (to reject
double-join) and active/closed `std::thread::scope` records. -/
structure ThreadLifecycleMeta where
  joinedTids : List ThreadId
  nextScopeId : ScopeId
  scopes : List ThreadScopeRecord

/-- Initial empty `ThreadLifecycleMeta`. -/
noncomputable def emptyThreadLifecycleMeta : ThreadLifecycleMeta :=
  { joinedTids := [], nextScopeId := 0, scopes := [] }

/-- Concurrent Profile v2 state paired with `ThreadLifecycleMeta`. -/
structure ConcurrentStateScoped where
  state : ConcurrentState
  lifecycle : ThreadLifecycleMeta

/-- Concurrent Profile v3 Tree Borrows state paired with
`ThreadLifecycleMeta`. -/
structure ConcurrentStateScopedTb where
  state : ConcurrentStateTb
  lifecycle : ThreadLifecycleMeta

/-- Wrap `s : ConcurrentState` with `emptyThreadLifecycleMeta`. -/
noncomputable def initConcurrentStateScoped (s : ConcurrentState) :
    ConcurrentStateScoped :=
  { state := s, lifecycle := emptyThreadLifecycleMeta }

/-- Wrap `s : ConcurrentStateTb` with `emptyThreadLifecycleMeta`. -/
noncomputable def initConcurrentStateScopedTb (s : ConcurrentStateTb) :
    ConcurrentStateScopedTb :=
  { state := s, lifecycle := emptyThreadLifecycleMeta }

/-- Structural membership test on `List Nat`. -/
noncomputable def natListContains (x : Nat) : List Nat → Bool
  | [] => false
  | y :: rest => Nat.beq x y || natListContains x rest

/-- Look up scope `sid` in `scopes`. -/
noncomputable def findThreadScope (sid : ScopeId) :
    List ThreadScopeRecord → Option ThreadScopeRecord
  | [] => none
  | sc :: rest =>
    if Nat.beq sc.scopeId sid then some sc else findThreadScope sid rest

/-- Replace the entry matching `sc.scopeId` in `scopes`. -/
noncomputable def updateThreadScope (sc : ThreadScopeRecord) :
    List ThreadScopeRecord → List ThreadScopeRecord
  | [] => []
  | cur :: rest =>
    if Nat.beq cur.scopeId sc.scopeId then sc :: rest
    else cur :: updateThreadScope sc rest

/-- Fold `threadJoinParentThread` over all unjoined `cids` in `threads`,
returning `none` if any unjoined child is missing, equals `owner.tid`, or is
not `.finished`. -/
noncomputable def scopeJoinChildrenV2 (threads : List ConcThreadState)
    (joined : List ThreadId) (owner : ConcThreadState) :
    List ThreadId → Option (ConcThreadState × List ThreadId)
  | [] => some (owner, joined)
  | cid :: rest =>
    if natListContains cid joined then
      scopeJoinChildrenV2 threads joined owner rest
    else if Nat.beq cid owner.tid then
      none
    else
      match listGet? threads cid with
      | some child =>
        match child.status with
        | .finished _ =>
          let owner' := threadJoinParentThread owner child
          scopeJoinChildrenV2 threads (joined ++ [cid]) owner' rest
        | .active | .waiting _ => none
      | none => none

/-- Tree Borrows mirror of `scopeJoinChildrenV2`. -/
noncomputable def scopeJoinChildrenV3Tb (threads : List ConcThreadStateTb)
    (joined : List ThreadId) (owner : ConcThreadStateTb) :
    List ThreadId → Option (ConcThreadStateTb × List ThreadId)
  | [] => some (owner, joined)
  | cid :: rest =>
    if natListContains cid joined then
      scopeJoinChildrenV3Tb threads joined owner rest
    else if Nat.beq cid owner.tid then
      none
    else
      match listGet? threads cid with
      | some child =>
        match child.status with
        | .finished _ =>
          let owner' := threadJoinParentThreadTb owner child
          scopeJoinChildrenV3Tb threads (joined ++ [cid]) owner' rest
        | .active | .waiting _ => none
      | none => none

/-- Spawn a new child thread from active `parentTid` in `ConcurrentState`:
assigns fresh `childTid := s.threads.length`, appends
`threadSpawnChildThread parent childTid childFrames`, and ticks `parent` so
post-spawn parent accesses do not happen-before the child. -/
noncomputable def evalThreadSpawnV2 (s : ConcurrentState)
    (lmeta : ThreadLifecycleMeta) (parentTid : ThreadId)
    (childFrames : List FrameState) :
    Option (StepResult (ConcurrentState × ThreadLifecycleMeta × ThreadId)
      TerminalOut) :=
  match listGet? s.threads parentTid with
  | some parent =>
    match parent.status with
    | .active =>
      let childTid := s.threads.length
      let child := threadSpawnChildThread parent childTid childFrames
      let parent' := tickThreadHb parent
      let threads' := listSet s.threads parentTid parent' ++ [child]
      some (.step ({ s with threads := threads' }, lmeta, childTid))
    | .waiting _ | .finished _ => none
  | none => none

/-- Join thread `childTid` from active `joinerTid` in `ConcurrentState`.
Self-join, out-of-bounds `childTid`, and double-join fail closed with
`.fault .undefined`; joining an `.active` or `.waiting` child returns `none`
(blocked). -/
noncomputable def evalThreadJoinV2 (s : ConcurrentState)
    (lmeta : ThreadLifecycleMeta) (joinerTid childTid : ThreadId) :
    Option (StepResult
      (ConcurrentState × ThreadLifecycleMeta × TerminalOut) TerminalOut) :=
  match listGet? s.threads joinerTid with
  | some joiner =>
    match joiner.status with
    | .active =>
      if Nat.beq joinerTid childTid ||
          natListContains childTid lmeta.joinedTids then
        some (.fault .undefined)
      else
        match listGet? s.threads childTid with
        | none => some (.fault .undefined)
        | some child =>
          match child.status with
          | .active | .waiting _ => none
          | .finished out =>
            let joiner' := threadJoinParentThread joiner child
            let s' : ConcurrentState :=
              { s with threads := listSet s.threads joinerTid joiner' }
            let lmeta' : ThreadLifecycleMeta :=
              { lmeta with joinedTids := lmeta.joinedTids ++ [childTid] }
            some (.step (s', lmeta', out))
    | .waiting _ | .finished _ => none
  | none => none

/-- Open a new `std::thread::scope` owned by active `ownerTid` in
`ConcurrentState`, recording `parentFrameDepth` and ticking `owner`. -/
noncomputable def evalScopeEnterV2 (s : ConcurrentState)
    (lmeta : ThreadLifecycleMeta) (ownerTid : ThreadId) :
    Option (StepResult (ConcurrentState × ThreadLifecycleMeta × ScopeId)
      TerminalOut) :=
  match listGet? s.threads ownerTid with
  | some owner =>
    match owner.status with
    | .active =>
      let sid := lmeta.nextScopeId
      let scopeRec : ThreadScopeRecord :=
        { scopeId := sid
          ownerTid := ownerTid
          parentFrameDepth := owner.frames.length
          childTids := []
          closed := false }
      let lmeta' : ThreadLifecycleMeta :=
        { lmeta with
          nextScopeId := sid + 1
          scopes := scopeRec :: lmeta.scopes }
      let s' : ConcurrentState :=
        { s with threads := listSet s.threads ownerTid (tickThreadHb owner) }
      some (.step (s', lmeta', sid))
    | .waiting _ | .finished _ => none
  | none => none

/-- Spawn a scoped child thread inside open scope `sid` owned by active
`ownerTid` in `ConcurrentState`. Faults `.undefined` if `sid` is missing,
closed, or owned by another thread. -/
noncomputable def evalScopeSpawnV2 (s : ConcurrentState)
    (lmeta : ThreadLifecycleMeta) (ownerTid : ThreadId) (sid : ScopeId)
    (childFrames : List FrameState) :
    Option (StepResult (ConcurrentState × ThreadLifecycleMeta × ThreadId)
      TerminalOut) :=
  match listGet? s.threads ownerTid with
  | some owner =>
    match owner.status with
    | .active =>
      match findThreadScope sid lmeta.scopes with
      | none => some (.fault .undefined)
      | some scopeRec =>
        if scopeRec.closed || !Nat.beq scopeRec.ownerTid ownerTid then
          some (.fault .undefined)
        else
          match evalThreadSpawnV2 s lmeta ownerTid childFrames with
          | none => none
          | some (.fault k) => some (.fault k)
          | some (.done out) => some (.done out)
          | some (.step (s', lmeta1, childTid)) =>
            let scopeRec' : ThreadScopeRecord :=
              { scopeRec with childTids := scopeRec.childTids ++ [childTid] }
            let lmeta' : ThreadLifecycleMeta :=
              { lmeta1 with
                scopes := updateThreadScope scopeRec' lmeta1.scopes }
            some (.step (s', lmeta', childTid))
    | .waiting _ | .finished _ => none
  | none => none

/-- Exit open scope `sid` owned by active `ownerTid` in `ConcurrentState`.
Blocks (`none`) if any unjoined scoped child is not `.finished`; otherwise
joins every unjoined scoped child in lockstep and marks `sid` closed. -/
noncomputable def evalScopeExitV2 (s : ConcurrentState)
    (lmeta : ThreadLifecycleMeta) (ownerTid : ThreadId) (sid : ScopeId) :
    Option (StepResult (ConcurrentState × ThreadLifecycleMeta)
      TerminalOut) :=
  match listGet? s.threads ownerTid with
  | some owner =>
    match owner.status with
    | .active =>
      match findThreadScope sid lmeta.scopes with
      | none => some (.fault .undefined)
      | some scopeRec =>
        if scopeRec.closed || !Nat.beq scopeRec.ownerTid ownerTid then
          some (.fault .undefined)
        else
          match scopeJoinChildrenV2 s.threads lmeta.joinedTids owner
              scopeRec.childTids with
          | none => none
          | some (owner', joined') =>
            let scopeRec' : ThreadScopeRecord :=
              { scopeRec with closed := true }
            let lmeta' : ThreadLifecycleMeta :=
              { lmeta with
                joinedTids := joined'
                scopes := updateThreadScope scopeRec' lmeta.scopes }
            let s' : ConcurrentState :=
              { s with threads := listSet s.threads ownerTid owner' }
            some (.step (s', lmeta'))
    | .waiting _ | .finished _ => none
  | none => none

/-- Register any unregistered `frameId`s from `childFrames` in `tb.frames`. -/
noncomputable def tbEnsureSpawnFrames (tb : MiriTbState) :
    List FrameTb → MiriTbState
  | [] => tb
  | fr :: rest =>
    let tb1 :=
      match miriBeginFrame tb fr.frameId with
      | .ok tb' => tb'
      | .err _ _ => tb
    tbEnsureSpawnFrames tb1 rest

/-- Advance `nextFrameId` strictly past every `frameId` in `frames`. -/
noncomputable def tbBumpNextFrameId (cur : Nat) : List FrameTb → Nat
  | [] => cur
  | fr :: rest => tbBumpNextFrameId (Nat.max cur (fr.frameId + 1)) rest

/-- Tree Borrows (`ConcurrentStateTb`) mirror of `evalThreadSpawnV2`, also
ensuring each spawned `FrameTb.frameId` is registered in `tbState.frames`. -/
noncomputable def evalThreadSpawnV3Tb (s : ConcurrentStateTb)
    (lmeta : ThreadLifecycleMeta) (parentTid : ThreadId)
    (childFrames : List FrameTb) :
    Option (StepResult (ConcurrentStateTb × ThreadLifecycleMeta × ThreadId)
      TerminalOut) :=
  match listGet? s.threads parentTid with
  | some parent =>
    match parent.status with
    | .active =>
      let childTid := s.threads.length
      let child := threadSpawnChildThreadTb parent childTid childFrames
      let parent' := tickThreadHbTb parent
      let threads' := listSet s.threads parentTid parent' ++ [child]
      let tb' := tbEnsureSpawnFrames s.tbState childFrames
      let nextFid' := tbBumpNextFrameId s.nextFrameId childFrames
      some (.step
        ({ s with
           tbState := tb'
           nextFrameId := nextFid'
           threads := threads' },
         lmeta, childTid))
    | .waiting _ | .finished _ => none
  | none => none

/-- Tree Borrows (`ConcurrentStateTb`) mirror of `evalThreadJoinV2`. -/
noncomputable def evalThreadJoinV3Tb (s : ConcurrentStateTb)
    (lmeta : ThreadLifecycleMeta) (joinerTid childTid : ThreadId) :
    Option (StepResult
      (ConcurrentStateTb × ThreadLifecycleMeta × TerminalOut) TerminalOut) :=
  match listGet? s.threads joinerTid with
  | some joiner =>
    match joiner.status with
    | .active =>
      if Nat.beq joinerTid childTid ||
          natListContains childTid lmeta.joinedTids then
        some (.fault .undefined)
      else
        match listGet? s.threads childTid with
        | none => some (.fault .undefined)
        | some child =>
          match child.status with
          | .active | .waiting _ => none
          | .finished out =>
            let joiner' := threadJoinParentThreadTb joiner child
            let s' : ConcurrentStateTb :=
              { s with threads := listSet s.threads joinerTid joiner' }
            let lmeta' : ThreadLifecycleMeta :=
              { lmeta with joinedTids := lmeta.joinedTids ++ [childTid] }
            some (.step (s', lmeta', out))
    | .waiting _ | .finished _ => none
  | none => none

/-- Tree Borrows (`ConcurrentStateTb`) mirror of `evalScopeEnterV2`. -/
noncomputable def evalScopeEnterV3Tb (s : ConcurrentStateTb)
    (lmeta : ThreadLifecycleMeta) (ownerTid : ThreadId) :
    Option (StepResult (ConcurrentStateTb × ThreadLifecycleMeta × ScopeId)
      TerminalOut) :=
  match listGet? s.threads ownerTid with
  | some owner =>
    match owner.status with
    | .active =>
      let sid := lmeta.nextScopeId
      let scopeRec : ThreadScopeRecord :=
        { scopeId := sid
          ownerTid := ownerTid
          parentFrameDepth := owner.frames.length
          childTids := []
          closed := false }
      let lmeta' : ThreadLifecycleMeta :=
        { lmeta with
          nextScopeId := sid + 1
          scopes := scopeRec :: lmeta.scopes }
      let s' : ConcurrentStateTb :=
        { s with
          threads := listSet s.threads ownerTid (tickThreadHbTb owner) }
      some (.step (s', lmeta', sid))
    | .waiting _ | .finished _ => none
  | none => none

/-- Tree Borrows (`ConcurrentStateTb`) mirror of `evalScopeSpawnV2`. -/
noncomputable def evalScopeSpawnV3Tb (s : ConcurrentStateTb)
    (lmeta : ThreadLifecycleMeta) (ownerTid : ThreadId) (sid : ScopeId)
    (childFrames : List FrameTb) :
    Option (StepResult (ConcurrentStateTb × ThreadLifecycleMeta × ThreadId)
      TerminalOut) :=
  match listGet? s.threads ownerTid with
  | some owner =>
    match owner.status with
    | .active =>
      match findThreadScope sid lmeta.scopes with
      | none => some (.fault .undefined)
      | some scopeRec =>
        if scopeRec.closed || !Nat.beq scopeRec.ownerTid ownerTid then
          some (.fault .undefined)
        else
          match evalThreadSpawnV3Tb s lmeta ownerTid childFrames with
          | none => none
          | some (.fault k) => some (.fault k)
          | some (.done out) => some (.done out)
          | some (.step (s', lmeta1, childTid)) =>
            let scopeRec' : ThreadScopeRecord :=
              { scopeRec with childTids := scopeRec.childTids ++ [childTid] }
            let lmeta' : ThreadLifecycleMeta :=
              { lmeta1 with
                scopes := updateThreadScope scopeRec' lmeta1.scopes }
            some (.step (s', lmeta', childTid))
    | .waiting _ | .finished _ => none
  | none => none

/-- Tree Borrows (`ConcurrentStateTb`) mirror of `evalScopeExitV2`, enabling
`std::thread::scope` to compose directly with `evalConcStepV3Tb` and `FnExit`
protector clocks (`MemoryCellClocks`). -/
noncomputable def evalScopeExitV3Tb (s : ConcurrentStateTb)
    (lmeta : ThreadLifecycleMeta) (ownerTid : ThreadId) (sid : ScopeId) :
    Option (StepResult (ConcurrentStateTb × ThreadLifecycleMeta)
      TerminalOut) :=
  match listGet? s.threads ownerTid with
  | some owner =>
    match owner.status with
    | .active =>
      match findThreadScope sid lmeta.scopes with
      | none => some (.fault .undefined)
      | some scopeRec =>
        if scopeRec.closed || !Nat.beq scopeRec.ownerTid ownerTid then
          some (.fault .undefined)
        else
          match scopeJoinChildrenV3Tb s.threads lmeta.joinedTids owner
              scopeRec.childTids with
          | none => none
          | some (owner', joined') =>
            let scopeRec' : ThreadScopeRecord :=
              { scopeRec with closed := true }
            let lmeta' : ThreadLifecycleMeta :=
              { lmeta with
                joinedTids := joined'
                scopes := updateThreadScope scopeRec' lmeta.scopes }
            let s' : ConcurrentStateTb :=
              { s with threads := listSet s.threads ownerTid owner' }
            some (.step (s', lmeta'))
    | .waiting _ | .finished _ => none
  | none => none

/-- Unified action payload combining core `ORC11`/futex actions with thread
spawn, join, and `std::thread::scope` lifecycle transitions. -/
inductive ThreadLifecycleAction (Frame : Type) where
  | core (act : ConcThreadAction)
  | spawn (childFrames : List Frame)
  | join (childTid : ThreadId)
  | scopeEnter
  | scopeSpawn (sid : ScopeId) (childFrames : List Frame)
  | scopeExit (sid : ScopeId)

/-- Scheduler step choice for the scoped thread-lifecycle machine. -/
structure ConcLifecycleChoice (Frame : Type) where
  tid : ThreadId
  action : ThreadLifecycleAction Frame

/-- Unified Profile v2 step attempt delegating `.core` actions to
`tryConcStepV2` and handling spawn, join, and scope lifecycle actions. -/
noncomputable def tryConcLifecycleStepV2 (p : Program)
    (sc : ConcurrentStateScoped) (c : ConcLifecycleChoice FrameState) :
    Option (StepResult ConcurrentStateScoped TerminalOut) :=
  match c.action with
  | .core act =>
    match tryConcStepV2 p sc.state ⟨c.tid, act⟩ with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step s') => some (.step { sc with state := s' })
  | .spawn childFrames =>
    match evalThreadSpawnV2 sc.state sc.lifecycle c.tid childFrames with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta', _)) =>
      some (.step { state := s', lifecycle := lmeta' })
  | .join childTid =>
    match evalThreadJoinV2 sc.state sc.lifecycle c.tid childTid with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta', _)) =>
      some (.step { state := s', lifecycle := lmeta' })
  | .scopeEnter =>
    match evalScopeEnterV2 sc.state sc.lifecycle c.tid with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta', _)) =>
      some (.step { state := s', lifecycle := lmeta' })
  | .scopeSpawn sid childFrames =>
    match evalScopeSpawnV2 sc.state sc.lifecycle c.tid sid childFrames with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta', _)) =>
      some (.step { state := s', lifecycle := lmeta' })
  | .scopeExit sid =>
    match evalScopeExitV2 sc.state sc.lifecycle c.tid sid with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta')) =>
      some (.step { state := s', lifecycle := lmeta' })

/-- Totalized Profile v2 lifecycle small-step evaluator. -/
noncomputable def evalConcLifecycleStepV2 (p : Program)
    (c : ConcLifecycleChoice FrameState) (sc : ConcurrentStateScoped) :
    StepResult ConcurrentStateScoped TerminalOut :=
  match tryConcLifecycleStepV2 p sc c with
  | some res => res
  | none => .fault .unsupported

/-- Single-step Profile v2 lifecycle relation over enabled choices. -/
def ConcLifecycleStepV2 (p : Program) (sc : ConcurrentStateScoped)
    (res : StepResult ConcurrentStateScoped TerminalOut) : Prop :=
  ∃ c : ConcLifecycleChoice FrameState,
    tryConcLifecycleStepV2 p sc c = some res

/-- Reflexive-transitive closure of `ConcLifecycleStepV2`. -/
inductive ConcLifecycleReachesV2 (p : Program) :
    ConcurrentStateScoped → ConcurrentStateScoped → Prop where
  | refl (sc : ConcurrentStateScoped) : ConcLifecycleReachesV2 p sc sc
  | tail {sc₁ sc₂ sc₃ : ConcurrentStateScoped} :
      ConcLifecycleReachesV2 p sc₁ sc₂ →
      ConcLifecycleStepV2 p sc₂ (.step sc₃) →
      ConcLifecycleReachesV2 p sc₁ sc₃

/-- Unified Profile v3 Tree Borrows step attempt delegating `.core` actions
to `tryConcStepV3Tb` and handling spawn, join, and scope lifecycle actions. -/
noncomputable def tryConcLifecycleStepV3Tb (p : Program)
    (progMeta : TbProgramMeta) (sc : ConcurrentStateScopedTb)
    (c : ConcLifecycleChoice FrameTb) :
    Option (StepResult ConcurrentStateScopedTb TerminalOut) :=
  match c.action with
  | .core act =>
    match tryConcStepV3Tb p progMeta sc.state ⟨c.tid, act⟩ with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step s') => some (.step { sc with state := s' })
  | .spawn childFrames =>
    match evalThreadSpawnV3Tb sc.state sc.lifecycle c.tid childFrames with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta', _)) =>
      some (.step { state := s', lifecycle := lmeta' })
  | .join childTid =>
    match evalThreadJoinV3Tb sc.state sc.lifecycle c.tid childTid with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta', _)) =>
      some (.step { state := s', lifecycle := lmeta' })
  | .scopeEnter =>
    match evalScopeEnterV3Tb sc.state sc.lifecycle c.tid with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta', _)) =>
      some (.step { state := s', lifecycle := lmeta' })
  | .scopeSpawn sid childFrames =>
    match evalScopeSpawnV3Tb sc.state sc.lifecycle c.tid sid childFrames with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta', _)) =>
      some (.step { state := s', lifecycle := lmeta' })
  | .scopeExit sid =>
    match evalScopeExitV3Tb sc.state sc.lifecycle c.tid sid with
    | none => none
    | some (.fault k) => some (.fault k)
    | some (.done out) => some (.done out)
    | some (.step (s', lmeta')) =>
      some (.step { state := s', lifecycle := lmeta' })

/-- Totalized Profile v3 Tree Borrows lifecycle small-step evaluator. -/
noncomputable def evalConcLifecycleStepV3Tb (p : Program)
    (progMeta : TbProgramMeta) (c : ConcLifecycleChoice FrameTb)
    (sc : ConcurrentStateScopedTb) :
    StepResult ConcurrentStateScopedTb TerminalOut :=
  match tryConcLifecycleStepV3Tb p progMeta sc c with
  | some res => res
  | none => .fault .unsupported

/-- Single-step Profile v3 Tree Borrows lifecycle relation over enabled
choices. -/
def ConcLifecycleStepV3Tb (p : Program) (progMeta : TbProgramMeta)
    (sc : ConcurrentStateScopedTb)
    (res : StepResult ConcurrentStateScopedTb TerminalOut) : Prop :=
  ∃ c : ConcLifecycleChoice FrameTb,
    tryConcLifecycleStepV3Tb p progMeta sc c = some res

/-- Reflexive-transitive closure of `ConcLifecycleStepV3Tb`. -/
inductive ConcLifecycleReachesV3Tb (p : Program) (progMeta : TbProgramMeta) :
    ConcurrentStateScopedTb → ConcurrentStateScopedTb → Prop where
  | refl (sc : ConcurrentStateScopedTb) :
      ConcLifecycleReachesV3Tb p progMeta sc sc
  | tail {sc₁ sc₂ sc₃ : ConcurrentStateScopedTb} :
      ConcLifecycleReachesV3Tb p progMeta sc₁ sc₂ →
      ConcLifecycleStepV3Tb p progMeta sc₂ (.step sc₃) →
      ConcLifecycleReachesV3Tb p progMeta sc₁ sc₃

/-! ## 12. Per-Thread TLS and `std::thread::panicking()` Unwind (`T3c`)

Purely additive Ring-0 operational semantics for per-thread Thread-Local
Storage (`LocalKey` slot lifecycle, per-thread allocation map, and
thread-exit destruction) and per-thread `std::thread::panicking()` unwind
depth (supporting `-Cpanic=unwind` guard poisoning via `Ordering::Release`
atomic stores and fail-closed double-panic abort).

- Each `(tid, kid)` slot progresses strictly through `.uninitialized` ->
  `.initializing` -> `.initialized aid` -> `.destroyed`. Re-entrant
  initialization cycles, duplicate initialization, and post-destruction
  accesses fail closed with `.error .undefined`.
- `tlsDestroyThread` transitions every slot belonging to `tid` to
  `.destroyed` while leaving all other threads' slots untouched.
- Each thread tracks `panicDepth` and `caughtCount` in `ThreadUnwindState`:
  entering panic unwind from `panicDepth = 0` sets `panicDepth := 1`; a
  second panic while `panicDepth > 0` models double-panic abort and fails
  closed with `.error .unsupported` (distinct from UB `.undefined`);
  `evalCatchUnwind` requires `panicDepth = 1`, resets `panicDepth := 0`, and
  increments `caughtCount`.
- `evalPoisonOnDropV2` and `evalPoisonOnDropV3Tb` model `MutexGuard::drop`
  and `RwLockWriteGuard::drop`: when `threadIsPanicking tls tid` is `true`,
  they commit an `Ordering::Release` atomic store of byte `1` via
  `applyAtomicStoreGated`; otherwise they leave the poison flag untouched. -/

/-- Identifier of a static `LocalKey` TLS slot. -/
abbrev LocalKeyId := Nat

/-- Lifecycle state of one per-thread `LocalKey` slot. -/
inductive LocalKeySlotState where
  | uninitialized
  | initializing
  | initialized (aid : AllocId)
  | destroyed

/-- Destructor execution order policy on thread exit. -/
inductive TlsDestructorOrder where
  | lifo
  | unspecified

/-- Per-thread unwind state tracking `std::thread::panicking()` depth
(`0` = normal, `1` = unwinding, `>= 2` = double-panic abort) and caught
unwinds. -/
structure ThreadUnwindState where
  panicDepth : Nat
  caughtCount : Nat

/-- Per-thread TLS slot map and unwind-depth runtime state. -/
structure TlsRuntimeState where
  slots : List (ThreadId × LocalKeyId × LocalKeySlotState)
  unwind : List (ThreadId × ThreadUnwindState)

/-- Initial empty `TlsRuntimeState` (all slots `.uninitialized`, all threads
at `panicDepth = 0`). -/
noncomputable def emptyTlsRuntimeState : TlsRuntimeState :=
  { slots := [], unwind := [] }

/-- Look up `(tid, kid)` in `slots`, defaulting to `.uninitialized`. -/
noncomputable def lookupLocalKeySlot (tid : ThreadId) (kid : LocalKeyId) :
    List (ThreadId × LocalKeyId × LocalKeySlotState) →
    LocalKeySlotState
  | [] => .uninitialized
  | (t, k, st) :: rest =>
    if Nat.beq t tid && Nat.beq k kid then st
    else lookupLocalKeySlot tid kid rest

/-- Set `(tid, kid)` to `st` in `slots` (inserting if absent). -/
noncomputable def setLocalKeySlot (tid : ThreadId) (kid : LocalKeyId)
    (st : LocalKeySlotState) :
    List (ThreadId × LocalKeyId × LocalKeySlotState) →
    List (ThreadId × LocalKeyId × LocalKeySlotState)
  | [] => [(tid, kid, st)]
  | (t, k, old) :: rest =>
    if Nat.beq t tid && Nat.beq k kid then (tid, kid, st) :: rest
    else (t, k, old) :: setLocalKeySlot tid kid st rest

/-- Look up `tid`'s unwind state, defaulting to `{ 0, 0 }`. -/
noncomputable def lookupThreadUnwind (tid : ThreadId) :
    List (ThreadId × ThreadUnwindState) → ThreadUnwindState
  | [] => { panicDepth := 0, caughtCount := 0 }
  | (t, u) :: rest =>
    if Nat.beq t tid then u else lookupThreadUnwind tid rest

/-- Set `tid`'s unwind state to `u` (inserting if absent). -/
noncomputable def setThreadUnwind (tid : ThreadId) (u : ThreadUnwindState) :
    List (ThreadId × ThreadUnwindState) →
    List (ThreadId × ThreadUnwindState)
  | [] => [(tid, u)]
  | (t, old) :: rest =>
    if Nat.beq t tid then (tid, u) :: rest
    else (t, old) :: setThreadUnwind tid u rest

/-- Whether thread `tid` is currently unwinding (`std::thread::panicking()`).
-/
noncomputable def threadIsPanicking (tls : TlsRuntimeState)
    (tid : ThreadId) : Bool :=
  Nat.blt 0 (lookupThreadUnwind tid tls.unwind).panicDepth

/-- Begin lazy initialization of `(tid, kid)`: requires `.uninitialized` and
transitions to `.initializing`; fails closed with `.error .undefined` on
re-entrant initialization, duplicate initialization, or post-destruction
access. -/
noncomputable def tlsBeginInit (tls : TlsRuntimeState) (tid : ThreadId)
    (kid : LocalKeyId) : Except FaultKind TlsRuntimeState :=
  match lookupLocalKeySlot tid kid tls.slots with
  | .uninitialized =>
    .ok { tls with
      slots := setLocalKeySlot tid kid .initializing tls.slots }
  | .initializing | .initialized _ | .destroyed => .error .undefined

/-- Finish initialization of `(tid, kid)` with allocation `aid`: requires
`.initializing` and transitions to `.initialized aid`; fails closed with
`.error .undefined` otherwise. -/
noncomputable def tlsFinishInit (tls : TlsRuntimeState) (tid : ThreadId)
    (kid : LocalKeyId) (aid : AllocId) : Except FaultKind TlsRuntimeState :=
  match lookupLocalKeySlot tid kid tls.slots with
  | .initializing =>
    .ok { tls with
      slots := setLocalKeySlot tid kid (.initialized aid) tls.slots }
  | .uninitialized | .initialized _ | .destroyed => .error .undefined

/-- Read the allocation backing `(tid, kid)`: returns `.ok none` if
`.uninitialized`, `.ok (some aid)` if `.initialized aid`, and fails closed
with `.error .undefined` if `.initializing` or `.destroyed`. -/
noncomputable def tlsGetAlloc (tls : TlsRuntimeState) (tid : ThreadId)
    (kid : LocalKeyId) : Except FaultKind (Option AllocId) :=
  match lookupLocalKeySlot tid kid tls.slots with
  | .uninitialized => .ok none
  | .initialized aid => .ok (some aid)
  | .initializing | .destroyed => .error .undefined

/-- Transition every slot of `tid` to `.destroyed`, leaving all other
threads' slots untouched. -/
noncomputable def tlsDestroyThreadSlots (tid : ThreadId) :
    List (ThreadId × LocalKeyId × LocalKeySlotState) →
    List (ThreadId × LocalKeyId × LocalKeySlotState)
  | [] => []
  | (t, kid, st) :: rest =>
    let st' := if Nat.beq t tid then .destroyed else st
    (t, kid, st') :: tlsDestroyThreadSlots tid rest

/-- Run thread-exit TLS destruction for `tid`: transitions every slot
`(t, kid, st)` with `Nat.beq t tid` to `(t, kid, .destroyed)` while
preserving all other threads' slots and all unwind states. -/
noncomputable def tlsDestroyThread (tls : TlsRuntimeState) (tid : ThreadId) :
    TlsRuntimeState :=
  { tls with slots := tlsDestroyThreadSlots tid tls.slots }

/-- Enter panic unwind on thread `tid`: transitions `panicDepth` from `0` to
`1`, and fails closed with `.error .unsupported` on double-panic during an
active unwind (`panicDepth > 0`, modeling process abort rather than UB). -/
noncomputable def evalEnterPanicUnwind (tls : TlsRuntimeState)
    (tid : ThreadId) : Except FaultKind TlsRuntimeState :=
  let u := lookupThreadUnwind tid tls.unwind
  if Nat.beq u.panicDepth 0 then
    let u' : ThreadUnwindState := { u with panicDepth := 1 }
    .ok { tls with unwind := setThreadUnwind tid u' tls.unwind }
  else
    .error .unsupported

/-- Catch an active unwind on thread `tid` (`std::panic::catch_unwind`):
requires `panicDepth = 1`, resets `panicDepth := 0`, and increments
`caughtCount`. Fails closed with `.error .undefined` otherwise. -/
noncomputable def evalCatchUnwind (tls : TlsRuntimeState) (tid : ThreadId) :
    Except FaultKind TlsRuntimeState :=
  let u := lookupThreadUnwind tid tls.unwind
  if Nat.beq u.panicDepth 1 then
    let u' : ThreadUnwindState :=
      { panicDepth := 0, caughtCount := u.caughtCount + 1 }
    .ok { tls with unwind := setThreadUnwind tid u' tls.unwind }
  else
    .error .undefined

/-- Evaluate `std::thread::panicking()` on thread `tid`. -/
noncomputable def evalReadPanicking (tls : TlsRuntimeState) (tid : ThreadId) :
    Bool :=
  threadIsPanicking tls tid

/-- Concurrent TLS and unwind action payload for `evalTlsActionV2` and
`evalTlsActionV3Tb`. -/
inductive TlsUnwindAction where
  | tlsBeginInit (kid : LocalKeyId)
  | tlsFinishInit (kid : LocalKeyId) (aid : AllocId)
  | tlsReadSlot (kid : LocalKeyId)
  | enterPanicUnwind
  | catchUnwind
  | readPanicking
  | finishThreadWithTlsDestructors (out : TerminalOut)

/-- Finish active thread `tid` in `ConcurrentState` with terminal outcome
`out`, marking all TLS slots of `tid` `.destroyed` and ticking `tid`'s
happens-before clock. -/
noncomputable def evalFinishThreadWithTlsV2 (s : ConcurrentState)
    (tls : TlsRuntimeState) (tid : ThreadId) (out : TerminalOut) :
    Option (StepResult (ConcurrentState × TlsRuntimeState) TerminalOut) :=
  match listGet? s.threads tid with
  | none => none
  | some th =>
    match th.status with
    | .active =>
      let thDone := tickThreadHb
        { th with frames := [], status := .finished out
                  waitEpisodeDepth := none }
      let s' : ConcurrentState :=
        { s with threads := listSet s.threads tid thDone }
      some (.step (s', tlsDestroyThread tls tid))
    | .waiting _ | .finished _ => none

/-- Tree Borrows (`ConcurrentStateTb`) mirror of `evalFinishThreadWithTlsV2`,
releasing active protector frames on `.returned`/`.unwound` outcomes. -/
noncomputable def evalFinishThreadWithTlsV3Tb (s : ConcurrentStateTb)
    (tls : TlsRuntimeState) (tid : ThreadId) (out : TerminalOut) :
    Option (StepResult (ConcurrentStateTb × TlsRuntimeState) TerminalOut) :=
  match listGet? s.threads tid with
  | none => none
  | some th =>
    match th.status with
    | .active =>
      let tbDone :=
        match out with
        | .returned _ | .unwound _ =>
          tbReleaseFramesOnDone s.mem s.tbState th.frames
        | .aborted _ => s.tbState
      let thDone := tickThreadHbTb (settleWaitEpisodeTb
        { th with frames := [], status := .finished out })
      let s' : ConcurrentStateTb :=
        { s with tbState := tbDone, threads := listSet s.threads tid thDone }
      some (.step (s', tlsDestroyThread tls tid))
    | .waiting _ | .finished _ => none

/-- Execute one TLS or `std::thread::panicking()` unwind action for active
thread `tid` in `ConcurrentState`. Ticks `tid`'s happens-before clock, fails
closed to `some (.fault k)` on `.error k`, and returns
`(s', tls', optAlloc, isPanicking)`. -/
noncomputable def evalTlsActionV2 (s : ConcurrentState)
    (tls : TlsRuntimeState) (tid : ThreadId) (act : TlsUnwindAction) :
    Option (StepResult
      (ConcurrentState × TlsRuntimeState × Option AllocId × Bool)
      TerminalOut) :=
  match listGet? s.threads tid with
  | none => none
  | some th =>
    match th.status with
    | .waiting _ | .finished _ => none
    | .active =>
      let sTick : ConcurrentState :=
        { s with threads := listSet s.threads tid (tickThreadHb th) }
      match act with
      | .tlsBeginInit kid =>
        match tlsBeginInit tls tid kid with
        | .error k => some (.fault k)
        | .ok tls' =>
          some (.step (sTick, tls', none, threadIsPanicking tls' tid))
      | .tlsFinishInit kid aid =>
        match tlsFinishInit tls tid kid aid with
        | .error k => some (.fault k)
        | .ok tls' =>
          some (.step (sTick, tls', some aid, threadIsPanicking tls' tid))
      | .tlsReadSlot kid =>
        match tlsGetAlloc tls tid kid with
        | .error k => some (.fault k)
        | .ok optAid =>
          some (.step (sTick, tls, optAid, threadIsPanicking tls tid))
      | .enterPanicUnwind =>
        match evalEnterPanicUnwind tls tid with
        | .error k => some (.fault k)
        | .ok tls' =>
          some (.step (sTick, tls', none, threadIsPanicking tls' tid))
      | .catchUnwind =>
        match evalCatchUnwind tls tid with
        | .error k => some (.fault k)
        | .ok tls' =>
          some (.step (sTick, tls', none, threadIsPanicking tls' tid))
      | .readPanicking =>
        some (.step (sTick, tls, none, evalReadPanicking tls tid))
      | .finishThreadWithTlsDestructors out =>
        match evalFinishThreadWithTlsV2 s tls tid out with
        | none => none
        | some (.fault k) => some (.fault k)
        | some (.done o) => some (.done o)
        | some (.step (s', tls')) =>
          some (.step (s', tls', none, threadIsPanicking tls' tid))

/-- Tree Borrows (`ConcurrentStateTb`) mirror of `evalTlsActionV2`. -/
noncomputable def evalTlsActionV3Tb (s : ConcurrentStateTb)
    (tls : TlsRuntimeState) (tid : ThreadId) (act : TlsUnwindAction) :
    Option (StepResult
      (ConcurrentStateTb × TlsRuntimeState × Option AllocId × Bool)
      TerminalOut) :=
  match listGet? s.threads tid with
  | none => none
  | some th =>
    match th.status with
    | .waiting _ | .finished _ => none
    | .active =>
      let sTick : ConcurrentStateTb :=
        { s with threads := listSet s.threads tid (tickThreadHbTb th) }
      match act with
      | .tlsBeginInit kid =>
        match tlsBeginInit tls tid kid with
        | .error k => some (.fault k)
        | .ok tls' =>
          some (.step (sTick, tls', none, threadIsPanicking tls' tid))
      | .tlsFinishInit kid aid =>
        match tlsFinishInit tls tid kid aid with
        | .error k => some (.fault k)
        | .ok tls' =>
          some (.step (sTick, tls', some aid, threadIsPanicking tls' tid))
      | .tlsReadSlot kid =>
        match tlsGetAlloc tls tid kid with
        | .error k => some (.fault k)
        | .ok optAid =>
          some (.step (sTick, tls, optAid, threadIsPanicking tls tid))
      | .enterPanicUnwind =>
        match evalEnterPanicUnwind tls tid with
        | .error k => some (.fault k)
        | .ok tls' =>
          some (.step (sTick, tls', none, threadIsPanicking tls' tid))
      | .catchUnwind =>
        match evalCatchUnwind tls tid with
        | .error k => some (.fault k)
        | .ok tls' =>
          some (.step (sTick, tls', none, threadIsPanicking tls' tid))
      | .readPanicking =>
        some (.step (sTick, tls, none, evalReadPanicking tls tid))
      | .finishThreadWithTlsDestructors out =>
        match evalFinishThreadWithTlsV3Tb s tls tid out with
        | none => none
        | some (.fault k) => some (.fault k)
        | some (.done o) => some (.done o)
        | some (.step (s', tls')) =>
          some (.step (s', tls', none, threadIsPanicking tls' tid))

/-- Model `MutexGuard::drop` / `RwLockWriteGuard::drop` unwind poisoning on
`ConcurrentState`: reads `threadIsPanicking tls tid`; when `true`, performs
an `Ordering::Release` atomic store of `poisonByte = 1` at
`(poisonAid, poisonOff)` via `applyAtomicStoreGated` and returns
`(s', tls, true)`; when `false`, leaves the poison flag untouched and returns
`(s, tls, false)`. -/
noncomputable def evalPoisonOnDropV2 (s : ConcurrentState)
    (tls : TlsRuntimeState) (tid : ThreadId) (poisonAid : AllocId)
    (poisonOff : Nat) (fromTs toTs : DenseTime) :
    Option (StepResult (ConcurrentState × TlsRuntimeState × Bool)
      TerminalOut) :=
  match listGet? s.threads tid with
  | none => none
  | some th =>
    match th.status with
    | .waiting _ | .finished _ => none
    | .active =>
      if threadIsPanicking tls tid then
        match applyAtomicStoreGated tid .release poisonAid poisonOff 1
            fromTs toTs [.init 1 none] s th with
        | none => none
        | some (.error k) => some (.fault k)
        | some (.ok (mem', ex', th', sGlobalSc')) =>
          let thFinal := tickThreadHb th'
          let s' : ConcurrentState :=
            { s with
              mem := mem'
              concExtras := syncExtrasWithMem mem' ex'
              threads := listSet s.threads tid thFinal
              sGlobalSc := sGlobalSc' }
          some (.step (s', tls, true))
      else
        some (.step (s, tls, false))

/-- Tree Borrows (`ConcurrentStateTb`) mirror of `evalPoisonOnDropV2`. -/
noncomputable def evalPoisonOnDropV3Tb (s : ConcurrentStateTb)
    (tls : TlsRuntimeState) (tid : ThreadId) (poisonAid : AllocId)
    (poisonOff : Nat) (fromTs toTs : DenseTime) :
    Option (StepResult (ConcurrentStateTb × TlsRuntimeState × Bool)
      TerminalOut) :=
  match listGet? s.threads tid with
  | none => none
  | some th =>
    match th.status with
    | .waiting _ | .finished _ => none
    | .active =>
      if threadIsPanicking tls tid then
        match applyAtomicStoreGated tid .release poisonAid poisonOff 1
            fromTs toTs [.init 1 none] s.toV2 th.toV2 with
        | none => none
        | some (.error k) => some (.fault k)
        | some (.ok (mem', ex', thV2', sGlobalSc')) =>
          let thFinal := tickThreadHbTb (th.withV2Views thV2' th.frames)
          let s' : ConcurrentStateTb :=
            { s with
              mem := mem'
              concExtras := syncExtrasWithMem mem' ex'
              threads := listSet s.threads tid thFinal
              sGlobalSc := sGlobalSc' }
          some (.step (s', tls, true))
      else
        some (.step (s, tls, false))

/-! ## 13. Definition-Only Spec Vocabulary: `VisCone` & `ConcurrentFnContract`

Purely additive Ring-0 definition-only claim vocabulary (`T3d`) with zero
operational effect on step transitions or UB (settling the `WM-D2` boundary):

1. **`VisCone` encapsulated type invariants:** privacy-cone framing for safe
   Rust wrappers such as `Mutex<T>`, `nonpoison::Mutex<T>`, `OnceLock<T>`,
   `RwLock<T>`, and `Arc<T>`. Distinguishes module-private fields
   (`VisFieldRange`) owned by `ownerModule` from safe-client-accessible regions
   so external safe code cannot directly touch encapsulated state and API steps
   (including `mem::forget(guard)` + `get_mut()` hazards) must preserve
   `cone.inv` at boundaries.
2. **Open-world rely/guarantee `ConcurrentFnContract`:** lifts closed-world
   `ConcurrentClientClaim` harnesses to open-world modular library contracts
   carrying `pre`, `rely`, `guar`, `postNormal`, and `postUnwind` (supporting
   `-Cpanic=unwind` poisoning contracts) plus frame preservation across
   arbitrary concurrent environments (`OpenWorldModularSound`,
   `ConcurrentLibClaim`). -/

/-- Module/crate visibility identifier for `VisCone` privacy-cone framing. -/
abbrev VisModuleId := Nat

/-- Encapsulated byte range `[offset, offset + size)` inside allocation
`allocId` owned by module `ownerModule`. -/
structure VisFieldRange where
  allocId : AllocId
  offset : Nat
  size : Nat
  ownerModule : VisModuleId

/-- Whether two `VisFieldRange`s live in the same allocation and have
overlapping non-empty byte intervals `[offset, offset + size)`. -/
noncomputable def visRangeOverlaps (a b : VisFieldRange) : Bool :=
  Nat.beq a.allocId b.allocId &&
    rangeOverlaps a.offset a.size b.offset b.size

/-- Encapsulated type-invariant privacy cone owned by `ownerModule`: external
safe clients (`callerMod ≠ ownerModule`) may not directly read or write bytes
in `encapsulated`, while methods of `ownerModule` preserve `inv` across API
boundaries. -/
structure VisCone where
  ownerModule : VisModuleId
  encapsulated : List VisFieldRange
  inv : ConcurrentState → Prop

/-- Whether memory access `acc` performed by module `callerMod` respects
`cone`: accesses inside `cone.ownerModule` are permitted (subject to `inv`
preservation), whereas external modules may not overlap any range in
`cone.encapsulated`. -/
noncomputable def accessRespectsVisCone (callerMod : VisModuleId)
    (cone : VisCone) (acc : MemAccess) : Bool :=
  if Nat.beq callerMod cone.ownerModule then true
  else !(cone.encapsulated.any (fun r =>
    Nat.beq r.allocId acc.allocId &&
      rangeOverlaps r.offset r.size acc.offset acc.size))

/-- Whether every memory access in `accs` performed by `callerMod` respects
`cone`. -/
noncomputable def accessesRespectVisCone (callerMod : VisModuleId)
    (cone : VisCone) (accs : List MemAccess) : Bool :=
  accs.all (accessRespectsVisCone callerMod cone)

/-- Every transition in `stepRel` preserves `cone.inv`. -/
def VisConePreservedByStep
    (stepRel : ConcurrentState → ConcurrentState → Prop)
    (cone : VisCone) : Prop :=
  ∀ s s', cone.inv s → stepRel s s' → cone.inv s'

/-- `cone.inv` is stable across every environment transition in `envRel`. -/
def VisConeStableAcrossEnv
    (envRel : ConcurrentState → ConcurrentState → Prop)
    (cone : VisCone) : Prop :=
  ∀ s s', cone.inv s → envRel s s' → cone.inv s'

/-- Every encapsulated `VisCone` invariant in `cones` holds at state `s`. -/
def AllVisConesHold (cones : List VisCone) (s : ConcurrentState) : Prop :=
  ∀ cone, cone ∈ cones → cone.inv s

/-- Open-world rely/guarantee function contract over `ConcurrentState`,
carrying encapsulated `VisCone` invariants, permitted environment transitions
(`rely`), guaranteed thread transitions (`guar`), and separate normal vs.
unwind postconditions (`postNormal`, `postUnwind`) for `-Cpanic=unwind`
poisoning specifications. -/
structure ConcurrentFnContract where
  ownerModule : VisModuleId
  cones : List VisCone
  pre : ConcurrentState → ThreadId → Prop
  rely : ThreadId → ConcurrentState → ConcurrentState → Prop
  guar : ThreadId → ConcurrentState → ConcurrentState → Prop
  postNormal : ConcurrentState → ThreadId → Prop
  postUnwind : ConcurrentState → ThreadId → Prop

/-- State predicate `P` is closed (stable) under environment transitions in
`rely`. -/
def RelyClosed (rely : ConcurrentState → ConcurrentState → Prop)
    (P : ConcurrentState → Prop) : Prop :=
  ∀ s s', P s → rely s s' → P s'

/-- Well-formedness of open-world contract `c` on thread `tid`: `c.rely tid`
is reflexive and transitive, and `pre`, `postNormal`, `postUnwind`, plus every
`cone.inv` for `cone ∈ c.cones` are `RelyClosed (c.rely tid)`. -/
def ContractWellFormed (c : ConcurrentFnContract) (tid : ThreadId) : Prop :=
  (∀ s, c.rely tid s s) ∧
  (∀ s₁ s₂ s₃,
    c.rely tid s₁ s₂ → c.rely tid s₂ s₃ → c.rely tid s₁ s₃) ∧
  RelyClosed (c.rely tid) (fun s => c.pre s tid) ∧
  RelyClosed (c.rely tid) (fun s => c.postNormal s tid) ∧
  RelyClosed (c.rely tid) (fun s => c.postUnwind s tid) ∧
  (∀ cone, cone ∈ c.cones → RelyClosed (c.rely tid) cone.inv)

/-- If thread `tid` has finished in `s'`, its terminal outcome satisfies
`postNormal` on `.returned _` or `postUnwind` on `.unwound _`, failing closed
on `.aborted _`. Active and waiting threads impose no terminal check yet. -/
def ConcurrentThreadOutcomeMatches (c : ConcurrentFnContract)
    (tid : ThreadId) (s' : ConcurrentState) : Prop :=
  match listGet? s'.threads tid with
  | some th' =>
    match th'.status with
    | .finished (.returned _) => c.postNormal s' tid
    | .finished (.unwound _) => c.postUnwind s' tid
    | .finished (.aborted _) => False
    | .active | .waiting _ => True
  | none => True

/-- Every enabled single step of `tid` from `s` under `stepTid` either steps
to `s'` satisfying `c.guar tid s s'`, preserving every `cone.inv` in
`c.cones`, and matching `postNormal`/`postUnwind` if `tid` finished; or
terminates directly with `.done (.returned _)` into `postNormal` or
`.done (.unwound _)` into `postUnwind`. Never faults (fail-closed on both
`.fault .undefined` and `.fault .unsupported`) and fails closed on `.aborted`.
-/
def ConcurrentStepSafeUnderContract
    (stepTid : ThreadId → ConcurrentState →
      StepResult ConcurrentState TerminalOut → Prop)
    (c : ConcurrentFnContract) (tid : ThreadId)
    (s : ConcurrentState) : Prop :=
  ∀ res, stepTid tid s res →
    match res with
    | .step s' =>
      c.guar tid s s' ∧
      AllVisConesHold c.cones s' ∧
      ConcurrentThreadOutcomeMatches c tid s'
    | .done (.returned _) => c.postNormal s tid
    | .done (.unwound _) => c.postUnwind s tid
    | .done (.aborted _) => False
    | .fault _ => False

/-- Mutual rely/guarantee compatibility between two open-world contracts `c1`
(on `tid1`) and `c2` (on `tid2`): each contract's guaranteed transitions are
admitted by the other's rely relation. -/
def OpenWorldModularSound (c1 c2 : ConcurrentFnContract)
    (tid1 tid2 : ThreadId) : Prop :=
  (∀ s s', c1.guar tid1 s s' → c2.rely tid2 s s') ∧
  (∀ s s', c2.guar tid2 s s' → c1.rely tid1 s s')

/-- Single-step concurrent Profile v2 relation (`ConcStepV2 p`) restricted to
scheduler choices for thread `tid`. -/
def ConcStepV2ForTid (p : Program) (tid : ThreadId) (s : ConcurrentState)
    (res : StepResult ConcurrentState TerminalOut) : Prop :=
  ∃ act : ConcThreadAction,
    ValidConcChoice (tryConcStepV2 p) s ⟨tid, act⟩ ∧
    evalConcStepV2 p ⟨tid, act⟩ s = res

/-- Open-world modular library contract claim linking `ConcurrentFnContract`
to `ConcStepV2 p`: `c` is well-formed on `tid`, and every step taken by `tid`
from any state satisfying `c.pre s tid` and all encapsulated `VisCone`
invariants satisfies `ConcurrentStepSafeUnderContract` over
`ConcStepV2ForTid p` (preserving `c.guar tid` and all `cone.inv`, matching
terminal postconditions, and never faulting). -/
def ConcurrentLibClaim (p : Program) (c : ConcurrentFnContract)
    (tid : ThreadId) : Prop :=
  ContractWellFormed c tid ∧
  ∀ s : ConcurrentState,
    c.pre s tid →
    AllVisConesHold c.cones s →
    ConcurrentStepSafeUnderContract (ConcStepV2ForTid p) c tid s

end Trusted.Concurrency

end
