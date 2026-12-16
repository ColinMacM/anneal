-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.SetterExecV2
public import Anneal.PushElemV2

public section

namespace Anneal.EffectGenV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2 Anneal.WlpStepV2 Anneal.PureExecV2
open Anneal.VecFrameV2 Anneal.SetterExecV2 Anneal.WlpInvV2

/-!
# Effect Calls Under a Memory Invariant (`Anneal.EffectGenV2`)

The *effect fragment* (`BodyOkE tg kd cfg`) is a fragment of its own, not
an extension of the pure fragment of `Anneal.PureExecV2`. The two share a
scalar and control-flow core: copies, unprojected moves and scalar,
zero-sized and rodata-bytes constants as operands; unary operations, binary
operations other than `offset`, `intToInt` casts, discriminants,
dereference-headed borrows and tuples; and `goto`, `switchInt`, `assert`,
`return`, `unreachable` and `panicAbort`.
The effect fragment adds in-memory locals, borrows of unprojected locals,
payload-enum aggregates, writes `*_k = move _j` through a pointer, calls
through callee summaries, `Vec::index_mut`, `Vec::push`, and the core calls
of `PlainOpE`, which leave memory unchanged. It omits the pure fragment's
`boxAsRef` casts, struct and `Option` aggregates, `callNe`, and
`sliceLen`.

Each local has a syntactic tag (`TagV2`) saying what its pointer value points
to: anything, a pointer satisfying the predicate `W`, one of the base
pointers `bases i`, or a fresh allocation. Assignments must respect tags. A
borrow of an unprojected local promotes that local to memory, so `RvOkE`
admits it only for an untagged local other than the return local `_0`.
Which tags may be stored through, indexed mutably, or pushed onto is fixed
by an `OpCfgV2`. The caller of `effGen_summaryAt` shows that a memory
invariant `R` is closed under each admitted memory operation (`EnvOkV2`)
and under each callee's summary.

`effGen_summaryAt` runs one loop (`wlpLoopNextV2`) over the callee frame,
treating each call as a macro step through the callee's summary
(`WlpNextV2.callTerm`, `WlpV2.returnToAt`). The invariant (`EffInvV2`) is
that every slot respects its tag, every in-memory local lives in a fresh
allocation, and memory satisfies `R`.

Two instances take `R` to be `MemWV2 W`: memory differs from entry only in
fresh allocations and `W`. `effRO_summaryAt` (empty `W`, no admitted memory
operation) covers read-only bodies, and `effBuf_summaryAt` (`cfgBuf`) covers
bodies that write one buffer through `Vec::index_mut` on a base pointer.
-/

/-! ## Loops Whose Body Is a Macro Step -/

/-- After one step, partial correctness up to `stop`. -/
@[expose] def WlpNextV2 (p : Program) (stop : State → Prop)
    (post : TerminalOut → Prop) (s : State) : Prop :=
  match evalStepV2 p s with
  | .step s' => WlpV2 p stop post s'
  | .done out => post out
  | .fault _ => True

/-- `wlpLoopV2` with a multi-step body: from every `Inv` state that is not an
`Exit` state, after at least one step, every execution reaches `Inv` or
`Exit`. -/
theorem wlpLoopNextV2 {p : Program} {Inv Exit : State → Prop}
    {post : TerminalOut → Prop}
    (hStep : ∀ s, Inv s → Exit s ∨
      WlpNextV2 p (fun s' => Inv s' ∨ Exit s') post s)
    {s : State} (hInv : Inv s) : WlpV2 p Exit post s := by
  refine wlpLoopV2 ?_ hInv
  intro s hs
  cases hStep s hs with
  | inl hX => exact Or.inl hX
  | inr hN =>
    refine Or.inr ?_
    intro fuel
    revert hN
    unfold WlpNextV2
    cases evalStepV2 p s with
    | step s' => exact fun h => h fuel
    | done out => exact id
    | fault k => exact id

theorem WlpNextV2.of_stop {p : Program} {stop : State → Prop}
    {post : TerminalOut → Prop} {s : State}
    (h : match evalStepV2 p s with
      | .step s' => stop s'
      | .done out => post out
      | .fault _ => True) :
    WlpNextV2 p stop post s := by
  revert h
  unfold WlpNextV2
  cases evalStepV2 p s with
  | step s' => exact fun h => WlpV2.stop h
  | done out => exact id
  | fault k => exact id

/-- `.call` as the first step of `WlpNextV2`: for every callee body and every
successful argument evaluation, with the destination's type, the
continuation at the callee's entry frame. -/
theorem WlpNextV2.callTerm {p : Program} {body : Body} {bb : BasicBlock}
    {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {callee : DefId} {args : List Operand} {dst : Place}
    {t : BasicBlockId} {unwind : UnwindAction} {stop : State → Prop}
    {post : TerminalOut → Prop}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hEnd : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .call callee args dst (some t) unwind)
    (hPs : p.panicStrategy = .abort)
    (hK : ∀ dstTy calleeBody typedArgs locals1 mem1,
      Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy →
      Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody →
      evalArgOperandsV2 body.locals frame.locals m args =
        .ok (typedArgs, locals1, mem1) →
      WlpV2 p stop post (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop calleeBody (argValues typedArgs) 0 calleeBody.locals)
        dst t :: { frame with locals := locals1 } :: callers) cm mem1)) :
    WlpNextV2 p stop post (mkStateV2 (frame :: callers) cm m) := by
  unfold WlpNextV2
  rw [evalStepV2_callTerm hBody hBB hStmt hEnd hTerm]
  unfold evalCallV2
  rw [hPs]
  cases unwind with
  | cleanup c => exact True.intro
  | _ =>
    dsimp only
    cases moveDefinitelyDisjoint args dst with
    | false => exact True.intro
    | true =>
      cases callInPlaceArgsV2 frame.locals args with
      | true => exact True.intro
      | false =>
        cases localIsIndirectV2 frame.locals dst.localId with
        | true => exact True.intro
        | false =>
          cases hD : Trusted.MirSemantics.getElem? body.locals dst.localId with
          | none => exact True.intro
          | some dstTy =>
            cases hC : Trusted.MirSemantics.getElem? p.bodies callee with
            | none => exact True.intro
            | some calleeBody =>
              dsimp only
              cases bodyCallAdmittedWithProgramV2 p calleeBody with
              | false => exact True.intro
              | true =>
                cases Trusted.MirSemantics.getElem? calleeBody.locals 0 with
                | none => exact True.intro
                | some retTy =>
                  dsimp only
                  cases MirTy.beq retTy dstTy with
                  | false => exact True.intro
                  | true =>
                    cases hA : evalArgOperandsV2 body.locals frame.locals m
                        args with
                    | error k => exact True.intro
                    | ok r =>
                      have hK' := hK dstTy calleeBody r.1 r.2.1 r.2.2 hD hC hA
                      dsimp only
                      cases Trusted.MirSemantics.getElem? r.2.1 dst.localId with
                      | none => exact True.intro
                      | some slot =>
                        cases slot with
                        | dead => exact True.intro
                        | _ =>
                          dsimp only
                          cases (!typedArgsMatchV2 r.1 (paramTysV2 calleeBody) ||
                              !checkArgsMatchV2 (argValues r.1)
                                (paramTysV2 calleeBody)) with
                          | true => exact True.intro
                          | false =>
                            cases (!(if !tyListHasDynV2 (paramTysV2 calleeBody) then
                                  refsValidInMemList r.2.2 (paramTysV2 calleeBody)
                                    (argValues r.1)
                                else
                                  refsValidInMemListWithVTables p.vtables r.2.2
                                    (paramTysV2 calleeBody) (argValues r.1)) ||
                              !spansPairwiseDisjoint
                                (if !tyListHasDynV2 (paramTysV2 calleeBody) then
                                  valueAccessSpansList r.2.2 (paramTysV2 calleeBody)
                                    (argValues r.1)
                                else
                                  valueAccessSpansListWithVTables p.vtables r.2.2
                                    (paramTysV2 calleeBody) (argValues r.1))) with
                            | true => exact True.intro
                            | false => exact hK'

/-! ## Tagged Locals and Memory Effects -/

/-- What a local's pointer value is known to point to: anything, a pointer
satisfying `W`, the base pointer `bases i`, or a fresh allocation. -/
inductive TagV2 where
  | none
  | buf
  | base (i : Nat)
  | fresh

/-- The meaning of a tag for a pointer. -/
@[expose] def TagPred (W : PtrVal → Prop) (n0 : Nat)
    (bases : Nat → PtrVal) :
    TagV2 → PtrVal → Prop
  | .none, _ => True
  | .buf, q => W q
  | .base i, q => q = bases i
  | .fresh, q => ∀ b, q.allocId = some b → n0 ≤ b

@[expose] def TagV2.isNone : TagV2 → Bool
  | .none => true
  | _ => false

/-- A value tagged `a` may flow into a local tagged `b`. -/
@[expose] def TagV2.le : TagV2 → TagV2 → Bool
  | _, .none => true
  | .buf, .buf => true
  | .base i, .base j => Nat.beq i j
  | .fresh, .fresh => true
  | _, _ => false

theorem tag_le {W : PtrVal → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {a b : TagV2} {q : PtrVal} (h : TagV2.le a b = true)
    (hq : TagPred W n0 bases a q) : TagPred W n0 bases b q := by
  cases b <;> cases a <;> first
    | exact True.intro
    | exact hq
    | cases h
    | (have e := Nat.eq_of_beq_eq_true h
       subst e
       exact hq)

/-- A slot respects its local's tag, and an in-memory slot is untagged and
lives in a fresh allocation. -/
@[expose] def SlotInv (tg : LocalId → TagV2) (W : PtrVal → Prop) (n0 : Nat)
    (bases : Nat → PtrVal) (k : LocalId) (s : LocalSlot) : Prop :=
  (∀ q, s = .immediate (some (.ptr q)) → TagPred W n0 bases (tg k) q) ∧
  (∀ mp, s = .indirect mp →
    ((tg k).isNone && !(Nat.beq k 0)) = true ∧ n0 ≤ mp.allocId)

/-- Every slot respects `SlotInv`. -/
@[expose] def LInv (tg : LocalId → TagV2) (W : PtrVal → Prop) (n0 : Nat)
    (bases : Nat → PtrVal) (l : List LocalSlot) : Prop :=
  ∀ k s, Trusted.MirSemantics.getElem? l k = some s → SlotInv tg W n0 bases k s

theorem getElem_set_eq {α : Type} {b : α} :
    ∀ {l l1 : List α} {k : Nat},
      Trusted.MirSemantics.setElem? l k b = some l1 →
      Trusted.MirSemantics.getElem? l1 k = some b
  | [], _, _, h => by cases h
  | _ :: _, _, 0, h => by
    injection h with h
    subst h
    rfl
  | x :: xs, l1, k + 1, h => by
    unfold Trusted.MirSemantics.setElem? at h
    cases hS : Trusted.MirSemantics.setElem? xs k b with
    | none => rw [hS] at h; cases h
    | some xs' =>
      rw [hS] at h
      injection h with h
      subst h
      exact getElem_set_eq (k := k) hS

theorem linv_set {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {l l1 : List LocalSlot} {k : LocalId} {s : LocalSlot}
    (hL : LInv tg W n0 bases l) (hs : SlotInv tg W n0 bases k s)
    (h : Trusted.MirSemantics.setElem? l k s = some l1) :
    LInv tg W n0 bases l1 := by
  intro j s' hj
  cases hb : Nat.beq k j with
  | true =>
    have e := Nat.eq_of_beq_eq_true hb
    subst e
    rw [getElem_set_eq h] at hj
    injection hj with hj
    subst hj
    exact hs
  | false =>
    rw [getElem_set_ne hb h] at hj
    exact hL j s' hj

theorem slotInv_live {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {k : LocalId} (ty : MirTy) :
    SlotInv tg W n0 bases k (liveUninitSlot ty) := by
  refine ⟨?_, ?_⟩
  · intro q
    unfold liveUninitSlot
    cases ty with
    | enum ety =>
      dsimp only
      cases isZstEnumTy ety <;> (intro h; cases h)
    | _ => intro h; cases h
  · intro mp
    unfold liveUninitSlot
    cases ty with
    | enum ety =>
      dsimp only
      cases isZstEnumTy ety <;> (intro h; cases h)
    | _ => intro h; cases h

theorem slotInv_dead {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {k : LocalId} : SlotInv tg W n0 bases k .dead :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem slotInv_imm {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {k : LocalId} {v : Val}
    (hv : ∀ q, v = .ptr q → TagPred W n0 bases (tg k) q) :
    SlotInv tg W n0 bases k (.immediate (some v)) := by
  refine ⟨?_, fun _ h => (by cases h)⟩
  intro q hq
  injection hq with hq
  injection hq with hq
  exact hv q hq

/-- A memory transition that writes only allocations created at or after
`n0`, keeping `FreshV2` and never lowering `nextAllocId`. -/
@[expose] def FreshStepV2 (n0 : Nat) (m m1 : MemoryState) : Prop :=
  FramedV2 (fun id => n0 ≤ id) m m1 ∧ FreshV2 m1 ∧
    m.nextAllocId ≤ m1.nextAllocId

theorem FreshStepV2.refl {n0 : Nat} {m : MemoryState} (hF : FreshV2 m) :
    FreshStepV2 n0 m m :=
  ⟨FramedV2.refl _ _, hF, Nat.le_refl _⟩

theorem FreshStepV2.of_eq {n0 : Nat} {m m1 : MemoryState} (hF : FreshV2 m)
    (h : m1 = m) : FreshStepV2 n0 m m1 := by
  subst h
  exact FreshStepV2.refl hF

theorem FreshStepV2.trans {n0 : Nat} {m₁ m₂ m₃ : MemoryState}
    (a : FreshStepV2 n0 m₁ m₂) (b : FreshStepV2 n0 m₂ m₃) :
    FreshStepV2 n0 m₁ m₃ :=
  ⟨FramedV2.trans a.1 b.1, b.2.1, Nat.le_trans a.2.2 b.2.2⟩

theorem FreshStepV2.of_one {n0 a : Nat} {m m1 : MemoryState} (hA : n0 ≤ a)
    (hFm : FreshV2 m) (hN : m1.nextAllocId = m.nextAllocId)
    (hFr : FramedV2 (fun id => id = a) m m1) (hF : FreshV2 m → FreshV2 m1) :
    FreshStepV2 n0 m m1 :=
  ⟨FramedV2.mono hFr (fun _ h => h ▸ hA), hF hFm, Nat.le_of_eq hN.symm⟩

/-- Writes to fresh allocations or to `W` only, relative to entry memory
`m0`. -/
@[expose] def MemWV2 (W : AllocId → Prop) (m0 m : MemoryState) : Prop :=
  FramedV2 (fun id => m0.nextAllocId ≤ id ∨ W id) m0 m ∧ FreshV2 m ∧
    m0.nextAllocId ≤ m.nextAllocId

theorem memW_step {W : AllocId → Prop} {m0 m m1 : MemoryState}
    (h : MemWV2 W m0 m) (hs : FreshStepV2 m0.nextAllocId m m1) :
    MemWV2 W m0 m1 :=
  ⟨FramedV2.trans h.1 (FramedV2.mono hs.1 (fun _ h' => Or.inl h')), hs.2.1,
    Nat.le_trans h.2.2 hs.2.2⟩

theorem memW_writeW {W : AllocId → Prop} {m0 m m1 : MemoryState} {a : Nat}
    (h : MemWV2 W m0 m) (hW : W a) (hN : m1.nextAllocId = m.nextAllocId)
    (hFr : FramedV2 (fun id => id = a) m m1) (hF : FreshV2 m → FreshV2 m1) :
    MemWV2 W m0 m1 :=
  ⟨FramedV2.trans h.1 (FramedV2.mono hFr (fun _ h' => Or.inr (h' ▸ hW))),
    hF h.2.1, hN ▸ h.2.2⟩

/-! ## Admitted Memory Operations and the Memory Invariant -/

/-- Which tags may be stored through (`st`), indexed by `Vec::index_mut`
(`ix`, with destination type admitted by `ixTy`), and pushed onto by
`Vec::push` (`pu`). -/
structure OpCfgV2 where
  st : TagV2 → Bool
  ix : TagV2 → Bool
  ixTy : MirTy → Bool
  pu : TagV2 → Bool

/-- The closure conditions of a memory invariant `R` for entry allocation
bound `n0`: `R` implies freshness, survives writes to allocations created
after entry, and survives every memory operation that `cfg` admits on a
pointer of an admitted tag. `Vec::index_mut` on an admitted tag yields a
pointer satisfying `W`. -/
structure EnvOkV2 (R : MemoryState → Prop) (W : PtrVal → Prop) (n0 : Nat)
    (bases : Nat → PtrVal) (cfg : OpCfgV2) : Prop where
  fresh : ∀ m, R m → FreshV2 m ∧ n0 ≤ m.nextAllocId
  step : ∀ m m1, R m → FreshStepV2 n0 m m1 → R m1
  store : ∀ t q aid m m1, cfg.st t = true → TagPred W n0 bases t q → R m →
    q.allocId = some aid → m1.nextAllocId = m.nextAllocId →
    FramedV2 (fun id => id = aid) m m1 → FreshV2 m1 → R m1
  idx : ∀ t m ta ty v m1, cfg.ix t = true → cfg.ixTy ty = true → R m →
    (∀ t1 sp rest, ta = (t1, .ptr sp) :: rest → TagPred W n0 bases t sp) →
    execCoreCallOpWithMemOutcome m .vecIndexMut ta ty = .ok v m1 →
    ∀ q, v = .ptr q → W q
  push : ∀ t m ta ty v m1, cfg.pu t = true → R m →
    (∀ t1 sp rest, ta = (t1, .ptr sp) :: rest → TagPred W n0 bases t sp) →
    execCoreCallOpWithMemOutcome m .vecPush ta ty = .ok v m1 → R m1

/-! ## Operands -/

/-- Operands of the effect fragment: copies, unprojected moves, and
scalar, zero-sized and rodata-bytes constants. -/
@[expose] def OpOkE : Operand → Bool
  | .copy _ => true
  | .move ⟨_, []⟩ => true
  | .move _ => false
  | .constant c =>
    match c.lit with
    | .scalar _ | .zeroSized | .rodataBytes _ => true
    | _ => false

/-- The tag of an operand's value: its local's tag for an unprojected
local, else `none`. -/
@[expose] def opTag (tg : LocalId → TagV2) : Operand → TagV2
  | .copy ⟨j, []⟩ => tg j
  | .move ⟨j, []⟩ => tg j
  | _ => .none

theorem opOkE_ok {o : Operand} (h : OpOkE o = true) : OpOkV2 o = true := by
  cases o with
  | copy _ => rfl
  | move pl =>
    cases pl with
    | mk k ps =>
      cases ps with
      | nil => rfl
      | cons _ _ => cases h
  | constant c => exact h

theorem deinit_inv {m m1 : MemoryState} {ty : MirTy} {mp : MemPlace}
    (h : deinitIndirectV2 m ty mp = .ok m1) :
    m1.nextAllocId = m.nextAllocId ∧
      FramedV2 (fun id => id = mp.allocId) m m1 ∧
      (FreshV2 m → FreshV2 m1) := by
  unfold deinitIndirectV2 at h
  revert h
  cases layoutOfTyV2 ty with
  | none => intro h; cases h
  | some lay =>
    intro h
    let ⟨hN, hF, hFr, _, _⟩ := writeBytes_inv h
    exact ⟨hN, hF, hFr⟩

theorem readNil_tag {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState}
    {mv : Bool} {j : LocalId} {t : MirTy} {ov : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hL : LInv tg W n0 bases l)
    (h : readPlaceV2 bl l m mv ⟨j, []⟩ = .ok (t, ov, l1, m1)) :
    ∀ q, ov = some (.ptr q) → TagPred W n0 bases (tg j) q := by
  intro q hq
  cases readNil_cases h with
  | inl hI =>
    let ⟨o, hz, ho, _, _, _⟩ := hI
    subst ho
    subst hq
    exact (hL j _ hz).1 q rfl
  | inr hI =>
    let ⟨mp, hz, _, _, _⟩ := hI
    have hN := Anneal.InitLemmas.bool_and_left ((hL j _ hz).2 mp rfl).1
    revert hN
    cases tg j with
    | none => intro _; exact True.intro
    | _ => intro hN; cases hN

theorem opEff {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState}
    {o : Operand} {t : MirTy} {ov : Option Val} {l1 : List LocalSlot}
    {m1 : MemoryState} (hL : LInv tg W n0 bases l) (hF : FreshV2 m)
    (hOk : OpOkE o = true)
    (h : evalOperandToSlotV2 bl l m o = .ok (t, ov, l1, m1)) :
    FreshStepV2 n0 m m1 ∧ LInv tg W n0 bases l1 ∧
      (∀ q, ov = some (.ptr q) → TagPred W n0 bases (opTag tg o) q) := by
  cases o with
  | copy pl =>
    have h' : readPlaceV2 bl l m false pl = .ok (t, ov, l1, m1) := h
    let ⟨hl, hm⟩ := Anneal.WlpInvV2.readPlaceV2_copy_frame h'
    subst hl
    subst hm
    refine ⟨FreshStepV2.refl hF, hL, ?_⟩
    cases pl with
    | mk j ps =>
      cases ps with
      | nil => exact readNil_tag hL h'
      | cons _ _ => exact fun _ _ => True.intro
  | move pl =>
    cases pl with
    | mk j ps =>
      cases ps with
      | cons _ _ => cases hOk
      | nil =>
        have h' : readPlaceV2 bl l m true ⟨j, []⟩ = .ok (t, ov, l1, m1) := h
        refine ⟨?_, ?_, readNil_tag hL h'⟩
        · cases readNil_cases h' with
          | inl hI =>
            let ⟨_, _, _, hm, _, _⟩ := hI
            exact FreshStepV2.of_eq hF hm
          | inr hI =>
            let ⟨mp, hz, _, _, hD⟩ := hI
            let ⟨hN, hFr, hFF⟩ := deinit_inv (hD rfl)
            exact FreshStepV2.of_one ((hL j _ hz).2 mp rfl).2 hF hN hFr hFF
        · cases readNil_cases h' with
          | inl hI =>
            let ⟨_, _, _, _, _, hS⟩ := hI
            exact linv_set hL (slotInv_live t) (hS rfl)
          | inr hI =>
            let ⟨_, _, hl, _, _⟩ := hI
            rw [hl]
            exact hL
  | constant c =>
    let ⟨hl, hm⟩ := constKeep (opOkE_ok hOk) h
    subst hl
    subst hm
    exact ⟨FreshStepV2.refl hF, hL, fun _ _ => True.intro⟩

/-! ## Promotion and Arguments -/

theorem allocStack_eq (m : MemoryState) (lay : LayoutData) :
    allocateStack m lay =
      (allocMem m lay.size lay.alignLog2, ⟨m.nextAllocId, 0⟩) := rfl

theorem allocMem_step {n0 : Nat} {m : MemoryState} {size al : Nat}
    (hF : FreshV2 m) : FreshStepV2 n0 m (allocMem m size al) :=
  ⟨FramedV2.mono allocMem_framed (fun _ h => False.elim h), allocMem_fresh hF,
    Nat.le_succ _⟩

theorem promote_eff {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState}
    {j : LocalId} {t : MirTy} {mp : MemPlace} {l1 : List LocalSlot}
    {m1 : MemoryState} (hL : LInv tg W n0 bases l) (hF : FreshV2 m)
    (hn : n0 ≤ m.nextAllocId)
    (hj : ((tg j).isNone && !(Nat.beq j 0)) = true)
    (h : promoteLocalToMemory bl l m j = .ok (t, mp, l1, m1)) :
    FreshStepV2 n0 m m1 ∧ LInv tg W n0 bases l1 ∧ n0 ≤ mp.allocId := by
  revert h
  unfold promoteLocalToMemory
  cases Trusted.MirSemantics.getElem? bl j with
  | none =>
    cases Trusted.MirSemantics.getElem? l j <;> (intro h; cases h)
  | some bt =>
    cases hz : Trusted.MirSemantics.getElem? l j with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | partialTuple _ | movedEnumDiscr _ => intro h; cases h
      | indirect mp0 =>
        dsimp only
        cases isUnsizedTy bt with
        | true => intro h; cases h
        | false =>
          intro h
          cases h
          exact ⟨FreshStepV2.refl hF, hL, ((hL j _ hz).2 _ rfl).2⟩
      | immediate o =>
        dsimp only
        cases layoutOfTyV2 bt with
        | none => intro h; cases h
        | some lay =>
          dsimp only
          rw [allocStack_eq]
          dsimp only
          have hSI : SlotInv tg W n0 bases j (.indirect ⟨m.nextAllocId, 0⟩) :=
            ⟨fun _ h => (by cases h), fun _ h => by
              injection h with h
              subst h
              exact ⟨hj, hn⟩⟩
          cases o with
          | none =>
            dsimp only
            cases hS : Trusted.MirSemantics.setElem? l j
                (.indirect ⟨m.nextAllocId, 0⟩) with
            | none => intro h; cases h
            | some l' =>
              intro h
              cases h
              exact ⟨allocMem_step hF, linv_set hL hSI hS, hn⟩
          | some x =>
            dsimp only
            cases hSt : storeIndirectV2
                (allocMem m lay.size lay.alignLog2) bt ⟨m.nextAllocId, 0⟩ x
              with
            | error e => intro h; cases h
            | ok m2 =>
              dsimp only
              cases hS : Trusted.MirSemantics.setElem? l j
                  (.indirect ⟨m.nextAllocId, 0⟩) with
              | none => intro h; cases h
              | some l' =>
                intro h
                cases h
                let ⟨hN, hFr, hFF⟩ := store_inv hSt
                have hA := allocMem_step (n0 := n0) (size := lay.size)
                  (al := lay.alignLog2) hF
                refine ⟨FreshStepV2.trans hA
                  (FreshStepV2.of_one hn hA.2.1 hN hFr hFF),
                  linv_set hL hSI hS, hn⟩

theorem args_cons {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {o : Operand} {os : List Operand} {ta : List (MirTy × Val)}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalArgOperandsV2 bl l m (o :: os) = .ok (ta, l1, m1)) :
    ∃ t x ta' la ma, ta = (t, x) :: ta' ∧
      evalOperandToSlotV2 bl l m o = .ok (t, some x, la, ma) ∧
      evalArgOperandsV2 bl la ma os = .ok (ta', l1, m1) := by
  unfold evalArgOperandsV2 at h
  cases hE : evalOperandToSlotV2 bl l m o with
  | error e => rw [hE] at h; cases h
  | ok r =>
    rw [hE] at h
    cases r with
    | mk t r2 =>
      cases r2 with
      | mk ov r3 =>
        cases r3 with
        | mk la ma =>
          cases ov with
          | none => cases h
          | some x =>
            dsimp only at h
            cases hR : evalArgOperandsV2 bl la ma os with
            | error e => rw [hR] at h; cases h
            | ok q =>
              rw [hR] at h
              cases q with
              | mk ta' q2 =>
                cases q2 with
                | mk l' m' =>
                  cases h
                  exact ⟨t, x, ta', la, ma, rfl, rfl, hR⟩

theorem argsEff {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {bl : List MirTy} :
    ∀ {os : List Operand} {l : List LocalSlot} {m : MemoryState}
      {ta : List (MirTy × Val)} {l1 : List LocalSlot} {m1 : MemoryState},
      LInv tg W n0 bases l → FreshV2 m → os.all OpOkE = true →
      evalArgOperandsV2 bl l m os = .ok (ta, l1, m1) →
      FreshStepV2 n0 m m1 ∧ LInv tg W n0 bases l1
  | [], l, m, ta, l1, m1, hL, hF, _, h => by
    injection h with h
    injection h with _ h
    injection h with hl hm
    rw [← hl, ← hm]
    exact ⟨FreshStepV2.refl hF, hL⟩
  | o :: os, l, m, ta, l1, m1, hL, hF, hAll, h => by
    let ⟨_, _, _, _, _, _, hO, hR⟩ := args_cons h
    let ⟨hS1, hL1, _⟩ := opEff hL hF (Anneal.InitLemmas.bool_and_left hAll) hO
    let ⟨hS2, hL2⟩ := argsEff hL1 hS1.2.1
      (Anneal.InitLemmas.bool_and_right hAll) hR
    exact ⟨FreshStepV2.trans hS1 hS2, hL2⟩

/-! ## Rvalues -/

/-- Rvalues of the effect fragment. A borrow of an unprojected local
promotes it, so the local must be untagged. -/
@[expose] def RvOkE (tg : LocalId → TagV2) : Rvalue → Bool
  | .use o => OpOkE o
  | .binaryOp .offset _ _ => false
  | .binaryOp _ a b => OpOkE a && OpOkE b
  | .unaryOp _ o => OpOkE o
  | .cast .intToInt o _ => OpOkE o
  | .discriminant _ => true
  | .ref _ ⟨_, .deref :: _⟩ => true
  | .ref _ ⟨j, []⟩ => (tg j).isNone && !(Nat.beq j 0)
  | .aggregateAdtEnum _ _ fs => fs.all OpOkE
  | .aggregateTuple fs => fs.all OpOkE
  | _ => false

/-- The tag of an rvalue's value. -/
@[expose] def rvTag (tg : LocalId → TagV2) : Rvalue → TagV2
  | .use o => opTag tg o
  | .ref _ ⟨j, [.deref]⟩ => tg j
  | .ref _ ⟨_, []⟩ => .fresh
  | _ => .none

/-! ## Rvalue Effects -/

theorem fieldless_keep {l : List LocalSlot} {m : MemoryState}
    {ty ety : MirTy} {vi : Nat} {fs : List Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState}
    (h : evalFieldlessEnumAggregateV2 l m ty ety vi fs = .ok (v, l1, m1)) :
    l1 = l ∧ m1 = m := by
  revert h
  unfold evalFieldlessEnumAggregateV2
  cases ety with
  | enum e =>
    dsimp only
    cases (!fs.isEmpty || !MirTy.beq ty (.enum e) || !enumAdmitted e ||
        !Nat.blt vi e.discriminants.length) <;>
      (intro h; (cases h) <;> exact ⟨rfl, rfl⟩)
  | _ => intro h; cases h

theorem adtEnum_eff {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState}
    {ty ety : MirTy} {vi : Nat} {fs : List Operand} {v : Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hL : LInv tg W n0 bases l)
    (hF : FreshV2 m) (hOk : fs.all OpOkE = true)
    (h : evalRvalueV2 bl l m ty (.aggregateAdtEnum ety vi fs) =
      .ok (v, l1, m1)) :
    FreshStepV2 n0 m m1 ∧ LInv tg W n0 bases l1 := by
  revert h
  unfold evalRvalueV2
  dsimp only
  cases adtVariantsV2 ety with
  | none =>
    intro h
    let ⟨hl, hm⟩ := fieldless_keep h
    subst hl
    subst hm
    exact ⟨FreshStepV2.refl hF, hL⟩
  | some vs =>
    cases layoutOfTyV2 ety with
    | none =>
      intro h
      let ⟨hl, hm⟩ := fieldless_keep h
      subst hl
      subst hm
      exact ⟨FreshStepV2.refl hF, hL⟩
    | some lay =>
      dsimp only
      cases Trusted.MirSemantics.getElem? vs vi with
      | none => intro h; cases h
      | some st =>
        cases st with
        | struct_ sl ftys =>
          dsimp only
          cases MirTy.beq ty ety with
          | false => intro h; cases h
          | true =>
            cases hE : evalArgOperandsV2 bl l m fs with
            | error e => intro h; cases h
            | ok r =>
              cases r with
              | mk ta r2 =>
                cases r2 with
                | mk la ma =>
                  have hP := argsEff hL hF hOk hE
                  dsimp only
                  cases typedArgsMatchV2 ta ftys <;>
                    cases checkValV2List (argValues ta) ftys <;>
                    (intro h; (cases h) <;> exact hP)
        | _ => intro h; cases h

theorem rvEff {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState}
    {ty : MirTy} {rv : Rvalue} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState} {vtables : List VTableDesc}
    (hL : LInv tg W n0 bases l) (hF : FreshV2 m)
    (hn : n0 ≤ m.nextAllocId) (hOk : RvOkE tg rv = true)
    (h : evalRvalueV2 bl l m ty rv vtables = .ok (v, l1, m1)) :
    FreshStepV2 n0 m m1 ∧ LInv tg W n0 bases l1 ∧
      (∀ q, v = .ptr q → TagPred W n0 bases (rvTag tg rv) q) := by
  cases rv with
  | use o =>
    let ⟨_, hO⟩ := Anneal.WlpInvV2.evalRvalueV2_use_inv
      (h : evalRvalueV2 bl l m ty (.use o) [] = .ok (v, l1, m1))
    let ⟨hS, hL1, hT⟩ := opEff hL hF hOk hO
    exact ⟨hS, hL1, fun q hq => hT q (by rw [hq])⟩
  | binaryOp op a b =>
    rw [evalRvalueV2_binaryOp_vtables] at h
    cases op with
    | offset => cases hOk
    | _ =>
      let ⟨_, _, _, _, _, _, hA', hB'⟩ :=
        Anneal.WlpInvV2.evalRvalueV2_binaryOp_slot_inv (fun hc => by cases hc) h
      let ⟨hS1, hL1, _⟩ :=
        opEff hL hF (Anneal.InitLemmas.bool_and_left hOk) hA'
      let ⟨hS2, hL2, _⟩ :=
        opEff hL1 hS1.2.1 (Anneal.InitLemmas.bool_and_right hOk) hB'
      exact ⟨FreshStepV2.trans hS1 hS2, hL2, fun _ _ => True.intro⟩
  | unaryOp op o =>
    cases op with
    | ptrMetadata =>
      let ⟨_, _, hE⟩ := ptrMeta_keep h
      let ⟨hS, hL1, _⟩ := opEff hL hF hOk hE
      exact ⟨hS, hL1, fun _ _ => True.intro⟩
    | _ =>
      rw [evalRvalueV2_unaryOp_vtables _ _ _ _ _ _ _ (fun hc => by cases hc)] at h
      let ⟨_, _, hA'⟩ := evalRvalueV2_unaryOp_inv (fun hc => by cases hc) h
      let ⟨hS, hL1, _⟩ := opEff hL hF hOk hA'
      exact ⟨hS, hL1, fun _ _ => True.intro⟩
  | cast ck o cty =>
    cases ck with
    | intToInt =>
      let ⟨_, _, hE⟩ := evalRvalueV2_cast_inv (Or.inl rfl)
        (h : evalRvalueV2 bl l m ty (.cast .intToInt o cty) [] = .ok (v, l1, m1))
      let ⟨hS, hL1, _⟩ := opEff hL hF hOk hE
      exact ⟨hS, hL1, fun _ _ => True.intro⟩
    | _ => cases hOk
  | discriminant pl =>
    let ⟨hl, hm⟩ := evalRvalueV2_discriminant_frame
      (h : evalRvalueV2 bl l m ty (.discriminant pl) [] = .ok (v, l1, m1))
    subst hl
    subst hm
    exact ⟨FreshStepV2.refl hF, hL, fun _ _ => True.intro⟩
  | ref rm pl =>
    cases pl with
    | mk j ps =>
      cases ps with
      | nil =>
        let ⟨_, mp, hP, hv⟩ := Anneal.WlpInvV2.evalRvalueV2_ref_local
          (h : evalRvalueV2 bl l m ty (.ref rm ⟨j, []⟩) [] = .ok (v, l1, m1))
        let ⟨hS, hL1, hA⟩ := promote_eff hL hF hn hOk hP
        refine ⟨hS, hL1, ?_⟩
        intro q hq
        rw [hv] at hq
        injection hq with hq
        subst hq
        intro b hb
        injection hb with hb
        subst hb
        exact hA
      | cons p rest =>
        cases p with
        | deref =>
          let ⟨hl, hm⟩ := evalRvalueV2_ref_deref_keep h
          subst hl
          subst hm
          refine ⟨FreshStepV2.refl hF, hL, ?_⟩
          cases rest with
          | cons _ _ => exact fun _ _ => True.intro
          | nil =>
            intro q hq
            cases (evalRvalueV2_ref_deref1 h).2.2 with
            | inl hI =>
              let ⟨x, hz, hx⟩ := hI
              subst hx
              subst hq
              exact (hL j _ hz).1 q rfl
            | inr hI =>
              let ⟨mp, hz⟩ := hI
              have hN :=
                Anneal.InitLemmas.bool_and_left ((hL j _ hz).2 mp rfl).1
              change TagPred W n0 bases (tg j) q
              revert hN
              cases tg j with
              | none => intro _; exact True.intro
              | _ => intro hN; cases hN
        | _ => cases hOk
  | aggregateAdtEnum ety vi fs =>
    let ⟨hS, hL1⟩ := adtEnum_eff hL hF hOk
      (h : evalRvalueV2 bl l m ty (.aggregateAdtEnum ety vi fs) [] = .ok (v, l1, m1))
    exact ⟨hS, hL1, fun _ _ => True.intro⟩
  | aggregateTuple fs =>
    cases evalRvalueV2_aggregateTuple_inv
      (h : evalRvalueV2 bl l m ty (.aggregateTuple fs) [] = .ok (v, l1, m1)) with
    | inl e =>
      let ⟨hl, hm⟩ := e
      subst hl
      subst hm
      exact ⟨FreshStepV2.refl hF, hL, fun _ _ => True.intro⟩
    | inr hI =>
      let ⟨_, hE⟩ := hI
      let ⟨hS, hL1⟩ := argsEff hL hF hOk hE
      exact ⟨hS, hL1, fun _ _ => True.intro⟩
  | _ => cases hOk
/-! ## Statements -/

@[expose] def TagV2.isBuf : TagV2 → Bool
  | .buf => true
  | _ => false

/-- Statements of the effect fragment. An assignment's value must respect
its destination's tag; the only write through a pointer is `*_k = move _j`
for a tagged `_k` whose tag `cfg` admits for stores. -/
@[expose] def StmtOkE (tg : LocalId → TagV2) (cfg : OpCfgV2) :
    StatementKind → Bool
  | .nop => true
  | .storageLive _ => true
  | .storageDead _ => true
  | .assign ⟨k, []⟩ rv => RvOkE tg rv && TagV2.le (rvTag tg rv) (tg k)
  | .assign ⟨k, [.deref]⟩ (.use (.move ⟨_, []⟩)) =>
    !(tg k).isNone && cfg.st (tg k)
  | .placeMention _ => true
  | _ => false

/-- One step of the active frame alone, keeping the tag invariant and the
memory invariant. -/
@[expose] def EffLocalV2 (tg : LocalId → TagV2) (W : PtrVal → Prop)
    (R : MemoryState → Prop) (n0 : Nat) (bases : Nat → PtrVal)
    (f : FrameState) (cm : CallerMemory) :
    StepResult State TerminalOut → Prop
  | .step s' => s'.callerMem = cm ∧ ∃ f', s'.frames = [f'] ∧ SameFrV2 f f' ∧
      LInv tg W n0 bases f'.locals ∧ R s'.mem
  | .done out => ∃ c, out = .aborted c
  | .fault _ => True

theorem dealloc_eff {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {l : List LocalSlot} {k : LocalId} {old : LocalSlot}
    {m m1 : MemoryState} (hL : LInv tg W n0 bases l)
    (hz : Trusted.MirSemantics.getElem? l k = some old) (hF : FreshV2 m)
    (hD : deallocateLocal m old = .ok m1) : FreshStepV2 n0 m m1 := by
  cases old with
  | indirect mp =>
    let ⟨hN, hFr, hFF⟩ :=
      deallocateStack_inv (Anneal.WlpInvV2.deallocateLocal_ok_indirect hD)
    exact FreshStepV2.of_one ((hL k _ hz).2 mp rfl).2 hF hN hFr hFF
  | _ =>
    exact FreshStepV2.of_eq hF
      (Anneal.WlpInvV2.deallocateLocal_ok_of_not_indirect
        (fun _ h => by cases h) hD)

theorem writeLocalE {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {ty : MirTy} {v : Val} {l2 : List LocalSlot} {m2 : MemoryState}
    (hL : LInv tg W n0 bases l) (hF : FreshV2 m)
    (hv : ∀ q, v = .ptr q → TagPred W n0 bases (tg k) q)
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    FreshStepV2 n0 m m2 ∧ LInv tg W n0 bases l2 := by
  cases hk : Trusted.MirSemantics.getElem? l k with
  | none =>
    revert h
    unfold writePlaceDestV2
    dsimp only
    rw [hk]
    cases checkValV2 v ty <;> (intro h; cases h)
  | some slot =>
    cases slot with
    | dead =>
      revert h
      unfold writePlaceDestV2
      dsimp only
      rw [hk]
      cases checkValV2 v ty <;> (intro h; cases h)
    | indirect mp =>
      let ⟨hl, hS⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_indirect hk h
      subst hl
      let ⟨hN, hFr, hFF⟩ := store_inv hS
      exact ⟨FreshStepV2.of_one ((hL k _ hk).2 mp rfl).2 hF hN hFr hFF, hL⟩
    | immediate o =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_imm hk h
      exact ⟨FreshStepV2.of_eq hF a, linv_set hL (slotInv_imm hv) b⟩
    | partialTuple fs =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_partial hk h
      exact ⟨FreshStepV2.of_eq hF a, linv_set hL (slotInv_imm hv) b⟩
    | movedEnumDiscr vi =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_moved hk h
      exact ⟨FreshStepV2.of_eq hF a, linv_set hL (slotInv_imm hv) b⟩

theorem derefStmtE {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {cfg : OpCfgV2} {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {k j : LocalId}
    (hE : EnvOkV2 R W n0 bases cfg)
    (hL : LInv tg W n0 bases f.locals) (hM : R m)
    (hOk : (!(tg k).isNone && cfg.st (tg k)) = true) :
    EffLocalV2 tg W R n0 bases f cm (evalStatementV2 body f m cm
      (.assign ⟨k, [.deref]⟩ (.use (.move ⟨j, []⟩)))) := by
  have hNn := Anneal.InitLemmas.bool_and_left hOk
  have hSt := Anneal.InitLemmas.bool_and_right hOk
  have hNk : ∀ mp, Trusted.MirSemantics.getElem? f.locals k ≠
      some (.indirect mp) := by
    intro mp hz
    have hN := Anneal.InitLemmas.bool_and_left ((hL k _ hz).2 mp rfl).1
    rw [hN] at hNn
    cases hNn
  let ⟨hFm, hnm⟩ := hE.fresh m hM
  unfold evalStatementV2
  dsimp only
  cases placeStaticTyV2 body.locals ⟨k, [.deref]⟩ with
  | none => exact True.intro
  | some ty =>
    dsimp only
    cases hD : resolvePlaceDestV2 body.locals f.locals m ⟨k, [.deref]⟩ ty with
    | error e => exact True.intro
    | ok dest =>
      let ⟨pt, lay, pv, hdest, hz⟩ := resolveDeref hNk hD
      subst hdest
      have hT := (hL k _ hz).1 pv rfl
      dsimp only
      cases hR : evalRvalueV2 body.locals f.locals m ty
          (.use (.move ⟨j, []⟩)) body.vtables with
      | error e => exact True.intro
      | ok r =>
        cases r with
        | mk v r2 =>
          cases r2 with
          | mk l1 m1 =>
            let ⟨hS, hL1, _⟩ := rvEff hL hFm hnm rfl hR
            have hM1 := hE.step _ _ hM hS
            dsimp only
            cases hW : writePlaceDestV2 l1 m1 (.deref pt lay pv) ty v with
            | error e => exact True.intro
            | ok r3 =>
              cases r3 with
              | mk l2 m2 =>
                let ⟨hl, hm⟩ := derefWrite_inv hW
                subst hl
                have hM2 : R m2 := by
                  cases hm with
                  | inl e => rw [e]; exact hM1
                  | inr hs =>
                    let ⟨aid, hAid, hSt'⟩ := hs
                    let ⟨hN, hFr, hFF⟩ := store_inv hSt'
                    exact hE.store _ _ _ _ _ hSt hT hM1 hAid hN hFr
                      (hFF (hE.fresh _ hM1).1)
                dsimp only
                cases checkAssignCopyHazardV2 body.locals f.locals m
                    (.deref pt lay pv) ty (.use (.move ⟨j, []⟩)) with
                | error _ => exact True.intro
                | ok _ =>
                  exact ⟨rfl, _, rfl, SameFrV2.refl f, hL1, hM2⟩

theorem stmtE {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {cfg : OpCfgV2} {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {stmt : StatementKind}
    (hE : EnvOkV2 R W n0 bases cfg)
    (hL : LInv tg W n0 bases f.locals) (hM : R m)
    (hOk : StmtOkE tg cfg stmt = true) :
    EffLocalV2 tg W R n0 bases f cm (evalStatementV2 body f m cm stmt) := by
  let ⟨hFm, hnm⟩ := hE.fresh m hM
  cases stmt with
  | nop => exact ⟨rfl, _, rfl, SameFrV2.refl f, hL, hM⟩
  | storageLive k =>
    unfold evalStatementV2
    dsimp only
    cases Trusted.MirSemantics.getElem? body.locals k with
    | none =>
      cases Trusted.MirSemantics.getElem? f.locals k <;> exact True.intro
    | some ty =>
      cases hO : Trusted.MirSemantics.getElem? f.locals k with
      | none => exact True.intro
      | some old =>
        dsimp only
        cases hSet : Trusted.MirSemantics.setElem? f.locals k
            (liveUninitSlot ty) with
        | none => exact True.intro
        | some l1 =>
          dsimp only
          cases hD : deallocateLocal m old with
          | error e => exact True.intro
          | ok m1 =>
            exact ⟨rfl, _, rfl, SameFrV2.refl f,
              linv_set hL (slotInv_live ty) hSet,
              hE.step _ _ hM (dealloc_eff hL hO hFm hD)⟩
  | storageDead k =>
    unfold evalStatementV2
    dsimp only
    cases Nat.beq k 0 with
    | true => exact True.intro
    | false =>
      cases hO : Trusted.MirSemantics.getElem? f.locals k with
      | none => exact True.intro
      | some old =>
        dsimp only
        cases hSet : Trusted.MirSemantics.setElem? f.locals k .dead with
        | none => exact True.intro
        | some l1 =>
          dsimp only
          cases hD : deallocateLocal m old with
          | error e => exact True.intro
          | ok m1 =>
            exact ⟨rfl, _, rfl, SameFrV2.refl f,
              linv_set hL slotInv_dead hSet,
              hE.step _ _ hM (dealloc_eff hL hO hFm hD)⟩
  | assign dst rv =>
    cases dst with
    | mk k projs =>
      cases projs with
      | nil =>
        have hRv := Anneal.InitLemmas.bool_and_left hOk
        have hTg := Anneal.InitLemmas.bool_and_right hOk
        unfold evalStatementV2
        dsimp only
        cases placeStaticTyV2 body.locals ⟨k, []⟩ with
        | none => exact True.intro
        | some ty =>
          dsimp only
          rw [show resolvePlaceDestV2 body.locals f.locals m ⟨k, []⟩ ty =
            .ok (.local k) from rfl]
          dsimp only
          cases hR : evalRvalueV2 body.locals f.locals m ty rv body.vtables with
          | error e => exact True.intro
          | ok r =>
            cases r with
            | mk v r2 =>
              cases r2 with
              | mk l1 m1 =>
                let ⟨hS, hL1, hT⟩ := rvEff hL hFm hnm hRv hR
                have hM1 := hE.step _ _ hM hS
                dsimp only
                cases hW : writePlaceDestV2 l1 m1 (.local k) ty v with
                | error e => exact True.intro
                | ok r3 =>
                  cases r3 with
                  | mk l2 m2 =>
                    dsimp only
                    cases checkAssignCopyHazardV2 body.locals f.locals m
                        (.local k) ty rv with
                    | error _ => exact True.intro
                    | ok _ =>
                      let ⟨hS2, hL2⟩ := writeLocalE hL1 (hE.fresh _ hM1).1
                        (fun q hq => tag_le hTg (hT q hq)) hW
                      exact ⟨rfl, _, rfl, SameFrV2.refl f, hL2,
                        hE.step _ _ hM1 hS2⟩
      | cons p ps =>
        cases p with
        | deref =>
          cases ps with
          | cons _ _ => cases hOk
          | nil =>
            cases rv with
            | use o =>
              cases o with
              | move pl =>
                cases pl with
                | mk j pj =>
                  cases pj with
                  | cons _ _ => cases hOk
                  | nil => exact derefStmtE hE hL hM hOk
              | _ => cases hOk
            | _ => cases hOk
        | _ => cases hOk
  | placeMention pl =>
    unfold evalStatementV2
    dsimp only
    cases readPlaceV2 body.locals f.locals m false pl with
    | error e => exact True.intro
    | ok r =>
      cases r with
      | mk t r2 =>
        dsimp only
        cases placeMentionZstDerefV2 pl t with
        | true => exact True.intro
        | false => exact ⟨rfl, _, rfl, SameFrV2.refl f, hL, hM⟩
  | _ => cases hOk

/-! ## Core Calls -/

/-- `ptrAdvanceElem` keeps the allocation. -/
theorem ptrAdvanceElem_allocId {m : MemoryState} {sz n : Nat} {p q : PtrVal}
    (h : ptrAdvanceElem m sz p n = .ok q) : q.allocId = p.allocId := by
  revert h
  unfold ptrAdvanceElem
  cases Nat.beq sz 0 with
  | true => intro h; cases h; rfl
  | false =>
    intro h
    have h := Anneal.WlpInvV2.ite_err_ok (Anneal.WlpInvV2.iteF_ok h)
    revert h
    cases hA : p.allocId with
    | none =>
      dsimp only
      cases Nat.beq (n * sz) 0 with
      | true => intro h; cases h; exact hA
      | false => intro h; cases h
    | some aid =>
      dsimp only
      cases findAllocation aid m.allocations with
      | none => intro h; cases h
      | some a =>
        dsimp only
        intro h
        have h := Anneal.WlpInvV2.ite_err_ok h
        cases h
        rfl

/-- `execCheckedArith` leaves memory unchanged. -/
theorem execCheckedArith_mem {op : BinOp} {w : IntWidth} {s : Bool}
    {l r : ScalarVal} {m m' : MemoryState} {v : Val}
    (h : execCheckedArith op w s l r m = .ok (v, m')) : m' = m := by
  revert h
  unfold execCheckedArith
  cases op with
  | add =>
    dsimp only
    cases truncateScalarWithHostOverflow w s
        (decodeScalar l + decodeScalar r) with
    | error e => intro h; cases h
    | ok res =>
      cases res with
      | mk sv ovf =>
        cases ovf with
        | true => intro h; cases h; rfl
        | false => intro h; cases h; rfl
  | sub =>
    dsimp only
    cases truncateScalarWithHostOverflow w s
        (decodeScalar l - decodeScalar r) with
    | error e => intro h; cases h
    | ok res =>
      cases res with
      | mk sv ovf =>
        cases ovf with
        | true => intro h; cases h; rfl
        | false => intro h; cases h; rfl
  | mul =>
    dsimp only
    cases truncateScalarWithHostOverflow w s
        (decodeScalar l * decodeScalar r) with
    | error e => intro h; cases h
    | ok res =>
      cases res with
      | mk sv ovf =>
        cases ovf with
        | true => intro h; cases h; rfl
        | false => intro h; cases h; rfl
  | _ => intro h; cases h

theorem checkedAdd_mem {m m' : MemoryState} {w : IntWidth} {s : Bool}
    {ta : List (MirTy × Val)} {ty : MirTy} {v : Val}
    (h : execCoreCallOpWithMemOutcome m (.numCheckedAdd w s) ta ty = .ok v m') :
    m' = m := by
  revert h
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible execCoreCallWithMemOutcome
    execCoreContractOpOutcome
  dsimp only
  intro h
  have h := Anneal.WlpInvV2.ofExcept_ok h
  revert h
  unfold execCoreContractOpInfallible
  cases ta with
  | nil => intro h; cases h
  | cons a rest =>
    cases a with
    | mk t1 x1 =>
      cases t1 with
      | int lw ls =>
        cases x1 with
        | scalar lSv =>
          cases rest with
          | nil => intro h; cases h
          | cons b rest2 =>
            cases b with
            | mk t2 x2 =>
              cases t2 with
              | int rw rs =>
                cases x2 with
                | scalar rSv =>
                  cases rest2 with
                  | nil =>
                    dsimp only
                    intro h
                    exact execCheckedArith_mem (Anneal.WlpInvV2.ite_err_ok h)
                  | cons _ _ => intro h; cases h
                | _ => intro h; cases h
              | _ => intro h; cases h
        | _ => intro h; cases h
      | _ => intro h; cases h

/-- `Vec::index_mut` returns a pointer into the buffer of the `Vec`, memory
unchanged. -/
theorem vecIndexMut_any {m m' : MemoryState} {ta : List (MirTy × Val)}
    {ty : MirTy} {v : Val}
    (h : execCoreCallOpWithMemOutcome m .vecIndexMut ta ty = .ok v m') :
    m' = m ∧ ∃ t1 sp rest elem q vm, ta = (t1, .ptr sp) :: rest ∧
      readVecFromRef m true elem sp = .ok vm ∧ v = .ptr q ∧
      q.allocId = vm.ptr.allocId :=
  let ⟨elem, sp, _, hta, _, hV⟩ := Anneal.PushElemV2.vecIndexMut_eval h
  let ⟨hm, vm, _, q, hR, _, _, hP, hv⟩ :=
    Anneal.PushElemV2.evalVecIndex_mut_parts hV
  ⟨hm, _, sp, _, elem, q, vm, hta, hR, hv, ptrAdvanceElem_allocId hP⟩

/-! ## Frame-Local Terminators -/

/-- Core operations that leave memory unchanged and return no pointer the
fragment tracks. -/
@[expose] def PlainOpE : CoreCallOp → Bool
  | .vecIndex => true
  | .vecLen => true
  | .vecDeref => true
  | .numCheckedAdd _ _ => true
  | _ => false

theorem plainOp_mem {m m' : MemoryState} {op : CoreCallOp}
    {ta : List (MirTy × Val)} {ty : MirTy} {v : Val}
    (hOp : PlainOpE op = true)
    (h : execCoreCallOpWithMemOutcome m op ta ty = .ok v m') : m' = m := by
  cases op with
  | vecIndex => exact (Anneal.WlpInvV2.execCoreCallOpWithMem_vecIndex h).1
  | vecLen => exact (Anneal.WlpInvV2.execCoreCallOpWithMem_vecLen h).1
  | vecDeref => exact (Anneal.WlpInvV2.execCoreCallOpWithMem_vecDeref h).1
  | numCheckedAdd w s => exact checkedAdd_mem h
  | _ => cases hOp

/-- The static type of local `k` in `bl` is one `cfg` admits as the
destination of `Vec::index_mut`. -/
@[expose] noncomputable def TyOkE (cfg : OpCfgV2) (bl : List MirTy)
    (k : LocalId) : Bool :=
  match Trusted.MirSemantics.getElem? bl k with
  | some ty => cfg.ixTy ty
  | none => false

/-- Frame-local terminators of the effect fragment. `Vec::index_mut` and
`Vec::push` need a first operand whose tag `cfg` admits. -/
@[expose] noncomputable def TermOkE (tg : LocalId → TagV2) (cfg : OpCfgV2)
    (bl : List MirTy) : TerminatorKind → Bool
  | .goto _ => true
  | .switchInt o _ => OpOkE o
  | .assert o _ _ _ _ => OpOkE o
  | .unreachable => true
  | .coreCall .vecIndexMut [o1, o2] ⟨k, []⟩ (some _) _ =>
    OpOkE o1 && OpOkE o2 && cfg.ix (opTag tg o1) && (tg k).isBuf &&
      TyOkE cfg bl k
  | .coreCall .vecPush [o1, o2] ⟨k, []⟩ (some _) _ =>
    OpOkE o1 && OpOkE o2 && cfg.pu (opTag tg o1) && (tg k).isNone
  | .coreCall op args ⟨k, []⟩ (some _) _ =>
    PlainOpE op && args.all OpOkE && (tg k).isNone
  | .coreCall .panicAbort _ _ none _ => true
  | _ => false

theorem jump_eff {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {f f' : FrameState}
    {cm : CallerMemory} {m' : MemoryState} {t : BasicBlockId}
    (hs : SameFrV2 f f') (hL : LInv tg W n0 bases f'.locals)
    (hM : R m') :
    EffLocalV2 tg W R n0 bases f cm (jumpToBlock f' m' cm t) :=
  ⟨rfl, _, rfl, hs, hL, hM⟩

theorem targ_eff {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {f : FrameState} {cm : CallerMemory}
    {e : Except FaultKind BasicBlockId}
    {K : BasicBlockId → StepResult State TerminalOut}
    (hK : ∀ t, EffLocalV2 tg W R n0 bases f cm (K t)) :
    EffLocalV2 tg W R n0 bases f cm (match e with
      | .error k => .fault k
      | .ok t => K t) := by
  cases e with
  | error k => exact True.intro
  | ok t => exact hK t

theorem prim_eff {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {cfg : OpCfgV2} {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {o : Operand} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState} (hE : EnvOkV2 R W n0 bases cfg)
    (hL : LInv tg W n0 bases l)
    (hM : R m) (hOk : OpOkE o = true)
    (h : evalPrimitiveOperandV2 bl l m o = .ok (v, l1, m1)) :
    LInv tg W n0 bases l1 ∧ R m1 := by
  let ⟨_, hO⟩ := Anneal.WlpInvV2.evalPrimitiveOperandV2_inv h
  let ⟨hS, hL1, _⟩ := opEff hL (hE.fresh m hM).1 hOk hO
  exact ⟨hL1, hE.step _ _ hM hS⟩

theorem tagPred_none {W : PtrVal → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {t : TagV2} {q : PtrVal} (h : t.isNone = true) :
    TagPred W n0 bases t q := by
  cases t with
  | none => exact True.intro
  | _ => cases h

theorem tagPred_buf {W : PtrVal → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {t : TagV2} {q : PtrVal} (h : t.isBuf = true)
    (hq : W q) : TagPred W n0 bases t q := by
  cases t with
  | buf => exact hq
  | _ => cases h

theorem plainCore_term {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {cfg : OpCfgV2} {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {ps : PanicStrategy}
    {u : UnwindAction} {hp : Bool} {op : CoreCallOp}
    {args : List Operand} {k : LocalId} {t : BasicBlockId}
    (hE : EnvOkV2 R W n0 bases cfg)
    (hL : LInv tg W n0 bases f.locals) (hM : R m) (hPs : ps = .abort)
    (hOk : (PlainOpE op && args.all OpOkE && (tg k).isNone) = true) :
    EffLocalV2 tg W R n0 bases f cm
      (if !(⟨k, []⟩ : Place).projection.isEmpty ||
          !coreCallOperandsAdmittedV2 f.locals op args ⟨k, []⟩ then .fault .unsupported
      else
        match Trusted.MirSemantics.getElem? body.locals k with
        | none => .fault .unsupported
        | some dstTy =>
          match evalArgOperandsV2 body.locals f.locals m args with
          | .error e => .fault e
          | .ok (typedArgs, locals1, mem1) =>
            match Trusted.MirSemantics.getElem? locals1 k with
            | none => .fault .unsupported
            | some .dead => .fault .undefined
            | some _ =>
              match execCoreCallOpWithMemOutcome mem1 op typedArgs dstTy with
              | .fault e => .fault e
              | .panicked =>
                evalSingleFrameUnwindPanicV2 body { f with locals := locals1 }
                  mem1 cm ps u hp
              | .ok resVal mem2 =>
                match writePlaceV2 body.locals locals1 mem2 ⟨k, []⟩ dstTy
                    resVal with
                | .error e => .fault e
                | .ok (locals2, mem3) =>
                  jumpToBlock { f with locals := locals2 } mem3 cm t) := by
  have hPl := Anneal.InitLemmas.bool_and_left
    (Anneal.InitLemmas.bool_and_left hOk)
  have hAll := Anneal.InitLemmas.bool_and_right
    (Anneal.InitLemmas.bool_and_left hOk)
  have hK := Anneal.InitLemmas.bool_and_right hOk
  cases coreCallOperandsAdmittedV2 f.locals op args ⟨k, []⟩ with
  | false => exact True.intro
  | true =>
    cases Trusted.MirSemantics.getElem? body.locals k with
    | none => exact True.intro
    | some ty =>
      dsimp only
      cases hA : evalArgOperandsV2 body.locals f.locals m args with
      | error e => exact True.intro
      | ok r =>
        cases r with
        | mk ta r2 =>
          cases r2 with
          | mk la ma =>
            let ⟨hS, hL1⟩ := argsEff hL (hE.fresh m hM).1 hAll hA
            have hM1 := hE.step _ _ hM hS
            dsimp only
            cases Trusted.MirSemantics.getElem? la k with
            | none => exact True.intro
            | some slot =>
              cases slot with
              | dead => exact True.intro
              | _ =>
                dsimp only
                cases hC : execCoreCallOpWithMemOutcome ma op ta ty with
                | fault e => exact True.intro
                | panicked =>
                  cases evalSingleFrameUnwindPanicV2_abort_cases body
                      { f with locals := la } ma cm u hp with
                  | inl hAb => rw [hPs, hAb]; exact ⟨_, rfl⟩
                  | inr hF =>
                    let ⟨fk, hfk⟩ := hF
                    rw [hPs, hfk]
                    exact True.intro
                | ok v mb =>
                  have hmb := plainOp_mem hPl hC
                  subst hmb
                  dsimp only
                  cases hW : writePlaceV2 body.locals la mb ⟨k, []⟩ ty v with
                  | error e => exact True.intro
                  | ok r4 =>
                    cases r4 with
                    | mk lc mc =>
                      let ⟨hS2, hL2⟩ := writeLocalE hL1 (hE.fresh _ hM1).1
                        (fun _ _ => tagPred_none hK) hW
                      exact jump_eff (SameFrV2.refl f) hL2 (hE.step _ _ hM1 hS2)

/-- The first evaluated argument of `o1 :: os` carries `o1`'s tag. -/
theorem argHead_tag {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {bl : List MirTy} {l : List LocalSlot}
    {m : MemoryState} {o1 : Operand} {os : List Operand}
    {ta : List (MirTy × Val)} {l1 : List LocalSlot} {m1 : MemoryState}
    (hL : LInv tg W n0 bases l) (hF : FreshV2 m) (hO1 : OpOkE o1 = true)
    (h : evalArgOperandsV2 bl l m (o1 :: os) = .ok (ta, l1, m1)) :
    ∀ t1 sp rest, ta = (t1, .ptr sp) :: rest →
      TagPred W n0 bases (opTag tg o1) sp := by
  intro t1' sp rest hta'
  let ⟨t1, x1, ta', _, _, hta, hO, _⟩ := args_cons h
  let ⟨_, _, hT⟩ := opEff hL hF hO1 hO
  rw [hta] at hta'
  injection hta' with hx _
  injection hx with _ hx
  subst hx
  exact hT sp rfl

theorem vecIndexMut_core {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {cfg : OpCfgV2} {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {ps : PanicStrategy}
    {u : UnwindAction} {hp : Bool} {o1 o2 : Operand}
    {k : LocalId} {t : BasicBlockId}
    (hE : EnvOkV2 R W n0 bases cfg)
    (hL : LInv tg W n0 bases f.locals) (hM : R m) (hPs : ps = .abort)
    (hOk : (OpOkE o1 && OpOkE o2 && cfg.ix (opTag tg o1) && (tg k).isBuf &&
      TyOkE cfg body.locals k) = true) :
    EffLocalV2 tg W R n0 bases f cm
      (if !(⟨k, []⟩ : Place).projection.isEmpty ||
          !coreCallOperandsAdmittedV2 f.locals .vecIndexMut [o1, o2] ⟨k, []⟩ then .fault .unsupported
      else
        match Trusted.MirSemantics.getElem? body.locals k with
        | none => .fault .unsupported
        | some dstTy =>
          match evalArgOperandsV2 body.locals f.locals m [o1, o2] with
          | .error e => .fault e
          | .ok (typedArgs, locals1, mem1) =>
            match Trusted.MirSemantics.getElem? locals1 k with
            | none => .fault .unsupported
            | some .dead => .fault .undefined
            | some _ =>
              match execCoreCallOpWithMemOutcome mem1 .vecIndexMut typedArgs
                  dstTy with
              | .fault e => .fault e
              | .panicked =>
                evalSingleFrameUnwindPanicV2 body { f with locals := locals1 }
                  mem1 cm ps u hp
              | .ok resVal mem2 =>
                match writePlaceV2 body.locals locals1 mem2 ⟨k, []⟩ dstTy
                    resVal with
                | .error e => .fault e
                | .ok (locals2, mem3) =>
                  jumpToBlock { f with locals := locals2 } mem3 cm t) := by
  have h4 := Anneal.InitLemmas.bool_and_left hOk
  have hTyk := Anneal.InitLemmas.bool_and_right hOk
  have h3 := Anneal.InitLemmas.bool_and_left h4
  have hBufk := Anneal.InitLemmas.bool_and_right h4
  have h2 := Anneal.InitLemmas.bool_and_left h3
  have hIx := Anneal.InitLemmas.bool_and_right h3
  have hO1 := Anneal.InitLemmas.bool_and_left h2
  have hO2 := Anneal.InitLemmas.bool_and_right h2
  have hAll : [o1, o2].all OpOkE = true := by
    change (OpOkE o1 && (OpOkE o2 && true)) = true
    rw [hO1, hO2]
    rfl
  cases coreCallOperandsAdmittedV2 f.locals .vecIndexMut [o1, o2] ⟨k, []⟩ with
  | false => exact True.intro
  | true =>
    cases hk : Trusted.MirSemantics.getElem? body.locals k with
    | none => exact True.intro
    | some ty =>
      have hTy : cfg.ixTy ty = true := by
        revert hTyk
        unfold TyOkE
        rw [hk]
        exact id
      dsimp only
      cases hA : evalArgOperandsV2 body.locals f.locals m [o1, o2] with
      | error e => exact True.intro
      | ok r =>
        cases r with
        | mk ta r2 =>
          cases r2 with
          | mk la ma =>
            let ⟨hS, hL1⟩ := argsEff hL (hE.fresh m hM).1 hAll hA
            have hM1 := hE.step _ _ hM hS
            have hTa := argHead_tag hL (hE.fresh m hM).1 hO1 hA
            dsimp only
            cases Trusted.MirSemantics.getElem? la k with
            | none => exact True.intro
            | some slot =>
              cases slot with
              | dead => exact True.intro
              | _ =>
                dsimp only
                cases hC : execCoreCallOpWithMemOutcome ma .vecIndexMut ta ty
                  with
                | fault e => exact True.intro
                | panicked =>
                  cases evalSingleFrameUnwindPanicV2_abort_cases body
                      { f with locals := la } ma cm u hp with
                  | inl hAb => rw [hPs, hAb]; exact ⟨_, rfl⟩
                  | inr hF =>
                    let ⟨fk, hfk⟩ := hF
                    rw [hPs, hfk]
                    exact True.intro
                | ok v mb =>
                  have hmb := (vecIndexMut_any hC).1
                  subst hmb
                  have hW := hE.idx _ _ _ _ _ _ hIx hTy hM1 hTa hC
                  dsimp only
                  cases hWr : writePlaceV2 body.locals la mb ⟨k, []⟩ ty v with
                  | error e => exact True.intro
                  | ok r4 =>
                    cases r4 with
                    | mk lc mc =>
                      have hvT : ∀ q', v = .ptr q' →
                          TagPred W n0 bases (tg k) q' :=
                        fun q' hq' => tagPred_buf hBufk (hW q' hq')
                      let ⟨hS2, hL2⟩ := writeLocalE hL1 (hE.fresh _ hM1).1 hvT hWr
                      exact jump_eff (SameFrV2.refl f) hL2 (hE.step _ _ hM1 hS2)

theorem vecPush_core {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {cfg : OpCfgV2} {body : Body} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {ps : PanicStrategy}
    {u : UnwindAction} {hp : Bool} {o1 o2 : Operand}
    {k : LocalId} {t : BasicBlockId}
    (hE : EnvOkV2 R W n0 bases cfg)
    (hL : LInv tg W n0 bases f.locals) (hM : R m) (hPs : ps = .abort)
    (hOk : (OpOkE o1 && OpOkE o2 && cfg.pu (opTag tg o1) && (tg k).isNone) =
      true) :
    EffLocalV2 tg W R n0 bases f cm
      (if !(⟨k, []⟩ : Place).projection.isEmpty ||
          !coreCallOperandsAdmittedV2 f.locals .vecPush [o1, o2] ⟨k, []⟩ then .fault .unsupported
      else
        match Trusted.MirSemantics.getElem? body.locals k with
        | none => .fault .unsupported
        | some dstTy =>
          match evalArgOperandsV2 body.locals f.locals m [o1, o2] with
          | .error e => .fault e
          | .ok (typedArgs, locals1, mem1) =>
            match Trusted.MirSemantics.getElem? locals1 k with
            | none => .fault .unsupported
            | some .dead => .fault .undefined
            | some _ =>
              match execCoreCallOpWithMemOutcome mem1 .vecPush typedArgs
                  dstTy with
              | .fault e => .fault e
              | .panicked =>
                evalSingleFrameUnwindPanicV2 body { f with locals := locals1 }
                  mem1 cm ps u hp
              | .ok resVal mem2 =>
                match writePlaceV2 body.locals locals1 mem2 ⟨k, []⟩ dstTy
                    resVal with
                | .error e => .fault e
                | .ok (locals2, mem3) =>
                  jumpToBlock { f with locals := locals2 } mem3 cm t) := by
  have h3 := Anneal.InitLemmas.bool_and_left hOk
  have hK := Anneal.InitLemmas.bool_and_right hOk
  have h2 := Anneal.InitLemmas.bool_and_left h3
  have hPu := Anneal.InitLemmas.bool_and_right h3
  have hO1 := Anneal.InitLemmas.bool_and_left h2
  have hO2 := Anneal.InitLemmas.bool_and_right h2
  have hAll : [o1, o2].all OpOkE = true := by
    change (OpOkE o1 && (OpOkE o2 && true)) = true
    rw [hO1, hO2]
    rfl
  cases coreCallOperandsAdmittedV2 f.locals .vecPush [o1, o2] ⟨k, []⟩ with
  | false => exact True.intro
  | true =>
    cases Trusted.MirSemantics.getElem? body.locals k with
    | none => exact True.intro
    | some ty =>
      dsimp only
      cases hA : evalArgOperandsV2 body.locals f.locals m [o1, o2] with
      | error e => exact True.intro
      | ok r =>
        cases r with
        | mk ta r2 =>
          cases r2 with
          | mk la ma =>
            let ⟨hS, hL1⟩ := argsEff hL (hE.fresh m hM).1 hAll hA
            have hM1 := hE.step _ _ hM hS
            have hTa := argHead_tag hL (hE.fresh m hM).1 hO1 hA
            dsimp only
            cases Trusted.MirSemantics.getElem? la k with
            | none => exact True.intro
            | some slot =>
              cases slot with
              | dead => exact True.intro
              | _ =>
                dsimp only
                cases hC : execCoreCallOpWithMemOutcome ma .vecPush ta ty with
                | fault e => exact True.intro
                | panicked =>
                  cases evalSingleFrameUnwindPanicV2_abort_cases body
                      { f with locals := la } ma cm u hp with
                  | inl hAb => rw [hPs, hAb]; exact ⟨_, rfl⟩
                  | inr hF =>
                    let ⟨fk, hfk⟩ := hF
                    rw [hPs, hfk]
                    exact True.intro
                | ok v mb =>
                  have hM2 := hE.push _ _ _ _ _ _ hPu hM1 hTa hC
                  dsimp only
                  cases hWr : writePlaceV2 body.locals la mb ⟨k, []⟩ ty v with
                  | error e => exact True.intro
                  | ok r4 =>
                    cases r4 with
                    | mk lc mc =>
                      let ⟨hS2, hL2⟩ := writeLocalE hL1 (hE.fresh _ hM2).1
                        (fun _ _ => tagPred_none hK) hWr
                      exact jump_eff (SameFrV2.refl f) hL2 (hE.step _ _ hM2 hS2)

theorem termE {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {cfg : OpCfgV2} {body : Body} {bb : BasicBlock}
    {f : FrameState} {m : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hp oc : Bool} (hPs : ps = .abort)
    (hE : EnvOkV2 R W n0 bases cfg)
    (hL : LInv tg W n0 bases f.locals) (hM : R m)
    (hOk : TermOkE tg cfg body.locals bb.terminator = true) :
    EffLocalV2 tg W R n0 bases f cm
      (evalTerminatorV2 body bb f m cm ps hp oc) := by
  unfold evalTerminatorV2
  revert hOk
  cases bb.terminator with
  | goto t =>
    intro _
    exact jump_eff (SameFrV2.refl f) hL hM
  | switchInt o tgs =>
    intro hOk
    dsimp only
    cases hA : evalPrimitiveOperandV2 body.locals f.locals m o with
    | error e => exact True.intro
    | ok r =>
      cases r with
      | mk v r2 =>
        cases r2 with
        | mk la ma =>
          let ⟨hL1, hM1⟩ := prim_eff hE hL hM hOk hA
          exact targ_eff (fun _ => jump_eff (SameFrV2.refl f) hL1 hM1)
  | assert o ex msg t u =>
    intro hOk
    dsimp only
    cases hA : evalPrimitiveOperandV2 body.locals f.locals m o with
    | error e => exact True.intro
    | ok r =>
      cases r with
      | mk v r2 =>
        cases r2 with
        | mk la ma =>
          let ⟨hL1, hM1⟩ := prim_eff hE hL hM hOk hA
          cases v with
          | bool b =>
            dsimp only
            cases b == ex with
            | true => exact jump_eff (SameFrV2.refl f) hL1 hM1
            | false =>
              cases assertMsgMayPanicV2 msg oc with
              | false => exact True.intro
              | true =>
                cases evalSingleFrameUnwindPanicV2_abort_cases body
                    { f with locals := la } ma cm u hp with
                | inl hA => rw [hPs, hA]; exact ⟨_, rfl⟩
                | inr hF =>
                  let ⟨k, hk⟩ := hF
                  rw [hPs, hk]
                  exact True.intro
          | _ => exact True.intro
  | unreachable => intro _; exact True.intro
  | coreCall op args dst tgt u =>
    cases op with
    | panicAbort =>
      cases tgt with
      | some t =>
        cases dst with
        | mk k projs => cases projs <;> (intro hOk; cases hOk)
      | none =>
        intro _
        dsimp only
        cases !dst.projection.isEmpty with
        | true => exact True.intro
        | false =>
          cases Trusted.MirSemantics.getElem? body.locals dst.localId with
          | none => exact True.intro
          | some ty =>
            cases ty with
            | never =>
              cases Trusted.MirSemantics.getElem? f.locals dst.localId with
              | none => exact True.intro
              | some slot =>
                cases slot with
                | immediate _ =>
                  dsimp only
                  cases evalArgOperandsV2 body.locals f.locals m args with
                  | error _ => exact True.intro
                  | ok r =>
                    cases r with
                    | mk ta r2 =>
                      cases r2 with
                      | mk la ma =>
                        dsimp only
                        cases validatePanicAbortArgs ma ta with
                        | error _ => exact True.intro
                        | ok _ =>
                          cases evalSingleFrameUnwindPanicV2_abort_cases body
                              { f with locals := la } ma cm u hp with
                          | inl hA => rw [hPs, hA]; exact ⟨_, rfl⟩
                          | inr hF =>
                            let ⟨k, hk⟩ := hF
                            rw [hPs, hk]
                            exact True.intro
                | indirect _ =>
                  dsimp only
                  cases evalArgOperandsV2 body.locals f.locals m args with
                  | error _ => exact True.intro
                  | ok r =>
                    cases r with
                    | mk ta r2 =>
                      cases r2 with
                      | mk la ma =>
                        dsimp only
                        cases validatePanicAbortArgs ma ta with
                        | error _ => exact True.intro
                        | ok _ =>
                          cases evalSingleFrameUnwindPanicV2_abort_cases body
                              { f with locals := la } ma cm u hp with
                          | inl hA => rw [hPs, hA]; exact ⟨_, rfl⟩
                          | inr hF =>
                            let ⟨k, hk⟩ := hF
                            rw [hPs, hk]
                            exact True.intro
                | _ => exact True.intro
            | _ => exact True.intro
    | vecIndexMut =>
      cases args with
      | nil =>
        cases dst with
        | mk k projs => cases projs <;> cases tgt <;> (intro hOk; cases hOk)
      | cons o1 r =>
        cases r with
        | nil =>
          cases dst with
          | mk k projs =>
            cases projs <;> cases tgt <;> (intro hOk; cases hOk)
        | cons o2 r2 =>
          cases r2 with
          | cons _ _ =>
            cases dst with
            | mk k projs =>
              cases projs <;> cases tgt <;> (intro hOk; cases hOk)
          | nil =>
            cases dst with
            | mk k projs =>
              cases projs with
              | cons _ _ => cases tgt <;> (intro hOk; cases hOk)
              | nil =>
                cases tgt with
                | none => intro hOk; cases hOk
                | some t =>
                  intro hOk
                  exact vecIndexMut_core hE hL hM hPs hOk
    | vecPush =>
      cases args with
      | nil =>
        cases dst with
        | mk k projs => cases projs <;> cases tgt <;> (intro hOk; cases hOk)
      | cons o1 r =>
        cases r with
        | nil =>
          cases dst with
          | mk k projs =>
            cases projs <;> cases tgt <;> (intro hOk; cases hOk)
        | cons o2 r2 =>
          cases r2 with
          | cons _ _ =>
            cases dst with
            | mk k projs =>
              cases projs <;> cases tgt <;> (intro hOk; cases hOk)
          | nil =>
            cases dst with
            | mk k projs =>
              cases projs with
              | cons _ _ => cases tgt <;> (intro hOk; cases hOk)
              | nil =>
                cases tgt with
                | none => intro hOk; cases hOk
                | some t =>
                  intro hOk
                  exact vecPush_core hE hL hM hPs hOk
    | memReplace _ | memSizeOfVal _ | memAlignOfVal _ | memSwap _ | manuallyDropNew _ | manuallyDropIntoInner _ | manuallyDropDeref _ _
    | optionTake _ | optionUnwrap _ | tryBranchOption _
    | ptrOffset _ _ | ptrSub _ _ | ptrWrappingOffset _ _ | ptrWrappingAdd _ _
    | ptrWrappingSub _ _ | ptrByteOffset _ _ | ptrByteAdd _ _ | ptrByteSub _ _
    | ptrWrappingByteOffset _ _ | ptrWrappingByteAdd _ _
    | ptrWrappingByteSub _ _
    | ptrIsNull _ _ | ptrNull _ _ | ptrSliceFromRawParts _ _
    | ptrIsAligned _ _ | ptrReadUnaligned _ _
    | ptrWriteUnaligned _ | ptrCopyNonoverlapping _ _
    | ptrCopyFromNonoverlapping _
    | ptrRead _ _
    | ptrWrite _
    | ptrCopy _ _
    | ptrCopyFrom _
    | ptrSwap _
    | nonNullNewUnchecked _
    | ptrWriteBytes _ | ptrCastMut _ | ptrCastConst _ | nonNullDangling _
    | rawPtrEq _
    | ptrCast _
    | sliceAsPtr _
    | sliceAsMutPtr _
    | sliceFromRawParts _
    | sliceFromRawPartsMut _
    | unsafeCellNew _
    | unsafeCellGet _
    | unsafeCellRawGet _
    | unsafeCellGetMut _
    | unsafeCellIntoInner _
    | atomicNew _
    | atomicLoad _
    | atomicStore _
    | atomicSwap _
    | atomicCompareExchange _
    | atomicCompareExchangeWeak _
    | atomicFetchAdd _
    | atomicFetchSub _
    | atomicFetchAnd _
    | atomicFetchOr _
    | atomicFetchXor _
    | atomicFetchMax _
    | atomicFetchMin _
    | atomicAsPtr _
    | atomicGetMut _
    | atomicIntoInner _
    | atomicFence
    | atomicCompilerFence
    | spinLoop
    | resultIsOk _ _
    | resultIsErr _ _
    | cellNew _
    | cellAsPtr _
    | cellGet _
    | cellSet _
    | cellReplace _
    | cellGetMut _
    | cellIntoInner _
    | fmtWriteStr
    | simdSplat _
    | simdFromArray _
    | simdToArray _
    | maybeUninitUninit _ | maybeUninitNew _ | maybeUninitZeroed _
    | maybeUninitWrite _ | maybeUninitAsPtr _ | maybeUninitAsMutPtr _
    | maybeUninitAssumeInit _ | maybeUninitAssumeInitRead _
    | maybeUninitAssumeInitRef _ | maybeUninitAssumeInitMut _
    | intFromWiden _ _ _ _ | rangeInclusiveNew _ | strAsPtr | arrayCopyClone _ _
    | strTrimEndMatchesChar =>
      cases dst with
      | mk k projs => cases projs <;> cases tgt <;> (intro hOk; cases hOk)
    | _ =>
      cases dst with
      | mk k projs =>
        cases projs with
        | cons _ _ => cases tgt <;> (intro hOk; cases hOk)
        | nil =>
          cases tgt with
          | none => intro hOk; cases hOk
          | some t =>
            intro hOk
            exact plainCore_term hE hL hM hPs hOk
  | _ => intro hOk; cases hOk

/-! ## Calls Through Summaries -/

/-- Every pointer among `vals` whose position has a tag in `ts` satisfies
that tag. -/
@[expose] def ArgsTag (W : PtrVal → Prop) (n0 : Nat) (bases : Nat → PtrVal)
    (ts : List TagV2) (vals : List Val) : Prop :=
  ∀ i t q, Trusted.MirSemantics.getElem? ts i = some t →
    Trusted.MirSemantics.getElem? vals i = some (.ptr q) →
    TagPred W n0 bases t q

/-- Every operand's tag flows into the tag listed at its position. -/
@[expose] def ArgsTagOk (tg : LocalId → TagV2)
    (ts : List TagV2) (os : List Operand) : Bool :=
  ts.foldr
    (fun t k => fun
      | [] => true
      | o :: os => TagV2.le (opTag tg o) t && k os)
    (fun _ => true)
    os

theorem argsTag {tg : LocalId → TagV2} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {bl : List MirTy} :
    ∀ {os : List Operand} {ts : List TagV2} {l : List LocalSlot}
      {m : MemoryState} {ta : List (MirTy × Val)} {l1 : List LocalSlot}
      {m1 : MemoryState},
      LInv tg W n0 bases l → FreshV2 m → os.all OpOkE = true →
      ArgsTagOk tg ts os = true →
      evalArgOperandsV2 bl l m os = .ok (ta, l1, m1) →
      ArgsTag W n0 bases ts (argValues ta)
  | _, [], _, _, _, _, _, _, _, _, _, _ => by
    intro i t q ht
    cases i <;> cases ht
  | [], _ :: _, l, m, ta, l1, m1, _, _, _, _, h => by
    injection h with h
    injection h with hta _
    subst hta
    intro i t q _ hv
    cases i <;> cases hv
  | o :: os, t0 :: ts, l, m, ta, l1, m1, hL, hF, hAll, hTs, h => by
    let ⟨t1, x1, ta', la, ma, hta, hO, hR⟩ := args_cons h
    let ⟨hS1, hL1, hT⟩ :=
      opEff hL hF (Anneal.InitLemmas.bool_and_left hAll) hO
    have hRest := argsTag hL1 hS1.2.1
      (Anneal.InitLemmas.bool_and_right hAll)
      (Anneal.InitLemmas.bool_and_right hTs) hR
    subst hta
    intro i t q ht hv
    cases i with
    | zero =>
      injection ht with ht
      subst ht
      injection hv with hv
      subst hv
      exact tag_le (Anneal.InitLemmas.bool_and_left hTs) (hT q rfl)
    | succ i => exact hRest i t q ht hv

/-- A call is admitted if its callee has a tag list and every argument's
tag flows into it. -/
@[expose] def CallOkE (tg : LocalId → TagV2)
    (kd : DefId → Option (List TagV2)) (c : DefId) (args : List Operand) :
    Bool :=
  match kd c with
  | some ts => ArgsTagOk tg ts args
  | none => false

/-- Every terminator of the fragment. -/
@[expose] noncomputable def TermAllE (tg : LocalId → TagV2)
    (kd : DefId → Option (List TagV2)) (cfg : OpCfgV2) (bl : List MirTy) :
    TerminatorKind → Bool
  | .return_ => true
  | .call c args ⟨k, []⟩ (some _) _ =>
    args.all OpOkE && (tg k).isNone && CallOkE tg kd c args
  | t => TermOkE tg cfg bl t

/-- Every block of `b` is in the fragment. -/
@[expose] noncomputable def BodyOkE (tg : LocalId → TagV2)
    (kd : DefId → Option (List TagV2)) (cfg : OpCfgV2) (b : Body) : Bool :=
  b.basicBlocks.all (fun bb =>
    bb.statements.all (StmtOkE tg cfg) &&
      TermAllE tg kd cfg b.locals bb.terminator)

/-- A successor of frame `f` above `callers`: same body and continuation,
the tag invariant, and the memory invariant. -/
@[expose] def EffNextV2 (tg : LocalId → TagV2) (W : PtrVal → Prop)
    (R : MemoryState → Prop) (n0 : Nat) (bases : Nat → PtrVal)
    (f : FrameState) (callers : List FrameState) (cm : CallerMemory)
    (s : State) : Prop :=
  s.callerMem = cm ∧ ∃ f', s.frames = f' :: callers ∧ SameFrV2 f f' ∧
    LInv tg W n0 bases f'.locals ∧ R s.mem

theorem attach_eff {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {res : StepResult State TerminalOut}
    (h : EffLocalV2 tg W R n0 bases f cm res) :
    match attachCallers callers res with
    | .step s' => EffNextV2 tg W R n0 bases f callers cm s'
    | .done out => AbortOnlyV2 out
    | .fault _ => True := by
  cases res with
  | step s' =>
    let ⟨hc, f', hfr, hs, hL, hM⟩ := h
    cases callers with
    | nil => exact ⟨hc, f', hfr, hs, hL, hM⟩
    | cons c cs =>
      refine ⟨hc, f', ?_, hs, hL, hM⟩
      change s'.frames ++ c :: cs = f' :: c :: cs
      rw [hfr]
      rfl
  | done out =>
    rw [attachCallers_done]
    exact h
  | fault k =>
    rw [attachCallers_fault]
    exact True.intro

theorem WlpNextV2.mono {p : Program} {A B : State → Prop}
    {post : TerminalOut → Prop} {s : State} (hAB : ∀ s, A s → B s)
    (h : WlpNextV2 p A post s) : WlpNextV2 p B post s := by
  revert h
  unfold WlpNextV2
  cases evalStepV2 p s with
  | step s' => exact WlpV2.mono hAB (fun _ h => h)
  | done out => exact id
  | fault k => exact id

/-! ## One Step of the Fragment -/

/-- The summaries a fragment body's callees must have: from the memory
invariant and tagged arguments, the callee returns to memory satisfying
the invariant again. -/
@[expose] def KdOkV2 (p : Program) (kd : DefId → Option (List TagV2))
    (R : MemoryState → Prop) (W : PtrVal → Prop) (n0 : Nat)
    (bases : Nat → PtrVal) : Prop :=
  ∀ c ts, kd c = some ts →
    CallSummaryAtV2 p c (fun a m => R m ∧ ArgsTag W n0 bases ts a)
      (fun _ _ _ m' => R m') AbortOnlyV2

theorem call_eff {p : Program} {tg : LocalId → TagV2}
    {kd : DefId → Option (List TagV2)} {cfg : OpCfgV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {body : Body} {bb : BasicBlock} {c : DefId} {args : List Operand}
    {k : LocalId} {t : BasicBlockId} {u : UnwindAction}
    (hE : EnvOkV2 R W n0 bases cfg) (hKd : KdOkV2 p kd R W n0 bases)
    (hL : LInv tg W n0 bases f.locals) (hM : R m)
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hEnd : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTm : bb.terminator = .call c args ⟨k, []⟩ (some t) u)
    (hPs : p.panicStrategy = .abort)
    (hOk : (args.all OpOkE && (tg k).isNone && CallOkE tg kd c args) =
      true) :
    WlpNextV2 p (EffNextV2 tg W R n0 bases f callers cm) AbortOnlyV2
      (mkStateV2 (f :: callers) cm m) := by
  have h2 := Anneal.InitLemmas.bool_and_left hOk
  have hCk := Anneal.InitLemmas.bool_and_right hOk
  have hAll := Anneal.InitLemmas.bool_and_left h2
  have hK := Anneal.InitLemmas.bool_and_right h2
  refine WlpNextV2.callTerm hBody hBB hStmt hEnd hTm hPs ?_
  intro dstTy cb ta l1 m1 hDst hC hA
  let ⟨hS, hL1⟩ := argsEff hL (hE.fresh m hM).1 hAll hA
  have hM1 := hE.step _ _ hM hS
  cases hkd : kd c with
  | none =>
    revert hCk
    unfold CallOkE
    rw [hkd]
    intro hc
    cases hc
  | some ts =>
    have hTs : ArgsTagOk tg ts args = true := by
      revert hCk
      unfold CallOkE
      rw [hkd]
      exact id
    have hTag := argsTag hL (hE.fresh m hM).1 hAll hTs hA
    have hSum := hKd c ts hkd cb (argValues ta) m1 ⟨k, []⟩ t
      ({ f with locals := l1 } :: callers) cm hC ⟨hM1, hTag⟩
    refine WlpV2.returnToAt (caller1 := { f with locals := l1 })
      (callerBody := body) (callerBb := bb) (dstTy := dstTy) hBody hBB hTm
      hDst hEnd rfl hSum ?_
    intro r memD l2 m2 hR hW
    let ⟨hS2, hL2⟩ := writeLocalE hL1 (hE.fresh _ hR).1
      (fun _ _ => tagPred_none hK) hW
    exact WlpV2.stop ⟨rfl, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, hL2,
      hE.step _ _ hR hS2⟩

theorem eff_step {p : Program} {tg : LocalId → TagV2}
    {kd : DefId → Option (List TagV2)} {cfg : OpCfgV2} {W : PtrVal → Prop}
    {R : MemoryState → Prop} {n0 : Nat} {bases : Nat → PtrVal}
    {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    (hB : ∀ body, activeFrameBody p f = some body →
      BodyOkE tg kd cfg body = true)
    (hPs : p.panicStrategy = .abort)
    (hE : EnvOkV2 R W n0 bases cfg) (hKd : KdOkV2 p kd R W n0 bases)
    (hL : LInv tg W n0 bases f.locals) (hM : R m) :
    (∃ body bb, AtRetV2 p f body bb) ∨
      WlpNextV2 p (EffNextV2 tg W R n0 bases f callers cm) AbortOnlyV2
        (mkStateV2 (f :: callers) cm m) := by
  cases hBd : activeFrameBody p f with
  | none =>
    refine Or.inr ?_
    unfold WlpNextV2 evalStepV2
    dsimp only
    rw [hBd]
    exact True.intro
  | some body =>
    have hPB := hB body hBd
    cases hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx
      with
    | none =>
      refine Or.inr ?_
      unfold WlpNextV2 evalStepV2
      dsimp only
      rw [hBd]
      dsimp only
      rw [hBB]
      exact True.intro
    | some bb =>
      have hbb := all_get hPB hBB
      cases hS : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
      | some stmt =>
        refine Or.inr (WlpNextV2.of_stop ?_)
        rw [evalStepV2_stmt_frame hBd hBB hS]
        exact attach_eff (stmtE hE hL hM
          (all_get (Anneal.InitLemmas.bool_and_left hbb) hS))
      | none =>
        cases hEn : Nat.beq f.stmtIdx bb.statements.length with
        | false =>
          refine Or.inr ?_
          unfold WlpNextV2 evalStepV2
          dsimp only
          rw [hBd]
          dsimp only
          rw [hBB]
          dsimp only
          rw [hS]
          dsimp only
          rw [hEn]
          exact True.intro
        | true =>
          have hT := Anneal.InitLemmas.bool_and_right hbb
          revert hT
          cases hTm : bb.terminator with
          | return_ =>
            intro _
            exact Or.inl ⟨body, bb, hBd, hBB, hS, hEn, hTm⟩
          | call c args dst tgt u =>
            cases dst with
            | mk k projs =>
              cases projs with
              | cons _ _ => cases tgt <;> (intro hT; cases hT)
              | nil =>
                cases tgt with
                | none => intro hT; cases hT
                | some t =>
                  intro hT
                  exact Or.inr (call_eff hE hKd hL hM hBd hBB hS hEn hTm hPs hT)
          | _ =>
            intro hT
            first
            | refine Or.inr (WlpNextV2.of_stop ?_)
              have hLoc : isFrameLocalTerminatorV2 p.panicStrategy bb.terminator = true := by
                rw [hTm, hPs]
                rfl
              rw [evalStepV2_term_frame hBd hBB hS hEn hLoc]
              exact attach_eff (termE hPs hE hL hM (by rw [hTm]; exact hT))
            | cases hT

/-! ## Returns and the Summary Theorem -/

/-- Every in-memory slot of `l` lives in an allocation created at or after
`n0`. -/
@[expose] def IndFreshL (n0 : Nat) (l : List LocalSlot) : Prop :=
  ∀ k mp, Trusted.MirSemantics.getElem? l k = some (.indirect mp) →
    n0 ≤ mp.allocId

theorem indFresh_of_linv {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {n0 : Nat} {bases : Nat → PtrVal} {l : List LocalSlot}
    (hL : LInv tg W n0 bases l) : IndFreshL n0 l :=
  fun k mp hz => ((hL k _ hz).2 mp rfl).2

theorem dealloc_frame_eff {n0 : Nat} :
    ∀ {l : List LocalSlot} {m memD : MemoryState}, IndFreshL n0 l →
      FreshV2 m → deallocateFrameLocalsV2 m l = .ok memD →
      FreshStepV2 n0 m memD
  | [], m, memD, _, hF, h => by
    injection h with h
    subst h
    exact FreshStepV2.refl hF
  | x :: xs, m, memD, hI, hF, h => by
    unfold deallocateFrameLocalsV2 at h
    cases hD : deallocateLocal m x with
    | error e => rw [hD] at h; cases h
    | ok m1 =>
      rw [hD] at h
      have hS1 : FreshStepV2 n0 m m1 := by
        cases x with
        | indirect mp =>
          let ⟨hN, hFr, hFF⟩ := deallocateStack_inv
            (Anneal.WlpInvV2.deallocateLocal_ok_indirect hD)
          exact FreshStepV2.of_one (hI 0 mp rfl) hF hN hFr hFF
        | _ =>
          exact FreshStepV2.of_eq hF
            (Anneal.WlpInvV2.deallocateLocal_ok_of_not_indirect
              (fun _ h => by cases h) hD)
      exact FreshStepV2.trans hS1
        (dealloc_frame_eff (fun k mp hz => hI (k + 1) mp hz) hS1.2.1 h)

/-- The checks a `return` makes of the returning frame's `_0`. -/
@[expose] def RetOkV2 (body : Body) (bb : BasicBlock) (f : FrameState) :
    Prop :=
  bb.cleanup = false ∧ ∃ retTy r,
    Trusted.MirSemantics.getElem? body.locals 0 = some retTy ∧
    Trusted.MirSemantics.getElem? f.locals 0 = some (.immediate (some r))

theorem root_ok {body : Body} {bb : BasicBlock} {f : FrameState}
    {m : MemoryState} {cm : CallerMemory} {ps : PanicStrategy} {hp oc : Bool}
    (h0 : ∀ mp, Trusted.MirSemantics.getElem? f.locals 0 ≠
      some (.indirect mp))
    (hT : bb.terminator = .return_) :
    RetOkV2 body bb f ∨
      ∃ k, evalTerminatorV2 body bb f m cm ps hp oc = .fault k := by
  unfold evalTerminatorV2
  rw [hT]
  dsimp only
  cases hc : bb.cleanup with
  | true => exact Or.inr ⟨_, rfl⟩
  | false =>
    cases hR : Trusted.MirSemantics.getElem? body.locals 0 with
    | none => exact Or.inr ⟨_, rfl⟩
    | some retTy =>
      dsimp only
      cases hz : Trusted.MirSemantics.getElem? f.locals 0 with
      | none => exact Or.inr ⟨_, rfl⟩
      | some slot =>
        cases slot with
        | indirect mp => exact absurd hz (h0 mp)
        | dead => exact Or.inr ⟨_, rfl⟩
        | partialTuple _ | movedEnumDiscr _ => exact Or.inr ⟨_, rfl⟩
        | immediate o =>
          cases o with
          | none => exact Or.inr ⟨_, rfl⟩
          | some r => exact Or.inl ⟨hc, retTy, r, hR, hz⟩

theorem nonroot_ok {p : Program} {body : Body} {bb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState} {m : MemoryState}
    {cm : CallerMemory}
    (h0 : ∀ mp, Trusted.MirSemantics.getElem? f.locals 0 ≠
      some (.indirect mp)) :
    RetOkV2 body bb f ∨
      ∃ k, evalReturnToCallerV2 p body bb f caller rest m cm = .fault k := by
  unfold evalReturnToCallerV2
  cases hc : bb.cleanup with
  | true => exact Or.inr ⟨_, rfl⟩
  | false =>
    dsimp only
    cases hR : Trusted.MirSemantics.getElem? body.locals 0 with
    | none => exact Or.inr ⟨_, rfl⟩
    | some retTy =>
      dsimp only
      cases hz : Trusted.MirSemantics.getElem? f.locals 0 with
      | none => exact Or.inr ⟨_, rfl⟩
      | some slot =>
        cases slot with
        | indirect mp => exact absurd hz (h0 mp)
        | dead => exact Or.inr ⟨_, rfl⟩
        | partialTuple _ | movedEnumDiscr _ => exact Or.inr ⟨_, rfl⟩
        | immediate o =>
          cases o with
          | none => exact Or.inr ⟨_, rfl⟩
          | some r => exact Or.inl ⟨hc, retTy, r, hR, hz⟩

/-- Loop invariant of a call in the fragment. -/
@[expose] def EffInvV2 (tg : LocalId → TagV2) (W : PtrVal → Prop)
    (R : MemoryState → Prop) (n0 : Nat) (bases : Nat → PtrVal)
    (f0 : FrameState) (stack : List FrameState) (cm : CallerMemory)
    (s : State) : Prop :=
  s.callerMem = cm ∧ ∃ f, s.frames = f :: stack ∧ SameFrV2 f0 f ∧
    LInv tg W n0 bases f.locals ∧ R s.mem

/-- What `effGen_summaryAt` needs at a call's entry: a memory invariant `R`
that holds now, is closed under the admitted operations and the callees'
summaries, and implies the result relation; and the tag invariant of the
entry frame. -/
@[expose] def EntryOkV2 (p : Program) (tg : LocalId → TagV2)
    (kd : DefId → Option (List TagV2)) (cfg : OpCfgV2)
    (Q : MemoryState → Prop) (cb : Body) (args : List Val)
    (m : MemoryState) : Prop :=
  ∃ (R : MemoryState → Prop) (W : PtrVal → Prop) (bases : Nat → PtrVal),
    R m ∧ EnvOkV2 R W m.nextAllocId bases cfg ∧
    KdOkV2 p kd R W m.nextAllocId bases ∧
    LInv tg W m.nextAllocId bases (initLocalsLoop cb args 0 cb.locals) ∧
    ∀ m', R m' → Q m'

/-- **Calls in the effect fragment.** If the callee's body is in the
fragment (`BodyOkE`) and at entry some memory invariant satisfies
`EntryOkV2`, then on return memory satisfies the result relation, and the
call can only abort otherwise. -/
theorem effGen_summaryAt {p : Program} {callee : DefId}
    {tg : LocalId → TagV2} {kd : DefId → Option (List TagV2)}
    {cfg : OpCfgV2} {P : List Val → MemoryState → Prop}
    {Q : List Val → MemoryState → Val → MemoryState → Prop}
    (hPs : p.panicStrategy = .abort)
    (hB : ∀ body, Trusted.MirSemantics.getElem? p.bodies callee =
      some body → BodyOkE tg kd cfg body = true)
    (hEntry : ∀ cb args m, Trusted.MirSemantics.getElem? p.bodies callee =
      some cb → P args m →
      EntryOkV2 p tg kd cfg (fun m' => ∀ r, Q args m r m') cb args m) :
    CallSummaryAtV2 p callee P Q AbortOnlyV2 := by
  intro cb args m dst t stack cm hC hP
  let ⟨R, W, bases, hR0, hE, hKd, hL0, hFin⟩ := hEntry cb args m hC hP
  refine wlpLoopNextV2 (Inv := EffInvV2 tg W R m.nextAllocId bases
    (calleeFrameV2 callee (initLocalsLoop cb args 0 cb.locals) dst t)
    stack cm) ?_ ⟨rfl, _, rfl, SameFrV2.refl _, hL0, hR0⟩
  intro s hI
  cases s with
  | mk frames cm' m' =>
    let ⟨hcm, f, hfr, hs, hL, hM⟩ := hI
    have hcm2 : cm' = cm := hcm
    have hfr2 : frames = f :: stack := hfr
    subst hcm2
    subst hfr2
    have hAB : ∀ body, activeFrameBody p f = some body →
        Trusted.MirSemantics.getElem? p.bodies callee = some body := by
      intro body hb
      revert hb
      unfold activeFrameBody
      rw [hs.1, hs.2.1]
      exact id
    cases eff_step (callers := stack) (cm := cm') (m := m')
        (fun b hb => hB b (hAB b hb)) hPs hE hKd hL hM with
    | inl hR =>
      let ⟨body, bb, hAt⟩ := hR
      have h0 : ∀ mp, Trusted.MirSemantics.getElem? f.locals 0 ≠
          some (.indirect mp) := by
        intro mp hz
        have hb := ((hL 0 _ hz).2 mp rfl).1
        have hb2 := Anneal.InitLemmas.bool_and_right hb
        cases hb2
      have hGood : RetOkV2 body bb f ∨ ∃ k, evalStepV2 p
          (mkStateV2 (f :: stack) cm' m') = .fault k := by
        rw [evalStepV2_ret hAt]
        cases stack with
        | nil => exact root_ok h0 hAt.2.2.2.2
        | cons c rest => exact nonroot_ok h0
      cases hGood with
      | inl hG =>
        let ⟨hc, retTy, r, hR0', hz⟩ := hG
        let ⟨hBd, hBB, hSt, hEn, hT⟩ := hAt
        refine Or.inl ⟨f, body, bb, retTy, r, rfl, rfl, hs.2.2.1, hs.2.2.2,
          hBd, hAB body hBd, hBB, hSt, hEn, hT, hc, hR0', hz, ?_⟩
        intro memD hD _ _
        exact hFin memD (hE.step _ _ hM
          (dealloc_frame_eff (indFresh_of_linv hL) (hE.fresh _ hM).1 hD)) r
      | inr hF =>
        let ⟨k, hk⟩ := hF
        refine Or.inr ?_
        unfold WlpNextV2
        rw [hk]
        exact True.intro
    | inr hN =>
      refine Or.inr (WlpNextV2.mono ?_ hN)
      intro s' h'
      let ⟨hc', f', hf', hs', hL', hM'⟩ := h'
      exact Or.inl ⟨hc', f', hf', SameFrV2.trans hs hs', hL', hM'⟩

/-! ## The Entry Frame -/

theorem zero_add' : ∀ m : Nat, 0 + m = m
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (zero_add' m)

theorem succ_add' (n : Nat) : ∀ m : Nat, (n + 1) + m = (n + m) + 1
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (succ_add' n m)

/-- The tag invariant of the tail of an entry frame, from the argument
slots. -/
theorem linv_initLoop {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {n0 : Nat} {bases : Nat → PtrVal} {b : Body} {args : List Val}
    (hA : ∀ i v, Nat.blt i b.argumentCount = true →
      Trusted.MirSemantics.getElem? args i = some v →
      ∀ q, v = .ptr q → TagPred W n0 bases (tg (i + 1)) q) :
    ∀ (idx : Nat) (tys : List MirTy) (k : Nat) (s : LocalSlot),
      Trusted.MirSemantics.getElem? (initLocalsLoop b args idx tys) k =
        some s → SlotInv tg W n0 bases (idx + k) s
  | _, [], k, s, h => by cases k <;> cases h
  | idx, ty :: rest, 0, s, h => by
    injection h with h
    subst h
    cases h0 : Nat.beq idx 0 with
    | true =>
      rw [iteT true rfl]
      exact slotInv_live ty
    | false =>
      rw [iteF false rfl]
      cases hle : Nat.ble idx b.argumentCount with
      | true =>
        rw [iteT true rfl]
        cases idx with
        | zero => cases h0
        | succ i =>
          cases hv : Trusted.MirSemantics.getElem? args (i + 1 - 1) with
          | none => exact slotInv_dead
          | some v =>
            refine slotInv_imm ?_
            exact hA i v hle hv
      | false =>
        rw [iteF false rfl]
        cases hasStorageAnnotation b idx with
        | true => exact slotInv_dead
        | false => exact slotInv_live ty
  | idx, ty :: rest, k + 1, s, h => by
    have h' := linv_initLoop hA (idx + 1) rest k s h
    rw [succ_add'] at h'
    exact h'

/-- The tag invariant of an entry frame, from the argument slots. -/
theorem linv_init {tg : LocalId → TagV2} {W : PtrVal → Prop}
    {n0 : Nat} {bases : Nat → PtrVal} {b : Body} {args : List Val}
    (hA : ∀ i v, Nat.blt i b.argumentCount = true →
      Trusted.MirSemantics.getElem? args i = some v →
      ∀ q, v = .ptr q → TagPred W n0 bases (tg (i + 1)) q) :
    LInv tg W n0 bases (initLocalsLoop b args 0 b.locals) := by
  intro k s h
  have h' := linv_initLoop hA 0 _ k s h
  rw [zero_add'] at h'
  exact h'

/-! ## Adapting Callee Summaries -/

/-- `CallSummaryAtV2` strengthens in its precondition and weakens in its
result relation. -/
theorem CallSummaryAtV2.conseq {p : Program} {callee : DefId}
    {P P' : List Val → MemoryState → Prop}
    {Q Q' : List Val → MemoryState → Val → MemoryState → Prop}
    {post : TerminalOut → Prop}
    (h : CallSummaryAtV2 p callee P Q post)
    (hP : ∀ a m, P' a m → P a m)
    (hQ : ∀ a m r m', P' a m → Q a m r m' → Q' a m r m') :
    CallSummaryAtV2 p callee P' Q' post := by
  intro cb args m dst t stack cm hC hP'
  refine WlpV2.mono ?_ (fun _ h => h)
    (h cb args m dst t stack cm hC (hP _ _ hP'))
  intro s hs
  exact calleeAtReturn_mono (fun r m' hq => hQ _ _ _ _ hP' hq) hs

/-- A read-only callee keeps every invariant closed under fresh steps, for
any argument tags. -/
theorem kdOk_ro {p : Program} {c : DefId} {R : MemoryState → Prop}
    {W : PtrVal → Prop} {n0 : Nat} {bases : Nat → PtrVal} {cfg : OpCfgV2}
    (hE : EnvOkV2 R W n0 bases cfg) (ts : List TagV2)
    (h : CallSummaryAtV2 p c (fun _ m => FreshV2 m)
      (fun _ m _ m' => FramedV2 (fun _ => False) m m' ∧ FreshV2 m' ∧
        m.nextAllocId ≤ m'.nextAllocId) AbortOnlyV2) :
    CallSummaryAtV2 p c (fun a m => R m ∧ ArgsTag W n0 bases ts a)
      (fun _ _ _ m' => R m') AbortOnlyV2 :=
  CallSummaryAtV2.conseq h (fun _ m hP => (hE.fresh m hP.1).1)
    (fun _ m _ m' hP hQ => hE.step m m' hP.1
      ⟨FramedV2.mono hQ.1 (fun _ hc => False.elim hc), hQ.2.1, hQ.2.2⟩)

/-- A callee that writes only the allocation of its first argument keeps
every invariant closed under fresh steps when that argument is tagged
fresh. -/
theorem kdOk_self0 {p : Program} {c : DefId} {R : MemoryState → Prop}
    {W : PtrVal → Prop} {n0 : Nat} {bases : Nat → PtrVal} {cfg : OpCfgV2}
    (hE : EnvOkV2 R W n0 bases cfg) (ts : List TagV2)
    (h : CallSummaryAtV2 p c (fun _ m => FreshV2 m)
      (fun a m _ m' => FramedV2 (fun id => ∃ q,
          Trusted.MirSemantics.getElem? a 0 = some (.ptr q) ∧
          q.allocId = some id) m m' ∧ FreshV2 m' ∧
        m.nextAllocId ≤ m'.nextAllocId) AbortOnlyV2) :
    CallSummaryAtV2 p c (fun a m => R m ∧ ArgsTag W n0 bases (.fresh :: ts) a)
      (fun _ _ _ m' => R m') AbortOnlyV2 :=
  CallSummaryAtV2.conseq h (fun _ m hP => (hE.fresh m hP.1).1)
    (fun _ m _ m' hP hQ => hE.step m m' hP.1
      ⟨FramedV2.mono hQ.1 (fun id hid =>
        let ⟨q, hq, hqa⟩ := hid
        hP.2 0 .fresh q rfl hq id hqa), hQ.2.1, hQ.2.2⟩)

/-! ## Read-Only Bodies -/

/-- The configuration admitting no store, `Vec::index_mut` or `Vec::push`. -/
@[expose] def cfgNone : OpCfgV2 where
  st := fun _ => false
  ix := fun _ => false
  ixTy := fun _ => false
  pu := fun _ => false

/-- With no admitted memory operation (`cfgNone`), the invariant that memory
differs from entry `m0` only in fresh allocations is closed under the
fragment's operations, for an empty `W` and any base pointers. -/
theorem envNone {m0 : MemoryState} :
    EnvOkV2 (MemWV2 (fun _ => False) m0) (fun _ => False) m0.nextAllocId
      (fun _ => ⟨none, 0, .isize⟩) cfgNone where
  fresh := fun _ hM => ⟨hM.2.1, hM.2.2⟩
  step := fun _ _ hM hS => memW_step hM hS
  store := fun _ _ _ _ _ h => by cases h
  idx := fun _ _ _ _ _ _ h => by cases h
  push := fun _ _ _ _ _ _ h => by cases h

/-- **Read-only bodies.** A body in the fragment with no tags, no callees
and no admitted memory operation writes no allocation that existed at
entry. -/
theorem effRO_summaryAt {p : Program} {callee : DefId}
    (hPs : p.panicStrategy = .abort)
    (hB : ∀ body, Trusted.MirSemantics.getElem? p.bodies callee =
      some body → BodyOkE (fun _ => .none) (fun _ => none) cfgNone body =
        true) :
    CallSummaryAtV2 p callee (fun _ m => FreshV2 m)
      (fun _ m _ m' => FramedV2 (fun _ => False) m m' ∧ FreshV2 m' ∧
        m.nextAllocId ≤ m'.nextAllocId) AbortOnlyV2 := by
  refine effGen_summaryAt hPs hB ?_
  intro cb args m _ hF
  refine ⟨MemWV2 (fun _ => False) m, fun _ => False,
    fun _ => ⟨none, 0, .isize⟩, ⟨FramedV2.refl _ _, hF, Nat.le_refl _⟩,
    envNone, (by
      intro c ts h
      have h' : (none : Option (List TagV2)) = some ts := h
      cases h'),
    linv_init (fun _ _ _ _ _ _ => True.intro), ?_⟩
  intro m' hM _
  refine ⟨fun id a hA hW => hM.1 id a hA (fun hOr => ?_), hM.2.1, hM.2.2⟩
  cases hOr with
  | inl hGe => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hF id a hA) hGe)
  | inr hW' => exact hW'

/-! ## One Writable Buffer -/

/-- The summary kinds of a one-buffer body's callees: read-only, or writing
only the allocation of the first argument. -/
inductive CallKindV2 where
  | ro
  | selfMut0

/-- The allocation that argument `ix`, a pointer, points into. -/
@[expose] def ArgAllocE (ix : Nat) (args : List Val) (id : AllocId) : Prop :=
  ∃ p, Trusted.MirSemantics.getElem? args ix = some (.ptr p) ∧
    p.allocId = some id

/-- The result relation of a summary kind. -/
@[expose] def kindQ : CallKindV2 → List Val → MemoryState → Val →
    MemoryState → Prop
  | .ro, _, m, _, m' => FramedV2 (fun _ => False) m m' ∧ FreshV2 m' ∧
      m.nextAllocId ≤ m'.nextAllocId
  | .selfMut0, args, m, _, m' => FramedV2 (ArgAllocE 0 args) m m' ∧
      FreshV2 m' ∧ m.nextAllocId ≤ m'.nextAllocId

/-- The argument tags of a summary kind: a self-mutating callee's first
argument must be fresh. -/
@[expose] def kindTags : CallKindV2 → List TagV2
  | .ro => []
  | .selfMut0 => [.fresh]

/-- Callee tag lists from callee summary kinds. -/
@[expose] def kdOfKind (kd : DefId → Option CallKindV2) (c : DefId) :
    Option (List TagV2) :=
  match kd c with
  | some k => some (kindTags k)
  | none => none

/-- Callees with summaries of their kinds keep every invariant closed under
fresh steps. -/
theorem kdOk_kind {p : Program} {kd : DefId → Option CallKindV2}
    {R : MemoryState → Prop} {W : PtrVal → Prop} {n0 : Nat}
    {bases : Nat → PtrVal} {cfg : OpCfgV2} (hE : EnvOkV2 R W n0 bases cfg)
    (hKd : ∀ c kk, kd c = some kk →
      CallSummaryAtV2 p c (fun _ m => FreshV2 m) (kindQ kk) AbortOnlyV2) :
    KdOkV2 p (kdOfKind kd) R W n0 bases := by
  intro c ts h
  revert h
  unfold kdOfKind
  cases hk : kd c with
  | none => intro h; cases h
  | some kk =>
    intro h
    injection h with h
    subst h
    cases kk with
    | ro => exact kdOk_ro hE [] (hKd c .ro hk)
    | selfMut0 => exact kdOk_self0 hE [] (hKd c .selfMut0 hk)

@[expose] def TagV2.isBase : TagV2 → Bool
  | .base _ => true
  | _ => false

/-- The configuration of one writable buffer: stores through buffer-tagged
pointers and `Vec::index_mut` through base pointers, into any destination
type, and no `Vec::push`. -/
@[expose] def cfgBuf : OpCfgV2 where
  st := TagV2.isBuf
  ix := TagV2.isBase
  ixTy := fun _ => true
  pu := fun _ => false

/-- A pointer into an allocation in `W`, if into any. -/
@[expose] def InW (W : AllocId → Prop) (q : PtrVal) : Prop :=
  ∀ b, q.allocId = some b → W b

/-- Writes to fresh allocations or to `W` are closed under the operations
`cfgBuf` admits, if `Vec::index_mut` through the base pointer `basePtr` yields
buffers in `W`. -/
theorem envBuf {W : AllocId → Prop} {m0 : MemoryState} {basePtr : PtrVal}
    (hVec : ∀ m elem vm, MemWV2 W m0 m →
      readVecFromRef m true elem basePtr = .ok vm →
      ∀ b, vm.ptr.allocId = some b → W b) :
    EnvOkV2 (MemWV2 W m0) (InW W) m0.nextAllocId (fun _ => basePtr) cfgBuf where
  fresh := fun _ hM => ⟨hM.2.1, hM.2.2⟩
  step := fun _ _ hM hS => memW_step hM hS
  store := fun t q aid _ _ ht hq hM ha hN hFr hF => by
    cases t with
    | buf => exact memW_writeW hM (hq aid ha) hN hFr (fun _ => hF)
    | _ => cases ht
  idx := fun t m _ _ v _ ht _ hM hT hC q hq => by
    let ⟨_, t1, sp, rest, elem, q', vm, hta, hR, hv, hqa⟩ :=
      vecIndexMut_any hC
    cases t with
    | base i =>
      have hsp : sp = basePtr := hT t1 sp rest hta
      subst hsp
      rw [hv] at hq
      injection hq with hq
      subst hq
      intro b hb
      rw [hqa] at hb
      exact hVec m elem vm hM hR b hb
    | _ => cases ht
  push := fun _ _ _ _ _ _ h => by cases h

/-- The result relation of the fragment's summary. -/
@[expose] def BufQE (W : AllocId → Prop) (m0 m : MemoryState) : Prop :=
  FramedV2 W m0 m ∧ FreshV2 m ∧ m0.nextAllocId ≤ m.nextAllocId

theorem bufQ_of_memW {W : AllocId → Prop} {m0 m : MemoryState}
    (hF0 : FreshV2 m0) (h : MemWV2 W m0 m) : BufQE W m0 m :=
  ⟨fun id a hF hW => h.1 id a hF (fun hOr => by
      cases hOr with
      | inl hGe =>
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hF0 id a hF) hGe)
      | inr hW' => exact hW hW'), h.2.1, h.2.2⟩

/-- **Calls that write one buffer.** If the callee's body is in the
fragment under `cfgBuf`, every callee has a summary of its kind, and at
entry the tag invariant holds for the buffer `W` and the base pointer `basePtr`
and `Vec::index_mut` through `basePtr` yields buffers in `W`, then a call writes
only `W` among the allocations that existed at entry, keeps `FreshV2`, never
lowers `nextAllocId`, and can only abort. -/
theorem effBuf_summaryAt {p : Program} {callee : DefId}
    {tg : LocalId → TagV2} {kd : DefId → Option CallKindV2}
    {P : List Val → MemoryState → Prop}
    {W : List Val → MemoryState → AllocId → Prop}
    (hPs : p.panicStrategy = .abort)
    (hB : ∀ body, Trusted.MirSemantics.getElem? p.bodies callee =
      some body → BodyOkE tg (kdOfKind kd) cfgBuf body = true)
    (hKd : ∀ c kk, kd c = some kk →
      CallSummaryAtV2 p c (fun _ m => FreshV2 m) (kindQ kk) AbortOnlyV2)
    (hEntry : ∀ cb args m, Trusted.MirSemantics.getElem? p.bodies callee =
      some cb → P args m → FreshV2 m ∧ ∃ basePtr,
        LInv tg (InW (W args m)) m.nextAllocId (fun _ => basePtr)
          (initLocalsLoop cb args 0 cb.locals) ∧
        ∀ m' elem vm, MemWV2 (W args m) m m' →
          readVecFromRef m' true elem basePtr = .ok vm →
          ∀ b, vm.ptr.allocId = some b → W args m b) :
    CallSummaryAtV2 p callee P (fun args m _ m' => BufQE (W args m) m m')
      AbortOnlyV2 := by
  refine effGen_summaryAt hPs hB ?_
  intro cb args m hC hP
  let ⟨hF0, basePtr, hL0, hVec⟩ := hEntry cb args m hC hP
  have hE := envBuf hVec
  exact ⟨MemWV2 (W args m) m, InW (W args m), fun _ => basePtr,
    ⟨FramedV2.refl _ _, hF0, Nat.le_refl _⟩, hE, kdOk_kind hE hKd, hL0,
    fun _ hM _ => bufQ_of_memW hF0 hM⟩

end Anneal.EffectGenV2

end
