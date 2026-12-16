-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Data.Int.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Control.Except
import Trusted
import Trusted.Correspondence
import Anneal.MirWp
import Anneal.MirCorrespondence.Codec
import Anneal.MirCorrespondence.SimHelpers
import Anneal.MirCorrespondence.ScalarEquiv
import Anneal.MirCorrespondence.EnumEquiv
import Anneal.MirCorrespondence.ValidateLocal

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter

/-!
# Error Classification, State Builders, and Frame Lemmas
(`Anneal.MirCorrespondence.RvalueStep.Frame`)

Fault classification (`stepErrorFaultKind`), validated execution
config (`refExecCfg`), reference-state builders, and frame lemmas shared
by the operand and rvalue step simulation proofs.
-/

/-! ## Section 1: Error Classification, State Builders, and Frame Lemmas -/

/-- Classify a `Miri.Interpreter.StepError` into $M_{\text{anneal}}$'s two fault
poles, matching `evalRefStep`'s error dispatch in
`Trusted/Correspondence/Eval.lean`. -/
def stepErrorFaultKind : Miri.Interpreter.StepError → Option FaultKind
  | .undefinedBehavior _ => some .undefined
  | .stack (.localExpectedLive _) => some .undefined
  | .termination (.abort _) => none
  | _ => some .unsupported

/-- Validated `ExecutionMachine.Config` for `rp : RefProg`. -/
noncomputable abbrev refExecCfg (rp : RefProg) :=
  Miri.Interpreter.ExecutionMachine.withValidation
    (refExecutionConfig rp) refLimits

theorem refExecCfg_idempotent (rp : RefProg) :
    Miri.Interpreter.ExecutionMachine.withValidation
      (refExecCfg rp) refLimits = refExecCfg rp := rfl

/-- Immediate encoding of an `Option Val` at type `ty`. -/
noncomputable def optValToMiriImm (ty : MirTy) :
    Option Val → Miri.Interpreter.Immediate Miri.Memory.Provenance
  | none => .uninit
  | some v => valToMiriImmediate ty v

theorem slotToMiriLocalValue_live (ty : MirTy) (optVal : Option Val) :
    slotToMiriLocalValue ty (.immediate optVal) =
      .live (.immediate (optValToMiriImm ty optVal)) := by
  cases optVal <;> rfl

theorem slotToMiriLocalValue_liveUninit (ty : MirTy) :
    slotToMiriLocalValue ty (liveUninitSlot ty) = .live (.immediate .uninit) := by
  cases ty with
  | unit => rfl
  | enum ety =>
    dsimp only [liveUninitSlot]
    cases h_zst : isZstEnumTy ety with
    | false => rfl
    | true =>
      dsimp only [isZstEnumTy] at h_zst
      cases h_tr : ety.tagRepr with
      | scalar _ _ => rw [h_tr] at h_zst; cases h_zst
      | zeroSized =>
        dsimp only [slotToMiriLocalValue, valToMiriImmediate]
        change LocalValue.live (Operand.immediate
          (match ety.tagRepr with
          | .zeroSized => Immediate.uninit
          | .scalar tagW _ =>
            match MirSemantics.getElem? ety.discriminants 0 with
            | some disc =>
              Immediate.scalar
                (Scalar.fromScalarInt (miriScalar tagW (BitVec.ofNat 128 disc)))
            | none => Immediate.uninit)) = _
        rw [h_tr]
  | _ => rfl

theorem refLayoutDataForTy_isUnsized (ty : MirTy) :
    (refLayoutDataForTy ty).backendRepr.isUnsized = false := by
  cases ty with
  | int w s => cases w <;> cases s <;> rfl
  | enum ety =>
    dsimp only [refLayoutDataForTy, refAsEnumTy?, refEnumLayoutData]
    cases ety.tagRepr <;> rfl
  | tuple fs =>
    cases fs with
    | nil => rfl
    | cons f rest =>
      cases rest with
      | nil => cases f <;> rfl
      | cons g rest₂ =>
        cases rest₂ with
        | nil => cases f <;> cases g <;> rfl
        | cons _ _ => cases f <;> cases g <;> rfl
  | _ => rfl

theorem refLayoutDataForTy_isZst_move_deinit (ty : MirTy)
    (optVal : Option Val) (h_sm : SlotMatchesTy ty (.immediate optVal)) :
    (if (refLayoutDataForTy ty).isZst then
        Miri.Interpreter.Operand.immediate (optValToMiriImm ty optVal)
      else Miri.Interpreter.Operand.immediate .uninit) =
      Miri.Interpreter.Operand.immediate .uninit := by
  cases h_z : (refLayoutDataForTy ty).isZst with
  | false => rfl
  | true =>
    cases optVal with
    | none => rfl
    | some v =>
      have h_cv : checkVal v ty = true := h_sm
      cases checkVal_eq_true_inv h_cv with
      | inl hi =>
        let ⟨w, s, _, hty, _, _⟩ := hi
        subst hty
        have h_nz : (refLayoutDataForTy (.int w s)).isZst = false := by
          cases w <;> cases s <;> rfl
        rw [h_nz] at h_z; cases h_z
      | inr h1 =>
        cases h1 with
        | inl hb =>
          let ⟨_, hty, _⟩ := hb
          subst hty
          have h_nz : (refLayoutDataForTy .bool).isZst = false := rfl
          rw [h_nz] at h_z; cases h_z
        | inr h2 =>
          cases h2 with
          | inl hu =>
            let ⟨hty, hv⟩ := hu
            subst hty; subst hv; rfl
          | inr h3 =>
            cases h3 with
            | inl he =>
              let ⟨ety, k, hty, hv, _, _⟩ := he
              subst hty; subst hv
              cases h_tr : ety.tagRepr with
              | zeroSized =>
                have h_imm : optValToMiriImm (.enum ety)
                    (some (.enumVal ety k)) = .uninit := by
                  dsimp only [optValToMiriImm, valToMiriImmediate,
                    refAsEnumTy?, refEnumVariantOfVal?]
                  rw [h_tr]
                rw [h_imm]; rfl
              | scalar tagW tagS =>
                have h_ld : refLayoutDataForTy (.enum ety) =
                    { refBaseLayoutData
                        (.Scalar (.Union (value := .Int (toMiriInteger tagW) tagS)))
                        (toMiriSize tagW) with
                      fields := .Arbitrary (Array.mk [Size.ZERO]) (Array.mk [0])
                      variants :=
                        .Multiple (.Union (value := .Int (toMiriInteger tagW) tagS))
                          .Direct 0
                          (Array.mk (ety.discriminants.map
                            (fun _ => refInhabitedVariantLayout))) } := by
                  dsimp only [refLayoutDataForTy, refAsEnumTy?, refEnumLayoutData]
                  rw [h_tr]
                have h_nz : (refLayoutDataForTy (.enum ety)).isZst = false := by
                  rw [h_ld]; cases tagW <;> rfl
                rw [h_nz] at h_z; cases h_z
            | inr h4 =>
              cases h4 with
              | inl hc =>
                let ⟨_, hty, _⟩ := hc
                subst hty
                have h_nz : (refLayoutDataForTy .char).isZst = false := rfl
                rw [h_nz] at h_z; cases h_z
              | inr h5 =>
                cases h5 with
                | inl ho =>
                  let ⟨_, hty, _⟩ := ho
                  subst hty
                  have h_nz : (refLayoutDataForTy .ordering).isZst = false := rfl
                  rw [h_nz] at h_z; cases h_z
                | inr hp =>
                  let ⟨w, s, _, _, hty, _, _⟩ := hp
                  subst hty
                  have h_nz :
                      (refLayoutDataForTy (.tuple [.int w s, .bool])).isZst =
                        false := by
                    cases w <;> cases s <;> rfl
                  rw [h_nz] at h_z; cases h_z

structure SimFrameCtx where
  below : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
    Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra)
  topRel? : Option Nat
  fnTag : DefId
  retCont : Miri.Interpreter.ReturnContinuation
  retPlace : Miri.Interpreter.RuntimeStackPlace Miri.Memory.Provenance
  locOverride : Option Miri.Interpreter.FrameLocation := none

noncomputable def SimFrameCtx.root (defId : DefId)
    (retPlace : MPlaceTy Miri.Memory.Provenance) : SimFrameCtx where
  below := Array.empty
  topRel? := none
  fnTag := defId
  retCont := .stop false
  retPlace := .memory retPlace
  locOverride := none

noncomputable def SimFrameCtx.call (types : List MirTy)
    (below : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (topRel? : Option Nat) (fnTag : DefId) (callerIdx : Nat)
    (dstLocalId : LocalId) (dstTy : MirTy) (retTarget? : Option BasicBlockId) :
    SimFrameCtx where
  below := below
  topRel? := topRel?
  fnTag := fnTag
  retCont := .goto retTarget? .Unreachable
  retPlace := .frameLocal callerIdx dstLocalId none
    (refLocalLayoutForTy types dstTy)
    (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0)
  locOverride := none

noncomputable def cacheTouch : List Bool → Nat → List Bool
  | [], _ => []
  | _ :: rest, 0 => true :: rest
  | b :: rest, i + 1 => b :: cacheTouch rest i

noncomputable def operandCacheTouch (cache : List Bool) : Operand → List Bool
  | .copy p | .move p => cacheTouch cache p.localId
  | .constant _ => cache

noncomputable def rvalueCacheTouch (dstId : LocalId) : Rvalue → List Bool → List Bool
  | .use op, cache => operandCacheTouch (cacheTouch cache dstId) op
  | .binaryOp _ lhs rhs, cache =>
    operandCacheTouch (operandCacheTouch (cacheTouch cache dstId) lhs) rhs
  | .unaryOp _ op, cache => operandCacheTouch (cacheTouch cache dstId) op
  | .cast .intToInt op _, cache => operandCacheTouch (cacheTouch cache dstId) op
  | .discriminant src, cache => cacheTouch (cacheTouch cache dstId) src.localId
  | _, cache => cacheTouch cache dstId

def localKnownOk (types : List MirTy) (bodyLocals : List MirTy)
    (cache : List Bool) (id : LocalId) (known : Option LocalLayout) : Prop :=
  MirSemantics.getElem? cache id = some false →
    match known with
    | none => True
    | some kl =>
      match MirSemantics.getElem? bodyLocals id with
      | some ty => kl = refLocalLayoutForTy types ty
      | none => True

def placeKnownOk (types : List MirTy) (bodyLocals : List MirTy)
    (cache : List Bool) (pl : Place) (known : Option LocalLayout) : Prop :=
  pl.projection.isEmpty = true → localKnownOk types bodyLocals cache pl.localId known

def operandKnownOk (types : List MirTy) (bodyLocals : List MirTy)
    (cache : List Bool) (op : Operand) (known : Option LocalLayout) : Prop :=
  match op with
  | .copy pl | .move pl => placeKnownOk types bodyLocals cache pl known
  | .constant _ => True

private theorem ite_false_eq_early {α : Type} (a b : α) :
    (if false = true then a else b) = b := rfl

private theorem ite_true_eq_early {α : Type} (a b : α) :
    (if true = true then a else b) = a := rfl

/-- Generalized frame constructor supporting arbitrary call depth, return
continuation/destination, and per-local layout cache flags `cache`. -/
noncomputable def mkGenSimFrame (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool) :
    Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra := {
  body := toMiriBody rp.types rbody
  bodyIdentity := Miri.Interpreter.BodyIdentity.ofCanonicalIndex ctx.fnTag
  functionInstance := ctx.fnTag
  extra := {
    borrowTracker := none
    catchUnwind := none
    userRelevance := 255
    dataRace := none
  }
  returnContinuation := ctx.retCont
  returnPlace := ctx.retPlace
  localsIdentity := Miri.Interpreter.LocalsIdentity.ofAllocationToken 0
  locals := Array.mk (liftLocalsCached rp.types bodyLocals slots cache)
  vaList := Array.empty
  trackCallerArg := none
  location := match ctx.locOverride with
    | some loc => loc
    | none => .mir ⟨blockIdx, stmtIdx⟩
}

/-- Generalized stack state constructor placing `mkGenSimFrame` atop `ctx.below`
with cached `ctx.topRel?`. -/
noncomputable def mkGenSimState (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) :
    Miri.Interpreter.MachineHooks.State Unit RefUser :=
  mkRefMiriStackState
    (ctx.below.push
      (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache))
    ctx.topRel? mem ctrl cm

/-- Shorthand for a single-frame `Miri.Interpreter.Frame` backed by
`liftLocals rp.types bodyLocals slots`. -/
noncomputable abbrev mkSimFrame (rp : RefProg) (defId : DefId) (rbody : RefBody)
    (blockIdx : BasicBlockId) (stmtIdx : Nat) (bodyLocals : List MirTy)
    (slots : List LocalSlot) (retPlace : MPlaceTy Miri.Memory.Provenance) :=
  mkRefMiriFrame rp.types defId rbody blockIdx stmtIdx
    (liftLocals rp.types bodyLocals slots) retPlace

/-- Shorthand for a single-frame `Miri.Interpreter.MachineHooks.State` backed by
`mkSimFrame`. -/
noncomputable abbrev mkSimState (rp : RefProg) (defId : DefId) (rbody : RefBody)
    (blockIdx : BasicBlockId) (stmtIdx : Nat) (bodyLocals : List MirTy)
    (slots : List LocalSlot) (retPlace : MPlaceTy Miri.Memory.Provenance)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) :=
  mkRefMiriState
    (mkSimFrame rp defId rbody blockIdx stmtIdx bodyLocals slots retPlace)
    mem ctrl cm

theorem mkGenSimFrame_root_eq_mkSimFrame (rp : RefProg) (defId : DefId)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot)
    (retPlace : MPlaceTy Miri.Memory.Provenance)
    (h_len : slots.length = bodyLocals.length) :
    mkGenSimFrame rp (SimFrameCtx.root defId retPlace) rbody blockIdx stmtIdx
      bodyLocals slots (List.replicate bodyLocals.length true) =
      mkSimFrame rp defId rbody blockIdx stmtIdx bodyLocals slots retPlace := by
  dsimp only [mkGenSimFrame, SimFrameCtx.root, mkSimFrame, mkRefMiriFrame]
  rw [liftLocalsCached_replicate_true rp.types h_len]

theorem mkGenSimState_root_eq_mkSimState (rp : RefProg) (defId : DefId)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot)
    (retPlace : MPlaceTy Miri.Memory.Provenance)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory)
    (h_len : slots.length = bodyLocals.length) :
    mkGenSimState rp (SimFrameCtx.root defId retPlace) rbody blockIdx stmtIdx
      bodyLocals slots (List.replicate bodyLocals.length true) mem ctrl cm =
      mkSimState rp defId rbody blockIdx stmtIdx bodyLocals slots retPlace
        mem ctrl cm := by
  dsimp only [mkGenSimState, mkSimState, mkRefMiriState]
  rw [mkGenSimFrame_root_eq_mkSimFrame rp defId rbody blockIdx stmtIdx bodyLocals
    slots retPlace h_len]
  rfl

theorem cacheTouch_length (cache : List Bool) (id : Nat) :
    (cacheTouch cache id).length = cache.length := by
  induction cache generalizing id with
  | nil => rfl
  | cons _ rest ih =>
    cases id with
    | zero => rfl
    | succ j => dsimp only [cacheTouch, List.length_cons]; rw [ih]

theorem operandCacheTouch_length (cache : List Bool) (op : Operand) :
    (operandCacheTouch cache op).length = cache.length := by
  cases op with
  | copy p | move p => exact cacheTouch_length cache p.localId
  | constant _ => rfl

theorem rvalueCacheTouch_length (dstId : LocalId) (rv : Rvalue)
    (cache : List Bool) :
    (rvalueCacheTouch dstId rv cache).length = cache.length := by
  cases rv with
  | use op =>
    dsimp only [rvalueCacheTouch]
    rw [operandCacheTouch_length, cacheTouch_length]
  | binaryOp _ lhs rhs =>
    dsimp only [rvalueCacheTouch]
    rw [operandCacheTouch_length, operandCacheTouch_length, cacheTouch_length]
  | unaryOp _ op =>
    dsimp only [rvalueCacheTouch]
    rw [operandCacheTouch_length, cacheTouch_length]
  | cast k op _ =>
    cases k <;> first
      | exact cacheTouch_length _ _
      | (dsimp only [rvalueCacheTouch]
         rw [operandCacheTouch_length, cacheTouch_length])
  | discriminant src =>
    dsimp only [rvalueCacheTouch]
    rw [cacheTouch_length, cacheTouch_length]
  | _ =>
    exact cacheTouch_length _ _

theorem getElem?_cacheTouch_self {cache : List Bool} {id : Nat} {b : Bool}
    (h : MirSemantics.getElem? cache id = some b) :
    MirSemantics.getElem? (cacheTouch cache id) id = some true := by
  induction cache generalizing id with
  | nil => cases h
  | cons hd rest ih =>
    cases id with
    | zero => rfl
    | succ j => exact ih h

theorem getElem?_cacheTouch_mono {cache : List Bool} {i id : Nat}
    (h : MirSemantics.getElem? cache i = some true) :
    MirSemantics.getElem? (cacheTouch cache id) i = some true := by
  induction cache generalizing i id with
  | nil => cases h
  | cons hd rest ih =>
    cases i with
    | zero =>
      cases id with
      | zero => rfl
      | succ _ => exact h
    | succ j =>
      cases id with
      | zero => exact h
      | succ k => exact ih h

theorem getElem?_operandCacheTouch_mono {cache : List Bool} {i : Nat}
    {op : Operand} (h : MirSemantics.getElem? cache i = some true) :
    MirSemantics.getElem? (operandCacheTouch cache op) i = some true := by
  cases op with
  | copy p | move p => exact getElem?_cacheTouch_mono h
  | constant _ => exact h

theorem cacheTouch_eq_self_of_true {cache : List Bool} {id : Nat}
    (h : MirSemantics.getElem? cache id = some true) :
    cacheTouch cache id = cache := by
  induction cache generalizing id with
  | nil => cases h
  | cons hd rest ih =>
    cases id with
    | zero =>
      dsimp only [MirSemantics.getElem?] at h
      injection h with hb
      subst hb
      rfl
    | succ j =>
      dsimp only [cacheTouch]
      rw [ih h]

theorem mirSetElem?_cacheTouch {cache : List Bool} {id : Nat} {b : Bool}
    (h : MirSemantics.getElem? cache id = some b) :
    MirSemantics.setElem? cache id true = some (cacheTouch cache id) := by
  induction cache generalizing id with
  | nil => cases h
  | cons hd rest ih =>
    cases id with
    | zero => rfl
    | succ j =>
      dsimp only [MirSemantics.setElem?, cacheTouch]
      rw [ih h]

theorem cacheTouch_replicate_true (n id : Nat) :
    cacheTouch (List.replicate n true) id = List.replicate n true := by
  induction n generalizing id with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    cases id with
    | zero => rfl
    | succ j =>
      dsimp only [cacheTouch]
      rw [ih j]

theorem operandCacheTouch_replicate_true (n : Nat) (op : Operand) :
    operandCacheTouch (List.replicate n true) op = List.replicate n true := by
  cases op with
  | copy p | move p => exact cacheTouch_replicate_true n p.localId
  | constant _ => rfl

theorem localKnownOk_none (types : List MirTy) (bodyLocals : List MirTy)
    (cache : List Bool) (id : LocalId) :
    localKnownOk types bodyLocals cache id none := by
  intro _; exact True.intro

theorem placeKnownOk_none (types : List MirTy) (bodyLocals : List MirTy)
    (cache : List Bool) (pl : Place) :
    placeKnownOk types bodyLocals cache pl none := by
  intro _ _; exact True.intro

theorem operandKnownOk_none (types : List MirTy) (bodyLocals : List MirTy)
    (cache : List Bool) (op : Operand) :
    operandKnownOk types bodyLocals cache op none := by
  cases op with
  | copy pl | move pl => exact placeKnownOk_none types bodyLocals cache pl
  | constant _ => exact True.intro

theorem getElem?_replicate_some {α : Type} {n i : Nat} {x y : α}
    (h : MirSemantics.getElem? (List.replicate n x) i = some y) : y = x := by
  induction n generalizing i with
  | zero => cases h
  | succ k ih =>
    rw [List.replicate_succ] at h
    cases i with
    | zero => injection h with heq; exact heq.symm
    | succ j => exact ih h

theorem operandKnownOk_of_replicate_true (types : List MirTy)
    (bodyLocals : List MirTy) (n : Nat) (op : Operand)
    (known : Option LocalLayout) :
    operandKnownOk types bodyLocals (List.replicate n true) op known := by
  cases op with
  | constant _ => exact True.intro
  | copy pl | move pl =>
    intro _ h_false
    have h_eq := getElem?_replicate_some h_false
    cases h_eq

theorem operandKnownOk_of_localOperandMatchesTy (types : List MirTy)
    (bodyLocals : List MirTy) (cache : List Bool) (op : Operand)
    (expectedTy : MirTy)
    (h_match : localOperandMatchesTy bodyLocals op expectedTy = true) :
    operandKnownOk types bodyLocals cache op
      (some (refLocalLayoutForTy types expectedTy)) := by
  cases op with
  | constant _ => exact True.intro
  | copy pl | move pl =>
    intro h_pe _
    dsimp only [localOperandMatchesTy] at h_match
    rw [h_pe, ite_true_eq_early] at h_match
    cases h_ty : MirSemantics.getElem? bodyLocals pl.localId with
    | none => exact True.intro
    | some srcTy =>
      rw [h_ty] at h_match
      have h_eq := MirTy.eq_of_beq h_match
      subst h_eq
      rfl

theorem toMiriBinOp_leftHomogeneous (op : BinOp) :
    (toMiriBinOp op).leftHomogeneous = binOpLeftHomogeneous op := by
  cases op <;> rfl

theorem toMiriBinOp_rightHomogeneous (op : BinOp) :
    (toMiriBinOp op).rightHomogeneous = binOpRightHomogeneous op := by
  cases op <;> rfl

theorem toMiriUnOp_homogeneous (op : UnOp) :
    (toMiriUnOp op).homogeneous = unOpHomogeneous op := by
  cases op <;> rfl

theorem stack_currentFrame?_push
    (below : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (fr : Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra) :
    ({ frames := below.push fr } :
      Miri.Interpreter.Stack Miri.Memory.Provenance
        Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra).currentFrame? =
      some fr := by
  simp [Miri.Interpreter.Stack.currentFrame?]

theorem stack_frameIndex_push
    (below : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra))
    (fr : Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra) :
    ({ frames := below.push fr } :
      Miri.Interpreter.Stack Miri.Memory.Provenance
        Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra).frameIndex =
      .ok below.size := by
  simp [Miri.Interpreter.Stack.frameIndex, pure, Pure.pure, Except.pure]

theorem array_pop_push_eq {α : Type} (arr : Array α) (x : α) :
    (arr.push x).pop = arr := by
  simp

theorem array_isEmpty_push_false {α : Type} (arr : Array α) (x : α) :
    (arr.push x).isEmpty = false := by
  simp

theorem setCurrentFrame_mkGenSimState (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots slots' : List LocalSlot)
    (cache cache' : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) :
    Miri.Interpreter.MachineHooks.setCurrentFrame
        (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache')
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) =
      .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache'
        mem ctrl cm) := by
  dsimp only [Miri.Interpreter.MachineHooks.setCurrentFrame, get, getThe,
    MonadStateOf.get, set, MonadStateOf.set, EStateM.get, EStateM.set,
    mkGenSimState, mkRefMiriStackState, bind, Bind.bind, pure, Pure.pure,
    EStateM.bind, EStateM.pure]
  rw [array_isEmpty_push_false]
  simp only [Bool.false_eq_true, ite_false]
  rw [array_pop_push_eq]
  rfl

theorem mirSetElem?_self {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : MirSemantics.getElem? xs i = some x) :
    MirSemantics.setElem? xs i x = some xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons hd tl ih =>
    cases i with
    | zero =>
      dsimp only [MirSemantics.getElem?] at h
      injection h with hx
      subst hx
      rfl
    | succ j =>
      dsimp only [MirSemantics.setElem?]
      rw [ih h]

theorem getElem?_liftLocalsCached_none_left (types : List MirTy)
    {bodyLocals : List MirTy} {slots : List LocalSlot} {cache : List Bool}
    {i : Nat} (h : MirSemantics.getElem? bodyLocals i = none) :
    MirSemantics.getElem? (liftLocalsCached types bodyLocals slots cache) i =
      none := by
  induction bodyLocals generalizing slots cache i with
  | nil => rfl
  | cons _ _ ih =>
    cases slots with
    | nil => rfl
    | cons _ _ =>
      cases cache with
      | nil => rfl
      | cons _ _ =>
        cases i with
        | zero => cases h
        | succ j => exact ih h

theorem getElem?_liftLocalsCached_none_right (types : List MirTy)
    {bodyLocals : List MirTy} {slots : List LocalSlot} {cache : List Bool}
    {i : Nat} (h : MirSemantics.getElem? slots i = none) :
    MirSemantics.getElem? (liftLocalsCached types bodyLocals slots cache) i =
      none := by
  induction bodyLocals generalizing slots cache i with
  | nil => rfl
  | cons _ _ ih =>
    cases slots with
    | nil => rfl
    | cons _ _ =>
      cases cache with
      | nil => rfl
      | cons _ _ =>
        cases i with
        | zero => cases h
        | succ j => exact ih h

namespace RvalueStepInternal
theorem eStateM_bind_assoc {ε σ α β γ : Type} (m : EStateM ε σ α)
    (f : α → EStateM ε σ β) (g : β → EStateM ε σ γ) (s : σ) :
    EStateM.bind (EStateM.bind m f) g s =
      EStateM.bind m (fun a => EStateM.bind (f a) g) s := by
  dsimp only [EStateM.bind]
  cases m s <;> rfl

theorem eStateM_bind_ite_pure {ε σ α : Type} (b : Bool) (e : ε)
    (k : Unit → EStateM ε σ α) (s : σ) :
    EStateM.bind (if b = true then EStateM.pure () else EStateM.throw e) k s =
      if b = true then k () s else .error e s := by
  cases b <;> rfl

theorem ite_not_false_eq {α : Type} (a b : α) :
    (if (!false) = true then a else b) = a := rfl

theorem array_forIn_empty {ε σ α β : Type}
    (init : β) (f : α → β → EStateM ε σ (ForInStep β)) (st : σ) :
    forIn (Array.empty : Array α) init f st = .ok init st := rfl

theorem array_forIn_singleton {ε σ α β : Type}
    (x : α) (init : β) (f : α → β → EStateM ε σ (ForInStep β)) (st : σ) :
    forIn (Array.mk [x]) init f st =
      (match f x init st with
      | .ok (.done b) s => .ok b s
      | .ok (.yield b) s => .ok b s
      | .error e s => .error e s) := by
  have h : forIn (Array.mk [x]) init f = forIn ([x] : List α) init f :=
    (Array.forIn_toList (xs := Array.mk [x]) (b := init) (f := f)).symm
  rw [h]
  dsimp only [forIn, forIn', List.forIn', List.forIn'.loop,
    bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure]
  cases f x init st with
  | ok r s => cases r <;> rfl
  | error e s => rfl
end RvalueStepInternal

open RvalueStepInternal

theorem mkGenSimFrame_getLocal_some (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (id : LocalId) (ty : MirTy) (slot : LocalSlot) (b : Bool)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some slot)
    (h_c : MirSemantics.getElem? cache id = some b) :
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getLocal id =
      .ok (refLocalStateOfSlotWithCache rp.types ty slot b) := by
  have h_lift := getElem?_liftLocalsCached_some rp.types h_ty h_sl h_c
  have h_sz : id < (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).size :=
    mirGetElem?_lt_of_some h_lift
  dsimp only [Miri.Interpreter.Frame.getLocal, mkGenSimFrame]
  rw [dite_eq_left h_sz]
  have h_idx : GetElem.getElem (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)) id h_sz =
      refLocalStateOfSlotWithCache rp.types ty slot b := by
    have h_opt : (Array.mk (liftLocalsCached rp.types bodyLocals slots cache))[id]? =
        some (refLocalStateOfSlotWithCache rp.types ty slot b) := by
      rw [array_getElem?_eq_mirGetElem?]; exact h_lift
    rw [Array.getElem?_eq_getElem h_sz] at h_opt
    injection h_opt
  rw [h_idx]
  rfl

theorem mkGenSimFrame_getLocal_none_left (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (id : LocalId) (h_ty : MirSemantics.getElem? bodyLocals id = none) :
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getLocal id =
      .error (.invalidLocal id (liftLocalsCached rp.types bodyLocals slots cache).length) := by
  have h_none := getElem?_liftLocalsCached_none_left rp.types
    (slots := slots) (cache := cache) h_ty
  have h_not : ¬ (id < (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).size) :=
    Nat.not_lt.mpr (mirGetElem?_ge_of_none h_none)
  dsimp only [Miri.Interpreter.Frame.getLocal, mkGenSimFrame]
  rw [dite_eq_right h_not]
  rfl

theorem mkGenSimFrame_getLocal_none_right (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (id : LocalId) (h_sl : MirSemantics.getElem? slots id = none) :
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getLocal id =
      .error (.invalidLocal id (liftLocalsCached rp.types bodyLocals slots cache).length) := by
  have h_none := getElem?_liftLocalsCached_none_right rp.types
    (bodyLocals := bodyLocals) (cache := cache) h_sl
  have h_not : ¬ (id < (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).size) :=
    Nat.not_lt.mpr (mirGetElem?_ge_of_none h_none)
  dsimp only [Miri.Interpreter.Frame.getLocal, mkGenSimFrame]
  rw [dite_eq_right h_not]
  rfl

theorem mkGenSimFrame_getLocalOperand_dead (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (id : LocalId) (ty : MirTy) (b : Bool)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some .dead)
    (h_c : MirSemantics.getElem? cache id = some b) :
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getLocalOperand id =
      .error (.localExpectedLive id) := by
  dsimp only [Miri.Interpreter.Frame.getLocalOperand, bind, Bind.bind, Except.bind]
  rw [mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx bodyLocals slots
    cache id ty .dead b h_ty h_sl h_c]
  rfl

theorem mkGenSimFrame_getLocalOperand_live (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (id : LocalId) (ty : MirTy) (optVal : Option Val) (b : Bool)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some (.immediate optVal))
    (h_c : MirSemantics.getElem? cache id = some b) :
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getLocalOperand id =
      .ok (.immediate (optValToMiriImm ty optVal)) := by
  dsimp only [Miri.Interpreter.Frame.getLocalOperand, bind, Bind.bind, Except.bind]
  rw [mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx bodyLocals slots
    cache id ty (.immediate optVal) b h_ty h_sl h_c]
  dsimp only [refLocalStateOfSlotWithCache]
  cases b with
  | false => rw [ite_false_eq, slotToMiriLocalValue_live]; rfl
  | true => rw [ite_true_eq, slotToMiriLocalValue_live]; rfl

theorem mkGenSimFrame_replaceLocalValue_some (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots slots' : List LocalSlot) (cache : List Bool)
    (id : LocalId) (ty : MirTy) (slot slot' : LocalSlot) (b : Bool)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some slot)
    (h_c : MirSemantics.getElem? cache id = some b)
    (h_set : MirSemantics.setElem? slots id slot' = some slots') :
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).replaceLocalValue
        id (slotToMiriLocalValue ty slot') =
      .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache) := by
  have h_lift_get :
      MirSemantics.getElem? (liftLocalsCached rp.types bodyLocals slots cache) id =
        some (refLocalStateOfSlotWithCache rp.types ty slot b) :=
    getElem?_liftLocalsCached_some rp.types h_ty h_sl h_c
  have h_lt : id < (liftLocalsCached rp.types bodyLocals slots cache).length :=
    mirGetElem?_lt_of_some h_lift_get
  have h_lift_set :
      MirSemantics.setElem? (liftLocalsCached rp.types bodyLocals slots cache) id
        (refLocalStateOfSlotWithCache rp.types ty slot' b) =
        some (liftLocalsCached rp.types bodyLocals slots' cache) :=
    setElem?_liftLocalsCached_some rp.types h_ty h_set (mirSetElem?_self h_c)
  have h_arr_set := array_set_eq_mirSetElem? h_lt h_lift_set
  dsimp only [Miri.Interpreter.Frame.replaceLocalValue, mkGenSimFrame]
  have h_sz : id < (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).size := h_lt
  rw [dite_eq_left h_sz]
  have h_idx : GetElem.getElem (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)) id h_sz =
      refLocalStateOfSlotWithCache rp.types ty slot b := by
    have h_opt : (Array.mk (liftLocalsCached rp.types bodyLocals slots cache))[id]? =
        some (refLocalStateOfSlotWithCache rp.types ty slot b) := by
      rw [array_getElem?_eq_mirGetElem?]; exact h_lift_get
    rw [Array.getElem?_eq_getElem h_sz] at h_opt
    injection h_opt
  rw [h_idx]
  have h_val_eq :
      { refLocalStateOfSlotWithCache rp.types ty slot b with
          value := slotToMiriLocalValue ty slot' } =
        refLocalStateOfSlotWithCache rp.types ty slot' b := by
    cases b <;> rfl
  rw [h_val_eq]
  change Except.ok ({
    body := toMiriBody rp.types rbody,
    bodyIdentity := Miri.Interpreter.BodyIdentity.ofCanonicalIndex ctx.fnTag,
    functionInstance := ctx.fnTag,
    extra := { borrowTracker := none, catchUnwind := none, userRelevance := 255, dataRace := none },
    returnContinuation := ctx.retCont,
    returnPlace := ctx.retPlace,
    localsIdentity := LocalsIdentity.ofAllocationToken 0,
    locals := (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).set id
      (refLocalStateOfSlotWithCache rp.types ty slot' b) h_sz,
    vaList := Array.empty,
    trackCallerArg := none,
    location := match ctx.locOverride with
      | some loc => loc
      | none => FrameLocation.mir { block := blockIdx, statementIndex := stmtIdx }
  } : Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra) = _
  rw [h_arr_set]

theorem mkGenSimFrame_setLocalOperand_some (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots slots' : List LocalSlot) (cache : List Bool)
    (id : LocalId) (ty : MirTy) (optVal : Option Val) (optVal' : Option Val)
    (b : Bool)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some (.immediate optVal))
    (h_c : MirSemantics.getElem? cache id = some b)
    (h_set : MirSemantics.setElem? slots id (.immediate optVal') = some slots') :
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).setLocalOperand
        id (.immediate (optValToMiriImm ty optVal')) =
      .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache) := by
  dsimp only [Miri.Interpreter.Frame.setLocalOperand, bind, Bind.bind, Except.bind]
  rw [mkGenSimFrame_getLocalOperand_live rp ctx rbody blockIdx stmtIdx bodyLocals slots
    cache id ty optVal b h_ty h_sl h_c]
  have h_rep := mkGenSimFrame_replaceLocalValue_some rp ctx rbody blockIdx stmtIdx
    bodyLocals slots slots' cache id ty (.immediate optVal) (.immediate optVal')
    b h_ty h_sl h_c h_set
  rw [slotToMiriLocalValue_live] at h_rep
  exact h_rep

theorem mkGenSimFrame_getOrCacheLocalLayout_some (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (id : LocalId) (ty : MirTy) (slot : LocalSlot) (b : Bool)
    (computed : LocalLayout)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some slot)
    (h_c : MirSemantics.getElem? cache id = some b)
    (h_comp : b = false → computed = refLocalLayoutForTy rp.types ty) :
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getOrCacheLocalLayout
        id computed =
      .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots (cacheTouch cache id),
        refLocalLayoutForTy rp.types ty) := by
  dsimp only [Miri.Interpreter.Frame.getOrCacheLocalLayout, bind, Bind.bind,
    Except.bind, pure, Pure.pure, Except.pure]
  rw [mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx bodyLocals slots
    cache id ty slot b h_ty h_sl h_c]
  cases b with
  | true =>
    rw [cacheTouch_eq_self_of_true h_c]
    rfl
  | false =>
    have h_ceq := h_comp rfl
    subst h_ceq
    have h_lift_get :
        MirSemantics.getElem? (liftLocalsCached rp.types bodyLocals slots cache) id =
          some (refLocalStateOfSlotWithCache rp.types ty slot false) :=
      getElem?_liftLocalsCached_some rp.types h_ty h_sl h_c
    have h_lt : id < (liftLocalsCached rp.types bodyLocals slots cache).length :=
      mirGetElem?_lt_of_some h_lift_get
    have h_lift_set :
        MirSemantics.setElem? (liftLocalsCached rp.types bodyLocals slots cache) id
          (refLocalStateOfSlotWithCache rp.types ty slot true) =
          some (liftLocalsCached rp.types bodyLocals slots (cacheTouch cache id)) :=
      setElem?_liftLocalsCached_some rp.types h_ty (mirSetElem?_self h_sl)
        (mirSetElem?_cacheTouch h_c)
    have h_arr_set := array_set_eq_mirSetElem? h_lt h_lift_set
    dsimp only [refLocalStateOfSlotWithCache]
    rw [ite_false_eq]
    have h_sz_fr : id < (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).locals.size := h_lt
    rw [dite_eq_left h_sz_fr]
    dsimp only [mkGenSimFrame]
    let lsTrue : Miri.Interpreter.LocalState Miri.Memory.Provenance LocalLayout :=
      { value := slotToMiriLocalValue ty slot,
        layout := some (refLocalLayoutForTy rp.types ty) }
    have h_rls : lsTrue = refLocalStateOfSlotWithCache rp.types ty slot true := rfl
    let updatedFr : Miri.Interpreter.Frame Miri.Memory.Provenance
        Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra := {
      body := toMiriBody rp.types rbody,
      bodyIdentity := Miri.Interpreter.BodyIdentity.ofCanonicalIndex ctx.fnTag,
      functionInstance := ctx.fnTag,
      extra := { borrowTracker := none, catchUnwind := none, userRelevance := 255, dataRace := none },
      returnContinuation := ctx.retCont,
      returnPlace := ctx.retPlace,
      localsIdentity := Miri.Interpreter.LocalsIdentity.ofAllocationToken 0,
      locals := (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).set id lsTrue h_lt,
      vaList := Array.empty,
      trackCallerArg := none,
      location := match ctx.locOverride with
        | some loc => loc
        | none => FrameLocation.mir { block := blockIdx, statementIndex := stmtIdx }
    }
    change Except.ok (updatedFr, refLocalLayoutForTy rp.types ty) = _
    dsimp only [updatedFr]
    rw [h_rls, h_arr_set]

theorem mkGenSimFrame_getOrCacheLocalLayout_dead (rp : RefProg)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (id : LocalId) (ty : MirTy) (b : Bool) (computed : LocalLayout)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some .dead)
    (h_c : MirSemantics.getElem? cache id = some b) :
    ∃ fr',
      (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getOrCacheLocalLayout
          id computed = .ok (fr', if b then refLocalLayoutForTy rp.types ty else computed) ∧
      fr'.getLocalOperand id = .error (.localExpectedLive id) := by
  dsimp only [Miri.Interpreter.Frame.getOrCacheLocalLayout, bind, Bind.bind,
    Except.bind, pure, Pure.pure, Except.pure]
  rw [mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx bodyLocals slots
    cache id ty .dead b h_ty h_sl h_c]
  cases b with
  | true =>
    refine ⟨mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache, rfl, ?_⟩
    exact mkGenSimFrame_getLocalOperand_dead rp ctx rbody blockIdx stmtIdx bodyLocals
      slots cache id ty true h_ty h_sl h_c
  | false =>
    have h_lift_get :
        MirSemantics.getElem? (liftLocalsCached rp.types bodyLocals slots cache) id =
          some (refLocalStateOfSlotWithCache rp.types ty .dead false) :=
      getElem?_liftLocalsCached_some rp.types h_ty h_sl h_c
    have h_lt : id < (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).size :=
      mirGetElem?_lt_of_some h_lift_get
    let ls' : Miri.Interpreter.LocalState Miri.Memory.Provenance LocalLayout :=
      { value := .dead, layout := some computed }
    let fr0 := mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
    let fr' := { fr0 with
      locals := (Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).set id ls' h_lt }
    dsimp only [refLocalStateOfSlotWithCache]
    rw [ite_false_eq]
    have h_sz_fr : id < (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).locals.size := h_lt
    rw [dite_eq_left h_sz_fr]
    dsimp only [mkGenSimFrame]
    refine ⟨fr', rfl, ?_⟩
    dsimp only [Miri.Interpreter.Frame.getLocalOperand, Miri.Interpreter.Frame.getLocal,
      bind, Bind.bind, Except.bind, fr']
    have h_sz' : id < ((Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).set id ls' h_lt).size := by
      rw [Array.size_set]; exact h_lt
    rw [dite_eq_left h_sz']
    have h_get_eq :
        GetElem.getElem ((Array.mk (liftLocalsCached rp.types bodyLocals slots cache)).set id ls' h_lt) id h_sz' = ls' := by
      simp
    rw [h_get_eq]
    rfl

namespace RvalueStepInternal
theorem refLayoutOfTyId_of_decodeLocalTys {ts : List MirTy}
    {rbody : RefBody} {bodyLocals : List MirTy} {id : LocalId} {ty : MirTy}
    (h_locs : decodeLocalTys ts rbody.locals = some bodyLocals)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty) :
    (toMiriBody ts rbody).locals[id]? = some (tyIdFor ts ty) ∧
    refLayoutOfTyId ts (tyIdFor ts ty) = .ok (refLocalLayoutForTy ts ty) := by
  let ⟨tid, h_rloc, h_ts⟩ := decodeLocalTys_mirGetElem? h_locs h_ty
  let ⟨h_can, _, h_res⟩ := canonicalTyId_of_some h_ts
  have h_m : MirSemantics.getElem? (rbody.locals.map (canonicalTyId ts)) id =
      some (canonicalTyId ts tid) := by
    rw [mirGetElem?_map, h_rloc]
    rfl
  dsimp only [toMiriBody]
  rw [array_getElem?_eq_mirGetElem?, h_m, h_can]
  rw [h_can] at h_res
  exact ⟨rfl, refLayoutOfTyId_tyIdFor_of_resolve h_res⟩
end RvalueStepInternal

end Anneal.MirCorrespondence
