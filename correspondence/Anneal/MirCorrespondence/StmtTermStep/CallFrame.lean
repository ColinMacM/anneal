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
import Anneal.MirCorrespondence.MemRoundTrip
import Anneal.MirCorrespondence.RvalueStep
import Anneal.MirCorrespondence.StmtTermStep.Helpers
import Anneal.MirCorrespondence.StmtTermStep.Statement
import Anneal.MirCorrespondence.StmtTermStep.CallPush
import Anneal.MirCorrespondence.StmtTermStep.CallArgs

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open StmtTermStepInternal

/-!
# `initStackFrame`, `initFnCall`, and Call Terminator Correspondence
(`Anneal.MirCorrespondence.StmtTermStep.CallFrame`)

Argument passing, `initStackFrame_ref_eq`, `initFnCall_ref_eq`, and
crate/sysroot call terminator correspondence (`callTerminator_common_ref_eq`,
`callTerminator_sysroot_ref_eq`, `callTerminator_crate_ref_eq`).
-/

private theorem callHooks_abiCanUnwind_eq (rp : RefProg) (abi : Miri.ABI.FnAbi Miri.MIR.TyId) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).abiCanUnwind abi =
      abi.canUnwind := rfl

private theorem callHooks_abiVariadic_eq (rp : RefProg) (abi : Miri.ABI.FnAbi Miri.MIR.TyId) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).abiVariadic abi =
      abi.cVariadic := rfl

private theorem callHooks_abiArgs_eq (rp : RefProg) (abi : Miri.ABI.FnAbi Miri.MIR.TyId) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).abiArgs abi =
      abi.args := rfl

private theorem callHooks_abiReturn_eq (rp : RefProg) (abi : Miri.ABI.FnAbi Miri.MIR.TyId) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).abiReturn abi =
      abi.ret := rfl

private theorem callHooks_argLayout_eq (rp : RefProg) (a : Miri.ABI.ArgAbi Miri.MIR.TyId) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).argLayout a =
      a.layout := rfl

private theorem callHooks_argIsIgnore_eq (rp : RefProg) (a : Miri.ABI.ArgAbi Miri.MIR.TyId) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).argIsIgnore a =
      a.isIgnore := rfl

private theorem callHooks_isOneZst_eq (rp : RefProg) (l : Miri.Interpreter.LocalLayout) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).isOneZst l =
      l.layout.is1zst := rfl

private theorem callHooks_sameConvention_eq (rp : RefProg)
    (a b : Miri.ABI.FnAbi Miri.MIR.TyId) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).sameConvention a b =
      (a.conv == b.conv) := rfl

private theorem callHooks_isRustCall_eq (rp : RefProg) (u : Unit) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).isRustCall u = false := rfl

private theorem callHooks_checkArgumentCompat_eq (rp : RefProg) (c : Choice)
    (a b : Miri.ABI.ArgAbi Miri.MIR.TyId)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).checkArgumentCompat c a b st =
      .ok (decide ((a == b) = true)) st := rfl

private theorem callHooks_checkTargetFeatures_eq (rp : RefProg) (c : Choice)
    (fnInst : Miri.Interpreter.CallInstance)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).checkTargetFeatures c fnInst st =
      .ok () st := rfl

private theorem callHooks_afterFrameInit_eq (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).afterFrameInit c st =
      .ok () st := rfl

private theorem callHooks_isForeignItem_eq (rp : RefProg)
    (fnInst : Miri.Interpreter.CallInstance)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).isForeignItem fnInst st =
      .ok false st := rfl

private theorem callHooks_deinitMovedPlace_eq (rp : RefProg) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).deinitMovedPlace = true := rfl

private theorem callHooks_localSpan_eq (rp : RefProg) (b : Miri.MIR.Body) (id : Miri.MIR.LocalId)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).localSpan b id st =
      .ok { id := 0 } st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, Miri.Interpreter.ExecutionCalls.make,
    Miri.Interpreter.TypedMachineBindings.bindValidation, refExecutionConfig, refCompilerHooks,
    refBaseCompilerHooks]

private theorem callHooks_nonCapturingClosure_item (rp : RefProg) (c : Choice) (fnTag : Nat)
    (abi : Miri.ABI.FnAbi Miri.MIR.TyId)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).nonCapturingClosure
        c fnTag abi st =
      .ok false st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, Miri.Interpreter.ExecutionCalls.make,
    Miri.Interpreter.TypedMachineBindings.bindValidation, refExecutionConfig,
    Miri.Interpreter.ExecutionCallLeaves.nonCapturingClosure, bind, Bind.bind,
    pure, Pure.pure, EStateM.bind, EStateM.pure]
  rfl

private theorem callHooks_findMirOrEvalFn_item (rp : RefProg) (c : Choice) (fnTag : Nat)
    (abi : Miri.ABI.FnAbi Miri.MIR.TyId)
    (args : Array (Miri.Interpreter.FnArg Miri.Memory.Provenance))
    (dest : Miri.Interpreter.RuntimeStackPlace Miri.Memory.Provenance)
    (ret : Option Miri.MIR.BasicBlockId) (uw : Miri.MIR.UnwindAction)
    (rbody : RefBody) (localTys : List MirTy)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_callee : refResolveCalleeBody rp fnTag = some (rbody, localTys)) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).findMirOrEvalFn
        c fnTag abi args dest ret uw st =
      .ok (some ({ identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types rbody },
        fnTag)) st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, Miri.Interpreter.ExecutionCalls.make,
    Miri.Interpreter.CallDispatchMachine.findMirOrEvalFn, refExecutionConfig]
  change (EStateM.bind (fun st => EStateM.Result.ok false st) fun isForeign =>
    if isForeign = true then _ else _) st = _
  dsimp only [EStateM.bind, ite_false]
  change (EStateM.bind get fun st0 => _) st = _
  dsimp only [EStateM.bind, get, MonadStateOf.get]
  rw [h_callee]
  rfl

private theorem callHooks_frameIndex_ok (rp : RefProg) (ctx : SimFrameCtx) (rbody : RefBody)
    (blockIdx : BasicBlockId) (stmtIdx : Nat) (bodyLocals : List MirTy)
    (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory) :
    (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).frameIndex
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm) =
      .ok ctx.below.size
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm) := by
  dsimp only [Miri.Interpreter.ExecutionMachine.callHooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, Miri.Interpreter.ExecutionCalls.make]
  change (EStateM.bind EStateM.get _) _ = _
  dsimp only [EStateM.bind, EStateM.get]
  have h_fi :
      (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm).stack.frameIndex =
        Except.ok ctx.below.size := by
    dsimp only [Miri.Interpreter.Stack.frameIndex, mkGenSimState, mkRefMiriStackState]
    have h_ne : (ctx.below.push (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache)).isEmpty = false := by
      simp [Array.isEmpty]
    rw [h_ne]
    dsimp only [ite_false, Pure.pure, Except.pure]
    simp [Array.size_push]
  rw [h_fi]
  rfl

private theorem layoutData_beq_refl (l : Miri.ABI.LayoutData) : (l == l) = true := by
  cases l; simp [BEq.beq]

private theorem argAbi_beq_refl (a : Miri.ABI.ArgAbi Miri.MIR.TyId) : (a == a) = true := by
  cases a with | mk l m =>
  cases l with | mk t d =>
  cases m <;> simp [BEq.beq]

private theorem sysrootNumOpOfCode_eq (op : SysrootNumOp) :
    sysrootNumOpOfCode (sysrootNumOpCode op) = some op := by
  cases op with | mk k w s =>
  cases k <;> cases w <;> cases s <;> rfl

private theorem decodeBody_sysrootNumRefBody (rp : RefProg) (op : SysrootNumOp) {i : Nat}
    (h_in : MirSemantics.getElem? rp.types i = some (.int op.width op.signed)) :
    decodeBody rp.types (sysrootNumRefBody rp.types op) = some (sysrootNumBody op) := by
  have h_get : MirSemantics.getElem? rp.types
      (tyIdFor rp.types (.int op.width op.signed)) = some (.int op.width op.signed) :=
    (resolveTy_tyIdFor_of_mem h_in).1
  dsimp only [sysrootNumRefBody, sysrootNumBody, decodeBody, decodeLocalTys, mapOption, optMap2]
  rw [h_get]
  cases op.kind <;> rfl

private theorem resolveTy_tyIdFor_of_decode (ts : List MirTy)
    {rlocs : List Miri.MIR.TyId} {locals : List MirTy}
    (h_dec : decodeLocalTys ts rlocs = some locals) {i : Nat} {ty : MirTy}
    (h_get : MirSemantics.getElem? locals i = some ty) :
    resolveTy ts (tyIdFor ts ty) = some ty :=
  let ⟨_, _, h_t⟩ := decodeLocalTys_mirGetElem? h_dec h_get
  (resolveTy_tyIdFor_of_mem h_t).2

private theorem setElem?_some_of_getElem? {α : Type} :
    ∀ (xs : List α) (i : Nat) (x v : α),
      MirSemantics.getElem? xs i = some x →
      ∃ ys, MirSemantics.setElem? xs i v = some ys
  | [], _, _, _, h => by cases h
  | _ :: rest, 0, _, v, _ => ⟨v :: rest, rfl⟩
  | hd :: rest, i + 1, x, v, h => by
    let ⟨ys, h_ys⟩ := setElem?_some_of_getElem? rest i x v h
    exact ⟨hd :: ys, by dsimp only [MirSemantics.setElem?]; rw [h_ys]⟩

private theorem setElem?_setElem?_same {α : Type} :
    ∀ (xs : List α) (i : Nat) (v₁ v₂ : α) (ys : List α),
      MirSemantics.setElem? xs i v₁ = some ys →
      MirSemantics.setElem? ys i v₂ = MirSemantics.setElem? xs i v₂
  | [], _, _, _, _, h => by cases h
  | _ :: rest, 0, _, v₂, ys, h => by injection h with h_eq; subst h_eq; rfl
  | hd :: rest, i + 1, v₁, v₂, ys, h => by
    dsimp only [MirSemantics.setElem?] at h
    cases h_r : MirSemantics.setElem? rest i v₁ with
    | none => rw [h_r] at h; cases h
    | some rs =>
      rw [h_r] at h; injection h with h_eq; subst h_eq
      dsimp only [MirSemantics.setElem?]
      rw [setElem?_setElem?_same rest i v₁ v₂ rs h_r]

private theorem setElem?_getElem?_eq {α : Type} :
    ∀ (xs : List α) (i j : Nat) (v : α) (ys : List α),
      MirSemantics.setElem? xs i v = some ys →
      MirSemantics.getElem? ys j =
        if j == i then some v else MirSemantics.getElem? xs j
  | [], _, _, _, _, h => by cases h
  | _ :: _, 0, 0, v, ys, h => by injection h with h_eq; subst h_eq; rfl
  | _ :: _, 0, _ + 1, v, ys, h => by injection h with h_eq; subst h_eq; rfl
  | hd :: rest, i + 1, 0, v, ys, h => by
    dsimp only [MirSemantics.setElem?] at h
    cases h_r : MirSemantics.setElem? rest i v with
    | none => rw [h_r] at h; cases h
    | some rs => rw [h_r] at h; injection h with h_eq; subst h_eq; rfl
  | hd :: rest, i + 1, j + 1, v, ys, h => by
    dsimp only [MirSemantics.setElem?] at h
    cases h_r : MirSemantics.setElem? rest i v with
    | none => rw [h_r] at h; cases h
    | some rs =>
      rw [h_r] at h; injection h with h_eq; subst h_eq
      dsimp only [MirSemantics.getElem?]
      rw [setElem?_getElem?_eq rest i j v rs h_r]
      have h_beq : (j + 1 == i + 1) = (j == i) := by
        cases h_ji : (j == i)
        · have hjne : j ≠ i := fun heq => by subst heq; simp at h_ji
          exact beq_false_of_ne (fun h => hjne (Nat.succ.inj h))
        · have hjeq : j = i := eq_of_beq h_ji
          subst hjeq; exact beq_self_eq_true _
      rw [h_beq]

private theorem writePlace_liveUninitSlot_ok (slots : List LocalSlot) (amem : MemoryState)
    (id : LocalId) (ty : MirTy) (v : Val)
    (h_sl : MirSemantics.getElem? slots id = some (liveUninitSlot ty))
    (h_cv : checkVal v ty = true) :
    writePlace slots amem id ty v =
      match MirSemantics.setElem? slots id (.immediate (some v)) with
      | some slots' => .ok (slots', amem)
      | none => .error .unsupported := by
  dsimp only [writePlace]
  have h_not : (!checkVal v ty) = false := by rw [h_cv]; rfl
  rw [h_not, ite_false_eq, h_sl]
  cases ty <;> dsimp only [liveUninitSlot] <;>
    first
    | rfl
    | (cases h_z : isZstEnumTy _ <;>
        first
        | (rw [ite_false_eq]; rfl)
        | (rw [ite_true_eq]; rfl))

private theorem getElem?_cacheTouch_eq :
    ∀ (cache : List Bool) (id k : Nat) (b0 b1 : Bool),
      MirSemantics.getElem? cache k = some b0 →
      MirSemantics.getElem? (cacheTouch cache id) k = some b1 →
      b1 = (b0 || Nat.beq id k)
  | [], _, _, _, _, h0, _ => by cases h0
  | _ :: _, 0, 0, _, _, h0, h1 => by
    dsimp only [cacheTouch, MirSemantics.getElem?] at h0 h1
    injection h0 with hb0; injection h1 with hb1; subst hb0; subst hb1
    simp [Nat.beq]
  | _ :: _, 0, _ + 1, _, _, h0, h1 => by
    dsimp only [cacheTouch, MirSemantics.getElem?] at h0 h1
    rw [h0] at h1; injection h1 with heq; subst heq; simp [Nat.beq]
  | _ :: _, _ + 1, 0, _, _, h0, h1 => by
    dsimp only [cacheTouch, MirSemantics.getElem?] at h0 h1
    rw [h0] at h1; injection h1 with heq; subst heq; simp [Nat.beq]
  | _ :: rest, id + 1, k + 1, b0, b1, h0, h1 =>
    getElem?_cacheTouch_eq rest id k b0 b1 h0 h1

private theorem getElem?_foldl_operandCacheTouch :
    ∀ (opnds : List Operand) (cache : List Bool) (k : Nat) (b0 b1 : Bool),
      MirSemantics.getElem? cache k = some b0 →
      MirSemantics.getElem? (opnds.foldl operandCacheTouch cache) k = some b1 →
      b1 = (b0 || opnds.any (fun op => operandTouchesLocal op k))
  | [], _, _, _, _, h0, h1 => by
    dsimp only [List.foldl] at h1
    rw [h0] at h1; injection h1 with heq; subst heq; simp
  | op :: rest, cache, k, b0, b1, h0, h1 => by
    dsimp only [List.foldl] at h1
    have h_len_eq : (operandCacheTouch cache op).length = cache.length := operandCacheTouch_length _ _
    have hk_lt : k < cache.length := mirGetElem?_lt_of_some h0
    let ⟨bm, hbm⟩ := mirGetElem?_some_of_lt (Nat.lt_of_lt_of_eq hk_lt h_len_eq.symm)
    have h_ih := getElem?_foldl_operandCacheTouch rest (operandCacheTouch cache op) k bm b1 hbm h1
    have h_step : bm = (b0 || operandTouchesLocal op k) := by
      cases op with
      | copy p | move p => exact getElem?_cacheTouch_eq cache p.localId k b0 bm h0 hbm
      | constant _ =>
        dsimp only [operandCacheTouch] at hbm
        rw [h0] at hbm; injection hbm with heq; subst heq; simp [operandTouchesLocal]
    rw [h_ih, h_step]
    simp [List.any_cons, Bool.or_assoc]

private theorem operandCacheTouch_length_foldl :
    ∀ (opnds : List Operand) (cache : List Bool),
      (opnds.foldl operandCacheTouch cache).length = cache.length
  | [], _ => rfl
  | op :: rest, cache => by
    dsimp only [List.foldl]
    rw [operandCacheTouch_length_foldl rest _, operandCacheTouch_length]

private theorem updateMiriLocalsLoop_eq_liftLocalsCached (types : List MirTy) (touched : Nat → Bool) :
    ∀ (idx : Nat) (tys : List MirTy) (oldSlots newSlots : List LocalSlot)
      (oldCache newCache : List Bool),
      oldSlots.length = tys.length →
      oldCache.length = tys.length →
      newCache.length = tys.length →
      (∀ (j : Nat) (b0 b1 : Bool),
        MirSemantics.getElem? oldCache j = some b0 →
        MirSemantics.getElem? newCache j = some b1 →
        b1 = (b0 || touched (idx + j))) →
      updateMiriLocalsLoop types touched idx tys newSlots
          (liftLocalsCached types tys oldSlots oldCache) =
        liftLocalsCached types tys newSlots newCache
  | _, [], [], _, [], [], _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, h, _, _, _ => by cases h
  | _, [], [], _, _ :: _, _, _, h, _, _ => by cases h
  | _, [], [], _, [], _ :: _, _, _, h, _ => by cases h
  | _, _ :: _, [], _, _, _, h, _, _, _ => by cases h
  | _, _ :: _, _ :: _, _, [], _, _, h, _, _ => by cases h
  | _, _ :: _, _ :: _, _, _ :: _, [], _, _, h, _ => by cases h
  | idx, ty :: tys, oldS :: oldSs, [], oldB :: oldBs, newB :: newBs, _, _, _, _ => rfl
  | idx, ty :: tys, oldS :: oldSs, newS :: newSs, oldB :: oldBs, newB :: newBs,
      h1, h2, h3, h_pt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
    dsimp only [liftLocalsCached, updateMiriLocalsLoop]
    have h_is : (refLocalStateOfSlotWithCache types ty oldS oldB).layout.isSome = oldB := by
      cases oldB <;> rfl
    have h_b0 : newB = (oldB || touched (idx + 0)) := h_pt 0 oldB newB rfl rfl
    rw [Nat.add_zero] at h_b0
    rw [h_is, ← h_b0]
    apply congrArg (List.cons _)
    apply updateMiriLocalsLoop_eq_liftLocalsCached types touched (idx + 1) tys oldSs newSs oldBs newBs h1 h2 h3
    intro j b0 b1 hb0 hb1
    have this := h_pt (j + 1) b0 b1 hb0 hb1
    rw [Nat.add_comm j 1, ← Nat.add_assoc] at this
    exact this

private theorem decodePlace_id_empty {ts : List MirTy} {rp : RefPlace} {p : Place}
    (h : decodePlace ts rp = some p) :
    p.localId = rp.localId ∧ p.projection.isEmpty = rp.projection.isEmpty := by
  dsimp only [decodePlace] at h
  cases h_m : mapOption (decodeProjElem ts) rp.projection with
  | none => rw [h_m] at h; cases h
  | some xs =>
    rw [h_m] at h
    injection h with h_eq
    subst h_eq
    refine ⟨rfl, ?_⟩
    cases h_rp : rp.projection with
    | nil =>
      rw [h_rp] at h_m
      injection h_m with hx
      subst hx
      rfl
    | cons pe rest =>
      rw [h_rp] at h_m
      dsimp only [mapOption, optMap2] at h_m
      cases h1 : decodeProjElem ts pe with
      | none => rw [h1] at h_m; cases h_m
      | some y =>
        rw [h1] at h_m
        cases h2 : mapOption (decodeProjElem ts) rest with
        | none => rw [h2] at h_m; cases h_m
        | some ys => rw [h2] at h_m; injection h_m with hx; subst hx; rfl

private theorem mapOption_decodePlace_refMovePlaceList {ts : List MirTy} :
    ∀ {rargs : List RefOperand} {args : List Operand},
      mapOption (decodeOperand ts) rargs = some args →
      mapOption (decodePlace ts) (refMovePlaceList rargs) = some (movePlaceList args)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by
    dsimp only [mapOption, optMap2] at h
    cases h_op : decodeOperand ts _ with
    | none => rw [h_op] at h; cases h
    | some _ =>
      rw [h_op] at h
      cases h_rest : mapOption (decodeOperand ts) _ <;> rw [h_rest] at h <;> cases h
  | ro :: rrest, op :: rest, h => by
    dsimp only [mapOption, optMap2] at h
    cases h1 : decodeOperand ts ro with
    | none => rw [h1] at h; cases h
    | some op' =>
      rw [h1] at h
      cases h2 : mapOption (decodeOperand ts) rrest with
      | none => rw [h2] at h; cases h
      | some rest' =>
        rw [h2] at h
        injection h with h_eq
        injection h_eq with h_o h_r
        subst h_o; subst h_r
        have ih := mapOption_decodePlace_refMovePlaceList h2
        cases ro with
        | copy rp =>
          dsimp only [decodeOperand, optMap] at h1
          cases h_p : decodePlace ts rp with
          | none => rw [h_p] at h1; cases h1
          | some p => rw [h_p] at h1; injection h1 with hop; subst hop; exact ih
        | move rp =>
          dsimp only [decodeOperand, optMap] at h1
          cases h_p : decodePlace ts rp with
          | none => rw [h_p] at h1; cases h1
          | some p =>
            rw [h_p] at h1; injection h1 with hop; subst hop
            dsimp only [refMovePlaceList, movePlaceList, mapOption, optMap2]
            rw [h_p, ih]
        | constant rc =>
          dsimp only [decodeOperand, optMap] at h1
          cases h_t : MirSemantics.getElem? ts rc.ty with
          | none => rw [h_t] at h1; cases h1
          | some ty => rw [h_t] at h1; injection h1 with hop; subst hop; exact ih

private theorem refNatListContains_eq_natListContains (x : Nat) :
    ∀ (ys : List Nat), refNatListContains x ys = natListContains x ys
  | [] => rfl
  | y :: ys => by
    dsimp only [refNatListContains, natListContains]
    rw [refNatListContains_eq_natListContains x ys]

private theorem refPlacesDisjointAux_eq_placesDisjointAux {ts : List MirTy} :
    ∀ (seen : List LocalId) (rps : List RefPlace) (ps : List Place),
      mapOption (decodePlace ts) rps = some ps →
      refPlacesDisjointAux seen rps = placesDisjointAux seen ps
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by
    dsimp only [mapOption, optMap2] at h
    cases h1 : decodePlace ts _ with
    | none => rw [h1] at h; cases h
    | some _ => rw [h1] at h; cases h2 : mapOption (decodePlace ts) _ <;> rw [h2] at h <;> cases h
  | seen, rp :: rrest, p :: prest, h => by
    dsimp only [mapOption, optMap2] at h
    cases h1 : decodePlace ts rp with
    | none => rw [h1] at h; cases h
    | some p' =>
      rw [h1] at h
      cases h2 : mapOption (decodePlace ts) rrest with
      | none => rw [h2] at h; cases h
      | some prest' =>
        rw [h2] at h; injection h with h_eq; injection h_eq with hp hpr
        subst hp; subst hpr
        let ⟨h_id, h_emp⟩ := decodePlace_id_empty h1
        dsimp only [refPlacesDisjointAux, placesDisjointAux]
        rw [h_id, h_emp, refNatListContains_eq_natListContains,
          refPlacesDisjointAux_eq_placesDisjointAux (rp.localId :: seen) rrest prest' h2]

private theorem mapOption_append {α β : Type} (f : α → Option β) :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      mapOption f xs₁ = some ys₁ →
      mapOption f xs₂ = some ys₂ →
      mapOption f (xs₁ ++ xs₂) = some (ys₁ ++ ys₂)
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ => by cases h1
  | x :: xs, xs₂, ys₁, ys₂, h1, h2 => by
    dsimp only [mapOption, optMap2] at h1
    cases h_fx : f x with
    | none => rw [h_fx] at h1; cases h1
    | some y =>
      rw [h_fx] at h1
      cases h_rest : mapOption f xs with
      | none => rw [h_rest] at h1; cases h1
      | some ys =>
        rw [h_rest] at h1; injection h1 with h_eq; subst h_eq
        dsimp only [List.cons_append, mapOption, optMap2]
        rw [h_fx, mapOption_append f h_rest h2]

private theorem refMoveDefinitelyDisjoint_eq_moveDefinitelyDisjoint {ts : List MirTy}
    {rargs : List RefOperand} {args : List Operand} {rdst : RefPlace} {dst : Place}
    (h_args : mapOption (decodeOperand ts) rargs = some args)
    (h_dst : decodePlace ts rdst = some dst) :
    refMoveDefinitelyDisjoint rargs rdst = moveDefinitelyDisjoint args dst := by
  dsimp only [refMoveDefinitelyDisjoint, moveDefinitelyDisjoint]
  have h_mp := mapOption_decodePlace_refMovePlaceList h_args
  have h_one : mapOption (decodePlace ts) [rdst] = some [dst] := by
    dsimp only [mapOption, optMap2]; rw [h_dst]
  exact refPlacesDisjointAux_eq_placesDisjointAux [] (refMovePlaceList rargs ++ [rdst])
    (movePlaceList args ++ [dst]) (mapOption_append (decodePlace ts) h_mp h_one)

private def miriAtMirror {S A : Type} (values : Array A) (index : Nat) (message : String) :
    Miri.Interpreter.CallM S A :=
  match values[index]? with
  | none => throw (.invalidProgram message)
  | some value => pure value

private def miriSetSpanMirror
    {P S C E Other Extern FnABI ArgABI : Type}
    (calls : Miri.Interpreter.CallHooks P S C E Other Extern FnABI ArgABI)
    (span : Miri.MIR.SpanRef) : Miri.Interpreter.CallM S Unit :=
  EStateM.bind calls.getFrame fun frame =>
    calls.setFrame { frame with location := .unwinding span }

private theorem eStateM_bind_assoc_fn {ε σ α β γ : Type} (m : EStateM ε σ α)
    (f : α → EStateM ε σ β) (g : β → EStateM ε σ γ) :
    EStateM.bind (EStateM.bind m f) g = EStateM.bind m (fun a => EStateM.bind (f a) g) :=
  funext (fun st => eStateM_bind_assoc m f g st)

private noncomputable def initFrameSimpleLoop
    {P S C E Other Extern FnABI ArgABI : Type}
    (calls : Miri.Interpreter.CallHooks P S C E Other Extern FnABI ArgABI) (c : C)
    (loadedBody : Miri.MIR.Body) (args : Array (Miri.Interpreter.FnArg P))
    (callerAbis calleeAbis : Array ArgABI)
    (range : List Nat) (acc : Nat × Nat) : Miri.Interpreter.CallM S (Nat × Nat) :=
  forIn range acc fun zeroIndex __s =>
    let localId := zeroIndex + 1
    EStateM.bind (calls.localSpan loadedBody localId) fun span =>
    EStateM.bind (miriSetSpanMirror calls span) fun _ =>
    EStateM.bind (calls.localLayout c localId) fun layout =>
    EStateM.bind (miriAtMirror calleeAbis __s.snd "missing callee ABI") fun calleeAbi =>
    EStateM.bind (match args[__s.fst]? with
      | none => throw (.undefinedBehavior "calling a function with fewer arguments than it requires")
      | some arg => pure arg) fun caller =>
    EStateM.bind (miriAtMirror callerAbis __s.fst "missing caller ABI") fun callerAbi =>
    EStateM.bind (Miri.Interpreter.Call.passArgument calls c caller callerAbi calleeAbi __s.snd ⟨localId, Array.empty⟩ layout.ty false) fun _ =>
    pure (ForInStep.yield (__s.fst + 1, __s.snd + 1))

private theorem passArgument_single_ref_eq (rp : RefProg) (c : Choice)
    (calleeCtx : SimFrameCtx) (calleeRbody : RefBody) (calleeBody : Body)
    (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (zeroIndex : Nat) (paramTy : MirTy) (optVal : Option Val) (calleeIndex : Nat)
    (h_cbdec : decodeBody rp.types calleeRbody = some calleeBody)
    (h_c_len : cache.length = calleeBody.locals.length)
    (h_inv : SlotsMatchTys calleeBody.locals slots)
    (h_supp : calleeBody.locals.all isSupportedScalarOrUnitTy = true)
    (h_loc_ty : MirSemantics.getElem? calleeBody.locals (zeroIndex + 1) = some paramTy)
    (h_sm : SlotMatchesTy paramTy (.immediate optVal)) :
    let st := mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    let caller : Miri.Interpreter.FnArg Miri.Memory.Provenance :=
      .Copy ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩
    let abi : Miri.ABI.ArgAbi Miri.MIR.TyId :=
      { layout := refLocalLayoutForTy rp.types paramTy, mode := .Direct Miri.ABI.ArgAttributes.new }
    match optVal with
    | none =>
      ∃ err st',
        Miri.Interpreter.Call.passArgument calls c caller abi abi calleeIndex
          ⟨zeroIndex + 1, Array.empty⟩ (tyIdFor rp.types paramTy) false st = .error err st' ∧
        stepErrorFaultKind err = some .undefined
    | some v =>
      ∃ slots',
        MirSemantics.setElem? slots (zeroIndex + 1) (.immediate (some v)) = some slots' ∧
        SlotsMatchTys calleeBody.locals slots' ∧
        Miri.Interpreter.Call.passArgument calls c caller abi abi calleeIndex
          ⟨zeroIndex + 1, Array.empty⟩ (tyIdFor rp.types paramTy) false st =
          .ok () (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots'
            (cacheTouch cache (zeroIndex + 1)) mem ctrl cm) := by
  intro st calls caller abi
  have h_locs : decodeLocalTys rp.types calleeRbody.locals = some calleeBody.locals := by
    dsimp only [decodeBody] at h_cbdec
    cases h_l : decodeLocalTys rp.types calleeRbody.locals with
    | none => rw [h_l] at h_cbdec; cases h_cbdec
    | some ls =>
      rw [h_l] at h_cbdec
      cases h_b : mapOption (decodeBasicBlock rp.types) calleeRbody.basicBlocks with
      | none => rw [h_b] at h_cbdec; cases h_cbdec
      | some bs =>
        rw [h_b] at h_cbdec
        cases h_vts : mapOption (decodeVTableDesc rp.types) calleeRbody.vtables with
        | none => rw [h_vts] at h_cbdec; cases h_cbdec
        | some _ => rw [h_vts] at h_cbdec; injection h_cbdec with hb; subst hb; rfl
  have h_res : resolveTy rp.types (tyIdFor rp.types paramTy) = some paramTy :=
    resolveTy_tyIdFor_of_decode rp.types h_locs h_loc_ty
  have h_pt_supp : isSupportedScalarOrUnitTy paramTy = true :=
    list_all_mirGetElem? h_supp h_loc_ty
  have h_c_lt : zeroIndex + 1 < cache.length := by
    rw [h_c_len]; exact mirGetElem?_lt_of_some h_loc_ty
  let ⟨b_old, h_cb⟩ := mirGetElem?_some_of_lt h_c_lt
  have h_s_lt : zeroIndex + 1 < slots.length := by
    rw [SlotsMatchTys.length_eq h_inv]; exact mirGetElem?_lt_of_some h_loc_ty
  let ⟨slot_old, h_sl⟩ := mirGetElem?_some_of_lt h_s_lt
  let ⟨slots1, h_set1⟩ := setElem?_some_of_getElem? slots (zeroIndex + 1) slot_old
    (liveUninitSlot paramTy) h_sl
  have h_inv1 : SlotsMatchTys calleeBody.locals slots1 :=
    SlotsMatchTys.setElem? h_inv h_loc_ty (slotMatchesTy_liveUninitSlot paramTy) h_set1
  have h_sl1 : MirSemantics.getElem? slots1 (zeroIndex + 1) = some (liveUninitSlot paramTy) := by
    have := setElem?_getElem?_eq slots (zeroIndex + 1) (zeroIndex + 1) (liveUninitSlot paramTy) slots1 h_set1
    simp at this
    exact this
  have h_sd := storageLiveDyn_ref_eq rp calleeCtx calleeRbody calleeBody 0 0 slots cache mem ctrl cm
    (zeroIndex + 1) h_cbdec h_c_len h_inv
  rw [h_loc_ty] at h_sd; dsimp only at h_sd
  rw [h_set1] at h_sd; dsimp only at h_sd
  have h_ep := callHooks_evalPlace_local_ok rp c calleeCtx calleeRbody 0 0 calleeBody.locals
    slots1 cache mem ctrl cm (zeroIndex + 1) false paramTy (liveUninitSlot paramTy)
    h_locs h_c_len h_loc_ty h_sl1
  have h_c1_len : (cacheTouch cache (zeroIndex + 1)).length = calleeBody.locals.length := by
    rw [cacheTouch_length, h_c_len]
  have h_c1_self : MirSemantics.getElem? (cacheTouch cache (zeroIndex + 1)) (zeroIndex + 1) = some true :=
    getElem?_cacheTouch_self h_cb
  have h_cp := copyRuntimePlace_imm_to_local_transmute rp c calleeCtx calleeRbody 0 0
    calleeBody.locals slots1 (cacheTouch cache (zeroIndex + 1)) entryMemory mem ctrl cm
    (zeroIndex + 1) paramTy paramTy optVal (liveUninitSlot paramTy)
    h_loc_ty h_sl1 h_c1_self h_res h_res h_pt_supp h_inv1 h_sm (MirTy.beq_refl paramTy)
  have h_pa_pre :
      Miri.Interpreter.Call.passArgument calls c caller abi abi calleeIndex
          ⟨zeroIndex + 1, Array.empty⟩ (tyIdFor rp.types paramTy) false st =
        EStateM.bind
          (calls.copyAllowTransmute c
            ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩
            (⟨.local calleeCtx.below.size (zeroIndex + 1) none (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0),
              refLocalLayoutForTy rp.types paramTy⟩ : Miri.Interpreter.RuntimePlace Miri.Memory.Provenance).stackView)
          (fun _ => EStateM.pure ())
          (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots1
            (cacheTouch cache (zeroIndex + 1)) mem ctrl cm) := by
    dsimp only [caller, Miri.Interpreter.Call.passArgument, bind, Bind.bind, pure, Pure.pure]
    have h_ty_eq : (tyIdFor rp.types paramTy == (calls.argLayout abi).ty) = true := by
      rw [callHooks_argLayout_eq]
      exact beq_self_eq_true _
    have h_lay_eq : (caller.layout.layout == (calls.argLayout abi).layout) = true := by
      rw [callHooks_argLayout_eq]
      exact layoutData_beq_refl _
    have h_cmp : calls.checkArgumentCompat c abi abi st = .ok true st := by
      rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
        callHooks_checkArgumentCompat_eq, argAbi_beq_refl]
      rfl
    rw [h_ty_eq]
    change EStateM.bind (miriRequireMirror true "callee type does not match ABI") _ st = _
    rw [show (miriRequireMirror true "callee type does not match ABI" :
        Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit) = EStateM.pure () from rfl,
      eStateM_bind_pure]
    rw [h_lay_eq]
    change EStateM.bind (miriRequireMirror true "caller layout does not match ABI") _ st = _
    rw [show (miriRequireMirror true "caller layout does not match ABI" :
        Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit) = EStateM.pure () from rfl,
      eStateM_bind_pure, eStateM_bind_ok h_cmp, ite_true_eq]
    rw [show (!false) = true from rfl, ite_true_eq]
    change EStateM.bind (miriRequireMirror true "nonlocal destination in storage_live_dyn") _ st = _
    rw [show (miriRequireMirror true "nonlocal destination in storage_live_dyn" :
        Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit) = EStateM.pure () from rfl,
      eStateM_bind_pure]
    rw [show (!(Miri.Interpreter.OpTy.metadata ⟨.immediate (optValToMiriImm paramTy optVal),
        refLocalLayoutForTy rp.types paramTy⟩).hasMeta ||
        (refLocalLayoutForTy rp.types paramTy).ty == tyIdFor rp.types paramTy) = true from rfl]
    change EStateM.bind (miriRequireMirror true "argument metadata type mismatch") _ st = _
    rw [show (miriRequireMirror true "argument metadata type mismatch" :
        Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit) = EStateM.pure () from rfl,
      eStateM_bind_pure]
    have h_sd_call : calls.storageLiveDyn c (zeroIndex + 1) .none st =
        .ok () (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots1 cache mem ctrl cm) :=
      h_sd
    rw [show (Miri.Interpreter.OpTy.metadata ⟨.immediate (optValToMiriImm paramTy optVal),
        refLocalLayoutForTy rp.types paramTy⟩) = .none from rfl]
    rw [eStateM_bind_ok h_sd_call]
    change EStateM.bind ((Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).evalPlace c
        ⟨zeroIndex + 1, Array.empty⟩ false) _ _ = _
    rw [eStateM_bind_ok h_ep]
  rw [h_pa_pre]
  have h_cat_eq : (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).copyAllowTransmute c
      ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩
      (⟨.local calleeCtx.below.size (zeroIndex + 1) none (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0),
        refLocalLayoutForTy rp.types paramTy⟩ : Miri.Interpreter.RuntimePlace Miri.Memory.Provenance).stackView =
      Miri.Interpreter.copyRuntimePlace (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
        (refExecCfg rp).copy c
        ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩
        ⟨.local calleeCtx.below.size (zeroIndex + 1) none (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types paramTy⟩ true := rfl
  rw [h_cat_eq]
  cases optVal with
  | none =>
    rw [eStateM_bind_err h_cp.choose_spec.choose_spec.1]
    exact ⟨h_cp.choose, h_cp.choose_spec.choose, rfl, h_cp.choose_spec.choose_spec.2⟩
  | some v =>
    have h_cv : checkVal v paramTy = true := h_sm
    have h_wp := writePlace_liveUninitSlot_ok slots1 entryMemory (zeroIndex + 1) paramTy v h_sl1 h_cv
    let ⟨slots2, h_set2⟩ := setElem?_some_of_getElem? slots1 (zeroIndex + 1)
      (liveUninitSlot paramTy) (.immediate (some v)) h_sl1
    have h_set2_eq : MirSemantics.setElem? slots (zeroIndex + 1) (.immediate (some v)) = some slots2 := by
      rw [← setElem?_setElem?_same slots (zeroIndex + 1) (liveUninitSlot paramTy) (.immediate (some v)) slots1 h_set1]
      exact h_set2
    have h_inv2 : SlotsMatchTys calleeBody.locals slots2 :=
      SlotsMatchTys.setElem? h_inv1 h_loc_ty h_sm h_set2
    rw [h_set2] at h_wp
    dsimp only at h_cp
    rw [h_wp] at h_cp
    dsimp only at h_cp
    rw [eStateM_bind_ok h_cp]
    refine ⟨slots2, h_set2_eq, h_inv2, rfl⟩

private theorem mirGetElem?_eq_list_getElem? {α : Type} :
    ∀ (xs : List α) (i : Nat), MirSemantics.getElem? xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => mirGetElem?_eq_list_getElem? rest i

private theorem getElem?_take_drop_param {α : Type} :
    ∀ (xs : List α) (n i : Nat),
      i < n → n < xs.length →
      MirSemantics.getElem? (List.take n (List.drop 1 xs)) i =
        MirSemantics.getElem? xs (i + 1)
  | [], _, _, _, hn => by simp at hn
  | _ :: xs, n + 1, 0, _, hn => by
    cases xs with
    | nil => simp at hn
    | cons _ _ => rfl
  | _ :: xs, n + 1, i + 1, hi, hn => by
    cases xs with
    | nil => simp at hn
    | cons y rest =>
      dsimp only [List.drop, List.take, MirSemantics.getElem?]
      exact getElem?_take_drop_param (y :: rest) n i (Nat.lt_of_succ_lt_succ hi)
        (by dsimp only [List.length] at hn; exact Nat.lt_of_succ_lt_succ hn)

private theorem initFrameSimpleLoop_ref_eq (rp : RefProg) (c : Choice)
    (calleeCtx : SimFrameCtx) (calleeRbody : RefBody) (calleeBody : Body)
    (calleeAbi : Miri.ABI.FnAbi Miri.MIR.TyId)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (allPairs : List (MirTy × Option Val))
    (h_cbdec : decodeBody rp.types calleeRbody = some calleeBody)
    (h_supp : calleeBody.locals.all isSupportedScalarOrUnitTy = true)
    (h_c_argc : Nat.blt calleeBody.argumentCount calleeBody.locals.length = true)
    (h_loc_ovr : calleeCtx.locOverride = some (.unwinding ⟨0⟩))
    (h_abi : refFnAbiOfBody rp.types calleeRbody calleeBody.locals = .ok calleeAbi)
    (h_pairs_len : allPairs.length = calleeBody.argumentCount)
    (h_pairs_match : ∀ (j : Nat) (ty : MirTy) (ov : Option Val),
      MirSemantics.getElem? allPairs j = some (ty, ov) →
      MirSemantics.getElem? calleeBody.locals (j + 1) = some ty ∧ SlotMatchesTy ty (.immediate ov)) :
    ∀ (count idx : Nat) (remPairs : List (MirTy × Option Val))
      (slots : List LocalSlot) (cache : List Bool),
      idx + count = calleeBody.argumentCount →
      allPairs.drop idx = remPairs →
      SlotsMatchTys calleeBody.locals slots →
      cache.length = calleeBody.locals.length →
      let st := mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm
      let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
      let argsArr : Array (Miri.Interpreter.FnArg Miri.Memory.Provenance) :=
        ⟨allPairs.map (fun (ty, ov) =>
          Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩
      let loop := initFrameSimpleLoop calls c (toMiriBody rp.types calleeRbody) argsArr
        calleeAbi.args calleeAbi.args (List.range' idx count 1) (idx, idx) st
      match allSomeVals remPairs with
      | none =>
        ∃ err st', loop = .error err st' ∧ stepErrorFaultKind err = some .undefined
      | some remVals =>
        ∃ slots' cache',
          SlotsMatchTys calleeBody.locals slots' ∧
          cache'.length = calleeBody.locals.length ∧
          (∀ (k : Nat),
            (idx + 1 ≤ k ∧ k < idx + 1 + count →
              ∃ v, MirSemantics.getElem? remVals (k - (idx + 1)) = some v ∧
                MirSemantics.getElem? slots' k = some (.immediate (some v)) ∧
                MirSemantics.getElem? cache' k = some true) ∧
            (¬ (idx + 1 ≤ k ∧ k < idx + 1 + count) →
              MirSemantics.getElem? slots' k = MirSemantics.getElem? slots k ∧
              MirSemantics.getElem? cache' k = MirSemantics.getElem? cache k)) ∧
          loop = .ok (calleeBody.argumentCount, calleeBody.argumentCount)
            (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots' cache' mem ctrl cm)
  | 0, idx, remPairs, slots, cache, h_sum, h_drop, h_inv, h_c_len => by
    rw [Nat.add_zero] at h_sum
    have h_ge : allPairs.length ≤ idx := Nat.le_of_eq (h_pairs_len.trans h_sum.symm)
    have h_nil : remPairs = [] := by rw [← h_drop]; exact List.drop_of_length_le h_ge
    subst h_nil
    dsimp only
    rw [allSomeVals_nil]
    refine ⟨slots, cache, h_inv, h_c_len,
      fun _ => ⟨fun h => False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h.1 h.2)), fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
    dsimp only [initFrameSimpleLoop, List.range']
    rw [List.forIn_nil]
    rw [h_sum]
    rfl
  | count + 1, idx, remPairs, slots, cache, h_sum, h_drop, h_inv, h_c_len => by
    have h_idx_lt : idx < allPairs.length := by
      rw [h_pairs_len, ← h_sum, ← Nat.add_assoc]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos count)
    let ⟨p0, hp0⟩ := mirGetElem?_some_of_lt h_idx_lt
    cases p0 with
    | mk paramTy optVal =>
      have h_drop_cons : allPairs.drop idx = (paramTy, optVal) :: allPairs.drop (idx + 1) :=
        list_drop_eq_getElem?_cons ((mirGetElem?_eq_list_getElem? allPairs idx).symm.trans hp0)
      have h_rem : remPairs = (paramTy, optVal) :: allPairs.drop (idx + 1) :=
        h_drop.symm.trans h_drop_cons
      subst h_rem
      let ⟨h_loc_ty, h_sm⟩ := h_pairs_match idx paramTy optVal hp0
      have h_c_lt : idx + 1 < cache.length := by rw [h_c_len]; exact mirGetElem?_lt_of_some h_loc_ty
      let ⟨b_old, h_cb⟩ := mirGetElem?_some_of_lt h_c_lt
      have h_s_lt : idx + 1 < slots.length := by
        rw [SlotsMatchTys.length_eq h_inv]; exact mirGetElem?_lt_of_some h_loc_ty
      let ⟨slot_old, h_sl⟩ := mirGetElem?_some_of_lt h_s_lt
      have h_locs : decodeLocalTys rp.types calleeRbody.locals = some calleeBody.locals := by
        dsimp only [decodeBody] at h_cbdec
        cases h_l : decodeLocalTys rp.types calleeRbody.locals with
        | none => rw [h_l] at h_cbdec; cases h_cbdec
        | some ls =>
          rw [h_l] at h_cbdec
          cases h_b : mapOption (decodeBasicBlock rp.types) calleeRbody.basicBlocks with
          | none => rw [h_b] at h_cbdec; cases h_cbdec
          | some bs =>
            rw [h_b] at h_cbdec
            cases h_vts : mapOption (decodeVTableDesc rp.types) calleeRbody.vtables with
            | none => rw [h_vts] at h_cbdec; cases h_cbdec
            | some _ => rw [h_vts] at h_cbdec; injection h_cbdec with hb; subst hb; rfl
      have h_st_span :
          (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).localSpan
              (toMiriBody rp.types calleeRbody) (idx + 1)
              (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm) =
            .ok { id := 0 }
              (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm) :=
        callHooks_localSpan_eq rp _ _ _
      have h_set_span :
          miriSetSpanMirror (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits)
              { id := 0 }
              (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm) =
            .ok () (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm) := by
        dsimp only [miriSetSpanMirror, bind, Bind.bind]
        have h_gf :
            (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).getFrame
                (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm) =
              .ok (mkGenSimFrame rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache)
                (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm) :=
          currentFrame_mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm
        rw [eStateM_bind_ok h_gf]
        have h_fr_eq :
            let fr := mkGenSimFrame rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache
            ({ fr with location := .unwinding { id := 0 } } :
              Miri.Interpreter.Frame Miri.Memory.Provenance Miri.Interpreter.LocalLayout
                Miri.Interpreter.MachineHooks.FrameExtra) = fr := by
          dsimp only [mkGenSimFrame]
          rw [h_loc_ovr]
        rw [h_fr_eq]
        exact setCurrentFrame_mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots slots cache cache mem ctrl cm
      have h_lay := placeMachine_layoutLocal_ok rp c calleeCtx calleeRbody 0 0 calleeBody.locals
        slots cache mem ctrl cm (idx + 1) paramTy slot_old h_locs h_c_len h_loc_ty h_sl
      have h_c1_len : (cacheTouch cache (idx + 1)).length = calleeBody.locals.length := by
        rw [cacheTouch_length, h_c_len]
      have h_abi_get :
          calleeAbi.args[idx]? =
            some ({
              layout := refLocalLayoutForTy rp.types paramTy
              mode := .Direct Miri.ABI.ArgAttributes.new } : Miri.ABI.ArgAbi Miri.MIR.TyId) := by
        dsimp only [refFnAbiOfBody] at h_abi
        have h_arg_lt : calleeBody.argumentCount < calleeBody.locals.length := nat_lt_of_blt_eq_true h_c_argc
        have h_rarg_eq : calleeRbody.argumentCount = calleeBody.argumentCount := by
          dsimp only [decodeBody] at h_cbdec
          cases h_l : decodeLocalTys rp.types calleeRbody.locals with
          | none => rw [h_l] at h_cbdec; cases h_cbdec
          | some ls =>
            rw [h_l] at h_cbdec
            cases h_b : mapOption (decodeBasicBlock rp.types) calleeRbody.basicBlocks with
            | none => rw [h_b] at h_cbdec; cases h_cbdec
            | some bs =>
              rw [h_b] at h_cbdec
              cases h_vts : mapOption (decodeVTableDesc rp.types) calleeRbody.vtables with
              | none => rw [h_vts] at h_cbdec; cases h_cbdec
              | some _ => rw [h_vts] at h_cbdec; injection h_cbdec with hb; subst hb; rfl
        have h_td_len : ((calleeBody.locals.drop 1).take calleeRbody.argumentCount).length =
            calleeRbody.argumentCount := by
          rw [h_rarg_eq, List.length_take, List.length_drop]
          exact Nat.min_eq_left (Nat.le_sub_one_of_lt h_arg_lt)
        have h_td_ne : (((calleeBody.locals.drop 1).take calleeRbody.argumentCount).length !=
            calleeRbody.argumentCount) = false := by
          rw [h_td_len]; simp
        rw [h_td_ne] at h_abi
        rw [ite_false_eq] at h_abi
        cases h_g0 : MirSemantics.getElem? calleeBody.locals 0 with
        | none =>
          exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h_arg_lt)
            (mirGetElem?_ge_of_none h_g0))
        | some retTy =>
          rw [h_g0] at h_abi
          dsimp only at h_abi
          injection h_abi with h_fa
          rw [← h_fa]
          have h_idx_argc : idx < calleeBody.argumentCount := by
            rw [← h_sum, ← Nat.add_assoc]
            exact Nat.lt_add_of_pos_right (Nat.succ_pos count)
          have h_p_get : MirSemantics.getElem?
              ((calleeBody.locals.drop 1).take calleeRbody.argumentCount) idx = some paramTy := by
            rw [h_rarg_eq, getElem?_take_drop_param calleeBody.locals calleeBody.argumentCount idx
              h_idx_argc h_arg_lt]
            exact h_loc_ty
          rw [array_getElem?_eq_mirGetElem?, mirGetElem?_map, h_p_get]
          rfl
      have h_arr_get :
          (⟨allPairs.map (fun (ty, ov) =>
              Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩ :
              Array (Miri.Interpreter.FnArg Miri.Memory.Provenance))[idx]? =
            some (.Copy ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩) := by
        simp [List.getElem?_map, (mirGetElem?_eq_list_getElem? allPairs idx).symm.trans hp0]
      let st := mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots cache mem ctrl cm
      let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
      let argsArr : Array (Miri.Interpreter.FnArg Miri.Memory.Provenance) :=
        ⟨allPairs.map (fun (ty, ov) =>
          Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩
      have h_step_pre :
          initFrameSimpleLoop calls c (toMiriBody rp.types calleeRbody) argsArr
              calleeAbi.args calleeAbi.args (List.range' idx (count + 1) 1) (idx, idx) st =
            EStateM.bind
              (Miri.Interpreter.Call.passArgument calls c
                (.Copy ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩)
                ({ layout := refLocalLayoutForTy rp.types paramTy,
                   mode := .Direct Miri.ABI.ArgAttributes.new } : Miri.ABI.ArgAbi Miri.MIR.TyId)
                ({ layout := refLocalLayoutForTy rp.types paramTy,
                   mode := .Direct Miri.ABI.ArgAttributes.new } : Miri.ABI.ArgAbi Miri.MIR.TyId)
                idx ⟨idx + 1, Array.empty⟩ (tyIdFor rp.types paramTy) false)
              (fun _ =>
                initFrameSimpleLoop calls c (toMiriBody rp.types calleeRbody) argsArr
                  calleeAbi.args calleeAbi.args (List.range' (idx + 1) count 1) (idx + 1, idx + 1))
              (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals slots
                (cacheTouch cache (idx + 1)) mem ctrl cm) := by
        dsimp only [initFrameSimpleLoop, List.range']
        rw [List.forIn_cons]
        dsimp only [bind, Bind.bind, pure, Pure.pure]
        rw [eStateM_bind_assoc, eStateM_bind_ok h_st_span, eStateM_bind_assoc,
          eStateM_bind_ok h_set_span, eStateM_bind_assoc, eStateM_bind_ok h_lay]
        rw [eStateM_bind_assoc]
        rw [show miriAtMirror calleeAbi.args idx "missing callee ABI" =
            EStateM.pure ({
              layout := refLocalLayoutForTy rp.types paramTy
              mode := .Direct Miri.ABI.ArgAttributes.new } : Miri.ABI.ArgAbi Miri.MIR.TyId) from by
          dsimp only [miriAtMirror]; rw [h_abi_get]; rfl]
        rw [eStateM_bind_pure, h_arr_get]
        dsimp only
        rw [eStateM_bind_assoc, eStateM_bind_pure, eStateM_bind_assoc]
        rw [show miriAtMirror calleeAbi.args idx "missing caller ABI" =
            EStateM.pure ({
              layout := refLocalLayoutForTy rp.types paramTy
              mode := .Direct Miri.ABI.ArgAttributes.new } : Miri.ABI.ArgAbi Miri.MIR.TyId) from by
          dsimp only [miriAtMirror]; rw [h_abi_get]; rfl]
        rw [eStateM_bind_pure, eStateM_bind_assoc]
        apply congrFun (congrArg (fun fn => EStateM.bind fn _) _)
        apply congrArg (fun ty => Miri.Interpreter.Call.passArgument calls c
          (.Copy ⟨.immediate (optValToMiriImm paramTy optVal), refLocalLayoutForTy rp.types paramTy⟩)
          { layout := refLocalLayoutForTy rp.types paramTy, mode := .Direct Miri.ABI.ArgAttributes.new }
          { layout := refLocalLayoutForTy rp.types paramTy, mode := .Direct Miri.ABI.ArgAttributes.new }
          idx { localId := idx + 1, projection := Array.empty } ty false)
        rfl
      have h_pa := passArgument_single_ref_eq rp c calleeCtx calleeRbody calleeBody slots
        (cacheTouch cache (idx + 1)) mem ctrl cm idx paramTy optVal idx
        h_cbdec h_c1_len h_inv h_supp h_loc_ty h_sm
      dsimp only [calls] at h_step_pre
      dsimp only
      rw [h_step_pre]
      cases optVal with
      | none =>
        rw [allSomeVals_cons_none]
        let ⟨err, st', h_pa_err, h_fk⟩ := h_pa
        rw [eStateM_bind_err h_pa_err]
        exact ⟨err, st', rfl, h_fk⟩
      | some v =>
        let ⟨slots₁, h_set1, h_inv1, h_pa_ok⟩ := h_pa
        rw [eStateM_bind_ok h_pa_ok]
        have h_c2_len : (cacheTouch (cacheTouch cache (idx + 1)) (idx + 1)).length =
            calleeBody.locals.length := by
          rw [cacheTouch_length, h_c1_len]
        have h_ih := initFrameSimpleLoop_ref_eq rp c calleeCtx calleeRbody calleeBody calleeAbi
          mem ctrl cm allPairs h_cbdec h_supp h_c_argc h_loc_ovr h_abi h_pairs_len h_pairs_match
          count (idx + 1) (allPairs.drop (idx + 1)) slots₁
          (cacheTouch (cacheTouch cache (idx + 1)) (idx + 1))
          (by rw [Nat.add_assoc, Nat.add_comm 1 count, ← Nat.add_assoc]; exact h_sum) rfl h_inv1 h_c2_len
        rw [allSomeVals_cons_some]
        cases h_asv : allSomeVals (allPairs.drop (idx + 1)) with
        | none =>
          rw [h_asv] at h_ih
          exact h_ih
        | some restVals =>
          rw [h_asv] at h_ih
          dsimp only [Option.map]
          let ⟨slots', cache', h_inv', h_c'_len, h_pt', h_ih_ok⟩ := h_ih
          refine ⟨slots', cache', h_inv', h_c'_len, ?_, h_ih_ok⟩
          intro k
          constructor
          · intro hk
            have hk_split : k = idx + 1 ∨ (idx + 2 ≤ k ∧ k < idx + 2 + count) :=
              match Nat.eq_or_lt_of_le hk.1 with
              | Or.inl h => Or.inl h.symm
              | Or.inr h =>
                Or.inr ⟨h, by
                  rw [Nat.add_comm count 1, ← Nat.add_assoc] at hk
                  exact hk.2⟩
            cases hk_split with
            | inl hkeq =>
              subst hkeq
              have h_not : ¬ (idx + 2 ≤ idx + 1 ∧ idx + 1 < idx + 2 + count) :=
                fun h => Nat.not_succ_le_self _ h.1
              have h_pres := (h_pt' (idx + 1)).2 h_not
              refine ⟨v, by rw [Nat.sub_self]; rfl, ?_, ?_⟩
              · rw [h_pres.1]
                have h_s1 := setElem?_getElem?_eq slots (idx + 1) (idx + 1) (.immediate (some v)) slots₁ h_set1
                simp at h_s1
                exact h_s1
              · rw [h_pres.2]
                exact getElem?_cacheTouch_self (getElem?_cacheTouch_self h_cb)
            | inr hkr =>
              have h_in := (h_pt' k).1 hkr
              let ⟨w, hw, hsw, hcw⟩ := h_in
              have h_sub : k - (idx + 1) = (k - (idx + 2)) + 1 := by
                apply Nat.sub_eq_of_eq_add
                rw [Nat.add_assoc (k - (idx + 2)) 1 (idx + 1), Nat.add_comm 1 (idx + 1)]
                exact (Nat.sub_add_cancel hkr.1).symm
              rw [h_sub]
              exact ⟨w, hw, hsw, hcw⟩
          · intro h_out
            have h_not : ¬ (idx + 2 ≤ k ∧ k < idx + 2 + count) := by
              intro h
              apply h_out
              refine ⟨Nat.le_trans (Nat.le_succ _) h.1, ?_⟩
              cases h with
              | intro _ h2 =>
                change k < idx + 1 + 1 + count at h2
                rw [Nat.add_assoc (idx + 1) 1 count, Nat.add_comm 1 count] at h2
                exact h2
            have h_ne : k ≠ idx + 1 := by
              intro h_eq
              subst h_eq
              exact h_out ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos count)⟩
            have h_pres := (h_pt' k).2 h_not
            refine ⟨?_, ?_⟩
            · rw [h_pres.1]
              have h_s1 := setElem?_getElem?_eq slots (idx + 1) k (.immediate (some v)) slots₁ h_set1
              rw [beq_false_of_ne h_ne] at h_s1
              exact h_s1
            · rw [h_pres.2]
              have h_c1 : MirSemantics.getElem? (cacheTouch (cacheTouch cache (idx + 1)) (idx + 1)) k =
                  MirSemantics.getElem? cache k := by
                cases h_ck : MirSemantics.getElem? cache k with
                | none =>
                  have hk_ge : cache.length ≤ k := mirGetElem?_ge_of_none h_ck
                  rw [mirGetElem?_none_of_ge (by rw [cacheTouch_length, cacheTouch_length]; exact hk_ge)]
                | some bk =>
                  have h_lt1 : k < (cacheTouch cache (idx + 1)).length := by
                    rw [cacheTouch_length]; exact mirGetElem?_lt_of_some h_ck
                  have h_lt2 : k < (cacheTouch (cacheTouch cache (idx + 1)) (idx + 1)).length := by
                    rw [cacheTouch_length, cacheTouch_length]; exact mirGetElem?_lt_of_some h_ck
                  let ⟨bm, hbm⟩ := mirGetElem?_some_of_lt h_lt1
                  let ⟨b2, hb2⟩ := mirGetElem?_some_of_lt h_lt2
                  have he1 := getElem?_cacheTouch_eq cache (idx + 1) k bk bm h_ck hbm
                  have he2 := getElem?_cacheTouch_eq (cacheTouch cache (idx + 1)) (idx + 1) k bm b2 hbm hb2
                  have hb_ne : Nat.beq (idx + 1) k = false := by
                    cases h : Nat.beq (idx + 1) k with
                    | false => rfl
                    | true => exact absurd (Nat.eq_of_beq_eq_true h) (Ne.symm h_ne)
                  rw [hb_ne, Bool.or_false] at he1 he2
                  subst he2; subst he1; exact hb2
              exact h_c1

private theorem getElem?_calleeInitCacheLoop_ext (argCount : Nat) (tys : List MirTy)
    (cache : List Bool) (h_len : cache.length = tys.length)
    (h_pt : ∀ (k : Nat) (ty : MirTy), MirSemantics.getElem? tys k = some ty →
      MirSemantics.getElem? cache k = some (!Nat.beq k 0 && Nat.ble k argCount)) :
    cache = calleeInitCacheLoop argCount 0 tys := by
  apply List.ext_getElem?
  intro k
  cases h_ty : MirSemantics.getElem? tys k with
  | none =>
    have h_ge : tys.length ≤ k := mirGetElem?_ge_of_none h_ty
    have h_l1 : cache.length ≤ k := by rw [h_len]; exact h_ge
    have h_l2 : (calleeInitCacheLoop argCount 0 tys).length ≤ k := by
      have : ∀ (idx : Nat) (ts : List MirTy), (calleeInitCacheLoop argCount idx ts).length = ts.length := by
        intro idx ts; induction ts generalizing idx with | nil => rfl | cons _ _ ih => simp [calleeInitCacheLoop, ih]
      rw [this 0 tys]; exact h_ge
    rw [List.getElem?_eq_none h_l1, List.getElem?_eq_none h_l2]
  | some ty =>
    have h1 := h_pt k ty h_ty
    have h2 := getElem?_calleeInitCacheLoop argCount 0 tys k ty h_ty
    rw [Nat.zero_add] at h2
    rw [← mirGetElem?_eq_list_getElem?, ← mirGetElem?_eq_list_getElem?, h1, h2]

private theorem initStackFrame_argLoop_eq (rp : RefProg) (c : Choice)
    (calleeRbody : RefBody) (calleeBody : Body)
    (calleeAbi : Miri.ABI.FnAbi Miri.MIR.TyId)
    (argsArr : Array (Miri.Interpreter.FnArg Miri.Memory.Provenance))
    (mbody : Miri.MIR.Body)
    (h_mbody : mbody = toMiriBody rp.types calleeRbody)
    (h_argc : mbody.argumentCount = calleeBody.argumentCount)
    (f : Nat → Nat × Nat →
      Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) (ForInStep (Nat × Nat)))
    (h_body : ∀ (zeroIndex : Nat) (__s : Nat × Nat),
      f zeroIndex __s =
        EStateM.bind ((Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).localSpan mbody (zeroIndex + 1)) fun span =>
        EStateM.bind (miriSetSpanMirror (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits) span) fun _ =>
        EStateM.bind ((Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).localLayout c (zeroIndex + 1)) fun layout =>
        EStateM.bind (miriAtMirror calleeAbi.args __s.snd "missing callee ABI") fun calleeAbi1 =>
        EStateM.bind (match argsArr[__s.fst]? with
          | none => throw (.undefinedBehavior "calling a function with fewer arguments than it requires")
          | some arg => EStateM.pure arg) fun caller =>
        EStateM.bind (miriAtMirror calleeAbi.args __s.fst "missing caller ABI") fun callerAbi =>
        EStateM.bind (Miri.Interpreter.Call.passArgument
            (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits) c caller callerAbi calleeAbi1 __s.snd
            ⟨zeroIndex + 1, Array.empty⟩ layout.ty false) fun _ =>
        EStateM.pure (ForInStep.yield (__s.fst + 1, __s.snd + 1))) :
    forIn ({ stop := mbody.argumentCount, step_pos := Nat.zero_lt_one } : Std.Legacy.Range) (0, 0) f =
      initFrameSimpleLoop (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits)
        c (toMiriBody rp.types calleeRbody) argsArr calleeAbi.args calleeAbi.args
        (List.range' 0 calleeBody.argumentCount 1) (0, 0) := by
  subst h_mbody
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.size, Std.Legacy.Range.step]
  rw [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, h_argc]
  dsimp only [initFrameSimpleLoop, bind, Bind.bind, pure, Pure.pure]
  apply forIn_congr_body
  intro zeroIndex __s
  rw [h_body zeroIndex __s]
  cases argsArr[__s.fst]? <;> rfl

private theorem eStateM_bind_forIn_congr_err
    {ε σ α β γ : Type}
    {r : List α} {init : β}
    {body1 body2 : α → β → EStateM ε σ (ForInStep β)}
    (h_body : ∀ x b, body1 x b = body2 x b)
    (cont : β → EStateM ε σ γ) (s : σ) {err : ε} {s' : σ}
    (h_err : (forIn r init body2) s = .error err s') :
    EStateM.bind (forIn r init body1) cont s = .error err s' := by
  have hb : body1 = body2 := funext fun x => funext fun b => h_body x b
  subst hb
  exact eStateM_bind_err h_err

private theorem eStateM_bind_forIn_congr_ok
    {ε σ α β γ : Type}
    {r : List α} {init : β}
    {body1 body2 : α → β → EStateM ε σ (ForInStep β)}
    (h_body : ∀ x b, body1 x b = body2 x b)
    (cont : β → EStateM ε σ γ) (s : σ) {res : β} {s1 : σ}
    (h_ok : (forIn r init body2) s = .ok res s1) :
    EStateM.bind (forIn r init body1) cont s = cont res s1 := by
  have hb : body1 = body2 := funext fun x => funext fun b => h_body x b
  subst hb
  exact eStateM_bind_ok h_ok

/-- `EvalRefStepEqClaim` bridge for `Call.initStackFrame`. -/
private theorem initStackFrame_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody calleeRbody : RefBody) (body calleeBody : Body)
    (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (callerSlots : List LocalSlot) (callerCache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (fnTag : Nat) (dst : Place) (dstTy : MirTy) (target : Option BasicBlockId) (unwind : UnwindAction)
    (calleeAbi : Miri.ABI.FnAbi Miri.MIR.TyId)
    (allPairs : List (MirTy × Option Val)) (optDstVal : Option Val) (bDead : Bool)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_cbdec : decodeBody rp.types calleeRbody = some calleeBody)
    (h_callee_res : refResolveCalleeBody rp fnTag = some (calleeRbody, calleeBody.locals))
    (h_abi : refFnAbiOfBody rp.types calleeRbody calleeBody.locals = .ok calleeAbi)
    (h_c_len : callerCache.length = body.locals.length)
    (h_tr : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel?)
    (h_csupp : calleeBody.locals.all isSupportedScalarOrUnitTy = true)
    (h_c_argc : Nat.blt calleeBody.argumentCount calleeBody.locals.length = true)
    (h_c_sa : storageAnnotationsInBounds calleeBody = true)
    (h_c_nb : calleeBody.basicBlocks.isEmpty = false)
    (h_dst_ty : MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (h_dst_ret : match MirSemantics.getElem? calleeBody.locals 0 with
      | some rty => dstTy.beq rty = true | none => False)
    (h_dst_slot : if bDead then MirSemantics.getElem? callerSlots dst.localId = some .dead
      else MirSemantics.getElem? callerSlots dst.localId = some (.immediate optDstVal))
    (h_pairs_len : allPairs.length = calleeBody.argumentCount)
    (h_pairs_match : ∀ (j : Nat) (ty : MirTy) (ov : Option Val),
      MirSemantics.getElem? allPairs j = some (ty, ov) →
      MirSemantics.getElem? calleeBody.locals (j + 1) = some ty ∧ SlotMatchesTy ty (.immediate ov)) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    let argsArr : Array (Miri.Interpreter.FnArg Miri.Memory.Provenance) :=
      ⟨allPairs.map (fun (ty, ov) =>
        Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩
    let loadedBody : Miri.Interpreter.LoadedBody :=
      { identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types calleeRbody }
    let destRsp : Miri.Interpreter.RuntimeStackPlace Miri.Memory.Provenance :=
      .frameLocal ctx.below.size dst.localId none (refLocalLayoutForTy rp.types dstTy)
        (.ofAllocationToken 0)
    let act := Miri.Interpreter.Call.initStackFrame calls c
      fnTag loadedBody calleeAbi argsArr false destRsp
      (.goto target (toMiriUnwindAction unwind)) st
    match bDead, allSomeVals allPairs with
    | true, _ =>
      ∃ err st', act = .error err st' ∧ stepErrorFaultKind err = some .undefined
    | false, none =>
      ∃ err st', act = .error err st' ∧ stepErrorFaultKind err = some .undefined
    | false, some argVals =>
      let callerCache' := cacheTouch callerCache dst.localId
      let oldFr := mkGenSimFrame rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache'
      let calleeCtx := SimFrameCtx.call rp.types (ctx.below.push oldFr) (some (ctx.below.size + 1))
        fnTag ctx.below.size dst.localId dstTy target
      let calleeSlots := initLocalsLoop calleeBody argVals 0 calleeBody.locals
      let calleeCache := calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals
      act = .ok () (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals
        calleeSlots calleeCache mem ctrl cm) := by
  intro st calls argsArr loadedBody destRsp act
  have h_locs : decodeLocalTys rp.types rbody.locals = some body.locals := by
    dsimp only [decodeBody] at h_bdec
    cases h_l : decodeLocalTys rp.types rbody.locals with
    | none => rw [h_l] at h_bdec; cases h_bdec
    | some ls =>
      rw [h_l] at h_bdec
      cases h_b : mapOption (decodeBasicBlock rp.types) rbody.basicBlocks with
      | none => rw [h_b] at h_bdec; cases h_bdec
      | some bs =>
        rw [h_b] at h_bdec
        cases h_vts : mapOption (decodeVTableDesc rp.types) rbody.vtables with
        | none => rw [h_vts] at h_bdec; cases h_bdec
        | some _ => rw [h_vts] at h_bdec; injection h_bdec with hb; subst hb; rfl
  have h_ret_ty_eq : MirSemantics.getElem? calleeBody.locals 0 = some dstTy := by
    cases h_r0 : MirSemantics.getElem? calleeBody.locals 0 with
    | none => rw [h_r0] at h_dst_ret; cases h_dst_ret
    | some rty =>
      rw [h_r0] at h_dst_ret
      rw [MirTy.eq_of_beq h_dst_ret]
  have h_rarg_eq : calleeRbody.argumentCount = calleeBody.argumentCount := by
    dsimp only [decodeBody] at h_cbdec
    cases h_l : decodeLocalTys rp.types calleeRbody.locals with
    | none => rw [h_l] at h_cbdec; cases h_cbdec
    | some ls =>
      rw [h_l] at h_cbdec
      cases h_b : mapOption (decodeBasicBlock rp.types) calleeRbody.basicBlocks with
      | none => rw [h_b] at h_cbdec; cases h_cbdec
      | some bs =>
        rw [h_b] at h_cbdec
        cases h_vts : mapOption (decodeVTableDesc rp.types) calleeRbody.vtables with
        | none => rw [h_vts] at h_cbdec; cases h_cbdec
        | some _ => rw [h_vts] at h_cbdec; injection h_cbdec with hb; subst hb; rfl
  have h_abi_fields :
      calleeAbi =
        { args := (List.map (fun ty =>
            ({ layout := refLocalLayoutForTy rp.types ty, mode := Miri.ABI.PassMode.Direct Miri.ABI.ArgAttributes.new } :
              Miri.ABI.ArgAbi Miri.MIR.TyId)) (List.take calleeRbody.argumentCount (List.drop 1 calleeBody.locals))).toArray
          ret := { layout := refLocalLayoutForTy rp.types dstTy, mode := Miri.ABI.PassMode.Direct Miri.ABI.ArgAttributes.new }
          cVariadic := false
          fixedCount := 0
          conv := Miri.ABI.CanonAbi.Rust
          canUnwind := false } := by
    dsimp only [refFnAbiOfBody] at h_abi
    cases h_ne : (List.take calleeRbody.argumentCount (List.drop 1 calleeBody.locals)).length !=
        calleeRbody.argumentCount <;> rw [h_ne] at h_abi
    · rw [h_ret_ty_eq] at h_abi
      injection h_abi with h_fa
      exact h_fa.symm
    · cases h_abi
  have h_var : calls.abiVariadic calleeAbi = false := by
    rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
      callHooks_abiVariadic_eq, h_abi_fields]
  have h_canu : calls.abiCanUnwind calleeAbi = false := by
    rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
      callHooks_abiCanUnwind_eq, h_abi_fields]
  have h_rcl : calls.requiresCallerLocation fnTag st = .ok false st := by
    rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
    exact callHooks_requiresCallerLocation_eq rp _ st
  have h_fn_abi : calls.fnAbiOfInstance c fnTag (List.toArray []) st = .ok calleeAbi st := by
    rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
      callHooks_fnAbiOfInstance_eq]
    rw [show ((!(List.toArray [] : Array Miri.MIR.TyId).isEmpty) = false) from rfl, ite_false_eq]
    rw [h_callee_res]
    dsimp only
    rw [h_abi]
  have h_conv : calls.sameConvention calleeAbi calleeAbi = true := by
    rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
      callHooks_sameConvention_eq, h_abi_fields]
    rfl
  have h_feat : calls.checkTargetFeatures c fnTag st = .ok () st := by
    rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
    exact callHooks_checkTargetFeatures_eq rp c _ st
  cases bDead with
  | true =>
    dsimp only [act, Miri.Interpreter.Call.initStackFrame, bind, Bind.bind]
    rw [eStateM_bind_ok h_rcl, show (false != false) = false from rfl, ite_false_eq, ite_false_eq]
    dsimp only [pure, Pure.pure]
    rw [eStateM_bind_pure]
    rw [eStateM_bind_ok h_fn_abi, h_conv, ite_true_eq]
    rw [h_var, show (false == false) = true from rfl, ite_true_eq]
    rw [show (false && _) = false from rfl, ite_false_eq]
    rw [eStateM_bind_ok h_feat, h_canu, ite_false_eq]
    let ⟨st_err, h_pto_err⟩ := placeToOp_local_dead rp c ctx rbody blockIdx stmtIdx
      body.locals callerSlots callerCache mem ctrl cm dst.localId dstTy
      h_locs h_c_len h_dst_ty h_dst_slot
    rw [eStateM_bind_err h_pto_err]
    exact ⟨_, st_err, rfl, rfl⟩
  | false =>
    have h_pto := placeToOp_local_live rp c ctx rbody blockIdx stmtIdx body.locals callerSlots
      callerCache mem ctrl cm dst.localId dstTy optDstVal h_locs h_c_len h_dst_ty h_dst_slot
    have h_act_step : ∀ (actRest : Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit),
        EStateM.bind (calls.placeToOp c destRsp) (fun _ => actRest) st =
          actRest (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals callerSlots
            (cacheTouch callerCache dst.localId) mem ctrl cm) := by
      intro actRest; rw [eStateM_bind_ok h_pto]
    cases h_asv : allSomeVals allPairs with
    | none =>
      let calleeCtxRaw : SimFrameCtx :=
        { (SimFrameCtx.call rp.types (ctx.below.push
            (mkGenSimFrame rp ctx rbody blockIdx stmtIdx body.locals callerSlots (cacheTouch callerCache dst.localId)))
            (some (ctx.below.size + 1)) fnTag ctx.below.size dst.localId dstTy target) with
          locOverride := some (.unwinding ⟨0⟩) }
      have h_init_inv : SlotsMatchTys calleeBody.locals (List.replicate calleeBody.locals.length .dead) := by
        induction calleeBody.locals with
        | nil => exact SlotsMatchTys.nil
        | cons ty rest ih => rw [List.length_cons, List.replicate_succ]; exact SlotsMatchTys.cons True.intro ih
      have h_loop := initFrameSimpleLoop_ref_eq rp c calleeCtxRaw calleeRbody calleeBody calleeAbi
        mem ctrl cm allPairs h_cbdec h_csupp h_c_argc rfl h_abi h_pairs_len h_pairs_match
        calleeBody.argumentCount 0 allPairs
        (List.replicate calleeBody.locals.length .dead)
        (List.replicate calleeBody.locals.length false)
        (Nat.zero_add _) rfl h_init_inv (List.length_replicate)
      rw [h_asv] at h_loop
      let ⟨err, st', h_l_err, h_fk⟩ := h_loop
      refine ⟨err, st', ?_, h_fk⟩
      dsimp only [act, Miri.Interpreter.Call.initStackFrame,
        Miri.Interpreter.Call.initFrameArguments, Miri.Interpreter.Call.initFrameArgumentsBody,
        Miri.Interpreter.Call.initFrameArgumentStep, Miri.Interpreter.Call.finishFrameInit,
        bind, Bind.bind]
      rw [eStateM_bind_ok h_rcl, show (false != false) = false from rfl, ite_false_eq, ite_false_eq]
      dsimp only [pure, Pure.pure]
      rw [eStateM_bind_pure]
      rw [eStateM_bind_ok h_fn_abi, h_conv, ite_true_eq]
      rw [h_var, show (false == false) = true from rfl, ite_true_eq]
      rw [show (false && _) = false from rfl, ite_false_eq]
      rw [eStateM_bind_ok h_feat, h_canu, ite_false_eq]
      rw [eStateM_bind_ok h_pto]
      dsimp only
      let callerCache' := cacheTouch callerCache dst.localId
      have h_c'_len : callerCache'.length = body.locals.length := by rw [cacheTouch_length, h_c_len]
      have h_push := pushRaw_ref_eq rp ctx rbody calleeRbody body.locals calleeBody.locals
        blockIdx stmtIdx callerSlots callerCache' calleeBody fnTag dst.localId dstTy target mem ctrl cm
        h_cbdec rfl h_tr
      have h_push_c :
          calls.pushRaw c fnTag loadedBody destRsp
              (.goto target .Unreachable)
              (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache' mem ctrl cm) =
            .ok () (mkGenSimState rp
              { (SimFrameCtx.call rp.types (ctx.below.push
                  (mkGenSimFrame rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache'))
                  (some (ctx.below.size + 1)) fnTag ctx.below.size dst.localId dstTy target) with
                locOverride := some (.unwinding ⟨0⟩) }
              calleeRbody 0 0 calleeBody.locals
              (List.replicate calleeBody.locals.length .dead)
              (List.replicate calleeBody.locals.length false) mem ctrl cm) := h_push
      rw [eStateM_bind_ok h_push_c]
      let st2 := mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
        (List.replicate calleeBody.locals.length .dead)
        (List.replicate calleeBody.locals.length false) mem ctrl cm
      have h_gf :
          calls.getFrame st2 =
            .ok (mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
              (List.replicate calleeBody.locals.length .dead)
              (List.replicate calleeBody.locals.length false)) st2 :=
        currentFrame_mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
          (List.replicate calleeBody.locals.length .dead)
          (List.replicate calleeBody.locals.length false) mem ctrl cm
      rw [eStateM_bind_ok h_gf]
      have h_loc_eq :
          (mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
            (List.replicate calleeBody.locals.length .dead)
            (List.replicate calleeBody.locals.length false)).location = .unwinding ⟨0⟩ := rfl
      rw [h_loc_eq]
      dsimp only
      rw [eStateM_bind_pure]
      have h_sf : calls.setFrame
          (mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
            (List.replicate calleeBody.locals.length .dead)
            (List.replicate calleeBody.locals.length false)) st2 = .ok () st2 :=
        setCurrentFrame_mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
          (List.replicate calleeBody.locals.length .dead)
          (List.replicate calleeBody.locals.length .dead)
          (List.replicate calleeBody.locals.length false)
          (List.replicate calleeBody.locals.length false) mem ctrl cm
      let fr2 := mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
        (List.replicate calleeBody.locals.length .dead)
        (List.replicate calleeBody.locals.length false)
      have h_sf_eta :
          calls.setFrame
            { body := fr2.body, bodyIdentity := fr2.bodyIdentity,
              functionInstance := fr2.functionInstance, extra := fr2.extra,
              returnContinuation := fr2.returnContinuation, returnPlace := fr2.returnPlace,
              localsIdentity := fr2.localsIdentity, locals := fr2.locals,
              vaList := fr2.vaList, trackCallerArg := none,
              location := Miri.Interpreter.FrameLocation.unwinding ⟨0⟩ } st2 = .ok () st2 :=
        h_sf
      rw [eStateM_bind_ok h_sf_eta]
      have h_nc : calls.nonCapturingClosure c fnTag calleeAbi st2 = .ok false st2 := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
        exact callHooks_nonCapturingClosure_item rp c fnTag calleeAbi st2
      rw [eStateM_bind_ok h_nc, ite_false_eq]
      have h_abi_sz : calleeAbi.args.size = calleeBody.argumentCount := by
        rw [h_abi_fields]
        have h_arg_lt := nat_lt_of_blt_eq_true h_c_argc
        simp only [List.size_toArray, List.length_map, List.length_take, List.length_drop, h_rarg_eq]
        exact Nat.min_eq_left (Nat.le_sub_one_of_lt h_arg_lt)
      have h_args_sz : argsArr.size = calleeBody.argumentCount := by simp [argsArr, h_pairs_len]
      have h_arg_cmp :
          ((argsArr.size + 0) == (calls.abiArgs calleeAbi).size) = true := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
          callHooks_abiArgs_eq, Nat.add_zero, h_args_sz, h_abi_sz]
        exact beq_self_eq_true _
      rw [h_arg_cmp]
      change EStateM.bind (miriRequireMirror _ "mismatch between caller ABI and arguments") _ _ = _
      rw [eStateM_bind_ok (show miriRequireMirror true "mismatch between caller ABI and arguments" st2 = .ok () st2 from rfl)]
      have h_b_argc : loadedBody.body.argumentCount = calleeBody.argumentCount := h_rarg_eq
      have h_spread_none : loadedBody.body.spreadArgument = none := rfl
      have h_bind_retag :
          ∀ (bodyFn : Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) (Nat × Nat))
            (cont : Nat × Nat → Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit),
            EStateM.bind (calls.withRetagMode c .FnEntry bodyFn) cont st2 =
              EStateM.bind bodyFn cont st2 := fun _ _ => rfl
      rw [h_bind_retag]
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.size, Std.Legacy.Range.step]
      rw [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, h_b_argc, eStateM_bind_assoc]
      dsimp only [initFrameSimpleLoop] at h_l_err
      exact eStateM_bind_forIn_congr_err
        (fun zeroIndex __s => by
          dsimp only [calls, loadedBody, Miri.Interpreter.Call.initFrameArgumentStep,
            Miri.Interpreter.Call.initOrdinaryArgument, bind, Bind.bind, pure, Pure.pure]
          simp only [Bool.false_and,
            show (toMiriBody rp.types calleeRbody).spreadArgument = none from rfl,
            show (∀ n : Nat, (none == some n) = false) from fun _ => rfl, ite_false_eq]
          rw [show (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).abiArgs calleeAbi = calleeAbi.args from
            callHooks_abiArgs_eq rp calleeAbi]
          cases argsArr[__s.fst]? <;>
            (simp only [eStateM_bind_assoc_fn]; rfl))
        _ st2 h_l_err
    | some argVals =>
      dsimp only [act, Miri.Interpreter.Call.initStackFrame,
        Miri.Interpreter.Call.initFrameArguments, Miri.Interpreter.Call.initFrameArgumentsBody,
        Miri.Interpreter.Call.initFrameArgumentStep, Miri.Interpreter.Call.finishFrameInit,
        bind, Bind.bind]
      rw [eStateM_bind_ok h_rcl, show (false != false) = false from rfl, ite_false_eq, ite_false_eq]
      dsimp only [pure, Pure.pure]
      rw [eStateM_bind_pure]
      rw [eStateM_bind_ok h_fn_abi, h_conv, ite_true_eq]
      rw [h_var, show (false == false) = true from rfl, ite_true_eq]
      rw [show (false && _) = false from rfl, ite_false_eq]
      rw [eStateM_bind_ok h_feat, h_canu, ite_false_eq]
      rw [eStateM_bind_ok h_pto]
      let callerCache' := cacheTouch callerCache dst.localId
      have h_c'_len : callerCache'.length = body.locals.length := by
        rw [cacheTouch_length, h_c_len]
      have h_push := pushRaw_ref_eq rp ctx rbody calleeRbody body.locals calleeBody.locals
        blockIdx stmtIdx callerSlots callerCache' calleeBody fnTag dst.localId dstTy target mem ctrl cm
        h_cbdec rfl h_tr
      have h_push_c :
          calls.pushRaw c fnTag loadedBody destRsp
              (.goto target .Unreachable)
              (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache' mem ctrl cm) =
            .ok () (mkGenSimState rp
              { (SimFrameCtx.call rp.types (ctx.below.push
                  (mkGenSimFrame rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache'))
                  (some (ctx.below.size + 1)) fnTag ctx.below.size dst.localId dstTy target) with
                locOverride := some (.unwinding ⟨0⟩) }
              calleeRbody 0 0 calleeBody.locals
              (List.replicate calleeBody.locals.length .dead)
              (List.replicate calleeBody.locals.length false) mem ctrl cm) :=
        h_push
      rw [eStateM_bind_ok h_push_c]
      let calleeCtxRaw : SimFrameCtx :=
        { (SimFrameCtx.call rp.types (ctx.below.push
            (mkGenSimFrame rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache'))
            (some (ctx.below.size + 1)) fnTag ctx.below.size dst.localId dstTy target) with
          locOverride := some (.unwinding ⟨0⟩) }
      let st2 := mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
        (List.replicate calleeBody.locals.length .dead)
        (List.replicate calleeBody.locals.length false) mem ctrl cm
      have h_gf :
          calls.getFrame st2 =
            .ok (mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
              (List.replicate calleeBody.locals.length .dead)
              (List.replicate calleeBody.locals.length false)) st2 :=
        currentFrame_mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
          (List.replicate calleeBody.locals.length .dead)
          (List.replicate calleeBody.locals.length false) mem ctrl cm
      rw [eStateM_bind_ok h_gf]
      have h_loc_eq :
          (mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
            (List.replicate calleeBody.locals.length .dead)
            (List.replicate calleeBody.locals.length false)).location = .unwinding ⟨0⟩ := rfl
      rw [h_loc_eq]
      dsimp only
      rw [eStateM_bind_pure]
      have h_sf : calls.setFrame
          (mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
            (List.replicate calleeBody.locals.length .dead)
            (List.replicate calleeBody.locals.length false)) st2 = .ok () st2 :=
        setCurrentFrame_mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
          (List.replicate calleeBody.locals.length .dead)
          (List.replicate calleeBody.locals.length .dead)
          (List.replicate calleeBody.locals.length false)
          (List.replicate calleeBody.locals.length false) mem ctrl cm
      let fr2 := mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
        (List.replicate calleeBody.locals.length .dead)
        (List.replicate calleeBody.locals.length false)
      have h_sf_eta :
          calls.setFrame
            { body := fr2.body, bodyIdentity := fr2.bodyIdentity,
              functionInstance := fr2.functionInstance, extra := fr2.extra,
              returnContinuation := fr2.returnContinuation, returnPlace := fr2.returnPlace,
              localsIdentity := fr2.localsIdentity, locals := fr2.locals,
              vaList := fr2.vaList, trackCallerArg := none,
              location := Miri.Interpreter.FrameLocation.unwinding ⟨0⟩ } st2 = .ok () st2 :=
        h_sf
      rw [eStateM_bind_ok h_sf_eta]
      have h_nc : calls.nonCapturingClosure c fnTag calleeAbi st2 = .ok false st2 := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
        exact callHooks_nonCapturingClosure_item rp c fnTag calleeAbi st2
      rw [eStateM_bind_ok h_nc, ite_false_eq]
      have h_abi_sz : calleeAbi.args.size = calleeBody.argumentCount := by
        rw [h_abi_fields]
        have h_arg_lt := nat_lt_of_blt_eq_true h_c_argc
        simp only [List.size_toArray, List.length_map, List.length_take, List.length_drop, h_rarg_eq]
        exact Nat.min_eq_left (Nat.le_sub_one_of_lt h_arg_lt)
      have h_args_sz : argsArr.size = calleeBody.argumentCount := by
        simp [argsArr, h_pairs_len]
      have h_arg_cmp :
          ((argsArr.size + 0) == (calls.abiArgs calleeAbi).size) = true := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
          callHooks_abiArgs_eq, Nat.add_zero, h_args_sz, h_abi_sz]
        exact beq_self_eq_true _
      rw [h_arg_cmp]
      change EStateM.bind (miriRequireMirror _ "mismatch between caller ABI and arguments") _ _ = _
      rw [eStateM_bind_ok (show miriRequireMirror true "mismatch between caller ABI and arguments" st2 = .ok () st2 from rfl)]
      have h_init_inv : SlotsMatchTys calleeBody.locals (List.replicate calleeBody.locals.length .dead) := by
        induction calleeBody.locals with
        | nil => exact SlotsMatchTys.nil
        | cons ty rest ih =>
          rw [List.length_cons, List.replicate_succ]
          exact SlotsMatchTys.cons True.intro ih
      have h_loop := initFrameSimpleLoop_ref_eq rp c calleeCtxRaw calleeRbody calleeBody calleeAbi
        mem ctrl cm allPairs h_cbdec h_csupp h_c_argc rfl h_abi h_pairs_len h_pairs_match
        calleeBody.argumentCount 0 allPairs
        (List.replicate calleeBody.locals.length .dead)
        (List.replicate calleeBody.locals.length false)
        (Nat.zero_add _) rfl h_init_inv (List.length_replicate)
      have h_b_argc : loadedBody.body.argumentCount = calleeBody.argumentCount := by
        dsimp only [loadedBody, toMiriBody]; exact h_rarg_eq
      have h_retag_simp : ∀ (act : Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) (Nat × Nat)),
          calls.withRetagMode c .FnEntry act st2 = act st2 := fun _ => rfl
      have h_spread_none : loadedBody.body.spreadArgument = none := rfl
      have h_bind_retag :
          ∀ (bodyFn : Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) (Nat × Nat))
            (cont : Nat × Nat → Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit),
            EStateM.bind (calls.withRetagMode c .FnEntry bodyFn) cont st2 =
              EStateM.bind bodyFn cont st2 := fun _ _ => rfl
      rw [h_bind_retag]
      rw [h_asv] at h_loop
      let ⟨slots', cache', h_inv', h_c'_len, h_pt', h_loop_ok⟩ := h_loop
      dsimp only [initFrameSimpleLoop] at h_loop_ok
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.size, Std.Legacy.Range.step]
      rw [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, h_b_argc, eStateM_bind_assoc]
      rw [eStateM_bind_forIn_congr_ok
        (fun zeroIndex __s => by
          dsimp only [calls, loadedBody, Miri.Interpreter.Call.initFrameArgumentStep,
            Miri.Interpreter.Call.initOrdinaryArgument, bind, Bind.bind, pure, Pure.pure]
          simp only [Bool.false_and,
            show (toMiriBody rp.types calleeRbody).spreadArgument = none from rfl,
            show (∀ n : Nat, (none == some n) = false) from fun _ => rfl, ite_false_eq]
          rw [show (Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits).abiArgs calleeAbi = calleeAbi.args from
            callHooks_abiArgs_eq rp calleeAbi]
          cases argsArr[__s.fst]? <;>
            (simp only [eStateM_bind_assoc_fn]; rfl))
        _ st2 h_loop_ok]
      dsimp only
      rw [eStateM_bind_pure]
      dsimp only
      let st3 := mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals slots' cache' mem ctrl cm
      have h_sp0 : calls.localSpan loadedBody.body 0 st3 = .ok { id := 0 } st3 :=
        callHooks_localSpan_eq rp _ _ _
      have h_set_sp : ∀ (sp : Miri.MIR.SpanRef),
          miriSetSpanMirror calls { id := 0 } st3 = .ok () st3 := by
        intro _
        dsimp only [miriSetSpanMirror, bind, Bind.bind]
        have h_gf3 : calls.getFrame st3 =
            .ok (mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals slots' cache') st3 := by
          dsimp only [calls, st3]
          exact currentFrame_mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals slots' cache' mem ctrl cm
        rw [eStateM_bind_ok h_gf3]
        have h_fr3 :
            ({ mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals slots' cache' with
                location := .unwinding { id := 0 } } :
              Miri.Interpreter.Frame Miri.Memory.Provenance Miri.Interpreter.LocalLayout
                Miri.Interpreter.MachineHooks.FrameExtra) =
              mkGenSimFrame rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals slots' cache' := rfl
        rw [h_fr3]
        exact setCurrentFrame_mkGenSimState rp calleeCtxRaw calleeRbody 0 0 calleeBody.locals
          slots' slots' cache' cache' mem ctrl cm
      have h_ret_cmp : calls.checkArgumentCompat c (calls.abiReturn calleeAbi) (calls.abiReturn calleeAbi) st3 =
          .ok true st3 := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
          callHooks_checkArgumentCompat_eq, argAbi_beq_refl]
        rfl
      have h_req_cnt :
          ((calleeBody.argumentCount == (calls.abiArgs calleeAbi).size)) = true := by
        rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
          callHooks_abiArgs_eq, h_abi_sz]
        exact beq_self_eq_true _
      have h_nlt : ¬ (calleeBody.argumentCount < argsArr.size) := by
        rw [h_args_sz]; exact Nat.lt_irrefl _
      have h_afi : calls.afterFrameInit c st3 = .ok () st3 :=
        callHooks_afterFrameInit_eq rp c st3
      have h_slots_pre :
          ∀ (k : Nat) (ty : MirTy), MirSemantics.getElem? calleeBody.locals k = some ty →
            if 1 ≤ k ∧ k ≤ calleeBody.argumentCount then
              MirSemantics.getElem? slots' k =
                some (match MirSemantics.getElem? argVals (k - 1) with
                  | some v => .immediate (some v) | none => .dead)
            else
              MirSemantics.getElem? slots' k = some .dead := by
        intro k ty h_tyk
        cases Classical.em (1 ≤ k ∧ k ≤ calleeBody.argumentCount) with
        | inl hk =>
          rw [ite_eq_left hk]
          have hk' : 0 + 1 ≤ k ∧ k < 0 + 1 + calleeBody.argumentCount := by
            rw [Nat.zero_add, Nat.add_comm 1 calleeBody.argumentCount]; exact ⟨hk.1, Nat.lt_succ_of_le hk.2⟩
          let ⟨v, hv, hsk, _⟩ := (h_pt' k).1 hk'
          have h_sub : k - (0 + 1) = k - 1 := by rw [Nat.zero_add]
          rw [h_sub] at hv
          rw [hv, hsk]
        | inr hk =>
          rw [ite_eq_right hk]
          have h_not' : ¬ (0 + 1 ≤ k ∧ k < 0 + 1 + calleeBody.argumentCount) := by
            intro h; rw [Nat.zero_add, Nat.add_comm 1 calleeBody.argumentCount] at h; exact hk ⟨h.1, Nat.le_of_lt_succ h.2⟩
          have h_pres := (h_pt' k).2 h_not'
          rw [h_pres.1, mirGetElem?_eq_list_getElem?, List.getElem?_replicate,
            ite_eq_left (mirGetElem?_lt_of_some h_tyk)]
      have h_pd := pushDone_ref_eq rp c calleeCtxRaw calleeRbody calleeBody slots' cache' argVals mem ctrl cm
        h_cbdec h_c_nb h_c_argc h_c_sa h_c'_len h_inv' rfl h_slots_pre
      have h_pd_c : calls.pushDone c st3 =
          .ok () (mkGenSimState rp { calleeCtxRaw with locOverride := none } calleeRbody 0 0
            calleeBody.locals (initLocalsLoop calleeBody argVals 0 calleeBody.locals) cache' mem ctrl cm) :=
        h_pd
      have h_cache'_eq : cache' = calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals := by
        apply getElem?_calleeInitCacheLoop_ext calleeBody.argumentCount calleeBody.locals cache' h_c'_len
        intro k ty h_tyk
        cases Classical.em (1 ≤ k ∧ k ≤ calleeBody.argumentCount) with
        | inl hk =>
          have hk' : 0 + 1 ≤ k ∧ k < 0 + 1 + calleeBody.argumentCount := by
            rw [Nat.zero_add, Nat.add_comm 1 calleeBody.argumentCount]; exact ⟨hk.1, Nat.lt_succ_of_le hk.2⟩
          let ⟨_, _, _, hck⟩ := (h_pt' k).1 hk'
          have h_ne0 : Nat.beq k 0 = false := by
            cases k with
            | zero => exact absurd hk.1 (by decide)
            | succ _ => rfl
          have h_ble : Nat.ble k calleeBody.argumentCount = true := Nat.ble_eq.mpr hk.2
          rw [h_ne0, h_ble]; exact hck
        | inr hk =>
          have h_not' : ¬ (0 + 1 ≤ k ∧ k < 0 + 1 + calleeBody.argumentCount) := by
            intro h; rw [Nat.zero_add, Nat.add_comm 1 calleeBody.argumentCount] at h; exact hk ⟨h.1, Nat.le_of_lt_succ h.2⟩
          have h_pres := (h_pt' k).2 h_not'
          have h_cf : MirSemantics.getElem? cache' k = some false := by
            rw [h_pres.2, mirGetElem?_eq_list_getElem?, List.getElem?_replicate,
              ite_eq_left (mirGetElem?_lt_of_some h_tyk)]
          have h_cond : (!Nat.beq k 0 && Nat.ble k calleeBody.argumentCount) = false := by
            cases Nat.eq_zero_or_pos k with
            | inl h0 => subst h0; rfl
            | inr hp =>
              have h_gt : calleeBody.argumentCount < k :=
                Nat.lt_of_not_le (fun hle => hk ⟨hp, hle⟩)
              have h_ble : Nat.ble k calleeBody.argumentCount = false := by
                cases hb : Nat.ble k calleeBody.argumentCount with
                | false => rfl
                | true => exact absurd (Nat.ble_eq.mp hb) (Nat.not_le_of_gt h_gt)
              rw [h_ble, Bool.and_false]
          rw [h_cond]; exact h_cf
      rw [eStateM_bind_ok h_sp0]
      change EStateM.bind (miriSetSpanMirror calls { id := 0 }) _ st3 = _
      rw [eStateM_bind_ok (h_set_sp { id := 0 }), eStateM_bind_ok h_ret_cmp, ite_true_eq]
      change EStateM.bind (miriSetSpanMirror calls { id := 0 }) _ st3 = _
      rw [eStateM_bind_ok (h_set_sp { id := 0 }), ite_false_eq, eStateM_bind_pure]
      rw [h_req_cnt]
      change EStateM.bind (miriRequireMirror true "mismatch between callee ABI and callee body arguments") _ st3 = _
      rw [show (miriRequireMirror true "mismatch between callee ABI and callee body arguments" :
          Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit) = EStateM.pure () from rfl,
        eStateM_bind_pure, ite_eq_right h_nlt, eStateM_bind_ok h_afi]
      rw [h_pd_c, h_cache'_eq]
      rfl

private theorem initFnCall_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody calleeRbody : RefBody) (body calleeBody : Body)
    (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (callerSlots : List LocalSlot) (callerCache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (fnTag : Nat) (dst : Place) (dstTy : MirTy) (target : Option BasicBlockId)
    (calleeAbi : Miri.ABI.FnAbi Miri.MIR.TyId)
    (allPairs : List (MirTy × Option Val)) (optDstVal : Option Val) (bDead : Bool)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_cbdec : decodeBody rp.types calleeRbody = some calleeBody)
    (h_callee_res : refResolveCalleeBody rp fnTag = some (calleeRbody, calleeBody.locals))
    (h_abi : refFnAbiOfBody rp.types calleeRbody calleeBody.locals = .ok calleeAbi)
    (h_c_len : callerCache.length = body.locals.length)
    (h_tr : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel?)
    (h_csupp : calleeBody.locals.all isSupportedScalarOrUnitTy = true)
    (h_c_argc : Nat.blt calleeBody.argumentCount calleeBody.locals.length = true)
    (h_c_sa : storageAnnotationsInBounds calleeBody = true)
    (h_c_nb : calleeBody.basicBlocks.isEmpty = false)
    (h_dst_ty : MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (h_dst_ret : match MirSemantics.getElem? calleeBody.locals 0 with
      | some rty => dstTy.beq rty = true | none => False)
    (h_dst_slot : if bDead then MirSemantics.getElem? callerSlots dst.localId = some .dead
      else MirSemantics.getElem? callerSlots dst.localId = some (.immediate optDstVal))
    (h_pairs_len : allPairs.length = calleeBody.argumentCount)
    (h_pairs_match : ∀ (j : Nat) (ty : MirTy) (ov : Option Val),
      MirSemantics.getElem? allPairs j = some (ty, ov) →
      MirSemantics.getElem? calleeBody.locals (j + 1) = some ty ∧ SlotMatchesTy ty (.immediate ov)) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache mem ctrl cm
    let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
    let argsArr : Array (Miri.Interpreter.FnArg Miri.Memory.Provenance) :=
      ⟨allPairs.map (fun (ty, ov) =>
        Miri.Interpreter.FnArg.Copy ⟨.immediate (optValToMiriImm ty ov), refLocalLayoutForTy rp.types ty⟩)⟩
    let destRsp : Miri.Interpreter.RuntimeStackPlace Miri.Memory.Provenance :=
      .frameLocal ctx.below.size dst.localId none (refLocalLayoutForTy rp.types dstTy)
        (.ofAllocationToken 0)
    let req : Miri.Interpreter.CallRequest Miri.Memory.Provenance Unit Unit (Miri.ABI.FnAbi Miri.MIR.TyId) := {
      callee := .Instance fnTag
      callerAbi := ()
      callerFnAbi := some calleeAbi
      args := argsArr
      withCallerLocation := false
      destination := destRsp
      target := target
      unwind := .Unreachable
      tempAllocs := List.toArray []
    }
    let act := Miri.Interpreter.Call.initFnCall calls c 8 req st
    match bDead, allSomeVals allPairs with
    | true, _ =>
      ∃ err st', act = .error err st' ∧ stepErrorFaultKind err = some .undefined
    | false, none =>
      ∃ err st', act = .error err st' ∧ stepErrorFaultKind err = some .undefined
    | false, some argVals =>
      let callerCache' := cacheTouch callerCache dst.localId
      let oldFr := mkGenSimFrame rp ctx rbody blockIdx stmtIdx body.locals callerSlots callerCache'
      let calleeCtx := SimFrameCtx.call rp.types (ctx.below.push oldFr) (some (ctx.below.size + 1))
        fnTag ctx.below.size dst.localId dstTy target
      let calleeSlots := initLocalsLoop calleeBody argVals 0 calleeBody.locals
      let calleeCache := calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals
      act = .ok () (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals
        calleeSlots calleeCache mem ctrl cm) := by
  intro st calls argsArr destRsp req act
  have h_r0 : ∃ rty, MirSemantics.getElem? calleeBody.locals 0 = some rty ∧ dstTy.beq rty = true := by
    cases h_g : MirSemantics.getElem? calleeBody.locals 0 with
    | none => rw [h_g] at h_dst_ret; cases h_dst_ret
    | some rty => rw [h_g] at h_dst_ret; exact ⟨rty, rfl, h_dst_ret⟩
  let ⟨rty, h_c0, h_dreq⟩ := h_r0
  have h_rarg_eq : calleeRbody.argumentCount = calleeBody.argumentCount := by
    dsimp only [decodeBody] at h_cbdec
    cases h_l : decodeLocalTys rp.types calleeRbody.locals with
    | none => rw [h_l] at h_cbdec; cases h_cbdec
    | some ls =>
      rw [h_l] at h_cbdec
      cases h_b : mapOption (decodeBasicBlock rp.types) calleeRbody.basicBlocks with
      | none => rw [h_b] at h_cbdec; cases h_cbdec
      | some bs =>
        rw [h_b] at h_cbdec
        cases h_vts : mapOption (decodeVTableDesc rp.types) calleeRbody.vtables with
        | none => rw [h_vts] at h_cbdec; cases h_cbdec
        | some _ => rw [h_vts] at h_cbdec; injection h_cbdec with hb; subst hb; rfl
  have h_abi_canu : calleeAbi.canUnwind = false := by
    dsimp only [refFnAbiOfBody] at h_abi
    cases h_ne : (List.take calleeRbody.argumentCount (List.drop 1 calleeBody.locals)).length !=
        calleeRbody.argumentCount <;> rw [h_ne] at h_abi
    · rw [h_c0] at h_abi; injection h_abi with h_fa; rw [← h_fa]
    · cases h_abi
  have h_canu : calls.abiCanUnwind calleeAbi = false := by
    rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl,
      callHooks_abiCanUnwind_eq, h_abi_canu]
  have h_is_for : calls.isForeignItem fnTag st = .ok false st :=
    callHooks_isForeignItem_eq rp _ st
  have h_ik : calls.instanceKind fnTag st = .ok (.Item fnTag) st :=
    callHooks_instanceKind_eq rp fnTag st
  have h_found : calls.findMirOrEvalFn c fnTag calleeAbi argsArr destRsp target .Unreachable st =
      .ok (some ({ identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types calleeRbody },
        fnTag)) st := by
    rw [show calls = Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits from rfl]
    exact callHooks_findMirOrEvalFn_item rp c fnTag calleeAbi argsArr destRsp target .Unreachable
      calleeRbody calleeBody.locals st h_callee_res
  have h_rc : calls.isRustCall () = false := callHooks_isRustCall_eq rp ()
  have h_isf := initStackFrame_ref_eq rp c ctx rbody calleeRbody body calleeBody blockIdx stmtIdx
    callerSlots callerCache mem ctrl cm fnTag dst dstTy target .unreachable calleeAbi allPairs optDstVal bDead
    h_bdec h_cbdec h_callee_res h_abi h_c_len h_tr h_csupp h_c_argc h_c_sa h_c_nb
    h_dst_ty h_dst_ret h_dst_slot h_pairs_len h_pairs_match
  have h_cleanup_bind_found :
      ∀ {γ : Type}
        (k : Option (Miri.Interpreter.LoadedBody × Miri.Interpreter.CallInstance) →
          Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) Unit)
        (cont : Unit → Miri.Interpreter.CallM (Miri.Interpreter.MachineHooks.State Unit RefUser) γ),
        EStateM.bind
            (miriCleanupMirror calls c (List.toArray [])
              (EStateM.bind
                (calls.findMirOrEvalFn c fnTag calleeAbi argsArr destRsp target
                  .Unreachable)
                k))
            cont st =
          EStateM.bind
            (k (some ({ identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types calleeRbody },
              fnTag)))
            cont st := by
    intro γ k cont
    have h_inner :
        miriCleanupMirror calls c (List.toArray [])
          (EStateM.bind
            (calls.findMirOrEvalFn c fnTag calleeAbi argsArr destRsp target
              .Unreachable)
            k) st =
          k (some ({ identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types calleeRbody },
            fnTag)) st := by
      rw [miriCleanupMirror_empty, eStateM_bind_ok h_found]
    dsimp only [EStateM.bind]
    rw [h_inner]
  have h_de_true : calls.deinitMovedPlace = true := rfl
  have h_ct1 :
      (miriCleanupMirror calls c (List.toArray [])
        (if calls.deinitMovedPlace then
          EStateM.bind (calls.isForeignItem fnTag) fun b =>
            if b then Miri.Interpreter.Call.materializeAndDeinitArgs calls c argsArr
            else pure (argsArr, List.toArray [])
        else pure (argsArr, List.toArray []))) st = .ok (argsArr, List.toArray []) st := by
    rw [miriCleanupMirror_empty]
    dsimp only [bind, Bind.bind, pure, Pure.pure]
    rw [h_de_true, ite_true_eq, eStateM_bind_ok h_is_for, ite_false_eq]
    rfl
  cases bDead with
  | true =>
    dsimp only at h_isf
    let ⟨err, st', h_isf_err, h_fk⟩ := h_isf
    refine ⟨err, st', ?_, h_fk⟩
    dsimp only [act, req, Miri.Interpreter.Call.initFnCall, Miri.Interpreter.Call.initFnCall._f,
      Nat.brecOn, Miri.Interpreter.Call.initFnCallStep, bind, Bind.bind, pure, Pure.pure]
    rw [show ((some calleeAbi).any fun abi => !calls.abiCanUnwind abi) = true from by
      dsimp only [Option.any]; rw [h_canu]; rfl, ite_true_eq]
    rw [eStateM_bind_assoc, Miri.Interpreter.Call.cleanupTempArgsOnError_empty calls c (List.toArray []) rfl,
      eStateM_bind_ok h_ik]
    dsimp only
    rw [eStateM_bind_assoc, eStateM_bind_pure, eStateM_bind_assoc]
    change EStateM.bind (miriCleanupMirror calls c (List.toArray [])
      (if calls.deinitMovedPlace then
        EStateM.bind (calls.isForeignItem fnTag) fun b =>
          if b then Miri.Interpreter.Call.materializeAndDeinitArgs calls c argsArr
          else pure (argsArr, List.toArray [])
      else pure (argsArr, List.toArray []))) _ _ = _
    rw [eStateM_bind_ok h_ct1]
    rw [show ((List.toArray [] : Array (Miri.Memory.Pointer (Option Miri.Memory.Provenance))) ++ List.toArray []) = List.toArray [] from rfl]
    dsimp only
    rw [eStateM_bind_assoc]
    change EStateM.bind (miriCleanupMirror calls c (List.toArray [])
      (EStateM.bind (calls.findMirOrEvalFn c fnTag
        calleeAbi argsArr destRsp target .Unreachable) _)) _ _ = _
    rw [h_cleanup_bind_found]
    dsimp only
    rw [h_rc, show (false && !argsArr.isEmpty) = false from rfl, ite_false_eq]
    change EStateM.bind (Miri.Interpreter.Call.initStackFrame calls c fnTag
      ({ identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types calleeRbody } : Miri.Interpreter.LoadedBody)
      calleeAbi argsArr false destRsp (.goto target (toMiriUnwindAction .unreachable))) _ _ = _
    rw [eStateM_bind_err h_isf_err]
  | false =>
    cases h_asv : allSomeVals allPairs with
    | none =>
      rw [h_asv] at h_isf
      dsimp only at h_isf
      let ⟨err, st', h_isf_err, h_fk⟩ := h_isf
      refine ⟨err, st', ?_, h_fk⟩
      dsimp only [act, req, Miri.Interpreter.Call.initFnCall, Miri.Interpreter.Call.initFnCall._f,
        Nat.brecOn, Miri.Interpreter.Call.initFnCallStep, bind, Bind.bind, pure, Pure.pure]
      rw [show ((some calleeAbi).any fun abi => !calls.abiCanUnwind abi) = true from by
        dsimp only [Option.any]; rw [h_canu]; rfl, ite_true_eq]
      rw [eStateM_bind_assoc, Miri.Interpreter.Call.cleanupTempArgsOnError_empty calls c (List.toArray []) rfl,
        eStateM_bind_ok h_ik]
      dsimp only
      rw [eStateM_bind_assoc, eStateM_bind_pure, eStateM_bind_assoc]
      change EStateM.bind (miriCleanupMirror calls c (List.toArray [])
        (if calls.deinitMovedPlace then
          EStateM.bind (calls.isForeignItem fnTag) fun b =>
            if b then Miri.Interpreter.Call.materializeAndDeinitArgs calls c argsArr
            else pure (argsArr, List.toArray [])
        else pure (argsArr, List.toArray []))) _ _ = _
      rw [eStateM_bind_ok h_ct1]
      rw [show ((List.toArray [] : Array (Miri.Memory.Pointer (Option Miri.Memory.Provenance))) ++ List.toArray []) = List.toArray [] from rfl]
      dsimp only
      rw [eStateM_bind_assoc]
      change EStateM.bind (miriCleanupMirror calls c (List.toArray [])
        (EStateM.bind (calls.findMirOrEvalFn c fnTag
          calleeAbi argsArr destRsp target .Unreachable) _)) _ _ = _
      rw [h_cleanup_bind_found]
      dsimp only
      rw [h_rc, show (false && !argsArr.isEmpty) = false from rfl, ite_false_eq]
      change EStateM.bind (Miri.Interpreter.Call.initStackFrame calls c fnTag
        ({ identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types calleeRbody } : Miri.Interpreter.LoadedBody)
        calleeAbi argsArr false destRsp (.goto target (toMiriUnwindAction .unreachable))) _ _ = _
      rw [eStateM_bind_err h_isf_err]
    | some argVals =>
      rw [h_asv] at h_isf
      dsimp only at h_isf
      dsimp only [act, req, Miri.Interpreter.Call.initFnCall, Miri.Interpreter.Call.initFnCall._f,
        Nat.brecOn, Miri.Interpreter.Call.initFnCallStep, bind, Bind.bind, pure, Pure.pure]
      rw [show ((some calleeAbi).any fun abi => !calls.abiCanUnwind abi) = true from by
        dsimp only [Option.any]; rw [h_canu]; rfl, ite_true_eq]
      rw [eStateM_bind_assoc, Miri.Interpreter.Call.cleanupTempArgsOnError_empty calls c (List.toArray []) rfl,
        eStateM_bind_ok h_ik]
      dsimp only
      rw [eStateM_bind_assoc, eStateM_bind_pure, eStateM_bind_assoc]
      change EStateM.bind (miriCleanupMirror calls c (List.toArray [])
        (if calls.deinitMovedPlace then
          EStateM.bind (calls.isForeignItem fnTag) fun b =>
            if b then Miri.Interpreter.Call.materializeAndDeinitArgs calls c argsArr
            else pure (argsArr, List.toArray [])
        else pure (argsArr, List.toArray []))) _ _ = _
      rw [eStateM_bind_ok h_ct1]
      rw [show ((List.toArray [] : Array (Miri.Memory.Pointer (Option Miri.Memory.Provenance))) ++ List.toArray []) = List.toArray [] from rfl]
      dsimp only
      rw [eStateM_bind_assoc]
      change EStateM.bind (miriCleanupMirror calls c (List.toArray [])
        (EStateM.bind (calls.findMirOrEvalFn c fnTag
          calleeAbi argsArr destRsp target .Unreachable) _)) _ _ = _
      rw [h_cleanup_bind_found]
      dsimp only
      rw [h_rc, show (false && !argsArr.isEmpty) = false from rfl, ite_false_eq]
      change EStateM.bind (Miri.Interpreter.Call.initStackFrame calls c fnTag
        ({ identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types calleeRbody } : Miri.Interpreter.LoadedBody)
        calleeAbi argsArr false destRsp (.goto target (toMiriUnwindAction .unreachable))) _ _ = _
      rw [eStateM_bind_ok h_isf]
      rw [eStateM_bind_assoc, eStateM_bind_ok (deallocateTempArgs_empty calls c _), eStateM_bind_pure]
      rfl

private theorem evalCallArgsOpt_pairs_match_aux (callerLocalsTys calleeLocals : List MirTy) :
    ∀ (startIdx : Nat) (slots slots' : List LocalSlot) (opnds : List Operand) (paramTys : List MirTy)
      (pairs : List (MirTy × Option Val)),
      SlotsMatchTys callerLocalsTys slots →
      (∀ (k : Nat) (ty : MirTy), MirSemantics.getElem? paramTys k = some ty →
        MirSemantics.getElem? calleeLocals (startIdx + k) = some ty) →
      evalCallArgsOpt callerLocalsTys slots opnds paramTys = .ok (pairs, slots') →
      pairs.length = paramTys.length ∧
      SlotsMatchTys callerLocalsTys slots' ∧
      (∀ (j : Nat) (ty : MirTy) (ov : Option Val),
        MirSemantics.getElem? pairs j = some (ty, ov) →
        MirSemantics.getElem? calleeLocals (startIdx + j) = some ty ∧ SlotMatchesTy ty (.immediate ov))
  | _, slots, _, [], [], pairs, h_inv, _, h_ok => by
    cases h_ok
    exact ⟨rfl, h_inv, fun j _ _ hj => by cases hj⟩
  | _, _, _, [], _ :: _, _, _, _, h_ok => by cases h_ok
  | _, _, _, _ :: _, [], _, _, _, h_ok => by cases h_ok
  | startIdx, slots, slots', op :: restArgs, pTy :: restParams, pairs, h_inv, h_map, h_ok => by
    dsimp only [evalCallArgsOpt] at h_ok
    cases h1 : evalCallArgOpt callerLocalsTys slots op pTy with
    | error _ => rw [h1] at h_ok; cases h_ok
    | ok pair1 =>
      cases pair1 with
      | mk ov slots₁ =>
        rw [h1] at h_ok; dsimp only at h_ok
        cases h2 : evalCallArgsOpt callerLocalsTys slots₁ restArgs restParams with
        | error _ => rw [h2] at h_ok; cases h_ok
        | ok pair2 =>
          cases pair2 with
          | mk pairs₂ slots₂ =>
            rw [h2] at h_ok; dsimp only at h_ok
            injection h_ok with h_eq; injection h_eq with hp hs
            cases hp; cases hs
            let ⟨h_inv1, h_slot1⟩ := evalCallArgOpt_preserves_slots_match h_inv h1
            have h_map2 : ∀ (k : Nat) (ty : MirTy), MirSemantics.getElem? restParams k = some ty →
                MirSemantics.getElem? calleeLocals ((startIdx + 1) + k) = some ty := by
              intro k ty hk
              rw [Nat.add_assoc, Nat.add_comm 1 k]
              exact h_map (k + 1) ty hk
            let ⟨h_len2, h_inv2, h_pm2⟩ := evalCallArgsOpt_pairs_match_aux callerLocalsTys calleeLocals
              (startIdx + 1) slots₁ slots' restArgs restParams pairs₂ h_inv1 h_map2 h2
            refine ⟨by simp [h_len2], h_inv2, ?_⟩
            intro j ty ov hj
            cases j with
            | zero =>
              dsimp only [MirSemantics.getElem?] at hj
              injection hj with h_p; injection h_p with h_ty h_ov
              subst h_ty; subst h_ov
              refine ⟨by
                have h0 := h_map 0 pTy rfl
                rw [Nat.add_zero] at h0
                exact h0, ?_⟩
              cases op with
              | copy _ | move _ => exact h_slot1
              | constant _ =>
                let ⟨v, hv, h_cv, h_ceq⟩ := h_slot1
                subst hv; subst h_ceq; exact h_cv
            | succ j' =>
              have h_sub := h_pm2 j' ty ov hj
              rw [Nat.add_assoc, Nat.add_comm 1 j'] at h_sub
              exact h_sub

private theorem evalCallArgsOpt_pairs_match (callerLocalsTys : List MirTy) (calleeBody : Body)
    (slots slots' : List LocalSlot) (opnds : List Operand) (pairs : List (MirTy × Option Val))
    (h_inv : SlotsMatchTys callerLocalsTys slots)
    (h_argc : calleeBody.argumentCount < calleeBody.locals.length)
    (h_ok : evalCallArgsOpt callerLocalsTys slots opnds
      (List.take calleeBody.argumentCount (List.drop 1 calleeBody.locals)) = .ok (pairs, slots')) :
    pairs.length = calleeBody.argumentCount ∧
    SlotsMatchTys callerLocalsTys slots' ∧
    (∀ (j : Nat) (ty : MirTy) (ov : Option Val),
      MirSemantics.getElem? pairs j = some (ty, ov) →
      MirSemantics.getElem? calleeBody.locals (j + 1) = some ty ∧ SlotMatchesTy ty (.immediate ov)) := by
  have h_len_td : (List.take calleeBody.argumentCount (List.drop 1 calleeBody.locals)).length =
      calleeBody.argumentCount := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_one_of_lt h_argc)
  have h_map : ∀ (k : Nat) (ty : MirTy),
      MirSemantics.getElem? (List.take calleeBody.argumentCount (List.drop 1 calleeBody.locals)) k = some ty →
      MirSemantics.getElem? calleeBody.locals (1 + k) = some ty := by
    intro k ty hk
    have hk_lt : k < calleeBody.argumentCount := by
      have h := mirGetElem?_lt_of_some hk
      rw [h_len_td] at h
      exact h
    rw [getElem?_take_drop_param calleeBody.locals calleeBody.argumentCount k hk_lt h_argc] at hk
    rw [Nat.add_comm 1 k]
    exact hk
  let ⟨h_len, h_inv', h_pm⟩ := evalCallArgsOpt_pairs_match_aux callerLocalsTys calleeBody.locals
    1 slots slots' opnds (List.take calleeBody.argumentCount (List.drop 1 calleeBody.locals))
    pairs h_inv h_map h_ok
  refine ⟨h_len.trans h_len_td, h_inv', ?_⟩
  intro j ty ov hj
  have h := h_pm j ty ov hj
  rw [Nat.add_comm 1 j] at h
  exact h

private theorem callTerminator_common_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody calleeRbody : RefBody) (body calleeBody : Body)
    (rbb : RefBasicBlock) (bb : BasicBlock) (f : FrameState) (callers : List FrameState)
    (callerCache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory) (amem : MemoryState)
    (calleeDefId calleeFnTag : Nat) (sysrootOp? : Option SysrootNumOp)
    (rargs : List RefOperand) (args : List Operand) (rdst : RefPlace) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction)
    (h_bdec : decodeBody rp.types rbody = some body)
    (_h_rbb : MirSemantics.getElem? rbody.basicBlocks f.blockIdx = some rbb)
    (_h_rbb_dec : decodeBasicBlock rp.types rbb = some bb)
    (h_c_len : callerCache.length = body.locals.length)
    (h_tr : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel?)
    (_h_loc : ctx.locOverride = none)
    (h_inv : SlotsMatchTys body.locals f.locals)
    (h_callee : refResolveCalleeBody rp calleeFnTag = some (calleeRbody, calleeBody.locals))
    (h_cbdec : decodeBody rp.types calleeRbody = some calleeBody)
    (h_dargs : mapOption (decodeOperand rp.types) rargs = some args)
    (h_ddst : decodePlace rp.types rdst = some dst)
    (h_call_admitted : callTargetAdmitted body bb calleeBody args dst target unwind = true)
    (h_not_ext : calleeBody.isExternal = false)
    (h_nb : calleeBody.basicBlocks.isEmpty = false)
    (h_sa : storageAnnotationsInBounds calleeBody = true)
    (h_dv : discriminantTypesValid calleeBody = true)
    (h_cv : castTypesValid calleeBody = true)
    (h_av : assignTypesValid calleeBody = true)
    (h_csupp : calleeBody.locals.all isSupportedScalarOrUnitTy = true) :
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals callerCache mem ctrl cm
    let funcOp : Miri.MIR.Operand :=
      .Constant ⟨⟨1⟩, none, .Val .ZeroSized (fnTyBase rp.types + calleeFnTag)⟩
    let miriTerm : Miri.MIR.Terminator := {
      sourceInfo := ⟨⟨0⟩, 0⟩
      kind := .Call funcOp ⟨rargs.map (toMiriSpannedOperand rp.types)⟩ (toMiriPlace rdst) target
        (toMiriUnwindAction unwind) .Normal ⟨0⟩
    }
    let res := (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).terminator c miriTerm st
    match evalCallTerminator body bb f callers amem cm calleeDefId sysrootOp? calleeBody args dst target unwind with
    | .fault k =>
      ∃ err st', res = (st', .error err) ∧ stepErrorFaultKind err = some k
    | .done _ => False
    | .step s' =>
      ∃ callerLocals' callerCache',
        callerCache' = callCacheTouch dst.localId args callerCache ∧
        callerCache'.length = body.locals.length ∧
        SlotsMatchTys body.locals callerLocals' ∧
        MirSemantics.getElem? callerCache' dst.localId = some true ∧
        (∃ dstTy retTy calleeLocals argVals,
          MirSemantics.getElem? body.locals dst.localId = some dstTy ∧
          isSupportedScalarOrUnitTy dstTy = true ∧
          MirSemantics.getElem? calleeBody.locals 0 = some retTy ∧
          dstTy.beq retTy = true ∧
          calleeLocals = initLocalsLoop calleeBody argVals 0 calleeBody.locals ∧
          s' = {
            frames := {
              defId := calleeDefId
              blockIdx := 0
              stmtIdx := 0
              locals := calleeLocals
              sysrootOp? := sysrootOp?
              retDst? := some dst
              retTarget? := target
            } :: { f with locals := callerLocals' } :: callers
            callerMem := cm
            mem := amem
          } ∧
          let oldFr := mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'
          let calleeCtx := SimFrameCtx.call rp.types (ctx.below.push oldFr) (some (ctx.below.size + 1))
            calleeFnTag ctx.below.size dst.localId dstTy target
          let calleeCache := calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals
          res = (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals
            calleeLocals calleeCache mem ctrl cm, .ok ())) := by
  intro st funcOp miriTerm res
  have h_locs : decodeLocalTys rp.types rbody.locals = some body.locals := by
    dsimp only [decodeBody] at h_bdec
    cases h_l : decodeLocalTys rp.types rbody.locals with
    | none => rw [h_l] at h_bdec; cases h_bdec
    | some ls =>
      rw [h_l] at h_bdec
      cases h_b : mapOption (decodeBasicBlock rp.types) rbody.basicBlocks with
      | none => rw [h_b] at h_bdec; cases h_bdec
      | some bs =>
        rw [h_b] at h_bdec
        cases h_vts : mapOption (decodeVTableDesc rp.types) rbody.vtables with
        | none => rw [h_vts] at h_bdec; cases h_bdec
        | some _ => rw [h_vts] at h_bdec; injection h_bdec with hb; subst hb; rfl
  have h_rarg_eq : calleeRbody.argumentCount = calleeBody.argumentCount := by
    dsimp only [decodeBody] at h_cbdec
    cases h_l : decodeLocalTys rp.types calleeRbody.locals with
    | none => rw [h_l] at h_cbdec; cases h_cbdec
    | some ls =>
      rw [h_l] at h_cbdec
      cases h_b : mapOption (decodeBasicBlock rp.types) calleeRbody.basicBlocks with
      | none => rw [h_b] at h_cbdec; cases h_cbdec
      | some bs =>
        rw [h_b] at h_cbdec
        cases h_vts : mapOption (decodeVTableDesc rp.types) calleeRbody.vtables with
        | none => rw [h_vts] at h_cbdec; cases h_cbdec
        | some _ => rw [h_vts] at h_cbdec; injection h_cbdec with hb; subst hb; rfl
  have h_cta_orig := h_call_admitted
  dsimp only [callTargetAdmitted] at h_call_admitted
  simp only [Bool.and_eq_true] at h_call_admitted
  let ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h_dst_pe⟩, h_disj⟩, h_argc_beq⟩, h_blt_bool⟩, h_dst_ret_pair⟩, h_cmatch⟩ :=
    h_call_admitted
  have h_argc : args.length = calleeBody.argumentCount := Nat.eq_of_beq_eq_true h_argc_beq
  have h_blt : calleeBody.argumentCount < calleeBody.locals.length := nat_lt_of_blt_eq_true h_blt_bool
  have h_dst_info : ∃ dstTy retTy,
      MirSemantics.getElem? body.locals dst.localId = some dstTy ∧
      MirSemantics.getElem? calleeBody.locals 0 = some retTy ∧
      isSupportedScalarOrUnitTy dstTy = true ∧ dstTy.beq retTy = true := by
    cases h_dl : MirSemantics.getElem? body.locals dst.localId with
    | none => rw [h_dl] at h_dst_ret_pair; cases h_dst_ret_pair
    | some dTy =>
      cases h_rl : MirSemantics.getElem? calleeBody.locals 0 with
      | none => rw [h_dl, h_rl] at h_dst_ret_pair; cases h_dst_ret_pair
      | some rTy =>
        rw [h_dl, h_rl, Bool.and_eq_true] at h_dst_ret_pair
        exact ⟨dTy, rTy, rfl, rfl, h_dst_ret_pair.1, h_dst_ret_pair.2⟩
  let ⟨dstTy, retTy, h_dst_ty, h_ret_ty, h_dst_supp, h_dst_ret_beq⟩ := h_dst_info
  let ⟨dstSlot, h_dst_slot⟩ := getElem?_some_of_length_eq (SlotsMatchTys.length_eq h_inv).symm h_dst_ty
  let ⟨_b_dst_cb, h_dst_cb⟩ := mirGetElem?_some_of_lt (xs := callerCache) (i := dst.localId) (by rw [h_c_len]; exact mirGetElem?_lt_of_some h_dst_ty)
  have h_rdst_inv := decodePlace_inv h_ddst
  have h_miri_rdst : toMiriPlace rdst = { localId := dst.localId, projection := Array.empty } := by
    dsimp only [toMiriPlace]; rw [h_rdst_inv.2.trans h_dst_pe, h_rdst_inv.1]; rfl
  have h_rdisj : refMoveDefinitelyDisjoint rargs rdst = true := by
    rw [refMoveDefinitelyDisjoint_eq_moveDefinitelyDisjoint h_dargs h_ddst]; exact h_disj
  have h_eval_call_term_unfold :
      evalCallTerminator body bb f callers amem cm calleeDefId sysrootOp? calleeBody args dst target unwind =
        match evalCallArgs body.locals f.locals amem
            (args.any fun a => match a with | .move _ => true | _ => false) args
            (List.take calleeBody.argumentCount (List.drop 1 calleeBody.locals)) with
        | .error k => .fault k
        | .ok (argVals, callerLocals', mem') =>
          match MirSemantics.getElem? callerLocals' dst.localId with
          | none => .fault .unsupported
          | some .dead => .fault .undefined
          | some (.indirect _) => .fault .unsupported
          | some (.partialTuple _) | some (.movedEnumDiscr _) => .fault .unsupported
          | some (.immediate _) =>
            .step {
              frames := {
                defId := calleeDefId
                blockIdx := 0
                stmtIdx := 0
                locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals
                sysrootOp? := sysrootOp?
                retDst? := some dst
                retTarget? := target
              } :: { f with locals := callerLocals' } :: callers
              callerMem := cm
              mem := mem'
            } := by
    dsimp only [evalCallTerminator]
    rw [h_cta_orig, h_not_ext, h_nb, h_sa, h_dv, h_cv, h_av, h_csupp]
    rfl
  let calls := Miri.Interpreter.ExecutionMachine.callHooks (refExecCfg rp) refLimits
  have h_fi0 : calls.frameIndex st = .ok ctx.below.size st :=
    callHooks_frameIndex_ok rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals callerCache mem ctrl cm
  have h_gf0 : calls.getFrame st =
      .ok (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals callerCache) st :=
    currentFrame_mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals callerCache mem ctrl cm
  have h_ep : calls.evalPlace c (toMiriPlace rdst) false st =
      .ok (.frameLocal ctx.below.size dst.localId none (refLocalLayoutForTy rp.types dstTy)
          (.ofAllocationToken 0))
        (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
          (cacheTouch callerCache dst.localId) mem ctrl cm) := by
    rw [h_miri_rdst]
    exact callHooks_evalPlace_local_ok rp c ctx rbody f.blockIdx f.stmtIdx body.locals
      f.locals callerCache mem ctrl cm dst.localId false dstTy dstSlot h_locs h_c_len h_dst_ty h_dst_slot
  let cache1 := cacheTouch callerCache dst.localId
  have h_c1_len : cache1.length = body.locals.length := by rw [cacheTouch_length, h_c_len]
  have h_ea := evalCalleeAndArgs_ref_eq rp c ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache1
    mem ctrl cm calleeFnTag calleeRbody calleeBody.locals rargs args rdst h_locs h_c1_len h_inv
    h_callee h_rdisj h_dargs (h_argc.trans h_rarg_eq.symm) (by rw [h_rarg_eq]; exact h_blt)
    (by rw [h_rarg_eq]; exact h_cmatch)
  have h_opt_vs := evalCallArgsOpt_vs_evalCallArgs body.locals amem
    (args.any fun a => match a with | .move _ => true | _ => false) f.locals args
    (List.take calleeBody.argumentCount (List.drop 1 calleeBody.locals)) h_inv h_cmatch
  rw [h_eval_call_term_unfold]
  have h_cf_unfold :
      res =
        let oldIndex := st.stack.frames.size
        let oldLoc := st.stack.currentFrame?.map (·.location)
        let r := Miri.Interpreter.MachineHooks.run
          (Miri.Interpreter.Call.evalCallTerminator calls c 8 miriTerm) st
        match r.2 with
        | .error error => (r.1, .error error)
        | .ok () =>
          if target.isSome && r.1.stack.frames.size == oldIndex &&
              r.1.stack.currentFrame?.map (·.location) == oldLoc then
            (r.1, .error (.invalidProgram "evaluating this call made no progress"))
          else (r.1, .ok ()) := rfl
  rw [h_cf_unfold]
  have h_ect_eq :
      Miri.Interpreter.Call.evalCallTerminator calls c 8 miriTerm st =
        EStateM.bind
          (Miri.Interpreter.Call.evalCalleeAndArgs calls c funcOp
            ⟨rargs.map (toMiriSpannedOperand rp.types)⟩ (toMiriPlace rdst))
          (fun evaluated =>
            EStateM.bind
              (Miri.Interpreter.Call.initFnCall calls c 8 {
                callee := evaluated.callee
                callerAbi := evaluated.callerAbi
                callerFnAbi := evaluated.fnAbi
                args := evaluated.args
                withCallerLocation := evaluated.withCallerLocation
                destination := .frameLocal ctx.below.size dst.localId none
                  (refLocalLayoutForTy rp.types dstTy) (.ofAllocationToken 0)
                target := target
                unwind := if Option.any calls.abiCanUnwind evaluated.fnAbi = true then
                    toMiriUnwindAction unwind else .Unreachable
                tempAllocs := evaluated.tempAllocs
              })
              fun _ =>
                EStateM.bind calls.stackIsEmpty fun __do_lift =>
                  if __do_lift = true then pure ()
                  else
                    EStateM.bind calls.frameIndex fun __do_lift =>
                      if (__do_lift == ctx.below.size) = true then
                        EStateM.bind calls.getFrame fun __do_lift =>
                          if (__do_lift.location == (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx
                              body.locals f.locals callerCache).location) = true then
                            throw (Miri.Interpreter.StepError.invalidProgram "evaluating this call made no progress")
                          else pure ()
                      else pure ())
          (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache1 mem ctrl cm) := by
    dsimp only [Miri.Interpreter.Call.evalCallTerminator, miriTerm, bind, Bind.bind]
    rw [eStateM_bind_ok h_fi0, eStateM_bind_ok h_gf0]
    rw [eStateM_bind_ok h_ep]
  dsimp only [Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
  rw [h_ect_eq]
  dsimp only at h_ea
  rw [h_rarg_eq] at h_ea
  cases h_opt : evalCallArgsOpt body.locals f.locals args (List.take calleeBody.argumentCount (List.drop 1 calleeBody.locals)) with
  | error k =>
    rw [h_opt] at h_ea h_opt_vs
    dsimp only at h_opt_vs
    let ⟨hk_eq, err, st', h_ea_err, h_fk⟩ := h_ea
    rw [h_opt_vs.2, eStateM_bind_err h_ea_err]
    exact ⟨err, st', rfl, h_opt_vs.1.symm ▸ h_fk⟩
  | ok pair =>
    cases pair with
    | mk pairs callerLocals' =>
      rw [h_opt] at h_ea h_opt_vs
      dsimp only at h_opt_vs
      let ⟨cache', calleeAbi, h_abi_ok, h_c'_eq, h_c'_len, h_c'_pres, h_inv', h_ea_ok⟩ := h_ea
      rw [eStateM_bind_ok h_ea_ok]
      dsimp only
      have h_abi_canu : calls.abiCanUnwind calleeAbi = false := by
        dsimp only [refFnAbiOfBody] at h_abi_ok
        cases h_ne : (List.take calleeRbody.argumentCount (List.drop 1 calleeBody.locals)).length !=
            calleeRbody.argumentCount <;> rw [h_ne] at h_abi_ok
        · rw [h_ret_ty] at h_abi_ok
          injection h_abi_ok with h_fa
          rw [← h_fa]; rfl
        · cases h_abi_ok
      rw [show Option.any calls.abiCanUnwind (some calleeAbi) = false from h_abi_canu, ite_false_eq]
      let ⟨h_pairs_len, _, h_pairs_match⟩ :=
        evalCallArgsOpt_pairs_match body.locals calleeBody f.locals callerLocals' args pairs
          h_inv h_blt h_opt
      have h_disj_mv : ∀ p, p ∈ MirSemantics.movePlaceList args → p.localId ≠ dst.localId := by
        intro p hp
        let ⟨rp', hrp', hid⟩ := movePlaceList_decode_eq rp.types rargs args h_dargs p hp
        have h_rdst_ne : rp'.localId ≠ rdst.localId :=
          refPlacesDisjointAux_not_mem_end (refMovePlaceList rargs) [] rdst h_rdisj rp' hrp'
        rw [hid, ← h_rdst_inv.1]
        exact h_rdst_ne
      have h_dst_same : MirSemantics.getElem? callerLocals' dst.localId = some dstSlot :=
        (evalCallArgsOpt_dst_preserved body.locals dst.localId f.locals callerLocals' args
          (List.take calleeBody.argumentCount (List.drop 1 calleeBody.locals)) pairs h_disj_mv h_opt).trans
          h_dst_slot
      have h_dst_sm : SlotMatchesTy dstTy dstSlot := SlotsMatchTys.getElem? h_inv' h_dst_ty h_dst_same
      have h_dst_c1 : MirSemantics.getElem? cache1 dst.localId = some true :=
        getElem?_cacheTouch_self h_dst_cb
      have h_dst_c' : MirSemantics.getElem? cache' dst.localId = some true := h_c'_pres dst.localId h_dst_c1
      have h_ct_c' : cacheTouch cache' dst.localId = cache' := cacheTouch_eq_self_of_true h_dst_c'
      cases dstSlot with
      | indirect _ => cases h_dst_sm
      | partialTuple _ | movedEnumDiscr _ => cases h_dst_sm
      | dead =>
        have h_ifc := initFnCall_ref_eq rp c ctx rbody calleeRbody body calleeBody f.blockIdx f.stmtIdx
          callerLocals' cache' mem ctrl cm calleeFnTag dst dstTy target calleeAbi pairs none true
          h_bdec h_cbdec h_callee h_abi_ok h_c'_len h_tr h_csupp h_blt_bool h_sa h_nb h_dst_ty
          (by rw [h_ret_ty]; exact h_dst_ret_beq) h_dst_same h_pairs_len h_pairs_match
        dsimp only [ite_true] at h_ifc
        let ⟨err, st', h_ifc_err, h_fk⟩ := h_ifc
        rw [eStateM_bind_err h_ifc_err]
        cases h_asv : allSomeVals pairs with
        | none =>
          rw [h_asv] at h_opt_vs
          rw [h_opt_vs]
          dsimp only
          exact ⟨err, st', rfl, h_fk⟩
        | some _ =>
          rw [h_asv] at h_opt_vs
          rw [h_opt_vs]
          dsimp only
          rw [h_dst_same]
          exact ⟨err, st', rfl, h_fk⟩
      | immediate optDstVal =>
        have h_ifc := initFnCall_ref_eq rp c ctx rbody calleeRbody body calleeBody f.blockIdx f.stmtIdx
          callerLocals' cache' mem ctrl cm calleeFnTag dst dstTy target calleeAbi pairs optDstVal false
          h_bdec h_cbdec h_callee h_abi_ok h_c'_len h_tr h_csupp h_blt_bool h_sa h_nb h_dst_ty
          (by rw [h_ret_ty]; exact h_dst_ret_beq) h_dst_same h_pairs_len h_pairs_match
        dsimp only [ite_false] at h_ifc
        cases h_asv : allSomeVals pairs with
        | none =>
          rw [h_asv] at h_ifc h_opt_vs
          dsimp only at h_ifc
          let ⟨err, st', h_ifc_err, h_fk⟩ := h_ifc
          rw [h_opt_vs, eStateM_bind_err h_ifc_err]
          exact ⟨err, st', rfl, h_fk⟩
        | some argVals =>
          rw [h_asv] at h_ifc h_opt_vs
          dsimp only at h_ifc
          rw [h_ct_c'] at h_ifc
          rw [h_opt_vs]
          dsimp only
          rw [h_dst_same]
          dsimp only
          rw [eStateM_bind_ok h_ifc]
          have h_prog_ok :
              (EStateM.bind calls.stackIsEmpty fun __do_lift =>
                if __do_lift = true then pure ()
                else
                  EStateM.bind calls.frameIndex fun __do_lift =>
                    if (__do_lift == ctx.below.size) = true then
                      EStateM.bind calls.getFrame fun __do_lift =>
                        if (__do_lift.location == (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx
                            body.locals f.locals callerCache).location) = true then
                          throw (Miri.Interpreter.StepError.invalidProgram "evaluating this call made no progress")
                        else pure ()
                    else pure ())
              (mkGenSimState rp
                (SimFrameCtx.call rp.types (ctx.below.push
                    (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' cache'))
                  (some (ctx.below.size + 1)) calleeFnTag ctx.below.size dst.localId dstTy target)
                calleeRbody 0 0 calleeBody.locals (initLocalsLoop calleeBody argVals 0 calleeBody.locals)
                (calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals) mem ctrl cm) =
              .ok () (mkGenSimState rp
                (SimFrameCtx.call rp.types (ctx.below.push
                    (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' cache'))
                  (some (ctx.below.size + 1)) calleeFnTag ctx.below.size dst.localId dstTy target)
                calleeRbody 0 0 calleeBody.locals (initLocalsLoop calleeBody argVals 0 calleeBody.locals)
                (calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals) mem ctrl cm) := by
            have h_se :
                calls.stackIsEmpty
                  (mkGenSimState rp
                    (SimFrameCtx.call rp.types (ctx.below.push
                        (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' cache'))
                      (some (ctx.below.size + 1)) calleeFnTag ctx.below.size dst.localId dstTy target)
                    calleeRbody 0 0 calleeBody.locals (initLocalsLoop calleeBody argVals 0 calleeBody.locals)
                    (calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals) mem ctrl cm) =
                .ok false
                  (mkGenSimState rp
                    (SimFrameCtx.call rp.types (ctx.below.push
                        (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' cache'))
                      (some (ctx.below.size + 1)) calleeFnTag ctx.below.size dst.localId dstTy target)
                    calleeRbody 0 0 calleeBody.locals (initLocalsLoop calleeBody argVals 0 calleeBody.locals)
                    (calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals) mem ctrl cm) := by
              dsimp only [calls, Miri.Interpreter.ExecutionMachine.callHooks, refExecCfg,
                Miri.Interpreter.ExecutionMachine.withValidation, Miri.Interpreter.ExecutionCalls.make,
                mkGenSimState, mkRefMiriStackState, bind, Bind.bind, EStateM.bind,
                get, getThe, MonadStateOf.get, EStateM.get, pure, Pure.pure, EStateM.pure,
                Array.isEmpty]
              rw [Array.size_push]
              rfl
            rw [eStateM_bind_ok h_se, ite_false_eq]
            dsimp only [bind, Bind.bind, pure, Pure.pure]
            have h_fi1 := callHooks_frameIndex_ok rp
              (SimFrameCtx.call rp.types (ctx.below.push
                  (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' cache'))
                (some (ctx.below.size + 1)) calleeFnTag ctx.below.size dst.localId dstTy target)
              calleeRbody 0 0 calleeBody.locals (initLocalsLoop calleeBody argVals 0 calleeBody.locals)
              (calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals) mem ctrl cm
            dsimp only [calls]
            rw [eStateM_bind_ok h_fi1]
            have h_sz_ne :
                ((SimFrameCtx.call rp.types (ctx.below.push
                    (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' cache'))
                  (some (ctx.below.size + 1)) calleeFnTag ctx.below.size dst.localId dstTy target).below.size ==
                  ctx.below.size) = false := by
              dsimp only [SimFrameCtx.call]
              rw [Array.size_push]
              exact beq_false_of_ne (Nat.ne_of_gt (Nat.lt_succ_self _))
            exact congrFun (by rw [h_sz_ne, ite_false_eq] : _ = EStateM.pure ()) _
          rw [h_prog_ok]
          dsimp only
          have h_cf_sz :
              ((mkGenSimState rp
                  (SimFrameCtx.call rp.types (ctx.below.push
                      (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' cache'))
                    (some (ctx.below.size + 1)) calleeFnTag ctx.below.size dst.localId dstTy target)
                  calleeRbody 0 0 calleeBody.locals (initLocalsLoop calleeBody argVals 0 calleeBody.locals)
                  (calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals) mem ctrl cm).stack.frames.size ==
                st.stack.frames.size) = false := by
            dsimp only [st, mkGenSimState, mkRefMiriStackState, SimFrameCtx.call]
            rw [Array.size_push, Array.size_push, Array.size_push]
            exact beq_false_of_ne (Nat.ne_of_gt (Nat.lt_succ_self _))
          rw [show (target.isSome && _ && _) = false from by
            cases h_tg : target.isSome <;> simp [h_cf_sz]]
          rw [ite_false_eq]
          exact ⟨callerLocals', cache', h_c'_eq, h_c'_len, h_inv', h_dst_c',
            dstTy, retTy, initLocalsLoop calleeBody argVals 0 calleeBody.locals, argVals,
            h_dst_ty, h_dst_supp, h_ret_ty, h_dst_ret_beq, rfl, rfl, rfl⟩

private theorem sysrootNumBody_assignTypesValid (op : SysrootNumOp) :
    assignTypesValid (sysrootNumBody op) = true := by
  cases op with | mk k w s =>
  cases k <;> cases w <;> cases s <;> rfl

namespace StmtTermStepInternal
theorem callTerminator_sysroot_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (body : Body)
    (rbb : RefBasicBlock) (bb : BasicBlock) (f : FrameState) (callers : List FrameState)
    (callerCache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory) (amem : MemoryState)
    (op : SysrootNumOp) (rargs : List RefOperand) (args : List Operand)
    (rdst : RefPlace) (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_rbb : MirSemantics.getElem? rbody.basicBlocks f.blockIdx = some rbb)
    (h_rbb_dec : decodeBasicBlock rp.types rbb = some bb)
    (h_rt : rbb.terminator = .sysrootCall op rargs rdst target unwind)
    (h_c_len : callerCache.length = body.locals.length)
    (h_tr : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel?)
    (h_loc : ctx.locOverride = none)
    (h_inv : SlotsMatchTys body.locals f.locals)
    (h_cta : callTargetAdmitted body bb (sysrootNumBody op) args dst target unwind = true)
    (h_dargs : mapOption (decodeOperand rp.types) rargs = some args)
    (h_ddst : decodePlace rp.types rdst = some dst) :
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals callerCache mem ctrl cm
    let miriTerm := toMiriTerminator rp.types rbb.terminator
    let res := (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).terminator c miriTerm st
    match evalCallTerminator body bb f callers amem cm 0 (some op) (sysrootNumBody op) args dst target unwind with
    | .fault k =>
      ∃ err st', res = (st', .error err) ∧ stepErrorFaultKind err = some k
    | .done _ => False
    | .step s' =>
      ∃ callerLocals' callerCache',
        callerCache' = callCacheTouch dst.localId args callerCache ∧
        callerCache'.length = body.locals.length ∧
        SlotsMatchTys body.locals callerLocals' ∧
        MirSemantics.getElem? callerCache' dst.localId = some true ∧
        (∃ dstTy retTy calleeLocals argVals,
          MirSemantics.getElem? body.locals dst.localId = some dstTy ∧
          isSupportedScalarOrUnitTy dstTy = true ∧
          MirSemantics.getElem? (sysrootNumBody op).locals 0 = some retTy ∧
          dstTy.beq retTy = true ∧
          calleeLocals = initLocalsLoop (sysrootNumBody op) argVals 0 (sysrootNumBody op).locals ∧
          s' = {
            frames := {
              defId := 0
              blockIdx := 0
              stmtIdx := 0
              locals := calleeLocals
              sysrootOp? := some op
              retDst? := some dst
              retTarget? := target
            } :: { f with locals := callerLocals' } :: callers
            callerMem := cm
            mem := amem
          } ∧
          let oldFr := mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'
          let calleeCtx := SimFrameCtx.call rp.types (ctx.below.push oldFr) (some (ctx.below.size + 1))
            (fnTagForSysroot op) ctx.below.size dst.localId dstTy target
          let calleeCache := calleeInitCacheLoop (sysrootNumBody op).argumentCount 0 (sysrootNumBody op).locals
          res = (mkGenSimState rp calleeCtx (sysrootNumRefBody rp.types op) 0 0 (sysrootNumBody op).locals
            calleeLocals calleeCache mem ctrl cm, .ok ())) := by
  intro st miriTerm res
  have h_dst_ty_int : ∃ dstTy,
      MirSemantics.getElem? body.locals dst.localId = some dstTy ∧
      dstTy.beq (.int op.width op.signed) = true := by
    have h_cta' := h_cta
    dsimp only [callTargetAdmitted] at h_cta'
    simp only [Bool.and_eq_true] at h_cta'
    have h_pair := h_cta'.1.2
    cases h_dl : MirSemantics.getElem? body.locals dst.localId with
    | none => rw [h_dl] at h_pair; cases h_pair
    | some dTy =>
      rw [h_dl] at h_pair
      have h_rl : MirSemantics.getElem? (sysrootNumBody op).locals 0 = some (.int op.width op.signed) := rfl
      rw [h_rl, Bool.and_eq_true] at h_pair
      exact ⟨dTy, rfl, h_pair.2⟩
  let ⟨dstTy, h_dst_ty, h_dreq⟩ := h_dst_ty_int
  have h_dst_eq : dstTy = .int op.width op.signed := MirTy.eq_of_beq h_dreq
  rw [h_dst_eq] at h_dst_ty
  let ⟨_, _, h_in⟩ := decodeBody_local_mem_types h_bdec h_dst_ty
  have h_cbdec : decodeBody rp.types (sysrootNumRefBody rp.types op) = some (sysrootNumBody op) :=
    decodeBody_sysrootNumRefBody rp op h_in
  have h_callee_res : refResolveCalleeBody rp (fnTagForSysroot op) =
      some (sysrootNumRefBody rp.types op, (sysrootNumBody op).locals) := by
    dsimp only [refResolveCalleeBody, fnTagForSysroot]
    have h_mod : (2 * sysrootNumOpCode op + 1).mod 2 = 1 := by
      change HMod.hMod (2 * sysrootNumOpCode op + 1) 2 = 1
      rw [Nat.mul_add_mod]
    have h_div : (2 * sysrootNumOpCode op + 1).div 2 = sysrootNumOpCode op := by
      change HDiv.hDiv (2 * sysrootNumOpCode op + 1) 2 = sysrootNumOpCode op
      rw [Nat.mul_add_div (by decide : 0 < 2)]
      exact Nat.add_zero _
    rw [h_mod, h_div, show ((1 == 0) = false) from rfl, ite_false_eq, sysrootNumOpOfCode_eq]
    rfl
  have h_comm := callTerminator_common_ref_eq rp c ctx rbody (sysrootNumRefBody rp.types op)
    body (sysrootNumBody op) rbb bb f callers callerCache mem ctrl cm amem 0 (fnTagForSysroot op) (some op)
    rargs args rdst dst target unwind h_bdec h_rbb h_rbb_dec h_c_len h_tr h_loc h_inv
    h_callee_res h_cbdec h_dargs h_ddst h_cta
    rfl rfl rfl rfl rfl (sysrootNumBody_assignTypesValid op) (by cases op.kind <;> rfl)
  dsimp only [res, miriTerm]
  rw [h_rt]
  exact h_comm
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem callTerminator_crate_ref_eq (rp : RefProg) (p : Program) (c : Choice)
    (ctx : SimFrameCtx) (rbody calleeRbody : RefBody) (body calleeBody : Body)
    (rbb : RefBasicBlock) (bb : BasicBlock) (f : FrameState) (callers : List FrameState)
    (callerCache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory) (amem : MemoryState)
    (calleeDefId : DefId) (rargs : List RefOperand) (args : List Operand)
    (rdst : RefPlace) (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
    (_h_pdec : decodeProg rp = some p)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_rbb : MirSemantics.getElem? rbody.basicBlocks f.blockIdx = some rbb)
    (h_rbb_dec : decodeBasicBlock rp.types rbb = some bb)
    (h_rt : rbb.terminator = .call calleeDefId rargs rdst target unwind)
    (h_c_len : callerCache.length = body.locals.length)
    (h_tr : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel?)
    (h_loc : ctx.locOverride = none)
    (h_inv : SlotsMatchTys body.locals f.locals)
    (h_rcbody : MirSemantics.getElem? rp.bodies calleeDefId = some calleeRbody)
    (h_cbdec : decodeBody rp.types calleeRbody = some calleeBody)
    (h_cta : callTargetAdmitted body bb calleeBody args dst target unwind = true)
    (h_dargs : mapOption (decodeOperand rp.types) rargs = some args)
    (h_ddst : decodePlace rp.types rdst = some dst)
    (h_csat : callBodyStaticAdmitted p calleeBody = true) :
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals callerCache mem ctrl cm
    let miriTerm := toMiriTerminator rp.types rbb.terminator
    let res := (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits).terminator c miriTerm st
    match evalCallTerminator body bb f callers amem cm calleeDefId none calleeBody args dst target unwind with
    | .fault k =>
      ∃ err st', res = (st', .error err) ∧ stepErrorFaultKind err = some k
    | .done _ => False
    | .step s' =>
      ∃ callerLocals' callerCache',
        callerCache' = callCacheTouch dst.localId args callerCache ∧
        callerCache'.length = body.locals.length ∧
        SlotsMatchTys body.locals callerLocals' ∧
        MirSemantics.getElem? callerCache' dst.localId = some true ∧
        (∃ dstTy retTy calleeLocals argVals,
          MirSemantics.getElem? body.locals dst.localId = some dstTy ∧
          isSupportedScalarOrUnitTy dstTy = true ∧
          MirSemantics.getElem? calleeBody.locals 0 = some retTy ∧
          dstTy.beq retTy = true ∧
          calleeLocals = initLocalsLoop calleeBody argVals 0 calleeBody.locals ∧
          s' = {
            frames := {
              defId := calleeDefId
              blockIdx := 0
              stmtIdx := 0
              locals := calleeLocals
              sysrootOp? := none
              retDst? := some dst
              retTarget? := target
            } :: { f with locals := callerLocals' } :: callers
            callerMem := cm
            mem := amem
          } ∧
          let oldFr := mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals callerLocals' callerCache'
          let calleeCtx := SimFrameCtx.call rp.types (ctx.below.push oldFr) (some (ctx.below.size + 1))
            (fnTagForCrate calleeDefId) ctx.below.size dst.localId dstTy target
          let calleeCache := calleeInitCacheLoop calleeBody.argumentCount 0 calleeBody.locals
          res = (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals
            calleeLocals calleeCache mem ctrl cm, .ok ())) := by
  intro st miriTerm res
  have h_clocs : decodeLocalTys rp.types calleeRbody.locals = some calleeBody.locals := by
    dsimp only [decodeBody] at h_cbdec
    cases h_l : decodeLocalTys rp.types calleeRbody.locals with
    | none => rw [h_l] at h_cbdec; cases h_cbdec
    | some ls =>
      rw [h_l] at h_cbdec
      cases h_b : mapOption (decodeBasicBlock rp.types) calleeRbody.basicBlocks with
      | none => rw [h_b] at h_cbdec; cases h_cbdec
      | some bs =>
        rw [h_b] at h_cbdec
        cases h_vts : mapOption (decodeVTableDesc rp.types) calleeRbody.vtables with
        | none => rw [h_vts] at h_cbdec; cases h_cbdec
        | some _ => rw [h_vts] at h_cbdec; injection h_cbdec with hb; subst hb; rfl
  have h_callee_res : refResolveCalleeBody rp (fnTagForCrate calleeDefId) =
      some (calleeRbody, calleeBody.locals) := by
    dsimp only [refResolveCalleeBody, fnTagForCrate]
    have h_mod : (2 * calleeDefId).mod 2 = 0 := by
      change HMod.hMod (2 * calleeDefId) 2 = 0
      rw [Nat.mul_comm]; exact Nat.mul_mod_left calleeDefId 2
    have h_div : (2 * calleeDefId).div 2 = calleeDefId := by
      change HDiv.hDiv (2 * calleeDefId) 2 = calleeDefId
      exact Nat.mul_div_right calleeDefId (by decide)
    rw [h_mod, h_div, show ((0 == 0) = true) from rfl, ite_true_eq, h_rcbody]
    dsimp only
    rw [h_clocs]
  dsimp only [callBodyStaticAdmitted, singleBodyStaticAdmitted] at h_csat
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h_csat
  let ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h_not_ext⟩, h_nb⟩, _⟩, h_sa⟩, h_dv⟩, h_cv⟩, _⟩, h_csupp⟩, _⟩, h_av⟩ :=
    h_csat
  have h_comm := callTerminator_common_ref_eq rp c ctx rbody calleeRbody body calleeBody rbb bb f callers
    callerCache mem ctrl cm amem calleeDefId (fnTagForCrate calleeDefId) none
    rargs args rdst dst target unwind h_bdec h_rbb h_rbb_dec h_c_len h_tr h_loc h_inv
    h_callee_res h_cbdec h_dargs h_ddst h_cta h_not_ext h_nb h_sa h_dv h_cv h_av h_csupp
  dsimp only [res, miriTerm]
  rw [h_rt]
  exact h_comm
end StmtTermStepInternal

end Anneal.MirCorrespondence
