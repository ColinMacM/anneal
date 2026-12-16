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

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open StmtTermStepInternal

/-!
# Callee Resolution, Liveness Analysis, and Frame Push Correspondence
(`Anneal.MirCorrespondence.StmtTermStep.CallPush`)

Crate/sysroot callee resolution, `alwaysLiveVarsAndTemps` equivalence,
`moveDefinitelyDisjoint` correspondence, and stack frame push lemmas
(`pushDone_ref_eq`, `pushRaw_ref_eq`).
-/

private theorem sysrootNumOpOfCode_code (op : SysrootNumOp) :
    sysrootNumOpOfCode (sysrootNumOpCode op) = some op := by
  cases op with
  | mk k w s => cases k <;> cases w <;> cases s <;> rfl

private theorem fnTagForCrate_mod_div (defId : DefId) :
    ((fnTagForCrate defId).mod 2 == 0) = true ∧
      (fnTagForCrate defId).div 2 = defId := by
  dsimp only [fnTagForCrate]
  constructor
  · have h_m : (2 * defId).mod 2 = 0 := by
      change HMod.hMod (2 * defId) 2 = 0
      exact Nat.mul_mod_right 2 defId
    rw [h_m]; rfl
  · change HDiv.hDiv (2 * defId) 2 = defId
    exact Nat.mul_div_right defId (by decide)

private theorem fnTagForSysroot_mod_div (op : SysrootNumOp) :
    ((fnTagForSysroot op).mod 2 == 0) = false ∧
      (fnTagForSysroot op).div 2 = sysrootNumOpCode op := by
  dsimp only [fnTagForSysroot]
  constructor
  · have h_m : (2 * sysrootNumOpCode op + 1).mod 2 = 1 := by
      change HMod.hMod (2 * sysrootNumOpCode op + 1) 2 = 1
      rw [Nat.mul_add_mod]
    rw [h_m]; rfl
  · change HDiv.hDiv (2 * sysrootNumOpCode op + 1) 2 = sysrootNumOpCode op
    rw [Nat.mul_add_div (by decide : 0 < 2)]
    exact Nat.add_zero _

namespace StmtTermStepInternal
theorem refResolveCalleeBody_crate (rp : RefProg) (defId : DefId)
    (rbody : RefBody) (localTys : List MirTy)
    (h_get : MirSemantics.getElem? rp.bodies defId = some rbody)
    (h_locs : decodeLocalTys rp.types rbody.locals = some localTys) :
    refResolveCalleeBody rp (fnTagForCrate defId) = some (rbody, localTys) := by
  let ⟨h_mod, h_div⟩ := fnTagForCrate_mod_div defId
  dsimp only [refResolveCalleeBody]
  rw [h_mod, ite_true_eq, h_div, h_get]
  dsimp only
  rw [h_locs]
end StmtTermStepInternal

private theorem sysrootNumRefBody_decode_of_types (types : List MirTy)
    (op : SysrootNumOp) {tid : TyId}
    (h_mem : MirSemantics.getElem? types tid = some (.int op.width op.signed)) :
    decodeLocalTys types (sysrootNumRefBody types op).locals =
        some [.int op.width op.signed, .int op.width op.signed,
          .int op.width op.signed] ∧
      decodeBody types (sysrootNumRefBody types op) = some (sysrootNumBody op) := by
  have h_res : MirSemantics.getElem? types (tyIdFor types (.int op.width op.signed)) =
      some (.int op.width op.signed) := (resolveTy_tyIdFor_of_mem h_mem).1
  have h_locs :
      decodeLocalTys types (sysrootNumRefBody types op).locals =
        some [.int op.width op.signed, .int op.width op.signed,
          .int op.width op.signed] := by
    dsimp only [sysrootNumRefBody, decodeLocalTys, mapOption, optMap, optMap2]
    rw [h_res]
  refine ⟨h_locs, ?_⟩
  dsimp only [decodeBody]
  rw [h_locs]
  dsimp only [sysrootNumRefBody, mapOption, decodeBasicBlock, decodeStmt,
    decodePlace, decodeRvalue, decodeOperand, decodeTerminator, optMap, optMap2,
    sysrootNumBody]
  cases op.kind <;> rfl

namespace StmtTermStepInternal
theorem refResolveCalleeBody_sysroot (rp : RefProg) (op : SysrootNumOp) :
    refResolveCalleeBody rp (fnTagForSysroot op) =
      some (sysrootNumRefBody rp.types op,
        [.int op.width op.signed, .int op.width op.signed, .int op.width op.signed]) := by
  let ⟨h_mod, h_div⟩ := fnTagForSysroot_mod_div op
  dsimp only [refResolveCalleeBody]
  rw [h_mod, ite_false_eq, h_div, sysrootNumOpOfCode_code]
end StmtTermStepInternal

private theorem sysrootNumBody_static_ok (op : SysrootNumOp) :
    (sysrootNumBody op).argumentCount.blt (sysrootNumBody op).locals.length = true ∧
      storageAnnotationsInBounds (sysrootNumBody op) = true ∧
      discriminantTypesValid (sysrootNumBody op) = true ∧
      castTypesValid (sysrootNumBody op) = true ∧
      assignTypesValid (sysrootNumBody op) = true ∧
      (sysrootNumBody op).locals.all isSupportedScalarOrUnitTy = true ∧
      (sysrootNumBody op).basicBlocks.isEmpty = false := by
  cases op with
  | mk k w s => cases k <;> cases w <;> cases s <;> decide

namespace StmtTermStepInternal
theorem all_getElem?_eq_true {α : Type} {xs : List α} {p : α → Bool} {i : Nat}
    {x : α} (h_all : xs.all p = true) (h_get : MirSemantics.getElem? xs i = some x) :
    p x = true := list_all_mirGetElem? h_all h_get
end StmtTermStepInternal

private theorem mem_of_mirGetElem? {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α},
      MirSemantics.getElem? xs i = some x → x ∈ xs
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, i + 1, _, h => List.mem_cons_of_mem _ (mem_of_mirGetElem? h)

namespace StmtTermStepInternal
theorem bodyHasAnyCall_of_call (body : Body) (idx : BasicBlockId) (bb : BasicBlock)
    (h_bb : MirSemantics.getElem? body.basicBlocks idx = some bb)
    (callee : DefId) (args : List Operand) (dst : Place)
    (tgt : Option BasicBlockId) (unwind : UnwindAction)
    (h_term : bb.terminator = .call callee args dst tgt unwind) :
    bodyHasAnyCall body = true := by
  dsimp only [bodyHasAnyCall]
  exact List.any_eq_true.mpr ⟨bb, mem_of_mirGetElem? h_bb, (by rw [h_term])⟩
end StmtTermStepInternal

private theorem bodyHasAnyCall_of_sysrootCall (body : Body) (idx : BasicBlockId) (bb : BasicBlock)
    (h_bb : MirSemantics.getElem? body.basicBlocks idx = some bb)
    (op : SysrootNumOp) (args : List Operand) (dst : Place)
    (tgt : Option BasicBlockId) (unwind : UnwindAction)
    (h_term : bb.terminator = .sysrootCall op args dst tgt unwind) :
    bodyHasAnyCall body = true := by
  dsimp only [bodyHasAnyCall]
  exact List.any_eq_true.mpr ⟨bb, mem_of_mirGetElem? h_bb, (by rw [h_term])⟩

private theorem allCallBodiesStaticAdmitted_callee (p : Program) (callerBody : Body)
    (f : FrameState) (bb : BasicBlock) (callee : DefId) (args : List Operand)
    (dst : Place) (tgt : Option BasicBlockId) (unwind : UnwindAction)
    (calleeBody : Body)
    (h_bb : MirSemantics.getElem? callerBody.basicBlocks f.blockIdx = some bb)
    (h_term : bb.terminator = .call callee args dst tgt unwind)
    (h_all_static : allCallBodiesStaticAdmitted p callerBody = true)
    (h_callee : MirSemantics.getElem? p.bodies callee = some calleeBody) :
    calleeBody.argumentCount.blt calleeBody.locals.length = true ∧
      storageAnnotationsInBounds calleeBody = true ∧
      discriminantTypesValid calleeBody = true ∧
      castTypesValid calleeBody = true ∧
      assignTypesValid calleeBody = true ∧
      callsAdmitted p calleeBody = true ∧
      allCallBodiesStaticAdmitted p calleeBody = true ∧
      calleeBody.locals.all isSupportedScalarOrUnitTy = true ∧
      calleeBody.basicBlocks.isEmpty = false := by
  have h_any : bodyHasAnyCall callerBody = true :=
    bodyHasAnyCall_of_call callerBody f.blockIdx bb h_bb callee args dst tgt unwind h_term
  dsimp only [allCallBodiesStaticAdmitted] at h_all_static
  rw [h_any, ite_true_eq, Bool.and_eq_true] at h_all_static
  have h_cs := all_getElem?_eq_true h_all_static.2 h_callee
  dsimp only [callBodyStaticAdmitted, singleBodyStaticAdmitted] at h_cs
  rw [Bool.and_eq_true] at h_cs
  let ⟨h_single, h_assign⟩ := h_cs
  simp only [Bool.and_eq_true] at h_single
  let ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h_nb⟩, h_arg⟩, h_sa⟩, h_dv⟩, h_cv⟩, _⟩, h_supp⟩, h_calls⟩ :=
    h_single
  have h_ne : calleeBody.basicBlocks.isEmpty = false := by
    cases h_e : calleeBody.basicBlocks.isEmpty with
    | false => rfl
    | true => rw [h_e] at h_nb; cases h_nb
  have h_callee_all : allCallBodiesStaticAdmitted p calleeBody = true := by
    dsimp only [allCallBodiesStaticAdmitted]
    cases h_ca : bodyHasAnyCall calleeBody with
    | false => rfl
    | true =>
      rw [ite_true_eq, Bool.and_eq_true]
      exact ⟨h_assign, h_all_static.2⟩
  exact ⟨h_arg, h_sa, h_dv, h_cv, h_assign, h_calls, h_callee_all, h_supp, h_ne⟩

private theorem refCallsAdmitted_call_elim (rp : RefProg) (localTys : List MirTy)
    (rbody : RefBody) (rbb : RefBasicBlock) (blockIdx : BasicBlockId)
    (callee : DefId) (rargs : List RefOperand) (rdst : RefPlace)
    (tgt : Option BasicBlockId) (unwind : UnwindAction)
    (h_rbb : MirSemantics.getElem? rbody.basicBlocks blockIdx = some rbb)
    (h_rterm : rbb.terminator = .call callee rargs rdst tgt unwind)
    (h_rcalls : refCallsAdmitted rp localTys rbody = true) :
    ∃ calleeRbody calleeLocalTys,
      MirSemantics.getElem? rp.bodies callee = some calleeRbody ∧
      decodeLocalTys rp.types calleeRbody.locals = some calleeLocalTys ∧
      refCallTargetAdmitted rp.types localTys rbody rbb calleeRbody.argumentCount
        calleeLocalTys rargs rdst tgt unwind = true := by
  dsimp only [refCallsAdmitted] at h_rcalls
  have h_check := list_all_mirGetElem? h_rcalls h_rbb
  rw [h_rterm] at h_check
  dsimp only at h_check
  cases h_cb : MirSemantics.getElem? rp.bodies callee with
  | none => rw [h_cb] at h_check; cases h_check
  | some calleeRbody =>
    rw [h_cb] at h_check
    dsimp only at h_check
    cases h_cl : decodeLocalTys rp.types calleeRbody.locals with
    | none => rw [h_cl] at h_check; dsimp only at h_check; cases h_check
    | some calleeLocalTys =>
      rw [h_cl] at h_check
      dsimp only at h_check
      exact ⟨calleeRbody, calleeLocalTys, rfl, h_cl, (bool_and_split h_check).2⟩

private theorem refCallsAdmitted_sysrootCall_elim (rp : RefProg) (localTys : List MirTy)
    (rbody : RefBody) (rbb : RefBasicBlock) (blockIdx : BasicBlockId)
    (op : SysrootNumOp) (rargs : List RefOperand) (rdst : RefPlace)
    (tgt : Option BasicBlockId) (unwind : UnwindAction)
    (h_rbb : MirSemantics.getElem? rbody.basicBlocks blockIdx = some rbb)
    (h_rterm : rbb.terminator = .sysrootCall op rargs rdst tgt unwind)
    (h_rcalls : refCallsAdmitted rp localTys rbody = true) :
    let ty := MirTy.int op.width op.signed
    refCallTargetAdmitted rp.types localTys rbody rbb 2 [ty, ty, ty]
      rargs rdst tgt unwind = true := by
  dsimp only [refCallsAdmitted] at h_rcalls
  have h_check := list_all_mirGetElem? h_rcalls h_rbb
  rw [h_rterm] at h_check
  exact h_check

namespace StmtTermStepInternal
theorem cacheTouch_idem (cache : List Bool) (id : Nat) :
    cacheTouch (cacheTouch cache id) id = cacheTouch cache id := by
  cases h_g : MirSemantics.getElem? (cacheTouch cache id) id with
  | none =>
    apply list_eq_of_getElem?_eq
    · rw [cacheTouch_length]
    · intro i
      have h_ge : cache.length ≤ id := by
        rw [← cacheTouch_length cache id]
        exact mirGetElem?_ge_of_none h_g
      have h_ge' : (cacheTouch cache id).length ≤ id := by
        rw [cacheTouch_length]; exact h_ge
      cases h_ci : MirSemantics.getElem? (cacheTouch cache id) i with
      | none =>
        rw [mirGetElem?_none_of_ge (by rw [cacheTouch_length]; exact mirGetElem?_ge_of_none h_ci)]
      | some b =>
        have h_lt : i < (cacheTouch cache id).length := mirGetElem?_lt_of_some h_ci
        have h_ne : id ≠ i := fun h_eq => by
          subst h_eq
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h_lt h_ge')
        rw [getElem?_cacheTouch_ne h_ne, h_ci]
  | some b =>
    cases b with
    | true => exact cacheTouch_eq_self_of_true h_g
    | false =>
      cases h_orig : MirSemantics.getElem? cache id with
      | none =>
        have h_lt : id < (cacheTouch cache id).length := mirGetElem?_lt_of_some h_g
        rw [cacheTouch_length] at h_lt
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h_lt (mirGetElem?_ge_of_none h_orig)))
      | some b₀ =>
        rw [getElem?_cacheTouch_self h_orig] at h_g
        cases h_g
end StmtTermStepInternal

private theorem calleeInitCacheLoop_length (argCount idx : Nat) :
    ∀ (tys : List MirTy), (calleeInitCacheLoop argCount idx tys).length = tys.length
  | [] => rfl
  | _ :: rest => by
    dsimp only [calleeInitCacheLoop, List.length]
    rw [calleeInitCacheLoop_length argCount (idx + 1) rest]

namespace StmtTermStepInternal
theorem getElem?_calleeInitCacheLoop (argCount : Nat) :
    ∀ (idx : Nat) (tys : List MirTy) (i : Nat) (ty : MirTy),
      MirSemantics.getElem? tys i = some ty →
      MirSemantics.getElem? (calleeInitCacheLoop argCount idx tys) i =
        some (!Nat.beq (idx + i) 0 && Nat.ble (idx + i) argCount)
  | _, [], _, _, h => by cases h
  | idx, _ :: rest, 0, _, _ => by
    dsimp only [calleeInitCacheLoop, MirSemantics.getElem?]
    rw [Nat.add_zero]
  | idx, _ :: rest, i + 1, ty, h => by
    have h_ih := getElem?_calleeInitCacheLoop argCount (idx + 1) rest i ty h
    rw [Nat.add_right_comm idx 1 i] at h_ih
    exact h_ih
end StmtTermStepInternal

private theorem liftLocalsCached_dead_false (types : List MirTy) :
    ∀ (tys : List MirTy),
      liftLocalsCached types tys (List.replicate tys.length .dead)
          (List.replicate tys.length false) =
        List.replicate tys.length { value := .dead, layout := none }
  | [] => rfl
  | _ :: rest => by
    dsimp only [List.length, List.replicate, liftLocalsCached,
      refLocalStateOfSlotWithCache, slotToMiriLocalValue]
    rw [ite_false_eq, liftLocalsCached_dead_false types rest]

private theorem array_contains_eq_refNatListContains (seen : List LocalId) (x : LocalId) :
    seen.toArray.contains x = refNatListContains x seen := by
  induction seen with
  | nil => simp [Array.contains, refNatListContains]
  | cons a rest ih =>
    have h_eq :
        ((a :: rest).toArray.contains x = true) ↔
          (refNatListContains x (a :: rest) = true) := by
      simp only [Array.contains_iff_mem, List.mem_toArray, List.mem_cons]
      dsimp only [refNatListContains]
      rw [Bool.or_eq_true, Nat.beq_eq]
      constructor
      · intro h
        cases h with
        | inl h_eq => subst h_eq; exact Or.inl rfl
        | inr h_in =>
          right
          rw [← ih]
          simp [h_in]
      · intro h
        cases h with
        | inl h_eq => subst h_eq; exact Or.inl rfl
        | inr h_r =>
          right
          rw [← ih] at h_r
          simp only [Array.contains_iff_mem, List.mem_toArray] at h_r
          exact h_r
    cases h_lhs : (a :: rest).toArray.contains x with
    | true => exact (h_eq.mp h_lhs).symm
    | false =>
      cases h_rhs : refNatListContains x (a :: rest) with
      | false => rfl
      | true => rw [h_eq.mpr h_rhs] at h_lhs; cases h_lhs

private theorem moveDefinitelyDisjoint_loop1_gen (rp : RefProg)
    (f : Miri.MIR.SpannedOperand → Array Miri.MIR.Place → ForInStep (Array Miri.MIR.Place))
    (hf : ∀ (arg : Miri.MIR.SpannedOperand) (places : Array Miri.MIR.Place),
      f arg places = match arg.operand with
        | .Move place => ForInStep.yield (places.push place)
        | _ => ForInStep.yield places) :
    ∀ (xs : List RefOperand) (acc : List Miri.MIR.Place),
      (forIn (m := Id) (xs.map (toMiriSpannedOperand rp.types)) (Array.mk acc) f).toList =
        acc ++ (refMovePlaceList xs).map toMiriPlace
  | [], acc => by
    rw [show (forIn (m := Id) ([].map (toMiriSpannedOperand rp.types)) (Array.mk acc) f) =
      Array.mk acc from rfl]
    simp [refMovePlaceList]
  | x :: xs, acc => by
    rw [List.map_cons, List.forIn_cons]
    dsimp only [toMiriSpannedOperand, bind, Bind.bind, pure, Pure.pure, Id.run]
    rw [hf]
    cases x with
    | copy pl => exact moveDefinitelyDisjoint_loop1_gen rp f hf xs acc
    | constant c => exact moveDefinitelyDisjoint_loop1_gen rp f hf xs acc
    | move pl =>
      dsimp only [toMiriOperand, refMovePlaceList, List.map]
      have h_ps : (Array.mk acc).push (toMiriPlace pl) = Array.mk (acc ++ [toMiriPlace pl]) :=
        congrArg Array.mk (by simp)
      rw [h_ps, moveDefinitelyDisjoint_loop1_gen rp f hf xs (acc ++ [toMiriPlace pl]), List.append_assoc]
      rfl

private theorem moveDefinitelyDisjoint_loop2 :
    ∀ (places : List RefPlace) (seen : List LocalId),
      refPlacesDisjointAux seen places = true →
      (forIn (m := Id) (places.map toMiriPlace) ((none : Option Bool), Array.mk seen)
          (fun place (__s : Option Bool × Array LocalId) =>
            if (place.projection[0]? == some Miri.MIR.ProjectionElem.Deref ||
                __s.snd.contains place.localId) = true then
              ForInStep.done (some false, __s.snd)
            else
              ForInStep.yield (none, __s.snd.push place.localId))).1 = none
  | [], _, _ => rfl
  | p :: rest, seen, h => by
    dsimp only [refPlacesDisjointAux] at h
    cases h_pe : p.projection.isEmpty with
    | false =>
      rw [h_pe] at h
      cases h
    | true =>
      cases h_c : refNatListContains p.localId seen with
      | true =>
        rw [h_pe, h_c] at h
        cases h
      | false =>
        rw [h_pe, h_c] at h
        have h_cont : (Array.mk seen).contains p.localId = false := by
          rw [array_contains_eq_refNatListContains seen p.localId]
          exact h_c
        rw [List.map_cons, List.forIn_cons]
        dsimp only [bind, Bind.bind, pure, Pure.pure, Id.run]
        have h_proj_emp : (toMiriPlace p).projection = Array.empty := by
          dsimp only [toMiriPlace]; rw [h_pe]; rfl
        have h_get0 : (toMiriPlace p).projection[0]? = none := by
          rw [h_proj_emp]; rfl
        have h_lid : (toMiriPlace p).localId = p.localId := rfl
        rw [h_get0, h_lid, h_cont]
        rw [show (none == some Miri.MIR.ProjectionElem.Deref) = false from rfl, Bool.false_or, ite_false_eq]
        have h_ps : (Array.mk seen).push p.localId = Array.mk (seen ++ [p.localId]) :=
          congrArg Array.mk (by simp)
        rw [h_ps]
        exact moveDefinitelyDisjoint_loop2 rest (seen ++ [p.localId])
          (by
            have h_mem : ∀ (xs : List RefPlace) (s₁ s₂ : List LocalId),
                (∀ k, refNatListContains k s₁ = refNatListContains k s₂) →
                refPlacesDisjointAux s₁ xs = refPlacesDisjointAux s₂ xs := by
              intro xs
              induction xs with
              | nil => intro _ _ _; rfl
              | cons q qs ih =>
                intro s₁ s₂ hs
                dsimp only [refPlacesDisjointAux]
                rw [hs q.localId]
                cases (!q.projection.isEmpty || refNatListContains q.localId s₂) with
                | true => rfl
                | false =>
                  apply ih
                  intro k
                  dsimp only [refNatListContains]
                  rw [hs k]
            rw [← h_mem rest (p.localId :: seen) (seen ++ [p.localId])]
            · exact h
            · intro k
              rw [← array_contains_eq_refNatListContains, ← array_contains_eq_refNatListContains]
              simp [List.mem_cons, Bool.or_comm])

namespace StmtTermStepInternal
theorem moveDefinitelyDisjoint_toMiri_of_ref (rp : RefProg)
    (rargs : List RefOperand) (rdst : RefPlace)
    (h : refMoveDefinitelyDisjoint rargs rdst = true) :
    Miri.Interpreter.Call.moveDefinitelyDisjoint
      ⟨rargs.map (toMiriSpannedOperand rp.types)⟩ (toMiriPlace rdst) = true := by
  dsimp only [Miri.Interpreter.Call.moveDefinitelyDisjoint, Id.run, bind, Bind.bind, pure, Pure.pure]
  rw [← Array.forIn_toList, Array.toList_push, ← Array.forIn_toList]
  dsimp only
  rw [show (List.toArray ([] : List Miri.MIR.Place)) = Array.mk [] from rfl]
  rw [moveDefinitelyDisjoint_loop1_gen rp _ (fun opnd places => by cases opnd.operand <;> rfl) rargs []]
  dsimp only [List.nil_append]
  have h_l2 := moveDefinitelyDisjoint_loop2 (refMovePlaceList rargs ++ [rdst]) [] h
  rw [List.map_append] at h_l2
  dsimp only [List.map] at h_l2
  rw [h_l2]
end StmtTermStepInternal

private def mirStmtStorageMarker? (s : Miri.MIR.Statement) : Option Nat :=
  match s.kind with
  | .StorageLive id => some id
  | .StorageDead id => some id
  | _ => none

private def astStmtStorageMarker? (s : StatementKind) : Option Nat :=
  match s with
  | .storageLive id => some id
  | .storageDead id => some id
  | _ => none

private theorem stmtHasStorageMarker_toMiriStatement (types : List MirTy)
    (rstmt : RefStatementKind) (stmt : StatementKind)
    (h_dec : decodeStmt types rstmt = some stmt) :
    mirStmtStorageMarker? (toMiriStatement types rstmt) = astStmtStorageMarker? stmt := by
  cases rstmt with
  | assign dst rv =>
    dsimp only [decodeStmt, optMap2] at h_dec
    cases h_d : decodePlace types dst with
    | none => rw [h_d] at h_dec; cases h_dec
    | some _ =>
      cases h_r : decodeRvalue types rv with
      | none => rw [h_d, h_r] at h_dec; cases h_dec
      | some _ =>
        rw [h_d, h_r] at h_dec; cases h_dec; rfl
  | storageLive id => cases h_dec; rfl
  | storageDead id => cases h_dec; rfl
  | nop => cases h_dec; rfl
  | placeMention rp' =>
    dsimp only [decodeStmt] at h_dec
    cases h_p : decodePlace types rp' with
    | none => rw [h_p] at h_dec; cases h_dec
    | some _ => rw [h_p] at h_dec; cases h_dec; rfl
  | setDiscriminant rp' _ =>
    dsimp only [decodeStmt] at h_dec
    cases h_p : decodePlace types rp' with
    | none => rw [h_p] at h_dec; cases h_dec
    | some _ => rw [h_p] at h_dec; cases h_dec; rfl
  | intrinsicAssume rop' =>
    dsimp only [decodeStmt] at h_dec
    cases h_o : decodeOperand types rop' with
    | none => rw [h_o] at h_dec; cases h_dec
    | some _ => rw [h_o] at h_dec; cases h_dec; rfl
  | intrinsicCopyNonoverlapping rty rsrc rdst rcnt =>
    dsimp only [decodeStmt] at h_dec
    cases h_t : MirSemantics.getElem? types rty with
    | none => rw [h_t] at h_dec; cases h_dec
    | some _ =>
      cases h_s : decodeOperand types rsrc with
      | none => rw [h_t, h_s] at h_dec; cases h_dec
      | some _ =>
        cases h_d : decodeOperand types rdst with
        | none => rw [h_t, h_s, h_d] at h_dec; cases h_dec
        | some _ =>
          cases h_c : decodeOperand types rcnt with
          | none => rw [h_t, h_s, h_d, h_c] at h_dec; cases h_dec
          | some _ => rw [h_t, h_s, h_d, h_c] at h_dec; cases h_dec; rfl
  | unsupported => cases h_dec; rfl

private theorem alwaysLive_stmts_loop (types : List MirTy) (n : Nat) :
    ∀ (rstmts : List RefStatementKind) (stmts : List StatementKind)
      (acc : Array Nat),
      mapOption (decodeStmt types) rstmts = some stmts →
      stmts.all (fun s =>
        match s with
        | .storageLive id | .storageDead id => Nat.blt id n
        | _ => true) = true →
      ∃ acc' : Array Nat,
        forIn (rstmts.map (toMiriStatement types)) acc
            (fun statement (annotated : Array Nat) =>
              match mirStmtStorageMarker? statement with
              | some id =>
                if id ≥ n then
                  Except.error (Miri.Interpreter.StepError.invalidProgram "storage annotation local out of bounds")
                else pure (ForInStep.yield (annotated.push id))
              | _ => pure (ForInStep.yield annotated)) = Except.ok acc' ∧
          ∀ id, acc'.contains id =
            (acc.contains id || stmts.any (MirSemantics.stmtHasStorageMarker id))
  | [], [], acc, _, _ => ⟨acc, rfl, fun _ => by simp⟩
  | [], _ :: _, _, h_dec, _ => by cases h_dec
  | rs :: rrest, [], _, h_dec, _ => by
    dsimp only [mapOption, optMap2] at h_dec
    cases h_s0 : decodeStmt types rs with
    | none => rw [h_s0] at h_dec; cases h_dec
    | some _ =>
      rw [h_s0] at h_dec
      cases h_r0 : mapOption (decodeStmt types) rrest with
      | none => rw [h_r0] at h_dec; cases h_dec
      | some _ => rw [h_r0] at h_dec; cases h_dec
  | rs :: rrest, s :: srest, acc, h_dec, h_all => by
    dsimp only [mapOption, optMap2] at h_dec
    cases h_s : decodeStmt types rs with
    | none => rw [h_s] at h_dec; cases h_dec
    | some s' =>
      cases h_r : mapOption (decodeStmt types) rrest with
      | none => rw [h_s, h_r] at h_dec; cases h_dec
      | some srest' =>
        rw [h_s, h_r] at h_dec
        injection h_dec with h_eq
        injection h_eq with hs_eq hrest_eq
        cases hs_eq; cases hrest_eq
        dsimp only [List.all] at h_all
        rw [Bool.and_eq_true] at h_all
        have h_marker := stmtHasStorageMarker_toMiriStatement types rs s h_s
        cases h_m : astStmtStorageMarker? s with
        | none =>
          have h_m' : mirStmtStorageMarker? (toMiriStatement types rs) = none :=
            h_marker.trans h_m
          have h_not : ∀ id, MirSemantics.stmtHasStorageMarker id s = false := by
            intro id
            cases s <;> first | rfl | cases h_m
          let ⟨acc', h_loop, h_cont⟩ := alwaysLive_stmts_loop types n rrest srest acc h_r h_all.2
          refine ⟨acc', ?_, fun id => ?_⟩
          · rw [List.map_cons, List.forIn_cons]
            dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
            rw [h_m']
            exact h_loop
          · rw [h_cont id]
            dsimp only [List.any]
            rw [h_not id, Bool.false_or]
        | some mkId =>
          have h_m' : mirStmtStorageMarker? (toMiriStatement types rs) = some mkId :=
            h_marker.trans h_m
          have h_lt : mkId < n := by
            cases s with
            | storageLive id => cases h_m; exact Nat.blt_eq.mp h_all.1
            | storageDead id => cases h_m; exact Nat.blt_eq.mp h_all.1
            | _ => cases h_m
          have h_nge : ¬ (mkId ≥ n) := Nat.not_le_of_lt h_lt
          let ⟨acc', h_loop, h_cont⟩ :=
            alwaysLive_stmts_loop types n rrest srest (acc.push mkId) h_r h_all.2
          refine ⟨acc', ?_, fun id => ?_⟩
          · rw [List.map_cons, List.forIn_cons]
            dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
            rw [h_m']
            dsimp only
            rw [ite_eq_right h_nge]
            exact h_loop
          · rw [h_cont id]
            have h_sm_eq : MirSemantics.stmtHasStorageMarker id s = (mkId == id) := by
              cases s with
              | storageLive id' =>
                dsimp only [astStmtStorageMarker?] at h_m; injection h_m with h_id; subst h_id
                dsimp only [MirSemantics.stmtHasStorageMarker]
                exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, beq_iff_eq])
              | storageDead id' =>
                dsimp only [astStmtStorageMarker?] at h_m; injection h_m with h_id; subst h_id
                dsimp only [MirSemantics.stmtHasStorageMarker]
                exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, beq_iff_eq])
              | _ => cases h_m
            have h_push_c : (acc.push mkId).contains id = (acc.contains id || (mkId == id)) := by
              have h_iff : ((acc.push mkId).contains id = true) ↔
                  ((acc.contains id || (mkId == id)) = true) := by
                simp only [Array.contains_iff_mem, Array.mem_push, Bool.or_eq_true, beq_iff_eq]
                constructor
                · intro h
                  cases h with
                  | inl h => exact Or.inl h
                  | inr h => exact Or.inr h.symm
                · intro h
                  cases h with
                  | inl h => exact Or.inl h
                  | inr h => exact Or.inr h.symm
              cases h_lhs : (acc.push mkId).contains id with
              | true => exact (h_iff.mp h_lhs).symm
              | false =>
                cases h_rhs : (acc.contains id || (mkId == id)) with
                | false => rfl
                | true => rw [h_iff.mpr h_rhs] at h_lhs; cases h_lhs
            rw [h_push_c]
            dsimp only [List.any]
            rw [h_sm_eq, Bool.or_assoc]

private theorem alwaysLive_blocks_loop (types : List MirTy) (n : Nat) :
    ∀ (rbbs : List RefBasicBlock) (bbs : List BasicBlock) (acc : Array Nat),
      mapOption (decodeBasicBlock types) rbbs = some bbs →
      bbs.all (fun bb =>
        bb.statements.all (fun s =>
          match s with
          | .storageLive id | .storageDead id => Nat.blt id n
          | _ => true)) = true →
      ∃ acc' : Array Nat,
        forIn (rbbs.map (toMiriBasicBlock types)) acc
            (fun (block : Miri.MIR.BasicBlock) (annotated : Array Nat) =>
              Bind.bind
                (forIn block.statements annotated fun (statement : Miri.MIR.Statement) (annotated : Array Nat) =>
                  match mirStmtStorageMarker? statement with
                  | some id =>
                    if id ≥ n then
                      Except.error (Miri.Interpreter.StepError.invalidProgram "storage annotation local out of bounds")
                    else pure (ForInStep.yield (annotated.push id))
                  | _ => pure (ForInStep.yield annotated))
                (fun __s => pure (ForInStep.yield __s))) = Except.ok acc' ∧
          ∀ id, acc'.contains id =
            (acc.contains id || bbs.any (fun bb => bb.statements.any (MirSemantics.stmtHasStorageMarker id)))
  | [], [], acc, _, _ => ⟨acc, rfl, fun _ => by simp⟩
  | [], _ :: _, _, h_dec, _ => by cases h_dec
  | _ :: _, [], _, h_dec, _ => by
    dsimp only [mapOption, optMap2] at h_dec
    cases h_b0 : decodeBasicBlock types _ with
    | none => rw [h_b0] at h_dec; cases h_dec
    | some _ =>
      rw [h_b0] at h_dec
      cases h_r0 : mapOption (decodeBasicBlock types) _ with
      | none => rw [h_r0] at h_dec; cases h_dec
      | some _ => rw [h_r0] at h_dec; cases h_dec
  | rbb :: rrest, bb :: brest, acc, h_dec, h_all => by
    dsimp only [mapOption, optMap2] at h_dec
    cases h_b : decodeBasicBlock types rbb with
    | none => rw [h_b] at h_dec; cases h_dec
    | some bb' =>
      cases h_r : mapOption (decodeBasicBlock types) rrest with
      | none => rw [h_b, h_r] at h_dec; cases h_dec
      | some brest' =>
        rw [h_b, h_r] at h_dec
        injection h_dec with h_eq
        injection h_eq with hb_eq hrest_eq
        cases hb_eq; cases hrest_eq
        dsimp only [List.all] at h_all
        rw [Bool.and_eq_true] at h_all
        let ⟨h_stmts, _, _⟩ := decodeBasicBlock_inv h_b
        let ⟨acc₁, h_inner, h_c1⟩ :=
          alwaysLive_stmts_loop types n rbb.statements bb.statements acc h_stmts h_all.1
        let ⟨acc₂, h_outer, h_c2⟩ :=
          alwaysLive_blocks_loop types n rrest brest acc₁ h_r h_all.2
        refine ⟨acc₂, ?_, fun id => ?_⟩
        · rw [List.map_cons, List.forIn_cons]
          dsimp only [toMiriBasicBlock, bind, Bind.bind]
          rw [← Array.forIn_toList, h_inner]
          have h_eb : ∀ {α β : Type} (a : α) (f : α → Except Miri.Interpreter.StepError β),
              (Except.ok a).bind f = f a := fun _ _ => rfl
          rw [h_eb]
          rw [show (pure (ForInStep.yield acc₁) : Except Miri.Interpreter.StepError (ForInStep (Array Nat))) =
            Except.ok (ForInStep.yield acc₁) from rfl, h_eb]
          exact h_outer
        · rw [h_c2 id, h_c1 id]
          dsimp only [List.any]
          rw [Bool.or_assoc]

private theorem alwaysLiveVarsAndTemps_eq_clean (b : Miri.MIR.Body) :
    Miri.Interpreter.CallMachine.alwaysLiveVarsAndTemps b =
      Bind.bind
        (forIn b.basicBlocks.toList Array.empty fun (block : Miri.MIR.BasicBlock) (annotated : Array Nat) =>
          Bind.bind
            (forIn block.statements annotated fun (statement : Miri.MIR.Statement) (annotated : Array Nat) =>
              match mirStmtStorageMarker? statement with
              | some id =>
                if id ≥ b.locals.size then
                  Except.error (Miri.Interpreter.StepError.invalidProgram "storage annotation local out of bounds")
                else pure (ForInStep.yield (annotated.push id))
              | _ => pure (ForInStep.yield annotated))
            (fun __s => pure (ForInStep.yield __s)))
        (fun __s =>
          pure (List.filter (fun id => decide (id > b.argumentCount) && !__s.contains id)
            (List.range b.locals.size)).toArray) := by
  dsimp only [Miri.Interpreter.CallMachine.alwaysLiveVarsAndTemps]
  rw [← Array.forIn_toList]
  apply congrArg (fun x => Bind.bind x _)
  apply congrArg (fun f => forIn b.basicBlocks.toList Array.empty f)
  funext block annotated
  apply congrArg (fun x => Bind.bind x _)
  apply congrArg (fun f => forIn block.statements annotated f)
  funext statement annotated
  dsimp only [mirStmtStorageMarker?]
  cases statement.kind with
  | StorageLive id =>
    dsimp only
    cases Classical.em (id ≥ b.locals.size) with
    | inl h_ge => rw [ite_eq_left h_ge, ite_eq_left h_ge]; rfl
    | inr h_ge => rw [ite_eq_right h_ge, ite_eq_right h_ge]
  | StorageDead id =>
    dsimp only
    cases Classical.em (id ≥ b.locals.size) with
    | inl h_ge => rw [ite_eq_left h_ge, ite_eq_left h_ge]; rfl
    | inr h_ge => rw [ite_eq_right h_ge, ite_eq_right h_ge]
  | _ => rfl

private theorem alwaysLiveVarsAndTemps_toMiriBody (rp : RefProg)
    (rbody : RefBody) (body : Body)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_sa : storageAnnotationsInBounds body = true) :
    ∃ locals : Array Nat,
      Miri.Interpreter.CallMachine.alwaysLiveVarsAndTemps (toMiriBody rp.types rbody) =
        Except.ok locals ∧
      locals.toList =
        (List.range body.locals.length).filter
          (fun id => decide (id > body.argumentCount) && !hasStorageAnnotation body id) := by
  let ⟨h_arg_eq, h_locs, h_bbs, _, _⟩ := decodeBody_inv h_bdec
  have h_len : rbody.locals.length = body.locals.length := mapOption_length h_locs
  have h_bounds :
      body.basicBlocks.all (fun bb =>
        bb.statements.all (fun s =>
          match s with
          | .storageLive id | .storageDead id => Nat.blt id body.locals.length
          | _ => true)) = true := by
    dsimp only [storageAnnotationsInBounds] at h_sa
    exact h_sa
  let ⟨annotated, h_loop, h_cont⟩ :=
    alwaysLive_blocks_loop rp.types body.locals.length rbody.basicBlocks body.basicBlocks Array.empty h_bbs h_bounds
  refine ⟨(List.filter (fun id => decide (id > body.argumentCount) && !annotated.contains id)
      (List.range body.locals.length)).toArray, ?_, ?_⟩
  · rw [alwaysLiveVarsAndTemps_eq_clean]
    have h_sz_eq : (toMiriBody rp.types rbody).locals.size = body.locals.length := by
      dsimp only [toMiriBody]
      change (rbody.locals.map (canonicalTyId rp.types)).length = body.locals.length
      rw [List.length_map, h_len]
    simp only [h_sz_eq]
    dsimp only [toMiriBody]
    change (Bind.bind (forIn (rbody.basicBlocks.map (toMiriBasicBlock rp.types)) Array.empty _) _) = _
    rw [h_loop]
    dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    simp only [h_arg_eq]
  · apply List.filter_congr
    intro id _
    rw [h_cont id]
    have h_emp : (Array.empty : Array Nat).contains id = false := by simp [Array.empty]
    rw [h_emp, Bool.false_or]
    rfl

private theorem initLocalsLoop_length (body : Body) (args : List Val) :
    ∀ (idx : Nat) (tys : List MirTy),
      (initLocalsLoop body args idx tys).length = tys.length
  | _, [] => rfl
  | idx, _ :: rest => by
    dsimp only [initLocalsLoop, List.length]
    rw [initLocalsLoop_length body args (idx + 1) rest]

private theorem getElem?_initLocalsLoop (body : Body) (args : List Val) :
    ∀ (idx : Nat) (tys : List MirTy) (i : Nat) (ty : MirTy),
      MirSemantics.getElem? tys i = some ty →
      MirSemantics.getElem? (initLocalsLoop body args idx tys) i =
        some (if (idx + i).beq 0 then liveUninitSlot ty
              else if (idx + i).ble body.argumentCount then
                match MirSemantics.getElem? args (idx + i - 1) with
                | some v => .immediate (some v)
                | none => .dead
              else if hasStorageAnnotation body (idx + i) then .dead
              else liveUninitSlot ty)
  | _, [], _, _, h => by cases h
  | idx, ty :: _, 0, ty', h => by
    cases h
    dsimp only [initLocalsLoop, MirSemantics.getElem?]
    rw [Nat.add_zero]
    rfl
  | idx, _ :: rest, i + 1, ty, h => by
    dsimp only [initLocalsLoop, MirSemantics.getElem?]
    have h_ih := getElem?_initLocalsLoop body args (idx + 1) rest i ty h
    rw [Nat.add_right_comm idx 1 i] at h_ih
    exact h_ih

private theorem mirGetElem?_mirSetElem?_eq {α : Type} :
    ∀ {xs xs' : List α} {i : Nat} {v : α},
      MirSemantics.setElem? xs i v = some xs' →
      MirSemantics.getElem? xs' i = some v
  | [], _, _, _, h => by cases h
  | _ :: rest, _, 0, v, h => by injection h with h_eq; cases h_eq; rfl
  | x :: rest, _, j + 1, v, h => by
    dsimp only [MirSemantics.setElem?] at h
    cases h_r : MirSemantics.setElem? rest j v with
    | none => rw [h_r] at h; cases h
    | some rest' =>
      rw [h_r] at h; injection h with h_eq; cases h_eq
      dsimp only [MirSemantics.getElem?]
      exact mirGetElem?_mirSetElem?_eq h_r

namespace StmtTermStepInternal
theorem mirGetElem?_mirSetElem?_ne {α : Type} :
    ∀ {xs xs' : List α} {i j : Nat} {v : α},
      MirSemantics.setElem? xs i v = some xs' →
      j ≠ i →
      MirSemantics.getElem? xs' j = MirSemantics.getElem? xs j
  | [], _, _, _, _, h, _ => by cases h
  | _ :: rest, _, 0, 0, _, _, hne => False.elim (hne rfl)
  | _ :: rest, _, 0, k + 1, _, h, _ => by injection h with h_eq; cases h_eq; rfl
  | x :: rest, _, i + 1, 0, v, h, _ => by
    dsimp only [MirSemantics.setElem?] at h
    cases h_r : MirSemantics.setElem? rest i v with
    | none => rw [h_r] at h; cases h
    | some rest' => rw [h_r] at h; injection h with h_eq; cases h_eq; rfl
  | x :: rest, _, i + 1, k + 1, v, h, hne => by
    dsimp only [MirSemantics.setElem?] at h
    cases h_r : MirSemantics.setElem? rest i v with
    | none => rw [h_r] at h; cases h
    | some rest' =>
      rw [h_r] at h; injection h with h_eq; cases h_eq
      dsimp only [MirSemantics.getElem?]
      exact mirGetElem?_mirSetElem?_ne h_r (fun h_eq => hne (congrArg Nat.succ h_eq))
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem eStateM_bind_assoc {ε σ α β γ : Type}
    (x : EStateM ε σ α) (f : α → EStateM ε σ β) (g : β → EStateM ε σ γ) (s : σ) :
    ((EStateM.bind x f).bind g) s = EStateM.bind x (fun a => (f a).bind g) s := by
  dsimp only [EStateM.bind]
  cases x s <;> rfl
end StmtTermStepInternal

private theorem storageLiveDyn_loop_slots (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (body : Body)
    (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_c_len : cache.length = body.locals.length) :
    ∀ (ids : List Nat) (slots : List LocalSlot),
      (∀ id, id ∈ ids → id < body.locals.length) →
      SlotsMatchTys body.locals slots →
      ∃ slots' : List LocalSlot,
        SlotsMatchTys body.locals slots' ∧
        slots'.length = body.locals.length ∧
        (∀ k ty, MirSemantics.getElem? body.locals k = some ty →
          MirSemantics.getElem? slots' k =
            if k ∈ ids then some (liveUninitSlot ty) else MirSemantics.getElem? slots k) ∧
        forIn (m := EStateM Miri.Interpreter.StepError MiriStepState) ids PUnit.unit
          (fun localId (_ : PUnit) =>
            EStateM.bind (Miri.Interpreter.MachineHooks.storageLiveDyn (refStorageHooks rp.types) localId MemPlaceMeta.none)
              fun __r => EStateM.pure (ForInStep.yield PUnit.unit))
          (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots cache mem ctrl cm) =
          .ok PUnit.unit (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots' cache mem ctrl cm)
  | [], slots, _, h_inv =>
    ⟨slots, h_inv, SlotsMatchTys.length_eq h_inv, fun _ _ _ => rfl, rfl⟩
  | id :: rest, slots, h_in, h_inv => by
    have h_id_lt : id < body.locals.length := h_in id (by simp)
    cases h_ty : MirSemantics.getElem? body.locals id with
    | none => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h_id_lt (mirGetElem?_ge_of_none h_ty)))
    | some ty =>
      have h_sl_len : slots.length = body.locals.length := SlotsMatchTys.length_eq h_inv
      cases h_set : MirSemantics.setElem? slots id (liveUninitSlot ty) with
      | none =>
        have h_lt_slots : id < slots.length := by rw [h_sl_len]; exact h_id_lt
        cases mirSetElem?_some_of_lt slots id (liveUninitSlot ty) h_lt_slots with
        | intro _ h_some => rw [h_some] at h_set; cases h_set
      | some slots₁ =>
        have h_sld := storageLiveDyn_ref_eq rp ctx rbody body blockIdx stmtIdx slots cache mem ctrl cm
          id h_bdec h_c_len h_inv
        dsimp only at h_sld
        rw [h_ty] at h_sld
        dsimp only at h_sld
        rw [h_set] at h_sld
        dsimp only at h_sld
        have h_inv₁ : SlotsMatchTys body.locals slots₁ :=
          SlotsMatchTys.setElem? h_inv h_ty (slotMatchesTy_liveUninitSlot ty) h_set
        let ⟨slots', h_inv', h_len', h_get', h_rest⟩ :=
          storageLiveDyn_loop_slots rp c ctx rbody body blockIdx stmtIdx cache mem ctrl cm
            h_bdec h_c_len rest slots₁ (fun x hx => h_in x (by simp [hx])) h_inv₁
        refine ⟨slots', h_inv', h_len', ?_, ?_⟩
        · intro k tyk h_tyk
          rw [h_get' k tyk h_tyk]
          cases Classical.em (k ∈ rest) with
          | inl hk_rest =>
            have hk_all : k ∈ id :: rest := by simp [hk_rest]
            rw [ite_eq_left hk_rest, ite_eq_left hk_all]
          | inr hk_rest =>
            rw [ite_eq_right hk_rest]
            cases Classical.em (k = id) with
            | inl hk_id =>
              subst hk_id
              rw [h_ty] at h_tyk; injection h_tyk with h_teq; subst h_teq
              have hk_all : k ∈ k :: rest := by simp
              rw [ite_eq_left hk_all]
              exact mirGetElem?_mirSetElem?_eq h_set
            | inr hk_id =>
              have hk_all : ¬ (k ∈ id :: rest) := by simp [hk_id, hk_rest]
              rw [ite_eq_right hk_all]
              exact mirGetElem?_mirSetElem?_ne h_set hk_id
        · rw [List.forIn_cons]
          dsimp only [bind, Bind.bind]
          rw [eStateM_bind_assoc, eStateM_bind_ok h_sld]
          exact h_rest

private theorem stack_updateCurrentLocation_push
    (below : Array (Miri.Interpreter.Frame Miri.Memory.Provenance Miri.Interpreter.LocalLayout
      Miri.Interpreter.MachineHooks.FrameExtra))
    (fr : Miri.Interpreter.Frame Miri.Memory.Provenance Miri.Interpreter.LocalLayout
      Miri.Interpreter.MachineHooks.FrameExtra)
    (h_nz : 0 < fr.body.basicBlocks.size) :
    (Miri.Interpreter.Stack.mk (below.push fr)).updateCurrentLocation (.mir .start) =
      .ok (Miri.Interpreter.Stack.mk (below.push { fr with location := .mir .start })) := by
  dsimp only [Miri.Interpreter.Stack.updateCurrentLocation]
  have h_back : (below.push fr).back? = some fr := by
    dsimp only [Array.back?]
    rw [Array.size_push, Nat.add_sub_cancel, Array.getElem?_push_size]
  rw [h_back]
  dsimp only [Miri.Interpreter.Frame.setLocation, bind, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure, Miri.MIR.Location.start]
  rw [dite_eq_left h_nz, ite_eq_left (Nat.zero_le _)]
  dsimp only
  have h_lt : (below.push fr).size - 1 < (below.push fr).size := by
    rw [Array.size_push, Nat.add_sub_cancel]
    exact Nat.lt_succ_self _
  rw [dite_eq_left h_lt]
  apply congrArg Except.ok
  apply congrArg Miri.Interpreter.Stack.mk
  apply Array.toList_inj.mp
  simp

namespace StmtTermStepInternal
theorem pushDone_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (body : Body)
    (slots : List LocalSlot) (cache : List Bool) (argVals : List Val)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_nb : body.basicBlocks.isEmpty = false)
    (h_arg : Nat.blt body.argumentCount body.locals.length = true)
    (h_sa : storageAnnotationsInBounds body = true)
    (h_c_len : cache.length = body.locals.length)
    (h_inv : SlotsMatchTys body.locals slots)
    (_h_ctx_loc : ctx.locOverride = some (.unwinding ⟨0⟩))
    (h_slots_pre :
      ∀ (k : Nat) (ty : MirTy), MirSemantics.getElem? body.locals k = some ty →
        if 1 ≤ k ∧ k ≤ body.argumentCount then
          MirSemantics.getElem? slots k =
            some (match MirSemantics.getElem? argVals (k - 1) with
              | some v => .immediate (some v)
              | none => .dead)
        else
          MirSemantics.getElem? slots k = some .dead) :
    let st := mkGenSimState rp ctx rbody 0 0 body.locals slots cache mem ctrl cm
    Miri.Interpreter.CallMachine.pushDone (refLifecycle rp.types) st =
      .ok () (mkGenSimState rp { ctx with locOverride := none } rbody 0 0
        body.locals (initLocalsLoop body argVals 0 body.locals) cache mem ctrl cm) := by
  intro st
  have h_lt0 : 0 < body.locals.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.blt_eq.mp h_arg)
  cases h_ty0 : MirSemantics.getElem? body.locals 0 with
  | none => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h_lt0 (mirGetElem?_ge_of_none h_ty0)))
  | some retTy =>
    have h_sl_len : slots.length = body.locals.length := SlotsMatchTys.length_eq h_inv
    cases h_set0 : MirSemantics.setElem? slots 0 (liveUninitSlot retTy) with
    | none =>
      let ⟨_, h_some⟩ := mirSetElem?_some_of_lt slots 0 (liveUninitSlot retTy) (by rw [h_sl_len]; exact h_lt0)
      rw [h_some] at h_set0; cases h_set0
    | some slots₁ =>
      have h_sld0 := storageLiveDyn_ref_eq rp ctx rbody body 0 0 slots cache mem ctrl cm
        0 h_bdec h_c_len h_inv
      dsimp only at h_sld0
      rw [h_ty0] at h_sld0
      dsimp only at h_sld0
      rw [h_set0] at h_sld0
      dsimp only at h_sld0
      have h_inv₁ : SlotsMatchTys body.locals slots₁ :=
        SlotsMatchTys.setElem? h_inv h_ty0 (slotMatchesTy_liveUninitSlot retTy) h_set0
      let ⟨localsArr, h_al_ok, h_al_list⟩ :=
        alwaysLiveVarsAndTemps_toMiriBody rp rbody body h_bdec h_sa
      have h_in_range : ∀ x, x ∈ localsArr.toList → x < body.locals.length := by
        intro x hx
        rw [h_al_list, List.mem_filter, List.mem_range] at hx
        exact hx.1
      let ⟨slots₂, _, h_len2, h_get2, h_loop⟩ :=
        storageLiveDyn_loop_slots rp c ctx rbody body 0 0 cache mem ctrl cm
          h_bdec h_c_len localsArr.toList slots₁ h_in_range h_inv₁
      have h_slots2_eq : slots₂ = initLocalsLoop body argVals 0 body.locals := by
        apply list_eq_of_getElem?_eq
        · rw [h_len2, initLocalsLoop_length]
        · intro k
          cases h_tyk : MirSemantics.getElem? body.locals k with
          | none =>
            have h_ge : body.locals.length ≤ k := mirGetElem?_ge_of_none h_tyk
            rw [mirGetElem?_none_of_ge (by rw [h_len2]; exact h_ge)]
            rw [mirGetElem?_none_of_ge (by rw [initLocalsLoop_length]; exact h_ge)]
          | some ty =>
            rw [h_get2 k ty h_tyk]
            rw [getElem?_initLocalsLoop body argVals 0 body.locals k ty h_tyk]
            rw [Nat.zero_add]
            have h_k_lt : k < body.locals.length := mirGetElem?_lt_of_some h_tyk
            have h_mem_iff :
                (k ∈ localsArr.toList) ↔
                  (k > body.argumentCount ∧ hasStorageAnnotation body k = false) := by
              rw [h_al_list, List.mem_filter, List.mem_range]
              constructor
              · intro ⟨_, h_cond⟩
                rw [Bool.and_eq_true, decide_eq_true_eq] at h_cond
                exact ⟨h_cond.1, by
                  cases ha : hasStorageAnnotation body k with
                  | false => rfl
                  | true => rw [ha] at h_cond; cases h_cond.2⟩
              · intro ⟨h_gt, h_nh⟩
                exact ⟨h_k_lt, by simp [decide_eq_true h_gt, h_nh]⟩
            cases k with
            | zero =>
              have h_nmem : ¬ ((0 : Nat) ∈ localsArr.toList) := fun h => by
                exact Nat.not_lt_zero _ (h_mem_iff.mp h).1
              rw [ite_eq_right h_nmem]
              rw [h_ty0] at h_tyk; injection h_tyk with h_teq; subst h_teq
              exact mirGetElem?_mirSetElem?_eq h_set0
            | succ k' =>
              have h_ne0 : Nat.beq (k' + 1) 0 = false := rfl
              rw [h_ne0, ite_false_eq]
              cases Classical.em (k' + 1 ≤ body.argumentCount) with
              | inl h_le =>
                have h_ble : Nat.ble (k' + 1) body.argumentCount = true := Nat.ble_eq.mpr h_le
                have h_nmem : ¬ ((k' + 1) ∈ localsArr.toList) := fun h => by
                  exact Nat.not_le_of_gt (h_mem_iff.mp h).1 h_le
                rw [ite_eq_right h_nmem, h_ble, ite_true_eq]
                rw [mirGetElem?_mirSetElem?_ne h_set0 (Nat.succ_ne_zero k')]
                have h_pre := h_slots_pre (k' + 1) ty h_tyk
                rw [ite_eq_left ⟨Nat.succ_pos _, h_le⟩] at h_pre
                exact h_pre
              | inr h_le =>
                have h_gt : k' + 1 > body.argumentCount := Nat.lt_of_not_le h_le
                have h_ble : Nat.ble (k' + 1) body.argumentCount = false := by
                  cases hb : Nat.ble (k' + 1) body.argumentCount with
                  | false => rfl
                  | true => exact False.elim (h_le (Nat.ble_eq.mp hb))
                rw [h_ble, ite_false_eq]
                cases h_ann : hasStorageAnnotation body (k' + 1) with
                | true =>
                  have h_nmem : ¬ ((k' + 1) ∈ localsArr.toList) := fun h => by
                    rw [(h_mem_iff.mp h).2] at h_ann; cases h_ann
                  rw [ite_eq_right h_nmem, ite_true_eq]
                  rw [mirGetElem?_mirSetElem?_ne h_set0 (Nat.succ_ne_zero k')]
                  have h_pre := h_slots_pre (k' + 1) ty h_tyk
                  rw [ite_eq_right (fun ⟨_, h_le'⟩ => h_le h_le')] at h_pre
                  exact h_pre
                | false =>
                  have h_mem : (k' + 1) ∈ localsArr.toList := h_mem_iff.mpr ⟨h_gt, h_ann⟩
                  rw [ite_eq_left h_mem, ite_false_eq]
      have h_cf_mid :
          Miri.Interpreter.MachineHooks.currentFrame
              (mkGenSimState rp ctx rbody 0 0 body.locals slots₁ cache mem ctrl cm) =
            .ok (mkGenSimFrame rp ctx rbody 0 0 body.locals slots₁ cache)
              (mkGenSimState rp ctx rbody 0 0 body.locals slots₁ cache mem ctrl cm) :=
        currentFrame_mkGenSimState rp ctx rbody 0 0 body.locals slots₁ cache mem ctrl cm
      have h_upd_loc :
          (mkGenSimState rp ctx rbody 0 0 body.locals slots₂ cache mem ctrl cm).stack.updateCurrentLocation
              (.mir .start) =
            .ok (mkGenSimState rp { ctx with locOverride := none } rbody 0 0 body.locals
              slots₂ cache mem ctrl cm).stack := by
        dsimp only [mkGenSimState, mkRefMiriStackState]
        have h_sz_bbs : 0 < (mkGenSimFrame rp ctx rbody 0 0 body.locals slots₂ cache).body.basicBlocks.size := by
          dsimp only [mkGenSimFrame, toMiriBody]
          change 0 < (rbody.basicBlocks.map (toMiriBasicBlock rp.types)).length
          rw [List.length_map]
          let ⟨_, _, h_bbs, _, _⟩ := decodeBody_inv h_bdec
          have h_len_bbs := mapOption_length h_bbs
          rw [h_len_bbs]
          cases h_bb0 : body.basicBlocks with
          | nil => rw [h_bb0] at h_nb; cases h_nb
          | cons _ _ => exact Nat.succ_pos _
        have h_s := stack_updateCurrentLocation_push ctx.below
          (mkGenSimFrame rp ctx rbody 0 0 body.locals slots₂ cache) h_sz_bbs
        exact h_s
      dsimp only [st, Miri.Interpreter.CallMachine.pushDone, refLifecycle, bind, Bind.bind,
        pure, Pure.pure, get, getThe, MonadStateOf.get, set, MonadStateOf.set]
      rw [eStateM_bind_ok h_sld0]
      rw [eStateM_bind_ok h_cf_mid]
      dsimp only [mkGenSimFrame]
      rw [h_al_ok]
      dsimp only
      rw [show ∀ {ε σ α β : Type} (a : α) (f : α → EStateM ε σ β) (s : σ),
          ((EStateM.pure a).bind f) s = f a s from fun _ _ _ => rfl]
      rw [← Array.forIn_toList]
      rw [eStateM_bind_ok h_loop]
      dsimp only [EStateM.bind, EStateM.get, EStateM.set]
      rw [h_upd_loc, h_slots2_eq]
      rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem pushRaw_ref_eq (rp : RefProg)
    (ctx : SimFrameCtx) (rbody calleeRbody : RefBody)
    (bodyLocals calleeLocals : List MirTy)
    (blockIdx : BasicBlockId) (stmtIdx : Nat) (slots : List LocalSlot)
    (cache : List Bool) (calleeBody : Body) (fnTag : DefId)
    (dstLocalId : LocalId) (dstTy : MirTy) (retTarget? : Option BasicBlockId)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory)
    (h_cbdec : decodeBody rp.types calleeRbody = some calleeBody)
    (h_clocs : calleeLocals = calleeBody.locals)
    (h_tr : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel?) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem ctrl cm
    let oldFr := mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
    let calleeCtx : SimFrameCtx :=
      { (SimFrameCtx.call rp.types (ctx.below.push oldFr) (some (ctx.below.size + 1))
          fnTag ctx.below.size dstLocalId dstTy retTarget?) with
        locOverride := some (.unwinding ⟨0⟩) }
    Miri.Interpreter.CallMachine.pushRaw (refLifecycle rp.types) false
        fnTag
        { identity := .ofCanonicalIndex fnTag, body := toMiriBody rp.types calleeRbody }
        (.frameLocal ctx.below.size dstLocalId none (refLocalLayoutForTy rp.types dstTy)
          (.ofAllocationToken 0))
        (.goto retTarget? .Unreachable) st =
      .ok () (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeLocals
        (List.replicate calleeLocals.length .dead)
        (List.replicate calleeLocals.length false) mem ctrl cm) := by
  intro st oldFr calleeCtx
  subst h_clocs
  let ⟨_, h_locs, _, _, _⟩ := decodeBody_inv h_cbdec
  have h_cb_len : calleeRbody.locals.length = calleeBody.locals.length := mapOption_length h_locs
  have h_frame_locals :
      Array.replicate (toMiriBody rp.types calleeRbody).locals.size
          ({ value := .dead, layout := none } :
            Miri.Interpreter.LocalState Miri.Memory.Provenance Miri.Interpreter.LocalLayout) =
        ⟨liftLocalsCached rp.types calleeBody.locals
          (List.replicate calleeBody.locals.length .dead)
          (List.replicate calleeBody.locals.length false)⟩ := by
    rw [liftLocalsCached_dead_false]
    dsimp only [toMiriBody]
    change Array.replicate (calleeRbody.locals.map (canonicalTyId rp.types)).length _ = _
    rw [List.length_map, h_cb_len]
    rfl
  let newFr := mkGenSimFrame rp calleeCtx calleeRbody 0 0 calleeBody.locals
    (List.replicate calleeBody.locals.length .dead)
    (List.replicate calleeBody.locals.length false)
  let stMid :=
    mkGenSimState rp { calleeCtx with topRel? := ctx.topRel? } calleeRbody 0 0 calleeBody.locals
      (List.replicate calleeBody.locals.length .dead)
      (List.replicate calleeBody.locals.length false) mem ctrl cm
  have h_afterStackPush :
      Miri.Interpreter.FrameRelevance.afterStackPush false stMid =
        .ok () (mkGenSimState rp calleeCtx calleeRbody 0 0 calleeBody.locals
          (List.replicate calleeBody.locals.length .dead)
          (List.replicate calleeBody.locals.length false) mem ctrl cm) := by
    cases h_tr_case : ctx.topRel? with
    | none =>
      rw [h_tr_case] at h_tr
      dsimp only [refTopRelevanceValid] at h_tr
      have h_sz0 : ctx.below.size = 0 := Nat.succ_inj.mp h_tr
      have h_e : ctx.below = Array.empty := Array.eq_empty_iff_size_eq_zero.mpr h_sz0
      dsimp only [stMid, calleeCtx, mkGenSimState, mkRefMiriStackState]
      rw [h_e, h_tr_case]
      rfl
    | some k =>
      rw [h_tr_case] at h_tr
      have h_k : k = ctx.below.size := h_tr.2
      subst h_k
      have h_stack_eq : stMid.stack.frames = (ctx.below.push oldFr).push newFr := rfl
      have h_get : stMid.stack.frames[ctx.below.size]? = some oldFr := by
        rw [h_stack_eq, Array.getElem?_push_lt (by rw [Array.size_push]; exact Nat.lt_succ_self _),
          Array.getElem_push_eq]
      have h_sz_sub : stMid.stack.frames.size - 1 = ctx.below.size + 1 := by
        rw [h_stack_eq, Array.size_push, Array.size_push, Nat.add_sub_cancel]
      have h_cf := currentFrame_mkGenSimState rp { calleeCtx with topRel? := some ctx.below.size }
        calleeRbody 0 0 calleeBody.locals (List.replicate calleeBody.locals.length .dead)
        (List.replicate calleeBody.locals.length false) mem ctrl cm
      have h_stMid_eq :
          stMid = mkGenSimState rp { calleeCtx with topRel? := some ctx.below.size }
            calleeRbody 0 0 calleeBody.locals (List.replicate calleeBody.locals.length .dead)
            (List.replicate calleeBody.locals.length false) mem ctrl cm := by
        dsimp only [stMid]; rw [h_tr_case]
      rw [h_stMid_eq]
      let stMid' := mkGenSimState rp { calleeCtx with topRel? := some ctx.below.size }
        calleeRbody 0 0 calleeBody.locals (List.replicate calleeBody.locals.length .dead)
        (List.replicate calleeBody.locals.length false) mem ctrl cm
      let activeFn : Miri.Interpreter.MachineHooks.M Unit RefUser Miri.Concurrency.ThreadRecord :=
        bind get fun __do_lift =>
          match __do_lift.machine.threads.activeThread? with
          | some thread => pure thread
          | _ => throw (.invalidProgram "active relevance thread missing")
      let setFn : Option Nat → Miri.Interpreter.MachineHooks.M Unit RefUser Unit := fun value =>
        Bind.bind activeFn fun _ =>
          modify fun state => { state with machine := { state.machine with threads := {
            state.machine.threads with threads := state.machine.threads.threads.mapIdx fun index thread =>
              if index == state.machine.threads.activeThread.toNat then
                { thread with topUserRelevantFrame := value } else thread } } }
      have h_after_cf :
          Miri.Interpreter.FrameRelevance.afterStackPush false stMid' =
            (match stMid'.stack.frames[ctx.below.size]? with
             | none =>
               Bind.bind (throw (Miri.Interpreter.StepError.invalidProgram "user relevance cache index out of bounds"))
                 fun current =>
                   if (255 : UInt8) ≥ current then setFn (some (stMid'.stack.frames.size - 1)) else pure ()
             | some frame =>
               Bind.bind (pure frame.extra.userRelevance)
                 fun current =>
                   if (255 : UInt8) ≥ current then setFn (some (stMid'.stack.frames.size - 1)) else pure ()) stMid' := by
        dsimp only [Miri.Interpreter.FrameRelevance.afterStackPush, bind, Bind.bind]
        rw [eStateM_bind_ok h_cf]
        rfl
      have h_get' : stMid'.stack.frames[ctx.below.size]? = some oldFr := by
        change stMid.stack.frames[ctx.below.size]? = some oldFr
        exact h_get
      have h_sz_sub' : stMid'.stack.frames.size - 1 = ctx.below.size + 1 := by
        change stMid.stack.frames.size - 1 = ctx.below.size + 1
        exact h_sz_sub
      change Miri.Interpreter.FrameRelevance.afterStackPush false stMid' = _
      rw [h_after_cf, h_get']
      dsimp only [oldFr, mkGenSimFrame, bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure]
      rw [ite_eq_left (by decide), h_sz_sub']
      rfl
  dsimp only [Miri.Interpreter.CallMachine.pushRaw, bind, Bind.bind, EStateM.bind,
    pure, Pure.pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
    set, MonadStateOf.set, EStateM.set, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, Miri.Interpreter.Frame.create, Miri.Interpreter.MachineHooks.initFrame,
    Miri.Interpreter.FrameMetadata.userRelevance, refLifecycle]
  dsimp only [st, mkGenSimState, mkRefMiriStackState]
  rw [h_frame_locals]
  exact h_afterStackPush
end StmtTermStepInternal

end Anneal.MirCorrespondence
