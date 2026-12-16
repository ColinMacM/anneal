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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2StepShield
public import Anneal.SccSharding.BinChunkTree
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec
public import Anneal.MirSymExec.V2.SoundnessHelpers
public import Anneal.MirSymExec.V2.SoundnessCopyHazard

public section

/-!
# Statement-Level Soundness (`Anneal.MirSymExec.V2.SoundnessStmt`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) soundness theorems bridging `symStepStmtWithTreesV2` (local,
dereference, slice-element, and struct assignments plus hazard checks and
`BinTree` frame
preservation) to `Trusted.MirSemantics.evalStepV2`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.SccSharding

/-! ## 4. Full Hazard Discharge for Local & Deref Destinations -/

private theorem symEvalOperandsWithTreesV2_length {localsT : BinTree MirTy}
    {m : SymMemV2} :
    ∀ {slots slots1 : BinTree SymSlotV2} {ops : List Operand}
      {typedSvs : List (MirTy × SymValV2)} {obs : List SymObligationV2},
      symEvalOperandsWithTreesV2 localsT m slots ops =
        some (typedSvs, slots1, obs) →
      typedSvs.length = ops.length
  | _, _, [], _, _, h => by cases h; rfl
  | slots, _, _ :: rest, _, _, h => by
    dsimp only [symEvalOperandsWithTreesV2] at h
    cases h1 : symEvalOperandWithTreesV2 localsT slots m _ with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : symEvalOperandsWithTreesV2 localsT m r1.2.2.1 rest with
      | none => rw [h2] at h; cases h
      | some _ =>
        rw [h2] at h; cases h
        exact congrArg Nat.succ (symEvalOperandsWithTreesV2_length h2)

theorem checkAssignCopyHazardV2_of_safe {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState}
    {slots slots1 : BinTree SymSlotV2} {ls : List LocalSlot}
    {m : SymMemV2} {memState : MemoryState} {lid : LocalId} {dstTy : MirTy}
    {rv : Rvalue} {sv : SymValV2} {obs : List SymObligationV2}
    {dstSlot : SymSlotV2}
    (hMem : m.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hDstSlot : binTreeGet? slots lid = some dstSlot)
    (hDstImm : isImmediateSlot dstSlot = true)
    (hSafe : symAssignHazardSafe (binTreeOfList bodyLocals) slots lid dstTy rv =
      true)
    (hRv : symEvalRvalueWithTreesV2 (binTreeOfList bodyLocals) slots m dstTy rv =
      some (sv, slots1, obs))
    (hObs : symObligationsHoldV2From args base obs) :
    checkAssignCopyHazardV2 bodyLocals ls memState (.local lid) dstTy rv =
      .ok () := by
  let ⟨dstC, hDstC, hDstLs⟩ := binTreeToListMapOpt_get? hWf hConc hDstSlot
  have hKind := immediateOrPartial_of_concretize hDstImm hDstC
  have hDestSpan : destCopySpanV2 ls (.local lid) dstTy =
      some (.immPath lid []) := by
    dsimp only [destCopySpanV2]; rw [hDstLs]
    cases hKind with
    | inl hI => let ⟨_, hEq⟩ := hI; subst hEq; rfl
    | inr hP => let ⟨_, hEq⟩ := hP; subst hEq; rfl
  cases rv with
  | use op =>
    cases op with
    | constant _ => rfl
    | copy p =>
      dsimp only [checkAssignCopyHazardV2]
      cases hMemCopy : isMemoryCopyReprTyV2 dstTy with
      | false => rw [Bool.not_false]; rfl
      | true =>
        rw [Bool.not_true]
        dsimp only [symAssignHazardSafe] at hSafe
        rw [hMemCopy, Bool.not_true, Bool.false_or] at hSafe
        dsimp only [symEvalRvalueWithTreesV2] at hRv
        cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m
            (.copy p) with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          rw [hOp] at hRv; dsimp only at hRv
          cases hEq : symMirTyEq r.1 dstTy with
          | false => rw [hEq, ite_bool_false rfl] at hRv; cases hRv
          | true =>
            rw [hEq, ite_bool_true rfl] at hRv; cases hRv
            let ⟨_, _, hSpan⟩ := operandSafeForLocal_props hMem hWf hConc
              (fun _ _ h => h) hOp hObs hSafe
            rw [hDestSpan]
            cases hSpan with
            | inl hC => let ⟨_, hEqC, _⟩ := hC; cases hEqC
            | inr hNonC =>
              cases hNonC with
              | inl hLoc =>
                let ⟨src, srcSteps, hNe, hSrcSpan⟩ := hLoc
                have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState p =
                    some (.immPath src srcSteps) := hSrcSpan
                rw [hSrcEq]; dsimp only
                rw [copySpansOverlapV2_immPath_ne hNe]; rfl
              | inr hMemR =>
                let ⟨aid, off, sz, hSrcSpan⟩ := hMemR
                have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState p =
                    some (.memRange aid off sz) := hSrcSpan
                rw [hSrcEq]; rfl
    | move p =>
      dsimp only [checkAssignCopyHazardV2]
      cases hMemCopy : isMemoryCopyReprTyV2 dstTy with
      | false => rw [Bool.not_false]; rfl
      | true =>
        rw [Bool.not_true]
        dsimp only [symAssignHazardSafe] at hSafe
        rw [hMemCopy, Bool.not_true, Bool.false_or] at hSafe
        dsimp only [symEvalRvalueWithTreesV2] at hRv
        cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m
            (.move p) with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          rw [hOp] at hRv; dsimp only at hRv
          cases hEq : symMirTyEq r.1 dstTy with
          | false => rw [hEq, ite_bool_false rfl] at hRv; cases hRv
          | true =>
            rw [hEq, ite_bool_true rfl] at hRv; cases hRv
            let ⟨_, _, hSpan⟩ := operandSafeForLocal_props hMem hWf hConc
              (fun _ _ h => h) hOp hObs hSafe
            rw [hDestSpan]
            cases hSpan with
            | inl hC => let ⟨_, hEqC, _⟩ := hC; cases hEqC
            | inr hNonC =>
              cases hNonC with
              | inl hLoc =>
                let ⟨src, srcSteps, hNe, hSrcSpan⟩ := hLoc
                have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState p =
                    some (.immPath src srcSteps) := hSrcSpan
                rw [hSrcEq]; dsimp only
                rw [copySpansOverlapV2_immPath_ne hNe]; rfl
              | inr hMemR =>
                let ⟨aid, off, sz, hSrcSpan⟩ := hMemR
                have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState p =
                    some (.memRange aid off sz) := hSrcSpan
                rw [hSrcEq]; rfl
  | useRetag op =>
    cases op with
    | constant _ => rfl
    | copy p =>
      dsimp only [checkAssignCopyHazardV2]
      cases hMemCopy : isMemoryCopyReprTyV2 dstTy with
      | false => rw [Bool.not_false]; rfl
      | true =>
        rw [Bool.not_true]
        dsimp only [symAssignHazardSafe] at hSafe
        rw [hMemCopy, Bool.not_true, Bool.false_or] at hSafe
        dsimp only [symEvalRvalueWithTreesV2] at hRv
        cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m
            (.copy p) with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          rw [hOp] at hRv; dsimp only at hRv
          cases hCond : (symMirTyEq r.1 dstTy && !tyHasDynV2 r.1) with
          | false => rw [hCond, ite_bool_false rfl] at hRv; cases hRv
          | true =>
            rw [hCond, ite_bool_true rfl] at hRv; cases hRv
            have hOpObs := (symObligationsHoldV2_appendObs.mp hObs).1
            let ⟨_, _, hSpan⟩ := operandSafeForLocal_props hMem hWf hConc
              (fun _ _ h => h) hOp hOpObs hSafe
            rw [hDestSpan]
            cases hSpan with
            | inl hC => let ⟨_, hEqC, _⟩ := hC; cases hEqC
            | inr hNonC =>
              cases hNonC with
              | inl hLoc =>
                let ⟨src, srcSteps, hNe, hSrcSpan⟩ := hLoc
                have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState p =
                    some (.immPath src srcSteps) := hSrcSpan
                rw [hSrcEq]; dsimp only
                rw [copySpansOverlapV2_immPath_ne hNe]; rfl
              | inr hMemR =>
                let ⟨aid, off, sz, hSrcSpan⟩ := hMemR
                have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState p =
                    some (.memRange aid off sz) := hSrcSpan
                rw [hSrcEq]; rfl
    | move p =>
      dsimp only [checkAssignCopyHazardV2]
      cases hMemCopy : isMemoryCopyReprTyV2 dstTy with
      | false => rw [Bool.not_false]; rfl
      | true =>
        rw [Bool.not_true]
        dsimp only [symAssignHazardSafe] at hSafe
        rw [hMemCopy, Bool.not_true, Bool.false_or] at hSafe
        dsimp only [symEvalRvalueWithTreesV2] at hRv
        cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m
            (.move p) with
        | none => rw [hOp] at hRv; cases hRv
        | some r =>
          rw [hOp] at hRv; dsimp only at hRv
          cases hCond : (symMirTyEq r.1 dstTy && !tyHasDynV2 r.1) with
          | false => rw [hCond, ite_bool_false rfl] at hRv; cases hRv
          | true =>
            rw [hCond, ite_bool_true rfl] at hRv; cases hRv
            have hOpObs := (symObligationsHoldV2_appendObs.mp hObs).1
            let ⟨_, _, hSpan⟩ := operandSafeForLocal_props hMem hWf hConc
              (fun _ _ h => h) hOp hOpObs hSafe
            rw [hDestSpan]
            cases hSpan with
            | inl hC => let ⟨_, hEqC, _⟩ := hC; cases hEqC
            | inr hNonC =>
              cases hNonC with
              | inl hLoc =>
                let ⟨src, srcSteps, hNe, hSrcSpan⟩ := hLoc
                have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState p =
                    some (.immPath src srcSteps) := hSrcSpan
                rw [hSrcEq]; dsimp only
                rw [copySpansOverlapV2_immPath_ne hNe]; rfl
              | inr hMemR =>
                let ⟨aid, off, sz, hSrcSpan⟩ := hMemR
                have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState p =
                    some (.memRange aid off sz) := hSrcSpan
                rw [hSrcEq]; rfl
  | ref _ _ | addressOf _ _ | fakeAddressOf _
  | unaryOp _ _ | binaryOp _ _ _ | cast _ _ _ | discriminant _ => rfl
  | aggregateTuple fields =>
    dsimp only [checkAssignCopyHazardV2]
    cases hRepr : copyReprOfTyV2 dstTy with
    | zst _ => rfl
    | scalar _ | scalarPair _ | memoryCopy =>
      cases dstTy with
      | unit =>
        dsimp only [symEvalRvalueWithTreesV2, asTupleOrUnitTy?] at hRv
        cases hEmp : fields.isEmpty with
        | false => rw [hEmp] at hRv; cases hRv
        | true => cases hRepr
      | tuple fieldTys =>
        dsimp only [symEvalRvalueWithTreesV2, asTupleOrUnitTy?] at hRv
        cases hOps : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
            slots fields with
        | none => rw [hOps] at hRv; cases hRv
        | some r =>
          rw [hOps] at hRv; dsimp only at hRv
          cases hEq : symMirTyListEq (r.1.map Prod.fst) fieldTys with
          | false => rw [hEq] at hRv; cases hRv
          | true =>
            rw [hEq, ite_bool_true rfl] at hRv; cases hRv
            have hOpsObs := (symObligationsHoldV2_appendObs.mp hObs).1
            have hLen : fieldTys.length = fields.length := by
              have h1 := symMirTyListEq_length hEq
              have h2 := symEvalOperandsWithTreesV2_length hOps
              rw [list_length_map, h2] at h1; exact h1.symm
            dsimp only [symAssignHazardSafe] at hSafe
            rw [hRepr] at hSafe
            dsimp only [isZstCopyReprV2] at hSafe
            rw [hDestSpan]
            exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf hConc 0 []
              fieldTys fields (fun _ _ h => h) hOps hOpsObs hLen
              (fun _ h => by cases h) hSafe
      | bool | int _ _ | char | ordering | never | enum _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
      | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
      | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRv
  | aggregateStruct structTy fields =>
    dsimp only [checkAssignCopyHazardV2]
    cases hRepr : copyReprOfTyV2 dstTy with
    | zst _ => rfl
    | scalar _ | scalarPair _ | memoryCopy =>
      dsimp only [symEvalRvalueWithTreesV2] at hRv
      cases hDstEq : symMirTyEq dstTy structTy with
      | false => rw [hDstEq, Bool.not_false, ite_bool_true rfl] at hRv; cases hRv
      | true =>
        rw [hDstEq, Bool.not_true, ite_bool_false rfl] at hRv
        cases hFs : asStructFields? structTy with
        | none => rw [hFs] at hRv; cases hRv
        | some fieldTys =>
          rw [hFs] at hRv
          cases hOps : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
              slots fields with
          | none => rw [hOps] at hRv; cases hRv
          | some r =>
            rw [hOps] at hRv; dsimp only at hRv
            cases hEq : symMirTyListEq (r.1.map Prod.fst) fieldTys with
            | false => rw [hEq] at hRv; cases hRv
            | true =>
              rw [hEq, ite_bool_true rfl] at hRv; cases hRv
              have hOpsObs := (symObligationsHoldV2_appendObs.mp hObs).1
              have hLen : fieldTys.length = fields.length := by
                have h1 := symMirTyListEq_length hEq
                have h2 := symEvalOperandsWithTreesV2_length hOps
                rw [list_length_map, h2] at h1; exact h1.symm
              dsimp only [symAssignHazardSafe] at hSafe
              rw [hDstEq, hFs, hRepr] at hSafe
              dsimp only [isZstCopyReprV2] at hSafe
              have hDstEq' := symMirTyEq_sound hDstEq
              subst hDstEq'
              rw [hDestSpan]
              cases dstTy with
              | struct_ _ _ =>
                cases hFs
                exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf hConc 0 []
                  fieldTys fields (fun _ _ h => h) hOps hOpsObs hLen
                  (fun _ h => by cases h) hSafe
              | recAdt id defn =>
                dsimp only [asStructFields?] at hFs
                cases hUnf : unfoldRecV2 id defn with
                | struct_ _ _ =>
                  rw [hUnf] at hFs; cases hFs
                  dsimp only
                  rw [hUnf]
                  exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf hConc 0
                    [] fieldTys fields (fun _ _ h => h) hOps hOpsObs hLen
                    (fun _ h => by cases h) hSafe
                | bool | int _ _ | unit | never | char | ordering | enum _
                | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str | array _ _
                | vec _ | box _ | rangeTo _ | rangeFrom _ | range _ | option _
                | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
                  rw [hUnf] at hFs; cases hFs
              | bool | int _ _ | unit | never | char | ordering | enum _
              | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str | array _ _
              | vec _ | box _ | rangeTo _ | rangeFrom _ | range _ | option _
              | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hFs
  | aggregateArray elemTy elems =>
    dsimp only [checkAssignCopyHazardV2]
    cases hRepr : copyReprOfTyV2 dstTy with
    | zst _ => rfl
    | scalar _ | scalarPair _ | memoryCopy =>
      dsimp only [symEvalRvalueWithTreesV2] at hRv
      cases dstTy with
      | array dstElem dstLen =>
        dsimp only [asArrayTy?] at hRv
        cases hCond : (symMirTyEq elemTy dstElem &&
            Nat.beq elems.length dstLen) with
        | false => rw [hCond, ite_bool_false rfl] at hRv; cases hRv
        | true =>
          rw [hCond, ite_bool_true rfl] at hRv
          cases hOps : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
              slots elems with
          | none => rw [hOps] at hRv; cases hRv
          | some r =>
            rw [hOps] at hRv; dsimp only at hRv
            cases hAll : r.1.all (fun p => symMirTyEq p.1 dstElem) with
            | false => rw [hAll, ite_bool_false rfl] at hRv; cases hRv
            | true =>
              rw [hAll, ite_bool_true rfl] at hRv; cases hRv
              have hOpsObs := (symObligationsHoldV2_appendObs.mp hObs).1
              have hLen : (List.replicate elems.length elemTy).length =
                  elems.length := by
                have hRep : ∀ (n : Nat) (x : MirTy),
                    (List.replicate n x).length = n := by
                  intro n x; induction n with
                  | zero => rfl
                  | succ k ih => exact congrArg Nat.succ ih
                exact hRep elems.length elemTy
              dsimp only [symAssignHazardSafe] at hSafe
              rw [hRepr] at hSafe
              dsimp only [isZstCopyReprV2] at hSafe
              rw [hDestSpan]
              exact checkAggregateCopyHazardLoopV2_disjoint hMem hWf hConc 0 []
                (List.replicate elems.length elemTy) elems (fun _ _ h => h) hOps
                hOpsObs hLen (fun _ h => by cases h) hSafe
      | bool | int _ _ | char | ordering | unit | never | tuple _ | enum _
      | ref _ _ | rawPtr _ _ | slice _ | str | rangeTo _ | rangeFrom _
      | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
      | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRv
  | repeat_ _ _ _ | aggregateRangeTo _ _ | aggregateRangeFrom _ _
  | aggregateRange _ _ _ | aggregateOption _ _ _ | aggregateAdtEnum _ _ _ | aggregateUnion _ _ _ | aggregateRawPtr _ _ _ _ | reifyFnPtr _ _ _
  | aggregateOrdering _ | unsupported => cases hSafe

private theorem derefPlace_exact_srcPlaceCopySpanV2 {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState} {slots : BinTree SymSlotV2}
    {ls : List LocalSlot} {m : SymMemV2} {memState : MemoryState}
    {src : Place} {srcPtrSv : SymValV2} {srcTy : MirTy}
    {isSliceSrc : Bool} {srcObs : List SymObligationV2}
    {srcLay : LayoutData} {pSrc : PtrVal} {aidSrc : AllocId}
    (hMem : m.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hRes : symResolveDerefPlaceV2 (binTreeOfList bodyLocals) slots m src =
      some (srcPtrSv, srcTy, isSliceSrc, srcObs))
    (hObs : symObligationsHoldV2From args base srcObs)
    (hLay : layoutOfTyV2 srcTy = some srcLay)
    (hEvPtr : srcPtrSv.evalFrom args base = some (.ptr pSrc))
    (hAid : pSrc.allocId = some aidSrc) :
    srcPlaceCopySpanV2 bodyLocals ls memState src =
      some (.memRange aidSrc pSrc.offsetBytes.toNat srcLay.size) := by
  have hDeref := symResolveDerefPlaceV2_sound hMem hWf hConc hRes hObs
    (fun _ => ⟨pSrc, hEvPtr⟩)
  cases isSliceSrc with
  | false =>
    let ⟨lid, isRef, baseMut, pv, hPEq, hTy, hLsGet, _, hUns, _, hEvP'⟩ :=
      hDeref
    rw [hEvPtr] at hEvP'; cases hEvP'
    subst hPEq
    cases isRef <;>
      · first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
        dsimp only [srcPlaceCopySpanV2]
        rw [hTy, hLsGet]
        dsimp only
        rw [hAid]
        dsimp only
        rw [hLay]; rfl
  | true =>
    let ⟨lid, isRef, baseMut, sp, slen, aid, offOut, resolvedRest,
      ⟨tail, hPEq, hResIdx⟩, hTy, hLsGet, hAddr, _, _, _, hLt64, hEvP'⟩ :=
      hDeref
    rw [hEvPtr] at hEvP'; cases hEvP'
    cases hAid
    have hOffEq : (UInt64.ofNat offOut).toNat = offOut :=
      symU64_ofNat_toNat_of_blt hLt64
    subst hPEq
    cases tail with
    | nil =>
      dsimp only [resolveIndexProjsV2] at hResIdx
      cases hResIdx; cases hAddr
    | cons _ _ =>
      cases isRef <;>
        · first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
          dsimp only [srcPlaceCopySpanV2]
          rw [hTy, hLsGet]
          dsimp only
          rw [hResIdx]
          dsimp only
          rw [hAddr]
          dsimp only
          rw [hLay, hOffEq]; rfl

private theorem destCopySpanV2_derefOrSlice_memRange {ls : List LocalSlot}
    {dest : PlaceDestV2} {dstTy : MirTy} {dstLay : LayoutData}
    {pDst : PtrVal} {aidDst : AllocId}
    (hDest : dest = .deref dstTy dstLay pDst ∨
      ∃ off, dest = .derefSlice dstTy aidDst off ∧
        pDst = ⟨some aidDst, UInt64.ofNat off, .isize⟩ ∧
        Nat.blt off (Nat.pow 2 64) = true)
    (hLay : layoutOfTyV2 dstTy = some dstLay)
    (hAid : pDst.allocId = some aidDst) :
    destCopySpanV2 ls dest dstTy =
      some (.memRange aidDst pDst.offsetBytes.toNat dstLay.size) := by
  cases hDest with
  | inl hD =>
    subst hD
    dsimp only [destCopySpanV2]
    rw [hAid]; rfl
  | inr hS =>
    let ⟨off, hEq, hPEq, hLt64⟩ := hS
    subst hEq; subst hPEq
    dsimp only [destCopySpanV2]
    rw [hLay, symU64_ofNat_toNat_of_blt hLt64]; rfl

private theorem useCopyOrMove_rv_eval_src {bodyLocals : List MirTy}
    {slots slots1 : BinTree SymSlotV2} {m : SymMemV2} {dstTy : MirTy}
    {op : Operand} {sv : SymValV2} {rvObs : List SymObligationV2}
    (hRv : symEvalRvalueWithTreesV2 (binTreeOfList bodyLocals) slots m dstTy
      (.use op) = some (sv, slots1, rvObs) ∨
      symEvalRvalueWithTreesV2 (binTreeOfList bodyLocals) slots m dstTy
        (.useRetag op) = some (sv, slots1, rvObs)) :
    ∃ opTy opSv s1 opObs,
      symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m op =
        some (opTy, opSv, s1, opObs) ∧
      ∀ args base, symObligationsHoldV2From args base rvObs →
        symObligationsHoldV2From args base opObs := by
  cases hRv with
  | inl hU =>
    dsimp only [symEvalRvalueWithTreesV2] at hU
    cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m op with
    | none => rw [hOp] at hU; cases hU
    | some r =>
      rw [hOp] at hU; dsimp only at hU
      cases hEq : symMirTyEq r.1 dstTy with
      | false => rw [hEq, ite_bool_false rfl] at hU; cases hU
      | true => rw [hEq, ite_bool_true rfl] at hU; cases hU; exact ⟨_, _, _, _, rfl, fun _ _ h => h⟩
  | inr hR =>
    dsimp only [symEvalRvalueWithTreesV2] at hR
    cases hOp : symEvalOperandWithTreesV2 (binTreeOfList bodyLocals) slots m op with
    | none => rw [hOp] at hR; cases hR
    | some r =>
      rw [hOp] at hR; dsimp only at hR
      cases hCond : (symMirTyEq r.1 dstTy && !tyHasDynV2 r.1) with
      | false => rw [hCond, ite_bool_false rfl] at hR; cases hR
      | true =>
        rw [hCond, ite_bool_true rfl] at hR; cases hR
        exact ⟨_, _, _, _, rfl, fun _ _ h => (symObligationsHoldV2_appendObs.mp h).1⟩

theorem checkAssignCopyHazardV2_of_derefSafe {bodyLocals : List MirTy}
    {args : List Val} {base : MemoryState}
    {slots slots1 : BinTree SymSlotV2} {ls : List LocalSlot}
    {m : SymMemV2} {memState memNext : MemoryState}
    {dstPtrSv : SymValV2} {dstTy : MirTy} {dstLay : LayoutData}
    {pDst : PtrVal} {dest : PlaceDestV2}
    {rv : Rvalue} {sv : SymValV2} {v : Val}
    {hazObs rvObs : List SymObligationV2}
    (hMem : m.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf slots = true)
    (hConc : concretizeLocalsV2From args base slots = some ls)
    (hLay : layoutOfTyV2 dstTy = some dstLay)
    (hEvDstPtr : dstPtrSv.evalFrom args base = some (.ptr pDst))
    (hWrite : writeMemPtrV2 memState dstTy pDst v = .ok memNext)
    (hDest : dest = .deref dstTy dstLay pDst ∨
      ∃ aidDst offOut,
        dest = .derefSlice dstTy aidDst offOut ∧
        pDst = ⟨some aidDst, UInt64.ofNat offOut, .isize⟩ ∧
        Nat.blt offOut (Nat.pow 2 64) = true)
    (hHaz : symDerefAssignHazardObs (binTreeOfList bodyLocals) slots m
      dstPtrSv dstTy rv = some hazObs)
    (hHazObs : symObligationsHoldV2From args base hazObs)
    (hRv : symEvalRvalueWithTreesV2 (binTreeOfList bodyLocals) slots m dstTy rv =
      some (sv, slots1, rvObs))
    (hRvObs : symObligationsHoldV2From args base rvObs) :
    checkAssignCopyHazardV2 bodyLocals ls memState dest dstTy rv = .ok () := by
  have hDestSpanIfPos : Nat.blt 0 dstLay.size = true →
      ∃ aidDst,
        pDst.allocId = some aidDst ∧
        destCopySpanV2 ls dest dstTy =
          some (.memRange aidDst pDst.offsetBytes.toNat dstLay.size) := by
    intro hPos
    let ⟨aidDst, hAidEq⟩ := writeMemPtrV2_allocId_of_posSize hLay hPos hWrite
    cases hDest with
    | inl hD =>
      exact ⟨aidDst, hAidEq,
        destCopySpanV2_derefOrSlice_memRange (.inl hD) hLay hAidEq⟩
    | inr hS =>
      let ⟨aidS, offS, hEqS, hPEqS, hLtS⟩ := hS
      rw [hPEqS] at hAidEq; cases hAidEq
      exact ⟨aidDst, by rw [hPEqS],
        destCopySpanV2_derefOrSlice_memRange
          (.inr ⟨offS, hEqS, hPEqS, hLtS⟩) hLay (by rw [hPEqS])⟩
  have hUseNonConst : ∀ {src : Place} {op : Operand},
      (op = .copy src ∨ op = .move src) →
      (symEvalRvalueWithTreesV2 (binTreeOfList bodyLocals) slots m dstTy
        (.use op) = some (sv, slots1, rvObs) ∨
       symEvalRvalueWithTreesV2 (binTreeOfList bodyLocals) slots m dstTy
        (.useRetag op) = some (sv, slots1, rvObs)) →
      symDerefAssignHazardObs (binTreeOfList bodyLocals) slots m dstPtrSv dstTy
        (.use op) = some hazObs →
      checkAssignCopyHazardV2 bodyLocals ls memState dest dstTy (.use op) = .ok () := by
    intro src op hOpKind hRvU hHazU
    cases hOpKind with
    | inl hEqC =>
      subst hEqC
      dsimp only [checkAssignCopyHazardV2]
      cases hMC : isMemoryCopyReprTyV2 dstTy with
      | false => rw [Bool.not_false]; rfl
      | true =>
        rw [Bool.not_true]
        dsimp only [symDerefAssignHazardObs] at hHazU
        rw [hMC, Bool.not_true, ite_bool_false rfl] at hHazU
        cases hImm : symOperandIsConstOrImm (binTreeOfList bodyLocals) slots
            (.copy src) with
        | true =>
          rw [hImm, ite_bool_true rfl] at hHazU
          cases hDPos : symDstPosSizeForDeref dstTy with
          | false => rw [hDPos, ite_bool_false rfl] at hHazU; cases hHazU
          | true =>
            rw [hDPos, ite_bool_true rfl] at hHazU
            dsimp only [symDstPosSizeForDeref] at hDPos
            rw [hLay] at hDPos
            let ⟨aidDst, _, hDS⟩ := hDestSpanIfPos hDPos
            let ⟨_, _, hSpan⟩ := operandIsConstOrImm_span (m := memState) hWf hConc hImm
            cases hSpan with
            | inl hC => let ⟨_, hEqC, _⟩ := hC; cases hEqC
            | inr hL =>
              let ⟨srcLid, srcSteps, hSrcSpan⟩ := hL
              have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState src =
                  some (.immPath srcLid srcSteps) := hSrcSpan
              rw [hDS, hSrcEq]; rfl
        | false =>
          rw [hImm, ite_bool_false rfl] at hHazU
          cases hRes : symResolveDerefPlaceV2 (binTreeOfList bodyLocals) slots m
              src with
          | none => rw [hRes] at hHazU; cases hHazU
          | some r =>
            let (srcPtrSv, srcTy, isSliceSrc, srcObs) := r
            rw [hRes] at hHazU; cases hHazU
            let ⟨⟨msN, dstLN, srcLN, pDN, pSN, aidDN, aidSN,
                hMN, hDLN, hSLN, hEvDN, hEvSN, hAidDN, hAidSN, hNoOv⟩, _⟩ :=
              hHazObs
            rw [hMem] at hMN; cases hMN
            rw [hLay] at hDLN; cases hDLN
            rw [hEvDstPtr] at hEvDN; cases hEvDN
            have hDS := destCopySpanV2_derefOrSlice_memRange (ls := ls)
              (by
                cases hDest with
                | inl hD => exact .inl hD
                | inr hS =>
                  let ⟨aidS, offS, hEqS, hPEqS, hLtS⟩ := hS
                  rw [hPEqS] at hAidDN; cases hAidDN
                  exact .inr ⟨offS, hEqS, hPEqS, hLtS⟩)
              hLay hAidDN
            let ⟨_, _, _, opObs, hOp, hOpObsFn⟩ :=
              useCopyOrMove_rv_eval_src hRvU
            have hOpObs := hOpObsFn args base hRvObs
            dsimp only [symEvalOperandWithTreesV2] at hOp
            have hSrcObs : symObligationsHoldV2From args base srcObs := by
              cases src with
              | mk srcLid srcProj =>
                cases srcProj with
                | nil => cases hRes
                | cons pr srcRest =>
                  cases pr with
                  | deref =>
                    dsimp only at hOp
                    have hRes' : symResolveDerefPlaceV2 (binTreeOfList bodyLocals)
                        slots m ⟨srcLid, .deref :: srcRest⟩ =
                        some (srcPtrSv, srcTy, isSliceSrc, srcObs) := hRes
                    rw [hRes'] at hOp; cases hOp
                    exact (symObligationsHoldV2_appendObs.mp hOpObs).1
                  | field _ _ | constantIndex _ _ _ | subslice _ _ _
                  | downcast _ | index _ | unsupported => cases hRes
            have hSrcSpan := derefPlace_exact_srcPlaceCopySpanV2 hMem hWf hConc
              hRes hSrcObs hSLN hEvSN hAidSN
            rw [hDS, hSrcSpan]; dsimp only; rw [hNoOv]; rfl
    | inr hEqM =>
      subst hEqM
      dsimp only [checkAssignCopyHazardV2]
      cases hMC : isMemoryCopyReprTyV2 dstTy with
      | false => rw [Bool.not_false]; rfl
      | true =>
        rw [Bool.not_true]
        dsimp only [symDerefAssignHazardObs] at hHazU
        rw [hMC, Bool.not_true, ite_bool_false rfl] at hHazU
        cases hImm : symOperandIsConstOrImm (binTreeOfList bodyLocals) slots
            (.copy src) with
        | true =>
          rw [hImm, ite_bool_true rfl] at hHazU
          cases hDPos : symDstPosSizeForDeref dstTy with
          | false => rw [hDPos, ite_bool_false rfl] at hHazU; cases hHazU
          | true =>
            rw [hDPos, ite_bool_true rfl] at hHazU
            dsimp only [symDstPosSizeForDeref] at hDPos
            rw [hLay] at hDPos
            let ⟨aidDst, _, hDS⟩ := hDestSpanIfPos hDPos
            let ⟨_, _, hSpan⟩ := operandIsConstOrImm_span (m := memState) hWf hConc hImm
            cases hSpan with
            | inl hC => let ⟨_, hEqC, _⟩ := hC; cases hEqC
            | inr hL =>
              let ⟨srcLid, srcSteps, hSrcSpan⟩ := hL
              have hSrcEq : srcPlaceCopySpanV2 bodyLocals ls memState src =
                  some (.immPath srcLid srcSteps) := hSrcSpan
              rw [hDS, hSrcEq]; rfl
        | false =>
          let ⟨_, _, _, _, hOp, _⟩ := useCopyOrMove_rv_eval_src hRvU
          -- `.move` cannot read `.deref` (`symResolveDerefPlaceV2`), so only
          -- non-deref `.move` passes `symEvalOperandWithTreesV2`, which
          -- fails when not `imm` if `symResolveDerefPlaceV2` succeeded:
          dsimp only [symEvalOperandWithTreesV2] at hOp
          rw [hImm, ite_bool_false rfl] at hHazU
          cases hRes : symResolveDerefPlaceV2 (binTreeOfList bodyLocals) slots m
              src with
          | none => rw [hRes] at hHazU; cases hHazU
          | some _ =>
            cases src with
            | mk srcLid srcProj =>
              cases srcProj with
              | nil => cases hRes
              | cons pr _ =>
                cases pr with
                | deref => cases hOp
                | field _ _ | constantIndex _ _ _ | subslice _ _ _ | downcast _
                | index _ | unsupported => cases hRes
  cases rv with
  | use op =>
    cases op with
    | constant _ => rfl
    | copy src => exact hUseNonConst (.inl rfl) (.inl hRv) hHaz
    | move src => exact hUseNonConst (.inr rfl) (.inl hRv) hHaz
  | useRetag op =>
    cases op with
    | constant _ => rfl
    | copy src =>
      have hH := hUseNonConst (.inl rfl) (.inr hRv) hHaz
      exact hH
    | move src =>
      have hH := hUseNonConst (.inr rfl) (.inr hRv) hHaz
      exact hH
  | binaryOp _ _ _ | unaryOp _ _ | cast _ _ _ | discriminant _
  | ref _ _ | addressOf _ _ | fakeAddressOf _ => rfl
  | aggregateTuple fields =>
    dsimp only [symDerefAssignHazardObs] at hHaz
    cases hCond : ((isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
        symDstPosSizeForDeref dstTy) &&
        fields.all (symOperandIsConstOrImm (binTreeOfList bodyLocals) slots)) with
    | false => rw [hCond, ite_bool_false rfl] at hHaz; cases hHaz
    | true =>
      have hPosOrZst := symBoolAndLeft hCond
      have hAllImm := symBoolAndRight hCond
      dsimp only [checkAssignCopyHazardV2]
      cases hRepr : copyReprOfTyV2 dstTy with
      | zst _ => rfl
      | scalar _ | scalarPair _ | memoryCopy =>
        rw [hRepr] at hPosOrZst
        dsimp only [isZstCopyReprV2, symDstPosSizeForDeref] at hPosOrZst
        rw [hLay] at hPosOrZst
        let ⟨aidDst, _, hDS⟩ := hDestSpanIfPos hPosOrZst
        dsimp only [symEvalRvalueWithTreesV2] at hRv
        cases dstTy with
        | unit => cases hRepr
        | tuple fieldTys =>
          dsimp only [asTupleOrUnitTy?] at hRv
          cases hOps : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
              slots fields with
          | none => rw [hOps] at hRv; cases hRv
          | some r =>
            rw [hOps] at hRv; dsimp only at hRv
            cases hEq : symMirTyListEq (r.1.map Prod.fst) fieldTys with
            | false => rw [hEq, ite_bool_false rfl] at hRv; cases hRv
            | true =>
              have hLen : fieldTys.length = fields.length := by
                have h1 := symMirTyListEq_length hEq
                have h2 := symEvalOperandsWithTreesV2_length hOps
                rw [list_length_map, h2] at h1; exact h1.symm
              rw [hDS]
              exact checkAggregateCopyHazardLoopV2_of_constOrImm_memRange hWf
                hConc 0 [] fieldTys fields hLen (fun _ h => by cases h) hAllImm
        | bool | int _ _ | char | ordering | never | enum _ | ref _ _
        | rawPtr _ _ | slice _ | str | array _ _ | rangeTo _ | rangeFrom _
        | option _ | range _ | box _ | vec _ | struct_ _ _ | recAdt _ _
        | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRv
  | aggregateStruct structTy fields =>
    dsimp only [symDerefAssignHazardObs] at hHaz
    cases hCond : ((isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
        symDstPosSizeForDeref dstTy) &&
        fields.all (symOperandIsConstOrImm (binTreeOfList bodyLocals) slots)) with
    | false => rw [hCond, ite_bool_false rfl] at hHaz; cases hHaz
    | true =>
      have hPosOrZst := symBoolAndLeft hCond
      have hAllImm := symBoolAndRight hCond
      dsimp only [checkAssignCopyHazardV2]
      cases hRepr : copyReprOfTyV2 dstTy with
      | zst _ => rfl
      | scalar _ | scalarPair _ | memoryCopy =>
        rw [hRepr] at hPosOrZst
        dsimp only [isZstCopyReprV2, symDstPosSizeForDeref] at hPosOrZst
        rw [hLay] at hPosOrZst
        let ⟨aidDst, _, hDS⟩ := hDestSpanIfPos hPosOrZst
        dsimp only [symEvalRvalueWithTreesV2] at hRv
        cases hDstEq : symMirTyEq dstTy structTy with
        | false => rw [hDstEq, Bool.not_false, ite_bool_true rfl] at hRv; cases hRv
        | true =>
          rw [hDstEq, Bool.not_true, ite_bool_false rfl] at hRv
          cases hFs : asStructFields? structTy with
          | none => rw [hFs] at hRv; cases hRv
          | some fieldTys =>
            rw [hFs] at hRv
            cases hOps : symEvalOperandsWithTreesV2 (binTreeOfList bodyLocals) m
                slots fields with
            | none => rw [hOps] at hRv; cases hRv
            | some r =>
              rw [hOps] at hRv; dsimp only at hRv
              cases hEq : symMirTyListEq (r.1.map Prod.fst) fieldTys with
              | false => rw [hEq, ite_bool_false rfl] at hRv; cases hRv
              | true =>
                have hLen : fieldTys.length = fields.length := by
                  have h1 := symMirTyListEq_length hEq
                  have h2 := symEvalOperandsWithTreesV2_length hOps
                  rw [list_length_map, h2] at h1; exact h1.symm
                have hDstEq' := symMirTyEq_sound hDstEq
                subst hDstEq'
                rw [hDS]
                cases dstTy with
                | struct_ _ _ =>
                  cases hFs
                  exact checkAggregateCopyHazardLoopV2_of_constOrImm_memRange hWf
                    hConc 0 [] fieldTys fields hLen (fun _ h => by cases h)
                    hAllImm
                | recAdt id defn =>
                  dsimp only [asStructFields?] at hFs
                  cases hUnf : unfoldRecV2 id defn with
                  | struct_ _ _ =>
                    rw [hUnf] at hFs; cases hFs
                    dsimp only; rw [hUnf]
                    exact checkAggregateCopyHazardLoopV2_of_constOrImm_memRange
                      hWf hConc 0 [] fieldTys fields hLen
                      (fun _ h => by cases h) hAllImm
                  | bool | int _ _ | unit | never | char | ordering | enum _
                  | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str | array _ _
                  | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
                  | option _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                  | unsupported => rw [hUnf] at hFs; cases hFs
                | bool | int _ _ | unit | never | char | ordering | enum _
                | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str | array _ _
                | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
                | option _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hFs
  | aggregateArray elemTy elems =>
    dsimp only [symDerefAssignHazardObs] at hHaz
    cases hCond : ((isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
        symDstPosSizeForDeref dstTy) &&
        elems.all (symOperandIsConstOrImm (binTreeOfList bodyLocals) slots)) with
    | false => rw [hCond, ite_bool_false rfl] at hHaz; cases hHaz
    | true =>
      have hPosOrZst := symBoolAndLeft hCond
      have hAllImm := symBoolAndRight hCond
      dsimp only [checkAssignCopyHazardV2]
      cases hRepr : copyReprOfTyV2 dstTy with
      | zst _ => rfl
      | scalar _ | scalarPair _ | memoryCopy =>
        rw [hRepr] at hPosOrZst
        dsimp only [isZstCopyReprV2, symDstPosSizeForDeref] at hPosOrZst
        rw [hLay] at hPosOrZst
        let ⟨aidDst, _, hDS⟩ := hDestSpanIfPos hPosOrZst
        have hRep : ∀ (n : Nat) (x : MirTy),
            (List.replicate n x).length = n := by
          intro n x; induction n with
          | zero => rfl
          | succ k ih => exact congrArg Nat.succ ih
        rw [hDS]
        exact checkAggregateCopyHazardLoopV2_of_constOrImm_memRange hWf hConc 0
          [] (List.replicate elems.length elemTy) elems
          (hRep elems.length elemTy) (fun _ h => by cases h) hAllImm
  | repeat_ _ _ _ | aggregateRangeTo _ _ | aggregateRangeFrom _ _
  | aggregateRange _ _ _ | aggregateOption _ _ _ | aggregateAdtEnum _ _ _ | aggregateUnion _ _ _ | aggregateRawPtr _ _ _ _ | reifyFnPtr _ _ _
  | aggregateOrdering _ | unsupported => cases hHaz

/-! ## 5. Statement Soundness (`symStepStmtWithTreesV2_sound`) -/

private theorem symResolveDerefPlaceV2_sliceTail_kind
    {localsT : BinTree MirTy} {slotsT : BinTree SymSlotV2} {m : SymMemV2}
    {lid : LocalId} {tail : List ProjectionElem} {ptrSv : SymValV2}
    {elemTy : MirTy} {obs : List SymObligationV2}
    (hRes : symResolveDerefPlaceV2 localsT slotsT m ⟨lid, .deref :: tail⟩ =
      some (ptrSv, elemTy, true, obs)) :
    (∃ off minLen fromEnd, tail = [.constantIndex off minLen fromEnd]) ∨
    (∃ idxLid, tail = [.index idxLid]) := by
  dsimp only [symResolveDerefPlaceV2] at hRes
  cases hTy : binTreeGet? localsT lid with
  | none => rw [hTy] at hRes; cases hRes
  | some baseTy =>
    rw [hTy] at hRes
    cases hSl : binTreeGet? slotsT lid with
    | none => rw [hSl] at hRes; cases hRes
    | some sl =>
      rw [hSl] at hRes
      cases sl with
      | dead | uninit _ | partialTuple _ => cases hRes
      | val _ =>
        dsimp only at hRes
        cases hBase : asPtrOrRefTy? baseTy with
        | none => rw [hBase] at hRes; cases hRes
        | some r =>
          rw [hBase] at hRes; dsimp only at hRes
          cases tail with
          | nil =>
            dsimp only at hRes
            cases hC : (!isUnsizedTy r.2.2 && (layoutOfTyV2 r.2.2).isSome) with
            | false => rw [hC, ite_bool_false rfl] at hRes; cases hRes
            | true => rw [hC, ite_bool_true rfl] at hRes; cases hRes
          | cons ep rest =>
            cases rest with
            | cons _ _ => cases hRes
            | nil =>
              cases ep with
              | constantIndex o ml fe => exact .inl ⟨o, ml, fe, rfl⟩
              | index idxL => exact .inr ⟨idxL, rfl⟩
              | deref | field _ _ | subslice _ _ _ | downcast _ | unsupported =>
                dsimp only at hRes
                cases hAsSl : asSliceTy? r.2.2 with
                | none => rw [hAsSl] at hRes; cases hRes
                | some sEl =>
                  rw [hAsSl] at hRes; dsimp only at hRes
                  cases hBad : (isUnsizedTy sEl || isRefTy sEl ||
                      (layoutOfTyV2 sEl).isNone) with
                  | true => rw [hBad, ite_bool_true rfl] at hRes; cases hRes
                  | false => rw [hBad, ite_bool_false rfl] at hRes; cases hRes

private theorem placeStaticTyV2_slice_of_tail {bodyLocals : List MirTy}
    {lid : LocalId} {isRef : Bool} {ptrMut : Mutability} {elemTy : MirTy}
    {tail : List ProjectionElem}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (if isRef then MirTy.ref ptrMut (.slice elemTy)
            else MirTy.rawPtr ptrMut (.slice elemTy)))
    (hTail : (∃ off minLen fromEnd, tail = [.constantIndex off minLen fromEnd]) ∨
      (∃ idxLid, tail = [.index idxLid])) :
    placeStaticTyV2 bodyLocals ⟨lid, .deref :: tail⟩ = some elemTy := by
  cases hTail with
  | inl hC =>
    let ⟨o, m, f, hEq⟩ := hC; subst hEq
    cases isRef <;>
      · first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
        dsimp only [placeStaticTyV2, placeProjectedTyV2, isUnsizedTy,
          sliceProjectedTyV2, stepProjectedTyV2]
        rw [hTy]; rfl
  | inr hI =>
    let ⟨il, hEq⟩ := hI; subst hEq
    cases isRef <;>
      · first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
        dsimp only [placeStaticTyV2, placeProjectedTyV2, isUnsizedTy,
          sliceProjectedTyV2, stepProjectedTyV2]
        rw [hTy]; rfl

private theorem symStepStmt_derefCore_aux {p : Program} {body : Body}
    {bb : BasicBlock} {args : List Val} {cm : CallerMemory} {base : MemoryState}
    {memState : MemoryState} {f : SymFrameV2} {ls : List LocalSlot}
    {lid : LocalId} {rest : List ProjectionElem} {rv : Rvalue}
    {ptrSv : SymValV2} {dstPtTy : MirTy} {isSliceElem : Bool}
    {ptrObs hazObs rvObs : List SymObligationV2} {sv : SymValV2}
    {locals1 : BinTree SymSlotV2} {dstLay : LayoutData}
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
      some (.assign ⟨lid, .deref :: rest⟩ rv))
    (hMem : f.mem.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2From args base f.locals = some ls)
    (hMut : ∃ (isRef : Bool), Trusted.MirSemantics.getElem? body.locals lid =
      some (if isRef then MirTy.ref .mut
              (if isSliceElem then .slice dstPtTy else dstPtTy)
            else MirTy.rawPtr .mut
              (if isSliceElem then .slice dstPtTy else dstPtTy)))
    (hRes : symResolveDerefPlaceV2 (binTreeOfList body.locals) f.locals f.mem
      ⟨lid, .deref :: rest⟩ = some (ptrSv, dstPtTy, isSliceElem, ptrObs))
    (hLay : layoutOfTyV2 dstPtTy = some dstLay)
    (hPosSlice : isSliceElem = true → Nat.blt 0 dstLay.size = true)
    (hHaz : symDerefAssignHazardObs (binTreeOfList body.locals) f.locals f.mem
      ptrSv dstPtTy rv = some hazObs)
    (hRv : symEvalRvalueWithTreesV2 (binTreeOfList body.locals) f.locals f.mem
      dstPtTy rv = some (sv, locals1, rvObs))
    (hObs : symObligationsHoldV2From args base
      (appendObs ptrObs (appendObs hazObs
        (appendObs rvObs [SymObligationV2.writable f.mem ptrSv dstPtTy sv])))) :
    ∃ (memNext : MemoryState) (ls' : List LocalSlot),
      (SymMemV2.store f.mem ptrSv dstPtTy sv).evalFrom args base = some memNext ∧
      BinChunkTree.wf locals1 = true ∧
      concretizeLocalsV2From args base locals1 = some ls' ∧
      evalStepV2 p (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) cm
          memState) =
        .step (stateV2 (frameV2 f.defId f.blockIdx (f.stmtIdx + 1) ls') cm
          memNext) := by
  let ⟨hPtrObs, hRestObs1⟩ := symObligationsHoldV2_appendObs.mp hObs
  let ⟨hHazObs, hRestObs2⟩ := symObligationsHoldV2_appendObs.mp hRestObs1
  let ⟨hRvObs, hWriteObs⟩ := symObligationsHoldV2_appendObs.mp hRestObs2
  let ⟨msW, pvW, vW, memNext, hMW, hEvPtrW, hEvSvW, hChkW, hW⟩ := hWriteObs.1
  rw [hMem] at hMW; cases hMW
  let ⟨ls1, hWf1, hConc1, hEvalRv⟩ :=
    symEvalRvalueWithTreesV2_sound (vtables := body.vtables)
      hMem hWf hConc hRv hRvObs hEvSvW
  have hMemNext :
      (SymMemV2.store f.mem ptrSv dstPtTy sv).evalFrom args base = some memNext := by
    rw [SymMemV2.evalFrom_store, hMem, hEvPtrW, hEvSvW]
    dsimp only [valStoreMem?]; rw [hW]
  have hDeref := symResolveDerefPlaceV2_sound hMem hWf hConc hRes hPtrObs
    (fun _ => ⟨pvW, hEvPtrW⟩)
  cases hSlFlag : isSliceElem with
  | false =>
    subst hSlFlag
    let ⟨lid', isRef', baseMut', pv, hPEq, hTy, hLsGet, _, hUns, _, hEvP'⟩ :=
      hDeref
    rw [hEvPtrW] at hEvP'; cases hEvP'
    have hLidEq : lid = lid' := congrArg Place.localId hPEq
    have hProjEq : [ProjectionElem.deref] =
        (ProjectionElem.deref :: rest) := by
      exact (congrArg Place.projection hPEq).symm
    have hRestNil : rest = [] := (List.cons.inj hProjEq).2.symm
    subst hLidEq; subst hRestNil
    let ⟨isRef, hTyMut⟩ := hMut
    rw [hTy] at hTyMut
    have hMutEq : baseMut' = .mut := by
      cases isRef' <;> cases isRef <;> cases hTyMut <;> rfl
    subst hMutEq
    have hStaticTy : placeStaticTyV2 body.locals ⟨lid, [.deref]⟩ =
        some dstPtTy := by
      cases isRef' <;>
        · first | rw [ite_bool_true rfl] at hTy | rw [ite_bool_false rfl] at hTy
          dsimp only [placeStaticTyV2]
          rw [hTy]
          dsimp only [placeProjectedTyV2, stepProjectedTyV2]
          rw [hUns]; rfl
    have hResDest := resolvePlaceDestV2_deref_ok (memState := memState) hTy hLsGet hUns hLay
    let ⟨_, hWDest⟩ := writeMemPtrV2_to_writePlaceDestV2_deref (ls := ls1) hLay hW
    have hHazOk := checkAssignCopyHazardV2_of_derefSafe hMem hWf hConc hLay
      hEvPtrW hW (.inl rfl) hHaz hHazObs hRv hRvObs
    refine ⟨memNext, ls1, hMemNext, hWf1, hConc1, ?_⟩
    rw [evalStepV2_stmt hBody hBB hStmt]
    dsimp only [evalStatementV2]
    rw [hStaticTy]; dsimp only
    rw [hResDest]; dsimp only
    rw [hEvalRv]; dsimp only
    rw [hWDest]; dsimp only
    rw [hHazOk]
  | true =>
    subst hSlFlag
    let ⟨lid', isRef', baseMut', sp, slen, aid, offOut, resolvedRest,
      ⟨tail, hPEq, hResIdx⟩, hTy, hLsGet, hAddr, hUns, _, _, hLt64, hEvP'⟩ :=
      hDeref
    rw [hEvPtrW] at hEvP'; cases hEvP'
    have hLidEq : lid = lid' := congrArg Place.localId hPEq
    have hTailEq : ProjectionElem.deref :: rest = .deref :: tail :=
      congrArg Place.projection hPEq
    have hRestTail : rest = tail := (List.cons.inj hTailEq).2
    subst hLidEq; subst hRestTail
    let ⟨isRef, hTyMut⟩ := hMut
    rw [hTy] at hTyMut
    have hMutEq : baseMut' = .mut := by
      cases isRef' <;> cases isRef <;> cases hTyMut <;> rfl
    subst hMutEq
    have hTailKind := symResolveDerefPlaceV2_sliceTail_kind hRes
    have hTailSingle : ∃ e, rest = [e] := by
      cases hTailKind with
      | inl h => let ⟨o, ml, fe, hEq⟩ := h; exact ⟨.constantIndex o ml fe, hEq⟩
      | inr h => let ⟨idxL, hEq⟩ := h; exact ⟨.index idxL, hEq⟩
    have hStaticTy := placeStaticTyV2_slice_of_tail hTy hTailKind
    have hResDest := resolvePlaceDestV2_slice_ok hTailSingle hResIdx hTy hLsGet hAddr
    let ⟨_, hWDest⟩ := writeMemPtrV2_to_writePlaceDestV2_slice (ls := ls1) hUns hLay
      (hPosSlice rfl) hLt64 hW
    have hHazOk := checkAssignCopyHazardV2_of_derefSafe hMem hWf hConc hLay
      hEvPtrW hW (.inr ⟨aid, offOut, rfl, rfl, hLt64⟩) hHaz hHazObs hRv hRvObs
    refine ⟨memNext, ls1, hMemNext, hWf1, hConc1, ?_⟩
    rw [evalStepV2_stmt hBody hBB hStmt]
    dsimp only [evalStatementV2]
    rw [hStaticTy]; dsimp only
    rw [hResDest]; dsimp only
    rw [hEvalRv]; dsimp only
    rw [hWDest]; dsimp only
    rw [hHazOk]

/-- Write a validated value into an immediate or partially moved tuple local
destination `.local lid` in Profile v2. -/
theorem writePlaceDestV2_immOrPartial_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val}
    {old : LocalSlot}
    (hCheck : checkValV2 val ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some old)
    (hKind : (∃ optV, old = .immediate optV) ∨ (∃ fs, old = .partialTuple fs))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate (some val)) =
      some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) := by
  unfold writePlaceDestV2
  rw [ite_bool_false (by rw [hCheck]; rfl)]
  dsimp only
  rw [hSlot]
  cases hKind with
  | inl hI =>
    let ⟨_, hEq⟩ := hI
    subst hEq
    dsimp only
    rw [hSet]
  | inr hP =>
    let ⟨_, hEq⟩ := hP
    subst hEq
    dsimp only
    rw [hSet]

theorem symStepStmtWithTreesV2_sound {p : Program} {body : Body}
    {bb : BasicBlock} {args : List Val} {cm : CallerMemory} {base : MemoryState}
    {memState : MemoryState} {f f' : SymFrameV2} {ls : List LocalSlot}
    {stmt : StatementKind} {obs : List SymObligationV2}
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = some stmt)
    (hMem : f.mem.evalFrom args base = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2From args base f.locals = some ls)
    (hStep : symStepStmtWithTreesV2 (binTreeOfList body.locals) f stmt =
      .ok (f', obs))
    (hObs : symObligationsHoldV2From args base obs) :
    ∃ (memNext : MemoryState) (ls' : List LocalSlot),
      f'.mem.evalFrom args base = some memNext ∧
      BinChunkTree.wf f'.locals = true ∧
      concretizeLocalsV2From args base f'.locals = some ls' ∧
      f'.defId = f.defId ∧ f'.blockIdx = f.blockIdx ∧
      f'.stmtIdx = f.stmtIdx + 1 ∧
      evalStepV2 p (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) cm
          memState) =
        .step (stateV2 (frameV2 f'.defId f'.blockIdx f'.stmtIdx ls') cm
          memNext) := by
  cases stmt with
  | nop =>
    cases hStep
    exact ⟨memState, ls, hMem, hWf, hConc, rfl, rfl, rfl,
      evalStepV2_nop hBody hBB hStmt⟩
  | storageLive lid =>
    dsimp only [symStepStmtWithTreesV2] at hStep
    rw [binTreeGet?_ofList] at hStep
    cases hTy : Trusted.MirSemantics.getElem? body.locals lid with
    | none => rw [hTy] at hStep; cases hStep
    | some ty =>
      rw [hTy] at hStep
      cases hOld : binTreeGet? f.locals lid with
      | none => rw [hOld] at hStep; cases hStep
      | some oldSl =>
        rw [hOld] at hStep
        dsimp only at hStep
        cases hSet : binTreeSet? f.locals lid (.uninit ty) with
        | none => rw [hSet] at hStep; cases hStep
        | some l1 =>
          rw [hSet] at hStep; cases hStep
          let ⟨oldC, hOldC, hLsGet⟩ :=
            binTreeToListMapOpt_get? hWf hConc hOld
          let ⟨ls1, hSetLs, hConc1, hWf1⟩ :=
            binTreeToListMapOpt_set? hWf hConc hSet
              (newB := liveUninitSlot ty) rfl
          exact ⟨memState, ls1, hMem, hWf1, hConc1, rfl, rfl, rfl,
            evalStepV2_storageLive hBody hBB hStmt hTy hLsGet hSetLs
              (deallocateLocal_of_concretize hOldC)⟩
  | storageDead lid =>
    dsimp only [symStepStmtWithTreesV2] at hStep
    cases hZ : Nat.beq lid 0 with
    | true => rw [hZ, ite_bool_true rfl] at hStep; cases hStep
    | false =>
      rw [hZ, ite_bool_false rfl] at hStep
      cases hOld : binTreeGet? f.locals lid with
      | none => rw [hOld] at hStep; cases hStep
      | some oldSl =>
        rw [hOld] at hStep
        dsimp only at hStep
        cases hSet : binTreeSet? f.locals lid .dead with
        | none => rw [hSet] at hStep; cases hStep
        | some l1 =>
          rw [hSet] at hStep; cases hStep
          let ⟨oldC, hOldC, hLsGet⟩ :=
            binTreeToListMapOpt_get? hWf hConc hOld
          let ⟨ls1, hSetLs, hConc1, hWf1⟩ :=
            binTreeToListMapOpt_set? hWf hConc hSet (newB := .dead) rfl
          exact ⟨memState, ls1, hMem, hWf1, hConc1, rfl, rfl, rfl,
            evalStepV2_storageDead hBody hBB hStmt hZ hLsGet hSetLs
              (deallocateLocal_of_concretize hOldC)⟩
  | assign dst rv =>
    cases dst with
    | mk lid proj =>
      cases proj with
      | nil =>
        dsimp only [symStepStmtWithTreesV2] at hStep
        rw [binTreeGet?_ofList] at hStep
        cases hDst0 : binTreeGet? f.locals lid with
        | none => rw [hDst0] at hStep; cases hStep
        | some dstSl0 =>
          rw [hDst0] at hStep
          cases hTy : Trusted.MirSemantics.getElem? body.locals lid with
          | none => rw [hTy] at hStep; cases hStep
          | some dstTy =>
            rw [hTy] at hStep; dsimp only at hStep
            cases hGuard : (!isImmediateSlot dstSl0 ||
                !symAssignHazardSafe (binTreeOfList body.locals) f.locals lid
                  dstTy rv) with
            | true => rw [hGuard, ite_bool_true rfl] at hStep; cases hStep
            | false =>
              rw [hGuard, ite_bool_false rfl] at hStep
              have hDstImm0 : isImmediateSlot dstSl0 = true := by
                cases hI : isImmediateSlot dstSl0 with
                | true => rfl
                | false => rw [hI] at hGuard; cases hGuard
              have hHazSafe : symAssignHazardSafe (binTreeOfList body.locals)
                  f.locals lid dstTy rv = true := by
                cases hS : symAssignHazardSafe (binTreeOfList body.locals)
                    f.locals lid dstTy rv with
                | true => rfl
                | false => rw [hDstImm0, hS] at hGuard; cases hGuard
              cases hRv : symEvalRvalueWithTreesV2 (binTreeOfList body.locals)
                  f.locals f.mem dstTy rv with
              | none => rw [hRv] at hStep; cases hStep
              | some r =>
                let (sv, s1, rvObs) := r
                rw [hRv] at hStep; dsimp only at hStep
                cases hSlot : binTreeGet? s1 lid with
                | none => rw [hSlot] at hStep; cases hStep
                | some sl1 =>
                  rw [hSlot] at hStep; dsimp only at hStep
                  cases hImm : isImmediateSlot sl1 with
                  | false => rw [hImm, ite_bool_false rfl] at hStep; cases hStep
                  | true =>
                    rw [hImm, ite_bool_true rfl] at hStep
                    cases hSet : binTreeSet? s1 lid (.val sv) with
                    | none => rw [hSet] at hStep; cases hStep
                    | some s2 =>
                      rw [hSet] at hStep; cases hStep
                      let ⟨hRvObs, hChkObs⟩ := symObligationsHoldV2_appendObs.mp hObs
                      let ⟨v, hEv, hChk0⟩ := hChkObs.1
                      let ⟨ls1, hWf1, hConc1, hEvalRv⟩ :=
                        symEvalRvalueWithTreesV2_sound (vtables := body.vtables)
                          hMem hWf hConc hRv hRvObs hEv
                      let ⟨oldC, hOldC, hLs1Get⟩ :=
                        binTreeToListMapOpt_get? hWf1 hConc1 hSlot
                      have hOldKind := immediateOrPartial_of_concretize hImm hOldC
                      have hNewSl : (SymSlotV2.val sv).concretizeFrom args base =
                          some (.immediate (some v)) := by
                        dsimp only [SymSlotV2.concretizeFrom]; rw [hEv]
                      let ⟨ls2, hSetLs2, hConc2, hWf2⟩ :=
                        binTreeToListMapOpt_set? hWf1 hConc1 hSet hNewSl
                      have hPlaceTy : placeStaticTyV2 body.locals ⟨lid, []⟩ =
                          some dstTy := by
                        unfold placeStaticTyV2; rw [hTy]
                      have hHazOk := checkAssignCopyHazardV2_of_safe hMem hWf hConc
                        hDst0 hDstImm0 hHazSafe hRv hRvObs
                      exact ⟨memState, ls2, hMem, hWf2, hConc2, rfl, rfl, rfl,
                        evalStepV2_assign_local hBody hBB hStmt hPlaceTy hEvalRv
                          (writePlaceDestV2_immOrPartial_ok hChk0 hLs1Get
                            hOldKind hSetLs2)
                          hHazOk⟩
      | cons pr rest =>
        cases pr with
        | deref =>
          dsimp only [symStepStmtWithTreesV2] at hStep
          rw [binTreeGet?_ofList] at hStep
          cases hTy : Trusted.MirSemantics.getElem? body.locals lid with
          | none => rw [hTy] at hStep; cases hStep
          | some baseTy =>
            rw [hTy] at hStep
            cases hSl : binTreeGet? f.locals lid with
            | none => rw [hSl] at hStep; cases hStep
            | some sl =>
              rw [hSl] at hStep
              cases sl with
              | dead | uninit _ | partialTuple _ => cases hStep
              | val ptrSym =>
                dsimp only at hStep
                cases hBase : asPtrOrRefTy? baseTy with
                | none => rw [hBase] at hStep; cases hStep
                | some rb =>
                  let (isRefB, ptrMutB, ptB) := rb
                  rw [hBase] at hStep; dsimp only at hStep
                  cases hMutB : Mutability.beq ptrMutB .mut with
                  | false => rw [hMutB, Bool.not_false, ite_bool_true rfl] at hStep; cases hStep
                  | true =>
                    rw [hMutB, Bool.not_true, ite_bool_false rfl] at hStep
                    have hMutEq := symMut_beq_sound hMutB
                    cases hRes : symResolveDerefPlaceV2 (binTreeOfList body.locals)
                        f.locals f.mem ⟨lid, .deref :: rest⟩ with
                    | none => rw [hRes] at hStep; cases hStep
                    | some dr =>
                      let (ptrSv, dstPtTy, isSliceElem, ptrObs) := dr
                      rw [hRes] at hStep; dsimp only at hStep
                      have hMutTy : ∃ (isRef : Bool),
                          Trusted.MirSemantics.getElem? body.locals lid =
                          some (if isRef then MirTy.ref .mut
                                  (if isSliceElem then .slice dstPtTy else dstPtTy)
                                else MirTy.rawPtr .mut
                                  (if isSliceElem then .slice dstPtTy else dstPtTy)) := by
                        cases isSliceElem with
                        | false =>
                          dsimp only [symResolveDerefPlaceV2] at hRes
                          rw [binTreeGet?_ofList, hTy, hSl] at hRes
                          dsimp only at hRes
                          rw [hBase] at hRes
                          dsimp only at hRes
                          cases rest with
                          | nil =>
                            cases hC : (!isUnsizedTy ptB && (layoutOfTyV2 ptB).isSome) with
                            | false => rw [hC, ite_bool_false rfl] at hRes; cases hRes
                            | true =>
                              rw [hC, ite_bool_true rfl] at hRes; cases hRes
                              refine ⟨isRefB, ?_⟩
                              cases baseTy <;> cases hBase <;> subst hMutEq <;> exact hTy
                          | cons ep tl =>
                            cases tl with
                            | cons _ _ => cases hRes
                            | nil =>
                              cases hAsSl : asSliceTy? ptB with
                            | none => rw [hAsSl] at hRes; cases hRes
                            | some sEl =>
                              rw [hAsSl] at hRes; dsimp only at hRes
                              cases hBad : (isUnsizedTy sEl || isRefTy sEl ||
                                  (layoutOfTyV2 sEl).isNone) with
                              | true => rw [hBad, ite_bool_true rfl] at hRes; cases hRes
                              | false =>
                                rw [hBad, ite_bool_false rfl] at hRes
                                cases ep with
                                | constantIndex _ _ _ => cases hRes
                                | index idxL =>
                                  dsimp only at hRes
                                  cases hGT : binTreeGet? (binTreeOfList body.locals) idxL with
                                  | none => rw [hGT] at hRes; cases hRes
                                  | some ity =>
                                    rw [hGT] at hRes
                                    cases ity with
                                    | int iw is =>
                                      cases iw with
                                      | isize =>
                                        cases is with
                                        | true => cases hRes
                                        | false =>
                                          cases hGS : binTreeGet? f.locals idxL with
                                          | none => rw [hGS] at hRes; cases hRes
                                          | some slI =>
                                            rw [hGS] at hRes
                                            cases slI <;> cases hRes
                                      | i8 | i16 | i32 | i64 | i128 => cases hRes
                                    | bool | unit | never | char | str | ordering
                                    | enum _ | tuple _ | ref _ _ | rawPtr _ _
                                    | slice _ | array _ _ | vec _ | box _
                                    | rangeTo _ | rangeFrom _ | range _
                                    | option _ | struct_ _ _ | recAdt _ _
                                    | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRes
                                | deref | field _ _ | subslice _ _ _ | downcast _ | unsupported => cases hRes
                        | true =>
                          dsimp only [symResolveDerefPlaceV2] at hRes
                          rw [binTreeGet?_ofList, hTy, hSl] at hRes
                          dsimp only at hRes
                          rw [hBase] at hRes
                          dsimp only at hRes
                          cases rest with
                          | nil =>
                            cases hC : (!isUnsizedTy ptB && (layoutOfTyV2 ptB).isSome) with
                            | false => rw [hC, ite_bool_false rfl] at hRes; cases hRes
                            | true => rw [hC, ite_bool_true rfl] at hRes; cases hRes
                          | cons ep tl =>
                            cases tl with
                            | cons _ _ => cases hRes
                            | nil =>
                              cases hPtSl : ptB with
                              | slice sEl =>
                                subst hPtSl
                                dsimp only [asSliceTy?] at hRes
                                cases hB0 : (isUnsizedTy sEl || isRefTy sEl ||
                                    (layoutOfTyV2 sEl).isNone) with
                                | true => rw [hB0, ite_bool_true rfl] at hRes; cases hRes
                                | false =>
                                  rw [hB0, ite_bool_false rfl] at hRes
                                  have hPtEq : sEl = dstPtTy := by
                                    cases ep with
                                    | constantIndex _ _ _ => cases hRes; rfl
                                    | index idxL =>
                                      dsimp only at hRes
                                      cases hIT : binTreeGet? (binTreeOfList body.locals) idxL with
                                      | none => rw [hIT] at hRes; cases hRes
                                      | some ity =>
                                        rw [hIT] at hRes
                                        cases ity with
                                        | int iw is =>
                                          cases iw with
                                          | isize =>
                                            cases is with
                                            | true => cases hRes
                                            | false =>
                                              cases hIS : binTreeGet? f.locals idxL with
                                              | none => rw [hIS] at hRes; cases hRes
                                              | some isl =>
                                                rw [hIS] at hRes
                                                cases isl <;> cases hRes; rfl
                                          | i8 | i16 | i32 | i64 | i128 => cases hRes
                                        | bool | unit | never | char | str | ordering
                                        | enum _ | tuple _ | ref _ _ | rawPtr _ _
                                        | slice _ | array _ _ | vec _ | box _
                                        | rangeTo _ | rangeFrom _ | range _
                                        | option _ | struct_ _ _ | recAdt _ _
                                        | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRes
                                    | deref | field _ _ | subslice _ _ _ | downcast _ | unsupported => cases hRes
                                  subst hPtEq
                                  refine ⟨isRefB, ?_⟩
                                  cases baseTy <;> cases hBase <;> subst hMutEq <;> exact hTy
                              | bool | int _ _ | unit | never | char | str | ordering
                              | enum _ | tuple _ | ref _ _ | rawPtr _ _ | array _ _
                              | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
                              | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                              | adtEnum _ _ | unsupported =>
                                rw [hPtSl] at hRes; cases hRes
                      cases isSliceElem with
                      | true =>
                        cases hLay : layoutOfTyV2 dstPtTy with
                        | none => rw [hLay] at hStep; cases hStep
                        | some elemLay =>
                          rw [hLay] at hStep; dsimp only at hStep
                          cases hZero : Nat.beq elemLay.size 0 with
                          | true => rw [hZero, ite_bool_true rfl] at hStep; cases hStep
                          | false =>
                            rw [hZero, ite_bool_false rfl] at hStep
                            have hPos : Nat.blt 0 elemLay.size = true := by
                              cases hS : elemLay.size with
                              | zero => rw [hS] at hZero; cases hZero
                              | succ _ => rfl
                            cases hHaz : symDerefAssignHazardObs
                                (binTreeOfList body.locals) f.locals f.mem
                                ptrSv dstPtTy rv with
                            | none => rw [hHaz] at hStep; cases hStep
                            | some hazObs =>
                              rw [hHaz] at hStep
                              cases hRv : symEvalRvalueWithTreesV2
                                  (binTreeOfList body.locals) f.locals f.mem
                                  dstPtTy rv with
                              | none => rw [hRv] at hStep; cases hStep
                              | some rr =>
                                let (sv, locals1, rvObs) := rr
                                rw [hRv] at hStep; cases hStep
                                let ⟨memNext, ls', hMN, hWf', hConc', hEvStep⟩ :=
                                  symStepStmt_derefCore_aux (cm := cm) hBody hBB hStmt hMem
                                    hWf hConc hMutTy hRes hLay (fun _ => hPos)
                                    hHaz hRv hObs
                                exact ⟨memNext, ls', hMN, hWf', hConc', rfl, rfl,
                                  rfl, hEvStep⟩
                      | false =>
                        have hLayOpt : (layoutOfTyV2 dstPtTy).isSome = true := by
                          dsimp only [symResolveDerefPlaceV2] at hRes
                          rw [binTreeGet?_ofList, hTy, hSl] at hRes
                          dsimp only at hRes
                          rw [hBase] at hRes
                          dsimp only at hRes
                          cases rest with
                          | nil =>
                            cases hC : (!isUnsizedTy ptB && (layoutOfTyV2 ptB).isSome) with
                            | false => rw [hC] at hRes; cases hRes
                            | true =>
                              rw [hC, ite_bool_true rfl] at hRes; cases hRes
                              exact symBoolAndRight hC
                          | cons ep tl =>
                            cases tl with
                            | cons _ _ => cases hRes
                            | nil =>
                              cases hAsSl : asSliceTy? ptB with
                              | none => rw [hAsSl] at hRes; cases hRes
                              | some sEl =>
                                rw [hAsSl] at hRes; dsimp only at hRes
                                cases hBad : (isUnsizedTy sEl || isRefTy sEl ||
                                    (layoutOfTyV2 sEl).isNone) with
                                | true => rw [hBad, ite_bool_true rfl] at hRes; cases hRes
                                | false =>
                                  rw [hBad, ite_bool_false rfl] at hRes
                                  cases ep with
                                  | constantIndex _ _ _ => cases hRes
                                  | index idxL =>
                                    dsimp only at hRes
                                    cases hGT : binTreeGet? (binTreeOfList body.locals) idxL with
                                    | none => rw [hGT] at hRes; cases hRes
                                    | some ity =>
                                      rw [hGT] at hRes
                                      cases ity with
                                      | int iw is =>
                                        cases iw with
                                        | isize =>
                                          cases is with
                                          | true => cases hRes
                                          | false =>
                                            cases hGS : binTreeGet? f.locals idxL with
                                            | none => rw [hGS] at hRes; cases hRes
                                            | some isl =>
                                              rw [hGS] at hRes
                                              cases isl <;> cases hRes
                                        | i8 | i16 | i32 | i64 | i128 => cases hRes
                                      | bool | unit | never | char | str | ordering
                                      | enum _ | tuple _ | ref _ _ | rawPtr _ _
                                      | slice _ | array _ _ | vec _ | box _
                                      | rangeTo _ | rangeFrom _ | range _
                                      | option _ | struct_ _ _ | recAdt _ _
                                      | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ => cases hRes
                                  | deref | field _ _ | subslice _ _ _ | downcast _ | unsupported => cases hRes
                        cases hLay : layoutOfTyV2 dstPtTy with
                        | none => rw [hLay] at hLayOpt; cases hLayOpt
                        | some lay =>
                          cases hHaz : symDerefAssignHazardObs
                              (binTreeOfList body.locals) f.locals f.mem
                              ptrSv dstPtTy rv with
                          | none => rw [hHaz] at hStep; cases hStep
                          | some hazObs =>
                            rw [hHaz] at hStep
                            cases hRv : symEvalRvalueWithTreesV2
                                (binTreeOfList body.locals) f.locals f.mem
                                dstPtTy rv with
                            | none => rw [hRv] at hStep; cases hStep
                            | some rr =>
                              let (sv, locals1, rvObs) := rr
                              rw [hRv] at hStep; cases hStep
                              let ⟨memNext, ls', hMN, hWf', hConc', hEvStep⟩ :=
                                symStepStmt_derefCore_aux (cm := cm) hBody hBB hStmt hMem
                                  hWf hConc hMutTy hRes hLay (fun h => by cases h)
                                  hHaz hRv hObs
                              exact ⟨memNext, ls', hMN, hWf', hConc', rfl, rfl,
                                rfl, hEvStep⟩
        | field _ _ | constantIndex _ _ _ | subslice _ _ _ | downcast _
        | index _ | unsupported =>
          cases hStep
  | placeMention _ | intrinsicAssume _ | intrinsicCopyNonoverlapping _ _ _ _
  | setDiscriminant _ _ | unsupported => cases hStep

end Anneal.MirSymExec.V2

end
