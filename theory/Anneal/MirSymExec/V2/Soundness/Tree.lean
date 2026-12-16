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
public import Anneal.MirWp.V2ReturnMem
public import Anneal.MirWp.V2StepShield
public import Anneal.LoopInvV2
public import Anneal.SccSharding.BinChunkTree
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec
public import Anneal.MirSymExec.V2.SoundnessHelpers
public import Anneal.MirSymExec.V2.SoundnessStmt
public import Anneal.MirSymExec.V2.Soundness.TermSteps
public import Anneal.MirSymExec.V2.Soundness.CoreCalls

public section

/-!
# Recursive Symbolic Tree Soundness (`Anneal.MirSymExec.V2.Soundness.Tree`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) core recursive `wpUntilOkV2` and `RunsV2` soundness proofs
for `symExecTreeV2WithTrees`, `symExecTreeV2`, and `symExecFromCutStepV2`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.SccSharding

/-- One `.coreCall` step for `.int{To,From}{Le,Be,Ne}Bytes`, `.sliceLen`,
`.ptrAdd`, or `.memSizeOf` on a single-frame state. -/
private theorem evalStepV2_coreCall_pure_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 l2 : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {op : CoreCallOp}
    {args : List Operand} {dstLid : LocalId} {target : BasicBlockId}
    {unwind : UnwindAction} {dstTy : MirTy} {typedArgs : List (MirTy × Val)}
    {oldSlot : LocalSlot} {resVal : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args ⟨dstLid, []⟩ (some target) unwind)
    (hOpKind : isSymSupportedCoreCallV2 op = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dstLid = some dstTy)
    (hArgs : evalArgOperandsV2 body.locals l m args = .ok (typedArgs, l1, m))
    (hDstSlot : Trusted.MirSemantics.getElem? l1 dstLid = some oldSlot)
    (hKind : (∃ optV, oldSlot = .immediate optV) ∨
      (∃ fs, oldSlot = .partialTuple fs))
    (hExec : execCoreCallOp m op typedArgs dstTy = .ok resVal)
    (hCheck : checkValV2 resVal dstTy = true)
    (hSet : Trusted.MirSemantics.setElem? l1 dstLid (.immediate (some resVal)) =
      some l2) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l2) cm m) := by
  have hAdm : coreCallOperandsAdmittedV2 l op args ⟨dstLid, []⟩ = true := by
    cases op <;> first | rfl | exact Bool.noConfusion hOpKind
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false (by rw [hAdm]; rfl)]
  rw [hDstTy]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hDstSlot]
  have hOut : execCoreCallOpWithMemOutcome m op typedArgs dstTy = .ok resVal m := by
    cases op <;> first
      | exact Bool.noConfusion hOpKind
      | (dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
           execAllocCoreCallInfallible, execCoreCallWithMemOutcome]; rw [hExec])
  have hWrite := writePlaceV2_immOrPartial_ok (bodyLocals := body.locals)
    (mem := m) hCheck hDstSlot hKind hSet
  have hStep : ∀ (out : CoreCallOutcome),
      out = .ok resVal m →
      (match out with
       | .fault k => StepResult.fault k
       | .panicked =>
         evalSingleFrameUnwindPanicV2 body { frameV2 defId b i l with locals := l1 }
           m cm p.panicStrategy unwind p.hasLocalPanicHandler
       | .ok resVal mem2 =>
         match writePlaceV2 body.locals l1 mem2 ⟨dstLid, []⟩ dstTy resVal with
         | .error k => .fault k
         | .ok (locals2, mem3) =>
           jumpToBlock { frameV2 defId b i l with locals := locals2 } mem3 cm
             target) =
      .step (stateV2 (frameV2 defId target 0 l2) cm m) := by
    intro out hEqOut
    rw [hEqOut]
    dsimp only
    rw [hWrite]
    rfl
  cases hKind with
  | inl hI =>
    let ⟨_, hEq⟩ := hI; subst hEq
    dsimp only
    apply hStep
    cases op <;> first | exact Bool.noConfusion hOpKind | exact hOut
  | inr hP =>
    let ⟨_, hEq⟩ := hP; subst hEq
    dsimp only
    apply hStep
    cases op <;> first | exact Bool.noConfusion hOpKind | exact hOut

private theorem symExecSwitchBranchesV2_select {p : Program} {q : Query}
    {base : MemoryState}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {execRec : SymFrameV2 → List SymObligationV2 → Except SymErrV2 SymTreeV2}
    {f : SymFrameV2} {slots1 : BinTree SymSlotV2} {otherwise : BasicBlockId}
    {w : IntWidth} {discrBits : BitVec 128} :
    ∀ {branches : List (BitVec 128 × BasicBlockId)}
      {bTree : SymSwitchBranchesV2},
      switchCaseBitsValid w branches = true →
      symExecSwitchBranchesV2 execRec f slots1 otherwise branches = .ok bTree →
      symSwitchBranchesHoldV2From p q base post onCutBlock onCutCall bTree w discrBits →
      ∃ tgt subTree,
        evalSwitchBranches w discrBits otherwise branches = .ok tgt ∧
        execRec ⟨f.defId, tgt, 0, slots1, f.mem⟩ [] = .ok subTree ∧
        SymTreeHoldsV2From p q base post onCutBlock onCutCall subTree
  | [], bTree, _, hExec, hHolds => by
    dsimp only [symExecSwitchBranchesV2] at hExec
    cases hO : execRec ⟨f.defId, otherwise, 0, slots1, f.mem⟩ [] with
    | error _ => rw [hO] at hExec; cases hExec
    | ok tOther =>
      rw [hO] at hExec; cases hExec
      exact ⟨otherwise, tOther, rfl, hO, hHolds⟩
  | (caseBits, tgt) :: rest, bTree, hCB, hExec, hHolds => by
    dsimp only [switchCaseBitsValid] at hCB
    have hCase := symBoolAndLeft hCB
    have hRestCB := symBoolAndRight hCB
    dsimp only [symExecSwitchBranchesV2] at hExec
    cases hT : execRec ⟨f.defId, tgt, 0, slots1, f.mem⟩ [] with
    | error _ => rw [hT] at hExec; cases hExec
    | ok tr =>
      rw [hT] at hExec
      cases hR : symExecSwitchBranchesV2 execRec f slots1 otherwise rest with
      | error _ => rw [hR] at hExec; cases hExec
      | ok trRest =>
        rw [hR] at hExec; cases hExec
        have hNotNeq : (truncateBits w caseBits != caseBits) = false := by
          unfold bne; rw [hCase]; rfl
        dsimp only [evalSwitchBranches]
        rw [ite_bool_false hNotNeq]
        change (if truncateBits w discrBits == truncateBits w caseBits then
            SymTreeHoldsV2From p q base post onCutBlock onCutCall tr
          else
            symSwitchBranchesHoldV2From p q base post onCutBlock onCutCall trRest w
              discrBits) at hHolds
        cases hHit : (truncateBits w discrBits == truncateBits w caseBits) with
        | true =>
          rw [ite_bool_true hHit] at hHolds
          exact ⟨tgt, tr, rfl, hT, hHolds⟩
        | false =>
          rw [ite_bool_false hHit] at hHolds
          rw [ite_bool_false rfl]
          exact symExecSwitchBranchesV2_select hRestCB hR hHolds

private theorem symExecTreeV2WithTrees_extractObs {p : Program} {body : Body}
    {q : Query} {base : MemoryState} {cuts : SymCutConfigV2} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop} :
    ∀ {bypass : Bool} {fl : Nat} {fx : SymFrameV2}
      {ox : List SymObligationV2} {tx : SymTreeV2},
      symExecTreeV2WithTrees body (binTreeOfList body.locals)
          (binTreeOfList body.basicBlocks) cuts bypass fl fx ox = .ok tx →
      SymTreeHoldsV2From p q base post onCutBlock onCutCall tx →
      symObligationsHoldV2From q.args base ox
  | _, 0, _, _, _, h, _ => by cases h
  | bypass, fl' + 1, fx, ox, tx, hEx, hHo => by
    dsimp only [symExecTreeV2WithTrees] at hEx
    cases hC : (!bypass && isCutSiteV2 cuts fx.blockIdx fx.stmtIdx) with
    | true => rw [hC, ite_bool_true rfl] at hEx; cases hEx; exact hHo.1
    | false =>
      rw [hC, ite_bool_false rfl] at hEx
      cases hB0 : binTreeGet? (binTreeOfList body.basicBlocks) fx.blockIdx with
      | none => rw [hB0] at hEx; cases hEx
      | some bb0 =>
        rw [hB0] at hEx; dsimp only at hEx
        cases hS0 : symGetElem? bb0.statements fx.stmtIdx with
        | some st0 =>
          rw [hS0] at hEx; dsimp only at hEx
          cases hSt0 : symStepStmtWithTreesV2 (binTreeOfList body.locals) fx st0 with
          | error _ => rw [hSt0] at hEx; cases hEx
          | ok r0 =>
            rw [hSt0] at hEx; dsimp only at hEx
            exact (symObligationsHoldV2_appendObs.mp
              (symExecTreeV2WithTrees_extractObs hEx hHo)).1
        | none =>
          rw [hS0] at hEx; dsimp only at hEx
          cases hLen0 : Nat.beq fx.stmtIdx bb0.statements.length with
          | false => rw [hLen0, Bool.not_false, ite_bool_true rfl] at hEx; cases hEx
          | true =>
            rw [hLen0, Bool.not_true, ite_bool_false rfl] at hEx
            dsimp only [symStepTermWithTreesV2] at hEx
            cases hT0 : bb0.terminator with
            | goto tgt0 =>
              rw [hT0] at hEx; exact symExecTreeV2WithTrees_extractObs hEx hHo
            | return_ =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hCl0 : bb0.cleanup with
              | true => rw [hCl0, ite_bool_true rfl] at hEx; cases hEx
              | false =>
                rw [hCl0, ite_bool_false rfl] at hEx
                cases hR0 : binTreeGet? (binTreeOfList body.locals) 0 with
                | none => rw [hR0] at hEx; cases hEx
                | some retTy0 =>
                  rw [hR0] at hEx; dsimp only at hEx
                  cases hTr0 : refsTrackedByValidV2 retTy0 with
                  | false =>
                    rw [hTr0, Bool.not_false, Bool.true_or, ite_bool_true rfl] at hEx
                    cases hEx
                  | true =>
                    cases hND0 : tyHasDynV2 retTy0 with
                    | true =>
                      rw [hTr0, hND0, Bool.or_true, ite_bool_true rfl] at hEx
                      cases hEx
                    | false =>
                      rw [hTr0, hND0, Bool.not_true, Bool.false_or,
                        ite_bool_false rfl] at hEx
                      cases hL0 : binTreeGet? fx.locals 0 with
                      | none => rw [hL0] at hEx; cases hEx
                      | some sl0 =>
                        rw [hL0] at hEx
                        cases sl0 with
                        | val _ => cases hEx; exact hHo.1
                        | dead | uninit _ | partialTuple _ => cases hEx
            | switchInt discr0 tgts0 =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hOp0 : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  fx.locals fx.mem discr0 with
              | none => rw [hOp0] at hEx; cases hEx
              | some ro =>
                let (ty0, discrSv0, s10, opObs0) := ro
                rw [hOp0] at hEx; dsimp only at hEx
                cases hBool0 : isBoolTy ty0 with
                | true =>
                  rw [hBool0, ite_bool_true rfl] at hEx
                  cases hBF : evalBoolSwitchBranches false tgts0.otherwise
                      tgts0.branches with
                  | error _ => rw [hBF] at hEx; cases hEx
                  | ok tF0 =>
                    rw [hBF] at hEx
                    cases hBT : evalBoolSwitchBranches true tgts0.otherwise
                        tgts0.branches with
                    | error _ => rw [hBT] at hEx; cases hEx
                    | ok tT0 =>
                      rw [hBT] at hEx; dsimp only at hEx
                      cases hEF : symExecTreeV2WithTrees body
                          (binTreeOfList body.locals)
                          (binTreeOfList body.basicBlocks) cuts false fl' _ [] with
                      | error _ => rw [hEF] at hEx; cases hEx
                      | ok trF =>
                        rw [hEF] at hEx
                        cases hET : symExecTreeV2WithTrees body
                            (binTreeOfList body.locals)
                            (binTreeOfList body.basicBlocks) cuts false fl' _ [] with
                        | error _ => rw [hET] at hEx; cases hEx
                        | ok trT =>
                          rw [hET] at hEx; cases hEx
                          exact (symObligationsHoldV2_appendObs.mp hHo.1).1
                | false =>
                  rw [hBool0, ite_bool_false rfl] at hEx
                  cases hInt0 : asIntTy? ty0 with
                  | none => rw [hInt0] at hEx; cases hEx
                  | some wi0 =>
                    rw [hInt0] at hEx; dsimp only at hEx
                    cases hValid0 : switchCaseBitsValid wi0.1 tgts0.branches with
                    | false =>
                      rw [hValid0, Bool.not_false, ite_bool_true rfl] at hEx
                      cases hEx
                    | true =>
                      rw [hValid0, Bool.not_true, ite_bool_false rfl] at hEx
                      cases hBr0 : symExecSwitchBranchesV2 _ fx s10
                          tgts0.otherwise tgts0.branches with
                      | error _ => rw [hBr0] at hEx; cases hEx
                      | ok brTree0 =>
                        rw [hBr0] at hEx; cases hEx
                        exact (symObligationsHoldV2_appendObs.mp hHo.1).1
            | assert cond0 exp0 _ tgt0 _ =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hOp0 : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  fx.locals fx.mem cond0 with
              | none => rw [hOp0] at hEx; cases hEx
              | some ro =>
                let (ty0, _, s10, _) := ro
                rw [hOp0] at hEx; dsimp only at hEx
                cases hBool0 : isBoolTy ty0 with
                | false => rw [hBool0, ite_bool_false rfl] at hEx; cases hEx
                | true =>
                  rw [hBool0, ite_bool_true rfl] at hEx
                  cases hEN : symExecTreeV2WithTrees body
                      (binTreeOfList body.locals)
                      (binTreeOfList body.basicBlocks) cuts false fl'
                      ⟨fx.defId, tgt0, 0, s10, fx.mem⟩ [] with
                  | error _ => rw [hEN] at hEx; cases hEx
                  | ok trN =>
                    rw [hEN] at hEx; cases hEx
                    exact (symObligationsHoldV2_appendObs.mp hHo.1).1
            | call cal0 args0 dst0 optT0 _ =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some _ =>
                    dsimp only at hEx
                    cases hCC : natElem cal0 cuts.cutCalls with
                    | false => rw [hCC, ite_bool_false rfl] at hEx; cases hEx
                    | true =>
                      rw [hCC, ite_bool_true rfl] at hEx
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) fx.mem fx.locals args0 with
                      | none => rw [hAs] at hEx; cases hEx
                      | some _ =>
                        rw [hAs] at hEx; cases hEx
                        exact (symObligationsHoldV2_appendObs.mp hHo.1).1
            | coreCall op0 args0 dst0 optT0 uw0 =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some tgt0 =>
                    dsimp only at hEx
                    cases hDT : binTreeGet? (binTreeOfList body.locals) dl0 with
                    | none => rw [hDT] at hEx; cases hEx
                    | some dstTy0 =>
                      rw [hDT] at hEx
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) fx.mem fx.locals args0 with
                      | none => rw [hAs] at hEx; cases hEx
                      | some ra =>
                        let (typedArgs0, slots10, argsObs0) := ra
                        rw [hAs] at hEx; dsimp only at hEx
                        cases hDS : binTreeGet? slots10 dl0 with
                        | none => rw [hDS] at hEx; cases hEx
                        | some dsl0 =>
                          rw [hDS] at hEx; dsimp only at hEx
                          cases hImm0 : isImmediateSlot dsl0 with
                          | false =>
                            rw [hImm0, Bool.not_false, ite_bool_true rfl] at hEx
                            cases hEx
                          | true =>
                            rw [hImm0, Bool.not_true, ite_bool_false rfl] at hEx
                            cases hCore0 : symEvalCoreCallV2 fx.mem op0 typedArgs0
                                dstTy0 with
                            | none => rw [hCore0] at hEx; cases hEx
                            | some rc0 =>
                              let (resSv0, callObs0) := rc0
                              rw [hCore0] at hEx; dsimp only at hEx
                              cases hSet0 : binTreeSet? slots10 dl0
                                  (.val resSv0) with
                              | none => rw [hSet0] at hEx; cases hEx
                              | some slots20 =>
                                rw [hSet0] at hEx; dsimp only at hEx
                                exact (symObligationsHoldV2_appendObs.mp
                                  (symExecTreeV2WithTrees_extractObs hEx hHo)).1
            | sysrootCall op0 args0 dst0 optT0 uw0 =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some tgt0 =>
                    dsimp only at hEx
                    cases hAdm0 : callTargetAdmitted body bb0 (sysrootNumBody op0)
                        args0 ⟨dl0, []⟩ (some tgt0) uw0 with
                    | false =>
                      rw [hAdm0, Bool.not_false, ite_bool_true rfl] at hEx
                      cases hEx
                    | true =>
                      rw [hAdm0, Bool.not_true, ite_bool_false rfl] at hEx
                      cases hDT : binTreeGet? (binTreeOfList body.locals) dl0 with
                      | none => rw [hDT] at hEx; cases hEx
                      | some dstTy0 =>
                        rw [hDT] at hEx; dsimp only at hEx
                        cases hEq0 : symMirTyEq dstTy0
                            (.int op0.width op0.signed) with
                        | false =>
                          rw [hEq0, Bool.not_false, ite_bool_true rfl] at hEx
                          cases hEx
                        | true =>
                          rw [hEq0, Bool.not_true, ite_bool_false rfl] at hEx
                          cases hAs : symEvalOperandsWithTreesV2
                              (binTreeOfList body.locals) fx.mem fx.locals args0 with
                          | none => rw [hAs] at hEx; cases hEx
                          | some ra =>
                            let (typedArgs0, slots10, argsObs0) := ra
                            rw [hAs] at hEx
                            cases typedArgs0 with
                            | nil => cases hEx
                            | cons p1 r1 =>
                              cases r1 with
                              | nil => cases hEx
                              | cons p2 r2 =>
                                cases r2 with
                                | cons _ _ => cases hEx
                                | nil =>
                                  dsimp only at hEx
                                  cases hArgEq : (!symMirTyEq p1.1
                                      (.int op0.width op0.signed) ||
                                      !symMirTyEq p2.1
                                      (.int op0.width op0.signed)) with
                                  | true =>
                                    rw [hArgEq, ite_bool_true rfl] at hEx
                                    cases hEx
                                  | false =>
                                    rw [hArgEq, ite_bool_false rfl] at hEx
                                    cases hDS : binTreeGet? slots10 dl0 with
                                    | none => rw [hDS] at hEx; cases hEx
                                    | some dsl0 =>
                                      rw [hDS] at hEx; dsimp only at hEx
                                      cases hImm0 : isImmediateSlot dsl0 with
                                      | false =>
                                        rw [hImm0, Bool.not_false, ite_bool_true rfl]
                                          at hEx
                                        cases hEx
                                      | true =>
                                        rw [hImm0, Bool.not_true, ite_bool_false rfl]
                                          at hEx
                                        cases hSet0 : binTreeSet? slots10 dl0 _ with
                                        | none => rw [hSet0] at hEx; cases hEx
                                        | some _ =>
                                          rw [hSet0] at hEx; dsimp only at hEx
                                          exact (symObligationsHoldV2_appendObs.mp
                                            (symExecTreeV2WithTrees_extractObs
                                              hEx hHo)).1
            | unreachable => rw [hT0] at hEx; cases hEx
            | unwindResume => rw [hT0] at hEx; cases hEx
            | callNe _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | callVia _ _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | vtableCall _ _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | callIndirect _ _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | drop _ _ _ | osSync _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | unsupported => rw [hT0] at hEx; cases hEx

private theorem symExecTreeV2WithTrees_ret_noDyn {body : Body}
    {cuts : SymCutConfigV2} :
    ∀ {bypass : Bool} {fl : Nat} {fx : SymFrameV2}
      {ox : List SymObligationV2} {retTy : MirTy} {retSv : SymValV2}
      {obs : List SymObligationV2} {mem : SymMemV2},
      symExecTreeV2WithTrees body (binTreeOfList body.locals)
          (binTreeOfList body.basicBlocks) cuts bypass fl fx ox =
        .ok (.ret retTy retSv obs mem) →
      tyHasDynV2 retTy = false
  | _, 0, _, _, _, _, _, _, h => by cases h
  | bypass, fl' + 1, fx, ox, retTy, retSv, obs, mem, hEx => by
    dsimp only [symExecTreeV2WithTrees] at hEx
    cases hC : (!bypass && isCutSiteV2 cuts fx.blockIdx fx.stmtIdx) with
    | true => rw [hC, ite_bool_true rfl] at hEx; cases hEx
    | false =>
      rw [hC, ite_bool_false rfl] at hEx
      cases hB0 : binTreeGet? (binTreeOfList body.basicBlocks) fx.blockIdx with
      | none => rw [hB0] at hEx; cases hEx
      | some bb0 =>
        rw [hB0] at hEx; dsimp only at hEx
        cases hS0 : symGetElem? bb0.statements fx.stmtIdx with
        | some st0 =>
          rw [hS0] at hEx; dsimp only at hEx
          cases hSt0 : symStepStmtWithTreesV2 (binTreeOfList body.locals) fx st0 with
          | error _ => rw [hSt0] at hEx; cases hEx
          | ok r0 =>
            rw [hSt0] at hEx; dsimp only at hEx
            exact symExecTreeV2WithTrees_ret_noDyn hEx
        | none =>
          rw [hS0] at hEx; dsimp only at hEx
          cases hLen0 : Nat.beq fx.stmtIdx bb0.statements.length with
          | false => rw [hLen0, Bool.not_false, ite_bool_true rfl] at hEx; cases hEx
          | true =>
            rw [hLen0, Bool.not_true, ite_bool_false rfl] at hEx
            dsimp only [symStepTermWithTreesV2] at hEx
            cases hT0 : bb0.terminator with
            | goto tgt0 =>
              rw [hT0] at hEx; exact symExecTreeV2WithTrees_ret_noDyn hEx
            | return_ =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hCl0 : bb0.cleanup with
              | true => rw [hCl0, ite_bool_true rfl] at hEx; cases hEx
              | false =>
                rw [hCl0, ite_bool_false rfl] at hEx
                cases hR0 : binTreeGet? (binTreeOfList body.locals) 0 with
                | none => rw [hR0] at hEx; cases hEx
                | some retTy0 =>
                  rw [hR0] at hEx; dsimp only at hEx
                  cases hTr0 : refsTrackedByValidV2 retTy0 with
                  | false =>
                    rw [hTr0, Bool.not_false, Bool.true_or, ite_bool_true rfl] at hEx
                    cases hEx
                  | true =>
                    cases hND0 : tyHasDynV2 retTy0 with
                    | true =>
                      rw [hTr0, hND0, Bool.or_true, ite_bool_true rfl] at hEx
                      cases hEx
                    | false =>
                      rw [hTr0, hND0, Bool.not_true, Bool.false_or,
                        ite_bool_false rfl] at hEx
                      cases hL0 : binTreeGet? fx.locals 0 with
                      | none => rw [hL0] at hEx; cases hEx
                      | some sl0 =>
                        rw [hL0] at hEx
                        cases sl0 with
                        | val _ => cases hEx; exact hND0
                        | dead => cases hEx
                        | uninit _ => cases hEx
                        | partialTuple _ => cases hEx
            | switchInt discr0 tgts0 =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hOp0 : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  fx.locals fx.mem discr0 with
              | none => rw [hOp0] at hEx; cases hEx
              | some ro =>
                let (ty0, _, s10, _) := ro
                rw [hOp0] at hEx; dsimp only at hEx
                cases hBool0 : isBoolTy ty0 with
                | true =>
                  rw [hBool0, ite_bool_true rfl] at hEx
                  cases hBF : evalBoolSwitchBranches false tgts0.otherwise
                      tgts0.branches with
                  | error _ => rw [hBF] at hEx; cases hEx
                  | ok tF0 =>
                    rw [hBF] at hEx
                    cases hBT : evalBoolSwitchBranches true tgts0.otherwise
                        tgts0.branches with
                    | error _ => rw [hBT] at hEx; cases hEx
                    | ok tT0 =>
                      rw [hBT] at hEx; dsimp only at hEx
                      cases hEF : symExecTreeV2WithTrees body
                          (binTreeOfList body.locals)
                          (binTreeOfList body.basicBlocks) cuts false fl' _ [] with
                      | error _ => rw [hEF] at hEx; cases hEx
                      | ok trF =>
                        rw [hEF] at hEx
                        cases hET : symExecTreeV2WithTrees body
                            (binTreeOfList body.locals)
                            (binTreeOfList body.basicBlocks) cuts false fl' _ [] with
                        | error _ => rw [hET] at hEx; cases hEx
                        | ok trT => rw [hET] at hEx; cases hEx
                | false =>
                  rw [hBool0, ite_bool_false rfl] at hEx
                  cases hInt0 : asIntTy? ty0 with
                  | none => rw [hInt0] at hEx; cases hEx
                  | some wi0 =>
                    rw [hInt0] at hEx; dsimp only at hEx
                    cases hValid0 : switchCaseBitsValid wi0.1 tgts0.branches with
                    | false =>
                      rw [hValid0, Bool.not_false, ite_bool_true rfl] at hEx
                      cases hEx
                    | true =>
                      rw [hValid0, Bool.not_true, ite_bool_false rfl] at hEx
                      cases hBr0 : symExecSwitchBranchesV2 _ fx s10
                          tgts0.otherwise tgts0.branches with
                      | error _ => rw [hBr0] at hEx; cases hEx
                      | ok brTree0 => rw [hBr0] at hEx; cases hEx
            | assert cond0 _ _ tgt0 _ =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hOp0 : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  fx.locals fx.mem cond0 with
              | none => rw [hOp0] at hEx; cases hEx
              | some ro =>
                let (ty0, _, s10, _) := ro
                rw [hOp0] at hEx; dsimp only at hEx
                cases hBool0 : isBoolTy ty0 with
                | false => rw [hBool0, ite_bool_false rfl] at hEx; cases hEx
                | true =>
                  rw [hBool0, ite_bool_true rfl] at hEx
                  cases hEN : symExecTreeV2WithTrees body
                      (binTreeOfList body.locals)
                      (binTreeOfList body.basicBlocks) cuts false fl'
                      ⟨fx.defId, tgt0, 0, s10, fx.mem⟩ [] with
                  | error _ => rw [hEN] at hEx; cases hEx
                  | ok trN => rw [hEN] at hEx; cases hEx
            | call cal0 args0 dst0 optT0 _ =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some _ =>
                    dsimp only at hEx
                    cases hCC : natElem cal0 cuts.cutCalls with
                    | false => rw [hCC, ite_bool_false rfl] at hEx; cases hEx
                    | true =>
                      rw [hCC, ite_bool_true rfl] at hEx
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) fx.mem fx.locals args0 with
                      | none => rw [hAs] at hEx; cases hEx
                      | some _ => rw [hAs] at hEx; cases hEx
            | coreCall op0 args0 dst0 optT0 uw0 =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some tgt0 =>
                    dsimp only at hEx
                    cases hDT : binTreeGet? (binTreeOfList body.locals) dl0 with
                    | none => rw [hDT] at hEx; cases hEx
                    | some dstTy0 =>
                      rw [hDT] at hEx
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) fx.mem fx.locals args0 with
                      | none => rw [hAs] at hEx; cases hEx
                      | some ra =>
                        let (typedArgs0, slots10, _) := ra
                        rw [hAs] at hEx; dsimp only at hEx
                        cases hDS : binTreeGet? slots10 dl0 with
                        | none => rw [hDS] at hEx; cases hEx
                        | some dsl0 =>
                          rw [hDS] at hEx; dsimp only at hEx
                          cases hImm0 : isImmediateSlot dsl0 with
                          | false =>
                            rw [hImm0, Bool.not_false, ite_bool_true rfl] at hEx
                            cases hEx
                          | true =>
                            rw [hImm0, Bool.not_true, ite_bool_false rfl] at hEx
                            cases hCore0 : symEvalCoreCallV2 fx.mem op0 typedArgs0
                                dstTy0 with
                            | none => rw [hCore0] at hEx; cases hEx
                            | some rc0 =>
                              let (resSv0, _) := rc0
                              rw [hCore0] at hEx; dsimp only at hEx
                              cases hSet0 : binTreeSet? slots10 dl0
                                  (.val resSv0) with
                              | none => rw [hSet0] at hEx; cases hEx
                              | some slots20 =>
                                rw [hSet0] at hEx; dsimp only at hEx
                                exact symExecTreeV2WithTrees_ret_noDyn hEx
            | sysrootCall op0 args0 dst0 optT0 uw0 =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some tgt0 =>
                    dsimp only at hEx
                    cases hAdm0 : callTargetAdmitted body bb0 (sysrootNumBody op0)
                        args0 ⟨dl0, []⟩ (some tgt0) uw0 with
                    | false =>
                      rw [hAdm0, Bool.not_false, ite_bool_true rfl] at hEx
                      cases hEx
                    | true =>
                      rw [hAdm0, Bool.not_true, ite_bool_false rfl] at hEx
                      cases hDT : binTreeGet? (binTreeOfList body.locals) dl0 with
                      | none => rw [hDT] at hEx; cases hEx
                      | some dstTy0 =>
                        rw [hDT] at hEx; dsimp only at hEx
                        cases hEq0 : symMirTyEq dstTy0
                            (.int op0.width op0.signed) with
                        | false =>
                          rw [hEq0, Bool.not_false, ite_bool_true rfl] at hEx
                          cases hEx
                        | true =>
                          rw [hEq0, Bool.not_true, ite_bool_false rfl] at hEx
                          cases hAs : symEvalOperandsWithTreesV2
                              (binTreeOfList body.locals) fx.mem fx.locals args0 with
                          | none => rw [hAs] at hEx; cases hEx
                          | some ra =>
                            let (typedArgs0, slots10, _) := ra
                            rw [hAs] at hEx
                            cases typedArgs0 with
                            | nil => cases hEx
                            | cons p1 r1 =>
                              cases r1 with
                              | nil => cases hEx
                              | cons p2 r2 =>
                                cases r2 with
                                | cons _ _ => cases hEx
                                | nil =>
                                  dsimp only at hEx
                                  cases hArgEq : (!symMirTyEq p1.1
                                      (.int op0.width op0.signed) ||
                                      !symMirTyEq p2.1
                                      (.int op0.width op0.signed)) with
                                  | true =>
                                    rw [hArgEq, ite_bool_true rfl] at hEx
                                    cases hEx
                                  | false =>
                                    rw [hArgEq, ite_bool_false rfl] at hEx
                                    cases hDS : binTreeGet? slots10 dl0 with
                                    | none => rw [hDS] at hEx; cases hEx
                                    | some dsl0 =>
                                      rw [hDS] at hEx; dsimp only at hEx
                                      cases hImm0 : isImmediateSlot dsl0 with
                                      | false =>
                                        rw [hImm0, Bool.not_false, ite_bool_true rfl]
                                          at hEx
                                        cases hEx
                                      | true =>
                                        rw [hImm0, Bool.not_true, ite_bool_false rfl]
                                          at hEx
                                        cases hSet0 : binTreeSet? slots10 dl0 _ with
                                        | none => rw [hSet0] at hEx; cases hEx
                                        | some _ =>
                                          rw [hSet0] at hEx; dsimp only at hEx
                                          exact symExecTreeV2WithTrees_ret_noDyn hEx
            | unreachable => rw [hT0] at hEx; cases hEx
            | unwindResume => rw [hT0] at hEx; cases hEx
            | callNe _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | callVia _ _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | vtableCall _ _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | callIndirect _ _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | drop _ _ _ | osSync _ _ _ _ _ => rw [hT0] at hEx; cases hEx
            | unsupported => rw [hT0] at hEx; cases hEx

/-- A successful `.ret retTy ...` leaf emitted by `symExecTreeV2` witnesses
`tyHasDynV2 retTy = false`, because `symStepTermWithTreesV2` rejects `dyn`
return types before producing `.ret`. -/
theorem symExecTreeV2_ret_noDyn {body : Body} {cuts : SymCutConfigV2}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {retTy : MirTy} {retSv : SymValV2} {obs : List SymObligationV2}
    {mem : SymMemV2}
    (hExec : symExecTreeV2 body cuts fuel f accObs =
      .ok (.ret retTy retSv obs mem)) :
    tyHasDynV2 retTy = false :=
  symExecTreeV2WithTrees_ret_noDyn hExec

/-- Core fuel-parametric `wpUntilOkV2` soundness of `symExecTreeV2WithTrees`
with arbitrary checkpoint predicate `stop` and `(frame, mem)` cut handlers. -/
theorem symExecTreeV2WithTrees_wpUntilOkV2 {p : Program} {body : Body}
    {q : Query} {base : MemoryState} {cuts : SymCutConfigV2} {stop : State → Prop}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    (hCM : validCallerMemory q.callerMem = true)
    (hBaseScope : memInCallerScope q.callerMem base)
    (hCutBlock : ∀ bb fr memState, onCutBlock bb fr memState →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState))
    (hCutCall : ∀ callee argVals dst tgt fr memState,
      onCutCall callee argVals dst tgt fr memState →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState)) :
    ∀ {bypass : Bool} {fuel : Nat} {f : SymFrameV2}
      {accObs : List SymObligationV2} {memState : MemoryState}
      {ls : List LocalSlot} {tree : SymTreeV2},
      Trusted.MirSemantics.getElem? p.bodies f.defId = some body →
      f.mem.evalFrom q.args base = some memState →
      BinChunkTree.wf f.locals = true →
      concretizeLocalsV2From q.args base f.locals = some ls →
      symExecTreeV2WithTrees body (binTreeOfList body.locals)
          (binTreeOfList body.basicBlocks) cuts bypass fuel f accObs = .ok tree →
      SymTreeHoldsV2From p q base post onCutBlock onCutCall tree →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState)
  | _, 0, _, _, _, _, _, _, _, _, _, hExec, _ => by cases hExec
  | bypass, fuel + 1, f, accObs, memState, ls, tree,
      hBody, hMem, hWf, hConc, hExec, hHolds => by
    dsimp only [symExecTreeV2WithTrees] at hExec
    cases hCut : (!bypass && isCutSiteV2 cuts f.blockIdx f.stmtIdx) with
    | true =>
      rw [hCut, ite_bool_true rfl] at hExec; cases hExec
      let ⟨_, memState0, fr, hM0, hFrConc, hCB⟩ := hHolds
      rw [hMem] at hM0; cases hM0
      dsimp only [SymFrameV2.concretizeFrom] at hFrConc
      rw [hConc] at hFrConc; cases hFrConc
      exact hCutBlock f.blockIdx _ memState hCB
    | false =>
      rw [hCut, ite_bool_false rfl] at hExec
      cases hBB : binTreeGet? (binTreeOfList body.basicBlocks) f.blockIdx with
      | none => rw [hBB] at hExec; cases hExec
      | some bb =>
        rw [hBB] at hExec; dsimp only at hExec
        have hBB' : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
            some bb := by
          rw [← binTreeGet?_ofList]; exact hBB
        cases hStmt : symGetElem? bb.statements f.stmtIdx with
        | some stmt =>
          rw [hStmt] at hExec; dsimp only at hExec
          have hStmt' : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
              some stmt := by
            rw [← symGetElem?_eq]; exact hStmt
          cases hSt : symStepStmtWithTreesV2 (binTreeOfList body.locals) f stmt with
          | error _ => rw [hSt] at hExec; cases hExec
          | ok r =>
            let (f', stepObs) := r
            rw [hSt] at hExec; dsimp only at hExec
            have hStepObs := (symObligationsHoldV2_appendObs.mp
              (symExecTreeV2WithTrees_extractObs hExec hHolds)).2
            let ⟨memNext, ls', hMem', hWf', hConc', hDefEq, _, _, hEvalStep⟩ :=
              symStepStmtWithTreesV2_sound (cm := q.callerMem) (base := base)
                hBody hBB' hStmt' hMem hWf hConc hSt hStepObs
            rw [← hDefEq] at hBody
            let ⟨fTail, hTail⟩ := symExecTreeV2WithTrees_wpUntilOkV2 hCM hBaseScope hCutBlock
              hCutCall hBody hMem' hWf' hConc' hExec hHolds
            exact ⟨fTail + 1, wpUntilV2_step_eq hEvalStep hTail⟩
        | none =>
          rw [hStmt] at hExec; dsimp only at hExec
          have hStmt' : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
              none := by
            rw [← symGetElem?_eq]; exact hStmt
          cases hEnd : Nat.beq f.stmtIdx bb.statements.length with
          | false => rw [hEnd, Bool.not_false, ite_bool_true rfl] at hExec; cases hExec
          | true =>
            rw [hEnd, Bool.not_true, ite_bool_false rfl] at hExec
            dsimp only [symStepTermWithTreesV2] at hExec
            cases hTerm : bb.terminator with
            | goto target =>
              rw [hTerm] at hExec
              let ⟨fTail, hTail⟩ := symExecTreeV2WithTrees_wpUntilOkV2
                (f := { f with blockIdx := target, stmtIdx := 0 })
                hCM hBaseScope hCutBlock hCutCall hBody hMem hWf hConc hExec hHolds
              exact ⟨fTail + 1, wpUntilV2_step_eq
                (evalStepV2_goto hBody hBB' hStmt' hEnd hTerm) hTail⟩
            | return_ =>
              rw [hTerm] at hExec; dsimp only at hExec
              cases hCl : bb.cleanup with
              | true => rw [hCl, ite_bool_true rfl] at hExec; cases hExec
              | false =>
                rw [hCl, ite_bool_false rfl] at hExec
                cases hRetTy : binTreeGet? (binTreeOfList body.locals) 0 with
                | none => rw [hRetTy] at hExec; cases hExec
                | some retTy =>
                  rw [hRetTy] at hExec; dsimp only at hExec
                  cases hTr : refsTrackedByValidV2 retTy with
                  | false =>
                    rw [hTr, Bool.not_false, Bool.true_or, ite_bool_true rfl] at hExec
                    cases hExec
                  | true =>
                    cases hND : tyHasDynV2 retTy with
                    | true =>
                      rw [hTr, hND, Bool.or_true, ite_bool_true rfl] at hExec
                      cases hExec
                    | false =>
                      rw [hTr, hND, Bool.not_true, Bool.false_or,
                        ite_bool_false rfl] at hExec
                      cases hRetSl : binTreeGet? f.locals 0 with
                      | none => rw [hRetSl] at hExec; cases hExec
                      | some retSl =>
                        rw [hRetSl] at hExec
                        cases retSl with
                        | dead | uninit _ | partialTuple _ => cases hExec
                        | val retSv =>
                          cases hExec
                          let ⟨_, memEnd, retVal, hMEnd, hEvRet, hRefV, hDisjV,
                              hPostV⟩ := hHolds
                          rw [hMem] at hMEnd; cases hMEnd
                          let ⟨c0, hC0, hLs0⟩ :=
                            binTreeToListMapOpt_get? hWf hConc hRetSl
                          dsimp only [SymSlotV2.concretizeFrom] at hC0
                          rw [hEvRet] at hC0; cases hC0
                          rw [binTreeGet?_ofList] at hRetTy
                          have hScope := symMemEvalFrom_callerScope q.args q.callerMem hBaseScope hMem
                          exact ⟨1, wpUntilV2_done_eq
                            (evalStepV2_return_callerScope hScope hBody hBB' hStmt'
                              hEnd hTerm hCl hRetTy hLs0 hRefV hDisjV hTr hND)
                            hPostV⟩
            | switchInt discr targets =>
              rw [hTerm] at hExec; dsimp only at hExec
              cases hOp : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  f.locals f.mem discr with
              | none => rw [hOp] at hExec; cases hExec
              | some r =>
                let (dTy, discrSv, slots1, opObs) := r
                rw [hOp] at hExec; dsimp only at hExec
                cases hBool : isBoolTy dTy with
                | true =>
                  rw [hBool, ite_bool_true rfl] at hExec
                  have hDTyBool : dTy = .bool := by
                    cases dTy <;> first | rfl | cases hBool
                  subst hDTyBool
                  cases hBF : evalBoolSwitchBranches false targets.otherwise
                      targets.branches with
                  | error _ => rw [hBF] at hExec; cases hExec
                  | ok tgtF =>
                    rw [hBF] at hExec
                    cases hBT : evalBoolSwitchBranches true targets.otherwise
                        targets.branches with
                    | error _ => rw [hBT] at hExec; cases hExec
                    | ok tgtT =>
                      rw [hBT] at hExec; dsimp only at hExec
                      cases hEF : symExecTreeV2WithTrees body
                          (binTreeOfList body.locals)
                          (binTreeOfList body.basicBlocks) cuts false fuel
                          ⟨f.defId, tgtF, 0, slots1, f.mem⟩ [] with
                      | error _ => rw [hEF] at hExec; cases hExec
                      | ok trF =>
                        rw [hEF] at hExec
                        cases hET : symExecTreeV2WithTrees body
                            (binTreeOfList body.locals)
                            (binTreeOfList body.basicBlocks) cuts false fuel
                            ⟨f.defId, tgtT, 0, slots1, f.mem⟩ [] with
                        | error _ => rw [hET] at hExec; cases hExec
                        | ok trT =>
                          rw [hET] at hExec; cases hExec
                          let ⟨hAllObs, b, hEvB, hOnF, hOnT⟩ := hHolds
                          have hOpObs :=
                            (symObligationsHoldV2_appendObs.mp hAllObs).2
                          let ⟨ls1, hWf1, hConc1, hSlot1⟩ :=
                            symEvalOperandWithTreesV2_sound hMem hWf hConc hOp
                              hOpObs hEvB
                          have hPrim := evalPrimitiveOperandV2_of_slot hSlot1
                          cases b with
                          | false =>
                            let ⟨fTail, hTail⟩ :=
                              symExecTreeV2WithTrees_wpUntilOkV2
                                (f := ⟨f.defId, tgtF, 0, slots1, f.mem⟩)
                                hCM hBaseScope hCutBlock hCutCall hBody hMem hWf1 hConc1
                                hEF (hOnF rfl)
                            exact ⟨fTail + 1, wpUntilV2_step_eq
                              (evalStepV2_switchInt_bool hBody hBB' hStmt' hEnd
                                hTerm hPrim hBF)
                              hTail⟩
                          | true =>
                            let ⟨fTail, hTail⟩ :=
                              symExecTreeV2WithTrees_wpUntilOkV2
                                (f := ⟨f.defId, tgtT, 0, slots1, f.mem⟩)
                                hCM hBaseScope hCutBlock hCutCall hBody hMem hWf1 hConc1
                                hET (hOnT rfl)
                            exact ⟨fTail + 1, wpUntilV2_step_eq
                              (evalStepV2_switchInt_bool hBody hBB' hStmt' hEnd
                                hTerm hPrim hBT)
                              hTail⟩
                | false =>
                  rw [hBool, ite_bool_false rfl] at hExec
                  cases dTy with
                  | int w s =>
                    dsimp only [asIntTy?] at hExec
                    cases hValid : switchCaseBitsValid w targets.branches with
                    | false =>
                      rw [hValid, Bool.not_false, ite_bool_true rfl] at hExec
                      cases hExec
                    | true =>
                      rw [hValid, Bool.not_true, ite_bool_false rfl] at hExec
                      cases hBr : symExecSwitchBranchesV2
                          (symExecTreeV2WithTrees body
                            (binTreeOfList body.locals)
                            (binTreeOfList body.basicBlocks) cuts false fuel)
                          f slots1 targets.otherwise targets.branches with
                      | error _ => rw [hBr] at hExec; cases hExec
                      | ok brTree =>
                        rw [hBr] at hExec; cases hExec
                        let ⟨hAllObs, sv, hEvSv, hSvW, hSvS, hSvWf, hBrH⟩ :=
                          hHolds
                        have hOpObs :=
                          (symObligationsHoldV2_appendObs.mp hAllObs).2
                        let ⟨ls1, hWf1, hConc1, hSlot1⟩ :=
                          symEvalOperandWithTreesV2_sound hMem hWf hConc hOp
                            hOpObs hEvSv
                        have hPrim := evalPrimitiveOperandV2_of_slot_ty rfl hSlot1
                        have hBrH' : symSwitchBranchesHoldV2From p q base post onCutBlock
                            onCutCall brTree w sv.bits := hBrH
                        let ⟨tgt, subTree, hEvalBr, hExecSub, hSubH⟩ :=
                          symExecSwitchBranchesV2_select hValid hBr hBrH'
                        have hEvalBrSv :
                            evalSwitchBranches sv.width sv.bits targets.otherwise
                              targets.branches = .ok tgt := by
                          rw [hSvW]; exact hEvalBr
                        let ⟨fTail, hTail⟩ := symExecTreeV2WithTrees_wpUntilOkV2
                          (f := ⟨f.defId, tgt, 0, slots1, f.mem⟩)
                          hCM hBaseScope hCutBlock hCutCall hBody hMem hWf1 hConc1
                          hExecSub hSubH
                        exact ⟨fTail + 1, wpUntilV2_step_eq
                          (evalStepV2_switchInt_scalar hBody hBB' hStmt' hEnd
                            hTerm hPrim hEvalBrSv)
                          hTail⟩
                  | bool | unit | never | char | ordering | enum _ | tuple _
                  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _
                  | box _ | rangeTo _ | rangeFrom _ | range _ | option _
                  | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _
                  | unsupported => cases hExec
            | assert cond expected msg target unwind =>
              rw [hTerm] at hExec; dsimp only at hExec
              cases hOp : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  f.locals f.mem cond with
              | none => rw [hOp] at hExec; cases hExec
              | some r =>
                let (cTy, condSv, slots1, opObs) := r
                rw [hOp] at hExec; dsimp only at hExec
                cases hBool : isBoolTy cTy with
                | false => rw [hBool, ite_bool_false rfl] at hExec; cases hExec
                | true =>
                  rw [hBool, ite_bool_true rfl] at hExec
                  have hCTyBool : cTy = .bool := by
                    cases cTy <;> first | rfl | cases hBool
                  subst hCTyBool
                  cases hEN : symExecTreeV2WithTrees body
                      (binTreeOfList body.locals)
                      (binTreeOfList body.basicBlocks) cuts false fuel
                      ⟨f.defId, target, 0, slots1, f.mem⟩ [] with
                  | error _ => rw [hEN] at hExec; cases hExec
                  | ok trN =>
                    rw [hEN] at hExec; cases hExec
                    let ⟨hAllObs, hEvExp, hNextH⟩ := hHolds
                    have hOpObs := (symObligationsHoldV2_appendObs.mp hAllObs).2
                    let ⟨ls1, hWf1, hConc1, hSlot1⟩ :=
                      symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs
                        hEvExp
                    have hPrim := evalPrimitiveOperandV2_of_slot hSlot1
                    let ⟨fTail, hTail⟩ := symExecTreeV2WithTrees_wpUntilOkV2
                      (f := ⟨f.defId, target, 0, slots1, f.mem⟩)
                      hCM hBaseScope hCutBlock hCutCall hBody hMem hWf1 hConc1 hEN hNextH
                    exact ⟨fTail + 1, wpUntilV2_step_eq
                      (evalStepV2_assert_bool_ok hBody hBB' hStmt' hEnd hTerm
                        hPrim)
                      hTail⟩
            | call callee args dst optTgt _ =>
              rw [hTerm] at hExec
              cases dst with
              | mk dstLid dstProj =>
                cases dstProj with
                | cons _ _ => cases hExec
                | nil =>
                  cases optTgt with
                  | none => cases hExec
                  | some target =>
                    dsimp only at hExec
                    cases hCC : natElem callee cuts.cutCalls with
                    | false => rw [hCC, ite_bool_false rfl] at hExec; cases hExec
                    | true =>
                      rw [hCC, ite_bool_true rfl] at hExec
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) f.mem f.locals args with
                      | none => rw [hAs] at hExec; cases hExec
                      | some _ =>
                        rw [hAs] at hExec; cases hExec
                        let ⟨_, memState0, argVals, fr, hM0, _, hFrC, hCallH⟩ :=
                          hHolds
                        rw [hMem] at hM0; cases hM0
                        dsimp only [SymFrameV2.concretizeFrom] at hFrC
                        rw [hConc] at hFrC; cases hFrC
                        exact hCutCall callee argVals dstLid target
                          (frameV2 f.defId f.blockIdx f.stmtIdx ls) memState
                          hCallH
            | coreCall op args dst optTgt uw =>
              rw [hTerm] at hExec
              cases dst with
              | mk dstLid dstProj =>
                cases dstProj with
                | cons _ _ => cases hExec
                | nil =>
                  cases optTgt with
                  | none => cases hExec
                  | some target =>
                    dsimp only at hExec
                    cases hDT : binTreeGet? (binTreeOfList body.locals) dstLid with
                    | none => rw [hDT] at hExec; cases hExec
                    | some dstTy =>
                      rw [hDT] at hExec
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) f.mem f.locals args with
                      | none => rw [hAs] at hExec; cases hExec
                      | some ra =>
                        let (typedArgs, slots1, argsObs) := ra
                        rw [hAs] at hExec; dsimp only at hExec
                        cases hDS : binTreeGet? slots1 dstLid with
                        | none => rw [hDS] at hExec; cases hExec
                        | some dstSl =>
                          rw [hDS] at hExec; dsimp only at hExec
                          cases hImm : isImmediateSlot dstSl with
                          | false =>
                            rw [hImm, Bool.not_false, ite_bool_true rfl] at hExec
                            cases hExec
                          | true =>
                            rw [hImm, Bool.not_true, ite_bool_false rfl] at hExec
                            cases hCore : symEvalCoreCallV2 f.mem op typedArgs
                                dstTy with
                            | none => rw [hCore] at hExec; cases hExec
                            | some rc =>
                              let (resSv, callObs) := rc
                              rw [hCore] at hExec; dsimp only at hExec
                              cases hSet : binTreeSet? slots1 dstLid
                                  (.val resSv) with
                              | none => rw [hSet] at hExec; cases hExec
                              | some slots2 =>
                                rw [hSet] at hExec; dsimp only at hExec
                                have hStepObs := (symObligationsHoldV2_appendObs.mp
                                  (symExecTreeV2WithTrees_extractObs hExec
                                    hHolds)).2
                                let ⟨hArgsObs, hRestObs⟩ :=
                                  symObligationsHoldV2_appendObs.mp hStepObs
                                let ⟨hCallObs, hChkObs⟩ :=
                                  symObligationsHoldV2_appendObs.mp hRestObs
                                let ⟨resVal, hEvRes, hChkRes⟩ := hChkObs.1
                                let ⟨hOpKind, vs, hEvVs, hCoreExec⟩ :=
                                  symEvalCoreCallV2_sound hMem hCore hCallObs hEvRes
                                let ⟨typedVals, ls1, hArgVs, hTysEq, hWf1,
                                    hConc1, hEvalArgs⟩ :=
                                  symEvalOperandsWithTreesV2_sound hMem hWf hConc
                                    hAs hArgsObs hEvVs
                                let ⟨oldC, hOldC, hLs1Get⟩ :=
                                  binTreeToListMapOpt_get? hWf1 hConc1 hDS
                                have hOldKind :=
                                  immediateOrPartial_of_concretize hImm hOldC
                                have hNewSl :
                                    (SymSlotV2.val resSv).concretizeFrom q.args
                                      base =
                                      some (.immediate (some resVal)) := by
                                  dsimp only [SymSlotV2.concretizeFrom]; rw [hEvRes]
                                let ⟨ls2, hSetLs2, hConc2, hWf2⟩ :=
                                  binTreeToListMapOpt_set? hWf1 hConc1 hSet hNewSl
                                rw [binTreeGet?_ofList] at hDT
                                have hStepOk := evalStepV2_coreCall_pure_ok
                                  (cm := q.callerMem) hBody hBB'
                                  hStmt' hEnd hTerm hOpKind hDT hEvalArgs hLs1Get
                                  hOldKind (hCoreExec typedVals hArgVs hTysEq)
                                  hChkRes hSetLs2
                                let ⟨fTail, hTail⟩ :=
                                  symExecTreeV2WithTrees_wpUntilOkV2
                                    (f := ⟨f.defId, target, 0, slots2, f.mem⟩)
                                    hCM hBaseScope hCutBlock hCutCall hBody hMem hWf2 hConc2
                                    hExec hHolds
                                exact ⟨fTail + 1, wpUntilV2_step_eq hStepOk hTail⟩
            | sysrootCall op args dst optTgt uw =>
              rw [hTerm] at hExec
              cases dst with
              | mk dstLid dstProj =>
                cases dstProj with
                | cons _ _ => cases hExec
                | nil =>
                  cases optTgt with
                  | none => cases hExec
                  | some target =>
                    dsimp only at hExec
                    cases hAdm : callTargetAdmitted body bb (sysrootNumBody op)
                        args ⟨dstLid, []⟩ (some target) uw with
                    | false =>
                      rw [hAdm, Bool.not_false, ite_bool_true rfl] at hExec
                      cases hExec
                    | true =>
                      rw [hAdm, Bool.not_true, ite_bool_false rfl] at hExec
                      cases hDT : binTreeGet? (binTreeOfList body.locals) dstLid with
                      | none => rw [hDT] at hExec; cases hExec
                      | some dstTy =>
                        rw [hDT] at hExec; dsimp only at hExec
                        cases hEq : symMirTyEq dstTy
                            (.int op.width op.signed) with
                        | false =>
                          rw [hEq, Bool.not_false, ite_bool_true rfl] at hExec
                          cases hExec
                        | true =>
                          rw [hEq, Bool.not_true, ite_bool_false rfl] at hExec
                          cases hAs : symEvalOperandsWithTreesV2
                              (binTreeOfList body.locals) f.mem f.locals args with
                          | none => rw [hAs] at hExec; cases hExec
                          | some ra =>
                            let (typedArgs, slots1, argsObs) := ra
                            rw [hAs] at hExec
                            cases typedArgs with
                            | nil => cases hExec
                            | cons p1 r1 =>
                              cases r1 with
                              | nil => cases hExec
                              | cons p2 r2 =>
                                cases r2 with
                                | cons _ _ => cases hExec
                                | nil =>
                                  let (t1, sv1) := p1
                                  let (t2, sv2) := p2
                                  dsimp only at hExec
                                  cases hArgEq : (!symMirTyEq t1
                                      (.int op.width op.signed) ||
                                      !symMirTyEq t2
                                      (.int op.width op.signed)) with
                                  | true =>
                                    rw [hArgEq, ite_bool_true rfl] at hExec
                                    cases hExec
                                  | false =>
                                    rw [hArgEq, ite_bool_false rfl] at hExec
                                    cases hDS : binTreeGet? slots1 dstLid with
                                    | none => rw [hDS] at hExec; cases hExec
                                    | some dstSl =>
                                      rw [hDS] at hExec; dsimp only at hExec
                                      cases hImm : isImmediateSlot dstSl with
                                      | false =>
                                        rw [hImm, Bool.not_false, ite_bool_true rfl]
                                          at hExec
                                        cases hExec
                                      | true =>
                                        rw [hImm, Bool.not_true, ite_bool_false rfl]
                                          at hExec
                                        cases hSet : binTreeSet? slots1 dstLid
                                            (.val (.binOp (sysrootNumBinOp op.kind)
                                              sv1 sv2)) with
                                        | none => rw [hSet] at hExec; cases hExec
                                        | some slots2 =>
                                          rw [hSet] at hExec; dsimp only at hExec
                                          let resSv : SymValV2 :=
                                            .binOp (sysrootNumBinOp op.kind) sv1 sv2
                                          have hStepObs :=
                                            (symObligationsHoldV2_appendObs.mp
                                              (symExecTreeV2WithTrees_extractObs
                                                hExec hHolds)).2
                                          let ⟨hArgsObs, hChkObs⟩ :=
                                            symObligationsHoldV2_appendObs.mp
                                              hStepObs
                                          let ⟨resVal, hEvRes, hChkRes⟩ := hChkObs.1
                                          have hEvBin := hEvRes
                                          rw [SymValV2.evalFrom_binOp] at hEvBin
                                          cases hE1 : sv1.evalFrom q.args base with
                                          | none => rw [hE1] at hEvBin; cases hEvBin
                                          | some v1 =>
                                            rw [hE1] at hEvBin
                                            cases hE2 : sv2.evalFrom q.args base with
                                            | none => rw [hE2] at hEvBin; cases hEvBin
                                            | some v2 =>
                                              rw [hE2] at hEvBin
                                              dsimp only [valBinOp?] at hEvBin
                                              cases hBin : evalBinOp
                                                  (sysrootNumBinOp op.kind) v1 v2 with
                                              | error _ => rw [hBin] at hEvBin; cases hEvBin
                                              | ok res0 =>
                                                rw [hBin] at hEvBin; cases hEvBin
                                                have hEvPair :
                                                    evalSymValsV2From q.args
                                                      base [sv1, sv2] =
                                                      some [v1, v2] := by
                                                  change (match sv1.evalFrom q.args
                                                      base with
                                                    | none => none
                                                    | some vh1 =>
                                                      match (match sv2.evalFrom q.args
                                                          base with
                                                        | none => none
                                                        | some vh2 => some [vh2]) with
                                                      | none => none
                                                      | some vt => some (vh1 :: vt)) =
                                                      some [v1, v2]
                                                  rw [hE1, hE2]
                                                let ⟨typedVals, ls1, hArgVs,
                                                    hTysEq, hWf1, hConc1, hEvalArgs⟩ :=
                                                  symEvalOperandsWithTreesV2_sound
                                                    hMem hWf hConc hAs hArgsObs
                                                    hEvPair
                                                cases typedVals with
                                                | nil => cases hArgVs
                                                | cons tv1 tvRest1 =>
                                                  cases tvRest1 with
                                                  | nil =>
                                                    injection hArgVs with _ hR
                                                    cases hR
                                                  | cons tv2 tvRest2 =>
                                                    cases tvRest2 with
                                                    | cons _ _ =>
                                                      injection hArgVs with _ hR
                                                      injection hR with _ hR2
                                                      cases hR2
                                                    | nil =>
                                                      cases tv1 with
                                                      | mk tv1Ty tv1Val =>
                                                        cases tv2 with
                                                        | mk tv2Ty tv2Val =>
                                                          injection hArgVs with hV1Eq
                                                            hVRest
                                                          injection hVRest with hV2Eq _
                                                          subst hV1Eq; subst hV2Eq
                                                          let ⟨oldC, hOldC, hLs1Get⟩ :=
                                                            binTreeToListMapOpt_get?
                                                              hWf1 hConc1 hDS
                                                          have hOldKind :=
                                                            immediateOrPartial_of_concretize
                                                              hImm hOldC
                                                          have hNewSl :
                                                              (SymSlotV2.val resSv).concretizeFrom
                                                                q.args base =
                                                                some (.immediate
                                                                  (some resVal)) := by
                                                            dsimp only [SymSlotV2.concretizeFrom]
                                                            rw [hEvRes]
                                                          let ⟨ls2, hSetLs2, hConc2, hWf2⟩ :=
                                                            binTreeToListMapOpt_set?
                                                              hWf1 hConc1 hSet hNewSl
                                                          have hStepOk :=
                                                            evalStepV2_sysrootCall_ok
                                                              (cm := q.callerMem)
                                                              hBody hBB' hStmt' hEnd
                                                              hTerm hAdm hEvalArgs
                                                              hBin hChkRes hLs1Get
                                                              hOldKind hSetLs2
                                                          let ⟨fTail, hTail⟩ :=
                                                            symExecTreeV2WithTrees_wpUntilOkV2
                                                              (f := ⟨f.defId, target,
                                                                0, slots2, f.mem⟩)
                                                              hCM hBaseScope hCutBlock hCutCall
                                                              hBody hMem hWf2 hConc2
                                                              hExec hHolds
                                                          exact ⟨fTail + 1,
                                                            wpUntilV2_step_eq hStepOk
                                                              hTail⟩
            | unreachable | unwindResume | callNe _ _ _ _ _
            | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _
            | callIndirect _ _ _ _ _ _ | drop _ _ _ | osSync _ _ _ _ _
            | unsupported =>
              rw [hTerm] at hExec; cases hExec

/-- Top-level `RunsV2` soundness of `symExecTreeV2` starting from an arbitrary
caller-scoped base memory `base` (such as `entryMemoryWithCaller q.callerMem`
or `entryMemoryForArgsV2 q.callerMem paramTys q.args`). -/
theorem symExecTreeV2_sound_from {p : Program} {body : Body} {q : Query}
    {base : MemoryState} {cuts : SymCutConfigV2} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {memState : MemoryState} {ls : List LocalSlot} {tree : SymTreeV2}
    (hCM : validCallerMemory q.callerMem = true)
    (hBaseScope : memInCallerScope q.callerMem base)
    (hCutBlock : ∀ bb fr memState0, onCutBlock bb fr memState0 →
      RunsV2 p post (stateV2 fr q.callerMem memState0))
    (hCutCall : ∀ callee argVals dst tgt fr memState0,
      onCutCall callee argVals dst tgt fr memState0 →
      RunsV2 p post (stateV2 fr q.callerMem memState0))
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hMem : f.mem.evalFrom q.args base = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2From q.args base f.locals = some ls)
    (hExec : symExecTreeV2 body cuts fuel f accObs = .ok tree)
    (hHolds : SymTreeHoldsV2From p q base post onCutBlock onCutCall tree) :
    RunsV2 p post
      (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState) :=
  wpUntilV2_to_runsV2
    (symExecTreeV2WithTrees_wpUntilOkV2 (stop := RunsV2 p post) hCM hBaseScope
      (fun bb fr ms h => ⟨0, wpUntilV2_stop (hCutBlock bb fr ms h)⟩)
      (fun cal av d t fr ms h => ⟨0, wpUntilV2_stop (hCutCall cal av d t fr ms h)⟩)
      hBody hMem hWf hConc hExec hHolds)
    (fun _ hRuns => hRuns)

/-- Top-level `RunsV2` soundness of `symExecTreeV2` over arbitrary `SymMemV2`
states and `(frame, mem)` cut handlers starting at
`entryMemoryWithCaller q.callerMem`. -/
theorem symExecTreeV2_sound {p : Program} {body : Body} {q : Query}
    {cuts : SymCutConfigV2} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {memState : MemoryState} {ls : List LocalSlot} {tree : SymTreeV2}
    (hCM : validCallerMemory q.callerMem = true)
    (hCutBlock : ∀ bb fr memState0, onCutBlock bb fr memState0 →
      RunsV2 p post (stateV2 fr q.callerMem memState0))
    (hCutCall : ∀ callee argVals dst tgt fr memState0,
      onCutCall callee argVals dst tgt fr memState0 →
      RunsV2 p post (stateV2 fr q.callerMem memState0))
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hMem : f.mem.eval q.args q.callerMem = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2 q.args q.callerMem f.locals = some ls)
    (hExec : symExecTreeV2 body cuts fuel f accObs = .ok tree)
    (hHolds : SymTreeHoldsV2 p q post onCutBlock onCutCall tree) :
    RunsV2 p post
      (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState) :=
  symExecTreeV2_sound_from hCM (memInCallerScope_entry q.callerMem)
    hCutBlock hCutCall hBody hMem hWf hConc hExec hHolds

/-- Checkpoint `wpUntilOkV2` soundness starting from a modular cutpoint `f`
over an arbitrary caller-scoped base memory `base`. -/
theorem symExecFromCutStepV2_wpUntilOkV2_from {p : Program} {body : Body}
    {q : Query} {base : MemoryState} {cuts : SymCutConfigV2}
    {stop : State → Prop} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {memState : MemoryState} {ls : List LocalSlot} {tree : SymTreeV2}
    (hCM : validCallerMemory q.callerMem = true)
    (hBaseScope : memInCallerScope q.callerMem base)
    (hCutBlock : ∀ bb fr memState0, onCutBlock bb fr memState0 →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState0))
    (hCutCall : ∀ callee argVals dst tgt fr memState0,
      onCutCall callee argVals dst tgt fr memState0 →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState0))
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hMem : f.mem.evalFrom q.args base = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2From q.args base f.locals = some ls)
    (hExec : symExecFromCutStepV2 body cuts fuel f accObs = .ok tree)
    (hHolds : SymTreeHoldsV2From p q base post onCutBlock onCutCall tree) :
    ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
      (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState) :=
  symExecTreeV2WithTrees_wpUntilOkV2 hCM hBaseScope hCutBlock hCutCall hBody
    hMem hWf hConc hExec hHolds

/-- Checkpoint `wpUntilOkV2` soundness starting from a modular cutpoint
`f` (`bypassCut = true` at statement `0` of `f.blockIdx`), stepping one or
more blocks until reaching the next cutpoint, return, or checkpoint `stop`. -/
theorem symExecFromCutStepV2_wpUntilOkV2 {p : Program} {body : Body}
    {q : Query} {cuts : SymCutConfigV2} {stop : State → Prop}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {memState : MemoryState} {ls : List LocalSlot} {tree : SymTreeV2}
    (hCM : validCallerMemory q.callerMem = true)
    (hCutBlock : ∀ bb fr memState0, onCutBlock bb fr memState0 →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState0))
    (hCutCall : ∀ callee argVals dst tgt fr memState0,
      onCutCall callee argVals dst tgt fr memState0 →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState0))
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hMem : f.mem.eval q.args q.callerMem = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2 q.args q.callerMem f.locals = some ls)
    (hExec : symExecFromCutStepV2 body cuts fuel f accObs = .ok tree)
    (hHolds : SymTreeHoldsV2 p q post onCutBlock onCutCall tree) :
    ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
      (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState) :=
  symExecFromCutStepV2_wpUntilOkV2_from hCM (memInCallerScope_entry q.callerMem)
    hCutBlock hCutCall hBody hMem hWf hConc hExec hHolds

end Anneal.MirSymExec.V2

end
