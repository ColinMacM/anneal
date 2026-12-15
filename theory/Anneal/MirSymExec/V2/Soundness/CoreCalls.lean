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

public section

/-!
# Symbolic Core-Call Soundness (`Anneal.MirSymExec.V2.Soundness.CoreCalls`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) core-call admission predicate (`isSymSupportedCoreCallV2`)
and soundness theorem (`symEvalCoreCallV2_sound`) covering byte codecs,
`.sliceLen`, `.ptrAdd`, and `.memSizeOf`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.SccSharding

/-- Supported `CoreCallOp` predicate for `Anneal.MirSymExec.V2` (`0`
`_sparseCasesOn`). -/
@[expose] def isSymSupportedCoreCallV2 : CoreCallOp → Bool
  | .sliceLen => true
  | .sliceGetUncheckedRangeTo => false
  | .sliceGetUncheckedRangeFrom => false
  | .sliceGetUncheckedRange => false
  | .sliceGetUncheckedIndex => false
  | .sliceIndexRange _ _ => false
  | .sliceIndexRangeFrom _ _ => false
  | .sliceIsEmpty _ => false
  | .sliceSplitAt _ _ => false
  | .numIsMultipleOf _ _ => false
  | .numNextMultipleOf _ _ => false
  | .numDivCeil _ _ => false
  | .numCheckedAdd _ _ => false
  | .numCheckedMul _ _ => false
  | .numCheckedSub _ _ => false
  | .numCheckedShl _ _ => false
  | .numSaturatingAdd _ _ => false
  | .numSaturatingSub _ _ => false
  | .numSaturatingMul _ _ => false
  | .numWrappingShl _ _ => false
  | .numWrappingShr _ _ => false
  | .numRotateLeft _ _ => false
  | .numRotateRight _ _ => false
  | .numLeadingZeros _ _ => false
  | .numCountOnes _ _ => false
  | .numTrailingZeros _ _ => false
  | .numCountZeros _ _ => false
  | .numSwapBytes _ _ => false
  | .numReverseBits _ _ => false
  | .numToLe _ _ => false
  | .numFromLe _ _ => false
  | .numToBe _ _ => false
  | .numFromBe _ _ => false
  | .numNextPowerOfTwo _ _ => false
  | .numIsPowerOfTwo _ => false
  | .numOverflowingAdd _ _ => false
  | .numOverflowingSub _ _ => false
  | .numOverflowingMul _ _ => false
  | .nonZeroGet _ _ => false
  | .nonZeroNew _ _ => false
  | .nonZeroNewUnchecked _ _ => false
  | .cmpMin _ _ => false
  | .cmpMax _ _ => false
  | .cmpClamp _ _ => false
  | .memReplace _ => false
  | .memSwap _ => false
  | .manuallyDropNew _ => false
  | .manuallyDropIntoInner _ => false
  | .manuallyDropDeref _ _ => false
  | .memSizeOf _ => true
  | .memZeroed _ => false
  | .memSizeOfVal _ => false
  | .memAlignOfVal _ => false
  | .strAsBytes => false
  | .fmtWriteStr => false
  | .simdSplat _ => false
  | .simdFromArray _ => false
  | .simdToArray _ => false
  | .ptrCast _ => false
  | .optionIsSome _ => false
  | .optionIsNone _ => false
  | .optionTake _ => false
  | .optionUnwrap _ => false
  | .tryBranchResult _ _ => false
  | .tryBranchOption _ => false
  | .fromResidualResult _ _ => false
  | .fromResidualOption _ => false
  | .defaultVal _ => false
  | .refIntPartialEq _ _ _ => false
  | .refIntOrdCmp _ _ => false
  | .unitPartialEq _ => false
  | .scalarClone _ => false
  | .ptrAdd _ _ => true
  | .ptrOffset _ _ => false
  | .ptrSub _ _ => false
  | .ptrWrappingOffset _ _ => false
  | .ptrWrappingAdd _ _ => false
  | .ptrWrappingSub _ _ => false
  | .ptrByteOffset _ _ => false
  | .ptrByteAdd _ _ => false
  | .ptrByteSub _ _ => false
  | .ptrWrappingByteOffset _ _ => false
  | .ptrWrappingByteAdd _ _ => false
  | .ptrWrappingByteSub _ _ => false
  | .ptrIsNull _ _ => false
  | .ptrNull _ _ => false
  | .ptrSliceFromRawParts _ _ => false
  | .ptrIsAligned _ _ => false
  | .ptrReadUnaligned _ _ => false
  | .ptrWriteUnaligned _ => false
  | .ptrCopyNonoverlapping _ _ => false
  | .ptrCopyFromNonoverlapping _ => false
  | .ptrRead _ _ => false
  | .ptrWrite _ => false
  | .ptrCopy _ _ => false
  | .ptrCopyFrom _ => false
  | .ptrSwap _ => false
  | .nonNullNewUnchecked _ => false
  | .sliceAsPtr _ => false
  | .sliceAsMutPtr _ => false
  | .sliceFromRawParts _ => false
  | .sliceFromRawPartsMut _ => false
  | .usizeUncheckedSub => false
  | .intToLeBytes _ _ => true
  | .intFromLeBytes _ _ => true
  | .intToBeBytes _ _ => true
  | .intFromBeBytes _ _ => true
  | .intToNeBytes _ _ => true
  | .intFromNeBytes _ _ => true
  | .arrayEq _ _ => false
  | .panicAbort => false
  | .vecNew _ => false
  | .vecWithCapacity _ => false
  | .vecLen => false
  | .vecPush => false
  | .vecResize => false
  | .vecExtendFromSlice => false
  | .vecIndex => false
  | .vecIndexMut => false
  | .vecDeref => false
  | .vecDerefMut => false
  | .vecReserve => false
  | .boxFromVec => false
  | .boxDeref => false
  | .boxDerefMut => false
  | .boxClone => false
  | .boxNew _ => false
  | .partialEqNe _ => false
  | .unsafeCellNew _ => false
  | .unsafeCellGet _ => false
  | .unsafeCellRawGet _ => false
  | .unsafeCellGetMut _ => false
  | .unsafeCellIntoInner _ => false
  | .atomicNew _ => false
  | .atomicLoad _ => false
  | .atomicStore _ => false
  | .atomicSwap _ => false
  | .atomicCompareExchange _ => false
  | .atomicCompareExchangeWeak _ => false
  | .atomicFetchAdd _ => false
  | .atomicFetchSub _ => false
  | .atomicFetchAnd _ => false
  | .atomicFetchOr _ => false
  | .atomicFetchXor _ => false
  | .atomicFetchMax _ => false
  | .atomicFetchMin _ => false
  | .atomicAsPtr _ => false
  | .atomicGetMut _ => false
  | .atomicIntoInner _ => false
  | .atomicFence => false
  | .atomicCompilerFence => false
  | .spinLoop => false
  | .resultIsOk _ _ => false
  | .resultIsErr _ _ => false
  | .cellNew _ => false
  | .cellAsPtr _ => false
  | .cellGet _ => false
  | .cellSet _ => false
  | .cellReplace _ => false
  | .cellGetMut _ => false
  | .cellIntoInner _ => false

private theorem symEvalIntToBytesArg?_sound (args : List Val)
    (base : MemoryState) {endian : TargetEndian} {w : IntWidth} {s : Bool}
    {typedArgs : List (MirTy × SymValV2)} {dstTy : MirTy} {argSv : SymValV2}
    {resVal : Val}
    (hArg : symEvalIntToBytesArg? w s typedArgs dstTy = some argSv)
    (hEv : (match argSv.evalFrom args base with
      | some v => valIntToBytes? endian w s v
      | none => none) = some resVal) :
    ∃ vs, evalSymValsV2From args base (typedArgs.map Prod.snd) = some vs ∧
      ∀ typedVals,
        argValues typedVals = vs →
        typedVals.map Prod.fst = typedArgs.map Prod.fst →
        execIntToBytes endian w s typedVals dstTy = .ok resVal := by
  dsimp only [symEvalIntToBytesArg?] at hArg
  cases typedArgs with
  | nil => cases hArg
  | cons p rest =>
    cases rest with
    | cons _ _ => cases hArg
    | nil =>
      let (argTy, sv0) := p
      cases argTy with
      | int argW argS =>
        dsimp only [asIntTy?] at hArg
        cases hCond : (IntWidth.beq w argW && (s == argS) &&
            symMirTyEq dstTy (.array (.int .i8 false) w.byteSize)) with
        | false => rw [hCond, ite_bool_false rfl] at hArg; cases hArg
        | true =>
          rw [hCond, ite_bool_true rfl] at hArg; cases hArg
          cases hEvA : argSv.evalFrom args base with
          | none => rw [hEvA] at hEv; cases hEv
          | some av =>
            rw [hEvA] at hEv
            cases av with
            | scalar sv =>
              dsimp only [valIntToBytes?] at hEv
              cases hSv : (IntWidth.beq sv.width w && (sv.signed == s) && sv.wf) with
              | false => rw [hSv, ite_bool_false rfl] at hEv; cases hEv
              | true =>
                rw [hSv, ite_bool_true rfl] at hEv; cases hEv
                have hWArg : IntWidth.beq w argW = true :=
                  symBoolAndLeft (symBoolAndLeft hCond)
                have hSArg : (s == argS) = true :=
                  symBoolAndRight (symBoolAndLeft hCond)
                have hDst : MirTy.beq dstTy (.array (.int .i8 false) w.byteSize) = true :=
                  symMirTyEq_mirTyBeq (symBoolAndRight hCond)
                have hSvW : IntWidth.beq sv.width w = true :=
                  symBoolAndLeft (symBoolAndLeft hSv)
                have hSvS : (sv.signed == s) = true :=
                  symBoolAndRight (symBoolAndLeft hSv)
                have hSvWf : sv.wf = true := symBoolAndRight hSv
                refine ⟨[.scalar sv], ?_, ?_⟩
                · change (match argSv.evalFrom args base with
                    | none => none
                    | some vh => some [vh]) = some [.scalar sv]
                  rw [hEvA]
                · intro typedVals hArgVs hTys
                  cases typedVals with
                  | nil => cases hArgVs
                  | cons tv restT =>
                    cases restT with
                    | cons _ _ => injection hArgVs with _ hRest; cases hRest
                    | nil =>
                      cases tv with
                      | mk t0 v0 =>
                        injection hArgVs with hV0 _
                        injection hTys with hT0 _
                        subst hV0; subst hT0
                        dsimp only [execIntToBytes]
                        have hGuard :
                            (!IntWidth.beq w argW || !IntWidth.beq sv.width w ||
                              (s != argS) || (sv.signed != s) ||
                              !MirTy.beq dstTy (.array (.int .i8 false) w.byteSize) ||
                              !sv.wf) = false := by
                          have hNe1 : (s != argS) = false := by
                            unfold bne; rw [hSArg]; rfl
                          have hNe2 : (sv.signed != s) = false := by
                            unfold bne; rw [hSvS]; rfl
                          rw [hWArg, hSvW, hNe1, hNe2, hDst, hSvWf]; rfl
                        rw [ite_bool_false hGuard]
            | bool _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
            | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
            | ordering _ | unit | enumVal _ _ | tuple _ | array _
            | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hEv
      | bool | unit | never | char | ordering | enum _ | tuple _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
      | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases hArg

private theorem symEvalIntFromBytesArg?_sound (args : List Val)
    (base : MemoryState) {endian : TargetEndian} {w : IntWidth} {s : Bool}
    {typedArgs : List (MirTy × SymValV2)} {dstTy : MirTy} {argSv : SymValV2}
    {resVal : Val}
    (hArg : symEvalIntFromBytesArg? w s typedArgs dstTy = some argSv)
    (hEv : (match argSv.evalFrom args base with
      | some v => valIntFromBytes? endian w s v
      | none => none) = some resVal) :
    ∃ vs, evalSymValsV2From args base (typedArgs.map Prod.snd) = some vs ∧
      ∀ typedVals,
        argValues typedVals = vs →
        typedVals.map Prod.fst = typedArgs.map Prod.fst →
        execIntFromBytes endian w s typedVals dstTy = .ok resVal := by
  dsimp only [symEvalIntFromBytesArg?] at hArg
  cases typedArgs with
  | nil => cases hArg
  | cons p rest =>
    cases rest with
    | cons _ _ => cases hArg
    | nil =>
      let (argTy, sv0) := p
      cases argTy with
      | array elemTy len =>
        dsimp only [asArrayTy?] at hArg
        cases hCond : (symMirTyEq elemTy (.int .i8 false) &&
            Nat.beq len w.byteSize && symMirTyEq dstTy (.int w s)) with
        | false => rw [hCond, ite_bool_false rfl] at hArg; cases hArg
        | true =>
          rw [hCond, ite_bool_true rfl] at hArg; cases hArg
          cases hEvA : argSv.evalFrom args base with
          | none => rw [hEvA] at hEv; cases hEv
          | some av =>
            rw [hEvA] at hEv
            cases av with
            | array vs =>
              dsimp only [valIntFromBytes?] at hEv
              cases hVsLen : Nat.beq vs.length w.byteSize with
              | false => rw [hVsLen, ite_bool_false rfl] at hEv; cases hEv
              | true =>
                rw [hVsLen, ite_bool_true rfl] at hEv
                cases hBs : byteArrayVals? vs with
                | none => rw [hBs] at hEv; cases hEv
                | some bs =>
                  rw [hBs] at hEv; cases hEv
                  have hElemEq : elemTy = .int .i8 false :=
                    symMirTyEq_sound (symBoolAndLeft (symBoolAndLeft hCond))
                  have hLenEq : Nat.beq len w.byteSize = true :=
                    symBoolAndRight (symBoolAndLeft hCond)
                  have hDst : MirTy.beq dstTy (.int w s) = true :=
                    symMirTyEq_mirTyBeq (symBoolAndRight hCond)
                  subst hElemEq
                  refine ⟨[.array vs], ?_, ?_⟩
                  · change (match argSv.evalFrom args base with
                      | none => none
                      | some vh => some [vh]) = some [.array vs]
                    rw [hEvA]
                  · intro typedVals hArgVs hTys
                    cases typedVals with
                    | nil => cases hArgVs
                    | cons tv restT =>
                      cases restT with
                      | cons _ _ => injection hArgVs with _ hRest; cases hRest
                      | nil =>
                        cases tv with
                        | mk t0 v0 =>
                          injection hArgVs with hV0 _
                          injection hTys with hT0 _
                          subst hV0; subst hT0
                          dsimp only [execIntFromBytes]
                          have hGuard :
                              (!Nat.beq len w.byteSize ||
                                !Nat.beq vs.length w.byteSize ||
                                !MirTy.beq dstTy (.int w s)) = false := by
                            rw [hLenEq, hVsLen, hDst]; rfl
                          rw [ite_bool_false hGuard, hBs]
            | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _
            | boxPtr _ _ | rangeTo _ | rangeFrom _ | range _ _
            | optionVal _ | char _ | ordering _ | unit | enumVal _ _
            | tuple _ | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hEv
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
      | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases hArg

theorem symEvalCoreCallV2_sound {args : List Val} {base : MemoryState}
    {m : SymMemV2} {memState : MemoryState} {op : CoreCallOp}
    {typedArgs : List (MirTy × SymValV2)} {dstTy : MirTy}
    {resSv : SymValV2} {callObs : List SymObligationV2} {resVal : Val}
    (hMem : m.evalFrom args base = some memState)
    (hCore : symEvalCoreCallV2 m op typedArgs dstTy = some (resSv, callObs))
    (hObs : symObligationsHoldV2From args base callObs)
    (hEv : resSv.evalFrom args base = some resVal) :
    isSymSupportedCoreCallV2 op = true ∧
    ∃ vs, evalSymValsV2From args base (typedArgs.map Prod.snd) = some vs ∧
      ∀ typedVals,
        argValues typedVals = vs →
        typedVals.map Prod.fst = typedArgs.map Prod.fst →
        execCoreCallOp memState op typedVals dstTy = .ok resVal := by
  cases op with
  | intToLeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntToBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intToBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntToBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intFromLeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntFromBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intFromBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntFromBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intToBeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntToBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intToBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntToBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intFromBeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntFromBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intFromBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntFromBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intToNeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntToBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intToBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntToBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intFromNeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntFromBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intFromBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntFromBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | sliceLen =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases typedArgs with
    | nil => cases hCore
    | cons p rest =>
      cases rest with
      | cons _ _ => cases hCore
      | nil =>
        let (argTy, argSv) := p
        cases argTy with
        | ref reqMut pt =>
          cases pt with
          | slice elem =>
            dsimp only [asRefTy?, asSliceTy?] at hCore
            cases hEq : symMirTyEq dstTy (.int .isize false) with
            | false => rw [hEq, ite_bool_false rfl] at hCore; cases hCore
            | true =>
              rw [hEq, ite_bool_true rfl] at hCore; cases hCore
              rw [SymValV2.evalFrom_sliceLen] at hEv
              cases hEvA : argSv.evalFrom args base with
              | none => rw [hEvA] at hEv; cases hEv
              | some av =>
                rw [hEvA] at hEv
                cases av with
                | slicePtr sp slen =>
                  cases hEv
                  let ⟨⟨ms0, v0, hM0, hEv0, hRefOk⟩, _⟩ := hObs
                  rw [hMem] at hM0; cases hM0
                  rw [hEvA] at hEv0; cases hEv0
                  have hDst : MirTy.beq dstTy (.int .isize false) = true :=
                    symMirTyEq_mirTyBeq hEq
                  refine ⟨rfl, [.slicePtr sp slen], ?_, ?_⟩
                  · change (match argSv.evalFrom args base with
                      | none => none
                      | some vh => some [vh]) = some [.slicePtr sp slen]
                    rw [hEvA]
                  · intro typedVals hArgVs hTys
                    cases typedVals with
                    | nil => cases hArgVs
                    | cons tv restT =>
                      cases restT with
                      | cons _ _ =>
                        injection hArgVs with _ hRest; cases hRest
                      | nil =>
                        cases tv with
                        | mk t0 v0 =>
                          injection hArgVs with hV0 _
                          injection hTys with hT0 _
                          subst hV0; subst hT0
                          dsimp only [execCoreCallOp]
                          rw [ite_bool_false (by rw [hDst]; rfl), hRefOk]
                | bool _ | scalar _ | ptr _ | vec _ _ _ | boxPtr _ _
                | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
                | ordering _ | unit | enumVal _ _ | tuple _ | array _
                | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hEv
          | bool | int _ _ | unit | never | char | str | ordering | enum _
          | tuple _ | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _
          | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
          | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases hCore
        | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
        | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
        | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
        | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases hCore
  | ptrAdd reqMut pointee =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases typedArgs with
    | nil => cases hCore
    | cons p1 rest1 =>
      cases rest1 with
      | nil => cases hCore
      | cons p2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hCore
        | nil =>
          let (ptrTy, ptrSv) := p1
          let (cntTy, cntSv) := p2
          cases ptrTy with
          | rawPtr argMut argPt =>
            dsimp only [asRawPtrTy?] at hCore
            cases hCond : (Mutability.beq reqMut argMut &&
                symMirTyEq pointee argPt &&
                symMirTyEq dstTy (.rawPtr reqMut pointee) &&
                !isUnsizedTy pointee &&
                (layoutOfTyV2 pointee).isSome) with
            | false => rw [hCond, ite_bool_false rfl] at hCore; cases hCore
            | true =>
              rw [hCond, ite_bool_true rfl] at hCore
              cases cntTy with
              | int cw cs =>
                dsimp only [asIntTy?] at hCore
                cases cw with
                | isize =>
                  cases cs with
                  | true => cases hCore
                  | false =>
                    cases hCore
                    have hCond1 := symBoolAndLeft hCond
                    have hLaySome := symBoolAndRight hCond
                    have hCond2 := symBoolAndLeft hCond1
                    have hUns := bool_not_true_eq_false (symBoolAndRight hCond1)
                    have hCond3 := symBoolAndLeft hCond2
                    have hDst := symMirTyEq_mirTyBeq (symBoolAndRight hCond2)
                    have hMut := symBoolAndLeft hCond3
                    have hPt := symBoolAndRight hCond3
                    let ⟨⟨ms0, lay, pv, cSv, p', hM0, hLay, hEvP, hEvC, hAdd⟩, _⟩ :=
                      hObs
                    rw [hMem] at hM0; cases hM0
                    rw [SymValV2.evalFrom_ptrAdd, hMem, hEvP, hEvC] at hEv
                    dsimp only [valPtrAddMem?] at hEv
                    rw [hLay] at hEv; dsimp only at hEv; rw [hAdd] at hEv; cases hEv
                    refine ⟨rfl,
                      [.ptr pv, .scalar cSv], ?_, ?_⟩
                    · change (match ptrSv.evalFrom args base with
                        | none => none
                        | some vh1 =>
                          match (match cntSv.evalFrom args base with
                            | none => none
                            | some vh2 => some [vh2]) with
                          | none => none
                          | some vt => some (vh1 :: vt)) =
                        some [.ptr pv, .scalar cSv]
                      rw [hEvP, hEvC]
                    · intro typedVals hArgVs hTys
                      cases typedVals with
                      | nil => cases hArgVs
                      | cons tv1 r1 =>
                        cases r1 with
                        | nil =>
                          injection hArgVs with _ hR; cases hR
                        | cons tv2 r2 =>
                          cases r2 with
                          | cons _ _ =>
                            injection hArgVs with _ hR
                            injection hR with _ hR2; cases hR2
                          | nil =>
                            cases tv1 with
                            | mk t0 v0 =>
                              cases tv2 with
                              | mk t1 v1 =>
                                injection hArgVs with hV0 hR1
                                injection hR1 with hV1 _
                                injection hTys with hT0 hRT1
                                injection hRT1 with hT1 _
                                subst hV0; subst hV1; subst hT0; subst hT1
                                dsimp only [execCoreCallOp]
                                have hGuard :
                                    (!Mutability.beq reqMut argMut ||
                                      !MirTy.beq pointee argPt ||
                                      !MirTy.beq dstTy
                                        (.rawPtr reqMut pointee) ||
                                      isUnsizedTy pointee) = false := by
                                  rw [hMut, symMirTyEq_mirTyBeq hPt, hDst, hUns]
                                  rfl
                                rw [ite_bool_false hGuard, hLay]
                                dsimp only
                                rw [hAdd]
                | i8 | i16 | i32 | i64 | i128 => cases hCore
              | bool | unit | never | char | ordering | enum _ | tuple _
              | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _
              | box _ | rangeTo _ | rangeFrom _ | range _ | option _
              | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _
              | unsupported => cases hCore
          | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
          | ref _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
          | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
          | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | dynTrait _ | dynMetadata _ | adtEnum _ _ | unsupported | fmtFormatter | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ => cases hCore
  | memSizeOf ty =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases typedArgs with
    | cons _ _ => cases hCore
    | nil =>
      cases hCond : (symMirTyEq dstTy (.int .isize false) && !isUnsizedTy ty &&
          isSupportedV2LocalTy ty) with
      | false => rw [hCond, ite_bool_false rfl] at hCore; cases hCore
      | true =>
        rw [hCond, ite_bool_true rfl] at hCore
        cases hLay : layoutOfTyV2 ty with
        | none => rw [hLay] at hCore; cases hCore
        | some lay =>
          rw [hLay] at hCore
          dsimp only at hCore
          cases hBl : Nat.blt lay.size isizeMaxBytes with
          | false => rw [hBl, ite_bool_false rfl] at hCore; cases hCore
          | true =>
            rw [hBl, ite_bool_true rfl] at hCore; cases hCore
            cases hEv
            have hC1 := symBoolAndLeft hCond
            have hSup := symBoolAndRight hCond
            have hDst := symMirTyEq_mirTyBeq (symBoolAndLeft hC1)
            have hUns := bool_not_true_eq_false (symBoolAndRight hC1)
            refine ⟨rfl, [], rfl, ?_⟩
            intro typedVals hArgVs _
            cases typedVals with
            | cons _ _ => cases hArgVs
            | nil =>
              dsimp only [execCoreCallOp]
              have hGuard :
                  (!MirTy.beq dstTy (.int .isize false) || isUnsizedTy ty ||
                    !isSupportedV2LocalTy ty) = false := by
                rw [hDst, hUns, hSup]; rfl
              rw [ite_bool_false hGuard, hLay]
              dsimp only
              rw [hBl]
              rfl
  | sliceGetUncheckedRangeTo | sliceGetUncheckedRangeFrom
  | sliceGetUncheckedRange | sliceGetUncheckedIndex | sliceIndexRange _ _
  | sliceIndexRangeFrom _ _ | sliceIsEmpty _ | sliceSplitAt _ _
  | numIsMultipleOf _ _ | numNextMultipleOf _ _ | numDivCeil _ _
  | numCheckedAdd _ _ | numCheckedMul _ _ | numCheckedSub _ _
  | numCheckedShl _ _ | numSaturatingAdd _ _ | numSaturatingSub _ _
  | numSaturatingMul _ _ | numWrappingShl _ _
  | numWrappingShr _ _ | numRotateLeft _ _ | numRotateRight _ _
  | numLeadingZeros _ _ | numCountOnes _ _
  | numTrailingZeros _ _ | numCountZeros _ _ | numSwapBytes _ _
  | numReverseBits _ _ | numToLe _ _ | numFromLe _ _ | numToBe _ _
  | numFromBe _ _ | numNextPowerOfTwo _ _ | numOverflowingAdd _ _
  | numOverflowingSub _ _ | numOverflowingMul _ _ | cmpMin _ _ | cmpMax _ _
  | memReplace _
  | memZeroed _
  | memSizeOfVal _
  | memAlignOfVal _
  | cmpClamp _ _
  | memSwap _
  | manuallyDropNew _
  | manuallyDropIntoInner _
  | manuallyDropDeref _ _
  | strAsBytes | ptrCast _
  | optionIsSome _ | optionIsNone _
  | optionTake _ | optionUnwrap _ | tryBranchResult _ _
  | tryBranchOption _ | fromResidualResult _ _ | fromResidualOption _
  | defaultVal _ | refIntPartialEq _ _ _ | refIntOrdCmp _ _
  | unitPartialEq _
  | scalarClone _
  | ptrIsNull _ _
  | ptrIsAligned _ _
  | ptrReadUnaligned _ _
  | ptrOffset _ _
  | ptrSub _ _
  | ptrWrappingOffset _ _
  | ptrWrappingAdd _ _
  | ptrWrappingSub _ _
  | ptrByteOffset _ _
  | ptrByteAdd _ _
  | ptrByteSub _ _
  | ptrWrappingByteOffset _ _
  | ptrWrappingByteAdd _ _
  | ptrWrappingByteSub _ _
  | ptrNull _ _
  | ptrSliceFromRawParts _ _
  | fmtWriteStr
  | simdSplat _ | simdFromArray _ | simdToArray _
  | ptrWriteUnaligned _ | ptrCopyNonoverlapping _ _
  | ptrCopyFromNonoverlapping _
  | nonNullNewUnchecked _
  | ptrRead _ _
  | ptrWrite _
  | ptrCopy _ _
  | ptrCopyFrom _
  | ptrSwap _
  | sliceAsPtr _
  | sliceAsMutPtr _
  | sliceFromRawParts _
  | sliceFromRawPartsMut _
  | usizeUncheckedSub | arrayEq _ _
  | panicAbort | vecNew _ | vecWithCapacity _ | vecLen | vecPush
  | vecResize | vecExtendFromSlice | vecIndex | vecIndexMut | vecDeref
  | vecDerefMut | vecReserve | boxFromVec | boxDeref | boxDerefMut
  | boxClone | boxNew _ | partialEqNe _
  | numIsPowerOfTwo _ | nonZeroGet _ _ | nonZeroNew _ _
  | nonZeroNewUnchecked _ _
  | unsafeCellNew _ | unsafeCellGet _ | unsafeCellRawGet _
  | unsafeCellGetMut _ | unsafeCellIntoInner _
  | atomicNew _ | atomicLoad _ | atomicStore _ | atomicSwap _
  | atomicCompareExchange _ | atomicCompareExchangeWeak _
  | atomicFetchAdd _ | atomicFetchSub _ | atomicFetchAnd _
  | atomicFetchOr _ | atomicFetchXor _ | atomicFetchMax _
  | atomicFetchMin _ | atomicAsPtr _ | atomicGetMut _ | atomicIntoInner _
  | atomicFence | atomicCompilerFence | spinLoop
  | resultIsOk _ _ | resultIsErr _ _
  | cellNew _ | cellAsPtr _ | cellGet _ | cellSet _
  | cellReplace _ | cellGetMut _ | cellIntoInner _ => cases hCore

/-- Payload-enum (`.adtEnum`) `Option` core-call predicate matching
`symEvalAdtOptionCoreCallV2` (`0` `_sparseCasesOn`). -/
@[expose] def isSymSupportedAdtOptionCoreCallV2 : CoreCallOp → Bool
  | .optionIsSome _ => true
  | .optionIsNone _ => true
  | .optionTake _ => true
  | .optionUnwrap _ => true
  | .sliceLen => false
  | .sliceGetUncheckedRangeTo => false
  | .sliceGetUncheckedRangeFrom => false
  | .sliceGetUncheckedRange => false
  | .sliceGetUncheckedIndex => false
  | .sliceIndexRange _ _ => false
  | .sliceIndexRangeFrom _ _ => false
  | .sliceIsEmpty _ => false
  | .sliceSplitAt _ _ => false
  | .numIsMultipleOf _ _ => false
  | .numNextMultipleOf _ _ => false
  | .numDivCeil _ _ => false
  | .numCheckedAdd _ _ => false
  | .numCheckedMul _ _ => false
  | .numCheckedSub _ _ => false
  | .numCheckedShl _ _ => false
  | .numSaturatingAdd _ _ => false
  | .numSaturatingSub _ _ => false
  | .numSaturatingMul _ _ => false
  | .numWrappingShl _ _ => false
  | .numWrappingShr _ _ => false
  | .numRotateLeft _ _ => false
  | .numRotateRight _ _ => false
  | .numLeadingZeros _ _ => false
  | .numCountOnes _ _ => false
  | .numTrailingZeros _ _ => false
  | .numCountZeros _ _ => false
  | .numSwapBytes _ _ => false
  | .numReverseBits _ _ => false
  | .numToLe _ _ => false
  | .numFromLe _ _ => false
  | .numToBe _ _ => false
  | .numFromBe _ _ => false
  | .numNextPowerOfTwo _ _ => false
  | .numIsPowerOfTwo _ => false
  | .numOverflowingAdd _ _ => false
  | .numOverflowingSub _ _ => false
  | .numOverflowingMul _ _ => false
  | .nonZeroGet _ _ => false
  | .nonZeroNew _ _ => false
  | .nonZeroNewUnchecked _ _ => false
  | .cmpMin _ _ => false
  | .cmpMax _ _ => false
  | .cmpClamp _ _ => false
  | .memReplace _ => false
  | .memSwap _ => false
  | .manuallyDropNew _ => false
  | .manuallyDropIntoInner _ => false
  | .manuallyDropDeref _ _ => false
  | .memSizeOf _ => false
  | .memZeroed _ => false
  | .memSizeOfVal _ => false
  | .memAlignOfVal _ => false
  | .strAsBytes => false
  | .fmtWriteStr => false
  | .simdSplat _ => false
  | .simdFromArray _ => false
  | .simdToArray _ => false
  | .ptrCast _ => false
  | .tryBranchResult _ _ => false
  | .tryBranchOption _ => false
  | .fromResidualResult _ _ => false
  | .fromResidualOption _ => false
  | .defaultVal _ => false
  | .refIntPartialEq _ _ _ => false
  | .refIntOrdCmp _ _ => false
  | .unitPartialEq _ => false
  | .scalarClone _ => false
  | .ptrAdd _ _ => false
  | .ptrOffset _ _ => false
  | .ptrSub _ _ => false
  | .ptrWrappingOffset _ _ => false
  | .ptrWrappingAdd _ _ => false
  | .ptrWrappingSub _ _ => false
  | .ptrByteOffset _ _ => false
  | .ptrByteAdd _ _ => false
  | .ptrByteSub _ _ => false
  | .ptrWrappingByteOffset _ _ => false
  | .ptrWrappingByteAdd _ _ => false
  | .ptrWrappingByteSub _ _ => false
  | .ptrIsNull _ _ => false
  | .ptrNull _ _ => false
  | .ptrSliceFromRawParts _ _ => false
  | .ptrIsAligned _ _ => false
  | .ptrReadUnaligned _ _ => false
  | .ptrWriteUnaligned _ => false
  | .ptrCopyNonoverlapping _ _ => false
  | .ptrCopyFromNonoverlapping _ => false
  | .ptrRead _ _ => false
  | .ptrWrite _ => false
  | .ptrCopy _ _ => false
  | .ptrCopyFrom _ => false
  | .ptrSwap _ => false
  | .nonNullNewUnchecked _ => false
  | .sliceAsPtr _ => false
  | .sliceAsMutPtr _ => false
  | .sliceFromRawParts _ => false
  | .sliceFromRawPartsMut _ => false
  | .usizeUncheckedSub => false
  | .intToLeBytes _ _ => false
  | .intFromLeBytes _ _ => false
  | .intToBeBytes _ _ => false
  | .intFromBeBytes _ _ => false
  | .intToNeBytes _ _ => false
  | .intFromNeBytes _ _ => false
  | .arrayEq _ _ => false
  | .panicAbort => false
  | .vecNew _ => false
  | .vecWithCapacity _ => false
  | .vecLen => false
  | .vecPush => false
  | .vecResize => false
  | .vecExtendFromSlice => false
  | .vecIndex => false
  | .vecIndexMut => false
  | .vecDeref => false
  | .vecDerefMut => false
  | .vecReserve => false
  | .boxFromVec => false
  | .boxDeref => false
  | .boxDerefMut => false
  | .boxClone => false
  | .boxNew _ => false
  | .partialEqNe _ => false
  | .unsafeCellNew _ => false
  | .unsafeCellGet _ => false
  | .unsafeCellRawGet _ => false
  | .unsafeCellGetMut _ => false
  | .unsafeCellIntoInner _ => false
  | .atomicNew _ => false
  | .atomicLoad _ => false
  | .atomicStore _ => false
  | .atomicSwap _ => false
  | .atomicCompareExchange _ => false
  | .atomicCompareExchangeWeak _ => false
  | .atomicFetchAdd _ => false
  | .atomicFetchSub _ => false
  | .atomicFetchAnd _ => false
  | .atomicFetchOr _ => false
  | .atomicFetchXor _ => false
  | .atomicFetchMax _ => false
  | .atomicFetchMin _ => false
  | .atomicAsPtr _ => false
  | .atomicGetMut _ => false
  | .atomicIntoInner _ => false
  | .atomicFence => false
  | .atomicCompilerFence => false
  | .spinLoop => false
  | .resultIsOk _ _ => false
  | .resultIsErr _ _ => false
  | .cellNew _ => false
  | .cellAsPtr _ => false
  | .cellGet _ => false
  | .cellSet _ => false
  | .cellReplace _ => false
  | .cellGetMut _ => false
  | .cellIntoInner _ => false

private theorem intWidth_beq_refl (w : IntWidth) : IntWidth.beq w w = true := by
  cases w <;> rfl

private theorem bool_beq_self (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem int_beq_self (x : Int) : (x == x) = true :=
  decide_eq_true rfl

private theorem option_isSome_eq_false_of_isNone {α : Type} {o : Option α}
    (h : o.isNone = true) : o.isSome = false := by
  cases o with
  | none => rfl
  | some _ => cases h

private theorem ite_true_eq_true {α : Type} (t e : α) :
    (if true = true then t else e) = t := rfl

private theorem ite_false_eq_true {α : Type} (t e : α) :
    (if false = true then t else e) = e := rfl

private theorem bool_or_eq_false {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem refValidInMem_adtEnum_ptr {m : MemoryState}
    {reqMut : Mutability} {l : AdtEnumLayout} {vs : List MirTy} {v : Val}
    (hRef : refValidInMem m reqMut (.adtEnum l vs) v = .ok ()) :
    ∃ p, v = .ptr p := by
  cases v with
  | ptr p => exact ⟨p, rfl⟩
  | bool _ | scalar _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
  | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _ | ordering _
  | unit | enumVal _ _ | tuple _ | array _ | adtVal _ _ | dynPtr _ _
  | dynMeta _ | bytes _ => cases hRef

private theorem refValidInMem_adtEnum_live {m : MemoryState}
    {reqMut : Mutability} {l : AdtEnumLayout} {vs : List MirTy} {p : PtrVal}
    {aid : AllocId} {a : Allocation}
    (hRef : refValidInMem m reqMut (.adtEnum l vs) (.ptr p) = .ok ())
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a) :
    a.live = true := by
  unfold refValidInMem at hRef
  dsimp only at hRef
  cases hSup : (!isSupportedV2PointeeTy (.adtEnum l vs) &&
      !isOwnedDataTyV2 (.adtEnum l vs)) with
  | true => rw [ite_bool_true hSup] at hRef; cases hRef
  | false =>
    rw [ite_bool_false hSup] at hRef
    cases hLay : layoutOfTyV2 (.adtEnum l vs) with
    | none => rw [hLay] at hRef; cases hRef
    | some lay =>
      rw [hLay] at hRef; dsimp only at hRef
      rw [hAid] at hRef; dsimp only at hRef
      rw [hFind] at hRef; dsimp only at hRef
      cases hLive : a.live with
      | true => rfl
      | false =>
        rw [hLive] at hRef
        cases hRef

private theorem loadAdtRefVariantV2_of_readMemPtrV2 {m : MemoryState}
    {reqMut : Mutability} {l : AdtEnumLayout} {vs : List MirTy} {p : PtrVal}
    {i : Nat} {pay : Val}
    (hRef : refValidInMem m reqMut (.adtEnum l vs) (.ptr p) = .ok ())
    (hRead : readMemPtrV2 m (.adtEnum l vs) p = .ok (.adtVal i pay)) :
    loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p = .ok i := by
  unfold loadAdtRefVariantV2
  rw [hRef]
  dsimp only
  unfold readMemPtrV2 at hRead
  dsimp only [isUnsizedTy] at hRead
  cases hLay : layoutOfTyV2 (.adtEnum l vs) with
  | none => rw [hLay] at hRead; cases hRead
  | some lay =>
    rw [hLay] at hRead; dsimp only at hRead
    cases hAid : p.allocId with
    | none =>
      rw [hAid] at hRead; dsimp only at hRead
      cases hBad : (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
          !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0) with
      | true => rw [ite_bool_true hBad] at hRead; cases hRead
      | false =>
        rw [ite_bool_false hBad] at hRead
        cases hDec : decodeValV2 profileV2TargetEndian (.adtEnum l vs) [] with
        | error k => rw [hDec] at hRead; cases hRead
        | ok optV =>
          rw [hDec] at hRead
          cases optV with
          | none => cases hRead
          | some dv => cases hRead; rfl
    | some aid =>
      rw [hAid] at hRead; dsimp only at hRead
      cases hLoad : loadIndirectV2 m (.adtEnum l vs) ⟨aid, p.offsetBytes.toNat⟩ with
      | error k => rw [hLoad] at hRead; cases hRead
      | ok optV =>
        rw [hLoad] at hRead
        cases optV with
        | none => cases hRead
        | some dv =>
          dsimp only [isRefTy] at hRead
          cases hRead; dsimp only; rw [hLoad]

/-- Payload-enum variants `vs` satisfying `adtOptionShapeV2 inner vs` are
`[None, Some(t)]` with a fieldless `None` and a one-field `Some`. -/
private theorem adtOptionShapeV2_inv {inner : MirTy} {vs : List MirTy}
    (hShape : adtOptionShapeV2 inner vs = true) :
    ∃ s0 s1 t, vs = [.struct_ s0 [], .struct_ s1 [t]] := by
  cases vs with
  | nil => cases hShape
  | cons v0 rest1 =>
    cases v0 with
    | struct_ s0 fs0 =>
      cases fs0 with
      | cons _ _ => cases hShape
      | nil =>
        cases rest1 with
        | nil => cases hShape
        | cons v1 rest2 =>
          cases v1 with
          | struct_ s1 fs1 =>
            cases fs1 with
            | nil => cases hShape
            | cons t restT =>
              cases restT with
              | cons _ _ => cases hShape
              | nil =>
                cases rest2 with
                | cons _ _ => cases hShape
                | nil => exact ⟨s0, s1, t, rfl⟩
          | bool | int _ _ | unit | never | char | str | ordering | enum _
            | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _
            | box _ | rangeTo _ | rangeFrom _ | range _ | option _
            | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _
            | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter
            | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _
            | unsupported => cases hShape
    | bool | int _ _ | unit | never | char | str | ordering | enum _
      | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _
      | box _ | rangeTo _ | rangeFrom _ | range _ | option _
      | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _
      | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter
      | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _
      | unsupported => cases hShape

private theorem adtOptionShapeV2_refAccessSpans_none {inner : MirTy}
    {l : AdtEnumLayout} {vs : List MirTy}
    (hShape : adtOptionShapeV2 inner vs = true) :
    refAccessSpans (.adtEnum l vs) (.adtVal 0 (.tuple [])) = [] := by
  let ⟨s0, s1, t, hVs⟩ := adtOptionShapeV2_inv hShape
  subst hVs
  rfl

private theorem execMemReplace_adtOptionNone_of_read_write {m mNext : MemoryState}
    {inner : MirTy} {l : AdtEnumLayout} {vs : List MirTy} {p : PtrVal}
    {oldVal : Val}
    (hShape : adtOptionShapeV2 inner vs = true)
    (hSized : isSizedNoRefV2Ty (.adtEnum l vs) = true)
    (hNoRef : tyHasRefV2 (.adtEnum l vs) = false)
    (hNoHeap : tyHasHeapHandleV2 (.adtEnum l vs) = false)
    (hNoNested : tyHasNestedHeapHandleV2 (.adtEnum l vs) = false)
    (hRef : refValidInMem m .mut (.adtEnum l vs) (.ptr p) = .ok ())
    (hRead : readMemPtrV2 m (.adtEnum l vs) p = .ok oldVal)
    (hChk : checkValV2 (.adtVal 0 (.tuple [])) (.adtEnum l vs) = true)
    (hWrite : writeMemPtrV2 m (.adtEnum l vs) p (.adtVal 0 (.tuple [])) = .ok mNext) :
    execMemReplace m (.adtEnum l vs) p (.adtVal 0 (.tuple [])) =
      .ok (oldVal, mNext) := by
  unfold execMemReplace
  have hG1 :
      (!(isSizedNoRefV2Ty (.adtEnum l vs) || isOwnedDataTyV2 (.adtEnum l vs)) ||
        !checkValV2 (.adtVal 0 (.tuple [])) (.adtEnum l vs)) = false := by
    rw [hSized, hChk]; rfl
  have hRefVal : refsValidInMem m (.adtEnum l vs) (.adtVal 0 (.tuple [])) = true := by
    let ⟨s0, s1, t, hVs⟩ := adtOptionShapeV2_inv hShape
    subst hVs
    unfold refsValidInMem
    cases isRefEnumTyV2 (.adtEnum l [.struct_ s0 [], .struct_ s1 [t]]) <;> rfl
  rw [ite_bool_false hG1, ite_bool_false (by rw [hRefVal]; rfl), hRef]
  dsimp only
  unfold writeMemPtrV2 at hWrite
  have hWG : (isUnsizedTy (.adtEnum l vs) ||
      !checkValV2 (.adtVal 0 (.tuple [])) (.adtEnum l vs)) = false := by
    rw [hChk]; rfl
  rw [ite_bool_false hWG] at hWrite
  unfold readMemPtrV2 at hRead
  dsimp only [isUnsizedTy] at hRead
  cases hLay : layoutOfTyV2 (.adtEnum l vs) with
  | none => rw [hLay] at hWrite; cases hWrite
  | some lay =>
    rw [hLay] at hWrite hRead
    dsimp only at hWrite hRead
    dsimp only
    cases hAid : p.allocId with
    | none =>
      rw [hAid] at hWrite hRead
      dsimp only at hWrite hRead
      dsimp only
      cases hBad : (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
          !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0) with
      | true => rw [ite_bool_true hBad] at hWrite; cases hWrite
      | false =>
        rw [ite_bool_false hBad] at hWrite hRead
        rw [ite_bool_false rfl]
        cases hEnc : encodeValV2 profileV2TargetEndian (.adtEnum l vs)
            (.adtVal 0 (.tuple [])) with
        | error k => rw [hEnc] at hWrite; cases hWrite
        | ok bs =>
          rw [hEnc] at hWrite
          cases bs with
          | cons _ _ => cases hWrite
          | nil =>
            cases hWrite
            cases hDec : decodeValV2 profileV2TargetEndian (.adtEnum l vs) [] with
            | error k => rw [hDec] at hRead; cases hRead
            | ok optV =>
              rw [hDec] at hRead
              cases optV with
              | none => cases hRead
              | some dv => cases hRead; rfl
    | some aid =>
      rw [hAid] at hWrite hRead
      dsimp only at hWrite hRead
      dsimp only
      cases hFind : findAllocation aid m.allocations with
      | none => rw [hFind] at hWrite; cases hWrite
      | some a =>
        rw [hFind] at hWrite
        dsimp only at hWrite
        dsimp only
        have hLive : a.live = true := refValidInMem_adtEnum_live hRef hAid hFind
        cases hGw : (Nat.blt 0 lay.size &&
            (!a.live || !Mutability.beq a.mutability .mut)) with
        | true => rw [ite_bool_true hGw] at hWrite; cases hWrite
        | false =>
          rw [ite_bool_false hGw] at hWrite
          have hMutGuard :
              (!a.live || (Nat.blt 0 lay.size &&
                !Mutability.beq a.mutability .mut)) = false := by
            rw [hLive] at hGw
            rw [hLive]
            exact hGw
          rw [ite_bool_false hMutGuard]
          cases hLoad : loadIndirectV2 m (.adtEnum l vs)
              ⟨aid, p.offsetBytes.toNat⟩ with
          | error k => rw [hLoad] at hRead; cases hRead
          | ok optV =>
            rw [hLoad] at hRead
            cases optV with
            | none => cases hRead
            | some dv =>
              dsimp only [isRefTy] at hRead
              cases hRead
              have hNoNestedList :
                  tyListHasNestedHeapHandleV2
                    [.ref .mut (.adtEnum l vs), .adtEnum l vs] = false := by
                change (tyHasHeapHandleV2 (.adtEnum l vs) ||
                  (tyHasNestedHeapHandleV2 (.adtEnum l vs) || false)) = false
                rw [hNoHeap, hNoNested]; rfl
              have hDisj :
                  spansPairwiseDisjoint
                    (valueAccessSpansList m
                      [.ref .mut (.adtEnum l vs), .adtEnum l vs]
                      [.ptr p, .adtVal 0 (.tuple [])]) = true := by
                unfold valueAccessSpansList
                rw [ite_bool_true (by rw [hNoNestedList]; rfl)]
                change spansPairwiseDisjoint
                  (refAccessSpans (.ref .mut (.adtEnum l vs)) (.ptr p) ++
                    (refAccessSpans (.adtEnum l vs) (.adtVal 0 (.tuple [])) ++ [])) =
                  true
                rw [adtOptionShapeV2_refAccessSpans_none hShape]
                unfold refAccessSpans
                rw [hLay, hAid]
                rfl
              dsimp only
              rw [ite_bool_false (by rw [hDisj]; rfl), hWrite]

/-- Direct operational characterization of `.optionIsSome` on a payload-enum
`Option<inner>` reference. -/
theorem execCoreCallOpWithMemOutcome_adtOptionIsSome {m : MemoryState}
    {inner dstTy : MirTy} {reqMut : Mutability} {l : AdtEnumLayout}
    {vs : List MirTy} {p : PtrVal} {i : Nat}
    (hShape : adtOptionShapeV2 inner vs = true)
    (hDst : MirTy.beq dstTy .bool = true)
    (hLoad : loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p = .ok i) :
    execCoreCallOpWithMemOutcome m (.optionIsSome inner)
      [(.ref reqMut (.adtEnum l vs), .ptr p)] dstTy =
      .ok (.bool (Nat.beq i 1)) m := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, execCoreContractOpInfallible]
  rw [ite_bool_false (by rw [hShape, hDst]; rfl), hLoad]
  rfl

/-- Direct operational characterization of `.optionIsNone` on a payload-enum
`Option<inner>` reference. -/
theorem execCoreCallOpWithMemOutcome_adtOptionIsNone {m : MemoryState}
    {inner dstTy : MirTy} {reqMut : Mutability} {l : AdtEnumLayout}
    {vs : List MirTy} {p : PtrVal} {i : Nat}
    (hShape : adtOptionShapeV2 inner vs = true)
    (hDst : MirTy.beq dstTy .bool = true)
    (hLoad : loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p = .ok i) :
    execCoreCallOpWithMemOutcome m (.optionIsNone inner)
      [(.ref reqMut (.adtEnum l vs), .ptr p)] dstTy =
      .ok (.bool (Nat.beq i 0)) m := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, execCoreContractOpInfallible]
  rw [ite_bool_false (by rw [hShape, hDst]; rfl), hLoad]
  rfl

/-- Direct operational characterization of `.optionTake` on a mutable
payload-enum `Option<inner>` reference. -/
theorem execCoreCallOpWithMemOutcome_adtOptionTake {m m' : MemoryState}
    {inner dstTy : MirTy} {l : AdtEnumLayout} {vs : List MirTy} {p : PtrVal}
    {oldVal : Val}
    (hShape : adtOptionShapeV2 inner vs = true)
    (hDst : MirTy.beq dstTy (.adtEnum l vs) = true)
    (hNoOptLay : (layoutOfTyV2 (.option inner)).isSome = false)
    (hRepl : execMemReplace m (.adtEnum l vs) p (.adtVal 0 (.tuple [])) =
      .ok (oldVal, m')) :
    execCoreCallOpWithMemOutcome m (.optionTake inner)
      [(.ref .mut (.adtEnum l vs), .ptr p)] dstTy =
      .ok oldVal m' := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, execCoreContractOpInfallible]
  rw [ite_bool_false (by rw [hShape, hDst, hNoOptLay]; rfl), hRepl]
  rfl

/-- Direct operational characterization of `.optionUnwrap` on `Some(v)` for a
payload-enum `Option<inner>`. -/
theorem execCoreCallOpWithMemOutcome_adtOptionUnwrap_some {m : MemoryState}
    {inner dstTy : MirTy} {l : AdtEnumLayout} {vs : List MirTy} {v : Val}
    (hShape : adtOptionShapeV2 inner vs = true)
    (hDst : MirTy.beq inner dstTy = true)
    (hNoOptLay : (layoutOfTyV2 (.option inner)).isSome = false)
    (hValid : tryPayloadValidV2 m inner v = true)
    (hChk : checkValV2 v inner = true) :
    execCoreCallOpWithMemOutcome m (.optionUnwrap inner)
      [(.adtEnum l vs, .adtVal 1 (.tuple [v]))] dstTy = .ok v m := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome]
  rw [ite_bool_false (by rw [hShape, hDst, hNoOptLay]; rfl)]
  change (if (!tryPayloadValidV2 m inner v || !checkValV2 v inner) = true then
      CoreCallOutcome.fault .undefined else CoreCallOutcome.ok v m) = _
  rw [ite_bool_false (by rw [hValid, hChk]; rfl)]

/-- Direct operational characterization of `.optionUnwrap` panicking on `None`
for a payload-enum `Option<inner>`. -/
theorem execCoreCallOpWithMemOutcome_adtOptionUnwrap_none_panics
    {m : MemoryState} {inner dstTy : MirTy} {l : AdtEnumLayout}
    {vs : List MirTy}
    (hShape : adtOptionShapeV2 inner vs = true)
    (hDst : MirTy.beq inner dstTy = true)
    (hNoOptLay : (layoutOfTyV2 (.option inner)).isSome = false) :
    execCoreCallOpWithMemOutcome m (.optionUnwrap inner)
      [(.adtEnum l vs, .adtVal 0 (.tuple []))] dstTy = .panicked := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome]
  rw [ite_bool_false (by rw [hShape, hDst, hNoOptLay]; rfl)]
  rfl

/-- Vtable-aware characterization of `.optionUnwrap` on `Some(v)` for a
payload-enum `Option<inner>`. Without `dyn` in `inner` the call reduces to
`execCoreCallOpWithMemOutcome` and needs `tryPayloadValidV2`; with `dyn` it
needs the vtable-aware reference and span checks. -/
theorem execCoreCallOpWithVTablesOutcome_adtOptionUnwrap_some
    {vtables : List VTableDesc} {m : MemoryState} {inner dstTy : MirTy}
    {l : AdtEnumLayout} {vs : List MirTy} {v : Val}
    (hShape : adtOptionShapeV2 inner vs = true)
    (hDst : MirTy.beq inner dstTy = true)
    (hNoOptLay : (layoutOfTyV2 (.option inner)).isSome = false)
    (hValid : tyHasDynV2 inner = false → tryPayloadValidV2 m inner v = true)
    (hRefs : tyHasDynV2 inner = true →
      refsValidInMemWithVTables vtables m inner v = true)
    (hDisj : tyHasDynV2 inner = true → spansPairwiseDisjoint
      (valueAccessSpansWithVTables vtables m inner v) = true)
    (hChk : checkValV2 v inner = true) :
    execCoreCallOpWithVTablesOutcome vtables m (.optionUnwrap inner)
      [(.adtEnum l vs, .adtVal 1 (.tuple [v]))] dstTy = .ok v m := by
  dsimp only [execCoreCallOpWithVTablesOutcome]
  cases hDyn : tyHasDynV2 inner with
  | false =>
    rw [ite_bool_true (by rfl)]
    exact execCoreCallOpWithMemOutcome_adtOptionUnwrap_some
      hShape hDst hNoOptLay (hValid hDyn) hChk
  | true =>
    rw [ite_bool_false (by rfl)]
    dsimp only [execCoreContractOpWithVTablesOutcome]
    rw [ite_bool_false (by rw [hDyn]; rfl)]
    rw [ite_bool_false (by rw [hShape, hDst, hNoOptLay]; rfl)]
    change (if (!refsValidInMemWithVTables vtables m inner v ||
        !spansPairwiseDisjoint (valueAccessSpansWithVTables vtables m inner v) ||
        !checkValV2 v inner) = true then
      CoreCallOutcome.fault .undefined else CoreCallOutcome.ok v m) = _
    rw [ite_bool_false (by rw [hRefs hDyn, hDisj hDyn, hChk]; rfl)]

/-- Vtable-aware characterization of `.optionUnwrap` panicking on `None` for a
payload-enum `Option<inner>`. -/
theorem execCoreCallOpWithVTablesOutcome_adtOptionUnwrap_none_panics
    {vtables : List VTableDesc} {m : MemoryState} {inner dstTy : MirTy}
    {l : AdtEnumLayout} {vs : List MirTy}
    (hShape : adtOptionShapeV2 inner vs = true)
    (hDst : MirTy.beq inner dstTy = true)
    (hNoOptLay : (layoutOfTyV2 (.option inner)).isSome = false) :
    execCoreCallOpWithVTablesOutcome vtables m (.optionUnwrap inner)
      [(.adtEnum l vs, .adtVal 0 (.tuple []))] dstTy = .panicked := by
  dsimp only [execCoreCallOpWithVTablesOutcome]
  cases hDyn : tyHasDynV2 inner with
  | false =>
    rw [ite_bool_true (by rfl)]
    exact execCoreCallOpWithMemOutcome_adtOptionUnwrap_none_panics
      hShape hDst hNoOptLay
  | true =>
    rw [ite_bool_false (by rfl)]
    dsimp only [execCoreContractOpWithVTablesOutcome]
    rw [ite_bool_false (by rw [hDyn]; rfl)]
    rw [ite_bool_false (by rw [hShape, hDst, hNoOptLay]; rfl)]
    rfl

private theorem adtOptionPred_eval_sound {args : List Val} {base : MemoryState}
    {m : SymMemV2} {memState : MemoryState} {reqMut : Mutability}
    {l : AdtEnumLayout} {vs : List MirTy} {ptrSv : SymValV2}
    {s0 s1 : ScalarVal} {resVal : Val} {wantSome : Bool}
    (hMem : m.evalFrom args base = some memState)
    (hDiscrs : adtOptionDiscrs? l = some (s0, s1))
    (hObs : symObligationsHoldV2From args base
      [.reborrowValid m reqMut (.adtEnum l vs) ptrSv])
    (hEv : (SymValV2.binOp .eq
      (.discriminant (.adtEnum l vs) (.int l.discrWidth l.discrSigned)
        (.load m ptrSv (.adtEnum l vs)))
      (.conc (.scalar (if wantSome then s1 else s0)))).evalFrom args base =
      some resVal) :
    ∃ p i,
      ptrSv.evalFrom args base = some (.ptr p) ∧
      loadAdtRefVariantV2 memState reqMut (.adtEnum l vs) p = .ok i ∧
      resVal = .bool (if wantSome then Nat.beq i 1 else Nat.beq i 0) := by
  let ⟨⟨ms0, v0, hM0, hEvP, hRefOk⟩, _⟩ := hObs
  rw [hMem] at hM0; cases hM0
  let ⟨p, hV0⟩ := refValidInMem_adtEnum_ptr hRefOk
  subst hV0
  rw [SymValV2.evalFrom_binOp, SymValV2.evalFrom_discriminant,
    SymValV2.evalFrom_load, SymValV2.evalFrom_conc, hMem, hEvP] at hEv
  dsimp only [valLoadMem?] at hEv
  cases hRead : readMemPtrV2 memState (.adtEnum l vs) p with
  | error _ => rw [hRead] at hEv; cases hEv
  | ok lv =>
    rw [hRead] at hEv; dsimp only at hEv
    dsimp only [valDiscriminant?, evalAdtDiscriminantOfVal] at hEv
    rw [ite_bool_false (by rw [mirTy_beq_refl]; rfl)] at hEv
    cases lv with
    | adtVal i pay =>
      dsimp only at hEv
      unfold adtOptionDiscrs? at hDiscrs
      cases hList : l.discriminants with
      | nil => rw [hList] at hDiscrs; cases hDiscrs
      | cons d0 r1 =>
        cases r1 with
        | nil => rw [hList] at hDiscrs; cases hDiscrs
        | cons d1 r2 =>
          cases r2 with
          | cons _ _ => rw [hList] at hDiscrs; cases hDiscrs
          | nil =>
            rw [hList] at hDiscrs hEv
            dsimp only at hDiscrs
            cases hNeq : ((decodeScalar
                ⟨l.discrWidth, l.discrSigned,
                  truncateBits l.discrWidth (BitVec.ofNat 128 d0)⟩ ==
                decodeScalar
                ⟨l.discrWidth, l.discrSigned,
                  truncateBits l.discrWidth (BitVec.ofNat 128 d1)⟩) ||
              (decodeScalar
                ⟨l.discrWidth, l.discrSigned,
                  truncateBits l.discrWidth (BitVec.ofNat 128 d1)⟩ ==
                decodeScalar
                ⟨l.discrWidth, l.discrSigned,
                  truncateBits l.discrWidth (BitVec.ofNat 128 d0)⟩)) with
            | true => rw [ite_bool_true hNeq] at hDiscrs; cases hDiscrs
            | false =>
              rw [ite_bool_false hNeq] at hDiscrs
              injection hDiscrs with hPair
              injection hPair with hS0 hS1
              subst hS0; subst hS1
              let ⟨hNeq01, hNeq10⟩ := bool_or_eq_false hNeq
              have hLoadVar := loadAdtRefVariantV2_of_readMemPtrV2 hRefOk hRead
              have hTypeEq :
                  (!(IntWidth.beq l.discrWidth l.discrWidth &&
                    (l.discrSigned == l.discrSigned))) = false := by
                rw [intWidth_beq_refl, bool_beq_self]; rfl
              cases i with
              | zero =>
                cases wantSome with
                | true =>
                  dsimp only [ite_true_eq_true, ite_false_eq_true,
                    Trusted.MirSemantics.getElem?, valBinOp?, evalBinOp] at hEv
                  rw [ite_bool_false (rfl : BinOp.isShift .eq = false),
                    ite_bool_false hTypeEq, hNeq01] at hEv
                  cases hEv
                  exact ⟨p, 0, hEvP, hLoadVar, rfl⟩
                | false =>
                  dsimp only [ite_true_eq_true, ite_false_eq_true,
                    Trusted.MirSemantics.getElem?, valBinOp?, evalBinOp] at hEv
                  rw [ite_bool_false (rfl : BinOp.isShift .eq = false),
                    ite_bool_false hTypeEq, int_beq_self] at hEv
                  cases hEv
                  exact ⟨p, 0, hEvP, hLoadVar, rfl⟩
              | succ j =>
                cases j with
                | zero =>
                  cases wantSome with
                  | true =>
                    dsimp only [ite_true_eq_true, ite_false_eq_true,
                      Trusted.MirSemantics.getElem?, valBinOp?, evalBinOp] at hEv
                    rw [ite_bool_false (rfl : BinOp.isShift .eq = false),
                      ite_bool_false hTypeEq, int_beq_self] at hEv
                    cases hEv
                    exact ⟨p, 1, hEvP, hLoadVar, rfl⟩
                  | false =>
                    dsimp only [ite_true_eq_true, ite_false_eq_true,
                      Trusted.MirSemantics.getElem?, valBinOp?, evalBinOp] at hEv
                    rw [ite_bool_false (rfl : BinOp.isShift .eq = false),
                      ite_bool_false hTypeEq, hNeq10] at hEv
                    cases hEv
                    exact ⟨p, 1, hEvP, hLoadVar, rfl⟩
                | succ _ =>
                  dsimp only [Trusted.MirSemantics.getElem?] at hEv
                  cases hEv
    | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
    | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _ | ordering _
    | unit | enumVal _ _ | tuple _ | array _ | dynPtr _ _ | dynMeta _
    | bytes _ => cases hEv

/-- Soundness of `symEvalAdtOptionCoreCallV2` for payload-enum (`.adtEnum`)
`Option::{is_some, is_none, take, unwrap}` calls against
`execCoreCallOpWithMemOutcome`. -/
theorem symEvalAdtOptionCoreCallV2_sound {args : List Val} {base : MemoryState}
    {m : SymMemV2} {memState : MemoryState} {op : CoreCallOp}
    {typedArgs : List (MirTy × SymValV2)} {dstTy : MirTy}
    {resSv : SymValV2} {nextMem : SymMemV2} {callObs : List SymObligationV2}
    {resVal : Val} {memNext : MemoryState}
    (hMem : m.evalFrom args base = some memState)
    (hCore : symEvalAdtOptionCoreCallV2 m op typedArgs dstTy =
      some (resSv, nextMem, callObs))
    (hObs : symObligationsHoldV2From args base callObs)
    (hEv : resSv.evalFrom args base = some resVal)
    (hMemNext : nextMem.evalFrom args base = some memNext) :
    isSymSupportedAdtOptionCoreCallV2 op = true ∧
    ∃ vs, evalSymValsV2From args base (typedArgs.map Prod.snd) = some vs ∧
      ∀ typedVals,
        argValues typedVals = vs →
        typedVals.map Prod.fst = typedArgs.map Prod.fst →
        execCoreCallOpWithMemOutcome memState op typedVals dstTy =
          .ok resVal memNext := by
  cases op with
  | optionIsSome inner =>
    dsimp only [symEvalAdtOptionCoreCallV2] at hCore
    cases typedArgs with
    | nil => cases hCore
    | cons pa rest =>
      cases rest with
      | cons _ _ => cases hCore
      | nil =>
        let (argTy, ptrSv) := pa
        cases argTy with
        | ref reqMut pt =>
          dsimp only [asRefTy?] at hCore
          cases pt with
          | adtEnum l vs =>
            dsimp only [asAdtEnumTy?] at hCore
            cases hCond : (adtOptionShapeV2 inner vs && symMirTyEq dstTy .bool) with
            | false => rw [hCond, ite_bool_false rfl] at hCore; cases hCore
            | true =>
              rw [hCond, ite_bool_true rfl] at hCore
              cases hDiscrs : adtOptionDiscrs? l with
              | none => rw [hDiscrs] at hCore; cases hCore
              | some pair =>
                cases pair with
                | mk s0 s1 =>
                  rw [hDiscrs] at hCore; cases hCore
                  rw [hMem] at hMemNext; cases hMemNext
                  have hShape : adtOptionShapeV2 inner vs = true :=
                    symBoolAndLeft hCond
                  have hDst : MirTy.beq dstTy .bool = true :=
                    symMirTyEq_mirTyBeq (symBoolAndRight hCond)
                  let ⟨p, i, hEvP, hLoadVar, hRes⟩ :=
                    adtOptionPred_eval_sound (wantSome := true) hMem hDiscrs hObs hEv
                  subst hRes
                  refine ⟨rfl, [.ptr p], ?_, ?_⟩
                  · change (match ptrSv.evalFrom args base with
                      | none => none
                      | some vh => some [vh]) = some [.ptr p]
                    rw [hEvP]
                  · intro typedVals hArgVs hTys
                    cases typedVals with
                    | nil => cases hArgVs
                    | cons tv restT =>
                      cases restT with
                      | cons _ _ => injection hArgVs with _ hR; cases hR
                      | nil =>
                        cases tv with
                        | mk t0 v0 =>
                          injection hArgVs with hV0 _
                          injection hTys with hT0 _
                          subst hV0; subst hT0
                          exact execCoreCallOpWithMemOutcome_adtOptionIsSome
                            hShape hDst hLoadVar
          | bool | int _ _ | unit | never | char | str | ordering | enum _
          | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _
          | box _ | rangeTo _ | rangeFrom _ | range _ | option _
          | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _
          | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _
          | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
            cases hCore
        | bool | int _ _ | unit | never | char | str | ordering | enum _
        | tuple _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
        | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
        | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _
        | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _
        | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
          cases hCore
  | optionIsNone inner =>
    dsimp only [symEvalAdtOptionCoreCallV2] at hCore
    cases typedArgs with
    | nil => cases hCore
    | cons pa rest =>
      cases rest with
      | cons _ _ => cases hCore
      | nil =>
        let (argTy, ptrSv) := pa
        cases argTy with
        | ref reqMut pt =>
          dsimp only [asRefTy?] at hCore
          cases pt with
          | adtEnum l vs =>
            dsimp only [asAdtEnumTy?] at hCore
            cases hCond : (adtOptionShapeV2 inner vs && symMirTyEq dstTy .bool) with
            | false => rw [hCond, ite_bool_false rfl] at hCore; cases hCore
            | true =>
              rw [hCond, ite_bool_true rfl] at hCore
              cases hDiscrs : adtOptionDiscrs? l with
              | none => rw [hDiscrs] at hCore; cases hCore
              | some pair =>
                cases pair with
                | mk s0 s1 =>
                  rw [hDiscrs] at hCore; cases hCore
                  rw [hMem] at hMemNext; cases hMemNext
                  have hShape : adtOptionShapeV2 inner vs = true :=
                    symBoolAndLeft hCond
                  have hDst : MirTy.beq dstTy .bool = true :=
                    symMirTyEq_mirTyBeq (symBoolAndRight hCond)
                  let ⟨p, i, hEvP, hLoadVar, hRes⟩ :=
                    adtOptionPred_eval_sound (wantSome := false) hMem hDiscrs hObs hEv
                  subst hRes
                  refine ⟨rfl, [.ptr p], ?_, ?_⟩
                  · change (match ptrSv.evalFrom args base with
                      | none => none
                      | some vh => some [vh]) = some [.ptr p]
                    rw [hEvP]
                  · intro typedVals hArgVs hTys
                    cases typedVals with
                    | nil => cases hArgVs
                    | cons tv restT =>
                      cases restT with
                      | cons _ _ => injection hArgVs with _ hR; cases hR
                      | nil =>
                        cases tv with
                        | mk t0 v0 =>
                          injection hArgVs with hV0 _
                          injection hTys with hT0 _
                          subst hV0; subst hT0
                          exact execCoreCallOpWithMemOutcome_adtOptionIsNone
                            hShape hDst hLoadVar
          | bool | int _ _ | unit | never | char | str | ordering | enum _
          | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _
          | box _ | rangeTo _ | rangeFrom _ | range _ | option _
          | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _
          | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _
          | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
            cases hCore
        | bool | int _ _ | unit | never | char | str | ordering | enum _
        | tuple _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
        | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
        | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _
        | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _
        | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
          cases hCore
  | optionTake inner =>
    dsimp only [symEvalAdtOptionCoreCallV2] at hCore
    cases typedArgs with
    | nil => cases hCore
    | cons pa rest =>
      cases rest with
      | cons _ _ => cases hCore
      | nil =>
        let (argTy, ptrSv) := pa
        cases argTy with
        | ref reqMut pt =>
          dsimp only [asRefTy?] at hCore
          cases reqMut with
          | shared => cases hCore
          | «mut» =>
            cases pt with
            | adtEnum l vs =>
              dsimp only [asAdtEnumTy?] at hCore
              cases hCond : (adtOptionShapeV2 inner vs &&
                  symMirTyEq dstTy (.adtEnum l vs) &&
                  (layoutOfTyV2 (.option inner)).isNone &&
                  isSizedNoRefV2Ty (.adtEnum l vs) &&
                  !tyHasRefV2 (.adtEnum l vs) &&
                  !tyHasHeapHandleV2 (.adtEnum l vs) &&
                  !tyHasNestedHeapHandleV2 (.adtEnum l vs)) with
              | false => rw [hCond, ite_bool_false rfl] at hCore; cases hCore
              | true =>
                rw [hCond, ite_bool_true rfl] at hCore; cases hCore
                have hC6 := symBoolAndLeft hCond
                have hNoNested := bool_not_true_eq_false (symBoolAndRight hCond)
                have hC5 := symBoolAndLeft hC6
                have hNoHeap := bool_not_true_eq_false (symBoolAndRight hC6)
                have hC4 := symBoolAndLeft hC5
                have hNoRef := bool_not_true_eq_false (symBoolAndRight hC5)
                have hC3 := symBoolAndLeft hC4
                have hSized := symBoolAndRight hC4
                have hC2 := symBoolAndLeft hC3
                have hNoOptLay :=
                  option_isSome_eq_false_of_isNone (symBoolAndRight hC3)
                have hShape := symBoolAndLeft hC2
                have hDst := symMirTyEq_mirTyBeq (symBoolAndRight hC2)
                let ⟨⟨ms0, v0, hM0, hEvP0, hRefOk⟩,
                  ⟨ms1, pv, nv, mw, hM1, hEvP1, hEvN, hChkN, hWriteW⟩, _⟩ := hObs
                rw [hMem] at hM0; cases hM0
                rw [hMem] at hM1; cases hM1
                rw [hEvP1] at hEvP0; cases hEvP0
                rw [SymValV2.evalFrom_conc] at hEvN; cases hEvN
                rw [SymValV2.evalFrom_load, hMem, hEvP1] at hEv
                dsimp only [valLoadMem?] at hEv
                cases hRead : readMemPtrV2 memState (.adtEnum l vs) pv with
                | error _ => rw [hRead] at hEv; cases hEv
                | ok rv =>
                  rw [hRead] at hEv; cases hEv
                  rw [SymMemV2.evalFrom_store, hMem, hEvP1,
                    SymValV2.evalFrom_conc] at hMemNext
                  dsimp only [valStoreMem?] at hMemNext
                  rw [hWriteW] at hMemNext; cases hMemNext
                  have hRepl := execMemReplace_adtOptionNone_of_read_write
                    hShape hSized hNoRef hNoHeap hNoNested hRefOk hRead
                    hChkN hWriteW
                  refine ⟨rfl, [.ptr pv], ?_, ?_⟩
                  · change (match ptrSv.evalFrom args base with
                      | none => none
                      | some vh => some [vh]) = some [.ptr pv]
                    rw [hEvP1]
                  · intro typedVals hArgVs hTys
                    cases typedVals with
                    | nil => cases hArgVs
                    | cons tv restT =>
                      cases restT with
                      | cons _ _ => injection hArgVs with _ hR; cases hR
                      | nil =>
                        cases tv with
                        | mk t0 v0 =>
                          injection hArgVs with hV0 _
                          injection hTys with hT0 _
                          subst hV0; subst hT0
                          exact execCoreCallOpWithMemOutcome_adtOptionTake
                            hShape hDst hNoOptLay hRepl
            | bool | int _ _ | unit | never | char | str | ordering | enum _
            | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _
            | box _ | rangeTo _ | rangeFrom _ | range _ | option _
            | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _
            | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _
            | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
              cases hCore
        | bool | int _ _ | unit | never | char | str | ordering | enum _
        | tuple _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
        | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
        | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _
        | dynTrait _ | dynMetadata _ | adtEnum _ _ | fmtFormatter | fnDef _
        | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
          cases hCore
  | optionUnwrap inner =>
    dsimp only [symEvalAdtOptionCoreCallV2] at hCore
    cases typedArgs with
    | nil => cases hCore
    | cons pa rest =>
      cases rest with
      | cons _ _ => cases hCore
      | nil =>
        let (argTy, optSv) := pa
        cases argTy with
        | adtEnum l vs =>
          dsimp only [asAdtEnumTy?] at hCore
          cases optSv with
          | conc cv =>
            cases cv with
            | adtVal idx pay =>
              cases idx with
              | zero => cases hCore
              | succ idx1 =>
                cases idx1 with
                | succ _ => cases hCore
                | zero =>
                  cases pay with
                  | tuple elems =>
                    cases elems with
                    | nil => cases hCore
                    | cons v restE =>
                      cases restE with
                      | cons _ _ => cases hCore
                      | nil =>
                        dsimp only [asSymAdtOptionSome?] at hCore
                        cases hCond : (adtOptionShapeV2 inner vs &&
                            symMirTyEq inner dstTy &&
                            (layoutOfTyV2 (.option inner)).isNone &&
                            !tyHasDynV2 inner &&
                            !tyHasNestedHeapHandleV2 inner &&
                            spansPairwiseDisjoint (refAccessSpans inner v)) with
                        | false => rw [hCond, ite_bool_false rfl] at hCore; cases hCore
                        | true =>
                          rw [hCond, ite_bool_true rfl] at hCore; cases hCore
                          rw [hMem] at hMemNext; cases hMemNext
                          rw [SymValV2.evalFrom_conc] at hEv
                          injection hEv with hRes; subst hRes
                          have hC5 := symBoolAndLeft hCond
                          have hDisjRef := symBoolAndRight hCond
                          have hC4 := symBoolAndLeft hC5
                          have hNoNested :=
                            bool_not_true_eq_false (symBoolAndRight hC5)
                          have hC3 := symBoolAndLeft hC4
                          have hC2 := symBoolAndLeft hC3
                          have hNoOptLay :=
                            option_isSome_eq_false_of_isNone (symBoolAndRight hC3)
                          have hShape := symBoolAndLeft hC2
                          have hDst := symMirTyEq_mirTyBeq (symBoolAndRight hC2)
                          let ⟨⟨ms0, v0, hM0, hEv0, hRefs⟩,
                            ⟨v1, hEv1, hChk⟩, _⟩ := hObs
                          rw [hMem] at hM0; cases hM0
                          rw [SymValV2.evalFrom_conc] at hEv0
                          injection hEv0 with hV0; subst hV0
                          rw [SymValV2.evalFrom_conc] at hEv1
                          injection hEv1 with hV1; subst hV1
                          have hTry : tryPayloadValidV2 memState inner v = true := by
                            unfold tryPayloadValidV2 valueAccessSpans
                            rw [ite_bool_true (by rw [hNoNested]; rfl),
                              hRefs, hDisjRef]
                            rfl
                          refine ⟨rfl, [.adtVal 1 (.tuple [v])], rfl, ?_⟩
                          intro typedVals hArgVs hTys
                          cases typedVals with
                          | nil => cases hArgVs
                          | cons tv restT =>
                            cases restT with
                            | cons _ _ => injection hArgVs with _ hR; cases hR
                            | nil =>
                              cases tv with
                              | mk t0 v0 =>
                                injection hArgVs with hV0 _
                                injection hTys with hT0 _
                                subst hV0; subst hT0
                                exact execCoreCallOpWithMemOutcome_adtOptionUnwrap_some
                                  hShape hDst hNoOptLay hTry hChk
                  | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _
                  | boxPtr _ _ | rangeTo _ | rangeFrom _ | range _ _
                  | optionVal _ | char _ | ordering _ | unit | enumVal _ _
                  | array _ | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ =>
                    cases hCore
            | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _
            | boxPtr _ _ | rangeTo _ | rangeFrom _ | range _ _ | optionVal _
            | char _ | ordering _ | unit | enumVal _ _ | tuple _ | array _
            | dynPtr _ _ | dynMeta _ | bytes _ => cases hCore
          | arg _ | boolNot _ | unOp _ _ | binOp _ _ _ | intCast _ _
          | projField _ _ | projIndex _ _ _ | intToBytes _ _ _ _
          | intFromBytes _ _ _ _ | tuple _ | structVal _ _ | array _
          | ptrAdd _ _ _ _ | load _ _ _ | ptrToPtr _ _ _ | sliceLen _
          | sliceConstElemPtr _ _ _ _ _ _ | sliceDynElemPtr _ _ _ _
          | discriminant _ _ _ => cases hCore
        | bool | int _ _ | unit | never | char | str | ordering | enum _
        | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _
        | box _ | rangeTo _ | rangeFrom _ | range _ | option _
        | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | float _
        | simd _ _ _ | dynTrait _ | dynMetadata _ | fmtFormatter | fnDef _
        | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | unsupported =>
          cases hCore
  | sliceLen | sliceGetUncheckedRangeTo | sliceGetUncheckedRangeFrom
  | sliceGetUncheckedRange | sliceGetUncheckedIndex | sliceIndexRange _ _
  | sliceIndexRangeFrom _ _ | sliceIsEmpty _ | sliceSplitAt _ _
  | numIsMultipleOf _ _ | numNextMultipleOf _ _ | numDivCeil _ _
  | numCheckedAdd _ _ | numCheckedMul _ _ | numCheckedSub _ _
  | numCheckedShl _ _ | numSaturatingAdd _ _ | numSaturatingSub _ _
  | numSaturatingMul _ _ | numWrappingShl _ _
  | numWrappingShr _ _ | numRotateLeft _ _ | numRotateRight _ _
  | numLeadingZeros _ _ | numCountOnes _ _
  | numTrailingZeros _ _ | numCountZeros _ _ | numSwapBytes _ _
  | numReverseBits _ _ | numToLe _ _ | numFromLe _ _ | numToBe _ _
  | numFromBe _ _ | numNextPowerOfTwo _ _ | numOverflowingAdd _ _
  | numOverflowingSub _ _ | numOverflowingMul _ _ | cmpMin _ _ | cmpMax _ _
  | memReplace _ | memZeroed _ | memSizeOfVal _ | memAlignOfVal _
  | memSizeOf _ | cmpClamp _ _ | memSwap _
  | manuallyDropNew _ | manuallyDropIntoInner _ | manuallyDropDeref _ _
  | strAsBytes | ptrCast _ | tryBranchResult _ _ | tryBranchOption _
  | fromResidualResult _ _ | fromResidualOption _
  | defaultVal _ | refIntPartialEq _ _ _ | refIntOrdCmp _ _
  | unitPartialEq _ | scalarClone _
  | ptrAdd _ _ | ptrIsNull _ _ | ptrIsAligned _ _ | ptrReadUnaligned _ _
  | ptrOffset _ _ | ptrSub _ _ | ptrWrappingOffset _ _
  | ptrWrappingAdd _ _ | ptrWrappingSub _ _ | ptrByteOffset _ _
  | ptrByteAdd _ _ | ptrByteSub _ _ | ptrWrappingByteOffset _ _
  | ptrWrappingByteAdd _ _ | ptrWrappingByteSub _ _
  | ptrNull _ _ | ptrSliceFromRawParts _ _ | fmtWriteStr
  | simdSplat _ | simdFromArray _ | simdToArray _
  | ptrWriteUnaligned _ | ptrCopyNonoverlapping _ _
  | ptrCopyFromNonoverlapping _ | nonNullNewUnchecked _
  | ptrRead _ _ | ptrWrite _ | ptrCopy _ _ | ptrCopyFrom _ | ptrSwap _
  | sliceAsPtr _ | sliceAsMutPtr _ | sliceFromRawParts _
  | sliceFromRawPartsMut _ | usizeUncheckedSub | arrayEq _ _
  | intToLeBytes _ _ | intFromLeBytes _ _ | intToBeBytes _ _
  | intFromBeBytes _ _ | intToNeBytes _ _ | intFromNeBytes _ _
  | panicAbort | vecNew _ | vecWithCapacity _ | vecLen | vecPush
  | vecResize | vecExtendFromSlice | vecIndex | vecIndexMut | vecDeref
  | vecDerefMut | vecReserve | boxFromVec | boxDeref | boxDerefMut
  | boxClone | boxNew _ | partialEqNe _
  | numIsPowerOfTwo _ | nonZeroGet _ _ | nonZeroNew _ _
  | nonZeroNewUnchecked _ _
  | unsafeCellNew _ | unsafeCellGet _ | unsafeCellRawGet _
  | unsafeCellGetMut _ | unsafeCellIntoInner _
  | atomicNew _ | atomicLoad _ | atomicStore _ | atomicSwap _
  | atomicCompareExchange _ | atomicCompareExchangeWeak _
  | atomicFetchAdd _ | atomicFetchSub _ | atomicFetchAnd _
  | atomicFetchOr _ | atomicFetchXor _ | atomicFetchMax _
  | atomicFetchMin _ | atomicAsPtr _ | atomicGetMut _ | atomicIntoInner _
  | atomicFence | atomicCompilerFence | spinLoop
  | resultIsOk _ _ | resultIsErr _ _
  | cellNew _ | cellAsPtr _ | cellGet _ | cellSet _
  | cellReplace _ | cellGetMut _ | cellIntoInner _ => cases hCore

end Anneal.MirSymExec.V2

end
