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
  | .sliceIndexRangeTo _ _ => false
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
  | .maybeUninitUninit _ => false
  | .maybeUninitNew _ => false
  | .maybeUninitZeroed _ => false
  | .maybeUninitWrite _ => false
  | .maybeUninitAsPtr _ => false
  | .maybeUninitAsMutPtr _ => false
  | .maybeUninitAssumeInit _ => false
  | .maybeUninitAssumeInitRead _ => false
  | .maybeUninitAssumeInitRef _ => false
  | .maybeUninitAssumeInitMut _ => false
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
  | .ptrWriteBytes _ => false
  | .ptrCastMut _ => false
  | .ptrCastConst _ => false
  | .nonNullDangling _ => false
  | .rawPtrEq _ => false
  | .sliceAsPtr _ => false
  | .sliceAsMutPtr _ => false
  | .sliceFromRawParts _ => false
  | .sliceFromRawPartsMut _ => false
  | .usizeUncheckedSub => false
  | .sliceCopyFromSlice _ => false
  | .sliceCopyWithin _ => false
  | .sliceFill _ => false
  | .memTake _ => false
  | .memAlignOf _ => false
  | .memForget _ => false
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
  | .intFromWiden _ _ _ _ => false
  | .rangeInclusiveNew _ => false
  | .strAsPtr => false
  | .arrayCopyClone _ _ => false
  | .strTrimEndMatchesChar => false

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
  | sliceIndexRangeTo _ _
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
  | ptrWriteBytes _ | ptrCastMut _ | ptrCastConst _ | nonNullDangling _
  | rawPtrEq _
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
  | sliceCopyFromSlice _ | sliceCopyWithin _ | sliceFill _ | memTake _
  | memAlignOf _ | memForget _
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
  | cellReplace _ | cellGetMut _ | cellIntoInner _
  | maybeUninitUninit _ | maybeUninitNew _ | maybeUninitZeroed _
  | maybeUninitWrite _ | maybeUninitAsPtr _ | maybeUninitAsMutPtr _
  | maybeUninitAssumeInit _ | maybeUninitAssumeInitRead _
  | maybeUninitAssumeInitRef _ | maybeUninitAssumeInitMut _ => cases hCore
  | intFromWiden _ _ _ _ | rangeInclusiveNew _ | strAsPtr | arrayCopyClone _ _
  | strTrimEndMatchesChar => cases hCore

end Anneal.MirSymExec.V2

end
