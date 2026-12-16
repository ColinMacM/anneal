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
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec.AstHelpers
public import Anneal.MirSymExec.V2.Exec.OpsAndCoreCalls

public section

/-!
# Symbolic Operand & Rvalue Evaluators (`Anneal.MirSymExec.V2.Exec.Eval`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) dereference-place resolution, operand evaluation,
`ptrToPtr` cast admission, and `symEvalRvalueWithTreesV2` over `BinTree`
locals and `SymMemV2`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.SccSharding

/-- Resolve a dereference place `p.projection = .deref :: rest` into its
effective pointee address `SymValV2` and pointee type, returning
`some (ptrSv, elemTy, isSliceElem, obs)`. Supports `[.deref]`,
`[.deref, .constantIndex ...]`, and `[.deref, .index idxLid]`. -/
@[expose] noncomputable def symResolveDerefPlaceV2 (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (mem : SymMemV2) (p : Place) :
    Option (SymValV2 × MirTy × Bool × List SymObligationV2) :=
  match p.projection with
  | [] => none
  | hd :: rest =>
    match hd with
    | .deref =>
      match binTreeGet? localsT p.localId with
      | none => none
      | some baseTy =>
        match binTreeGet? slotsT p.localId with
        | some (.val ptrSv) =>
          match asPtrOrRefTy? baseTy with
          | none => none
          | some (_, _, pt) =>
            match rest with
            | [] =>
              if !isUnsizedTy pt && (layoutOfTyV2 pt).isSome then
                some (ptrSv, pt, false, [])
              else none
            | elemProj :: tail =>
              match tail with
              | _ :: _ => none
              | [] =>
                match asSliceTy? pt with
                | none => none
                | some elemTy =>
                  if isUnsizedTy elemTy || isRefTy elemTy ||
                      (layoutOfTyV2 elemTy).isNone then
                    none
                  else
                    match elemProj with
                    | .constantIndex off minLen fromEnd =>
                      let elemPtr :=
                        SymValV2.sliceConstElemPtr mem elemTy ptrSv off minLen fromEnd
                      some (elemPtr, elemTy, true,
                        [.sliceConstElemValid mem elemTy ptrSv off minLen fromEnd])
                    | .index idxLid =>
                      match binTreeGet? localsT idxLid with
                      | none => none
                      | some idxTy =>
                        match idxTy with
                        | .int iw is =>
                          match iw with
                          | .isize =>
                            match is with
                            | true => none
                            | false =>
                              match binTreeGet? slotsT idxLid with
                              | some (.val idxSv) =>
                                let elemPtr := SymValV2.sliceDynElemPtr mem elemTy ptrSv idxSv
                                some (elemPtr, elemTy, true,
                                  [.sliceDynElemValid mem elemTy ptrSv idxSv])
                              | none | some .dead | some (.uninit _)
                              | some (.partialTuple _) => none
                          | .i8 | .i16 | .i32 | .i64 | .i128 => none
                        | .bool | .unit | .never | .char | .str | .ordering
                        | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .slice _
                        | .array _ _ | .vec _ | .box _ | .rangeTo _ | .rangeFrom _
                        | .range _ | .option _ | .struct_ _ _ | .recAdt _ _
                        | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
                    | .deref => none
                    | .field _ _ => none
                    | .subslice _ _ _ => none
                    | .downcast _ => none
                    | .unsupported => none
        | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    | .field _ _ => none
    | .constantIndex _ _ _ => none
    | .subslice _ _ _ => none
    | .downcast _ => none
    | .index _ => none
    | .unsupported => none

/-- Evaluate a single operand symbolically on `BinTree` locals + `SymMemV2`
memory (`0` `._unsafe_rec`, `0` `_sparseCasesOn`). -/
@[expose] noncomputable def symEvalOperandWithTreesV2
    (localsT : BinTree MirTy) (slotsT : BinTree SymSlotV2) (mem : SymMemV2) :
    Operand → Option (MirTy × SymValV2 × BinTree SymSlotV2 × List SymObligationV2)
  | .constant c =>
    match evalSymConstV2 c with
    | some v => some (c.ty, .conc v, slotsT, [])
    | none => none
  | .copy p =>
    match p.projection with
    | [] =>
      match binTreeGet? localsT p.localId with
      | none => none
      | some ty =>
        match binTreeGet? slotsT p.localId with
        | some (.val sv) =>
          if isSupportedV2LocalTy ty then some (ty, sv, slotsT, []) else none
        | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    | proj :: rest =>
      let nonDeref :=
        match binTreeGet? localsT p.localId with
        | none => none
        | some baseTy =>
          match binTreeGet? slotsT p.localId with
          | some (.val sv0) =>
            match symProjectValV2 baseTy sv0 (proj :: rest) with
            | some (leafTy, leafSv) => some (leafTy, leafSv, slotsT, [])
            | none => none
          | some (.partialTuple fs) =>
            match asFieldProj? proj with
            | none => none
            | some (idx, fTy) =>
              match rest with
              | _ :: _ => none
              | [] =>
                match asTupleFields? baseTy with
                | none => none
                | some ts =>
                  match symGetElem? ts idx with
                  | none => none
                  | some elemTy =>
                    match symGetElem? fs idx with
                    | some (some elemSv) =>
                      if symMirTyEq elemTy fTy then
                        some (elemTy, elemSv, slotsT, [])
                      else none
                    | none | some none => none
          | none | some .dead | some (.uninit _) => none
      match proj with
      | .deref =>
        match symResolveDerefPlaceV2 localsT slotsT mem ⟨p.localId, .deref :: rest⟩ with
        | none => none
        | some (ptrSv, pt, _, ptrObs) =>
          some (pt, .load mem ptrSv pt, slotsT,
            appendObs ptrObs [.readable mem ptrSv pt])
      | .field _ _ => nonDeref
      | .constantIndex _ _ _ => nonDeref
      | .subslice _ _ _ => nonDeref
      | .downcast _ => nonDeref
      | .index _ => nonDeref
      | .unsupported => nonDeref
  | .move p =>
    match p.projection with
    | [] =>
      match binTreeGet? localsT p.localId with
      | none => none
      | some ty =>
        match binTreeGet? slotsT p.localId with
        | some (.val sv) =>
          if isSupportedV2LocalTy ty then
            match binTreeSet? slotsT p.localId (.uninit ty) with
            | some slots1 => some (ty, sv, slots1, [])
            | none => none
          else none
        | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    | proj :: rest =>
      match asFieldProj? proj with
      | none => none
      | some (idx, fTy) =>
        match rest with
        | _ :: _ => none
        | [] =>
          match binTreeGet? localsT p.localId with
          | none => none
          | some baseTy =>
            match asTupleFields? baseTy with
            | none => none
            | some ts =>
              match symGetElem? ts idx with
              | none => none
              | some elemTy =>
                if !symMirTyEq elemTy fTy then none
                else
                  match binTreeGet? slotsT p.localId with
                  | some (.partialTuple fs) =>
                    match symGetElem? fs idx with
                    | some (some elemSv) =>
                      match symSetElem? fs idx (movedFieldSym? elemTy) with
                      | none => none
                      | some fs' =>
                        let nextSl : SymSlotV2 :=
                          if fs'.all Option.isNone then .uninit baseTy
                          else .partialTuple fs'
                        match binTreeSet? slotsT p.localId nextSl with
                        | some slots1 => some (elemTy, elemSv, slots1, [])
                        | none => none
                    | none | some none => none
                  | some (.val sv0) =>
                    let (fs0, opObs) :
                        List (Option SymValV2) × List SymObligationV2 :=
                      match asSymTuple? sv0 with
                      | some svs =>
                        if Nat.beq svs.length ts.length then
                          (svs.map some, [])
                        else
                          (mkProjFieldSlots sv0 0 ts.length,
                            [.checkVal sv0 baseTy])
                      | none =>
                        (mkProjFieldSlots sv0 0 ts.length,
                          [.checkVal sv0 baseTy])
                    match symGetElem? fs0 idx with
                    | some (some elemSv) =>
                      match symSetElem? fs0 idx (movedFieldSym? elemTy) with
                      | none => none
                      | some fs' =>
                        let nextSl : SymSlotV2 :=
                          if fs'.all Option.isNone then .uninit baseTy
                          else .partialTuple fs'
                        match binTreeSet? slotsT p.localId nextSl with
                        | some slots1 => some (elemTy, elemSv, slots1, opObs)
                        | none => none
                    | none | some none => none
                  | none | some .dead | some (.uninit _) => none

/-- Evaluate a list of operands left-to-right symbolically against `BinTree`
locals and `SymMemV2`. -/
@[expose] noncomputable def symEvalOperandsWithTreesV2 (localsT : BinTree MirTy)
    (mem : SymMemV2) :
    BinTree SymSlotV2 → List Operand →
      Option (List (MirTy × SymValV2) × BinTree SymSlotV2 × List SymObligationV2)
  | slotsT, [] => some ([], slotsT, [])
  | slotsT, op :: rest =>
    match symEvalOperandWithTreesV2 localsT slotsT mem op with
    | none => none
    | some (ty, sv, slots1, obs1) =>
      match symEvalOperandsWithTreesV2 localsT mem slots1 rest with
      | none => none
      | some (more, slots2, obs2) =>
        some ((ty, sv) :: more, slots2, appendObs obs1 obs2)

/-- Check `ptrToPtr` cast validity (`evalPtrToPtrCastV2`, refusing
`*const T as *mut T` and mismatched slice/sized casts; `0` `_sparseCasesOn`). -/
@[expose] noncomputable def symPtrToPtrAllowedV2 (srcTy castTy : MirTy) : Bool :=
  match asRawPtrTy? castTy with
  | none => false
  | some (castMut, castPt) =>
    if isConstRawPtrTy srcTy && Mutability.beq castMut .mut then
      false
    else
      match asRawPtrTy? srcTy with
      | none => false
      | some (_, srcPt) =>
        if !isUnsizedTy srcPt && !isUnsizedTy castPt then true
        else
          match asSliceTy? srcPt with
          | none => false
          | some srcElem =>
            match asSliceTy? castPt with
            | none => false
            | some castElem => MirTy.beq srcElem castElem

/-- Evaluate a supported Profile v2 `Rvalue` symbolically (`0` `._unsafe_rec`,
`0` `_sparseCasesOn`). -/
@[expose] noncomputable def symEvalRvalueWithTreesV2 (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (mem : SymMemV2) (dstTy : MirTy) :
    Rvalue → Option (SymValV2 × BinTree SymSlotV2 × List SymObligationV2)
  | .use opnd =>
    match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
    | some (srcTy, sv, slots1, opObs) =>
      if symMirTyEq srcTy dstTy then some (sv, slots1, opObs) else none
    | none => none
  | .useRetag opnd =>
    match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
    | some (srcTy, sv, slots1, opObs) =>
      if symMirTyEq srcTy dstTy && !tyHasDynV2 srcTy then
        some (sv, slots1, appendObs opObs [.refsValid sv srcTy mem])
      else none
    | none => none
  | .ref reqMut p =>
    if isSingleDerefProj p.projection then
      match asRefTy? dstTy with
      | none => none
      | some (dstMut, dstPt) =>
        match binTreeGet? localsT p.localId with
        | none => none
        | some sty =>
          match binTreeGet? slotsT p.localId with
          | some (.val sv) =>
            match asRefTy? sty with
            | none => none
            | some (srcMut, srcPt) =>
              if Mutability.beq reqMut dstMut && symMirTyEq srcPt dstPt &&
                  !(Mutability.beq srcMut .shared &&
                    Mutability.beq reqMut .mut) && !tyHasDynV2 dstPt then
                some (sv, slotsT, [.reborrowValid mem reqMut dstPt sv])
              else none
          | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    else none
  | .addressOf reqMut p =>
    if isSingleDerefProj p.projection then
      match asRawPtrTy? dstTy with
      | none => none
      | some (dstMut, dstPt) =>
        match binTreeGet? localsT p.localId with
        | none => none
        | some sty =>
          match binTreeGet? slotsT p.localId with
          | some (.val sv) =>
            match asRawPtrTy? sty with
            | none => none
            | some (srcMut, srcPt) =>
              if Mutability.beq reqMut dstMut && symMirTyEq srcPt dstPt &&
                  !(Mutability.beq srcMut .shared &&
                    Mutability.beq reqMut .mut) then
                some (sv, slotsT, [])
              else none
          | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    else none
  | .fakeAddressOf p =>
    if isSingleDerefProj p.projection then
      match binTreeGet? localsT p.localId with
      | none => none
      | some baseTy =>
        match binTreeGet? slotsT p.localId with
        | some (.val sv) =>
          match asPtrOrRefTy? baseTy with
          | some (isRef, srcMut, pt) =>
            if !isOverflowPairTy pt && symMirTyEq dstTy (.rawPtr .shared pt) &&
                (!isRef || !tyHasDynV2 pt) then
              some (sv, slotsT,
                if isRef then [.reborrowValid mem srcMut pt sv] else [])
            else none
          | none => none
        | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    else none
  | .unaryOp uop opnd =>
    match uop with
    | .not =>
      if isBoolTy dstTy then
        match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
        | none => none
        | some (srcTy, sv, slots1, opObs) =>
          if isBoolTy srcTy then
            some (.boolNot sv, slots1, appendObs opObs [.checkVal sv .bool])
          else none
      else
        match asIntTy? dstTy with
        | none => none
        | some (dw, ds) =>
          match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
          | none => none
          | some (srcTy, sv, slots1, opObs) =>
            if symMirTyEq srcTy (.int dw ds) then
              some (.unOp .not sv, slots1, opObs)
            else none
    | .neg =>
      match asIntTy? dstTy with
      | none => none
      | some (dw, ds) =>
        if !ds then none
        else
          match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
          | none => none
          | some (srcTy, sv, slots1, opObs) =>
            if symMirTyEq srcTy (.int dw ds) then
              some (.unOp .neg sv, slots1, opObs)
            else none
    | .ptrMetadata =>
      match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
      | none => none
      | some (srcTy, sv, slots1, opObs) =>
        match srcTy with
        | .ref srcMut pt =>
          match pt with
          | .slice elem =>
            if symMirTyEq dstTy (.int .isize false) then
              some (.sliceLen sv, slots1,
                appendObs opObs [.reborrowValid mem srcMut (.slice elem) sv])
            else none
          | .str =>
            if symMirTyEq dstTy (.int .isize false) then
              some (.sliceLen sv, slots1,
                appendObs opObs [.reborrowValid mem srcMut .str sv])
            else none
          | .bool | .int _ _ | .unit | .never | .char | .ordering
          | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .array _ _
          | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _
          | .option _ | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _
          | .adtEnum _ _ | .unsupported =>
            if !isUnsizedTy pt && symMirTyEq dstTy .unit then
              some (.conc .unit, slots1,
                appendObs opObs [.reborrowValid mem srcMut pt sv])
            else none
        | .rawPtr _ pt =>
          match pt with
          | .slice _ =>
            if symMirTyEq dstTy (.int .isize false) then
              some (.sliceLen sv, slots1, appendObs opObs [.checkVal sv srcTy])
            else none
          | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
          | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .array _ _
          | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _
          | .option _ | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _
          | .adtEnum _ _ | .unsupported =>
            if !isUnsizedTy pt && symMirTyEq dstTy .unit then
              some (.conc .unit, slots1, appendObs opObs [.checkVal sv srcTy])
            else none
        | .bool | .int _ _ | .unit | .never | .char | .str
        | .ordering | .enum _ | .tuple _ | .slice _ | .array _ _ | .vec _
        | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
        | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ | .nonNull _
        | .unsupported => none
  | .binaryOp op lhs rhs =>
    if isNotOffsetBinOp op then
      match symEvalOperandWithTreesV2 localsT slotsT mem lhs with
      | none => none
      | some (lTy, lSv, slots1, obs1) =>
        if isPrimitiveReadableTy lTy then
          match symEvalOperandWithTreesV2 localsT slots1 mem rhs with
          | none => none
          | some (rTy, rSv, slots2, obs2) =>
            if isPrimitiveReadableTy rTy then
              match symBinOpRetTy? op lTy rTy with
              | none => none
              | some resTy =>
                if symMirTyEq resTy dstTy then
                  some (.binOp op lSv rSv, slots2, appendObs obs1 obs2)
                else none
            else none
        else none
    else none
  | .cast kind opnd castTy =>
    match kind with
    | .intToInt =>
      if symMirTyEq dstTy castTy && isIntCastTargetTy castTy then
        match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
        | none => none
        | some (srcTy, sv, slots1, opObs) =>
          if isIntLikeTy srcTy then
            some (.intCast castTy sv, slots1, opObs)
          else none
      else none
    | .ptrToPtr =>
      if symMirTyEq dstTy castTy then
        match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
        | none => none
        | some (srcTy, sv, slots1, opObs) =>
          if symPtrToPtrAllowedV2 srcTy castTy then
            some (.ptrToPtr srcTy castTy sv, slots1,
              appendObs opObs [.checkVal sv srcTy])
          else none
      else none
    | .intToPtr | .ptrToInt | .unsize | .boxAsRef | .transmute | .unsafeFnPointer | .unsupported => none
  | .discriminant place =>
    match place.projection with
    | [] =>
      match binTreeGet? localsT place.localId with
      | none => none
      | some srcTy =>
        match binTreeGet? slotsT place.localId with
        | none => none
        | some slot =>
          match symDiscrTargetTy? srcTy with
          | none => none
          | some expDst =>
            if !symMirTyEq dstTy expDst then none
            else
              match slot with
              | .val sv => some (.discriminant srcTy dstTy sv, slotsT, [])
              | .uninit ut =>
                if symMirTyEq ut srcTy then
                  match enumZeroSizedDiscrConst? srcTy with
                  | some v => some (.conc v, slotsT, [])
                  | none => none
                else none
              | .dead | .partialTuple _ => none
    | hd :: tl =>
      match hd with
      | .deref =>
        match tl with
        | [] =>
          match symResolveDerefPlaceV2 localsT slotsT mem place with
          | none => none
          | some (ptrSv, srcTy, _, ptrObs) =>
            match symDiscrTargetTy? srcTy with
            | none => none
            | some expDst =>
              if !symMirTyEq dstTy expDst then none
              else
                let loaded := SymValV2.load mem ptrSv srcTy
                some (.discriminant srcTy dstTy loaded, slotsT,
                  appendObs ptrObs [.readable mem ptrSv srcTy])
        | _ :: _ => none
      | .field _ _ => none
      | .constantIndex _ _ _ => none
      | .subslice _ _ _ => none
      | .downcast _ => none
      | .index _ => none
      | .unsupported => none
  | .aggregateTuple fields =>
    match asTupleOrUnitTy? dstTy with
    | none => none
    | some none =>
      if fields.isEmpty then some (.conc .unit, slotsT, []) else none
    | some (some fieldTys) =>
      match symEvalOperandsWithTreesV2 localsT mem slotsT fields with
      | some (typedSvs, slots1, opsObs) =>
        let tys := typedSvs.map Prod.fst
        let svs := typedSvs.map Prod.snd
        if symMirTyListEq tys fieldTys then
          let obs := typedSvs.map
            (fun (p : MirTy × SymValV2) => SymObligationV2.checkVal p.2 p.1)
          some (.tuple svs, slots1, appendObs opsObs obs)
        else none
      | none => none
  | .aggregateStruct structTy fields =>
    if !symMirTyEq dstTy structTy then none
    else
      match asStructFields? structTy with
      | none => none
      | some fieldTys =>
        match symEvalOperandsWithTreesV2 localsT mem slotsT fields with
        | some (typedSvs, slots1, opsObs) =>
          let tys := typedSvs.map Prod.fst
          let svs := typedSvs.map Prod.snd
          if symMirTyListEq tys fieldTys then
            let obs := typedSvs.map
              (fun (p : MirTy × SymValV2) => SymObligationV2.checkVal p.2 p.1)
            some (.structVal structTy svs, slots1, appendObs opsObs obs)
          else none
        | none => none
  | .aggregateArray elemTy elems =>
    match asArrayTy? dstTy with
    | none => none
    | some (dstElem, dstLen) =>
      if symMirTyEq elemTy dstElem && Nat.beq elems.length dstLen then
        match symEvalOperandsWithTreesV2 localsT mem slotsT elems with
        | some (typedSvs, slots1, opsObs) =>
          if typedSvs.all (fun p => symMirTyEq p.1 dstElem) then
            let svs := typedSvs.map Prod.snd
            let obs := typedSvs.map
              (fun (p : MirTy × SymValV2) =>
                SymObligationV2.checkVal p.2 dstElem)
            some (.array svs, slots1, appendObs opsObs obs)
          else none
        | none => none
      else none
  | .repeat_ _ _ _ => none
  | .aggregateRangeTo _ _ => none
  | .aggregateRangeFrom _ _ => none
  | .aggregateRange _ _ _ => none
  | .aggregateOption _ _ _ => none
  | .aggregateAdtEnum _ _ _ => none
  | .aggregateUnion _ _ _ => none
  | .aggregateRawPtr _ _ _ _ => none
  | .reifyFnPtr _ _ _ => none
  | .aggregateOrdering _ => none
  | .unsupported => none

end Anneal.MirSymExec.V2

end
