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
public import Anneal.MirSymExec.V2.Exec.Eval

public section

/-!
# Copy-Hazard Safety Checks (`Anneal.MirSymExec.V2.Exec.CopyHazard`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) static copy-hazard safety checks (`symAssignHazardSafe`,
`symDerefAssignHazardObs`, and helpers) for local and dereference assignment
destinations in `Anneal.MirSymExec.V2.Exec`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.SccSharding

/-- True if `p` names an immediate slot with either an empty projection or a
static `.field`/`.constantIndex` projection path that normalizes under
`normalizeImmProjPathV2`. -/
@[expose] noncomputable def symPlaceImmOk (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (p : Place) : Bool :=
  match binTreeGet? localsT p.localId with
  | none => false
  | some baseTy =>
    match binTreeGet? slotsT p.localId with
    | none => false
    | some sl =>
      isImmediateSlot sl &&
        match p.projection with
        | [] => true
        | _ :: _ =>
          p.projection.all isStaticFieldOrIndexProj &&
            (normalizeImmProjPathV2 baseTy p.projection).isSome

/-- True if operand `op` reads any immediate local (without `.deref`) or a
constant (`srcPlaceCopySpanV2` is `none` or `.immPath`, disjoint from every
`.memRange`). -/
@[expose] noncomputable def symOperandIsConstOrImm (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) : Operand → Bool
  | .constant _ => true
  | .copy p => symPlaceImmOk localsT slotsT p
  | .move p => symPlaceImmOk localsT slotsT p

/-- Check that operand `op` in an aggregate rvalue written to immediate local
`dstLid` has a resolved `CopyPlaceSpanV2` disjoint from `.immPath dstLid`:
admits constants, distinct immediate locals, and `.deref` operands whose pointer
and index locals differ from `dstLid`. -/
@[expose] noncomputable def symAggOperandSafeForLocal (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (dstLid : LocalId) : Operand → Bool
  | .constant _ => true
  | .copy p =>
    !Nat.beq dstLid p.localId &&
      match binTreeGet? localsT p.localId with
      | none => false
      | some baseTy =>
        match binTreeGet? slotsT p.localId with
        | none => false
        | some sl =>
          if !isImmediateSlot sl then false
          else
            match p.projection with
            | [] => true
            | hd :: rest =>
              match hd with
              | .deref =>
                match asPtrOrRefTy? baseTy with
                | none => false
                | some (_, _, pt) =>
                  match rest with
                  | [] =>
                    !isUnsizedTy pt &&
                      match layoutOfTyV2 pt with
                      | some lay => Nat.blt 0 lay.size
                      | none => false
                  | elemProj :: tail =>
                    match tail with
                    | _ :: _ => false
                    | [] =>
                      match asSliceTy? pt with
                      | none => false
                      | some elemTy =>
                        if isUnsizedTy elemTy || isRefTy elemTy ||
                            (layoutOfTyV2 elemTy).isNone then
                          false
                        else
                          match elemProj with
                          | .constantIndex _ _ _ => true
                          | .index idxLid =>
                            !Nat.beq dstLid idxLid &&
                              match binTreeGet? localsT idxLid with
                              | none => false
                              | some idxTy =>
                                match idxTy with
                                | .int iw is =>
                                  match iw with
                                  | .isize =>
                                    match is with
                                    | true => false
                                    | false =>
                                      match binTreeGet? slotsT idxLid with
                                      | some (.val _) => true
                                      | none | some .dead | some (.uninit _)
                                      | some (.partialTuple _) => false
                                  | .i8 | .i16 | .i32 | .i64 | .i128 => false
                                | .bool | .unit | .never | .char | .str
                                | .ordering | .enum _ | .tuple _ | .ref _ _
                                | .rawPtr _ _ | .slice _ | .array _ _ | .vec _
                                | .box _ | .rangeTo _ | .rangeFrom _ | .range _
                                | .option _ | .struct_ _ _ | .recAdt _ _
                                | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ =>
                                  false
                          | .deref => false
                          | .field _ _ => false
                          | .subslice _ _ _ => false
                          | .downcast _ => false
                          | .unsupported => false
              | .field _ _ =>
                p.projection.all isStaticFieldOrIndexProj &&
                  (normalizeImmProjPathV2 baseTy p.projection).isSome
              | .constantIndex _ _ _ =>
                p.projection.all isStaticFieldOrIndexProj &&
                  (normalizeImmProjPathV2 baseTy p.projection).isSome
              | .subslice _ _ _ =>
                p.projection.all isStaticFieldOrIndexProj &&
                  (normalizeImmProjPathV2 baseTy p.projection).isSome
              | .downcast _ =>
                p.projection.all isStaticFieldOrIndexProj &&
                  (normalizeImmProjPathV2 baseTy p.projection).isSome
              | .index _ =>
                p.projection.all isStaticFieldOrIndexProj &&
                  (normalizeImmProjPathV2 baseTy p.projection).isSome
              | .unsupported =>
                p.projection.all isStaticFieldOrIndexProj &&
                  (normalizeImmProjPathV2 baseTy p.projection).isSome
  | .move p =>
    !Nat.beq dstLid p.localId &&
      match binTreeGet? localsT p.localId with
      | none => false
      | some baseTy =>
        match binTreeGet? slotsT p.localId with
        | none => false
        | some sl =>
          isImmediateSlot sl &&
            match p.projection with
            | [] => true
            | _ :: _ =>
              p.projection.all isStaticFieldOrIndexProj &&
                (normalizeImmProjPathV2 baseTy p.projection).isSome

/-- Check `checkAssignCopyHazardV2` guaranteed safe on immediate local
`.local dstLid`. -/
@[expose] noncomputable def symAssignHazardSafe (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (dstLid : LocalId) (dstTy : MirTy) :
    Rvalue → Bool
  | .use op =>
    !isMemoryCopyReprTyV2 dstTy ||
      symAggOperandSafeForLocal localsT slotsT dstLid op
  | .useRetag op =>
    !isMemoryCopyReprTyV2 dstTy ||
      symAggOperandSafeForLocal localsT slotsT dstLid op
  | .ref _ p => isSingleDerefProj p.projection
  | .addressOf _ p => isSingleDerefProj p.projection
  | .fakeAddressOf p => isSingleDerefProj p.projection
  | .unaryOp _ _ => true
  | .binaryOp op _ _ => isNotOffsetBinOp op
  | .cast kind _ _ =>
    match kind with
    | .intToInt | .ptrToPtr => true
    | .intToPtr | .ptrToInt | .intToFloat | .floatToInt | .floatToFloat | .unsize | .boxAsRef | .transmute | .unsafeFnPointer | .unsupported => false
  | .discriminant p => p.projection.isEmpty || isSingleDerefProj p.projection
  | .aggregateTuple fields =>
    isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
      fields.all (symAggOperandSafeForLocal localsT slotsT dstLid)
  | .aggregateStruct structTy fields =>
    symMirTyEq dstTy structTy && (asStructFields? structTy).isSome &&
      (isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
        fields.all (symAggOperandSafeForLocal localsT slotsT dstLid))
  | .aggregateArray _ fields =>
    isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
      fields.all (symAggOperandSafeForLocal localsT slotsT dstLid)
  | .repeat_ _ _ _ => false
  | .aggregateRangeTo _ _ => false
  | .aggregateRangeFrom _ _ => false
  | .aggregateRange _ _ _ => false
  | .aggregateOption _ _ _ => false
  | .aggregateAdtEnum _ _ _ => false
  | .aggregateUnion _ _ _ => false
  | .aggregateRawPtr _ _ _ _ => false
  | .reifyFnPtr _ _ _ => false
  | .aggregateOrdering _ => false
  | .unsupported => false

/-- Return `true` when `dstTy` has a known layout with positive byte size
(`0 < lay.size`), ensuring `writeMemPtrV2` establishes provenance
(`allocId = some`) for `destCopySpanV2` checks. -/
@[expose] noncomputable def symDstPosSizeForDeref (dstTy : MirTy) : Bool :=
  match layoutOfTyV2 dstTy with
  | some lay => Nat.blt 0 lay.size
  | none => false

/-- Check `checkAssignCopyHazardV2` when writing into memory place
`(dstPtrSv, dstTy)`. Returns `some obs` when guaranteed safe (with optional
`.nonOverlapping` obligation for `*p = *q` `memoryCopy` copies), or `none`
fail-closed. -/
@[expose] noncomputable def symDerefAssignHazardObs (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (mem : SymMemV2)
    (dstPtrSv : SymValV2) (dstTy : MirTy) :
    Rvalue → Option (List SymObligationV2)
  | .use (.constant _) | .useRetag (.constant _)
  | .binaryOp _ _ _ | .unaryOp _ _ | .cast _ _ _ | .discriminant _
  | .ref _ _ | .addressOf _ _ | .fakeAddressOf _ => some []
  | .use (.copy src) | .use (.move src)
  | .useRetag (.copy src) | .useRetag (.move src) =>
    if !isMemoryCopyReprTyV2 dstTy then
      some []
    else if symOperandIsConstOrImm localsT slotsT (.copy src) then
      if symDstPosSizeForDeref dstTy then some [] else none
    else
      match symResolveDerefPlaceV2 localsT slotsT mem src with
      | some (srcPtrSv, srcTy, _, _) =>
        some [.nonOverlapping mem dstPtrSv dstTy srcPtrSv srcTy]
      | none => none
  | .aggregateTuple fields =>
    if (isZstCopyReprV2 (copyReprOfTyV2 dstTy) || symDstPosSizeForDeref dstTy) &&
        fields.all (symOperandIsConstOrImm localsT slotsT) then
      some []
    else none
  | .aggregateStruct _ fields =>
    if (isZstCopyReprV2 (copyReprOfTyV2 dstTy) || symDstPosSizeForDeref dstTy) &&
        fields.all (symOperandIsConstOrImm localsT slotsT) then
      some []
    else none
  | .aggregateArray _ elems =>
    if (isZstCopyReprV2 (copyReprOfTyV2 dstTy) || symDstPosSizeForDeref dstTy) &&
        elems.all (symOperandIsConstOrImm localsT slotsT) then
      some []
    else none
  | .repeat_ _ _ _ | .aggregateRangeTo _ _ | .aggregateRangeFrom _ _
  | .aggregateRange _ _ _ | .aggregateOption _ _ _ | .aggregateAdtEnum _ _ _
  | .aggregateUnion _ _ _ | .aggregateRawPtr _ _ _ _ | .reifyFnPtr _ _ _
  | .aggregateOrdering _ | .unsupported => none

end Anneal.MirSymExec.V2

end
