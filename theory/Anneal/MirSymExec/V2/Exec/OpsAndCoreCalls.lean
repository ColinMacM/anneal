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

public section

/-!
# Symbolic Projections, BinOps, Core Calls & Constants (`Anneal.MirSymExec.V2.Exec.OpsAndCoreCalls`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) symbolic field/index projection builders, static binary-op
result-type tables, `symEvalCoreCallV2`, and `evalSymConstV2` backing
`Anneal.MirSymExec.V2.Exec`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.SccSharding

/-- Construct a symbolic field projection, simplifying directly when `sv` is a
symbolic `.tuple` or `.structVal` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def mkProjField (idx : Nat) :
    SymValV2 → Option SymValV2
  | .tuple svs => symGetElem? svs idx
  | .structVal _ svs => symGetElem? svs idx
  | .arg k => some (.projField idx (.arg k))
  | .conc v => some (.projField idx (.conc v))
  | .boolNot x => some (.projField idx (.boolNot x))
  | .unOp op x => some (.projField idx (.unOp op x))
  | .binOp op l r => some (.projField idx (.binOp op l r))
  | .intCast t x => some (.projField idx (.intCast t x))
  | .projField j x => some (.projField idx (.projField j x))
  | .projIndex n j x => some (.projField idx (.projIndex n j x))
  | .intToBytes e w s x => some (.projField idx (.intToBytes e w s x))
  | .intFromBytes e w s x => some (.projField idx (.intFromBytes e w s x))
  | .array svs => some (.projField idx (.array svs))
  | .ptrAdd m et p c => some (.projField idx (.ptrAdd m et p c))
  | .load m p pt => some (.projField idx (.load m p pt))
  | .ptrToPtr s c x => some (.projField idx (.ptrToPtr s c x))
  | .sliceLen x => some (.projField idx (.sliceLen x))
  | .sliceConstElemPtr m e s o ml fe =>
    some (.projField idx (.sliceConstElemPtr m e s o ml fe))
  | .sliceDynElemPtr m e s i => some (.projField idx (.sliceDynElemPtr m e s i))
  | .discriminant s d x => some (.projField idx (.discriminant s d x))

/-- Construct a symbolic array element projection, simplifying directly when
`sv` is a symbolic `.array` of length `len` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def mkProjIndex (len idx : Nat) :
    SymValV2 → Option SymValV2
  | .array svs =>
    if Nat.beq svs.length len then symGetElem? svs idx else none
  | .arg k => some (.projIndex len idx (.arg k))
  | .conc v => some (.projIndex len idx (.conc v))
  | .boolNot x => some (.projIndex len idx (.boolNot x))
  | .unOp op x => some (.projIndex len idx (.unOp op x))
  | .binOp op l r => some (.projIndex len idx (.binOp op l r))
  | .intCast t x => some (.projIndex len idx (.intCast t x))
  | .projField j x => some (.projIndex len idx (.projField j x))
  | .projIndex n j x => some (.projIndex len idx (.projIndex n j x))
  | .intToBytes e w s x => some (.projIndex len idx (.intToBytes e w s x))
  | .intFromBytes e w s x => some (.projIndex len idx (.intFromBytes e w s x))
  | .tuple svs => some (.projIndex len idx (.tuple svs))
  | .structVal st svs => some (.projIndex len idx (.structVal st svs))
  | .ptrAdd m et p c => some (.projIndex len idx (.ptrAdd m et p c))
  | .load m p pt => some (.projIndex len idx (.load m p pt))
  | .ptrToPtr s c x => some (.projIndex len idx (.ptrToPtr s c x))
  | .sliceLen x => some (.projIndex len idx (.sliceLen x))
  | .sliceConstElemPtr m e s o ml fe =>
    some (.projIndex len idx (.sliceConstElemPtr m e s o ml fe))
  | .sliceDynElemPtr m e s i => some (.projIndex len idx (.sliceDynElemPtr m e s i))
  | .discriminant s d x => some (.projIndex len idx (.discriminant s d x))

/-- Build `n` optional `.projField` slots starting at `start` for splitting an
opaque tuple `SymValV2` into a `.partialTuple` slot. -/
@[expose] noncomputable def mkProjFieldSlots (sv : SymValV2) :
    Nat → Nat → List (Option SymValV2)
  | _, 0 => []
  | start, n + 1 =>
    some (.projField start sv) :: mkProjFieldSlots sv (start + 1) n

/-- Check whether `sv` is a structural `.tuple svs` (`0` `_sparseCasesOn`). -/
@[expose] def asSymTuple? : SymValV2 → Option (List SymValV2)
  | .tuple svs => some svs
  | .structVal _ _ => none
  | .arg _ => none
  | .conc _ => none
  | .boolNot _ => none
  | .unOp _ _ => none
  | .binOp _ _ _ => none
  | .intCast _ _ => none
  | .projField _ _ => none
  | .projIndex _ _ _ => none
  | .intToBytes _ _ _ _ => none
  | .intFromBytes _ _ _ _ => none
  | .array _ => none
  | .ptrAdd _ _ _ _ => none
  | .load _ _ _ => none
  | .ptrToPtr _ _ _ => none
  | .sliceLen _ => none
  | .sliceConstElemPtr _ _ _ _ _ _ => none
  | .sliceDynElemPtr _ _ _ _ => none
  | .discriminant _ _ _ => none

/-- Project a symbolic value through a static `.field`/`.constantIndex` chain
matching `projectValFieldV2`. -/
@[expose] noncomputable def symProjectValV2 (ty : MirTy) (sv : SymValV2) :
    List ProjectionElem → Option (MirTy × SymValV2)
  | [] => some (ty, sv)
  | .field idx fTy :: rest =>
    match asTupleOrStructFields? ty with
    | none => none
    | some fs =>
      match symGetElem? fs idx with
      | none => none
      | some elemTy =>
        if symMirTyEq elemTy fTy then
          match mkProjField idx sv with
          | some elemSv => symProjectValV2 elemTy elemSv rest
          | none => none
        else none
  | .constantIndex off minLen fromEnd :: rest =>
    match asArrayTy? ty with
    | none => none
    | some (elemTy, len) =>
      match constantIndexOffset len off minLen fromEnd with
      | .ok idx =>
        match mkProjIndex len idx sv with
        | some elemSv => symProjectValV2 elemTy elemSv rest
        | none => none
      | .error _ => none
  | .deref :: _ => none
  | .subslice _ _ _ :: _ => none
  | .downcast _ :: _ => none
  | .index _ :: _ => none
  | .unsupported :: _ => none

@[expose] noncomputable def symIntBinOpRetTy? (lw : IntWidth) (ls : Bool)
    (rw : IntWidth) (rs : Bool) : BinOp → Option MirTy
  | .shl => some (.int lw ls)
  | .shlUnchecked => some (.int lw ls)
  | .shr => some (.int lw ls)
  | .shrUnchecked => some (.int lw ls)
  | .add => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .addUnchecked =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .sub => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .subUnchecked =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .mul => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .mulUnchecked =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .div => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .rem => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .bitXor =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .bitAnd =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .bitOr =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .addWithOverflow =>
    if IntWidth.beq lw rw && (ls == rs) then
      some (.tuple [.int lw ls, .bool])
    else none
  | .subWithOverflow =>
    if IntWidth.beq lw rw && (ls == rs) then
      some (.tuple [.int lw ls, .bool])
    else none
  | .mulWithOverflow =>
    if IntWidth.beq lw rw && (ls == rs) then
      some (.tuple [.int lw ls, .bool])
    else none
  | .eq => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .lt => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .le => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .ne => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .ge => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .gt => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .cmp => if IntWidth.beq lw rw && (ls == rs) then some .ordering else none
  | .offset => none

@[expose] noncomputable def symBoolBinOpRetTy? : BinOp → Option MirTy
  | .eq => some .bool
  | .ne => some .bool
  | .lt => some .bool
  | .le => some .bool
  | .gt => some .bool
  | .ge => some .bool
  | .bitAnd => some .bool
  | .bitOr => some .bool
  | .bitXor => some .bool
  | .add => none
  | .addUnchecked => none
  | .addWithOverflow => none
  | .sub => none
  | .subUnchecked => none
  | .subWithOverflow => none
  | .mul => none
  | .mulUnchecked => none
  | .mulWithOverflow => none
  | .div => none
  | .rem => none
  | .shl => none
  | .shlUnchecked => none
  | .shr => none
  | .shrUnchecked => none
  | .cmp => none
  | .offset => none

@[expose] noncomputable def symCharBinOpRetTy? : BinOp → Option MirTy
  | .eq => some .bool
  | .ne => some .bool
  | .lt => some .bool
  | .le => some .bool
  | .gt => some .bool
  | .ge => some .bool
  | .cmp => some .ordering
  | .add => none
  | .addUnchecked => none
  | .addWithOverflow => none
  | .sub => none
  | .subUnchecked => none
  | .subWithOverflow => none
  | .mul => none
  | .mulUnchecked => none
  | .mulWithOverflow => none
  | .div => none
  | .rem => none
  | .bitXor => none
  | .bitAnd => none
  | .bitOr => none
  | .shl => none
  | .shlUnchecked => none
  | .shr => none
  | .shrUnchecked => none
  | .offset => none

/-- Compute the static result `MirTy` of a supported non-offset `BinOp` (`0`
`_sparseCasesOn`). -/
@[expose] noncomputable def symBinOpRetTy? (op : BinOp) (lTy rTy : MirTy) :
    Option MirTy :=
  match asIntTy? lTy with
  | some (lw, ls) =>
    match asIntTy? rTy with
    | some (rw, rs) => symIntBinOpRetTy? lw ls rw rs op
    | none => none
  | none =>
    if isBoolTy lTy && isBoolTy rTy then
      symBoolBinOpRetTy? op
    else if isCharTy lTy && isCharTy rTy then
      symCharBinOpRetTy? op
    else none

/-- Check argument and destination types for `int::to_{le,be,ne}_bytes`. -/
@[expose] noncomputable def symEvalIntToBytesArg? (w : IntWidth) (s : Bool)
    (typedArgs : List (MirTy × SymValV2)) (dstTy : MirTy) :
    Option SymValV2 :=
  match typedArgs with
  | [(argTy, argSv)] =>
    match asIntTy? argTy with
    | some (argW, argS) =>
      if IntWidth.beq w argW && (s == argS) &&
          symMirTyEq dstTy (.array (.int .i8 false) w.byteSize) then
        some argSv
      else none
    | none => none
  | [] | _ :: _ :: _ => none

/-- Check argument and destination types for `int::from_{le,be,ne}_bytes`. -/
@[expose] noncomputable def symEvalIntFromBytesArg? (w : IntWidth) (s : Bool)
    (typedArgs : List (MirTy × SymValV2)) (dstTy : MirTy) :
    Option SymValV2 :=
  match typedArgs with
  | [(argTy, argSv)] =>
    match asArrayTy? argTy with
    | some (elemTy, len) =>
      if symMirTyEq elemTy (.int .i8 false) && Nat.beq len w.byteSize &&
          symMirTyEq dstTy (.int w s) then
        some argSv
      else none
    | none => none
  | [] | _ :: _ :: _ => none

/-- Evaluate a supported `CoreCallOp` symbolically against `mem`, returning
`(result, sideObligations)` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def symEvalCoreCallV2 (mem : SymMemV2)
    (op : CoreCallOp) (typedArgs : List (MirTy × SymValV2)) (dstTy : MirTy) :
    Option (SymValV2 × List SymObligationV2) :=
  match op with
  | .intToLeBytes w s =>
    match symEvalIntToBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intToBytes .little w s argSv, [])
    | none => none
  | .intFromLeBytes w s =>
    match symEvalIntFromBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intFromBytes .little w s argSv, [])
    | none => none
  | .intToBeBytes w s =>
    match symEvalIntToBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intToBytes .big w s argSv, [])
    | none => none
  | .intFromBeBytes w s =>
    match symEvalIntFromBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intFromBytes .big w s argSv, [])
    | none => none
  | .intToNeBytes w s =>
    match symEvalIntToBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intToBytes profileV2TargetEndian w s argSv, [])
    | none => none
  | .intFromNeBytes w s =>
    match symEvalIntFromBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intFromBytes profileV2TargetEndian w s argSv, [])
    | none => none
  | .sliceLen =>
    match typedArgs with
    | [(argTy, argSv)] =>
      match asRefTy? argTy with
      | some (reqMut, pt) =>
        match asSliceTy? pt with
        | some elem =>
          if symMirTyEq dstTy (.int .isize false) then
            some (.sliceLen argSv, [.reborrowValid mem reqMut (.slice elem) argSv])
          else none
        | none => none
      | none => none
    | [] | _ :: _ :: _ => none
  | .ptrAdd reqMut pointee =>
    match typedArgs with
    | [(ptrTy, ptrSv), (cntTy, cntSv)] =>
      match asRawPtrTy? ptrTy with
      | some (argMut, argPt) =>
        if Mutability.beq reqMut argMut && symMirTyEq pointee argPt &&
            symMirTyEq dstTy (.rawPtr reqMut pointee) && !isUnsizedTy pointee &&
            (layoutOfTyV2 pointee).isSome then
          match asIntTy? cntTy with
          | some (.isize, false) =>
            some (.ptrAdd mem pointee ptrSv cntSv,
              [.ptrAddInBounds mem pointee ptrSv cntSv])
          | some (.isize, true) | some (.i8, _) | some (.i16, _)
          | some (.i32, _) | some (.i64, _) | some (.i128, _) | none => none
        else none
      | none => none
    | [] | [_] | _ :: _ :: _ :: _ => none
  | .memSizeOf ty =>
    match typedArgs with
    | [] =>
      if symMirTyEq dstTy (.int .isize false) && !isUnsizedTy ty &&
          isSupportedV2LocalTy ty then
        match layoutOfTyV2 ty with
        | none => none
        | some lay =>
          if Nat.blt lay.size isizeMaxBytes then
            some (.conc (.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 lay.size)⟩), [])
          else none
      else none
    | _ :: _ => none
  | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex | .sliceIndexRange _ _
  | .sliceIndexRangeFrom _ _ | .sliceIsEmpty _ | .sliceSplitAt _ _
  | .sliceAsPtr _ | .sliceAsMutPtr _
  | .sliceFromRawParts _ | .sliceFromRawPartsMut _
  | .numIsMultipleOf _ _ | .numNextMultipleOf _ _ | .numDivCeil _ _
  | .numCheckedAdd _ _ | .numCheckedMul _ _ | .numCheckedSub _ _
  | .numCheckedShl _ _ | .numSaturatingAdd _ _ | .numSaturatingSub _ _
  | .numSaturatingMul _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numRotateLeft _ _ | .numRotateRight _ _
  | .numLeadingZeros _ _ | .numCountOnes _ _
  | .numTrailingZeros _ _ | .numCountZeros _ _ | .numSwapBytes _ _
  | .numReverseBits _ _ | .numToLe _ _ | .numFromLe _ _ | .numToBe _ _
  | .numFromBe _ _ | .numNextPowerOfTwo _ _ | .numOverflowingAdd _ _
  | .numOverflowingSub _ _ | .numOverflowingMul _ _ | .cmpMin _ _ | .cmpMax _ _
  | .memReplace _
  | .memZeroed _
  | .memSizeOfVal _
  | .memAlignOfVal _
  | .cmpClamp _ _
  | .memSwap _
  | .manuallyDropNew _
  | .manuallyDropIntoInner _
  | .manuallyDropDeref _ _
  | .strAsBytes | .ptrCast _
  | .optionIsSome _ | .optionIsNone _
  | .optionTake _ | .optionUnwrap _ | .tryBranchResult _ _
  | .tryBranchOption _ | .fromResidualResult _ _ | .fromResidualOption _
  | .defaultVal _ | .refIntPartialEq _ _ _ | .refIntOrdCmp _ _
  | .unitPartialEq _
  | .scalarClone _
  | .ptrIsNull _ _
  | .ptrIsAligned _ _
  | .ptrReadUnaligned _ _
  | .ptrNull _ _
  | .ptrSliceFromRawParts _ _
  | .ptrOffset _ _
  | .ptrSub _ _
  | .ptrWrappingOffset _ _
  | .ptrWrappingAdd _ _
  | .ptrWrappingSub _ _
  | .ptrByteOffset _ _
  | .ptrByteAdd _ _
  | .ptrByteSub _ _
  | .ptrWrappingByteOffset _ _
  | .ptrWrappingByteAdd _ _
  | .ptrWrappingByteSub _ _
  | .fmtWriteStr
  | .simdSplat _ | .simdFromArray _ | .simdToArray _
  | .ptrWriteUnaligned _ | .ptrCopyNonoverlapping _ _
  | .ptrCopyFromNonoverlapping _ | .ptrRead _ _ | .ptrWrite _
  | .ptrCopy _ _ | .ptrCopyFrom _ | .ptrSwap _ | .nonNullNewUnchecked _
  | .usizeUncheckedSub | .arrayEq _ _
  | .panicAbort | .vecNew _ | .vecWithCapacity _ | .vecLen | .vecPush
  | .vecResize | .vecExtendFromSlice | .vecIndex | .vecIndexMut | .vecDeref
  | .vecDerefMut | .vecReserve | .boxFromVec | .boxDeref | .boxDerefMut
  | .boxClone | .boxNew _ | .partialEqNe _
  | .numIsPowerOfTwo _ | .nonZeroGet _ _ | .nonZeroNew _ _
  | .nonZeroNewUnchecked _ _
  | .unsafeCellNew _ | .unsafeCellGet _ | .unsafeCellRawGet _
  | .unsafeCellGetMut _ | .unsafeCellIntoInner _
  | .atomicNew _ | .atomicLoad _ | .atomicStore _ | .atomicSwap _
  | .atomicCompareExchange _ | .atomicCompareExchangeWeak _
  | .atomicFetchAdd _ | .atomicFetchSub _ | .atomicFetchAnd _
  | .atomicFetchOr _ | .atomicFetchXor _ | .atomicFetchMax _
  | .atomicFetchMin _ | .atomicAsPtr _ | .atomicGetMut _ | .atomicIntoInner _
  | .atomicFence | .atomicCompilerFence | .spinLoop
  | .resultIsOk _ _ | .resultIsErr _ _
  | .cellNew _ | .cellAsPtr _ | .cellGet _ | .cellSet _
  | .cellReplace _ | .cellGetMut _ | .cellIntoInner _ => none

/-- Extract `(layout, variants)` from a payload enum `MirTy.adtEnum`
(`0` `_sparseCasesOn`). -/
@[expose] def asAdtEnumTy? : MirTy → Option (AdtEnumLayout × List MirTy)
  | .adtEnum l vs => some (l, vs)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .ref _ _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .float _ => none
  | .simd _ _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .fmtFormatter => none
  | .fnDef _ => none
  | .fnPtr _ => none
  | .union_ _ _ => none
  | .unsafeCell _ => none
  | .atomic _ => none
  | .unsupported => none

/-- Extract distinct `(noneDiscr, someDiscr)` discriminant scalars for a
two-variant `.adtEnum` `Option` layout (`l.discriminants = [d0, d1]`). -/
@[expose] noncomputable def adtOptionDiscrs? (l : AdtEnumLayout) :
    Option (ScalarVal × ScalarVal) :=
  match l.discriminants with
  | [d0, d1] =>
    let s0 : ScalarVal :=
      ⟨l.discrWidth, l.discrSigned,
        truncateBits l.discrWidth (BitVec.ofNat 128 d0)⟩
    let s1 : ScalarVal :=
      ⟨l.discrWidth, l.discrSigned,
        truncateBits l.discrWidth (BitVec.ofNat 128 d1)⟩
    if (decodeScalar s0 == decodeScalar s1) ||
        (decodeScalar s1 == decodeScalar s0) then
      none
    else
      some (s0, s1)
  | [] | [_] | _ :: _ :: _ :: _ => none

/-- Extract the inner payload `v` from a concrete payload-enum `Option::Some(v)`
symbolic value (`.conc (.adtVal 1 (.tuple [v]))`) (`0` `_sparseCasesOn`). -/
@[expose] def asSymAdtOptionSome? : SymValV2 → Option Val
  | .conc v =>
    match v with
    | .adtVal i p =>
      match i with
      | 1 =>
        match p with
        | .tuple [innerV] => some innerV
        | .tuple [] | .tuple (_ :: _ :: _)
        | .bool _ | .scalar _ | .ptr _ | .slicePtr _ _ | .vec _ _ _
        | .boxPtr _ _ | .rangeTo _ | .rangeFrom _ | .range _ _
        | .optionVal _ | .char _ | .ordering _ | .unit | .enumVal _ _
        | .array _ | .adtVal _ _ | .dynPtr _ _ | .dynMeta _ | .bytes _ => none
      | 0 | _ + 2 => none
    | .bool _ | .scalar _ | .ptr _ | .slicePtr _ _ | .vec _ _ _
    | .boxPtr _ _ | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _
    | .char _ | .ordering _ | .unit | .enumVal _ _ | .tuple _ | .array _
    | .dynPtr _ _ | .dynMeta _ | .bytes _ => none
  | .arg _ | .boolNot _ | .unOp _ _ | .binOp _ _ _ | .intCast _ _
  | .projField _ _ | .projIndex _ _ _ | .intToBytes _ _ _ _
  | .intFromBytes _ _ _ _ | .tuple _ | .structVal _ _ | .array _
  | .ptrAdd _ _ _ _ | .load _ _ _ | .ptrToPtr _ _ _ | .sliceLen _
  | .sliceConstElemPtr _ _ _ _ _ _ | .sliceDynElemPtr _ _ _ _
  | .discriminant _ _ _ => none

/-- Symbolically evaluate payload-enum (`.adtEnum`) Option core calls
(`Option::{is_some, is_none, take, unwrap}`) against `mem`, returning
`(resultVal, nextMem, sideObligations)` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def symEvalAdtOptionCoreCallV2 (mem : SymMemV2)
    (op : CoreCallOp) (typedArgs : List (MirTy × SymValV2)) (dstTy : MirTy) :
    Option (SymValV2 × SymMemV2 × List SymObligationV2) :=
  match op with
  | .optionIsSome inner =>
    match typedArgs with
    | [(argTy, ptrSv)] =>
      match asRefTy? argTy with
      | some (reqMut, pt) =>
        match asAdtEnumTy? pt with
        | some (l, vs) =>
          if adtOptionShapeV2 inner vs && symMirTyEq dstTy .bool then
            match adtOptionDiscrs? l with
            | some (_, s1) =>
              let optTy : MirTy := .adtEnum l vs
              let discrTy : MirTy := .int l.discrWidth l.discrSigned
              some (.binOp .eq
                (.discriminant optTy discrTy (.load mem ptrSv optTy))
                (.conc (.scalar s1)),
                mem,
                [.reborrowValid mem reqMut optTy ptrSv])
            | none => none
          else none
        | none => none
      | none => none
    | [] | _ :: _ :: _ => none
  | .optionIsNone inner =>
    match typedArgs with
    | [(argTy, ptrSv)] =>
      match asRefTy? argTy with
      | some (reqMut, pt) =>
        match asAdtEnumTy? pt with
        | some (l, vs) =>
          if adtOptionShapeV2 inner vs && symMirTyEq dstTy .bool then
            match adtOptionDiscrs? l with
            | some (s0, _) =>
              let optTy : MirTy := .adtEnum l vs
              let discrTy : MirTy := .int l.discrWidth l.discrSigned
              some (.binOp .eq
                (.discriminant optTy discrTy (.load mem ptrSv optTy))
                (.conc (.scalar s0)),
                mem,
                [.reborrowValid mem reqMut optTy ptrSv])
            | none => none
          else none
        | none => none
      | none => none
    | [] | _ :: _ :: _ => none
  | .optionTake inner =>
    match typedArgs with
    | [(argTy, ptrSv)] =>
      match asRefTy? argTy with
      | some (reqMut, pt) =>
        match reqMut with
        | .mut =>
          match asAdtEnumTy? pt with
          | some (l, vs) =>
            let optTy : MirTy := .adtEnum l vs
            if adtOptionShapeV2 inner vs && symMirTyEq dstTy optTy &&
                (layoutOfTyV2 (.option inner)).isNone &&
                isSizedNoRefV2Ty optTy &&
                !tyHasRefV2 optTy && !tyHasHeapHandleV2 optTy &&
                !tyHasNestedHeapHandleV2 optTy then
              let noneSv : SymValV2 := .conc (.adtVal 0 (.tuple []))
              some (.load mem ptrSv optTy,
                .store mem ptrSv optTy noneSv,
                [.reborrowValid mem .mut optTy ptrSv,
                 .writable mem ptrSv optTy noneSv])
            else none
          | none => none
        | .shared => none
      | none => none
    | [] | _ :: _ :: _ => none
  | .optionUnwrap inner =>
    match typedArgs with
    | [(argTy, optSv)] =>
      match asAdtEnumTy? argTy with
      | some (_, vs) =>
        match asSymAdtOptionSome? optSv with
        | some v =>
          if adtOptionShapeV2 inner vs && symMirTyEq inner dstTy &&
              (layoutOfTyV2 (.option inner)).isNone &&
              !tyHasDynV2 inner && !tyHasNestedHeapHandleV2 inner &&
              spansPairwiseDisjoint (refAccessSpans inner v) then
            some (.conc v, mem,
              [.refsValid (.conc v) inner mem, .checkVal (.conc v) inner])
          else none
        | none => none
      | none => none
    | [] | _ :: _ :: _ => none
  | .intToLeBytes _ _ | .intFromLeBytes _ _
  | .intToBeBytes _ _ | .intFromBeBytes _ _
  | .intToNeBytes _ _ | .intFromNeBytes _ _
  | .sliceLen | .ptrAdd _ _ | .memSizeOf _
  | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex | .sliceIndexRange _ _
  | .sliceIndexRangeFrom _ _ | .sliceIsEmpty _ | .sliceSplitAt _ _
  | .sliceAsPtr _ | .sliceAsMutPtr _
  | .sliceFromRawParts _ | .sliceFromRawPartsMut _
  | .numIsMultipleOf _ _ | .numNextMultipleOf _ _ | .numDivCeil _ _
  | .numCheckedAdd _ _ | .numCheckedMul _ _ | .numCheckedSub _ _
  | .numCheckedShl _ _ | .numSaturatingAdd _ _ | .numSaturatingSub _ _
  | .numSaturatingMul _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numRotateLeft _ _ | .numRotateRight _ _
  | .numLeadingZeros _ _ | .numCountOnes _ _
  | .numTrailingZeros _ _ | .numCountZeros _ _ | .numSwapBytes _ _
  | .numReverseBits _ _ | .numToLe _ _ | .numFromLe _ _ | .numToBe _ _
  | .numFromBe _ _ | .numNextPowerOfTwo _ _ | .numOverflowingAdd _ _
  | .numOverflowingSub _ _ | .numOverflowingMul _ _ | .cmpMin _ _ | .cmpMax _ _
  | .memReplace _ | .memZeroed _ | .memSizeOfVal _ | .memAlignOfVal _
  | .cmpClamp _ _ | .memSwap _ | .manuallyDropNew _
  | .manuallyDropIntoInner _ | .manuallyDropDeref _ _
  | .strAsBytes | .ptrCast _
  | .tryBranchResult _ _ | .tryBranchOption _
  | .fromResidualResult _ _ | .fromResidualOption _
  | .defaultVal _ | .refIntPartialEq _ _ _ | .refIntOrdCmp _ _
  | .unitPartialEq _ | .scalarClone _
  | .ptrIsNull _ _ | .ptrIsAligned _ _ | .ptrReadUnaligned _ _
  | .ptrNull _ _ | .ptrSliceFromRawParts _ _
  | .ptrOffset _ _ | .ptrSub _ _ | .ptrWrappingOffset _ _
  | .ptrWrappingAdd _ _ | .ptrWrappingSub _ _
  | .ptrByteOffset _ _ | .ptrByteAdd _ _ | .ptrByteSub _ _
  | .ptrWrappingByteOffset _ _ | .ptrWrappingByteAdd _ _
  | .ptrWrappingByteSub _ _ | .fmtWriteStr
  | .simdSplat _ | .simdFromArray _ | .simdToArray _
  | .ptrWriteUnaligned _ | .ptrCopyNonoverlapping _ _
  | .ptrCopyFromNonoverlapping _ | .ptrRead _ _ | .ptrWrite _
  | .ptrCopy _ _ | .ptrCopyFrom _ | .ptrSwap _ | .nonNullNewUnchecked _
  | .usizeUncheckedSub | .arrayEq _ _
  | .panicAbort | .vecNew _ | .vecWithCapacity _ | .vecLen | .vecPush
  | .vecResize | .vecExtendFromSlice | .vecIndex | .vecIndexMut | .vecDeref
  | .vecDerefMut | .vecReserve | .boxFromVec | .boxDeref | .boxDerefMut
  | .boxClone | .boxNew _ | .partialEqNe _
  | .numIsPowerOfTwo _ | .nonZeroGet _ _ | .nonZeroNew _ _
  | .nonZeroNewUnchecked _ _
  | .unsafeCellNew _ | .unsafeCellGet _ | .unsafeCellRawGet _
  | .unsafeCellGetMut _ | .unsafeCellIntoInner _
  | .atomicNew _ | .atomicLoad _ | .atomicStore _ | .atomicSwap _
  | .atomicCompareExchange _ | .atomicCompareExchangeWeak _
  | .atomicFetchAdd _ | .atomicFetchSub _ | .atomicFetchAnd _
  | .atomicFetchOr _ | .atomicFetchXor _ | .atomicFetchMax _
  | .atomicFetchMin _ | .atomicAsPtr _ | .atomicGetMut _ | .atomicIntoInner _
  | .atomicFence | .atomicCompilerFence | .spinLoop
  | .resultIsOk _ _ | .resultIsErr _ _
  | .cellNew _ | .cellAsPtr _ | .cellGet _ | .cellSet _
  | .cellReplace _ | .cellGetMut _ | .cellIntoInner _ => none

/-- Check whether `evalConstLit` / empty-decode evaluates `.constant c` cleanly
(`0` `_sparseCasesOn`). -/
@[expose] noncomputable def evalSymConstV2 (c : ConstOperand) : Option Val :=
  match c.lit with
  | .scalar bits =>
    match evalConstLitV2 c.ty (.scalar bits) with
    | .ok v => some v
    | .error _ => none
  | .zeroSized =>
    match c.ty with
    | .struct_ l fs =>
      match decodeValV2 profileV2TargetEndian (.struct_ l fs) [] with
      | .ok (some v) => some v
      | .ok none | .error _ => none
    | .union_ l fs =>
      match decodeValV2 profileV2TargetEndian (.union_ l fs) [] with
      | .ok (some v) => some v
      | .ok none | .error _ => none
    | .adtEnum l vs =>
      match decodeValV2 profileV2TargetEndian (.adtEnum l vs) [] with
      | .ok (some v) => some v
      | .ok none | .error _ => none
    | .fnDef id =>
      match evalConstLitV2 (.fnDef id) .zeroSized with
      | .ok v => some v
      | .error _ => none
    | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
    | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .array _ _
    | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
    | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .unsupported | .fmtFormatter | .fnPtr _ | .unsafeCell _ | .atomic _ =>
      match evalConstLit c.ty .zeroSized with
      | .ok v => some v
      | .error _ => none
  | .rodataBytes bytes =>
    if !isSupportedV2DataTy c.ty then none
    else
      match decodeValV2 profileV2TargetEndian c.ty
          (bytes.map rodataByteToAllocByte) with
      | .ok (some v) => some v
      | .ok none | .error _ => none
  | .rodataRef _ _ _ _ => none
  | .fnPtr _ => none

end Anneal.MirSymExec.V2

end
