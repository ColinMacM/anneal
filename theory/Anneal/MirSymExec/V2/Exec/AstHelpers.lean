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

public section

/-!
# AST & Type Inspection Helpers (`Anneal.MirSymExec.V2.Exec.AstHelpers`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) pure AST, projection, type-inspection, list-indexing, and
cut-site predicates backing `Anneal.MirSymExec.V2.Exec`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.SccSharding

@[expose] def natElem (x : Nat) (xs : List Nat) : Bool :=
  xs.foldr (fun y acc => Nat.beq x y || acc) false

@[expose] def natPairElem (b k : Nat) (xs : List (Nat × Nat)) : Bool :=
  xs.foldr (fun y acc => (Nat.beq b y.1 && Nat.beq k y.2) || acc) false

@[expose] def isCutSiteV2 (cuts : SymCutConfigV2) (b k : Nat) : Bool :=
  (Nat.beq k 0 && natElem b cuts.cutBlocks) || natPairElem b k cuts.cutSites

/-- Total list element lookup matching `Trusted.MirSemantics.getElem?`. -/
@[expose] noncomputable def symGetElem? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => symGetElem? xs n

/-- Total list element update matching `Trusted.MirSemantics.setElem?`. -/
@[expose] noncomputable def symSetElem? {α : Type} :
    List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
    match symSetElem? xs n v with
    | some xs' => some (x :: xs')
    | none => none

/-- `MirTy` structural equality (`Trusted.MirAst.MirTy.beq`). -/
@[expose] noncomputable def symMirTyEq (a b : MirTy) : Bool :=
  MirTy.beq a b

@[expose] def isDerefProj : ProjectionElem → Bool
  | .deref => true
  | .field _ _ => false
  | .constantIndex _ _ _ => false
  | .subslice _ _ _ => false
  | .downcast _ => false
  | .index _ => false
  | .unsupported => false

@[expose] def isSingleDerefProj : List ProjectionElem → Bool
  | [] => false
  | p :: rest =>
    match rest with
    | [] => isDerefProj p
    | _ :: _ => false

@[expose] def isStaticFieldOrIndexProj : ProjectionElem → Bool
  | .field _ _ => true
  | .constantIndex _ _ _ => true
  | .subslice _ _ _ => false
  | .deref => false
  | .downcast _ => false
  | .index _ => false
  | .unsupported => false

@[expose] def isNotOffsetBinOp : BinOp → Bool
  | .add => true
  | .addUnchecked => true
  | .addWithOverflow => true
  | .sub => true
  | .subUnchecked => true
  | .subWithOverflow => true
  | .mul => true
  | .mulUnchecked => true
  | .mulWithOverflow => true
  | .div => true
  | .rem => true
  | .bitXor => true
  | .bitAnd => true
  | .bitOr => true
  | .shl => true
  | .shlUnchecked => true
  | .shr => true
  | .shrUnchecked => true
  | .eq => true
  | .lt => true
  | .le => true
  | .ne => true
  | .ge => true
  | .gt => true
  | .cmp => true
  | .offset => false

@[expose] def asIntTy? : MirTy → Option (IntWidth × Bool)
  | .int w s => some (w, s)
  | .bool => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .ref _ _ => none
  | .rawPtr _ _ | .nonNull _ => none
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
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .adtEnum _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .unsupported => none

@[expose] def isCharTy : MirTy → Bool
  | .char => true
  | .bool => false
  | .int _ _ => false
  | .unit => false
  | .never => false
  | .ordering => false
  | .enum _ => false
  | .tuple _ => false
  | .ref _ _ => false
  | .rawPtr _ _ | .nonNull _ => false
  | .slice _ => false
  | .str => false
  | .array _ _ => false
  | .vec _ => false
  | .box _ => false
  | .rangeTo _ => false
  | .rangeFrom _ => false
  | .range _ => false
  | .option _ => false
  | .struct_ _ _ => false
  | .recAdt _ _ => false
  | .recSelf _ => false
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => false
  | .adtEnum _ _ => false
  | .dynTrait _ => false
  | .dynMetadata _ => false
  | .unsupported => false

@[expose] def isIntCastTargetTy : MirTy → Bool
  | .int _ _ => true
  | .char => true
  | .bool => false
  | .unit => false
  | .never => false
  | .ordering => false
  | .enum _ => false
  | .tuple _ => false
  | .ref _ _ => false
  | .rawPtr _ _ | .nonNull _ => false
  | .slice _ => false
  | .str => false
  | .array _ _ => false
  | .vec _ => false
  | .box _ => false
  | .rangeTo _ => false
  | .rangeFrom _ => false
  | .range _ => false
  | .option _ => false
  | .struct_ _ _ => false
  | .recAdt _ _ => false
  | .recSelf _ => false
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => false
  | .adtEnum _ _ => false
  | .dynTrait _ => false
  | .dynMetadata _ => false
  | .unsupported => false

@[expose] def asTupleFields? : MirTy → Option (List MirTy)
  | .tuple fs => some fs
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .ref _ _ => none
  | .rawPtr _ _ | .nonNull _ => none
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
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .adtEnum _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .unsupported => none

@[expose] noncomputable def asStructFields? : MirTy → Option (List MirTy)
  | .struct_ _ fs => some fs
  | .recAdt id defn =>
    match unfoldRecV2 id defn with
    | .struct_ _ fs => some fs
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
    | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .slice _ | .str | .array _ _
    | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
    | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .slice _ | .str | .array _ _
  | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
  | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none

@[expose] noncomputable def asTupleOrStructFields? : MirTy → Option (List MirTy)
  | .tuple fs => some fs
  | .struct_ _ fs => some fs
  | .recAdt id defn =>
    match unfoldRecV2 id defn with
    | .struct_ _ fs => some fs
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
    | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .slice _ | .str | .array _ _
    | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
    | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .ref _ _ => none
  | .rawPtr _ _ | .nonNull _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .recSelf _ => none
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .adtEnum _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .unsupported => none

/-- Append obligation lists while keeping `appendObs acc [] = acc`
definitionally. -/
@[expose] def appendObs (a b : List SymObligationV2) :
    List SymObligationV2 :=
  match b with
  | [] => a
  | _ :: _ => a ++ b

@[expose] def asRefTy? : MirTy → Option (Mutability × MirTy)
  | .ref m pt => some (m, pt)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .rawPtr _ _ | .nonNull _ => none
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
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .adtEnum _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .unsupported => none

@[expose] def asPtrOrRefTy? : MirTy → Option (Bool × Mutability × MirTy)
  | .ref m pt => some (true, m, pt)
  | .rawPtr m pt => some (false, m, pt)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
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
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ | .nonNull _ => none
  | .adtEnum _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .unsupported => none

@[expose] def asRawPtrTy? : MirTy → Option (Mutability × MirTy)
  | .rawPtr m pt => some (m, pt)
  | .ref _ _ => none
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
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
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ | .nonNull _ => none
  | .adtEnum _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .unsupported => none

@[expose] def asSliceTy? : MirTy → Option MirTy
  | .slice elem => some elem
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .str | .array _ _ | .vec _ | .box _
  | .rangeTo _ | .rangeFrom _ | .range _ | .option _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none

@[expose] def isBoolTy : MirTy → Bool
  | .bool => true
  | .int _ _ => false
  | .unit => false
  | .never => false
  | .char => false
  | .ordering => false
  | .enum _ => false
  | .tuple _ => false
  | .ref _ _ => false
  | .rawPtr _ _ | .nonNull _ => false
  | .slice _ => false
  | .str => false
  | .array _ _ => false
  | .vec _ => false
  | .box _ => false
  | .rangeTo _ => false
  | .rangeFrom _ => false
  | .range _ => false
  | .option _ => false
  | .struct_ _ _ => false
  | .recAdt _ _ => false
  | .recSelf _ => false
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => false
  | .adtEnum _ _ => false
  | .dynTrait _ => false
  | .dynMetadata _ => false
  | .unsupported => false

@[expose] def asTupleOrUnitTy? : MirTy → Option (Option (List MirTy))
  | .unit => some none
  | .tuple fs => some (some fs)
  | .bool => none
  | .int _ _ => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .ref _ _ => none
  | .rawPtr _ _ | .nonNull _ => none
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
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .adtEnum _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .unsupported => none

@[expose] def asArrayTy? : MirTy → Option (MirTy × Nat)
  | .array e n => some (e, n)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .ref _ _ => none
  | .rawPtr _ _ | .nonNull _ => none
  | .slice _ => none
  | .str => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ | .float _ | .simd _ _ _ | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .adtEnum _ _ => none
  | .dynTrait _ => none
  | .dynMetadata _ => none
  | .unsupported => none

@[expose] noncomputable def enumZeroSizedDiscrConst? : MirTy → Option Val
  | .enum ety =>
    if !enumAdmitted ety then none
    else
      match ety.tagRepr, Trusted.MirSemantics.getElem? ety.discriminants 0 with
      | .zeroSized, some disc =>
        some (.scalar ⟨ety.discrWidth, ety.discrSigned,
          truncateBits ety.discrWidth (BitVec.ofNat 128 disc)⟩)
      | .zeroSized, none | .scalar _ _, _ => none
  | .bool | .int _ _ | .unit | .never | .char | .ordering
  | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .slice _ | .str | .array _ _ | .vec _
  | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .adtEnum _ _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none

@[expose] def isZstCopyReprV2 : CopyReprV2 → Bool
  | .zst _ => true
  | .scalar _ | .scalarPair _ | .memoryCopy => false

/-- Expected discriminant integer type for `.discriminant` on `srcTy` (`0`
`_sparseCasesOn`). -/
@[expose] noncomputable def symDiscrTargetTy? : MirTy → Option MirTy
  | .enum ety => some (.int ety.discrWidth ety.discrSigned)
  | .ordering => some (.int .i8 true)
  | .option _ => some (.int .isize true)
  | .adtEnum l _ => some (.int l.discrWidth l.discrSigned)
  | .recAdt _ inner =>
    match inner with
    | .adtEnum l _ => some (.int l.discrWidth l.discrSigned)
    | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
    | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .slice _ | .array _ _
    | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
    | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none
  | .bool | .int _ _ | .unit | .never | .char | .str
  | .tuple _ | .ref _ _ | .rawPtr _ _ | .nonNull _ | .slice _ | .array _ _ | .vec _
  | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .struct_ _ _
  | .recSelf _ | .nonZero _ _ | .float _ | .simd _ _ _ | .dynTrait _ | .dynMetadata _ | .unsupported | .fmtFormatter | .fnDef _ | .fnPtr _ | .union_ _ _ | .unsafeCell _ | .atomic _ => none

/-- Build the post-move optional symbolic field value matching
`liveUninitSlot elemTy` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def movedFieldSym? (elemTy : MirTy) :
    Option SymValV2 :=
  match liveUninitSlot elemTy with
  | .immediate optV =>
    match optV with
    | some v => some (.conc v)
    | none => none
  | .dead => none
  | .indirect _ => none
  | .partialTuple _ => none
  | .movedEnumDiscr _ => none

@[expose] def asFieldProj? : ProjectionElem → Option (FieldIdx × MirTy)
  | .field idx fTy => some (idx, fTy)
  | .deref => none
  | .constantIndex _ _ _ => none
  | .subslice _ _ _ => none
  | .downcast _ => none
  | .index _ => none
  | .unsupported => none

@[expose] noncomputable def symMirTyListEq : List MirTy → List MirTy → Bool
  | [] => fun ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | t1 :: r1 => fun ys =>
    match ys with
    | [] => false
    | t2 :: r2 => symMirTyEq t1 t2 && symMirTyListEq r1 r2

@[expose] def isImmediateSlot : SymSlotV2 → Bool
  | .uninit _ | .val _ | .partialTuple _ => true
  | .dead => false

end Anneal.MirSymExec.V2

end
