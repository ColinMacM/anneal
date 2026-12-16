-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirSemantics.AllocContracts
public import Trusted.MirSemantics.Step.V1Core
public import Trusted.MirSemantics.Step.PlacesV2
public import Trusted.MirSemantics.Step.RvaluesV2

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Small-Step Execution Cluster: `AssignV2` (`Trusted.MirSemantics.Step.AssignV2`)

Profile v2 place-write, copy-hazard, and statement evaluation rules.
-/

/-- Update an immediate `Val` along a non-empty `.field` / `.constantIndex`
projection path in Profile v2. -/
noncomputable def updateValAtProjV2 :
    MirTy → Val → List ProjectionElem → Val → Except FaultKind Val
  | ty, _, [], newVal =>
    if checkValV2 newVal ty then .ok newVal else .error .unsupported
  | .array elem len, .array vs, .constantIndex off minLen fromEnd :: rest, newVal =>
    if !Nat.beq vs.length len then
      .error .unsupported
    else
      match constantIndexOffset len off minLen fromEnd with
      | .error k => .error k
      | .ok idx =>
        match getElem? vs idx with
        | none => .error .undefined
        | some oldElem =>
          match updateValAtProjV2 elem oldElem rest newVal with
          | .error k => .error k
          | .ok elem' =>
            match setElem? vs idx elem' with
            | some vs' => .ok (.array vs')
            | none => .error .unsupported
  | .array elem len, .array vs, .subslice fromIdx toIdx fromEnd :: rest,
    newVal =>
    if !Nat.beq vs.length len then
      .error .unsupported
    else
      match subsliceRange len fromIdx toIdx fromEnd with
      | .error k => .error k
      | .ok (startIdx, subLen) =>
        let oldSub := (vs.drop startIdx).take subLen
        match updateValAtProjV2 (.array elem subLen) (.array oldSub) rest
            newVal with
        | .error k => .error k
        | .ok (.array sub') =>
          if !Nat.beq sub'.length subLen then
            .error .unsupported
          else
            .ok (.array
              (vs.take startIdx ++ sub' ++ vs.drop (startIdx + subLen)))
        | .ok _ => .error .unsupported
  | .tuple fs, .tuple vs, .field idx fTy :: rest, newVal =>
    match getElem? fs idx, getElem? vs idx with
    | some elemTy, some oldElem =>
      if !MirTy.beq elemTy fTy then
        .error .unsupported
      else
        match updateValAtProjV2 elemTy oldElem rest newVal with
        | .error k => .error k
        | .ok elem' =>
          match setElem? vs idx elem' with
          | some vs' => .ok (.tuple vs')
          | none => .error .unsupported
    | _, _ => .error .unsupported
  | .rangeTo (.int .isize false), .rangeTo oldEnd, .field 0 fTy :: rest,
    newVal =>
    if !MirTy.beq (.int .isize false) fTy then
      .error .unsupported
    else
      match updateValAtProjV2 (.int .isize false)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 oldEnd.toNat⟩)
          rest newVal with
      | .error k => .error k
      | .ok (.scalar sv) => .ok (.rangeTo (UInt64.ofNat sv.bits.toNat))
      | .ok _ => .error .unsupported
  | .rangeFrom (.int .isize false), .rangeFrom oldStart, .field 0 fTy :: rest,
    newVal =>
    if !MirTy.beq (.int .isize false) fTy then
      .error .unsupported
    else
      match updateValAtProjV2 (.int .isize false)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 oldStart.toNat⟩)
          rest newVal with
      | .error k => .error k
      | .ok (.scalar sv) => .ok (.rangeFrom (UInt64.ofNat sv.bits.toNat))
      | .ok _ => .error .unsupported
  | .range (.int .isize false), .range oldStart oldEnd, .field idx fTy :: rest,
    newVal =>
    if !MirTy.beq (.int .isize false) fTy then
      .error .unsupported
    else if Nat.beq idx 0 then
      match updateValAtProjV2 (.int .isize false)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 oldStart.toNat⟩)
          rest newVal with
      | .error k => .error k
      | .ok (.scalar sv) => .ok (.range (UInt64.ofNat sv.bits.toNat) oldEnd)
      | .ok _ => .error .unsupported
    else if Nat.beq idx 1 then
      match updateValAtProjV2 (.int .isize false)
          (.scalar ⟨.isize, false, BitVec.ofNat 128 oldEnd.toNat⟩)
          rest newVal with
      | .error k => .error k
      | .ok (.scalar sv) => .ok (.range oldStart (UInt64.ofNat sv.bits.toNat))
      | .ok _ => .error .unsupported
    else
      .error .unsupported

  | .struct_ _ fs, .tuple vs, .field idx fTy :: rest, newVal =>
    match getElem? fs idx, getElem? vs idx with
    | some elemTy, some oldElem =>
      if !MirTy.beq elemTy fTy then
        .error .unsupported
      else
        match updateValAtProjV2 elemTy oldElem rest newVal with
        | .error k => .error k
        | .ok elem' =>
          match setElem? vs idx elem' with
          | some vs' => .ok (.tuple vs')
          | none => .error .unsupported
    | _, _ => .error .unsupported
  | .recAdt id defn, .tuple vs, .field idx fTy :: rest, newVal =>
    match unfoldRecV2 id defn with
    | .struct_ _ fs =>
      match getElem? fs idx, getElem? vs idx with
      | some elemTy, some oldElem =>
        if !MirTy.beq elemTy fTy then
          .error .unsupported
        else
          match updateValAtProjV2 elemTy oldElem rest newVal with
          | .error k => .error k
          | .ok elem' =>
            match setElem? vs idx elem' with
            | some vs' => .ok (.tuple vs')
            | none => .error .unsupported
      | _, _ => .error .unsupported
    | _ => .error .unsupported
  | .union_ l fs, .bytes bs, .field idx fTy :: rest, newVal =>
    if !isSupportedV2DataTy (.union_ l fs) then
      .error .unsupported
    else
      match layoutOfTyV2 (.union_ l fs), getElem? fs idx with
      | some uLay, some elemTy =>
        if !Nat.beq bs.length uLay.size || !unionBytesNoProv bs ||
            !MirTy.beq elemTy fTy then
          .error .unsupported
        else
          match layoutOfTyV2 elemTy with
          | none => .error .unsupported
          | some fLay =>
            if !Nat.ble fLay.size bs.length then
              .error .unsupported
            else
              let updRes : Except FaultKind Val :=
                match rest with
                | [] =>
                  if checkValV2 newVal elemTy then .ok newVal
                  else .error .unsupported
                | _ :: _ =>
                  match decodeValV2 profileV2TargetEndian elemTy
                      (bs.take fLay.size) with
                  | .error k => .error k
                  | .ok none => .error .undefined
                  | .ok (some oldElem) =>
                    updateValAtProjV2 elemTy oldElem rest newVal
              match updRes with
              | .error k => .error k
              | .ok elem' =>
                match encodeValV2 profileV2TargetEndian elemTy elem' with
                | .error k => .error k
                | .ok fBytes =>
                  if !unionBytesNoProv fBytes then
                    .error .unsupported
                  else
                    match overwriteBytesAt bs 0 fBytes with
                    | some bs' => .ok (.bytes bs')
                    | none => .error .unsupported
      | _, _ => .error .unsupported
  | _, _, _, _ => .error .unsupported

/-- Validate a non-deref `.field` / `.constantIndex` projection tail against
`baseTy` before rvalue evaluation (`eval_rvalue_into_place` destination-first
order), returning `.error .undefined` for out-of-bounds `ConstantIndex`,
`.error .unsupported` for ill-typed or unmodeled projections, or `.ok leafTy`.
Tuple and struct fields validate alike, as `updateValAtProjV2` updates both.
-/
noncomputable def validatePlaceProjV2 :
    MirTy → List ProjectionElem → Except FaultKind MirTy
  | ty, [] => .ok ty
  | .array elem len, .constantIndex off minLen fromEnd :: rest =>
    match constantIndexOffset len off minLen fromEnd with
    | .error k => .error k
    | .ok _ => validatePlaceProjV2 elem rest
  | .array elem len, .subslice fromIdx toIdx fromEnd :: rest =>
    match subsliceRange len fromIdx toIdx fromEnd with
    | .error k => .error k
    | .ok (_, subLen) => validatePlaceProjV2 (.array elem subLen) rest
  | .tuple fs, .field idx fTy :: rest
  | .struct_ _ fs, .field idx fTy :: rest
  | .union_ _ fs, .field idx fTy :: rest =>
    match getElem? fs idx with
    | some t =>
      if MirTy.beq t fTy then validatePlaceProjV2 t rest
      else .error .unsupported
    | none => .error .unsupported
  | .recAdt id defn, .field idx fTy :: rest =>
    match unfoldRecV2 id defn with
    | .struct_ _ fs =>
      match getElem? fs idx with
      | some t =>
        if MirTy.beq t fTy then validatePlaceProjV2 t rest
        else .error .unsupported
      | none => .error .unsupported
    | _ => .error .unsupported
  | .rangeTo (.int .isize false), .field 0 fTy :: rest
  | .rangeFrom (.int .isize false), .field 0 fTy :: rest =>
    if MirTy.beq (.int .isize false) fTy then
      validatePlaceProjV2 (.int .isize false) rest
    else .error .unsupported
  | .range (.int .isize false), .field idx fTy :: rest =>
    if (Nat.beq idx 0 || Nat.beq idx 1) &&
        MirTy.beq (.int .isize false) fTy then
      validatePlaceProjV2 (.int .isize false) rest
    else .error .unsupported
  | _, _ => .error .unsupported

/-- Destination of a Profile v2 store, resolved by `resolvePlaceDestV2`
before the value to store is computed: an unprojected local `localId`, a
projected local `localId`, a resolved indirect-local sub-place, the pointee
type `pointee` (with layout `lay`) of a dereferenced pointer local, a
dereferenced projected sub-place, or the leaf (type `leafTy`, at offset `off`
of allocation `aid`) of a slice element place `(*p)[i].rest`. The `*At`
variants carry the reduced access alignment `alignLog2` for under-aligned
`#[repr(packed)]` place paths while leaving aligned destinations unchanged. -/
inductive PlaceDestV2 where
  | local (localId : LocalId)
  | localProj (localId : LocalId) (baseTy : MirTy)
      (projs : List ProjectionElem)
  | indirectProj (leafTy : MirTy) (mplace : MemPlace) (subOff : Nat)
  | indirectProjAt (leafTy : MirTy) (mplace : MemPlace)
      (subOff alignLog2 : Nat)
  | deref (pointee : MirTy) (lay : LayoutData) (pv : PtrVal)
  | derefProjected (pointee : MirTy) (ptLay : LayoutData)
      (leafTy : MirTy) (subOff : Nat) (pv : PtrVal)
  | derefProjectedAt (pointee : MirTy) (ptLay : LayoutData)
      (leafTy : MirTy) (subOff alignLog2 : Nat) (pv : PtrVal)
  | derefSlice (leafTy : MirTy) (aid : AllocId) (off : Nat)
  | derefSliceAt (leafTy : MirTy) (aid : AllocId) (off alignLog2 : Nat)

/-- Resolve the destination `dst : Place` of a Profile v2 store against
`locals` and `mem`, without accessing the destination itself.

This is the place evaluation that `rustc` performs before it evaluates an
assignment's rvalue (`compiler/rustc_const_eval/src/interpret/step.rs:157-162`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub fn eval_rvalue_into_place(
> ...
>     let dest = self.eval_place(place)?;"

and `lean-miri` matches (`Miri/Interpreter/Rvalue.lean:49-53`: "Destination
evaluation is always first"). For `(*ptr)` (optionally followed by sub-
projections) it reads the pointer value out of `ptr`'s slot and checks the
pointer's static type, but checks nothing about the pointed-to allocation.
Those access checks belong to the store itself (`writePlaceDestV2`). An
unprojected local resolves to the local itself; whether it is stored in place
or in its stack allocation is decided at the store, as `rustc` does for
`Place::Local`.

`.index` projections are first replaced by the value of their index local
(`resolveIndexProjsV2`), as `eval_place` reads them. A slice element place
`(*p)[i].rest` is the one projection that inspects the pointed-to allocation
here: its element address must be in bounds of the slice and of a live
allocation (`sliceElemAddrV2`), because `rustc` projects slice elements with
an in-bounds pointer offset during place evaluation.

Stores through `*const T` or `&T` return `.undefined`. MIR type checking
makes that arm unreachable. -/
noncomputable def resolvePlaceDestV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dst : Place)
    (dstTy : MirTy) : Except FaultKind PlaceDestV2 :=
  match dst.projection with
  | [] => .ok (.local dst.localId)
  | projs0 =>
    match resolveIndexProjsV2 bodyLocals locals mem projs0 with
    | .error k => .error k
    | .ok projs =>
      match projs with
      | [] => .ok (.local dst.localId)
      | [.deref] =>
        match getElem? bodyLocals dst.localId, getElem? locals dst.localId with
        | some _, some .dead => .error .undefined
        | some ptrTy, some slot =>
          match ptrTy with
          | .ref ptrMut pt | .rawPtr ptrMut pt =>
            if isUnsizedTy pt || !MirTy.beq pt dstTy then
              .error .unsupported
            else if !Mutability.beq ptrMut .mut then
              .error .undefined
            else
              match layoutOfTyV2 pt with
              | none => .error .unsupported
              | some lay =>
                let ptrRes : Except FaultKind (Option Val) :=
                  match slot with
                  | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
                  | .immediate optVal => .ok optVal
                  | .indirect mplace => loadIndirectV2 mem ptrTy mplace
                match ptrRes with
                | .error k => .error k
                | .ok none => .error .undefined
                | .ok (some (.ptr pv)) => .ok (.deref pt lay pv)
                | .ok (some _) => .error .unsupported
          | _ => .error .unsupported
        | _, _ => .error .unsupported
      | .deref :: rest =>
        match getElem? bodyLocals dst.localId, getElem? locals dst.localId with
        | some _, some .dead => .error .undefined
        | some ptrTy, some slot =>
          match ptrTy with
          | .ref ptrMut pt | .rawPtr ptrMut pt =>
            if isUnsizedTy pt then
              if !Mutability.beq ptrMut .mut then
                .error .undefined
              else
                match pt with
                | .slice elem =>
                  let ptrRes : Except FaultKind (Option Val) :=
                    match slot with
                    | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
                    | .immediate optVal => .ok optVal
                    | .indirect mplace => loadIndirectV2 mem ptrTy mplace
                  match ptrRes with
                  | .error k => .error k
                  | .ok none => .error .undefined
                  | .ok (some (.slicePtr p len)) =>
                    match sliceElemAddrV2 mem elem p len.toNat rest with
                    | .error k => .error k
                    | .ok (leafTy, aid, off) =>
                      if !MirTy.beq leafTy dstTy then
                        .error .unsupported
                      else
                        match rest with
                        | [_] => .ok (.derefSlice leafTy aid off)
                        | _ =>
                          match underAlignedPlaceAlignV2 ptrTy
                              (.deref :: rest) with
                          | some effAlign =>
                            .ok (.derefSliceAt leafTy aid off effAlign)
                          | none => .ok (.derefSlice leafTy aid off)
                  | .ok (some _) => .error .unsupported
                | _ => .error .unsupported
            else if !Mutability.beq ptrMut .mut then
              .error .undefined
            else
              match layoutOfTyV2 pt, projectMemoryLayoutV2 pt rest with
              | none, _ => .error .unsupported
              | _, .error k => .error k
              | some ptLay, .ok (leafTy, subOff) =>
                if !MirTy.beq leafTy dstTy then
                  .error .unsupported
                else
                  let ptrRes : Except FaultKind (Option Val) :=
                    match slot with
                    | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
                    | .immediate optVal => .ok optVal
                    | .indirect mplace => loadIndirectV2 mem ptrTy mplace
                  match ptrRes with
                  | .error k => .error k
                  | .ok none => .error .undefined
                  | .ok (some (.ptr pv)) =>
                    match underAlignedPlaceAlignV2 ptrTy (.deref :: rest) with
                    | some effAlign =>
                      .ok (.derefProjectedAt pt ptLay leafTy subOff effAlign pv)
                    | none => .ok (.derefProjected pt ptLay leafTy subOff pv)
                  | .ok (some _) => .error .unsupported
          | _ => .error .unsupported
        | _, _ => .error .unsupported
      | projs =>
        match getElem? bodyLocals dst.localId, getElem? locals dst.localId with
        | some _, some .dead => .error .undefined
        | some baseTy, some (.immediate _) =>
          match validatePlaceProjV2 baseTy projs with
          | .error k => .error k
          | .ok leafTy =>
            if !MirTy.beq leafTy dstTy then
              .error .unsupported
            else
              .ok (.localProj dst.localId baseTy projs)
        | some baseTy, some (.indirect mplace) =>
          match projectMemoryLayoutV2 baseTy projs with
          | .error k => .error k
          | .ok (leafTy, subOff) =>
            if !MirTy.beq leafTy dstTy then
              .error .unsupported
            else
              match underAlignedPlaceAlignV2 baseTy projs with
              | some effAlign =>
                .ok (.indirectProjAt leafTy mplace subOff effAlign)
              | none => .ok (.indirectProj leafTy mplace subOff)
        | _, _ => .error .unsupported

/-- Store `val` of type `dstTy` at the destination `dest` resolved by
`resolvePlaceDestV2`, against the current `locals` and `mem`. Supports
unprojected locals, dereference stores `(*ptr) = val`, and projected
field/`ConstantIndex` places (requiring provenance-backed live aligned
in-bounds storage).

A deref store uses the same access rules as `readPlaceV2`, implemented by
`storeIndirectV2` → `writeBytes`. Non-empty writes also require a `.mut`
allocation (`WriteToReadOnly`). A zero-sized write performs no mutation
(`src/behavior-considered-undefined.md:57`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`):

> "A mutation is any write of more than 0 bytes which overlaps with any of the
> relevant bytes (even if that write does not change the memory contents)." -/
noncomputable def writePlaceDestV2 (locals : List LocalSlot)
    (mem : MemoryState) (dest : PlaceDestV2) (dstTy : MirTy) (val : Val) :
    Except FaultKind (List LocalSlot × MemoryState) :=
  if !checkValV2 val dstTy then
    .error .unsupported
  else
    match dest with
    | .local localId =>
      match getElem? locals localId with
      | none => .error .unsupported
      | some .dead => .error .undefined
      | some (.immediate _) | some (.partialTuple _) | some (.movedEnumDiscr _) =>
        match setElem? locals localId (.immediate (some val)) with
        | some locals1 => .ok (locals1, mem)
        | none => .error .unsupported
      | some (.indirect mplace) =>
        match storeIndirectV2 mem dstTy mplace val with
        | .ok mem1 => .ok (locals, mem1)
        | .error k => .error k
    | .deref pt lay pv =>
      match pv.allocId with
      -- No provenance: only a zero-sized write at a non-null
      -- aligned address is accepted. Null is rejected even for
      -- ZSTs (conservative). See the matching arm of `readPlaceV2`.
      | none =>
        if Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then
          .error .undefined
        else
          match encodeValV2 profileV2TargetEndian pt val with
          | .error k => .error k
          | .ok [] => .ok (locals, mem)
          | .ok (_ :: _) => .error .unsupported
      | some aid =>
        match findAllocation aid mem.allocations with
        | none => .error .undefined
        | some a =>
          if Nat.blt 0 lay.size &&
              (!a.live || !Mutability.beq a.mutability .mut) then
            .error .undefined
          else
            match storeIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ val with
            | .ok mem1 => .ok (locals, mem1)
            | .error k => .error k
    | .localProj localId baseTy projs =>
      match getElem? locals localId with
      | none => .error .unsupported
      | some .dead => .error .undefined
      | some (.immediate (some oldVal)) =>
        match updateValAtProjV2 baseTy oldVal projs val with
        | .error k => .error k
        | .ok updated =>
          match setElem? locals localId (.immediate (some updated)) with
          | some locals1 => .ok (locals1, mem)
          | none => .error .unsupported
      | some (.immediate none) =>
        match baseTy, projs with
        | .union_ l fs, [.field _ _] =>
          if !isSupportedV2DataTy (.union_ l fs) then
            .error .unsupported
          else
            match layoutOfTyV2 (.union_ l fs) with
            | none => .error .unsupported
            | some uLay =>
              match updateValAtProjV2 (.union_ l fs)
                  (.bytes (List.replicate uLay.size .uninit)) projs val with
              | .error k => .error k
              | .ok updated =>
                match setElem? locals localId (.immediate (some updated)) with
                | some locals1 => .ok (locals1, mem)
                | none => .error .unsupported
        | _, _ => .error .unsupported
      | some (.partialTuple _) | some (.movedEnumDiscr _) => .error .unsupported
      | some (.indirect mplace) =>
        match projectMemoryLayoutV2 baseTy projs with
        | .error k => .error k
        | .ok (leafTy, subOff) =>
          if !MirTy.beq leafTy dstTy then
            .error .unsupported
          else
            match underAlignedPlaceAlignV2 baseTy projs with
            | some effAlign =>
              match storeIndirectAtV2 mem leafTy
                  ⟨mplace.allocId, mplace.offset + subOff⟩ effAlign val with
              | .ok mem1 => .ok (locals, mem1)
              | .error k => .error k
            | none =>
              match storeIndirectV2 mem leafTy ⟨mplace.allocId, mplace.offset + subOff⟩ val with
              | .ok mem1 => .ok (locals, mem1)
              | .error k => .error k
    | .indirectProj leafTy mplace subOff =>
      match storeIndirectV2 mem leafTy ⟨mplace.allocId, mplace.offset + subOff⟩ val with
      | .ok mem1 => .ok (locals, mem1)
      | .error k => .error k
    | .indirectProjAt leafTy mplace subOff alignLog2 =>
      match storeIndirectAtV2 mem leafTy ⟨mplace.allocId, mplace.offset + subOff⟩
          alignLog2 val with
      | .ok mem1 => .ok (locals, mem1)
      | .error k => .error k
    | .derefProjected _pt ptLay leafTy subOff pv =>
      match pv.allocId with
      | none =>
        if Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 ptLay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 ptLay.alignLog2)) 0 then
          .error .undefined
        else
          match encodeValV2 profileV2TargetEndian leafTy val with
          | .error k => .error k
          | .ok [] => .ok (locals, mem)
          | .ok (_ :: _) => .error .unsupported
      | some aid =>
        match findAllocation aid mem.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live ||
              !isInBounds a pv.offsetBytes.toNat ptLay.size ||
              !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 then
            .error .undefined
          else
            match storeIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ val with
            | .ok mem1 => .ok (locals, mem1)
            | .error k => .error k
    | .derefProjectedAt _pt ptLay leafTy subOff alignLog2 pv =>
      match pv.allocId with
      | none =>
        if Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 ptLay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 ptLay.alignLog2)) 0 then
          .error .undefined
        else
          match encodeValV2 profileV2TargetEndian leafTy val with
          | .error k => .error k
          | .ok [] => .ok (locals, mem)
          | .ok (_ :: _) => .error .unsupported
      | some aid =>
        match findAllocation aid mem.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live ||
              !isInBounds a pv.offsetBytes.toNat ptLay.size ||
              !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 then
            .error .undefined
          else
            match storeIndirectAtV2 mem leafTy
                ⟨aid, pv.offsetBytes.toNat + subOff⟩ alignLog2 val with
            | .ok mem1 => .ok (locals, mem1)
            | .error k => .error k
    | .derefSlice leafTy aid off =>
      match findAllocation aid mem.allocations with
      | none => .error .undefined
      | some a =>
        if !a.live then
          .error .undefined
        else
          match storeIndirectV2 mem leafTy ⟨aid, off⟩ val with
          | .ok mem1 => .ok (locals, mem1)
          | .error k => .error k
    | .derefSliceAt leafTy aid off alignLog2 =>
      match findAllocation aid mem.allocations with
      | none => .error .undefined
      | some a =>
        if !a.live then
          .error .undefined
        else
          match storeIndirectAtV2 mem leafTy ⟨aid, off⟩ alignLog2 val with
          | .ok mem1 => .ok (locals, mem1)
          | .error k => .error k

/-- Write `val` into `dst : Place` in Profile v2, resolving `dst` and storing
to it against the same `locals` and `mem` (`resolvePlaceDestV2`, then
`writePlaceDestV2`). Assignments resolve their destination before evaluating
their rvalue instead (see `evalStatementV2`). -/
noncomputable def writePlaceV2 (bodyLocals : List MirTy) (locals : List LocalSlot)
    (mem : MemoryState) (dst : Place) (dstTy : MirTy) (val : Val) :
    Except FaultKind (List LocalSlot × MemoryState) :=
  match resolvePlaceDestV2 bodyLocals locals mem dst dstTy with
  | .error k => .error k
  | .ok dest => writePlaceDestV2 locals mem dest dstTy val

/-- Determine the static pointee/destination type of `dst : Place` in
Profile v2. Fast-paths `[]` and `[.deref]` inline so proofs unfolding only
`placeStaticTyV2` do not need to unfold `placeProjectedTyV2`. -/
noncomputable def placeStaticTyV2 (bodyLocals : List MirTy) (dst : Place) :
    Option MirTy :=
  match getElem? bodyLocals dst.localId, dst.projection with
  | some ty, [] => some ty
  | some (.ref _ pt), [.deref] | some (.rawPtr _ pt), [.deref] =>
    if isUnsizedTy pt then none else some pt
  | _, [] | _, [.deref] => none
  | _, _ => placeProjectedTyV2 bodyLocals dst

/-- Representation class governing whether `StatementKind.assign` copies a
sized Profile v2 value as zero bytes (`zst`), as a padding-free immediate
(`scalar` / `scalarPair`), or via `copy_nonoverlapping` memory copy
(`memoryCopy`).

In MIR (`compiler/rustc_middle/src/mir/syntax.rs:328-335`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "We currently require that the LHS place not overlap with any place read as
> part of computation of the RHS for some rvalues. This requirement is under
> discussion in [#68364]. Specifically, overlap is permitted only for
> assignments of a type with `BackendRepr::Scalar | BackendRepr::ScalarPair`
> where all the scalar fields are
> [`Scalar::Initialized`][rustc_abi::Scalar::Initialized]."

In `rustc_const_eval`'s `copy_op_no_validate`
(`compiler/rustc_const_eval/src/interpret/place.rs:901-922, 970-977`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "If the source has padding, we want to always do a mem-to-mem copy to ensure
> consistent padding in the target independent of layout choices."
> "left_size + right_size != src.layout().size"
> "BackendRepr::Memory { .. } => true,"
> "Setting `nonoverlapping` here only has an effect when we don't hit the
> fast-path above, but that should at least match what LLVM does where `memcpy`
> is also only used when the type does not have Scalar/ScalarPair layout."
> "self.mem_copy(src.ptr(), dest.ptr(), dest_size, /*nonoverlapping*/ true)?;"

Vendored `lean-miri` (`vendor/lean-miri/Miri/Interpreter/Place.lean`,
lines 339-381, commit `c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`,
`copyRuntimePlaceNoValidate`) mirrors this directly:

> "`copy.memoryCopy` enforces `nonoverlapping = true` (per `PlaceCopyHooks` and
> `Allocation.copyRepeatedly`), so any overlapping copy with initialized bytes
> fails with `.copyRangesOverlap` UB before reaching deinitialization"

Thus `Rvalue::Use` and per-field `Aggregate` writes take the non-overlapping
memory-copy path whenever `size > 0` and either the type has
`BackendRepr::Memory` (arrays `[T; N]` with `N > 0` and non-ZST `T`, tuples
with `>= 3` scalars, or alignment-inflated tuples such as `([u64; 0], u32, u32)`
and `([u32; 0], u8)` where aggregate alignment exceeds scalar alignment per
`rustc_abi::LayoutCalculator::univariant`) or has padding bytes
(`src_has_padding = true`, e.g. `(u32, bool)` or `(u32, u8)`). -/
inductive CopyReprV2 where
  | zst (alignLog2 : Nat)
  | scalar (alignLog2 : Nat)
  | scalarPair (elemAlignLog2 : Nat)
  | memoryCopy

/-- Accumulator for flattening tuple fields when classifying `CopyReprV2`. -/
inductive TupleCopyPayloadV2 where
  | none
  | oneScalar (alignLog2 : Nat)
  | twoScalars (elemAlignLog2 : Nat)
  | memory

mutual
  /-- Classify `ty` into its `CopyReprV2` representation class. -/
  noncomputable def copyReprOfTyV2 : MirTy → CopyReprV2
    | .unit | .never | .fnDef _ => .zst 0
    | .bool | .ordering => .scalar 0
    | .int w _ | .nonZero w _ => .scalar (intLayout w).alignLog2
    | .float w => .scalar (intLayout w.bitsWidth).alignLog2
    | .fnPtr _ => .scalar 3
    | .unsafeCell inner | .atomic inner => copyReprOfTyV2 inner
    | .char => .scalar 2
    | .enum ety =>
      if !enumAdmitted ety then
        .memoryCopy
      else
        match ety.tagRepr with
        | .zeroSized => .zst 0
        | .scalar tagW _ => .scalar (intLayout tagW).alignLog2
    | .rangeTo (.int .isize false) | .rangeFrom (.int .isize false)
    | .dynMetadata _ => .scalar 3
    | .range (.int .isize false) => .scalarPair 3
    -- A `Box<T>` handle is a pointer (`Unique<T>`), so `rustc` gives it the
    -- reference's `Scalar`/`ScalarPair` representation.
    | .ref _ pt | .rawPtr _ pt | .box pt =>
      if isUnsizedTy pt then .scalarPair 3 else .scalar 3
    | .array elem len =>
      match copyReprOfTyV2 elem with
      | .zst a => .zst a
      | .scalar a | .scalarPair a =>
        if Nat.beq len 0 then .zst a else .memoryCopy
      | .memoryCopy =>
        if Nat.beq len 0 then
          match layoutOfArrayV2 elem with
          | some l => .zst l.alignLog2
          | none => .memoryCopy
        else
          .memoryCopy
    | .tuple fs =>
      let (maxA, payload) := copyReprOfTupleFieldsV2 fs
      match payload with
      | .none => .zst maxA
      | .oneScalar a => if Nat.ble maxA a then .scalar a else .memoryCopy
      | .twoScalars a => if Nat.ble maxA a then .scalarPair a else .memoryCopy
      | .memory => .memoryCopy
    -- `Option<T>` stays `.memoryCopy` (the strictest class) even where `rustc`
    -- picks `Scalar`/`ScalarPair`: a `None` payload is uninit, so we do not
    -- claim the immediate-copy path. A `Vec` handle (pointer, capacity,
    -- length) has three scalars and is therefore `BackendRepr::Memory`.
    -- Structs (recursive or not) and payload enums, whose field order, tag,
    -- and padding come from `rustc`'s layout, are classified as `.zst` only
    -- when `layoutOfArrayV2` validates a zero-sized layout (`size = 0`, e.g.
    -- ZST structs/single-variant enums whose copy transfers no bytes) and
    -- `.memoryCopy` otherwise. An inline back edge has no layout.
    | .struct_ l fs =>
      match layoutOfArrayV2 (.struct_ l fs) with
      | some lay =>
        if Nat.beq lay.size 0 then .zst lay.alignLog2 else .memoryCopy
      | none => .memoryCopy
    | .union_ l fs =>
      match layoutOfArrayV2 (.union_ l fs) with
      | some lay =>
        if Nat.beq lay.size 0 then .zst lay.alignLog2 else .memoryCopy
      | none => .memoryCopy
    | .adtEnum l vs =>
      match layoutOfArrayV2 (.adtEnum l vs) with
      | some lay =>
        if Nat.beq lay.size 0 then .zst lay.alignLog2 else .memoryCopy
      | none => .memoryCopy
    | .option _ | .vec _ | .recAdt _ _ | .recSelf _ | .slice _
    | .str | .fmtFormatter | .simd _ _ _ | .dynTrait _ | .rangeTo _ | .rangeFrom _
    | .range _ | .unsupported => .memoryCopy

  noncomputable def copyReprOfTupleFieldsV2 :
      List MirTy → Nat × TupleCopyPayloadV2
    | [] => (0, .none)
    | f :: fs =>
      let (restMaxA, restPayload) := copyReprOfTupleFieldsV2 fs
      match copyReprOfTyV2 f with
      | .zst fa => (Nat.max fa restMaxA, restPayload)
      | .scalar fa =>
        let nextPayload :=
          match restPayload with
          | .none => .oneScalar fa
          | .oneScalar a1 =>
            if Nat.beq fa a1 then .twoScalars fa else .memory
          | .twoScalars _ | .memory => .memory
        (Nat.max fa restMaxA, nextPayload)
      | .scalarPair fa =>
        let nextPayload :=
          match restPayload with
          | .none => .twoScalars fa
          | _ => .memory
        (Nat.max fa restMaxA, nextPayload)
      | .memoryCopy => (restMaxA, .memory)
end

/-- Return `true` iff `ty` copies through `copy_nonoverlapping` (`size > 0`
with `BackendRepr::Memory` or layout padding). -/
noncomputable def isMemoryCopyReprTyV2 (ty : MirTy) : Bool :=
  match copyReprOfTyV2 ty with
  | .memoryCopy => true
  | _ => false

/-- Normalized projection step inside an unpromoted immediate local slot. -/
inductive ImmProjStepV2 where
  | field (idx : Nat)
  | index (idx : Nat)
  | subslice (startIdx len : Nat)

/-- Storage span of a place for `Assign` overlap / in-place aliasing checks. -/
inductive CopyPlaceSpanV2 where
  | memRange (allocId : AllocId) (offset size : Nat)
  | immPath (localId : LocalId) (steps : List ImmProjStepV2)

/-- Symmetric prefix relation on immediate-local projection paths: two paths in
the same immediate local overlap iff one is a prefix of the other (or two array
index/subslice steps at the same level overlap on at least one element). -/
noncomputable def immProjPrefixSymV2 :
    List ImmProjStepV2 → List ImmProjStepV2 → Bool
  | [], _ => true
  | _, [] => true
  | .field i :: r1, .field j :: r2 => Nat.beq i j && immProjPrefixSymV2 r1 r2
  | .index i :: r1, .index j :: r2 => Nat.beq i j && immProjPrefixSymV2 r1 r2
  | .subslice s1 l1 :: _, .subslice s2 l2 :: _ =>
    Nat.blt 0 l1 && Nat.blt 0 l2 &&
      Nat.blt s1 (s2 + l2) && Nat.blt s2 (s1 + l1)
  | .subslice s l :: _, .index i :: _ =>
    Nat.blt 0 l && Nat.ble s i && Nat.blt i (s + l)
  | .index i :: _, .subslice s l :: _ =>
    Nat.blt 0 l && Nat.ble s i && Nat.blt i (s + l)
  | _, _ => false

/-- Return `true` when two `CopyPlaceSpanV2` storage spans overlap on `> 0`
bytes (or share an immediate-local sub-place prefix). -/
noncomputable def copySpansOverlapV2 : CopyPlaceSpanV2 → CopyPlaceSpanV2 → Bool
  | .memRange a1 off1 sz1, .memRange a2 off2 sz2 =>
    Nat.beq a1 a2 && Nat.blt 0 sz1 && Nat.blt 0 sz2 &&
      Nat.blt off1 (off2 + sz2) && Nat.blt off2 (off1 + sz1)
  | .immPath l1 p1, .immPath l2 p2 =>
    Nat.beq l1 l2 && immProjPrefixSymV2 p1 p2
  | _, _ => false

/-- Normalize a non-deref projection path on an immediate local of `baseTy`. -/
noncomputable def normalizeImmProjPathV2 :
    MirTy → List ProjectionElem → Option (List ImmProjStepV2)
  | _, [] => some []
  | .tuple fs, .field idx fTy :: rest | .struct_ _ fs, .field idx fTy :: rest =>
    match getElem? fs idx with
    | some elemTy =>
      if !MirTy.beq elemTy fTy then none
      else (normalizeImmProjPathV2 elemTy rest).map (.field idx :: ·)
    | none => none
  -- Union fields all overlap at byte offset 0, so a validated field path
  -- normalizes to `[]` (whole-union span), preserving disjointness for
  -- distinct locals and outer struct/tuple sibling fields while detecting
  -- any same-union overlap.
  | .union_ _ fs, .field idx fTy :: rest =>
    match getElem? fs idx with
    | some elemTy =>
      if !MirTy.beq elemTy fTy then none
      else (normalizeImmProjPathV2 elemTy rest).map (fun _ => [])
    | none => none
  | .rangeTo (.int .isize false), .field 0 fTy :: rest
  | .rangeFrom (.int .isize false), .field 0 fTy :: rest =>
    if !MirTy.beq (.int .isize false) fTy then none
    else (normalizeImmProjPathV2 (.int .isize false) rest).map (.field 0 :: ·)
  | .range (.int .isize false), .field idx fTy :: rest =>
    if !Nat.blt idx 2 || !MirTy.beq (.int .isize false) fTy then none
    else
      (normalizeImmProjPathV2 (.int .isize false) rest).map (.field idx :: ·)
  -- A recursive struct's fields are those of its unfolding (`unfoldRecV2`),
  -- as for `projectMemoryLayoutV2`.
  | .recAdt id defn, .field idx fTy :: rest =>
    match unfoldRecV2 id defn with
    | .struct_ _ fs =>
      match getElem? fs idx with
      | some elemTy =>
        if !MirTy.beq elemTy fTy then none
        else (normalizeImmProjPathV2 elemTy rest).map (.field idx :: ·)
      | none => none
    | _ => none
  -- The `Some` payload is the only sub-place of an immediate `Option`, so it
  -- is normalized as field `0`; a write to the whole `Option` overlaps it.
  | .option inner, .downcast 1 :: .field 0 fTy :: rest =>
    if !MirTy.beq inner fTy then none
    else (normalizeImmProjPathV2 inner rest).map (.field 0 :: ·)
  -- Payload enum downcasts (`MirTy.adtEnum` and recursive payload enums
  -- `MirTy.recAdt _ (.adtEnum _)`): variants share the enum's storage at
  -- variant-dependent offsets, so a validated downcast path normalizes to `[]`
  -- (whole-enum span), preserving disjointness for distinct locals and outer
  -- struct/tuple sibling fields while detecting any same-enum overlap.
  | ty, .downcast vi :: rest =>
    let isField := match rest with | .field _ _ :: _ => true | _ => false
    if !isField then none
    else
      match adtVariantPayloadV2 ty vi with
      | some pTy => (normalizeImmProjPathV2 pTy rest).map (fun _ => [])
      | none => none
  | .array elem len, .constantIndex off minLen fromEnd :: rest =>
    match constantIndexOffset len off minLen fromEnd with
    | .ok idx => (normalizeImmProjPathV2 elem rest).map (.index idx :: ·)
    | .error _ => none
  | .array elem len, .subslice fromIdx toIdx fromEnd :: rest =>
    match subsliceRange len fromIdx toIdx fromEnd with
    | .ok (startIdx, subLen) =>
      match normalizeImmProjPathV2 (.array elem subLen) rest with
      | none => none
      | some [] => some [.subslice startIdx subLen]
      | some (.index i :: tail) => some (.index (startIdx + i) :: tail)
      | some (.subslice s l :: tail) => some (.subslice (startIdx + s) l :: tail)
      | some (.field _ :: _) => none
    | .error _ => none
  | _, _ => none

/-- Compute the `CopyPlaceSpanV2` of a resolved assignment destination `dest`
of type `dstTy` against pre-rvalue `locals`. -/
noncomputable def destCopySpanV2 (locals : List LocalSlot) (dest : PlaceDestV2)
    (dstTy : MirTy) : Option CopyPlaceSpanV2 :=
  match dest with
  | .local lid =>
    match getElem? locals lid with
    | some (.indirect mplace) =>
      (layoutOfTyV2 dstTy).map (fun lay => .memRange mplace.allocId mplace.offset lay.size)
    | some (.immediate _) | some (.partialTuple _) | some (.movedEnumDiscr _) => some (.immPath lid [])
    | _ => none
  | .localProj lid baseTy projs =>
    match getElem? locals lid with
    | some (.indirect mplace) =>
      match projectMemoryLayoutV2 baseTy projs, layoutOfTyV2 dstTy with
      | .ok (_, subOff), some lay =>
        some (.memRange mplace.allocId (mplace.offset + subOff) lay.size)
      | _, _ => none
    | some (.immediate _) | some (.partialTuple _) | some (.movedEnumDiscr _) =>
      (normalizeImmProjPathV2 baseTy projs).map (.immPath lid ·)
    | _ => none
  | .indirectProj leafTy mplace subOff
  | .indirectProjAt leafTy mplace subOff _ =>
    (layoutOfTyV2 leafTy).map (fun lay =>
      .memRange mplace.allocId (mplace.offset + subOff) lay.size)
  | .deref _ lay pv =>
    pv.allocId.map (fun aid => .memRange aid pv.offsetBytes.toNat lay.size)
  | .derefProjected _ _ leafTy subOff pv
  | .derefProjectedAt _ _ leafTy subOff _ pv =>
    match pv.allocId, layoutOfTyV2 leafTy with
    | some aid, some lay =>
      some (.memRange aid (pv.offsetBytes.toNat + subOff) lay.size)
    | _, _ => none
  | .derefSlice leafTy aid off
  | .derefSliceAt leafTy aid off _ =>
    (layoutOfTyV2 leafTy).map (fun lay => .memRange aid off lay.size)

/-- Append an array element index `idx` to a normalized immediate-local path,
folding into a trailing `.subslice s _` step when writing into an array
subslice destination. -/
noncomputable def appendArrayIndexStepV2 (idx : Nat) :
    List ImmProjStepV2 → List ImmProjStepV2
  | [] => [.index idx]
  | [.subslice s _] => [.index (s + idx)]
  | step :: rest => step :: appendArrayIndexStepV2 idx rest

/-- Sub-destination span for field/element `idx` of an `AggregateTuple`
(`isArray = false`) or `AggregateArray` (`isArray = true`) written into `base`
of aggregate type `aggTy`. -/
noncomputable def destAggregateSubSpanV2 (base : CopyPlaceSpanV2)
    (aggTy elemTy : MirTy) (isArray : Bool) (idx : Nat) :
    Option CopyPlaceSpanV2 :=
  match base with
  | .immPath lid [] =>
    let step := if isArray then ImmProjStepV2.index idx else .field idx
    some (.immPath lid ([] ++ [step]))
  | .immPath lid steps =>
    if isArray then
      some (.immPath lid (appendArrayIndexStepV2 idx steps))
    else
      some (.immPath lid (steps ++ [.field idx]))
  | .memRange aid baseOff _ =>
    if isArray then
      (layoutOfTyV2 elemTy).map (fun lay =>
        .memRange aid (baseOff + idx * lay.size) lay.size)
    else
      match aggTy with
      | .tuple [.int w _, .bool] =>
        if Nat.beq idx 0 then
          some (.memRange aid baseOff (intLayout w).size)
        else if Nat.beq idx 1 then
          some (.memRange aid (baseOff + (intLayout w).size) 1)
        else
          none
      | _ => none

/-- Sub-destination span for the `Some` payload of an `AggregateOption` written
into `base`. -/
noncomputable def destOptionSomeSpanV2 (base : CopyPlaceSpanV2)
    (elemTy : MirTy) : Option CopyPlaceSpanV2 :=
  match base with
  | .immPath lid steps => some (.immPath lid (steps ++ [.field 0]))
  | .memRange aid baseOff _ =>
    match optionSomeOffsetV2 elemTy, layoutOfTyV2 elemTy with
    | some someOff, some lay =>
      some (.memRange aid (baseOff + someOff) lay.size)
    | _, _ => none

/-- Compute the `CopyPlaceSpanV2` of a source `Place` against pre-rvalue
`locals` and `mem`, matching `readPlaceV2` and `placeAddrV2` on `.index`,
`.slicePtr` (`sliceElemAddrV2`), and downcast projections
(`projectMemoryPlaceV2`). -/
noncomputable def srcPlaceCopySpanV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place) :
    Option CopyPlaceSpanV2 :=
  match getElem? bodyLocals place.localId, getElem? locals place.localId with
  | some baseTy, some slot =>
    match place.projection with
    | [] =>
      match slot with
      | .indirect mplace =>
        (layoutOfTyV2 baseTy).map (fun lay =>
          .memRange mplace.allocId mplace.offset lay.size)
      | .immediate _ | .partialTuple _ | .movedEnumDiscr _ => some (.immPath place.localId [])
      | .dead => none
    | .deref :: rest =>
      match baseTy with
      | .ref _ pt | .rawPtr _ pt =>
        let ptrOpt : Option Val :=
          match slot with
          | .immediate optVal => optVal
          | .indirect mplace =>
            match loadIndirectV2 mem baseTy mplace with
            | .ok optVal => optVal
            | .error _ => none
          | .dead | .partialTuple _ | .movedEnumDiscr _ => none
        match ptrOpt with
        | some (.ptr pv) =>
          match pv.allocId with
          | none => none
          | some aid =>
            if rest.isEmpty then
              (layoutOfTyV2 pt).map (fun lay =>
                .memRange aid pv.offsetBytes.toNat lay.size)
            else
              match resolveIndexProjsV2 bodyLocals locals mem rest with
              | .error _ => none
              | .ok rest' =>
                match projectMemoryLayoutV2 pt rest' with
                | .ok (leafTy, subOff) =>
                  (layoutOfTyV2 leafTy).map (fun lay =>
                    .memRange aid (pv.offsetBytes.toNat + subOff) lay.size)
                | .error _ =>
                  match projectMemoryPlaceV2 mem aid pv.offsetBytes.toNat pt
                      [] rest' with
                  | .ok (leafTy, off) =>
                    (layoutOfTyV2 leafTy).map (fun lay =>
                      .memRange aid off lay.size)
                  | .error _ => none
        | some (.slicePtr p len) =>
          match pt with
          | .slice elem =>
            match resolveIndexProjsV2 bodyLocals locals mem rest with
            | .error _ => none
            | .ok rest' =>
              match sliceElemAddrV2 mem elem p len.toNat rest' with
              | .ok (leafTy, aid, off) =>
                (layoutOfTyV2 leafTy).map (fun lay =>
                  .memRange aid off lay.size)
              | .error _ => none
          | _ => none
        | _ => none
      | _ => none
    | projs =>
      match resolveIndexProjsV2 bodyLocals locals mem projs with
      | .error _ => none
      | .ok projs' =>
        match slot with
        | .indirect mplace =>
          -- A place through a variant resolves as a move out of it does
          -- (`moveLocalPlaceV2`), reading the enum at the downcast.
          if projsHaveDowncastV2 projs' then
            match projectMemoryPlaceV2 mem mplace.allocId mplace.offset baseTy
                [] projs' with
            | .ok (leafTy, off) =>
              (layoutOfTyV2 leafTy).map (fun lay =>
                .memRange mplace.allocId off lay.size)
            | .error _ => none
          else
            match projectMemoryLayoutV2 baseTy projs' with
            | .ok (leafTy, subOff) =>
              (layoutOfTyV2 leafTy).map (fun lay =>
                .memRange mplace.allocId (mplace.offset + subOff) lay.size)
            | .error _ => none
        | .immediate _ | .partialTuple _ | .movedEnumDiscr _ =>
          (normalizeImmProjPathV2 baseTy projs').map (.immPath place.localId ·)
        | .dead => none
  | _, _ => none

/-- Compute the `CopyPlaceSpanV2` of an `Operand` (`none` for `.constant`). -/
noncomputable def operandCopySpanV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) :
    Operand → Option CopyPlaceSpanV2
  | .copy p | .move p => srcPlaceCopySpanV2 bodyLocals locals mem p
  | .constant _ => none

/-- Compute the storage span of the pointer local read when evaluating a
`.deref` projection in an `Aggregate` operand (`none` for `.constant` or
operands without `.deref`; `some none` when a `.deref` operand's base pointer
local has an unresolved storage span). -/
noncomputable def operandDerefBaseSpanV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) :
    Operand → Option (Option CopyPlaceSpanV2)
  | .copy p | .move p =>
    let hasDeref :=
      p.projection.any (fun e => match e with | .deref => true | _ => false)
    if hasDeref then
      some (srcPlaceCopySpanV2 bodyLocals locals mem
        { localId := p.localId, projection := [] })
    else
      none
  | .constant _ => none

/-- Check whether any runtime `.index idxLocal` local read while evaluating
`op` is overwritten by an earlier field write in `writtenSpans`. Fails closed
(`true`) whenever `writtenSpans` is non-empty and an index local has an
unresolved storage span (`none`). -/
noncomputable def operandIndexClobberedByV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState)
    (writtenSpans : List CopyPlaceSpanV2) : Operand → Bool
  | .copy p | .move p =>
    p.projection.any fun elem =>
      match elem with
      | .index idxLid =>
        match srcPlaceCopySpanV2 bodyLocals locals mem
            { localId := idxLid, projection := [] } with
        | none => !writtenSpans.isEmpty
        | some idxSpan =>
          writtenSpans.any (fun w => copySpansOverlapV2 w idxSpan)
      | _ => false
  | .constant _ => false

/-- Walk aggregate operands left-to-right matching `rustc`'s `write_aggregate`
(`compiler/rustc_const_eval/src/interpret/step.rs:334-340`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "for (field_index, operand) in operands.iter_enumerated() {"
> "    let field_dest = self.project_field(&variant_dest, field_index)?;"
> "    let op = self.eval_operand(operand, Some(field_dest.layout))?;"
> "    self.copy_op_no_validate(&op, &field_dest, /*allow_transmute*/ false)?;"
> "}"

and vendored `lean-miri`'s `Miri.Interpreter.writeAggregate`
(`vendor/lean-miri/Miri/Interpreter/Aggregate.lean:42-74`, commit
`c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`), which loops over
`[:operands.size]` and executes `h.copyOpNoValidate choice operand field false`.
If an earlier field write `writtenSpans` overlaps a later operand's source
span, the pointer local read by a later `.deref` operand, or any runtime
`.index` local read by a later operand, fail closed with `.error .unsupported`;
if operand `idx` overlaps its own destination field span and
`isMemoryCopyReprTyV2 fieldTy`, fault `.error .undefined` (`copy_nonoverlapping`
UB). A non-constant operand whose source span cannot be resolved also fails
closed with `.error .unsupported` whenever either check could apply (an earlier
field was written, or `fieldTy` copies through memory). -/
noncomputable def checkAggregateCopyHazardLoopV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (baseSpan : CopyPlaceSpanV2)
    (aggTy : MirTy) (isArray : Bool) (idx : Nat)
    (writtenSpans : List CopyPlaceSpanV2) :
    List MirTy → List Operand → Except FaultKind Unit
  | [], [] => .ok ()
  | fieldTy :: restTys, op :: restOps =>
    let opSpanOpt := operandCopySpanV2 bodyLocals locals mem op
    let unresolved :=
      match op, opSpanOpt with
      | .constant _, _ => false
      | _, none => true
      | _, some _ => false
    let clobberedByEarlier :=
      match opSpanOpt with
      | none => false
      | some opSpan => writtenSpans.any (fun w => copySpansOverlapV2 w opSpan)
    let ptrClobberedByEarlier :=
      match operandDerefBaseSpanV2 bodyLocals locals mem op with
      | none => false
      | some none => !writtenSpans.isEmpty
      | some (some ptrSpan) =>
        writtenSpans.any (fun w => copySpansOverlapV2 w ptrSpan)
    let indexClobberedByEarlier :=
      operandIndexClobberedByV2 bodyLocals locals mem writtenSpans op
    if clobberedByEarlier then
      .error .unsupported
    else if unresolved &&
        (!writtenSpans.isEmpty || isMemoryCopyReprTyV2 fieldTy) then
      .error .unsupported
    else if ptrClobberedByEarlier then
      .error .unsupported
    else if indexClobberedByEarlier then
      .error .unsupported
    else
      match destAggregateSubSpanV2 baseSpan aggTy fieldTy isArray idx with
      | none =>
        let wholeOverlap :=
          match opSpanOpt with
          | none => false
          | some opSpan => copySpansOverlapV2 baseSpan opSpan
        if wholeOverlap then
          .error .unsupported
        else
          checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan aggTy
            isArray (idx + 1) (baseSpan :: writtenSpans) restTys restOps
      | some subSpan =>
        let selfOverlap :=
          match opSpanOpt with
          | none => false
          | some opSpan => copySpansOverlapV2 subSpan opSpan
        if selfOverlap && isMemoryCopyReprTyV2 fieldTy then
          .error .undefined
        else
          checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan aggTy
            isArray (idx + 1) (subSpan :: writtenSpans) restTys restOps
  | _, _ => .error .unsupported

/-- Post-store non-overlap and in-place aggregate hazard check for Profile v2
`StatementKind.assign`. Fast-paths non-copy rvalues and immediate/ZST `.use`
assignments definitionally so proof obligations on scalar, pointer, slice, and
zero-sized copies reduce by `rfl`.

For `Rvalue.repeat_`, this matches `rustc`'s `write_repeat`
(`compiler/rustc_const_eval/src/interpret/step.rs:366-388`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let first = self.project_index(&dest, 0)?;"
> "self.copy_op(&src, &first)?;"
> "self.mem_copy_repeatedly("
> "    first_ptr,"
> "    rest_ptr,"
> "    elem_size,"
> "    length - 1,"
> "    /*nonoverlapping:*/ true,"
> ")?;"

and vendored `lean-miri`'s `Miri.Interpreter.writeRepeat`
(`vendor/lean-miri/Miri/Interpreter/Aggregate.lean:76-95`, commit
`c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`):

> "Positive lengths copy once and replicate the resulting bytes; the source can
> alias the destination, so evaluating/copying every element would be
> incorrect."

Accordingly, when `count > 0` and `isMemoryCopyReprTyV2 elemTy`, only overlap
between `op` and element `0` (`first`) faults `.undefined`; overlap with
elements `1..count` is well-defined because `copy_op` copies `src` into element
`0` once before `mem_copy_repeatedly` replicates element `0` into the remaining
elements. -/
noncomputable def checkAssignCopyHazardV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dest : PlaceDestV2)
    (dstTy : MirTy) : Rvalue → Except FaultKind Unit
  | .use (.copy src) | .use (.move src)
  | .useRetag (.copy src) | .useRetag (.move src) =>
    if !isMemoryCopyReprTyV2 dstTy then
      .ok ()
    else
      match destCopySpanV2 locals dest dstTy,
          srcPlaceCopySpanV2 bodyLocals locals mem src with
      | some dSpan, some sSpan =>
        if copySpansOverlapV2 dSpan sSpan then
          .error .undefined
        else
          .ok ()
      | _, _ => .error .unsupported
  | .aggregateTuple fields =>
    match copyReprOfTyV2 dstTy with
    | .zst _ => .ok ()
    | _ =>
      match dstTy, destCopySpanV2 locals dest dstTy with
      | .tuple fieldTys, some baseSpan =>
        checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan dstTy false
          0 [] fieldTys fields
      | _, _ => .error .unsupported
  | .aggregateStruct _ fields =>
    match copyReprOfTyV2 dstTy with
    | .zst _ => .ok ()
    | _ =>
      match dstTy, destCopySpanV2 locals dest dstTy with
      | .struct_ _ fieldTys, some baseSpan =>
        checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan dstTy
          false 0 [] fieldTys fields
      -- A recursive struct's fields have the types of its one-step unfolding,
      -- which `evalRvalueV2` checks the operands against.
      | .recAdt id defn, some baseSpan =>
        match unfoldRecV2 id defn with
        | .struct_ _ fieldTys =>
          checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan dstTy
            false 0 [] fieldTys fields
        | _ => .error .unsupported
      | _, _ => .error .unsupported
  | .aggregateAdtEnum _ variantIdx fields =>
    -- A variant without fields copies no operand.
    if fields.isEmpty then
      .ok ()
    else
      match copyReprOfTyV2 dstTy with
      | .zst _ => .ok ()
      | _ =>
        match adtVariantsV2 dstTy, destCopySpanV2 locals dest dstTy with
        | some vs, some baseSpan =>
          match getElem? vs variantIdx with
          | some (.struct_ _ fieldTys) =>
            if fields.any (fun op =>
                match operandCopySpanV2 bodyLocals locals mem op with
                | some opSpan => copySpansOverlapV2 baseSpan opSpan
                | none => false) then
              .error .unsupported
            else
              checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan
                dstTy false 0 [] fieldTys fields
          | _ => .error .unsupported
        | _, _ => .error .unsupported
  | .aggregateArray elemTy elems =>
    match copyReprOfTyV2 dstTy with
    | .zst _ => .ok ()
    | _ =>
      match destCopySpanV2 locals dest dstTy with
      | some baseSpan =>
        checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan dstTy true
          0 [] (List.replicate elems.length elemTy) elems
      | none => .error .unsupported
  | .repeat_ op elemTy count =>
    if Nat.beq count 0 || !isMemoryCopyReprTyV2 elemTy then
      .ok ()
    else
      match op with
      | .constant _ => .ok ()
      | .copy src | .move src =>
        match destCopySpanV2 locals dest dstTy,
            srcPlaceCopySpanV2 bodyLocals locals mem src with
        | some baseSpan, some opSpan =>
          match destAggregateSubSpanV2 baseSpan dstTy elemTy true 0 with
          | some firstSpan =>
            if copySpansOverlapV2 firstSpan opSpan then
              .error .undefined
            else
              .ok ()
          | none =>
            if copySpansOverlapV2 baseSpan opSpan then
              .error .unsupported
            else
              .ok ()
        | _, _ => .error .unsupported
  | .use (.constant _) | .useRetag (.constant _)
  | .binaryOp _ _ _ | .unaryOp _ _ | .cast _ _ _ | .discriminant _
  | .ref _ _ | .addressOf _ _ | .fakeAddressOf _ | .aggregateRangeTo _ _
  | .aggregateRangeFrom _ _ | .aggregateOrdering _
  | .aggregateRawPtr _ _ _ _ | .reifyFnPtr _ _ _ | .unsupported => .ok ()
  | .aggregateUnion _ _ (.constant _) => .ok ()
  | .aggregateUnion unionTy fieldIdx (.copy src)
  | .aggregateUnion unionTy fieldIdx (.move src) =>
    match unionTy with
    | .union_ _ fs =>
      if !MirTy.beq dstTy unionTy then
        .error .unsupported
      else
        match getElem? fs fieldIdx with
        | none => .error .unsupported
        | some fTy =>
          if !isMemoryCopyReprTyV2 fTy then
            .ok ()
          else
            match destCopySpanV2 locals dest dstTy,
                srcPlaceCopySpanV2 bodyLocals locals mem src,
                layoutOfTyV2 fTy with
            | some baseSpan, some opSpan, some fLay =>
              let fieldSpan : CopyPlaceSpanV2 :=
                match baseSpan with
                | .memRange aid off _ => .memRange aid off fLay.size
                | .immPath lid steps => .immPath lid steps
              if copySpansOverlapV2 fieldSpan opSpan then
                .error .undefined
              else
                .ok ()
            | _, _, _ => .error .unsupported
    | _ => .error .unsupported
  | .aggregateRange elemTy startOp endOp =>
    match copyReprOfTyV2 dstTy with
    | .zst _ => .ok ()
    | _ =>
      match destCopySpanV2 locals dest dstTy with
      | some baseSpan =>
        checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan dstTy
          false 0 [] [elemTy, elemTy] [startOp, endOp]
      | none => .error .unsupported
  -- `None` and constant payloads perform no place-to-place copy; `Some(op)`
  -- checks whether `op` overlaps the `Some` payload destination when `elemTy`
  -- copies through memory (`write_aggregate` / `writeAggregate`).
  | .aggregateOption _ _ none
  | .aggregateOption _ _ (some (.constant _)) => .ok ()
  | .aggregateOption _ elemTy (some (.copy src))
  | .aggregateOption _ elemTy (some (.move src)) =>
    if !isMemoryCopyReprTyV2 elemTy then
      .ok ()
    else
      match destCopySpanV2 locals dest dstTy,
          srcPlaceCopySpanV2 bodyLocals locals mem src with
      | some baseSpan, some opSpan =>
        match destOptionSomeSpanV2 baseSpan elemTy with
        | some someSpan =>
          if copySpansOverlapV2 someSpan opSpan then
            .error .undefined
          else
            .ok ()
        | none =>
          if copySpansOverlapV2 baseSpan opSpan then
            .error .unsupported
          else
            .ok ()
      | _, _ => .error .unsupported

/-- Planned memory/tag action for `StatementKind.setDiscriminant` on a
validated enum type and variant index (`rustc_const_eval`'s `tag_for_variant`
and `write_discriminant` in
`compiler/rustc_const_eval/src/interpret/discriminant.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
inductive SetDiscrActionV2 where
  | noopSingle
  | writeTag (tagOff : Nat) (tagAlignLog2 : Nat) (tagBytes : List AllocByte)
  | checkUntaggedAdt (l : AdtEnumLayout)
  | checkUntaggedOptionBool
  | checkUntaggedOptionBox
  | checkUntaggedOptionVec

/-- Compute the `SetDiscrActionV2` for writing variant `variantIdx` of enum
type `dstTy`, checking variant index bounds (`.unsupported`), uninhabited
variants (`.undefined`, matching `UninhabitedEnumVariantWritten`), and tag/niche
encoding (`adtTagValueV2` / `EnumTagRepr` / `Option`). -/
noncomputable def planSetDiscriminantV2 (endian : TargetEndian) (dstTy : MirTy)
    (variantIdx : Nat) : Except FaultKind SetDiscrActionV2 :=
  match dstTy with
  | .enum ety =>
    if !enumAdmitted ety || !Nat.blt variantIdx ety.discriminants.length then
      .error .unsupported
    else
      match ety.tagRepr with
      | .zeroSized => .ok .noopSingle
      | .scalar tagW _ =>
        match getElem? ety.discriminants variantIdx with
        | some d =>
          let t := (truncateBits tagW (BitVec.ofNat 128 d)).toNat
          .ok (.writeTag 0 (intLayout tagW).alignLog2
            ((encodeUInt endian tagW.byteSize t).map
              (fun b => AllocByte.init b none)))
        | none => .error .unsupported
  | .ordering =>
    if Nat.beq variantIdx 0 then
      .ok (.writeTag 0 0 [AllocByte.init 255 none])
    else if Nat.beq variantIdx 1 then
      .ok (.writeTag 0 0 [AllocByte.init 0 none])
    else if Nat.beq variantIdx 2 then
      .ok (.writeTag 0 0 [AllocByte.init 1 none])
    else
      .error .unsupported
  | .option inner =>
    if !Nat.blt variantIdx 2 then
      .error .unsupported
    else if Nat.beq variantIdx 1 && !isInhabitedV2Ty inner then
      .error .undefined
    else
      match inner with
      | .bool =>
        if Nat.beq variantIdx 0 then
          .ok (.writeTag 0 0 [AllocByte.init 2 none])
        else
          .ok .checkUntaggedOptionBool
      | .unit =>
        .ok (.writeTag 0 0 [AllocByte.init (UInt8.ofNat variantIdx) none])
      | .box _ =>
        if Nat.beq variantIdx 0 then
          .ok (.writeTag 0 3 (List.replicate 8 (AllocByte.init 0 none)))
        else
          .ok .checkUntaggedOptionBox
      | .vec e =>
        match layoutOfTyV2 e with
        | none => .error .unsupported
        | some eLay =>
          if Nat.beq eLay.size 0 then
            .error .unsupported
          else if Nat.beq variantIdx 0 then
            .ok (.writeTag vecCapOffsetV2 3
              ((encodeUInt endian 8 vecNoneNicheV2).map
                (fun b => AllocByte.init b none)))
          else
            .ok .checkUntaggedOptionVec
      | _ =>
        if !isSizedNoRefV2Ty inner || !isOptionPayloadSupportedV2 inner then
          .error .unsupported
        else
          match layoutOfTyV2 inner with
          | none => .error .unsupported
          | some lay =>
            let tagSz := Nat.pow 2 lay.alignLog2
            .ok (.writeTag 0 lay.alignLog2
              ((encodeUInt endian tagSz variantIdx).map
                (fun b => AllocByte.init b none)))
  | .adtEnum l vs | .recAdt _ (.adtEnum l vs) =>
    match layoutOfTyV2 dstTy with
    | none => .error .unsupported
    | some _ =>
      match getElem? vs variantIdx with
      | none => .error .unsupported
      | some vStruct =>
        if !isInhabitedV2Ty vStruct then
          .error .undefined
        else
          match l.encoding with
          | .empty => .error .undefined
          | .single =>
            if Nat.beq variantIdx l.tagValidStart then .ok .noopSingle
            else .error .undefined
          | .direct =>
            match adtTagValueV2 l variantIdx with
            | none => .error .unsupported
            | some t =>
              .ok (.writeTag l.tagOffset (intLayout l.tagWidth).alignLog2
                ((encodeUInt endian l.tagWidth.byteSize t).map
                  (fun b => AllocByte.init b none)))
          | .niche u _ _ _ =>
            if Nat.beq variantIdx u then
              .ok (.checkUntaggedAdt l)
            else
              match adtTagValueV2 l variantIdx with
              | none => .error .unsupported
              | some t =>
                .ok (.writeTag l.tagOffset (intLayout l.tagWidth).alignLog2
                  ((encodeUInt endian l.tagWidth.byteSize t).map
                    (fun b => AllocByte.init b none)))
  | _ => .error .unsupported

/-- Execute a planned `SetDiscrActionV2` against allocation `aid` at `baseOff`
with effective place alignment `placeAlignLog2` in Profile v2 memory. -/
noncomputable def execSetDiscrMemV2 (mem : MemoryState)
    (aid baseOff placeAlignLog2 : Nat) (action : SetDiscrActionV2)
    (variantIdx : Nat) : Except FaultKind MemoryState :=
  match action with
  | .noopSingle => .ok mem
  | .writeTag tagOff tagAlignLog2 tagBytes =>
    match findAllocation aid mem.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !Mutability.beq a.mutability .mut ||
          !isAligned a baseOff placeAlignLog2 then
        .error .undefined
      else
        let effTagAlign :=
          Nat.min (restrictAlignForOffsetV2 placeAlignLog2 tagOff) tagAlignLog2
        writeBytes mem ⟨aid, baseOff + tagOff⟩ effTagAlign tagBytes
  | .checkUntaggedAdt l =>
    match findAllocation aid mem.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isAligned a baseOff placeAlignLog2 then
        .error .undefined
      else
        let tagSz := l.tagWidth.byteSize
        let effTagAlign :=
          Nat.min (restrictAlignForOffsetV2 placeAlignLog2 l.tagOffset)
            (intLayout l.tagWidth).alignLog2
        match readBytes mem ⟨aid, baseOff + l.tagOffset⟩ tagSz effTagAlign with
        | .error k => .error k
        | .ok tagBytes =>
          match adtDecodeTagBytesV2 profileV2TargetEndian l tagBytes with
          | .error k => .error k
          | .ok none => .error .undefined
          | .ok (some w) =>
            if Nat.beq w variantIdx then .ok mem else .error .undefined
  | .checkUntaggedOptionBool =>
    match findAllocation aid mem.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isAligned a baseOff placeAlignLog2 then
        .error .undefined
      else
        match readBytes mem ⟨aid, baseOff⟩ 1 0 with
        | .error k => .error k
        | .ok tagBytes =>
          if anyByteHasProv tagBytes then
            .error .unsupported
          else
            match initBytes? tagBytes with
            | some [b] =>
              if Nat.beq b.toNat 0 || Nat.beq b.toNat 1 then .ok mem
              else .error .undefined
            | _ => .error .undefined
  | .checkUntaggedOptionBox =>
    match findAllocation aid mem.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isAligned a baseOff placeAlignLog2 then
        .error .undefined
      else
        match readBytes mem ⟨aid, baseOff⟩ 8 (Nat.min placeAlignLog2 3) with
        | .error k => .error k
        | .ok tagBytes =>
          if isAllZeroNoProv tagBytes then
            .error .undefined
          else
            match initBytes? tagBytes, readPtrProv? tagBytes with
            | some raw, some prov =>
              if prov.isNone &&
                  Nat.beq (decodeUInt profileV2TargetEndian raw) 0 then
                .error .undefined
              else
                .ok mem
            | _, _ => .error .undefined
  | .checkUntaggedOptionVec =>
    match findAllocation aid mem.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isAligned a baseOff placeAlignLog2 then
        .error .undefined
      else
        let effTagAlign :=
          Nat.min (restrictAlignForOffsetV2 placeAlignLog2 vecCapOffsetV2) 3
        match readBytes mem ⟨aid, baseOff + vecCapOffsetV2⟩ 8 effTagAlign with
        | .error k => .error k
        | .ok tagBytes =>
          if anyByteHasProv tagBytes then
            .error .unsupported
          else
            match initBytes? tagBytes with
            | some raw =>
              if Nat.blt (decodeUInt profileV2TargetEndian raw) isizeMaxBytes then
                .ok mem
              else
                .error .undefined
            | none => .error .undefined

/-- Evaluate `StatementKind.setDiscriminant place variantIdx` in Profile v2,
matching `rustc_const_eval::interpret::InterpCx::eval_statement` and
`write_discriminant`. -/
noncomputable def evalSetDiscriminantV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place)
    (variantIdx : Nat) : Except FaultKind (List LocalSlot × MemoryState) :=
  match placeStaticTyV2 bodyLocals place with
  | none => .error .unsupported
  | some dstTy =>
    match place.projection, dstTy with
    | [], .option (.ref _ _) =>
      if !Nat.blt variantIdx 2 then
        .error .unsupported
      else
        match getElem? locals place.localId with
        | none => .error .unsupported
        | some .dead => .error .undefined
        | some (.immediate optVal) =>
          if Nat.beq variantIdx 0 then
            match setElem? locals place.localId (.immediate (some (.optionVal none))) with
            | some locals1 => .ok (locals1, mem)
            | none => .error .unsupported
          else
            match optVal with
            | some (.optionVal (some _)) => .ok (locals, mem)
            | some (.optionVal none) | none => .error .undefined
            | some _ => .error .unsupported
        | some _ => .error .unsupported
    | projs0, _ =>
      match planSetDiscriminantV2 profileV2TargetEndian dstTy variantIdx with
      | .error k => .error k
      | .ok action =>
        match projs0 with
        | [] =>
          match getElem? locals place.localId with
          | none => .error .unsupported
          | some .dead => .error .undefined
          | some (.partialTuple _) | some (.movedEnumDiscr _) => .error .unsupported
          | some (.indirect mplace) =>
            match layoutOfTyV2 dstTy with
            | none => .error .unsupported
            | some lay =>
              match execSetDiscrMemV2 mem mplace.allocId mplace.offset
                  lay.alignLog2 action variantIdx with
              | .error k => .error k
              | .ok mem1 => .ok (locals, mem1)
          | some (.immediate _) =>
            match action with
            | .noopSingle => .ok (locals, mem)
            | _ =>
              match dstTy with
              | .enum ety =>
                match setElem? locals place.localId
                    (.immediate (some (.enumVal ety variantIdx))) with
                | some locals1 => .ok (locals1, mem)
                | none => .error .unsupported
              | .ordering =>
                let ordVal : OrderingVal :=
                  if Nat.beq variantIdx 0 then .less
                  else if Nat.beq variantIdx 1 then .equal
                  else .greater
                match setElem? locals place.localId
                    (.immediate (some (.ordering ordVal))) with
                | some locals1 => .ok (locals1, mem)
                | none => .error .unsupported
              | _ =>
                match promoteLocalToMemory bodyLocals locals mem place.localId with
                | .error k => .error k
                | .ok (_, mplace, locals1, mem1) =>
                  match layoutOfTyV2 dstTy with
                  | none => .error .unsupported
                  | some lay =>
                    match execSetDiscrMemV2 mem1 mplace.allocId mplace.offset
                        lay.alignLog2 action variantIdx with
                    | .error k => .error k
                    | .ok mem2 => .ok (locals1, mem2)
        | .deref :: _ =>
          match resolvePlaceDestV2 bodyLocals locals mem place dstTy with
          | .error k => .error k
          | .ok dest =>
            match dest with
            | .deref _pt lay pv =>
              match pv.allocId with
              | none =>
                match action with
                | .noopSingle => .ok (locals, mem)
                | _ => .error .undefined
              | some aid =>
                match execSetDiscrMemV2 mem aid pv.offsetBytes.toNat
                    lay.alignLog2 action variantIdx with
                | .error k => .error k
                | .ok mem1 => .ok (locals, mem1)
            | .derefProjected _pt ptLay leafTy subOff pv =>
              match layoutOfTyV2 leafTy with
              | none => .error .unsupported
              | some leafLay =>
                match pv.allocId with
                | none =>
                  match action with
                  | .noopSingle =>
                    if Nat.beq subOff 0 then .ok (locals, mem)
                    else .error .undefined
                  | _ => .error .undefined
                | some aid =>
                  match findAllocation aid mem.allocations with
                  | none => .error .undefined
                  | some a =>
                    if !a.live ||
                        !isInBounds a pv.offsetBytes.toNat ptLay.size ||
                        !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 then
                      .error .undefined
                    else
                      match execSetDiscrMemV2 mem aid (pv.offsetBytes.toNat + subOff)
                          leafLay.alignLog2 action variantIdx with
                      | .error k => .error k
                      | .ok mem1 => .ok (locals, mem1)
            | .derefProjectedAt _pt ptLay _leafTy subOff alignLog2 pv =>
              match pv.allocId with
              | none =>
                match action with
                | .noopSingle =>
                  if Nat.beq subOff 0 then .ok (locals, mem)
                  else .error .undefined
                | _ => .error .undefined
              | some aid =>
                match findAllocation aid mem.allocations with
                | none => .error .undefined
                | some a =>
                  if !a.live ||
                      !isInBounds a pv.offsetBytes.toNat ptLay.size ||
                      !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 then
                    .error .undefined
                  else
                    match execSetDiscrMemV2 mem aid (pv.offsetBytes.toNat + subOff)
                        alignLog2 action variantIdx with
                    | .error k => .error k
                    | .ok mem1 => .ok (locals, mem1)
            | .derefSlice leafTy aid off =>
              match layoutOfTyV2 leafTy, findAllocation aid mem.allocations with
              | none, _ => .error .unsupported
              | _, none => .error .undefined
              | some leafLay, some a =>
                if !a.live then
                  .error .undefined
                else
                  match execSetDiscrMemV2 mem aid off leafLay.alignLog2 action variantIdx with
                  | .error k => .error k
                  | .ok mem1 => .ok (locals, mem1)
            | .derefSliceAt _leafTy aid off alignLog2 =>
              match findAllocation aid mem.allocations with
              | none => .error .undefined
              | some a =>
                if !a.live then
                  .error .undefined
                else
                  match execSetDiscrMemV2 mem aid off alignLog2 action variantIdx with
                  | .error k => .error k
                  | .ok mem1 => .ok (locals, mem1)
            | _ => .error .unsupported
        | _ =>
          match resolveIndexProjsV2 bodyLocals locals mem projs0 with
          | .error k => .error k
          | .ok projs' =>
            match promoteLocalToMemory bodyLocals locals mem place.localId with
            | .error k => .error k
            | .ok (baseTy, mplace, locals1, mem1) =>
              match projectMemoryLayoutV2 baseTy projs' with
              | .error k => .error k
              | .ok (leafTy, subOff) =>
                if !MirTy.beq leafTy dstTy then
                  .error .unsupported
                else
                  match layoutOfTyV2 leafTy with
                  | none => .error .unsupported
                  | some leafLay =>
                    let effAlign :=
                      (underAlignedPlaceAlignV2 baseTy projs').getD leafLay.alignLog2
                    match execSetDiscrMemV2 mem1 mplace.allocId
                        (mplace.offset + subOff) effAlign action variantIdx with
                    | .error k => .error k
                    | .ok mem2 => .ok (locals1, mem2)

/-- Whether a `PlaceMention` of `place`, whose leaf type `readPlaceV2` found
to be `ty`, is refused because the leaf is zero-sized (or has no layout) and
`place` goes through a deref. Non-zero raw-pointer projection offsets already
fault with `.undefined` in `readDerefProjectedV2` without live in-bounds
provenance; zero-offset zero-sized reads check neither bounds nor liveness
(`readBytes`), so refusing zero-sized leaves behind a deref here remains a
conservative fail-closed rule (see `evalStatementV2`). -/
noncomputable def placeMentionZstDerefV2 (place : Place) (ty : MirTy) :
    Bool :=
  match place.projection with
  | .deref :: _ =>
    match layoutOfTyV2 ty with
    | some lay => Nat.beq lay.size 0
    | none => true
  | _ => false

/-- Whether `place` is exactly `*p` for a local `p` of type `&[T]`,
`&mut [T]`, `&str`, `&mut str`, `*const [T]`, or `*mut [T]`. Such a place is
unsized, so `readPlaceV2` cannot read it; `match *s { [a, b, c] => .., _ =>
.. }` mentions it (`PlaceMention((*_1))`) before reading `PtrMetadata(copy
_1)` and the elements. -/
noncomputable def placeMentionSliceDerefV2 (bodyLocals : List MirTy)
    (place : Place) : Bool :=
  match place.projection, getElem? bodyLocals place.localId with
  | [.deref], some (.ref _ (.slice _))
  | [.deref], some (.ref _ .str)
  | [.deref], some (.rawPtr _ (.slice _)) => true
  | _, _ => false

/-- Evaluate the place of `.placeMention place` against `locals` and `mem`
and discard it (see `evalStatementV2`).

A place accepted by `placeMentionSliceDerefV2` is `*p` for a wide pointer
local `p`. `eval_place` dereferences it with `deref_pointer`, which reads `p`
and builds the pointee place from the pointer and its metadata without
accessing the pointee
(`compiler/rustc_const_eval/src/interpret/place.rs#L426-L439` and
`#L466-L482`, `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let val = self.read_immediate(src)?;
> trace!(\"deref to {} on {:?}\", val.layout.ty, *val);
>
> let mplace = self.imm_ptr_to_mplace(&val)?;"

> "// `imm_ptr_to_mplace` is called on raw pointers even if they don't
> actually get dereferenced;
> // we hence can't call `size_and_align_of` since that asserts more validity
> than we want."

`read_immediate` throws `InvalidUninitBytes` on an uninitialized value
(`operand.rs#L664-L683`), and reading a dead local throws `DeadLocal`
(`stack.rs#L186` and `#L196`). So this reads `p`
as a non-moving copy (`readPlaceV2` of the unprojected local), faults with
`.undefined` if `p` is dead or uninitialized and with `.unsupported` if it does
not hold a wide pointer (`.slicePtr`), and checks nothing about the pointee:
neither liveness, bounds, nor alignment, matching Miri. Later element reads
(`sliceElemAddrV2`) check the pointee.

Every other place is read with `readPlaceV2 .. false place`, and a zero-sized
leaf behind a deref is refused with `.unsupported` (`placeMentionZstDerefV2`).
-/
noncomputable def placeMentionCheckV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (place : Place) :
    Except FaultKind Unit :=
  if placeMentionSliceDerefV2 bodyLocals place then
    match readPlaceV2 bodyLocals locals mem false { place with projection := [] } with
    | .error k => .error k
    | .ok (_, none, _, _) => .error .undefined
    | .ok (_, some (.slicePtr _ _), _, _) => .ok ()
    | .ok (_, some _, _, _) => .error .unsupported
  else
    match readPlaceV2 bodyLocals locals mem false place with
    | .error k => .error k
    | .ok (ty, _, _, _) =>
      if placeMentionZstDerefV2 place ty then
        .error .unsupported
      else
        .ok ()

/-- Evaluate one `StatementKind` in Profile v2.

`.assign dst rvalue` resolves `dst` against the state before the rvalue runs
(`resolvePlaceDestV2`, following `eval_rvalue_into_place`), then evaluates
`rvalue`, then stores into the resolved destination against the state the
rvalue left (`writePlaceDestV2`). So `*_1 = PtrMetadata(move _1)` reads the
pointer in `_1` before the rvalue moves out of `_1`.

`.placeMention place` computes `place` and discards it. In
`rustc_const_eval`
(`compiler/rustc_const_eval/src/interpret/step.rs#L116-L119`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "// Evaluate the place expression, without reading from it.
> PlaceMention(place) => {
>     let _ = self.eval_place(**place)?;
> }"

`eval_place` reads each dereferenced pointer (`deref_pointer` calls
`read_immediate`, `compiler/rustc_const_eval/src/interpret/place.rs#L466-L482`)
and each index local, offsets fields with `OffsetMode::Inbounds`
(`project_field`), and bounds-checks indices (`project_index`)
(`compiler/rustc_const_eval/src/interpret/projection.rs#L150-L200`,
`#L248-L260`, and `#L405-L429`; same `rust-lang/rust` pin). This model
evaluates the place as a non-moving read (`readPlaceV2 .. false place`),
keeps the locals and memory unchanged, and discards the value. That read
does everything `eval_place` does and more: it also requires the base
local to be live, checks the active variant of a downcast, and loads and
validates the value. So every fault of `eval_place` (a dead or
uninitialized pointer local, a dangling or misaligned deref, an
out-of-bounds index) is also a fault here, and the model may fault where
Miri does not. That is conservative for proving the absence of undefined
behavior.

Zero-sized leaves behind a deref are conservatively refused with `.unsupported`
(`placeMentionZstDerefV2`): `readDerefProjectedV2` faults with `.undefined` on
any non-zero raw-pointer projection offset without live in-bounds provenance,
while zero-offset zero-sized reads check neither bounds nor liveness.

The one unsized place admitted, `*p` for a slice or `str` pointer local `p`
(`placeMentionSliceDerefV2`), cannot be read as a value; for it the model
reads only `p`, as `eval_place` does (`placeMentionCheckV2`). -/
noncomputable def evalStatementV2 (body : Body) (frame : FrameState)
    (mem : MemoryState) (callerMem : CallerMemory) (stmt : StatementKind) :
    StepResult State TerminalOut :=
  match stmt with
  | .nop =>
    .step {
      frames := [{ frame with stmtIdx := frame.stmtIdx + 1 }]
      callerMem
      mem
    }
  | .storageLive localId =>
    match getElem? body.locals localId, getElem? frame.locals localId with
    | some localTy, some old =>
      match setElem? frame.locals localId (liveUninitSlot localTy) with
      | none => .fault .unsupported
      | some locals1 =>
        match deallocateLocal mem old with
        | .error k => .fault k
        | .ok mem1 =>
          .step {
            frames := [{
              frame with
              stmtIdx := frame.stmtIdx + 1
              locals := locals1
            }]
            callerMem
            mem := mem1
          }
    | _, _ => .fault .unsupported
  | .storageDead localId =>
    if Nat.beq localId 0 then
      .fault .unsupported
    else
      match getElem? frame.locals localId with
      | none => .fault .unsupported
      | some old =>
        match setElem? frame.locals localId .dead with
        | none => .fault .unsupported
        | some locals1 =>
          match deallocateLocal mem old with
          | .error k => .fault k
          | .ok mem1 =>
            .step {
              frames := [{
                frame with
                stmtIdx := frame.stmtIdx + 1
                locals := locals1
              }]
              callerMem
              mem := mem1
            }
  | .assign dst rvalue =>
    match placeStaticTyV2 body.locals dst with
    | none => .fault .unsupported
    | some dstTy =>
      match resolvePlaceDestV2 body.locals frame.locals mem dst dstTy with
      | .error k => .fault k
      | .ok dest =>
        match evalRvalueV2 body.locals frame.locals mem dstTy rvalue body.vtables with
        | .error k => .fault k
        | .ok (val, locals1, mem1) =>
          match writePlaceDestV2 locals1 mem1 dest dstTy val with
          | .error k => .fault k
          | .ok (locals2, mem2) =>
            match checkAssignCopyHazardV2 body.locals frame.locals mem dest
                dstTy rvalue with
            | .error k => .fault k
            | .ok () =>
              .step {
                frames := [{
                  frame with
                  stmtIdx := frame.stmtIdx + 1
                  locals := locals2
                }]
                callerMem
                mem := mem2
              }
  | .placeMention place =>
    match placeMentionCheckV2 body.locals frame.locals mem place with
    | .error k => .fault k
    | .ok _ =>
      .step {
        frames := [{ frame with stmtIdx := frame.stmtIdx + 1 }]
        callerMem
        mem
      }
  | .intrinsicAssume cond =>
    match evalOperandToSlotV2 body.locals frame.locals mem cond with
    | .error k => .fault k
    | .ok (.bool, none, _, _) => .fault .undefined
    | .ok (.bool, some (.bool true), locals1, mem1) =>
      .step {
        frames := [{
          frame with
          stmtIdx := frame.stmtIdx + 1
          locals := locals1
        }]
        callerMem
        mem := mem1
      }
    | .ok (.bool, some (.bool false), _, _) => .fault .undefined
    | .ok (_, _, _, _) => .fault .unsupported
  | .intrinsicCopyNonoverlapping elem src dst count =>
    match evalArgOperandsV2 body.locals frame.locals mem [src, dst, count] with
    | .error k => .fault k
    | .ok ([(.rawPtr .shared sPt, .ptr srcPtr),
            (.rawPtr .mut dPt, .ptr dstPtr),
            (.int .isize false, .scalar countSv)], locals1, mem1) =>
      if !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
          countSv.signed || !countSv.wf ||
          !IntWidth.beq countSv.width .isize then
        .fault .unsupported
      else
        match execPtrCopyNonoverlapping mem1 elem srcPtr dstPtr
            (truncateBits .isize countSv.bits).toNat with
        | .error k => .fault k
        | .ok (_, mem2) =>
          .step {
            frames := [{
              frame with
              stmtIdx := frame.stmtIdx + 1
              locals := locals1
            }]
            callerMem
            mem := mem2
          }
    | .ok (_, _, _) => .fault .unsupported
  | .setDiscriminant place variantIdx =>
    match evalSetDiscriminantV2 body.locals frame.locals mem place variantIdx with
    | .error k => .fault k
    | .ok (locals1, mem1) =>
      .step {
        frames := [{
          frame with
          stmtIdx := frame.stmtIdx + 1
          locals := locals1
        }]
        callerMem
        mem := mem1
      }
  | .unsupported => .fault .unsupported


/-! ### Cluster: AssignV2 — Tree Borrows Assignment & Statement Hooks -/

/-- Destination place representation paired with optional deref pointer tag. -/
structure PlaceDestTb where
  dest : PlaceDestV2
  ptrTag : Option Nat

/-- Capture dereferenced base pointer value and optional provenance tag before
mutating state when evaluating a place starting with `.deref`. -/
noncomputable def tbReadDerefPtrInfo (st : StateTb) (baseTy : MirTy)
    (slot : LocalSlot) (lTag : TbTagVal) (projs : List ProjectionElem) :
    Except FaultKind (Option (Val × Option Nat) × StateTb) :=
  match projs with
  | .deref :: _ =>
    match baseTy with
    | .ref _ _ | .rawPtr _ _ =>
      match readSlotValTb st baseTy slot lTag with
      | .error k => .error k
      | .ok (Option.some (pv, pTv), st1) =>
        .ok (Option.some (pv, tbExtractPtrTag? pTv), st1)
      | .ok (Option.none, _) => .error .undefined
    | _ => .error .unsupported
  | _ => .ok (Option.none, st)

/-- Resolve assignment destination and capture dereference pointer tag before
evaluating the RHS (`eval_rvalue_into_place`), touching any indirect LHS
`.index` locals under Tree Borrows. -/
noncomputable def resolvePlaceDestTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb)
    (dst : Place) (dstTy : MirTy) : Except FaultKind (PlaceDestTb × StateTb) :=
  match dst.projection with
  | [] => .ok (⟨.local dst.localId, Option.none⟩, st)
  | _ :: _ =>
    match tbTouchIndexProjs bodyLocals locals st dst.projection,
        resolveIndexProjsV2 bodyLocals locals st.mem dst.projection with
    | .error k, _ | _, .error k => .error k
    | .ok st0, .ok projs' =>
      match getElem? bodyLocals dst.localId, getElem? locals dst.localId with
      | Option.some baseTy, Option.some slot =>
        match tbReadDerefPtrInfo st0 baseTy slot ((getElem? lTags dst.localId).getD .none) projs' with
        | .error k => .error k
        | .ok (ptrInfo, st1) =>
          match tbCheckDowncastProjs st1 baseTy slot ptrInfo projs' with
          | .error k => .error k
          | .ok st2 =>
            match resolvePlaceDestV2 bodyLocals locals st2.mem dst dstTy with
            | .error k => .error k
            | .ok d => .ok (⟨d, ptrInfo.bind Prod.snd⟩, st2)
      | _, _ => .error .unsupported

/-- Record a Tree Borrows `.write` access and update `memTags` for an in-memory
store at `(aid, off)` of type `ty` after `writePlaceDestV2` succeeds. -/
noncomputable def tbCommitMemWrite (st : StateTb) (mem1 : MemoryState)
    (ty : MirTy) (aid off : Nat) (tagOpt : Option Nat) (val : Val)
    (tval : TbTagVal) : Except FaultKind StateTb :=
  match layoutOfTyV2 ty with
  | Option.none => .error .unsupported
  | Option.some lay =>
    match tbAccessMem st (Option.some aid) tagOpt off lay.size .write with
    | .error k => .error k
    | .ok st1 =>
      let cleared := tbClearMemTagsRange aid off lay.size st1.memTags
      let tags1 := tbRecordValTags aid off ty val tval cleared
      .ok { st1 with mem := mem1, memTags := tags1 }

/-- Write `(val, tval)` of type `dstTy` to `dest` under Tree Borrows,
delegating byte/slot checks to `writePlaceDestV2` and overlaying TB write
accesses and tag updates. -/
noncomputable def writePlaceDestTb (locals : List LocalSlot)
    (lTags : List TbTagVal) (st : StateTb) (dest : PlaceDestTb) (dstTy : MirTy)
    (val : Val) (tval : TbTagVal) :
    Except FaultKind (List LocalSlot × List TbTagVal × StateTb) :=
  match writePlaceDestV2 locals st.mem dest.dest dstTy val with
  | .error k => .error k
  | .ok (locals1, mem1) =>
    match dest.dest with
    | .local localId =>
      match getElem? locals localId with
      | Option.some (.indirect mplace) =>
        match tbCommitMemWrite st mem1 dstTy mplace.allocId mplace.offset
            (tbLookupRootTag mplace.allocId st.allocRootTags) val tval with
        | .error k => .error k
        | .ok st1 => .ok (locals1, lTags, st1)
      | _ =>
        match setElem? lTags localId tval with
        | Option.some lTags1 => .ok (locals1, lTags1, { st with mem := mem1 })
        | Option.none => .error .unsupported
    | .deref pt _ pv =>
      match pv.allocId with
      | Option.none => .ok (locals1, lTags, { st with mem := mem1 })
      | Option.some aid =>
        match tbCommitMemWrite st mem1 pt aid pv.offsetBytes.toNat dest.ptrTag
            val tval with
        | .error k => .error k
        | .ok st1 => .ok (locals1, lTags, st1)
    | .localProj localId baseTy projs =>
      match getElem? locals localId with
      | Option.some (.indirect mplace) =>
        match projectMemoryLayoutV2 baseTy projs with
        | .error k => .error k
        | .ok (leafTy, subOff) =>
          match tbCommitMemWrite st mem1 leafTy mplace.allocId
              (mplace.offset + subOff)
              (tbLookupRootTag mplace.allocId st.allocRootTags) val tval with
          | .error k => .error k
          | .ok st1 => .ok (locals1, lTags, st1)
      | _ =>
        let oldSeq :=
          match (getElem? lTags localId).getD .none with | .seq ts => ts | _ => []
        match tbUpdateTagAtProj baseTy oldSeq projs tval with
        | .error k => .error k
        | .ok updatedTag =>
          match setElem? lTags localId updatedTag with
          | Option.some lTags1 => .ok (locals1, lTags1, { st with mem := mem1 })
          | Option.none => .error .unsupported
    | .indirectProj leafTy mplace subOff
    | .indirectProjAt leafTy mplace subOff _ =>
      match tbCommitMemWrite st mem1 leafTy mplace.allocId
          (mplace.offset + subOff)
          (tbLookupRootTag mplace.allocId st.allocRootTags) val tval with
      | .error k => .error k
      | .ok st1 => .ok (locals1, lTags, st1)
    | .derefProjected _ _ leafTy subOff pv
    | .derefProjectedAt _ _ leafTy subOff _ pv =>
      match pv.allocId with
      | Option.none => .ok (locals1, lTags, { st with mem := mem1 })
      | Option.some aid =>
        match tbCommitMemWrite st mem1 leafTy aid
            (pv.offsetBytes.toNat + subOff) dest.ptrTag val tval with
        | .error k => .error k
        | .ok st1 => .ok (locals1, lTags, st1)
    | .derefSlice leafTy aid off
    | .derefSliceAt leafTy aid off _ =>
      match tbCommitMemWrite st mem1 leafTy aid off dest.ptrTag val tval with
      | .error k => .error k
      | .ok st1 => .ok (locals1, lTags, st1)

/-- Convenience `writePlaceTb` resolving destination then writing. -/
noncomputable def writePlaceTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb)
    (dst : Place) (dstTy : MirTy) (val : Val) (tval : TbTagVal) :
    Except FaultKind (List LocalSlot × List TbTagVal × StateTb) :=
  match resolvePlaceDestTb bodyLocals locals lTags st dst dstTy with
  | .error k => .error k
  | .ok (dest, st1) => writePlaceDestTb locals lTags st1 dest dstTy val tval

/-- Execute a planned `SetDiscrActionV2` against allocation `aid` at `baseOff`
with effective place alignment `placeAlignLog2` under Tree Borrows, issuing a
TB `.write` (plus `tbClearMemTagsRange`) on tagged writes and a TB `.read` on
untagged niche validation reads. -/
noncomputable def execSetDiscrMemTb (st : StateTb)
    (aid baseOff placeAlignLog2 : Nat) (tagOpt : Option Nat)
    (action : SetDiscrActionV2) (variantIdx : Nat) :
    Except FaultKind StateTb :=
  match execSetDiscrMemV2 st.mem aid baseOff placeAlignLog2 action variantIdx with
  | .error k => .error k
  | .ok mem1 =>
    match action with
    | .noopSingle => .ok { st with mem := mem1 }
    | .writeTag tagOff _ tagBytes =>
      match tbAccessMem st (Option.some aid) tagOpt (baseOff + tagOff)
          tagBytes.length .write with
      | .error k => .error k
      | .ok st1 =>
        let tags1 := tbClearMemTagsRange aid (baseOff + tagOff) tagBytes.length st1.memTags
        .ok { st1 with mem := mem1, memTags := tags1 }
    | .checkUntaggedAdt l =>
      match tbAccessMem st (Option.some aid) tagOpt (baseOff + l.tagOffset)
          l.tagWidth.byteSize .read with
      | .error k => .error k
      | .ok st1 => .ok { st1 with mem := mem1 }
    | .checkUntaggedOptionBool =>
      match tbAccessMem st (Option.some aid) tagOpt baseOff 1 .read with
      | .error k => .error k
      | .ok st1 => .ok { st1 with mem := mem1 }
    | .checkUntaggedOptionBox =>
      match tbAccessMem st (Option.some aid) tagOpt baseOff 8 .read with
      | .error k => .error k
      | .ok st1 => .ok { st1 with mem := mem1 }
    | .checkUntaggedOptionVec =>
      match tbAccessMem st (Option.some aid) tagOpt (baseOff + vecCapOffsetV2) 8 .read with
      | .error k => .error k
      | .ok st1 => .ok { st1 with mem := mem1 }

/-- Evaluate `StatementKind.setDiscriminant place variantIdx` under
Tree Borrows. -/
noncomputable def evalSetDiscriminantTb (bodyLocals : List MirTy)
    (locals : List LocalSlot) (lTags : List TbTagVal) (st : StateTb)
    (place : Place) (variantIdx : Nat) :
    Except FaultKind (List LocalSlot × List TbTagVal × StateTb) :=
  match placeStaticTyV2 bodyLocals place with
  | Option.none => .error .unsupported
  | Option.some dstTy =>
    match place.projection, dstTy with
    | [], .option (.ref _ _) =>
      if !Nat.blt variantIdx 2 then
        .error .unsupported
      else
        match getElem? locals place.localId with
        | Option.none => .error .unsupported
        | Option.some .dead => .error .undefined
        | Option.some (.immediate optVal) =>
          if Nat.beq variantIdx 0 then
            match setElem? locals place.localId (.immediate (Option.some (.optionVal Option.none))),
                setElem? lTags place.localId .none with
            | Option.some locals1, Option.some lTags1 => .ok (locals1, lTags1, st)
            | _, _ => .error .unsupported
          else
            match optVal with
            | Option.some (.optionVal (Option.some _)) => .ok (locals, lTags, st)
            | Option.some (.optionVal Option.none) | Option.none => .error .undefined
            | Option.some _ => .error .unsupported
        | Option.some _ => .error .unsupported
    | projs0, _ =>
      match planSetDiscriminantV2 profileV2TargetEndian dstTy variantIdx with
      | .error k => .error k
      | .ok action =>
        match projs0 with
        | [] =>
          match getElem? locals place.localId with
          | Option.none => .error .unsupported
          | Option.some .dead => .error .undefined
          | Option.some (.partialTuple _) | Option.some (.movedEnumDiscr _) =>
            .error .unsupported
          | Option.some (.indirect mplace) =>
            match layoutOfTyV2 dstTy with
            | Option.none => .error .unsupported
            | Option.some lay =>
              match execSetDiscrMemTb st mplace.allocId mplace.offset lay.alignLog2
                  (tbLookupRootTag mplace.allocId st.allocRootTags) action variantIdx with
              | .error k => .error k
              | .ok st1 => .ok (locals, lTags, st1)
          | Option.some (.immediate _) =>
            match action with
            | .noopSingle => .ok (locals, lTags, st)
            | _ =>
              match dstTy with
              | .enum ety =>
                match setElem? locals place.localId
                    (.immediate (Option.some (.enumVal ety variantIdx))),
                    setElem? lTags place.localId .none with
                | Option.some locals1, Option.some lTags1 => .ok (locals1, lTags1, st)
                | _, _ => .error .unsupported
              | .ordering =>
                let ordVal : OrderingVal :=
                  if Nat.beq variantIdx 0 then .less
                  else if Nat.beq variantIdx 1 then .equal
                  else .greater
                match setElem? locals place.localId
                    (.immediate (Option.some (.ordering ordVal))),
                    setElem? lTags place.localId .none with
                | Option.some locals1, Option.some lTags1 => .ok (locals1, lTags1, st)
                | _, _ => .error .unsupported
              | _ =>
                match promoteLocalToMemoryTb bodyLocals locals lTags st place.localId with
                | .error k => .error k
                | .ok (_, mplace, locals1, lTags1, st1) =>
                  match layoutOfTyV2 dstTy with
                  | Option.none => .error .unsupported
                  | Option.some lay =>
                    match execSetDiscrMemTb st1 mplace.allocId mplace.offset lay.alignLog2
                        (tbLookupRootTag mplace.allocId st1.allocRootTags) action variantIdx with
                    | .error k => .error k
                    | .ok st2 => .ok (locals1, lTags1, st2)
        | .deref :: _ =>
          match resolvePlaceDestTb bodyLocals locals lTags st place dstTy with
          | .error k => .error k
          | .ok (dest, st0) =>
            match dest.dest with
            | .deref _pt lay pv =>
              match pv.allocId with
              | Option.none =>
                match action with
                | .noopSingle => .ok (locals, lTags, st0)
                | _ => .error .undefined
              | Option.some aid =>
                match execSetDiscrMemTb st0 aid pv.offsetBytes.toNat lay.alignLog2
                    dest.ptrTag action variantIdx with
                | .error k => .error k
                | .ok st1 => .ok (locals, lTags, st1)
            | .derefProjected _pt ptLay leafTy subOff pv =>
              match layoutOfTyV2 leafTy with
              | Option.none => .error .unsupported
              | Option.some leafLay =>
                match pv.allocId with
                | Option.none =>
                  match action with
                  | .noopSingle =>
                    if Nat.beq subOff 0 then .ok (locals, lTags, st0)
                    else .error .undefined
                  | _ => .error .undefined
                | Option.some aid =>
                  match findAllocation aid st0.mem.allocations with
                  | Option.none => .error .undefined
                  | Option.some a =>
                    if !a.live ||
                        !isInBounds a pv.offsetBytes.toNat ptLay.size ||
                        !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 then
                      .error .undefined
                    else
                      match execSetDiscrMemTb st0 aid (pv.offsetBytes.toNat + subOff)
                          leafLay.alignLog2 dest.ptrTag action variantIdx with
                      | .error k => .error k
                      | .ok st1 => .ok (locals, lTags, st1)
            | .derefProjectedAt _pt ptLay _leafTy subOff alignLog2 pv =>
              match pv.allocId with
              | Option.none =>
                match action with
                | .noopSingle =>
                  if Nat.beq subOff 0 then .ok (locals, lTags, st0)
                  else .error .undefined
                | _ => .error .undefined
              | Option.some aid =>
                match findAllocation aid st0.mem.allocations with
                | Option.none => .error .undefined
                | Option.some a =>
                  if !a.live ||
                      !isInBounds a pv.offsetBytes.toNat ptLay.size ||
                      !isAligned a pv.offsetBytes.toNat ptLay.alignLog2 then
                    .error .undefined
                  else
                    match execSetDiscrMemTb st0 aid (pv.offsetBytes.toNat + subOff)
                        alignLog2 dest.ptrTag action variantIdx with
                    | .error k => .error k
                    | .ok st1 => .ok (locals, lTags, st1)
            | .derefSlice leafTy aid off =>
              match layoutOfTyV2 leafTy, findAllocation aid st0.mem.allocations with
              | Option.none, _ => .error .unsupported
              | _, Option.none => .error .undefined
              | Option.some leafLay, Option.some a =>
                if !a.live then
                  .error .undefined
                else
                  match execSetDiscrMemTb st0 aid off leafLay.alignLog2
                      dest.ptrTag action variantIdx with
                  | .error k => .error k
                  | .ok st1 => .ok (locals, lTags, st1)
            | .derefSliceAt _leafTy aid off alignLog2 =>
              match findAllocation aid st0.mem.allocations with
              | Option.none => .error .undefined
              | Option.some a =>
                if !a.live then
                  .error .undefined
                else
                  match execSetDiscrMemTb st0 aid off alignLog2
                      dest.ptrTag action variantIdx with
                  | .error k => .error k
                  | .ok st1 => .ok (locals, lTags, st1)
            | _ => .error .unsupported
        | _ =>
          match tbTouchIndexProjs bodyLocals locals st projs0,
              resolveIndexProjsV2 bodyLocals locals st.mem projs0 with
          | .error k, _ | _, .error k => .error k
          | .ok st0, .ok projs' =>
            match promoteLocalToMemoryTb bodyLocals locals lTags st0 place.localId with
            | .error k => .error k
            | .ok (baseTy, mplace, locals1, lTags1, st1) =>
              match projectMemoryLayoutV2 baseTy projs' with
              | .error k => .error k
              | .ok (leafTy, subOff) =>
                if !MirTy.beq leafTy dstTy then
                  .error .unsupported
                else
                  match layoutOfTyV2 leafTy with
                  | Option.none => .error .unsupported
                  | Option.some leafLay =>
                    let effAlign :=
                      (underAlignedPlaceAlignV2 baseTy projs').getD leafLay.alignLog2
                    match execSetDiscrMemTb st1 mplace.allocId
                        (mplace.offset + subOff) effAlign
                        (tbLookupRootTag mplace.allocId st1.allocRootTags)
                        action variantIdx with
                    | .error k => .error k
                    | .ok st2 => .ok (locals1, lTags1, st2)

/-- Advance active frame to `(target, stmtIdx := 0)`. -/
noncomputable def jumpToBlockTb (f : FrameTb) (rest : List FrameTb)
    (st : StateTb) (target : BasicBlockId) : StepResult StateTb TerminalOut :=
  .step { st with
    frames :=
      { f with frame := { f.frame with blockIdx := target, stmtIdx := 0 } } :: rest }

/-- Evaluate one `StatementKind` in `body` under Tree Borrows. -/
noncomputable def evalStatementTb (tmeta : TbTypeMeta) (body : Body)
    (f : FrameTb) (rest : List FrameTb) (st : StateTb)
    (stmt : StatementKind) : StepResult StateTb TerminalOut :=
  match stmt with
  | .nop =>
    .step { st with
      frames :=
        { f with frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1 } } :: rest }
  | .storageLive localId =>
    match getElem? body.locals localId, getElem? f.frame.locals localId with
    | Option.some localTy, Option.some old =>
      match setElem? f.frame.locals localId (liveUninitSlot localTy),
          setElem? f.localTags localId .none, deallocateLocalTb st old with
      | Option.some locals1, Option.some lTags1, .ok st1 =>
        .step { st1 with
          frames := { f with
            frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := locals1 }
            localTags := lTags1 } :: rest }
      | Option.some _, Option.some _, .error k => .fault k
      | _, _, _ => .fault .unsupported
    | _, _ => .fault .unsupported
  | .storageDead localId =>
    if Nat.beq localId 0 then .fault .unsupported
    else match getElem? f.frame.locals localId with
      | Option.none => .fault .unsupported
      | Option.some old =>
        match setElem? f.frame.locals localId .dead,
            setElem? f.localTags localId .none, deallocateLocalTb st old with
        | Option.some locals1, Option.some lTags1, .ok st1 =>
          .step { st1 with
            frames := { f with
              frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := locals1 }
              localTags := lTags1 } :: rest }
        | Option.some _, Option.some _, .error k => .fault k
        | _, _, _ => .fault .unsupported
  | .assign dst rvalue =>
    match placeStaticTyV2 body.locals dst with
    | Option.none => .fault .unsupported
    | Option.some dstTy =>
      match resolvePlaceDestTb body.locals f.frame.locals f.localTags st dst dstTy with
      | .error k => .fault k
      | .ok (dest, st0) =>
        if !dst.projection.isEmpty && tyHasRefV2 dstTy &&
            (!tmeta.localFacts.isEmpty || !tmeta.pointeeSizes.isEmpty) then
          .fault .unsupported
        else
        let dstIdOpt := if dst.projection.isEmpty then Option.some dst.localId else Option.none
        match evalRvalueTb tmeta dstIdOpt body.locals f.frame.locals
            f.localTags st0 dstTy rvalue body.vtables with
        | .error k => .fault k
        | .ok (val, tval, locals1, lTags1, st1) =>
          match writePlaceDestTb locals1 lTags1 st1 dest dstTy val tval with
          | .error k => .fault k
          | .ok (locals2, lTags2, st2) =>
            match checkAssignCopyHazardV2 body.locals f.frame.locals st.mem
                dest.dest dstTy rvalue with
            | .error k => .fault k
            | .ok () =>
              .step { st2 with
                frames := { f with
                  frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := locals2 }
                  localTags := lTags2 } :: rest }
  | .placeMention place =>
    match getElem? body.locals place.localId, getElem? f.frame.locals place.localId with
    | Option.some _, Option.some .dead => .fault .undefined
    | Option.some baseTy, Option.some slot =>
      let lTag := (getElem? f.localTags place.localId).getD .none
      match tbTouchIndexProjs body.locals f.frame.locals st place.projection,
          resolveIndexProjsV2 body.locals f.frame.locals st.mem place.projection with
      | .error k, _ | _, .error k => .fault k
      | .ok st0, .ok projs' =>
        match tbReadDerefPtrInfo st0 baseTy slot lTag projs' with
        | .error k => .fault k
        | .ok (ptrInfo, st1) =>
          match tbCheckDowncastProjs st1 baseTy slot ptrInfo projs' with
          | .error k => .fault k
          | .ok st2 =>
            -- A projected mention is checked as in Profile v2
            -- (`placeMentionCheckV2`), after the Tree Borrows read of a
            -- dereferenced pointer local above; that includes the bare
            -- `*p` of a slice or `str` pointer, which reads only `p`.
            let validRes : Except FaultKind Unit :=
              if place.projection.isEmpty then
                if !isSupportedTbLocalTy baseTy then .error .unsupported
                else match slot with
                  | .dead | .partialTuple _ | .movedEnumDiscr _ => .error .undefined
                  | .immediate _ => .ok ()
                  | .indirect mplace =>
                    match loadIndirectV2 st2.mem baseTy mplace with
                    | .error k => .error k
                    | .ok _ => .ok ()
              else placeMentionCheckV2 body.locals f.frame.locals st2.mem place
            match validRes with
            | .error k => .fault k
            | .ok _ => .step { st2 with
              frames := { f with frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1 } } :: rest }
    | _, _ => .fault .unsupported
  | .intrinsicAssume cond =>
    match evalOperandToSlotTb body.locals f.frame.locals f.localTags st cond with
    | .error k => .fault k
    | .ok (.bool, Option.none, _, _, _, _) => .fault .undefined
    | .ok (.bool, Option.some (.bool true), _, locals1, lTags1, st1) =>
      .step { st1 with
        frames := { f with
          frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := locals1 }
          localTags := lTags1 } :: rest }
    | .ok (.bool, Option.some (.bool false), _, _, _, _) => .fault .undefined
    | .ok (_, _, _, _, _, _) => .fault .unsupported
  | .intrinsicCopyNonoverlapping elem src dst count =>
    match evalArgOperandsTb body.locals f.frame.locals f.localTags st [src, dst, count] with
    | .error k => .fault k
    | .ok ([(.rawPtr .shared sPt, .ptr srcPtr),
            (.rawPtr .mut dPt, .ptr dstPtr),
            (.int .isize false, .scalar countSv)],
           [tSrc, tDst, _], locals1, lTags1, st1) =>
      match layoutOfTyV2 elem with
      | Option.none => .fault .unsupported
      | Option.some lay =>
        if !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
            countSv.signed || !countSv.wf || !IntWidth.beq countSv.width .isize then
          .fault .unsupported
        else
          let countNat := (truncateBits .isize countSv.bits).toNat
          match execPtrCopyNonoverlapping st1.mem elem srcPtr dstPtr countNat with
          | .error k => .fault k
          | .ok (_, mem2) =>
            let totalBytes := countNat * lay.size
            if Nat.beq totalBytes 0 then
              .step { st1 with
                mem := mem2
                frames := { f with
                  frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := locals1 }
                  localTags := lTags1 } :: rest }
            else
              match tbAccessMem st1 srcPtr.allocId (tbExtractPtrTag? tSrc)
                  srcPtr.offsetBytes.toNat totalBytes .read with
              | .error k => .fault k
              | .ok st2 =>
                match tbAccessMem st2 dstPtr.allocId (tbExtractPtrTag? tDst)
                    dstPtr.offsetBytes.toNat totalBytes .write with
                | .error k => .fault k
                | .ok st3 =>
                  let tags3 :=
                    match dstPtr.allocId with
                    | Option.some dAid =>
                      tbClearMemTagsRange dAid dstPtr.offsetBytes.toNat totalBytes st3.memTags
                    | Option.none => st3.memTags
                  .step { st3 with
                    mem := mem2
                    memTags := tags3
                    frames := { f with
                      frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := locals1 }
                      localTags := lTags1 } :: rest }
    | .ok (_, _, _, _, _) => .fault .unsupported
  | .setDiscriminant place variantIdx =>
    match evalSetDiscriminantTb body.locals f.frame.locals f.localTags st place variantIdx with
    | .error k => .fault k
    | .ok (locals1, lTags1, st1) =>
      .step { st1 with
        frames := { f with
          frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := locals1 }
          localTags := lTags1 } :: rest }
  | .unsupported => .fault .unsupported

end Trusted.MirSemantics

end
