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
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2ReturnMem
public import Anneal.MirSymExec.V2.MemLawsBytes

public section

/-!
# Value Encoding & Decoding Round-Trips (`Anneal.MirSymExec.V2.MemLawsCodec`)

Pass-1 (`0` `._unsafe_rec`, `0` `sorry`, `{propext}`-only) codec round-trip
laws (`decodeValV2_encodeValV2_{int,bool,unit,ptr}`) for `SymMemV2` memory
proofs.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp


private theorem initBytes?_map_none :
    ∀ raw : List UInt8,
      initBytes? (raw.map (fun b => AllocByte.init b none)) = some raw
  | [] => rfl
  | b :: rest => by
    change (match initBytes? (rest.map (fun x => AllocByte.init x none)) with
      | some bs => some (b :: bs)
      | none => none) = some (b :: rest)
    rw [initBytes?_map_none rest]

private theorem initBytes?_map_prov (prov : Option AllocId) :
    ∀ raw : List UInt8,
      initBytes? (raw.map (fun b => AllocByte.init b prov)) = some raw
  | [] => rfl
  | b :: rest => by
    change (match initBytes? (rest.map (fun x => AllocByte.init x prov)) with
      | some bs => some (b :: bs)
      | none => none) = some (b :: rest)
    rw [initBytes?_map_prov prov rest]

private theorem provMatch_map_opt (prov : Option AllocId) :
    ∀ raw : List UInt8,
      provMatch prov (raw.map (fun b => AllocByte.init b prov)) = some prov
  | [] => rfl
  | _ :: rest => by
    cases prov with
    | none => exact provMatch_map_opt none rest
    | some a =>
      change provMatch (if Nat.beq a a then some a else none)
        (rest.map (fun b => AllocByte.init b (some a))) = some (some a)
      rw [Nat.beq_refl]
      exact provMatch_map_opt (some a) rest

private theorem readPtrProv?_encodeUInt8 (prov : Option AllocId) (v : Nat) :
    readPtrProv? ((encodeUInt .little 8 v).map (fun b => AllocByte.init b prov)) =
      some prov := by
  exact provMatch_map_opt prov (leBytesOfNat 7 (Nat.div v 256))

private theorem list_len_map {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_len_map f rest)

/-- `leBytesOfNat n v` always produces `n` bytes. -/
theorem leBytesOfNat_length :
    ∀ n v : Nat, (leBytesOfNat n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (leBytesOfNat_length n (Nat.div v 256))

private theorem nat_two_pow_succ_mul_eight_eq (n : Nat) :
    Nat.pow 2 ((n + 1) * 8) = 256 * Nat.pow 2 (n * 8) := by
  rw [Nat.succ_mul, nat_pow_add, show Nat.pow 2 8 = 256 from rfl, Nat.mul_comm]

private theorem nat_mod_mul_split_pos_eq (v a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    HMod.hMod v (a * b) = HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b := by
  have hmod_lt : HMod.hMod v a < a := Nat.mod_lt v ha
  have hdiv_lt : HMod.hMod (HDiv.hDiv v a) b < b := Nat.mod_lt (HDiv.hDiv v a) hb
  have hrem_lt : HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b < a * b := by
    have h1 : HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b <
        a + a * HMod.hMod (HDiv.hDiv v a) b :=
      Nat.add_lt_add_right hmod_lt (a * HMod.hMod (HDiv.hDiv v a) b)
    have h2 : a + a * HMod.hMod (HDiv.hDiv v a) b =
        a * (HMod.hMod (HDiv.hDiv v a) b + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left a hdiv_lt)
  have hv_split :
      (a * b) * HDiv.hDiv (HDiv.hDiv v a) b +
        (HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b) = v := by
    have hda : b * HDiv.hDiv (HDiv.hDiv v a) b +
        HMod.hMod (HDiv.hDiv v a) b = HDiv.hDiv v a :=
      Nat.div_add_mod (HDiv.hDiv v a) b
    have hdv : a * HDiv.hDiv v a + HMod.hMod v a = v :=
      Nat.div_add_mod v a
    rw [← hda, Nat.mul_add, ← Nat.mul_assoc] at hdv
    rw [Nat.add_assoc,
        Nat.add_comm (a * HMod.hMod (HDiv.hDiv v a) b) (HMod.hMod v a)] at hdv
    exact hdv
  have hmod := congrArg (fun z => HMod.hMod z (a * b)) hv_split
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt] at hmod
  exact hmod.symm

private theorem nat_mod_mul_split_eq (v a b : Nat) :
    HMod.hMod v (a * b) = HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b := by
  cases a with
  | zero => rw [Nat.zero_mul, Nat.mod_zero, Nat.zero_mul, Nat.add_zero]
  | succ a' =>
    cases b with
    | zero => rw [Nat.mul_zero, Nat.mod_zero, Nat.mod_zero, Nat.add_comm, Nat.div_add_mod]
    | succ b' =>
      exact nat_mod_mul_split_pos_eq v (Nat.succ a') (Nat.succ b')
        (Nat.zero_lt_succ a') (Nat.zero_lt_succ b')

private theorem natOfLeBytes_leBytesOfNat_eq :
    ∀ n k : Nat,
      natOfLeBytes (leBytesOfNat n k) = HMod.hMod k (Nat.pow 2 (n * 8))
  | 0, k => by
    change 0 = HMod.hMod k (Nat.pow 2 (0 * 8))
    rw [Nat.zero_mul, nat_pow_zero, Nat.mod_one]
  | n + 1, k => by
    change (UInt8.ofNat (Nat.mod k 256)).toNat +
        256 * natOfLeBytes (leBytesOfNat n (Nat.div k 256)) =
      HMod.hMod k (Nat.pow 2 ((n + 1) * 8))
    have hU8 : (UInt8.ofNat (Nat.mod k 256)).toNat = Nat.mod k 256 :=
      u8_toNat_ofNat_of_lt (Nat.mod_lt k (by decide : 0 < Nat.pow 2 8))
    rw [hU8, natOfLeBytes_leBytesOfNat_eq n (Nat.div k 256),
        nat_two_pow_succ_mul_eight_eq]
    exact Eq.symm (nat_mod_mul_split_eq k 256 (Nat.pow 2 (n * 8)))

private theorem decodeUInt_encodeUInt_le_lt (n k : Nat)
    (hk : k < Nat.pow 2 (n * 8)) :
    decodeUInt .little (encodeUInt .little n k) = k := by
  unfold decodeUInt encodeUInt
  dsimp only
  rw [natOfLeBytes_leBytesOfNat_eq]
  exact Nat.mod_eq_of_lt hk

private theorem bv128_ofNat_toNat (x : BitVec 128) :
    BitVec.ofNat 128 x.toNat = x := by
  apply bitVec_eq_of_toNat_eq
  exact bv_toNat_ofNat_of_lt (bv_toNat_lt x)

private theorem pow2_byteSize_8_eq_intWidthModulus (w : IntWidth) :
    Nat.pow 2 (w.byteSize * 8) = intWidthModulus w := by
  cases w <;> rfl

/-- `encodeValV2` roundtrips through `decodeValV2` for any valid integer. -/
theorem decodeValV2_encodeValV2_int {w : IntWidth} {s : Bool} {sv : ScalarVal}
    (hChk : checkValV2 (.scalar sv) (.int w s) = true) :
    ∃ bs : List AllocByte,
      encodeValV2 profileV2TargetEndian (.int w s) (.scalar sv) = .ok bs ∧
      bs.length = w.byteSize ∧
      decodeValV2 profileV2TargetEndian (.int w s) bs = .ok (some (.scalar sv)) := by
  have hChk0 := hChk
  change (match (if ScalarVal.wf sv = true then some (MirTy.int sv.width sv.signed) else none) with
    | some vTy => vTy.beq (.int w s)
    | none => false) = true at hChk
  cases hWf : sv.wf with
  | false => rw [hWf, ite_bool_false rfl] at hChk; cases hChk
  | true =>
    rw [hWf, ite_bool_true rfl] at hChk
    change (IntWidth.beq sv.width w && (sv.signed == s)) = true at hChk
    cases hW : IntWidth.beq sv.width w with
    | false => rw [hW, Bool.false_and] at hChk; cases hChk
    | true =>
      rw [hW, Bool.true_and] at hChk
      have hS : (sv.signed == s) = true := hChk
      have hWEq : sv.width = w := by
        cases sv with
        | mk sw ss sb =>
          cases sw <;> cases w <;> first | rfl | cases hW
      have hSEq : sv.signed = s := by
        cases hSs : sv.signed <;> cases hTs : s <;> first
          | rfl
          | (rw [hSs, hTs] at hS; cases hS)
      let raw := encodeUInt .little w.byteSize sv.bits.toNat
      let bs := raw.map (fun b => AllocByte.init b none)
      have hRawLen : raw.length = w.byteSize :=
        leBytesOfNat_length w.byteSize sv.bits.toNat
      have hBsLen : bs.length = w.byteSize := by
        change (raw.map _).length = w.byteSize
        rw [list_len_map, hRawLen]
      have hLt8 : sv.bits.toNat < Nat.pow 2 (w.byteSize * 8) := by
        rw [pow2_byteSize_8_eq_intWidthModulus w]
        unfold ScalarVal.wf at hWf
        rw [hWEq] at hWf
        have hTruncEq : truncateBits w sv.bits = sv.bits := eq_of_beq hWf
        rw [← hTruncEq, toNat_truncateBits]
        exact Nat.mod_lt _ (intWidth_modulus_pos w)
      have hEnc : encodeValV2 profileV2TargetEndian (.int w s) (.scalar sv) = .ok bs := by
        change (if !checkValV2 (.scalar sv) (.int w s) then Except.error FaultKind.unsupported
          else if !checkVal (.scalar sv) (.int w s) then Except.error FaultKind.unsupported
          else Except.ok bs) = Except.ok bs
        rw [hChk0, Bool.not_true, ite_bool_false rfl,
          show checkVal (.scalar sv) (.int w s) = true from hChk0,
          Bool.not_true, ite_bool_false rfl]
      refine ⟨bs, hEnc, hBsLen, ?_⟩
      change decodeVal .little (.int w s) bs = .ok (some (.scalar sv))
      change (if !Nat.beq bs.length (intLayout w).size then Except.error FaultKind.unsupported
        else if Nat.beq (intLayout w).size 0 then
          match evalConstLit (.int w s) .zeroSized with
          | .ok v => Except.ok (some v)
          | .error k => Except.error k
        else
          match initBytes? bs with
          | none => Except.ok none
          | some r =>
            match evalConstLit (.int w s)
                (.scalar (BitVec.ofNat 128 (decodeUInt .little r))) with
            | .ok v => Except.ok (some v)
            | .error k => Except.error k) = Except.ok (some (.scalar sv))
      have hIntSz : (intLayout w).size = w.byteSize := by cases w <;> rfl
      have hBsLenBeq : Nat.beq bs.length w.byteSize = true := by
        rw [hBsLen, Nat.beq_refl]
      have hSzNz : Nat.beq w.byteSize 0 = false := by cases w <;> rfl
      rw [hIntSz, hBsLenBeq, Bool.not_true, ite_bool_false rfl, hSzNz, ite_bool_false rfl]
      change (match initBytes? bs with
        | none => Except.ok none
        | some r =>
          match evalConstLit (.int w s) (.scalar (BitVec.ofNat 128 (decodeUInt .little r))) with
          | .ok v => Except.ok (some v)
          | .error k => Except.error k) = Except.ok (some (.scalar sv))
      rw [show initBytes? bs = some raw from initBytes?_map_none raw]
      change (match (if truncateBits w (BitVec.ofNat 128 (decodeUInt .little raw)) !=
          BitVec.ofNat 128 (decodeUInt .little raw) then Except.error FaultKind.unsupported
        else Except.ok (Val.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 (decodeUInt .little raw))⟩)) with
        | .ok v => Except.ok (some v)
        | .error k => Except.error k) = Except.ok (some (.scalar sv))
      have hDec : decodeUInt .little raw = sv.bits.toNat :=
        decodeUInt_encodeUInt_le_lt w.byteSize sv.bits.toNat hLt8
      rw [hDec, bv128_ofNat_toNat]
      change (ScalarVal.wf sv = true) at hWf
      change (truncateBits sv.width sv.bits == sv.bits) = true at hWf
      rw [hWEq] at hWf
      have hTruncEq : truncateBits w sv.bits = sv.bits := eq_of_beq hWf
      have hBne : (truncateBits w sv.bits != sv.bits) = false := by
        rw [hTruncEq]; exact bne_self_eq_false _
      rw [ite_bool_false hBne, hTruncEq]
      cases sv with
      | mk sw ss sb =>
        dsimp only at hWEq hSEq
        subst hWEq; subst hSEq
        rfl

/-- `encodeValV2` roundtrips through `decodeValV2` for `.bool`. -/
theorem decodeValV2_encodeValV2_bool (b : Bool) :
    ∃ bs : List AllocByte,
      encodeValV2 profileV2TargetEndian .bool (.bool b) = .ok bs ∧
      bs.length = 1 ∧
      decodeValV2 profileV2TargetEndian .bool bs = .ok (some (.bool b)) := by
  cases b <;> exact ⟨_, rfl, rfl, rfl⟩

/-- `encodeValV2` roundtrips through `decodeValV2` for `.unit`. -/
theorem decodeValV2_encodeValV2_unit :
    encodeValV2 profileV2TargetEndian .unit .unit = .ok [] ∧
    decodeValV2 profileV2TargetEndian .unit [] = .ok (some .unit) :=
  ⟨rfl, rfl⟩

private theorem decodeValV2_ptrLike_of_not_unsized
    (isRef : Bool) (mutab : Mutability) {pt : MirTy}
    (hUnsized : isUnsizedTy pt = false)
    (hNotFmt : MirTy.beq pt .fmtFormatter = false := by rfl)
    (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian
      (if isRef then MirTy.ref mutab pt else MirTy.rawPtr mutab pt) bs =
    decodePtrLikeV2 profileV2TargetEndian pt bs := by
  cases pt with
  | str | dynTrait _ => cases hUnsized
  | fmtFormatter => cases hNotFmt
  | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
  | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
  | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
  | recAdt _ _ | recSelf _ | nonZero _ _ | float _ | simd _ _ _ | adtEnum _ _ | unsupported | dynMetadata _ | fnDef _ | fnPtr _ | union_ _ _ | unsafeCell _ | atomic _ | nonNull _ =>
    cases isRef <;> cases mutab <;> rfl

/-- `encodeValV2` roundtrips through `decodeValV2` for thin pointers (`.rawPtr`
and `.ref` with sized pointee). -/
theorem decodeValV2_encodeValV2_ptr {isRef : Bool} {mutab : Mutability}
    {pt : MirTy} {p : PtrVal}
    (hUnsized : isUnsizedTy pt = false)
    (hW : p.width = .isize)
    (hNotFmt : MirTy.beq pt .fmtFormatter = false := by rfl) :
    let ty := if isRef then MirTy.ref mutab pt else MirTy.rawPtr mutab pt
    ∃ bs : List AllocByte,
      encodeValV2 profileV2TargetEndian ty (.ptr p) = .ok bs ∧
      bs.length = 8 ∧
      decodeValV2 profileV2TargetEndian ty bs = .ok (some (.ptr p)) := by
  intro ty
  let raw := encodeUInt profileV2TargetEndian 8 p.offsetBytes.toNat
  let bs := raw.map (fun b => AllocByte.init b p.allocId)
  have hRawLen : raw.length = 8 := leBytesOfNat_length 8 p.offsetBytes.toNat
  have hBsLen : bs.length = 8 := by
    change (raw.map _).length = 8; rw [list_len_map, hRawLen]
  have hChk : checkValV2 (.ptr p) ty = true := by
    cases isRef with
    | false =>
      dsimp only [ty]
      change (!MirTy.beq pt .fmtFormatter && !isUnsizedTy pt &&
        IntWidth.beq p.width .isize) = true
      rw [hNotFmt, hUnsized, hW]; rfl
    | true =>
      dsimp only [ty]
      change (!(MirTy.beq pt .fmtFormatter && Mutability.beq mutab .shared) &&
        !isUnsizedTy pt && IntWidth.beq p.width .isize) = true
      rw [hNotFmt, hUnsized, hW]; rfl
  have hEnc : encodeValV2 profileV2TargetEndian ty (.ptr p) = .ok bs := by
    cases isRef
    · have hChk' : checkValV2 (.ptr p) (.rawPtr mutab pt) = true := hChk
      dsimp only [ty]
      change (if !checkValV2 (.ptr p) (.rawPtr mutab pt) then Except.error FaultKind.unsupported
        else if isUnsizedTy pt then Except.error FaultKind.unsupported
        else Except.ok bs) = Except.ok bs
      rw [hChk', Bool.not_true, ite_bool_false rfl, hUnsized, ite_bool_false rfl]
    · have hChk' : checkValV2 (.ptr p) (.ref mutab pt) = true := hChk
      dsimp only [ty]
      change (if !checkValV2 (.ptr p) (.ref mutab pt) then Except.error FaultKind.unsupported
        else if isUnsizedTy pt then Except.error FaultKind.unsupported
        else Except.ok bs) = Except.ok bs
      rw [hChk', Bool.not_true, ite_bool_false rfl, hUnsized, ite_bool_false rfl]
  refine ⟨bs, hEnc, hBsLen, ?_⟩
  have hDec : decodeUInt .little raw = p.offsetBytes.toNat :=
    decodeUInt_encodeUInt_le_lt 8 p.offsetBytes.toNat p.offsetBytes.toBitVec.isLt
  have hU64 : UInt64.ofNat p.offsetBytes.toNat = p.offsetBytes := uint64_ofNat_toNat p.offsetBytes
  have hDecInner : decodePtrLikeV2 profileV2TargetEndian pt bs = .ok (some (.ptr p)) := by
    unfold decodePtrLikeV2
    rw [hUnsized, ite_bool_false rfl]
    change (if !Nat.beq bs.length 8 then Except.error FaultKind.unsupported
      else
        match initBytes? bs with
        | none => Except.ok none
        | some bytesRaw =>
          match readPtrProv? bs with
          | none => Except.ok none
          | some prov =>
            Except.ok (some (Val.ptr ⟨prov, UInt64.ofNat (decodeUInt .little bytesRaw), .isize⟩))) =
        Except.ok (some (Val.ptr p))
    rw [hBsLen, show (!Nat.beq 8 8) = false from rfl, ite_bool_false rfl]
    have hProv : readPtrProv? bs = some p.allocId :=
      readPtrProv?_encodeUInt8 p.allocId p.offsetBytes.toNat
    rw [initBytes?_map_prov p.allocId raw, hProv]
    dsimp only
    rw [hDec, hU64]
    cases p with
    | mk a o w =>
      dsimp only at hW; subst hW; rfl
  dsimp only [ty]
  rw [decodeValV2_ptrLike_of_not_unsized isRef mutab hUnsized hNotFmt bs]
  exact hDecInner

end Anneal.MirSymExec.V2

end
