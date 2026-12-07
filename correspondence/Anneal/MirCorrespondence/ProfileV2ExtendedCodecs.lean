-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Data.Int.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Control.Except
import Trusted
import Trusted.Correspondence
import Anneal.MirWp
import Anneal.MirCorrespondence.ByteCodec
import Anneal.MirCorrespondence.LayoutAndAlign
import Anneal.MirCorrespondence.MiriMemoryBridge
import Anneal.MirCorrespondence.SimHelpers
import Anneal.MirCorrespondence.ProfileV2RefMachine
import Anneal.MirCorrespondence.ProfileV2Correspondence

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence

/-!
# Profile v2 Extended Codecs, Alignment, and Decode Guards

Standalone mechanized proofs
(`Anneal.MirCorrespondence.ProfileV2ExtendedCodecs`) pinning Profile v2 byte
codecs, zero-length array layout alignment, and decode failure behavior
over `Trusted.MirSemantics.Bytes`, `Trusted.MirSemantics.Layout`, and
`Miri.Memory.Allocation`:

1. **Extended type codecs:** little-endian `encodeValV2` / `decodeValV2`
   round-trips with exact byte sequences for `bool`, `char`, `Ordering`,
   `()`, zero-sized and scalar-tagged admitted enums, thin and wide slice
   references, `RangeTo<usize>`, `RangeFrom<usize>`, and fixed arrays `[T; N]`.
2. **Integer storage parity and endian contrast:** `Trusted.MirSemantics`
   integer byte encoding and `.uninit` handling agree with
   `Miri.Memory.Allocation.writeScalar` / `getBytesUnchecked` / `readScalar`
   at `refRuntimeLayoutV2.base` across all six integer widths, and multi-byte
   `decodeValV2 .little` differs from `.big`.
3. **Zero-length array alignment:** `[T; 0]` and `[[T; N]; 0]` retain `T`'s
   alignment in `layoutOfTyV2`, and misaligned indirect loads/stores fault with
   `.error .undefined`.
4. **Decode guards:** uninitialized bytes, invalid `bool` / `char` /
   `Ordering` / enum tag encodings, wrong byte lengths, and partial arrays fail
   closed as expected.
-/

section ExtendedCodecs

private theorem not_nat_beq_of_ne {a b : Nat} (h : a ≠ b) : (!Nat.beq a b) = true := by
  cases h_eq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true h_eq))

private theorem not_nat_beq_self (n : Nat) : (!Nat.beq n n) = false := by
  rw [Nat.beq_refl]; rfl

private theorem truncateBits_ofNat_lt (w : IntWidth) (n : Nat)
    (h_w : n < Nat.pow 2 w.bitWidth) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  have h128 := Nat.lt_of_lt_of_le h_w (intWidth_modulus_le_u128 w)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_truncateBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h128]
  exact Nat.mod_eq_of_lt h_w

private theorem bitVec128_ofNat_toNat_lt {n k : Nat} (h : n < Nat.pow 2 k)
    (hk : Nat.pow 2 k ≤ Nat.pow 2 128) :
    (BitVec.ofNat 128 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h hk)

private theorem decodeUInt_singleton (endian : TargetEndian) (b : UInt8) :
    decodeUInt endian [b] = b.toNat := by
  cases endian with
  | little => dsimp only [decodeUInt, natOfLeBytes]; rw [Nat.mul_zero, Nat.add_zero]
  | big =>
    dsimp only [decodeUInt]; rw [List.reverse_singleton]
    dsimp only [natOfLeBytes]; rw [Nat.mul_zero, Nat.add_zero]

/-- In-bounds `Trusted.MirSemantics.getElem?` witnesses list membership. -/
private theorem core_mirGetElem?_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α},
      Trusted.MirSemantics.getElem? xs i = some x → x ∈ xs
  | _ :: _, 0, _, h => by injection h with ha; subst ha; exact List.Mem.head _
  | x :: xs, i + 1, y, h => List.Mem.tail x (core_mirGetElem?_mem h)

/-- Profile v2 little-endian `bool` encode/decode round-trip. -/
theorem encodeValV2_decodeValV2_bool_little (b : Bool) :
    let enc := [AllocByte.init (if b then 1 else 0) none]
    encodeValV2 profileV2TargetEndian .bool (.bool b) = .ok enc ∧
    decodeValV2 profileV2TargetEndian .bool enc = .ok (some (.bool b)) := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- Profile v2 little-endian `char` encode/decode round-trip across all
Unicode scalar values. -/
theorem encodeValV2_decodeValV2_char_little (c : Char) :
    let enc := (leBytesOfNat 4 c.toNat).map (fun b => AllocByte.init b none)
    encodeValV2 profileV2TargetEndian .char (.char c) = .ok enc ∧
    decodeValV2 profileV2TargetEndian .char enc = .ok (some (.char c)) := by
  intro enc; refine ⟨rfl, ?_⟩
  have h32 : c.toNat < Nat.pow 2 32 := UInt32.toNat_lt c.val
  have h_dec : decodeUInt profileV2TargetEndian (leBytesOfNat 4 c.toNat) = c.toNat := by
    change natOfLeBytes (leBytesOfNat 4 c.toNat) = c.toNat
    rw [natOfLeBytes_leBytesOfNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h32 (by decide))]
  have h_bv := bitVec128_ofNat_toNat_lt h32 (by decide)
  have h_tr := truncateBits_ofNat_lt .i32 c.toNat h32
  have h_uni : isUnicodeScalar c.toNat = true := by
    dsimp only [isUnicodeScalar]
    change (Nat.ble c.val.toNat 1114111 &&
      !(Nat.ble 55296 c.val.toNat && Nat.ble c.val.toNat 57343)) = true
    cases c.valid with
    | inl h =>
      rw [Nat.ble_eq.mpr (Nat.le_of_lt (Nat.lt_trans h (by decide))),
        Bool.eq_false_iff.mpr (fun hb => Nat.not_le_of_gt h (Nat.ble_eq.mp hb))]; rfl
    | inr h =>
      rw [Nat.ble_eq.mpr (Nat.le_of_lt_succ h.2),
        Bool.eq_false_iff.mpr (fun hb => Nat.not_le_of_gt h.1 (Nat.ble_eq.mp hb)),
        Bool.and_false]; rfl
  dsimp only [decodeValV2, decodeVal, layoutOfTy, enc]
  rw [List.length_map, leBytesOfNat_length, initBytes?_map_init]; dsimp only
  rw [h_dec]; dsimp only [evalConstLit]
  rw [h_tr, bne_self_eq_false, ite_false_eq, h_bv, h_uni, Char.ofNat_toNat]; rfl

/-- Profile v2 little-endian `Ordering` encode/decode round-trip. -/
theorem encodeValV2_decodeValV2_ordering_little (ord : OrderingVal) :
    let enc :=
      (leBytesOfNat 1 (orderingTagBits ord)).map (fun b => AllocByte.init b none)
    encodeValV2 profileV2TargetEndian .ordering (.ordering ord) = .ok enc ∧
    decodeValV2 profileV2TargetEndian .ordering enc = .ok (some (.ordering ord)) := by
  cases ord <;> exact ⟨rfl, rfl⟩

/-- Profile v2 little-endian `unit` encode/decode round-trip. -/
theorem encodeValV2_decodeValV2_unit_little :
    encodeValV2 profileV2TargetEndian .unit .unit = .ok [] ∧
    decodeValV2 profileV2TargetEndian .unit [] = .ok (some .unit) := ⟨rfl, rfl⟩

private theorem findDiscrVariantAux_of_pairwiseNe :
    ∀ (ds : List Nat) (idx i : Nat) (disc : Nat),
      (∀ d, d ∈ ds → d < Nat.pow 2 128) → natListPairwiseNe ds = true →
      Trusted.MirSemantics.getElem? ds i = some disc →
      findDiscrVariantAux idx (BitVec.ofNat 128 disc) ds = some (idx + i)
  | [], _, _, _, _, _, h_get => by cases h_get
  | _ :: _, idx, 0, _, _, _, h_get => by
    injection h_get with h_eq; subst h_eq; dsimp only [findDiscrVariantAux]
    rw [beq_self_eq_true, ite_true_eq, Nat.add_zero]
  | d :: rest, idx, i + 1, disc, h_lt, h_pw, h_get => by
    dsimp only [natListPairwiseNe] at h_pw; rw [Bool.and_eq_true] at h_pw
    have h_d_ne : d ≠ disc := fun h_eq => by
      subst h_eq; exact absurd rfl (natNotElem_ne h_pw.1 h_get)
    have h_bv_ne : (BitVec.ofNat 128 d == BitVec.ofNat 128 disc) = false := by
      cases h_eq : (BitVec.ofNat 128 d == BitVec.ofNat 128 disc) with
      | false => rfl
      | true =>
        have h_n := congrArg BitVec.toNat (eq_of_beq h_eq)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (h_lt d (List.Mem.head rest)),
          Nat.mod_eq_of_lt
            (h_lt disc (List.Mem.tail d (core_mirGetElem?_mem h_get)))] at h_n
        exact absurd h_n h_d_ne
    dsimp only [findDiscrVariantAux]
    rw [h_bv_ne, ite_false_eq, findDiscrVariantAux_of_pairwiseNe rest (idx + 1) i disc
      (fun x hx => h_lt x (List.Mem.tail d hx)) h_pw.2 h_get, Nat.add_assoc, Nat.add_comm 1 i]

private theorem enum_checkVal_true (ety : EnumTy) (v : Nat)
    (h_adm : enumAdmitted ety = true)
    (h_v : Nat.blt v ety.discriminants.length = true) :
    checkVal (.enumVal ety v) (.enum ety) = true := by
  dsimp only [checkVal, Val.ty?]; rw [h_adm, h_v]; exact EnumTy.beq_refl ety

/-- Profile v2 exact round-trip for a 1-variant zero-sized admitted `enum`. -/
theorem encodeValV2_decodeValV2_enum_zst_exact (ety : EnumTy) (v : Nat)
    (h_adm : enumAdmitted ety = true) (h_zst_tr : ety.tagRepr = .zeroSized)
    (h_v : Nat.blt v ety.discriminants.length = true) :
    encodeValV2 profileV2TargetEndian (.enum ety) (.enumVal ety v) = .ok [] ∧
    decodeValV2 profileV2TargetEndian (.enum ety) [] = .ok (some (.enumVal ety v)) := by
  have h_ck := enum_checkVal_true ety v h_adm h_v
  have h_ck2 : checkValV2 (.enumVal ety v) (.enum ety) = true := h_ck
  have h_au := h_adm; dsimp only [enumAdmitted] at h_au; simp only [Bool.and_eq_true] at h_au
  rw [h_zst_tr] at h_au
  have h_v_lt : v < 1 :=
    Nat.lt_of_lt_of_eq (nat_lt_of_blt_eq_true h_v) (Nat.eq_of_beq_eq_true h_au.2)
  have hv0 : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h_v_lt)
  subst hv0
  have h_lay : layoutOfTy (.enum ety) = some ⟨0, 0⟩ := by
    dsimp only [layoutOfTy]; rw [h_adm, h_zst_tr]; rfl
  have h_zst : isZstEnumTy ety = true := by dsimp only [isZstEnumTy]; rw [h_zst_tr]; exact h_adm
  refine ⟨by dsimp only [encodeValV2, encodeVal]; rw [h_ck2, h_ck, h_zst_tr]; rfl, ?_⟩
  dsimp only [decodeValV2, decodeVal]; rw [h_lay]; dsimp only [evalConstLit]; rw [h_zst]; rfl

/-- Profile v2 exact little-endian round-trip for a scalar-tagged admitted
`enum`, pinning the tag bytes explicitly. -/
theorem encodeValV2_decodeValV2_enum_scalar_exact (ety : EnumTy) (v : Nat)
    (tagW : IntWidth) (tagS : Bool) (disc : Nat)
    (h_adm : enumAdmitted ety = true) (h_tr : ety.tagRepr = .scalar tagW tagS)
    (h_get : Trusted.MirSemantics.getElem? ety.discriminants v = some disc)
    (h_v : Nat.blt v ety.discriminants.length = true) :
    let enc := (leBytesOfNat tagW.byteSize disc).map (fun b => AllocByte.init b none)
    encodeValV2 profileV2TargetEndian (.enum ety) (.enumVal ety v) = .ok enc ∧
    decodeValV2 profileV2TargetEndian (.enum ety) enc = .ok (some (.enumVal ety v)) := by
  intro enc
  have h_ck := enum_checkVal_true ety v h_adm h_v
  have h_ck2 : checkValV2 (.enumVal ety v) (.enum ety) = true := h_ck
  have h_au := h_adm; dsimp only [enumAdmitted] at h_au; simp only [Bool.and_eq_true] at h_au
  let ⟨⟨⟨⟨_, _⟩, h_all_lt⟩, h_pw⟩, h_tag⟩ := h_au
  rw [h_tr] at h_tag
  have h_disc_lt := nat_lt_of_blt_eq_true (list_all_mirGetElem?
    (p := fun d => Nat.blt d (Nat.pow 2 ety.discrWidth.bitWidth)) h_all_lt h_get)
  have h_tag_round := eq_of_beq (list_all_mirGetElem?
    (p := fun d => let dBits := BitVec.ofNat 128 d
      tagBitsToDiscrBits tagW tagS ety.discrWidth (truncateBits tagW dBits) == dBits) h_tag h_get)
  have h_sz : (intLayout tagW).size = tagW.byteSize := by cases tagW <;> rfl
  have h_nz : Nat.beq tagW.byteSize 0 = false := by cases tagW <;> rfl
  have h_pow : HPow.hPow (256 : Nat) tagW.byteSize = Nat.pow 2 tagW.bitWidth := by
    cases tagW <;> rfl
  have h_bits_eq :
      BitVec.ofNat 128 (HMod.hMod disc (HPow.hPow (256 : Nat) tagW.byteSize)) =
        truncateBits tagW (BitVec.ofNat 128 disc) := by
    apply BitVec.eq_of_toNat_eq
    have h_ml : HMod.hMod disc (Nat.pow 2 tagW.bitWidth) < Nat.pow 2 128 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (intWidth_modulus_pos tagW))
        (intWidth_modulus_le_u128 tagW)
    have h_dl := Nat.lt_of_lt_of_le h_disc_lt (intWidth_modulus_le_u128 ety.discrWidth)
    rw [h_pow, BitVec.toNat_ofNat]
    change HMod.hMod (HMod.hMod disc (Nat.pow 2 tagW.bitWidth)) (Nat.pow 2 128) = _
    rw [Nat.mod_eq_of_lt h_ml, toNat_truncateBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h_dl]; rfl
  have h_all128_fn : ∀ (ds : List Nat),
      ds.all (fun d => Nat.blt d (Nat.pow 2 ety.discrWidth.bitWidth)) = true →
      ∀ d, d ∈ ds → d < Nat.pow 2 128 := fun ds hds d hd => by
    induction ds with
    | nil => cases hd
    | cons a as ihx =>
      dsimp only [List.all] at hds; rw [Bool.and_eq_true] at hds
      cases hd with
      | head _ =>
        exact Nat.lt_of_lt_of_le (nat_lt_of_blt_eq_true hds.1)
          (intWidth_modulus_le_u128 ety.discrWidth)
      | tail _ hm => exact ihx hds.2 hm
  have h_find := findDiscrVariantAux_of_pairwiseNe ety.discriminants 0 v disc
    (h_all128_fn ety.discriminants h_all_lt) h_pw h_get
  rw [Nat.zero_add] at h_find
  refine ⟨by dsimp only [encodeValV2, encodeVal]; rw [h_ck2, h_ck, h_tr, h_get]; rfl, ?_⟩
  have h_lay : layoutOfTy (.enum ety) = some (intLayout tagW) := by
    dsimp only [layoutOfTy]; rw [h_adm, h_tr]; rfl
  dsimp only [decodeValV2, decodeVal]; rw [h_lay]; dsimp only [enc]
  rw [List.length_map, leBytesOfNat_length, h_sz, Nat.beq_refl, h_nz, initBytes?_map_init]
  dsimp only [decodeUInt, profileV2TargetEndian]
  change (match evalConstLit (.enum ety) (.scalar (BitVec.ofNat 128
      (natOfLeBytes (leBytesOfNat tagW.byteSize disc)))) with
    | Except.ok v => Except.ok (some v) | Except.error k => Except.error k) = _
  rw [natOfLeBytes_leBytesOfNat, h_bits_eq]
  dsimp only [evalConstLit, findDiscrVariant?]; rw [h_tr]; dsimp only
  rw [h_adm, truncateBits_idem, bne_self_eq_false, h_tag_round, h_find]; rfl

/-- Profile v2 little-endian admitted fieldless `enum` encode/decode
round-trip pinning exact encoded bytes across both `tagRepr` cases. -/
theorem encodeValV2_decodeValV2_enum_little (ety : EnumTy) (v : Nat)
    (h_adm : enumAdmitted ety = true)
    (h_v : Nat.blt v ety.discriminants.length = true) :
    let enc : List AllocByte :=
      match ety.tagRepr with
      | .zeroSized => []
      | .scalar tagW _ =>
        match Trusted.MirSemantics.getElem? ety.discriminants v with
        | some disc => (leBytesOfNat tagW.byteSize disc).map (fun b => AllocByte.init b none)
        | none => []
    encodeValV2 profileV2TargetEndian (.enum ety) (.enumVal ety v) = .ok enc ∧
    decodeValV2 profileV2TargetEndian (.enum ety) enc = .ok (some (.enumVal ety v)) := by
  intro enc
  cases h_tr : ety.tagRepr with
  | zeroSized =>
    dsimp only [enc]; rw [h_tr]; exact encodeValV2_decodeValV2_enum_zst_exact ety v h_adm h_tr h_v
  | scalar tagW tagS =>
    let ⟨disc, h_get⟩ := mirGetElem?_some_of_lt (nat_lt_of_blt_eq_true h_v)
    dsimp only [enc]; rw [h_tr, h_get]
    exact encodeValV2_decodeValV2_enum_scalar_exact ety v tagW tagS disc h_adm h_tr h_get h_v

private theorem decodeValV2_ref_ne_fmt
    (endian : TargetEndian) (m : Trusted.MirAst.Mutability)
    {pt : MirTy} (h_notFmt : MirTy.beq pt .fmtFormatter = false := by rfl)
    (bytes : List AllocByte) :
    decodeValV2 endian (.ref m pt) bytes = decodePtrLikeV2 endian pt bytes := by
  cases pt with
  | fmtFormatter => cases h_notFmt
  | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _
  | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _ | union_ _ _
  | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | dynTrait _
  | dynMetadata _ | simd _ _ _ | fnDef _ | fnPtr _ | unsafeCell _ | atomic _
  | unsupported =>
    cases m <;> rfl

/-- Profile v2 little-endian thin-reference encode/decode round-trip. -/
theorem encodeValV2_decodeValV2_ref_thinPtr_little
    (m : Trusted.MirAst.Mutability) (pt : MirTy) (pv : PtrVal)
    (h_sized : isUnsizedTy pt = false) (h_w : pv.width = .isize)
    (h_notFmt : MirTy.beq pt .fmtFormatter = false := by rfl) :
    let enc :=
      (leBytesOfNat 8 pv.offsetBytes.toNat).map (fun b => AllocByte.init b pv.allocId)
    encodeValV2 profileV2TargetEndian (.ref m pt) (.ptr pv) = .ok enc ∧
    decodeValV2 profileV2TargetEndian (.ref m pt) enc = .ok (some (.ptr pv)) := by
  intro enc
  have h_raw := encodeValV2_decodeValV2_thinPtr_little m pt pv h_sized h_w h_notFmt
  dsimp only at h_raw
  have h_ck_ref : checkValV2 (.ptr pv) (.ref m pt) = true := by
    dsimp only [checkValV2]; rw [h_notFmt, h_sized, h_w]; rfl
  have h_ck_raw : checkValV2 (.ptr pv) (.rawPtr m pt) = true := by
    dsimp only [checkValV2]; rw [h_notFmt, h_sized, h_w]; rfl
  refine ⟨?_, ?_⟩
  · have h_e := h_raw.1; dsimp only [encodeValV2] at h_e; dsimp only [encodeValV2]
    rw [h_ck_ref]; rw [h_ck_raw] at h_e; exact h_e
  · rw [decodeValV2_ref_ne_fmt profileV2TargetEndian m h_notFmt]
    have h_dec := h_raw.2
    cases pt with
    | str => cases h_sized
    | fmtFormatter => cases h_notFmt
    | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
    | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
    | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _ | union_ _ _
    | recAdt _ _ | recSelf _ | adtEnum _ _ | nonZero _ _ | float _ | dynTrait _
    | dynMetadata _ | simd _ _ _ | fnDef _ | fnPtr _ | unsafeCell _ | atomic _
    | unsupported =>
      exact h_dec

/-- Profile v2 little-endian wide slice reference encode/decode round-trip. -/
theorem encodeValV2_decodeValV2_ref_wideSlicePtr_little
    (m : Trusted.MirAst.Mutability) (elem : MirTy) (pv : PtrVal)
    (len : UInt64) (h_w : pv.width = .isize) :
    let pBytes :=
      (leBytesOfNat 8 pv.offsetBytes.toNat).map (fun b => AllocByte.init b pv.allocId)
    let lBytes := (leBytesOfNat 8 len.toNat).map (fun b => AllocByte.init b none)
    encodeValV2 profileV2TargetEndian (.ref m (.slice elem)) (.slicePtr pv len) =
      .ok (pBytes ++ lBytes) ∧
    decodeValV2 profileV2TargetEndian (.ref m (.slice elem)) (pBytes ++ lBytes) =
      .ok (some (.slicePtr pv len)) := by
  intro pBytes lBytes
  have h_raw := encodeValV2_decodeValV2_wideSlicePtr_little m elem pv len h_w
  dsimp only at h_raw
  have h_ck_ref : checkValV2 (.slicePtr pv len) (.ref m (.slice elem)) = true := by
    dsimp only [checkValV2]; rw [h_w]; rfl
  have h_ck_raw : checkValV2 (.slicePtr pv len) (.rawPtr m (.slice elem)) = true := by
    dsimp only [checkValV2]; rw [h_w]; rfl
  refine ⟨?_, ?_⟩
  · have h_e := h_raw.1; dsimp only [encodeValV2] at h_e; dsimp only [encodeValV2]
    rw [h_ck_ref]; rw [h_ck_raw] at h_e; exact h_e
  · cases m <;> exact h_raw.2

private theorem decodeRange_roundtrip_u64 (u : UInt64) :
    UInt64.ofNat (decodeUInt profileV2TargetEndian (leBytesOfNat 8 u.toNat)) = u := by
  change UInt64.ofNat (natOfLeBytes (leBytesOfNat 8 u.toNat)) = u
  rw [natOfLeBytes_leBytesOfNat, Nat.mod_eq_of_lt (u64_toNat_lt_pow64 u)]
  exact u64_eq_of_toNat_eq (u64_ofNat_toNat_of_lt (u64_toNat_lt_pow64 u))

/-- Profile v2 little-endian `RangeTo<usize>` encode/decode round-trip. -/
theorem encodeValV2_decodeValV2_rangeTo_little (e : UInt64) :
    let enc := (leBytesOfNat 8 e.toNat).map (fun b => AllocByte.init b none)
    encodeValV2 profileV2TargetEndian (.rangeTo (.int .isize false)) (.rangeTo e) = .ok enc ∧
    decodeValV2 profileV2TargetEndian (.rangeTo (.int .isize false)) enc =
      .ok (some (.rangeTo e)) := by
  intro enc; refine ⟨rfl, ?_⟩; dsimp only [decodeValV2, enc]
  rw [List.length_map, leBytesOfNat_length, not_nat_beq_self 8, ite_false_eq,
    initBytes?_map_init]
  exact congrArg (fun x => Except.ok (some (Val.rangeTo x))) (decodeRange_roundtrip_u64 e)

/-- Profile v2 little-endian `RangeFrom<usize>` encode/decode round-trip. -/
theorem encodeValV2_decodeValV2_rangeFrom_little (s : UInt64) :
    let enc := (leBytesOfNat 8 s.toNat).map (fun b => AllocByte.init b none)
    encodeValV2 profileV2TargetEndian (.rangeFrom (.int .isize false)) (.rangeFrom s) = .ok enc ∧
    decodeValV2 profileV2TargetEndian (.rangeFrom (.int .isize false)) enc =
      .ok (some (.rangeFrom s)) := by
  intro enc; refine ⟨rfl, ?_⟩; dsimp only [decodeValV2, enc]
  rw [List.length_map, leBytesOfNat_length, not_nat_beq_self 8, ite_false_eq,
    initBytes?_map_init]
  exact congrArg (fun x => Except.ok (some (Val.rangeFrom x))) (decodeRange_roundtrip_u64 s)

private theorem encodeValListWith_decodeFixedChunks (elemSize : Nat)
    (encFn : Val → Except FaultKind (List AllocByte))
    (decFn : List AllocByte → Except FaultKind (Option Val)) :
    ∀ (vs : List Val),
      (∀ v, v ∈ vs → ∃ bs, encFn v = .ok bs ∧ bs.length = elemSize ∧ decFn bs = .ok (some v)) →
      ∃ enc, encodeValListWith encFn vs = .ok enc ∧ enc.length = vs.length * elemSize ∧
        decodeFixedChunks elemSize decFn vs.length enc = .ok (some vs)
  | [], _ => ⟨[], rfl, (Nat.zero_mul elemSize).symm, rfl⟩
  | v :: rest, h_all => by
    let ⟨bs, h_e, h_blen, h_d⟩ := h_all v (List.Mem.head rest)
    let ⟨restEnc, h_re, h_rlen, h_rd⟩ :=
      encodeValListWith_decodeFixedChunks elemSize encFn decFn rest
        (fun x hx => h_all x (List.Mem.tail v hx))
    refine ⟨bs ++ restEnc, by dsimp only [encodeValListWith]; rw [h_e, h_re],
      by rw [List.length_append, h_blen, h_rlen, List.length_cons, Nat.succ_mul, Nat.add_comm],
      by rw [List.length_cons]; dsimp only [decodeFixedChunks]
         rw [← h_blen, List.take_left, List.drop_left, h_blen, h_d, h_rd]⟩

private theorem layoutOfTyV2_of_dataTy :
    ∀ (t : MirTy), inCorrespondedDataTyV2 t = true → isSupportedV2DataTy t = true →
      ∃ lay, layoutOfArrayV2 t = some lay ∧ layoutOfTyV2 t = some lay
  | .bool, _, _ => ⟨⟨1, 0⟩, rfl, rfl⟩
  | .int w _, _, _ => ⟨intLayout w, rfl, rfl⟩
  | .char, _, _ => ⟨⟨4, 2⟩, rfl, rfl⟩
  | .ordering, _, _ => ⟨⟨1, 0⟩, rfl, rfl⟩
  | .unit, _, _ => ⟨⟨0, 0⟩, rfl, rfl⟩
  | .never, _, _ => ⟨⟨0, 0⟩, rfl, rfl⟩
  | .enum ety, _, h_sup => by
    have h_adm : enumAdmitted ety = true := h_sup
    cases h_tr : ety.tagRepr with
    | zeroSized => exact ⟨⟨0, 0⟩,
        by dsimp only [layoutOfArrayV2, layoutOfTy]; rw [h_adm, h_tr]; rfl,
        by unfold layoutOfTyV2; dsimp only [layoutOfTy]; rw [h_adm, h_tr]; rfl⟩
    | scalar tagW _ => exact ⟨intLayout tagW,
        by dsimp only [layoutOfArrayV2, layoutOfTy]; rw [h_adm, h_tr]; rfl,
        by unfold layoutOfTyV2; dsimp only [layoutOfTy]; rw [h_adm, h_tr]; rfl⟩
  | .array sub len, h_c, h_sup => by
    let ⟨subLay, h_arr, _⟩ := layoutOfTyV2_of_dataTy sub h_c h_sup
    exact ⟨⟨len * subLay.size, subLay.alignLog2⟩,
      by dsimp only [layoutOfArrayV2, layoutOfTy]; rw [h_arr],
      by unfold layoutOfTyV2; dsimp only [layoutOfTy]; rw [h_arr]⟩
  | .rawPtr _ _, h_c, _ | .ref _ _, h_c, _ | .slice _, h_c, _ | .str, h_c, _
  | .vec _, h_c, _ | .box _, h_c, _ | .rangeTo _, h_c, _ | .rangeFrom _, h_c, _
  | .range _, h_c, _ | .option _, h_c, _ | .tuple _, h_c, _ | .struct_ _ _, h_c, _
  | .recAdt _ _, h_c, _ | .adtEnum _ _, h_c, _ | .recSelf _, h_c, _
  | .nonZero _ _, h_c, _ | .float _, h_c, _ | .unsupported, h_c, _ => by cases h_c

private theorem dataTy_checkValV2_absurd (elem : MirTy) (v : Val)
    (h_ne : match elem, v with
      | .bool, .bool _ | .int _ _, .scalar _ | .char, .char _ | .ordering, .ordering _
      | .unit, .unit | .enum _, .enumVal _ _ | .array _ _, .array _ => False | _, _ => True)
    (h_c : inCorrespondedDataTyV2 elem = true) (h_ck : checkValV2 v elem = true) : False := by
  cases v with
  | boxPtr _ ov | optionVal ov =>
    cases ov <;> cases elem <;> first | (cases h_c <;> cases h_ck) | cases h_ck
  | _ => cases elem <;> first | exact h_ne | (cases h_c <;> cases h_ck) | cases h_ck

private theorem encodeValV2_decodeValV2_dataTy_little :
    ∀ (elem : MirTy) (v : Val),
      inCorrespondedDataTyV2 elem = true → isSupportedV2DataTy elem = true →
      checkValV2 v elem = true →
      ∃ elemLay enc, layoutOfTyV2 elem = some elemLay ∧
        encodeValV2 profileV2TargetEndian elem v = .ok enc ∧ enc.length = elemLay.size ∧
        decodeValV2 profileV2TargetEndian elem enc = .ok (some v)
  | .bool, v, h_c, _, h_ck => by
    cases v with
    | bool b =>
      let ⟨he, hd⟩ := encodeValV2_decodeValV2_bool_little b
      exact ⟨⟨1, 0⟩, _, rfl, he, rfl, hd⟩
    | _ => exact False.elim (dataTy_checkValV2_absurd .bool _ trivial h_c h_ck)
  | .int w s, v, h_c, _, h_ck => by
    cases v with
    | scalar sv =>
      dsimp only [checkValV2, checkVal, Val.ty?] at h_ck
      cases h_wf : sv.wf with
      | false => rw [h_wf] at h_ck; cases h_ck
      | true =>
        simp only [h_wf, ite_true] at h_ck
        have h_eq := MirTy.eq_of_beq h_ck
        have h_weq : sv.width = w := by injection h_eq
        have h_seq : sv.signed = s := by injection h_eq
        have h_tr : truncateBits w sv.bits = sv.bits := by
          dsimp only [ScalarVal.wf] at h_wf; rw [h_weq] at h_wf; exact eq_of_beq h_wf
        have h_sv : sv = ⟨w, s, truncateBits w sv.bits⟩ := by
          cases sv with | mk _ _ _ => subst h_weq h_seq; rw [h_tr]
        rw [h_sv]
        let ⟨he, hd⟩ := encodeValV2_decodeValV2_int_little w s sv.bits
        refine ⟨intLayout w, _, rfl, he, ?_, hd⟩
        rw [List.length_map, leBytesOfNat_length]; cases w <;> rfl
    | _ => exact False.elim (dataTy_checkValV2_absurd (.int w s) _ trivial h_c h_ck)
  | .char, v, h_c, _, h_ck => by
    cases v with
    | char c =>
      let ⟨he, hd⟩ := encodeValV2_decodeValV2_char_little c; exact ⟨⟨4, 2⟩, _, rfl, he, rfl, hd⟩
    | _ => exact False.elim (dataTy_checkValV2_absurd .char _ trivial h_c h_ck)
  | .ordering, v, h_c, _, h_ck => by
    cases v with
    | ordering ord =>
      let ⟨he, hd⟩ := encodeValV2_decodeValV2_ordering_little ord
      exact ⟨⟨1, 0⟩, _, rfl, he, rfl, hd⟩
    | _ => exact False.elim (dataTy_checkValV2_absurd .ordering _ trivial h_c h_ck)
  | .unit, v, h_c, _, h_ck => by
    cases v with
    | unit => exact ⟨⟨0, 0⟩, [], rfl, encodeValV2_decodeValV2_unit_little.1, rfl,
        encodeValV2_decodeValV2_unit_little.2⟩
    | _ => exact False.elim (dataTy_checkValV2_absurd .unit _ trivial h_c h_ck)
  | .never, v, h_c, _, h_ck => False.elim (dataTy_checkValV2_absurd .never v trivial h_c h_ck)
  | .enum ety, v, h_c, h_sup, h_ck => by
    cases v with
    | enumVal ety' idx =>
      have h_adm : enumAdmitted ety = true := h_sup
      dsimp only [checkValV2, checkVal, Val.ty?] at h_ck
      cases h_ev : enumAdmitted ety' && Nat.blt idx ety'.discriminants.length with
      | false => rw [h_ev] at h_ck; cases h_ck
      | true =>
        rw [h_ev] at h_ck; have h_ety : ety' = ety := by injection (MirTy.eq_of_beq h_ck)
        subst h_ety; rw [Bool.and_eq_true] at h_ev
        cases h_tr : ety'.tagRepr with
        | zeroSized =>
          let ⟨he, hd⟩ := encodeValV2_decodeValV2_enum_zst_exact ety' idx h_adm h_tr h_ev.2
          exact ⟨⟨0, 0⟩, [],
            by unfold layoutOfTyV2; dsimp only [layoutOfTy]; rw [h_adm, h_tr]; rfl, he, rfl, hd⟩
        | scalar tagW tagS =>
          let ⟨disc, h_get⟩ := mirGetElem?_some_of_lt (nat_lt_of_blt_eq_true h_ev.2)
          let ⟨he, hd⟩ := encodeValV2_decodeValV2_enum_scalar_exact ety' idx tagW tagS disc
            h_adm h_tr h_get h_ev.2
          exact ⟨intLayout tagW, _,
            by unfold layoutOfTyV2; dsimp only [layoutOfTy]; rw [h_adm, h_tr]; rfl,
            he, by rw [List.length_map, leBytesOfNat_length]; cases tagW <;> rfl, hd⟩
    | _ => exact False.elim (dataTy_checkValV2_absurd (.enum ety) _ trivial h_c h_ck)
  | .array sub len, v, h_c, h_sup, h_ck => by
    cases v with
    | array vs =>
      dsimp only [inCorrespondedDataTyV2] at h_c; dsimp only [isSupportedV2DataTy] at h_sup
      dsimp only [checkValV2] at h_ck; rw [Bool.and_eq_true] at h_ck
      have h_vlen : vs.length = len := Nat.eq_of_beq_eq_true h_ck.1
      have h_uni : ∀ x, x ∈ vs → checkValV2 x sub = true := by
        have : ∀ xs, checkValUniformV2 (fun y => checkValV2 y sub) xs = true →
            ∀ x, x ∈ xs → checkValV2 x sub = true := fun xs hu x hm => by
          induction xs with
          | nil => cases hm
          | cons y ys ihy =>
            dsimp only [checkValUniformV2] at hu; rw [Bool.and_eq_true] at hu
            cases hm with | head _ => exact hu.1 | tail _ hmr => exact ihy hu.2 hmr
        exact this vs h_ck.2
      let ⟨subLay, h_arr_lay_sub, h_slay⟩ := layoutOfTyV2_of_dataTy sub h_c h_sup
      have h_elem_ok : ∀ x, x ∈ vs →
          ∃ bs, encodeValV2 profileV2TargetEndian sub x = .ok bs ∧ bs.length = subLay.size ∧
            decodeValV2 profileV2TargetEndian sub bs = .ok (some x) := fun x hx => by
        let ⟨l', bs, hl', he', hblen', hd'⟩ :=
          encodeValV2_decodeValV2_dataTy_little sub x h_c h_sup (h_uni x hx)
        rw [h_slay] at hl'; injection hl' with hleq; subst hleq; exact ⟨bs, he', hblen', hd'⟩
      let ⟨enc, h_elist, h_elen, h_dchunks⟩ := encodeValListWith_decodeFixedChunks subLay.size
        (encodeValV2 profileV2TargetEndian sub) (decodeValV2 profileV2TargetEndian sub)
        vs h_elem_ok
      have h_cv : checkValV2 (.array vs) (.array sub len) = true := by
        dsimp only [checkValV2]; rw [h_ck.1, h_ck.2]; rfl
      refine ⟨⟨len * subLay.size, subLay.alignLog2⟩, enc,
        by unfold layoutOfTyV2; dsimp only [layoutOfTy]; rw [h_arr_lay_sub],
        by unfold encodeValV2; rw [h_cv]; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
           rw [h_slay, h_ck.1]; exact h_elist,
        by rw [h_elen, h_vlen],
        by unfold decodeValV2; rw [h_slay]; dsimp only
           rw [show Nat.beq enc.length (len * subLay.size) = true from
             by rw [h_elen, h_vlen]; exact Nat.beq_refl _]
           simp only [Bool.not_true, Bool.false_eq_true, ite_false]
           rw [← h_vlen, h_dchunks]⟩
    | _ => exact False.elim (dataTy_checkValV2_absurd (.array sub len) _ trivial h_c h_ck)
  | .rawPtr _ _, _, h_c, _, _ | .ref _ _, _, h_c, _, _ | .slice _, _, h_c, _, _
  | .str, _, h_c, _, _ | .vec _, _, h_c, _, _ | .box _, _, h_c, _, _ | .rangeTo _, _, h_c, _, _
  | .rangeFrom _, _, h_c, _, _ | .range _, _, h_c, _, _ | .option _, _, h_c, _, _
  | .tuple _, _, h_c, _, _ | .struct_ _ _, _, h_c, _, _ | .recAdt _ _, _, h_c, _, _
  | .adtEnum _ _, _, h_c, _, _ | .recSelf _, _, h_c, _, _ | .nonZero _ _, _, h_c, _, _
  | .float _, _, h_c, _, _ | .unsupported, _, h_c, _, _ => by
    cases h_c

/-- Profile v2 little-endian universal `[T; N]` fixed-size array encode/decode
round-trip over arbitrary corresponded data elements, explicitly pinning the
`encodeValListWith` byte sequence and byte count. -/
theorem encodeValV2_decodeValV2_array_little (elem : MirTy) (len : Nat)
    (vs : List Val) (h_c : inCorrespondedDataTyV2 elem = true)
    (h_sup : isSupportedV2DataTy elem = true) (h_len : vs.length = len)
    (h_vals : ∀ v, v ∈ vs → checkValV2 v elem = true) :
    ∃ elemLay enc, layoutOfTyV2 elem = some elemLay ∧
      encodeValListWith (encodeValV2 profileV2TargetEndian elem) vs = .ok enc ∧
      enc.length = len * elemLay.size ∧
      encodeValV2 profileV2TargetEndian (.array elem len) (.array vs) = .ok enc ∧
      decodeValV2 profileV2TargetEndian (.array elem len) enc = .ok (some (.array vs)) := by
  have h_uni : ∀ xs, (∀ v, v ∈ xs → checkValV2 v elem = true) →
      checkValUniformV2 (fun v => checkValV2 v elem) xs = true := fun xs hv => by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [checkValUniformV2]
      rw [hv x (List.Mem.head xs), ih (fun y hy => hv y (List.Mem.tail x hy))]; rfl
  have h_ck : checkValV2 (.array vs) (.array elem len) = true := by
    dsimp only [checkValV2]; rw [Nat.beq_eq.mpr h_len, h_uni vs h_vals]; rfl
  let ⟨elemLay, h_arr', h_elemLay⟩ := layoutOfTyV2_of_dataTy elem h_c h_sup
  let ⟨arrLay, enc, h_arrLay, he, h_elen, hd⟩ :=
    encodeValV2_decodeValV2_dataTy_little (.array elem len) (.array vs) h_c h_sup h_ck
  have he_list : encodeValListWith (encodeValV2 profileV2TargetEndian elem) vs = .ok enc := by
    have he' := he; unfold encodeValV2 at he'; rw [h_ck] at he'
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at he'
    rw [h_elemLay, Nat.beq_eq.mpr h_len] at he'; exact he'
  refine ⟨elemLay, enc, h_elemLay, he_list, ?_, he, hd⟩
  have h_l : layoutOfTyV2 (.array elem len) = some ⟨len * elemLay.size, elemLay.alignLog2⟩ := by
    unfold layoutOfTyV2; dsimp only [layoutOfTy]; rw [h_arr']
  rw [h_l] at h_arrLay; injection h_arrLay with h_aeq
  exact h_elen.trans (congrArg LayoutData.size h_aeq.symm)

/-- Multi-element `[u16; 2]` order-pinning witness (`[0x0001u16, 0x0203u16]` ->
`[0x01, 0x00, 0x03, 0x02]`), pinning both byte order and element order. -/
theorem extendedCodec_u16_array_order_witness :
    let u16Ty := MirTy.int .i16 false
    let vals : List Val :=
      [.scalar ⟨.i16, false, BitVec.ofNat 128 0x0001⟩,
       .scalar ⟨.i16, false, BitVec.ofNat 128 0x0203⟩]
    let expectedBytes : List AllocByte :=
      [AllocByte.init 0x01 none, AllocByte.init 0x00 none,
       AllocByte.init 0x03 none, AllocByte.init 0x02 none]
    encodeValV2 profileV2TargetEndian (.array u16Ty 2) (.array vals) = .ok expectedBytes ∧
    decodeValV2 profileV2TargetEndian (.array u16Ty 2) expectedBytes =
      .ok (some (.array vals)) := ⟨rfl, rfl⟩

/-! ### Little-Endian Miri Scalar Storage Parity and Endian Contrast -/

private theorem array_ofFn_leBytesOfNat (n x : Nat) :
    Array.ofFn (fun i : Fin n => UInt8.ofNat (Nat.mod (Nat.div x (Nat.pow 2 (8 * i.1))) 256)) =
      Array.mk (leBytesOfNat n x) := by
  apply Array.toList_inj.mp; apply List.ext_getElem?; intro j
  cases Nat.lt_or_ge j n with
  | inl h_lt =>
    have h_sz : (Array.ofFn (fun i : Fin n =>
        UInt8.ofNat (Nat.mod (Nat.div x (Nat.pow 2 (8 * i.1))) 256))).size = n := Array.size_ofFn
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by rw [h_sz]; exact h_lt),
      Array.getElem_ofFn, leBytesOfNat_getElem? n x j h_lt,
      show Nat.pow 2 (8 * j) = Nat.pow 256 j from Nat.pow_mul 2 8 j]; rfl
  | inr h_ge =>
    have h_l1 : (Array.ofFn (fun i : Fin n =>
        UInt8.ofNat (Nat.mod (Nat.div x (Nat.pow 2 (8 * i.1))) 256))).toList.length ≤ j := by
      rw [Array.length_toList, Array.size_ofFn]; exact h_ge
    rw [List.getElem?_eq_none h_l1, List.getElem?_eq_none (by rw [leBytesOfNat_length]; exact h_ge)]

/-- Profile v2 little-endian `Trusted.MirSemantics` integer byte codec matches
`Miri.Memory.Allocation.writeScalar` / `getBytesUnchecked` / `readScalar` at
`refRuntimeLayoutV2.base` across all 6 integer widths, with `.uninit` check. -/
theorem bytes_codec_matches_miri_v2_little (w : IntWidth) (s : Bool) (bits : BitVec 128) :
    (∃ rawAlloc : Miri.Memory.Allocation Miri.Memory.Provenance Unit,
      Miri.Memory.Allocation.tryNew (Prov := Miri.Memory.Provenance)
        (toMiriSize w) Miri.ABI.Align.ONE .Uninit
        (fun n _ => some (Array.replicate n.bytes.toNat 0)) = .ok rawAlloc) ∧
    (∀ rawAlloc : Miri.Memory.Allocation Miri.Memory.Provenance Unit,
      Miri.Memory.Allocation.tryNew (Prov := Miri.Memory.Provenance)
        (toMiriSize w) Miri.ABI.Align.ONE .Uninit
        (fun n _ => some (Array.replicate n.bytes.toNat 0)) = .ok rawAlloc →
      let alloc := rawAlloc.withExtra
        (Miri.TreeBorrows.BorrowTree.new Miri.Memory.BorTag.one (toMiriSize w))
      let rng := Miri.Memory.allocRange Miri.ABI.Size.ZERO (toMiriSize w)
      let raw := leBytesOfNat w.byteSize (truncateBits w bits).toNat
      let enc := raw.map (fun b => AllocByte.init b none)
      let sc : Miri.Memory.Scalar Miri.Memory.Provenance := .fromScalarInt (miriScalar w bits)
      let v : Val := .scalar ⟨w, s, truncateBits w bits⟩
      ∃ after,
        encodeValV2 profileV2TargetEndian (.int w s) v = .ok enc ∧
        alloc.writeScalar refRuntimeLayoutV2.base rng sc = .ok () after ∧
        after.getBytesUnchecked rng = .ok (Array.mk raw) ∧
        after.readScalar refRuntimeLayoutV2.base rng false = .ok sc ∧
        decodeValV2 profileV2TargetEndian (.int w s) enc = .ok (some v) ∧
        (∃ afterUninit info,
          alloc.writeUninit rng (Miri.ABI.Size.ofBytes 8) = .ok () afterUninit ∧
          afterUninit.readScalar refRuntimeLayoutV2.base rng false =
            .error (.invalidUninitBytes (some info)) ∧
          decodeValV2 profileV2TargetEndian (.int w s)
            (List.replicate w.byteSize .uninit) = .ok none)) := by
  refine ⟨?_, ?_⟩
  · let ⟨ra, h_ok, _⟩ := Miri.Memory.Allocation.tryNew_replicate_full
      (P := Miri.Memory.Provenance) (toMiriSize w) Miri.ABI.Align.ONE 1 (by decide) (by decide)
    exact ⟨ra, h_ok⟩
  · intro rawAlloc h_raw alloc rng raw enc sc v
    let ⟨h_bsz, h_len, h_mut, _, _, h_pm, h_im, _, h_wf, _⟩ :=
      Miri.Memory.Allocation.tryNew_spec (toMiriSize w) Miri.ABI.Align.ONE .Uninit rawAlloc h_raw
    have h_nz : rng.size.bytes ≠ 0 := by cases w <;> decide
    have h_w16 : rng.size.bytes.toNat ≤ 16 := by cases w <;> decide
    have h_bd : rng.start.bytes.toNat + rng.size.bytes.toNat ≤ alloc.byteSize.bytes.toNat := by
      change 0 + (toMiriSize w).bytes.toNat ≤ rawAlloc.byteSize.bytes.toNat
      rw [h_bsz, Nat.zero_add]; exact Nat.le_refl _
    have h_conv : sc.toBitsOrPtrInternal rng.size = .ok (.bits (miriScalar w bits).data) := by
      have h_tb : (miriScalar w bits).toBits (toMiriSize w) = .ok (miriScalar w bits).data := by
        cases w <;> rfl
      dsimp only [sc, rng, Miri.Memory.Scalar.fromScalarInt,
        Miri.Memory.Scalar.toBitsOrPtrInternal, Miri.Memory.allocRange]; rw [h_tb]; rfl
    have h_end : rng.endExclusive = .ok (toMiriSize w) := by cases w <;> rfl
    have h_im_len : alloc.initializationMask.len = alloc.byteSize := by
      change rawAlloc.initializationMask.len = rawAlloc.byteSize; rw [h_im rfl, h_bsz]; rfl
    have h_clear : ∀ fullBytes : Array UInt8,
        alloc.getBytesUnchecked (Miri.Memory.allocRange Miri.ABI.Size.ZERO alloc.byteSize) =
          .ok fullBytes →
        alloc.provenanceMap.clear rng fullBytes
          (Miri.ABI.Size.fromBits refRuntimeLayoutV2.base.pointerWidth.bits) =
          .ok () Miri.Memory.ProvenanceMap.new := fun fullBytes _ => by
      have h_pm_a : alloc.provenanceMap = Miri.Memory.ProvenanceMap.new := h_pm
      change Miri.Memory.ProvenanceMap.clear rng fullBytes (Miri.ABI.Size.ofBytes 8)
        alloc.provenanceMap = .ok () Miri.Memory.ProvenanceMap.new
      rw [h_pm_a]
      exact Miri.Memory.ProvenanceMap.clear_new rng fullBytes (Miri.ABI.Size.ofBytes 8)
        alloc.byteSize (by decide)
        (by change rng.endExclusive = .ok rawAlloc.byteSize; rw [h_bsz]; exact h_end)
    let ⟨after, h_wr, _, _, _, _, _, _, _, _, _, h_init_ok, _, h_gb_bits, _, _⟩ :=
      Miri.Memory.Allocation.writeScalar_spec refRuntimeLayoutV2.base alloc rng sc
        (.bits (miriScalar w bits).data) Miri.Memory.ProvenanceMap.new
        Miri.Memory.ProvenanceMap.new
        (by change rawAlloc.len = rawAlloc.byteSize.bytes.toNat; rw [h_len, h_bsz])
        h_mut h_im_len h_wf h_nz h_w16 h_bd h_conv h_clear rfl
    have h_gb_raw : after.getBytesUnchecked rng = .ok (Array.mk raw) := by
      have h_gb := h_gb_bits (miriScalar w bits).data rfl
      have h_en : (refRuntimeLayoutV2.base.endian == .little) = true := rfl
      simp only [h_en, ite_true, miriScalar_data] at h_gb
      change after.getBytesUnchecked rng =
          .ok (Array.ofFn (fun i : Fin (toMiriSize w).bytes.toNat =>
            UInt8.ofNat (Nat.mod (Nat.div (truncateBits w bits).toNat (Nat.pow 2 (8 * i.1))) 256)))
          at h_gb
      have h_arr : Array.ofFn (fun i : Fin (toMiriSize w).bytes.toNat =>
          UInt8.ofNat (Nat.mod (Nat.div (truncateBits w bits).toNat (Nat.pow 2 (8 * i.1))) 256)) =
          Array.mk raw := by
        cases w <;> exact array_ofFn_leBytesOfNat _ _
      rw [h_arr] at h_gb; exact h_gb
    have h_rd_sc : after.readScalar refRuntimeLayoutV2.base rng false = .ok sc := by
      have h_lt : (truncateBits w bits).toNat < Nat.pow 2 (8 * rng.size.bytes.toNat) := by
        have h_bw : 8 * rng.size.bytes.toNat = w.bitWidth := by cases w <;> rfl
        rw [h_bw, toNat_truncateBits]; exact Nat.mod_lt bits.toNat (intWidth_modulus_pos w)
      have h_gb := h_gb_bits (miriScalar w bits).data rfl; rw [miriScalar_data] at h_gb
      rw [Miri.Memory.Allocation.readScalar_int_roundtrip after refRuntimeLayoutV2.base rng
        (truncateBits w bits) h_init_ok h_w16 h_lt (Or.inl rfl) h_gb]
      exact scalar_fromUInt_truncateBits w bits
    have h_codec := encodeValV2_decodeValV2_int_little w s bits
    have h_uninit_miri : ∃ afterUninit info,
        alloc.writeUninit rng (Miri.ABI.Size.ofBytes 8) = .ok () afterUninit ∧
        afterUninit.readScalar refRuntimeLayoutV2.base rng false =
          .error (.invalidUninitBytes (some info)) := by
      let ⟨init, h_fb, h_wu⟩ := freshAlloc_eq_fromBytes_uninit w h_raw
      cases w <;> (
        injection h_fb with h1; subst h1; injection h_wu with _ h2; subst h2
        exact ⟨_, _, rfl, rfl⟩)
    let ⟨afterUninit, info, h_wu, h_ru⟩ := h_uninit_miri
    exact ⟨after, h_codec.1, h_wr, h_gb_raw, h_rd_sc, h_codec.2,
      afterUninit, info, h_wu, h_ru, by cases w <;> rfl⟩

/-- Multi-byte little-vs-big endian contrast: for every integer width `> 1`
byte (`i16`, `i32`, `i64`, `isize`, `i128`), `decodeValV2 .little` and
`decodeValV2 .big` produce distinct scalar values on `[1, 0, ...]`. -/
theorem decodeValV2_little_ne_big_multiByte (w : IntWidth) (s : Bool)
    (h_mb : 1 < w.byteSize) :
    let enc := (leBytesOfNat w.byteSize 1).map (fun b => AllocByte.init b none)
    decodeValV2 .little (.int w s) enc ≠ decodeValV2 .big (.int w s) enc := by
  cases w with
  | i8 => exact False.elim (Nat.not_lt.mpr (Nat.le_refl 1) h_mb)
  | i16 | i32 | i64 | isize | i128 =>
    intro enc h_eq
    injection h_eq with h1; injection h1 with h2; injection h2 with h3; injection h3 with _ _ h4
    cases congrArg BitVec.toNat h4

/-! ### `[T; 0]` Zero-Length Array Alignment and Misaligned Accesses -/

/-- Zero-length arrays `[T; 0]` have size `0` while preserving `T`'s exact
alignment `alignLog2` in `layoutOfTyV2`. -/
theorem layoutOfTyV2_zeroLenArray_preserves_align (elem : MirTy)
    (lay : Trusted.MirSemantics.LayoutData)
    (h_arr : layoutOfTyV2 (.array elem 0) = some lay) :
    lay.size = 0 ∧
    ∃ elemLay, layoutOfArrayV2 elem = some elemLay ∧ lay.alignLog2 = elemLay.alignLog2 := by
  unfold layoutOfTyV2 at h_arr; dsimp only [layoutOfTy] at h_arr
  cases h_el : layoutOfArrayV2 elem with
  | none => rw [h_el] at h_arr; cases h_arr
  | some elemLay =>
    rw [h_el] at h_arr; injection h_arr with h_eq; subst h_eq
    exact ⟨Nat.zero_mul elemLay.size, elemLay, rfl, rfl⟩

/-- Nested zero-length arrays `[[T; N]; 0]` also preserve the inner element
type's alignment `alignLog2` with total size `0`. -/
theorem layoutOfTyV2_nestedZeroLenArray_preserves_align (elem : MirTy)
    (n : Nat) (lay : Trusted.MirSemantics.LayoutData)
    (h_arr : layoutOfTyV2 (.array (.array elem n) 0) = some lay) :
    lay.size = 0 ∧
    ∃ elemLay, layoutOfArrayV2 elem = some elemLay ∧ lay.alignLog2 = elemLay.alignLog2 := by
  let ⟨h_sz, midLay, h_mid, h_al⟩ :=
    layoutOfTyV2_zeroLenArray_preserves_align (.array elem n) lay h_arr
  dsimp only [layoutOfArrayV2] at h_mid
  cases h_el : layoutOfArrayV2 elem with
  | none => rw [h_el] at h_mid; cases h_mid
  | some elemLay =>
    rw [h_el] at h_mid; injection h_mid with h_meq; subst h_meq; exact ⟨h_sz, elemLay, rfl, h_al⟩

private theorem layoutOfArrayV2_eq_layoutOfTyV2_of_dataTy :
    ∀ (elem : MirTy), inCorrespondedDataTyV2 elem = true → layoutOfArrayV2 elem = layoutOfTyV2 elem
  | .bool, _ | .int _ _, _ | .char, _ | .ordering, _ | .unit, _ | .never, _ => rfl
  | .enum _, _ => by unfold layoutOfTyV2; dsimp only [layoutOfArrayV2, layoutOfTy]
  | .array _ _, _ => by unfold layoutOfTyV2; rfl
  | .rawPtr _ _, h_c | .ref _ _, h_c | .slice _, h_c | .str, h_c | .vec _, h_c
  | .box _, h_c | .rangeTo _, h_c | .rangeFrom _, h_c | .range _, h_c | .option _, h_c
  | .tuple _, h_c | .struct_ _ _, h_c | .recAdt _ _, h_c | .adtEnum _ _, h_c
  | .recSelf _, h_c | .nonZero _ _, h_c | .float _, h_c | .unsupported, h_c => by cases h_c

/-- For any corresponded data type `elem`, if `layoutOfTyV2 (.array elem 0)`
succeeds, its layout has size `0` and `elem`'s exact `layoutOfTyV2` alignment.
-/
theorem layoutOfTyV2_zeroLenArray_inCorrespondedDataTyV2 (elem : MirTy)
    (lay : Trusted.MirSemantics.LayoutData)
    (h_c : inCorrespondedDataTyV2 elem = true)
    (h_arr : layoutOfTyV2 (.array elem 0) = some lay) :
    ∃ elemLay, layoutOfTyV2 elem = some elemLay ∧
      lay.size = 0 ∧ lay.alignLog2 = elemLay.alignLog2 := by
  let ⟨h_sz, elemLay, h_el, h_al⟩ := layoutOfTyV2_zeroLenArray_preserves_align elem lay h_arr
  rw [layoutOfArrayV2_eq_layoutOfTyV2_of_dataTy elem h_c] at h_el
  exact ⟨elemLay, h_el, h_sz, h_al⟩

/-- Any misaligned indirect load at zero-length array `[T; 0]` faults with
`.error .undefined`. -/
theorem loadIndirectV2_zeroLenArray_misaligned_ub
    (m : Trusted.MirSemantics.MemoryState) (elem : MirTy)
    (lay : Trusted.MirSemantics.LayoutData) (place : MemPlace)
    (a : Trusted.MirSemantics.Allocation)
    (h_lay : layoutOfTyV2 (.array elem 0) = some lay)
    (h_fa : findAllocation place.allocId m.allocations = some a)
    (h_mis : isAligned a place.offset lay.alignLog2 = false) :
    loadIndirectV2 m (.array elem 0) place = .error .undefined := by
  let ⟨h_sz0, _⟩ := layoutOfTyV2_zeroLenArray_preserves_align elem lay h_lay
  dsimp only [loadIndirectV2]; rw [h_lay]; dsimp only [readBytes]
  rw [h_fa, h_sz0]; dsimp only; rw [h_mis]; rfl

/-- Any misaligned indirect store at zero-length array `[T; 0]` with `.array []`
faults with `.error .undefined`. -/
theorem storeIndirectV2_zeroLenArray_misaligned_ub
    (m : Trusted.MirSemantics.MemoryState) (elem : MirTy)
    (lay : Trusted.MirSemantics.LayoutData) (place : MemPlace)
    (a : Trusted.MirSemantics.Allocation)
    (h_lay : layoutOfTyV2 (.array elem 0) = some lay)
    (h_el : (layoutOfTyV2 elem).isSome = true)
    (h_fa : findAllocation place.allocId m.allocations = some a)
    (h_mis : isAligned a place.offset lay.alignLog2 = false) :
    storeIndirectV2 m (.array elem 0) place (.array []) = .error .undefined := by
  have h_enc : encodeValV2 profileV2TargetEndian (.array elem 0) (.array []) = .ok [] := by
    unfold encodeValV2
    rw [show checkValV2 (.array []) (.array elem 0) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]; rw [h_el]; rfl
  dsimp only [storeIndirectV2]; rw [h_lay, h_enc]; dsimp only [writeBytes]
  rw [h_fa]; dsimp only; rw [h_mis]; rfl

/-- Concrete `[u32; 0]` and `[[u32; 2]; 0]` layout/alignment separation
witnesses: both yield `⟨0, 2⟩`, `[u32; 0]` rejects unaligned offset `1` as
`.undefined` on load/store and accepts aligned offset `4`, and `[[u32; 2]; 0]`
rejects unaligned offset `1` as `.undefined` on load. -/
theorem zeroLenArray_u32_and_nested_misaligned_witness :
    let u32Ty := MirTy.int .i32 false
    let arr0Ty := MirTy.array u32Ty 0
    let nested0Ty := MirTy.array (MirTy.array u32Ty 2) 0
    let alloc : Trusted.MirSemantics.Allocation :=
      { allocId := 1, alignLog2 := 2, mutability := .mut,
        bytes := List.replicate 8 .uninit, live := true }
    let mem : Trusted.MirSemantics.MemoryState := { nextAllocId := 2, allocations := [alloc] }
    layoutOfTyV2 arr0Ty = some ⟨0, 2⟩ ∧ layoutOfTyV2 nested0Ty = some ⟨0, 2⟩ ∧
    loadIndirectV2 mem arr0Ty ⟨1, 1⟩ = .error .undefined ∧
    storeIndirectV2 mem arr0Ty ⟨1, 1⟩ (.array []) = .error .undefined ∧
    loadIndirectV2 mem nested0Ty ⟨1, 1⟩ = .error .undefined ∧
    loadIndirectV2 mem arr0Ty ⟨1, 4⟩ = .ok (some (.array [])) ∧
    storeIndirectV2 mem arr0Ty ⟨1, 4⟩ (.array []) = .ok mem := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Universal Decode-Side Uninitialized, Invalid-Tag, and Length Checks -/

private theorem initBytes?_eq_none_of_uninit_mem :
    ∀ (bs : List AllocByte), AllocByte.uninit ∈ bs → initBytes? bs = none
  | [], h => by cases h
  | .uninit :: _, _ => rfl
  | .init _ _ :: rest, h => by
    cases h with
    | tail _ hm => dsimp only [initBytes?]; rw [initBytes?_eq_none_of_uninit_mem rest hm]

private theorem provMatch_eq_none_of_uninit_mem :
    ∀ (cur : Option Trusted.MirAst.AllocId) (bs : List AllocByte),
      AllocByte.uninit ∈ bs → provMatch cur bs = none
  | _, [], h => by cases h
  | _, .uninit :: _, _ => rfl
  | cur, .init _ p :: rest, h => by
    cases h with
    | tail _ hm => dsimp only [provMatch]; exact provMatch_eq_none_of_uninit_mem _ rest hm

private theorem readPtrProv?_eq_none_of_uninit_mem :
    ∀ (bs : List AllocByte), AllocByte.uninit ∈ bs → readPtrProv? bs = none
  | [], h => by cases h
  | .uninit :: _, _ => rfl
  | .init _ p :: rest, h => by
    cases h with
    | tail _ hm => dsimp only [readPtrProv?]; exact provMatch_eq_none_of_uninit_mem p rest hm

private theorem uninit_mem_take_or_drop (n : Nat) :
    ∀ (bs : List AllocByte),
      AllocByte.uninit ∈ bs → AllocByte.uninit ∈ bs.take n ∨ AllocByte.uninit ∈ bs.drop n := by
  induction n with
  | zero => intro bs h; exact Or.inr h
  | succ k ih =>
    intro bs h; cases bs with
    | nil => cases h
    | cons b rest =>
      cases h with
      | head _ => exact Or.inl (List.Mem.head _)
      | tail _ hr => cases ih rest hr with
        | inl ht => exact Or.inl (List.Mem.tail _ ht) | inr hd => exact Or.inr hd

/-- `.never` always decodes to `.ok none` regardless of byte list length. -/
theorem decodeValV2_never_always_none (endian : TargetEndian) (bs : List AllocByte) :
    decodeValV2 endian .never bs = .ok none := rfl

/-- Shared references and raw pointers to `core::fmt::Formatter` fail closed
to `.error .unsupported` on any byte list. -/
theorem decodeValV2_fmtFormatter_always_unsupported (endian : TargetEndian)
    (m : Trusted.MirAst.Mutability) (bs : List AllocByte) :
    decodeValV2 endian (.ref .shared .fmtFormatter) bs = .error .unsupported ∧
    decodeValV2 endian (.rawPtr m .fmtFormatter) bs = .error .unsupported := by
  cases m <;> exact ⟨rfl, rfl⟩

/-- Any 8-byte `RangeTo<usize>` slice containing `.uninit` decodes to
`.ok none` (never fabricates `..0`). -/
theorem decodeValV2_uninit_none_rangeTo (endian : TargetEndian)
    (bs : List AllocByte) (h_len : bs.length = 8) (h_u : AllocByte.uninit ∈ bs) :
    decodeValV2 endian (.rangeTo (.int .isize false)) bs = .ok none := by
  dsimp only [decodeValV2]
  rw [h_len, not_nat_beq_self 8, ite_false_eq, initBytes?_eq_none_of_uninit_mem bs h_u]

/-- Any 8-byte `RangeFrom<usize>` slice containing `.uninit` decodes to
`.ok none`. -/
theorem decodeValV2_uninit_none_rangeFrom (endian : TargetEndian)
    (bs : List AllocByte) (h_len : bs.length = 8) (h_u : AllocByte.uninit ∈ bs) :
    decodeValV2 endian (.rangeFrom (.int .isize false)) bs = .ok none := by
  dsimp only [decodeValV2]
  rw [h_len, not_nat_beq_self 8, ite_false_eq, initBytes?_eq_none_of_uninit_mem bs h_u]

private theorem decodeVal_uninit_none_scalar_lay (endian : TargetEndian) (ty : MirTy)
    (lay : Trusted.MirSemantics.LayoutData) (bs : List AllocByte)
    (h_prim : ty = .bool ∨ ty = .char ∨ ty = .ordering ∨
      (∃ w s, ty = .int w s) ∨ (∃ ety, ty = .enum ety ∧ enumAdmitted ety = true))
    (h_lay : layoutOfTy ty = some lay) (h_len : bs.length = lay.size)
    (h_nz : Nat.beq lay.size 0 = false) (h_u : AllocByte.uninit ∈ bs) :
    decodeVal endian ty bs = .ok none := by
  cases h_prim with
  | inl h =>
    subst h; dsimp only [decodeVal]; rw [h_lay]; dsimp only
    rw [h_len, not_nat_beq_self lay.size, ite_false_eq, h_nz, ite_false_eq,
      initBytes?_eq_none_of_uninit_mem bs h_u]
  | inr h => cases h with
    | inl h =>
      subst h; dsimp only [decodeVal]; rw [h_lay]; dsimp only
      rw [h_len, not_nat_beq_self lay.size, ite_false_eq, h_nz, ite_false_eq,
        initBytes?_eq_none_of_uninit_mem bs h_u]
    | inr h => cases h with
      | inl h =>
        subst h; dsimp only [decodeVal]; rw [h_lay]; dsimp only
        rw [h_len, not_nat_beq_self lay.size, ite_false_eq, h_nz, ite_false_eq,
          initBytes?_eq_none_of_uninit_mem bs h_u]
      | inr h => cases h with
        | inl h => cases h with | intro w h => cases h with | intro s h =>
          subst h; dsimp only [decodeVal]; rw [h_lay]; dsimp only
          rw [h_len, not_nat_beq_self lay.size, ite_false_eq, h_nz, ite_false_eq,
            initBytes?_eq_none_of_uninit_mem bs h_u]
        | inr h => cases h with | intro ety h => cases h with | intro h1 _ =>
          subst h1; dsimp only [decodeVal]; rw [h_lay]; dsimp only
          rw [h_len, not_nat_beq_self lay.size, ite_false_eq, h_nz, ite_false_eq,
            initBytes?_eq_none_of_uninit_mem bs h_u]

/-- Any integer byte slice of exact width containing `.uninit` decodes to
`.ok none`. -/
theorem decodeValV2_uninit_none_int (endian : TargetEndian) (w : IntWidth)
    (s : Bool) (bs : List AllocByte) (h_len : bs.length = w.byteSize)
    (h_u : AllocByte.uninit ∈ bs) :
    decodeValV2 endian (.int w s) bs = .ok none :=
  decodeVal_uninit_none_scalar_lay endian (.int w s) (intLayout w) bs
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, s, rfl⟩)))) rfl
    (h_len.trans (by cases w <;> rfl)) (by cases w <;> rfl) h_u

/-- An uninitialized `bool` byte decodes to `.ok none`. -/
theorem decodeValV2_uninit_none_bool (endian : TargetEndian)
    (bs : List AllocByte) (h_len : bs.length = 1) (h_u : AllocByte.uninit ∈ bs) :
    decodeValV2 endian .bool bs = .ok none :=
  decodeVal_uninit_none_scalar_lay endian .bool ⟨1, 0⟩ bs (Or.inl rfl) rfl h_len rfl h_u

/-- Any 4-byte `char` slice containing `.uninit` decodes to `.ok none`. -/
theorem decodeValV2_uninit_none_char (endian : TargetEndian)
    (bs : List AllocByte) (h_len : bs.length = 4) (h_u : AllocByte.uninit ∈ bs) :
    decodeValV2 endian .char bs = .ok none :=
  decodeVal_uninit_none_scalar_lay endian .char ⟨4, 2⟩ bs
    (Or.inr (Or.inl rfl)) rfl h_len rfl h_u

/-- An uninitialized `Ordering` byte decodes to `.ok none`. -/
theorem decodeValV2_uninit_none_ordering (endian : TargetEndian)
    (bs : List AllocByte) (h_len : bs.length = 1) (h_u : AllocByte.uninit ∈ bs) :
    decodeValV2 endian .ordering bs = .ok none :=
  decodeVal_uninit_none_scalar_lay endian .ordering ⟨1, 0⟩ bs
    (Or.inr (Or.inr (Or.inl rfl))) rfl h_len rfl h_u

/-- Any scalar-tagged admitted `enum` tag slice containing `.uninit` decodes to
`.ok none`. -/
theorem decodeValV2_uninit_none_enum (endian : TargetEndian) (ety : EnumTy)
    (tagW : IntWidth) (tagS : Bool) (bs : List AllocByte)
    (h_adm : enumAdmitted ety = true) (h_tr : ety.tagRepr = .scalar tagW tagS)
    (h_len : bs.length = tagW.byteSize) (h_u : AllocByte.uninit ∈ bs) :
    decodeValV2 endian (.enum ety) bs = .ok none :=
  decodeVal_uninit_none_scalar_lay endian (.enum ety) (intLayout tagW) bs
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨ety, rfl, h_adm⟩))))
    (by dsimp only [layoutOfTy]; rw [h_adm, h_tr]; rfl)
    (h_len.trans (by cases tagW <;> rfl)) (by cases tagW <;> rfl) h_u

/-- Any 8-byte thin pointer/reference slice (other than `fmtFormatter`)
containing `.uninit` decodes to `.ok none`. -/
theorem decodeValV2_uninit_none_thinPtr (endian : TargetEndian)
    (m : Trusted.MirAst.Mutability) (pt : MirTy) (bs : List AllocByte)
    (h_sized : isUnsizedTy pt = false) (h_len : bs.length = 8)
    (h_u : AllocByte.uninit ∈ bs)
    (h_notFmt : MirTy.beq pt .fmtFormatter = false := by rfl) :
    decodeValV2 endian (.rawPtr m pt) bs = .ok none ∧
    decodeValV2 endian (.ref m pt) bs = .ok none := by
  have h_pl : decodePtrLikeV2 endian pt bs = .ok none := by
    dsimp only [decodePtrLikeV2]
    rw [h_sized, h_len, not_nat_beq_self 8, ite_false_eq,
      initBytes?_eq_none_of_uninit_mem bs h_u, readPtrProv?_eq_none_of_uninit_mem bs h_u]; rfl
  cases pt with
  | str | slice _ | dynTrait _ => cases h_sized
  | fmtFormatter => cases h_notFmt
  | bool | int _ _ | char | ordering | unit | never | enum _ | array _ _ | rawPtr _ _
  | ref _ _ | vec _ | box _ | rangeTo _ | rangeFrom _ | range _ | option _
  | tuple _ | struct_ _ _ | union_ _ _ | recAdt _ _ | adtEnum _ _ | recSelf _
  | nonZero _ _ | float _ | dynMetadata _ | simd _ _ _ | fnDef _ | fnPtr _
  | unsafeCell _ | atomic _ | unsupported =>
    cases m <;> exact ⟨h_pl, h_pl⟩

/-- Any 16-byte wide slice pointer/reference, raw `str` pointer, or `&str`
with `.uninit` in either half decodes to `.ok none`. -/
theorem decodeValV2_uninit_none_wideSlicePtr (endian : TargetEndian)
    (m : Trusted.MirAst.Mutability) (elem : MirTy) (bs : List AllocByte)
    (h_len : bs.length = 16) (h_u : AllocByte.uninit ∈ bs) :
    decodeValV2 endian (.rawPtr m (.slice elem)) bs = .ok none ∧
    decodeValV2 endian (.ref m (.slice elem)) bs = .ok none ∧
    decodeValV2 endian (.ref .shared .str) bs = .ok none ∧
    decodeValV2 endian (.rawPtr m .str) bs = .ok none := by
  have h_wide : ∀ pt, isUnsizedTy pt = true → (pt = .slice elem ∨ pt = .str) →
      decodePtrLikeV2 endian pt bs = .ok none := fun pt h_un h_pt => by
    have h_split := uninit_mem_take_or_drop 8 bs h_u
    dsimp only [decodePtrLikeV2]; rw [h_un]
    have h_m : (match initBytes? (bs.take 8), readPtrProv? (bs.take 8),
          initBytes? (bs.drop 8) with
        | some pRaw, some prov, some lRaw =>
          let p : PtrVal := ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩
          Except.ok (some (Val.slicePtr p (UInt64.ofNat (decodeUInt endian lRaw))))
        | _, _, _ => (.ok none : Except FaultKind (Option Val))) = .ok none := by
      cases h_split with
      | inl ht =>
        rw [initBytes?_eq_none_of_uninit_mem _ ht, readPtrProv?_eq_none_of_uninit_mem _ ht]
      | inr hd => rw [initBytes?_eq_none_of_uninit_mem _ hd]
                  cases initBytes? (bs.take 8) <;> cases readPtrProv? (bs.take 8) <;> rfl
    cases h_pt with
    | inl hsl => subst hsl; dsimp only; rw [h_len]; exact h_m
    | inr hst => subst hst; dsimp only; rw [h_len]; exact h_m
  exact ⟨h_wide (.slice elem) rfl (Or.inl rfl),
    by cases m <;> exact h_wide (.slice elem) rfl (Or.inl rfl),
    h_wide .str rfl (Or.inr rfl),
    by cases m <;> exact h_wide .str rfl (Or.inr rfl)⟩

/-- Decoding an invalid `bool` byte (`≠ 0`, `≠ 1`) returns `.error .undefined`.
-/
theorem decodeValV2_invalid_bool_ub (endian : TargetEndian) (b : UInt8)
    (p : Option Trusted.MirAst.AllocId)
    (h_ne0 : b.toNat ≠ 0) (h_ne1 : b.toNat ≠ 1) :
    decodeValV2 endian .bool [.init b p] = .error .undefined := by
  have h_tr := truncateBits_ofNat_lt .i8 b.toNat b.toNat_lt
  have h_bv := bitVec128_ofNat_toNat_lt b.toNat_lt (by decide)
  have h_b0 : (b == 0) = false := by
    cases h : b == 0 with
    | false => rfl | true => exact False.elim (h_ne0 (congrArg UInt8.toNat (eq_of_beq h)))
  have h_b1 : (b == 1) = false := by
    cases h : b == 1 with
    | false => rfl | true => exact False.elim (h_ne1 (congrArg UInt8.toNat (eq_of_beq h)))
  dsimp only [decodeValV2, decodeVal, layoutOfTy, initBytes?]
  rw [decodeUInt_singleton endian b]
  dsimp only [evalConstLit]
  rw [List.length_singleton, not_nat_beq_self 1, ite_false_eq, h_tr, bne_self_eq_false,
    ite_false_eq, show Nat.beq 1 0 = false from rfl, ite_false_eq, h_bv,
    UInt8.ofNat_toNat, h_b0, h_b1]; rfl

private theorem decodeUInt_lt_pow256 (endian : TargetEndian) :
    ∀ (raw : List UInt8), decodeUInt endian raw < Nat.pow 256 raw.length := by
  have h_le_lt : ∀ (xs : List UInt8), natOfLeBytes xs < Nat.pow 256 xs.length := fun xs => by
    induction xs with
    | nil => decide
    | cons x rest ih =>
      dsimp only [natOfLeBytes, List.length_cons]
      change x.toNat + 256 * natOfLeBytes rest < Nat.pow 256 rest.length * 256
      rw [Nat.mul_comm (Nat.pow 256 rest.length) 256]
      have h_mul : 256 * (natOfLeBytes rest + 1) ≤ 256 * Nat.pow 256 rest.length :=
        Nat.mul_le_mul_left 256 ih
      rw [Nat.mul_add, Nat.mul_one] at h_mul
      have h_sum := Nat.add_lt_add_right x.toNat_lt (256 * natOfLeBytes rest)
      rw [Nat.add_comm 256 (256 * natOfLeBytes rest)] at h_sum
      exact Nat.lt_of_lt_of_le h_sum h_mul
  intro raw
  cases endian with
  | little => exact h_le_lt raw
  | big => dsimp only [decodeUInt]; rw [← List.length_reverse]; exact h_le_lt raw.reverse

private theorem initBytes?_map_init_any_prov (p : Option Trusted.MirAst.AllocId) :
    ∀ (raw : List UInt8), initBytes? (raw.map (fun b => AllocByte.init b p)) = some raw
  | [] => rfl
  | b :: rest => by dsimp only [List.map, initBytes?]; rw [initBytes?_map_init_any_prov p rest]

/-- Decoding 4 initialized bytes representing a non-Unicode scalar value at
`char` returns `.error .undefined`. -/
theorem decodeValV2_invalid_char_ub (endian : TargetEndian)
    (raw : List UInt8) (p : Option Trusted.MirAst.AllocId) (h_len : raw.length = 4)
    (h_bad : isUnicodeScalar (decodeUInt endian raw) = false) :
    decodeValV2 endian .char (raw.map (fun b => AllocByte.init b p)) = .error .undefined := by
  have h_lt32 : decodeUInt endian raw < Nat.pow 2 32 := by
    have h_l := decodeUInt_lt_pow256 endian raw; rw [h_len] at h_l; exact h_l
  have h_bv := bitVec128_ofNat_toNat_lt h_lt32 (by decide)
  have h_tr := truncateBits_ofNat_lt .i32 (decodeUInt endian raw) h_lt32
  dsimp only [decodeValV2, decodeVal, layoutOfTy]
  rw [List.length_map, h_len, not_nat_beq_self 4, ite_false_eq, initBytes?_map_init_any_prov p raw]
  dsimp only
  change (match evalConstLit .char (.scalar (BitVec.ofNat 128 (decodeUInt endian raw))) with
    | Except.ok v => Except.ok (some v) | Except.error k => Except.error k) = .error .undefined
  dsimp only [evalConstLit]; rw [h_tr, bne_self_eq_false, ite_false_eq, h_bv, h_bad]; rfl

/-- Decoding UTF-16 surrogate `0xD800` at `char` returns `.error .undefined`.
-/
theorem decodeValV2_invalid_char_surrogate_d800_ub
    (p : Option Trusted.MirAst.AllocId) :
    decodeValV2 .little .char
      [AllocByte.init 0x00 p, AllocByte.init 0xD8 p,
       AllocByte.init 0x00 p, AllocByte.init 0x00 p] =
      .error .undefined :=
  decodeValV2_invalid_char_ub .little [0x00, 0xD8, 0x00, 0x00] p rfl rfl

/-- Decoding an invalid `Ordering` tag byte returns `.error .undefined`. -/
theorem decodeValV2_invalid_ordering_ub (endian : TargetEndian) (b : UInt8)
    (p : Option Trusted.MirAst.AllocId) (h_bad : orderingOfTagBits b.toNat = none) :
    decodeValV2 endian .ordering [.init b p] = .error .undefined := by
  have h_bv := bitVec128_ofNat_toNat_lt b.toNat_lt (by decide)
  have h_tr := truncateBits_ofNat_lt .i8 b.toNat b.toNat_lt
  dsimp only [decodeValV2, decodeVal, layoutOfTy, initBytes?]
  rw [decodeUInt_singleton endian b]
  dsimp only [evalConstLit]; rw [h_tr, bne_self_eq_false, ite_false_eq, h_bv, h_bad]; rfl

/-- Decoding an invalid `Ordering` tag byte of `2` returns `.error .undefined`.
-/
theorem decodeValV2_invalid_ordering_two_ub (endian : TargetEndian)
    (p : Option Trusted.MirAst.AllocId) :
    decodeValV2 endian .ordering [.init 2 p] = .error .undefined :=
  decodeValV2_invalid_ordering_ub endian 2 p rfl

/-- Decoding initialized bytes for a scalar-tagged admitted `enum` whose tag
maps to no variant discriminant returns `.error .undefined`. -/
theorem decodeValV2_invalid_enum_tag_ub (endian : TargetEndian)
    (ety : EnumTy) (tagW : IntWidth) (tagS : Bool)
    (raw : List UInt8) (p : Option Trusted.MirAst.AllocId)
    (h_adm : enumAdmitted ety = true) (h_tr : ety.tagRepr = .scalar tagW tagS)
    (h_len : raw.length = tagW.byteSize)
    (h_bad : findDiscrVariant?
      (tagBitsToDiscrBits tagW tagS ety.discrWidth
        (truncateBits tagW (BitVec.ofNat 128 (decodeUInt endian raw))))
      ety.discriminants = none) :
    decodeValV2 endian (.enum ety) (raw.map (fun b => AllocByte.init b p)) =
      .error .undefined := by
  have h_lay : layoutOfTy (.enum ety) = some (intLayout tagW) := by
    dsimp only [layoutOfTy]; rw [h_adm, h_tr]; rfl
  have h_sz : (intLayout tagW).size = tagW.byteSize := by cases tagW <;> rfl
  have h_nz : Nat.beq tagW.byteSize 0 = false := by cases tagW <;> rfl
  have h_pow : Nat.pow 256 tagW.byteSize = Nat.pow 2 tagW.bitWidth := by cases tagW <;> rfl
  have h_lt_w : decodeUInt endian raw < Nat.pow 2 tagW.bitWidth := by
    have h_l := decodeUInt_lt_pow256 endian raw; rw [h_len, h_pow] at h_l; exact h_l
  have h_trunc := truncateBits_ofNat_lt tagW (decodeUInt endian raw) h_lt_w
  dsimp only [decodeValV2, decodeVal]; rw [h_lay]; dsimp only
  rw [List.length_map, h_len, h_sz, Nat.beq_refl, h_nz, initBytes?_map_init_any_prov p raw]
  dsimp only
  change (match evalConstLit (.enum ety)
      (.scalar (BitVec.ofNat 128 (decodeUInt endian raw))) with
    | Except.ok v => Except.ok (some v) | Except.error k => Except.error k) = .error .undefined
  dsimp only [evalConstLit]; rw [h_tr]; dsimp only
  rw [h_adm, h_trunc, bne_self_eq_false]; rw [h_trunc] at h_bad; rw [h_bad]; rfl

/-- Decoding byte `2` for a concrete `{0, 1}` `u8`-tagged `enum` returns
`.error .undefined`. -/
theorem decodeValV2_invalid_enum_tag_two_ub (endian : TargetEndian)
    (p : Option Trusted.MirAst.AllocId) :
    decodeValV2 endian (.enum ⟨0, .i8, false, .scalar .i8 false, [0, 1]⟩)
      [.init 2 p] = .error .undefined := by
  cases endian
  · exact decodeValV2_invalid_enum_tag_ub .little
      ⟨0, .i8, false, .scalar .i8 false, [0, 1]⟩ .i8 false [2] p
      (by decide) rfl rfl (by decide)
  · exact decodeValV2_invalid_enum_tag_ub .big
      ⟨0, .i8, false, .scalar .i8 false, [0, 1]⟩ .i8 false [2] p
      (by decide) rfl rfl (by decide)

/-- Wrong-length `decodeValV2` rejection (`.error .unsupported`) for
`RangeTo<usize>`. -/
theorem decodeValV2_wrong_len_unsupported_rangeTo (endian : TargetEndian)
    (bs : List AllocByte) (h_ne : bs.length ≠ 8) :
    decodeValV2 endian (.rangeTo (.int .isize false)) bs = .error .unsupported := by
  dsimp only [decodeValV2]; rw [not_nat_beq_of_ne h_ne]; rfl

/-- Wrong-length `decodeValV2` rejection for `RangeFrom<usize>`. -/
theorem decodeValV2_wrong_len_unsupported_rangeFrom (endian : TargetEndian)
    (bs : List AllocByte) (h_ne : bs.length ≠ 8) :
    decodeValV2 endian (.rangeFrom (.int .isize false)) bs = .error .unsupported := by
  dsimp only [decodeValV2]; rw [not_nat_beq_of_ne h_ne]; rfl

/-- Wrong-length `decodeValV2` rejection for `bool`, `char`, `ordering`,
integers, and admitted fieldless enums. -/
theorem decodeValV2_wrong_len_unsupported_scalar_enum (endian : TargetEndian)
    (ty : MirTy) (lay : Trusted.MirSemantics.LayoutData) (bs : List AllocByte)
    (h_prim : ty = .bool ∨ ty = .char ∨ ty = .ordering ∨
      (∃ w s, ty = .int w s) ∨ (∃ ety, ty = .enum ety ∧ enumAdmitted ety = true))
    (h_lay : layoutOfTy ty = some lay) (h_ne : bs.length ≠ lay.size) :
    decodeValV2 endian ty bs = .error .unsupported := by
  have h_b := not_nat_beq_of_ne h_ne
  cases h_prim with
  | inl h => subst h; dsimp only [decodeValV2, decodeVal]; rw [h_lay]; dsimp only; rw [h_b]; rfl
  | inr h => cases h with
    | inl h => subst h; dsimp only [decodeValV2, decodeVal]; rw [h_lay]; dsimp only; rw [h_b]; rfl
    | inr h => cases h with
      | inl h => subst h; dsimp only [decodeValV2, decodeVal]; rw [h_lay]; dsimp only; rw [h_b]; rfl
      | inr h => cases h with
        | inl h => cases h with | intro w h => cases h with | intro s h =>
          subst h; dsimp only [decodeValV2, decodeVal]; rw [h_lay]; dsimp only; rw [h_b]; rfl
        | inr h => cases h with | intro ety h => cases h with | intro h1 _ =>
          subst h1; dsimp only [decodeValV2, decodeVal]; rw [h_lay]; dsimp only; rw [h_b]; rfl

/-- Wrong-length `decodeValV2` rejection for sized raw/reference pointers
(`length ≠ 8`) and wide slice/raw-`str`/`&str` pointers (`length ≠ 16`). -/
theorem decodeValV2_wrong_len_unsupported_ptr (endian : TargetEndian)
    (m : Trusted.MirAst.Mutability) (pt : MirTy) (bs : List AllocByte) :
    (isUnsizedTy pt = false → bs.length ≠ 8 →
      decodeValV2 endian (.rawPtr m pt) bs = .error .unsupported ∧
      decodeValV2 endian (.ref m pt) bs = .error .unsupported) ∧
    (∀ elem, pt = .slice elem → bs.length ≠ 16 →
      decodeValV2 endian (.rawPtr m pt) bs = .error .unsupported ∧
      decodeValV2 endian (.ref m pt) bs = .error .unsupported) ∧
    (bs.length ≠ 16 → decodeValV2 endian (.ref .shared .str) bs = .error .unsupported) ∧
    (bs.length ≠ 16 → decodeValV2 endian (.rawPtr m .str) bs = .error .unsupported) := by
  refine ⟨fun h_s h_ne => ?_, fun elem h_pt h_ne => ?_, fun h_ne => ?_, fun h_ne => ?_⟩
  · have h_pl : decodePtrLikeV2 endian pt bs = .error .unsupported := by
      dsimp only [decodePtrLikeV2]; rw [h_s, not_nat_beq_of_ne h_ne]; rfl
    cases pt with
    | str | slice _ | dynTrait _ => cases h_s
    | fmtFormatter =>
      cases m with
      | shared => exact ⟨rfl, rfl⟩
      | _ => exact ⟨rfl, h_pl⟩
    | bool | int _ _ | char | ordering | unit | never | enum _ | array _ _ | rawPtr _ _
    | ref _ _ | vec _ | box _ | rangeTo _ | rangeFrom _ | range _ | option _
    | tuple _ | struct_ _ _ | union_ _ _ | recAdt _ _ | adtEnum _ _ | recSelf _
    | nonZero _ _ | float _ | dynMetadata _ | simd _ _ _ | fnDef _ | fnPtr _
    | unsafeCell _ | atomic _ | unsupported =>
      cases m <;> exact ⟨h_pl, h_pl⟩
  · subst h_pt
    have h_pl : decodePtrLikeV2 endian (.slice elem) bs = .error .unsupported := by
      dsimp only [decodePtrLikeV2]; rw [not_nat_beq_of_ne h_ne]; rfl
    cases m <;> exact ⟨h_pl, h_pl⟩
  · dsimp only [decodeValV2, decodePtrLikeV2]; rw [not_nat_beq_of_ne h_ne]; rfl
  · cases m <;> (dsimp only [decodeValV2, decodePtrLikeV2]; rw [not_nat_beq_of_ne h_ne]; rfl)

/-- Wrong-length `decodeValV2` rejection for fixed arrays `[T; N]`. -/
theorem decodeValV2_wrong_len_unsupported_array (endian : TargetEndian)
    (elem : MirTy) (len : Nat) (elemLay : Trusted.MirSemantics.LayoutData)
    (bs : List AllocByte) (h_el : layoutOfTyV2 elem = some elemLay)
    (h_ne : bs.length ≠ len * elemLay.size) :
    decodeValV2 endian (.array elem len) bs = .error .unsupported := by
  unfold decodeValV2; rw [h_el]; dsimp only; rw [not_nat_beq_of_ne h_ne]; rfl

private theorem decodeFixedChunks_ok_elim (elemSize : Nat)
    (f : List AllocByte → Except FaultKind (Option Val)) :
    ∀ (count : Nat) (bs : List AllocByte) (vs : List Val),
      bs.length = count * elemSize → decodeFixedChunks elemSize f count bs = .ok (some vs) →
      vs.length = count ∧ ∀ i, i < count →
        ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧
          f ((bs.drop (i * elemSize)).take elemSize) = .ok (some v)
  | 0, bs, vs, _, h_dec => by
    dsimp only [decodeFixedChunks] at h_dec
    cases h_emp : bs.isEmpty with
    | false => rw [h_emp] at h_dec; cases h_dec
    | true =>
      rw [h_emp] at h_dec; injection h_dec with h1; injection h1 with h_vs; subst h_vs
      exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | count + 1, bs, vs, h_len, h_dec => by
    dsimp only [decodeFixedChunks] at h_dec
    cases h_hd : f (bs.take elemSize) with
    | error _ => rw [h_hd] at h_dec; cases h_dec
    | ok optHd =>
      cases h_tl : decodeFixedChunks elemSize f count (bs.drop elemSize) with
      | error _ => rw [h_hd, h_tl] at h_dec; cases optHd <;> cases h_dec
      | ok optTl =>
        cases optHd with
        | none => rw [h_hd, h_tl] at h_dec; cases optTl <;> cases h_dec
        | some hd =>
          cases optTl with
          | none => rw [h_hd, h_tl] at h_dec; cases h_dec
          | some tl =>
            rw [h_hd, h_tl] at h_dec; injection h_dec with h1; injection h1 with h_vs; subst h_vs
            have h_dlen : (bs.drop elemSize).length = count * elemSize := by
              rw [List.length_drop, h_len, Nat.succ_mul, Nat.add_sub_cancel]
            let ⟨h_tlen, h_tget⟩ :=
              decodeFixedChunks_ok_elim elemSize f count (bs.drop elemSize) tl h_dlen h_tl
            refine ⟨congrArg Nat.succ h_tlen, fun i hi => ?_⟩
            cases i with
            | zero => rw [Nat.zero_mul, List.drop_zero]; exact ⟨hd, rfl, h_hd⟩
            | succ k =>
              let ⟨v, h_vg, h_fg⟩ := h_tget k (Nat.lt_of_succ_lt_succ hi)
              rw [List.drop_drop, Nat.add_comm elemSize (k * elemSize), ← Nat.succ_mul] at h_fg
              exact ⟨v, h_vg, h_fg⟩

/-- Universal `[T; N]` decode soundness: every element chunk `i < len` of a
valid decoded array decodes cleanly to `.ok (some v)`. -/
theorem decodeValV2_array_valid_implies_all_chunks_valid
    (endian : TargetEndian) (elem : MirTy) (len : Nat)
    (elemLay : Trusted.MirSemantics.LayoutData) (bs : List AllocByte) (vs : List Val)
    (h_el : layoutOfTyV2 elem = some elemLay)
    (h_dec : decodeValV2 endian (.array elem len) bs = .ok (some (.array vs))) :
    vs.length = len ∧ bs.length = len * elemLay.size ∧
    ∀ i, i < len → ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧
      decodeValV2 endian elem ((bs.drop (i * elemLay.size)).take elemLay.size) = .ok (some v) := by
  have h_dec' := h_dec; unfold decodeValV2 at h_dec'; rw [h_el] at h_dec'; dsimp only at h_dec'
  cases h_lb : Nat.beq bs.length (len * elemLay.size) with
  | false => rw [h_lb] at h_dec'; cases h_dec'
  | true =>
    have h_blen : bs.length = len * elemLay.size := Nat.eq_of_beq_eq_true h_lb
    rw [h_lb] at h_dec'; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h_dec'
    cases h_dc : decodeFixedChunks elemLay.size (decodeValV2 endian elem) len bs with
    | error _ => rw [h_dc] at h_dec'; cases h_dec'
    | ok optVs =>
      cases optVs with
      | none => rw [h_dc] at h_dec'; cases h_dec'
      | some vs' =>
        rw [h_dc] at h_dec'; injection h_dec' with h1; injection h1 with h2
        injection h2 with h_veq; subst h_veq
        let ⟨h_vlen, h_chunks⟩ :=
          decodeFixedChunks_ok_elim elemLay.size (decodeValV2 endian elem) len bs vs' h_blen h_dc
        exact ⟨h_vlen, h_blen, h_chunks⟩

/-- Concrete `[RangeTo<usize>; 2]` uninitialized second-element rejection
witness: 16 bytes whose second 8-byte element contains `.uninit` decode to
`.ok none`, never `.ok (some (.array _))`. -/
theorem decodeValV2_rangeTo_array_uninit_chunk_witness :
    let rtTy := MirTy.rangeTo (.int .isize false)
    let elem0 := (leBytesOfNat 8 3).map (fun b => AllocByte.init b none)
    let elem1 := List.replicate 8 AllocByte.uninit
    decodeValV2 profileV2TargetEndian (.array rtTy 2) (elem0 ++ elem1) = .ok none := rfl

end ExtendedCodecs

end Anneal.MirCorrespondence
