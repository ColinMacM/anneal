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
import Anneal.MirCorrespondence.Codec
import Anneal.MirCorrespondence.SimHelpers
import Anneal.MirCorrespondence.ScalarEquiv
import Anneal.MirCorrespondence.EnumEquiv
import Anneal.MirCorrespondence.ValidateLocal
import Anneal.MirCorrespondence.RvalueStep.Frame
import Anneal.MirCorrespondence.RvalueStep.PrimRead
import Anneal.MirCorrespondence.RvalueStep.ScalarOps

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open RvalueStepInternal

/-!
# `Discriminant` Helpers
(`Anneal.MirCorrespondence.RvalueStep.Discriminant`)

Discriminant layout, read, and write hook lemmas for enum-like types.
-/

/-! ## Section 5: `Discriminant` Helpers -/

namespace RvalueStepInternal
theorem discrHooks_discriminantLayout (rp : RefProg) (c : Choice)
    (ty : MirTy) (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types ty) = some ty) :
    (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)).discriminantLayout
        c (tyIdFor rp.types ty) st =
      match refAsEnumTy? ty with
      | some ety =>
        if refEnumAdmitted ety then
          .ok (refLocalLayoutForTy rp.types (.int ety.discrWidth ety.discrSigned)) st
        else
          .error (.unsupported "unadmitted enum in discriminantLayout") st
      | none => .error (.unsupported "discriminant on non-enum type") st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.discriminantHooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refDiscriminantLeaves]
  rw [h_res]
  rfl

theorem discrHooks_discriminantLayout_enumLike (rp : RefProg)
    (c : Choice) {ty : MirTy} {ety : EnumTy}
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_el : EnumLike rp.types ty ety)
    (h_adm : enumAdmitted ety = true) :
    (Miri.Interpreter.ExecutionMachine.discriminantHooks
        (refExecCfg rp)).discriminantLayout c (tyIdFor rp.types ty) st =
      .ok (refLocalLayoutForTy rp.types
        (.int ety.discrWidth ety.discrSigned)) st := by
  have h_ref_adm : refEnumAdmitted ety = true := by
    rw [refEnumAdmitted_eq]; exact h_adm
  rw [discrHooks_discriminantLayout rp c ty st h_el.2, h_el.1]
  dsimp only; rw [h_ref_adm]; rfl
end RvalueStepInternal

private theorem discrHooks_projectRead_imm_enumLike (rp : RefProg) (c : Choice)
    {ty : MirTy} {ety : EnumTy} (tagW : IntWidth) (tagS : Bool)
    (imm : Miri.Interpreter.Immediate Miri.Memory.Provenance)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_el : EnumLike rp.types ty ety)
    (h_tr : ety.tagRepr = .scalar tagW tagS) :
    (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)).projectRead
        c ⟨.immediate imm, refLocalLayoutForTy rp.types ty⟩ 0 st =
      .ok ⟨.immediate imm, refLocalLayoutForTy rp.types (.int tagW tagS)⟩ st := by
  have h_proj_field :
      Miri.Interpreter.projectField (refProjectionCx rp.types)
          ⟨.immediate imm, refLocalLayoutForTy rp.types ty⟩ 0 =
        .ok ⟨.immediate imm, refLocalLayoutForTy rp.types (.int tagW tagS)⟩ := by
    dsimp only [Miri.Interpreter.projectField, refProjectionCx]
    rw [enumLike_projectField0 h_el h_tr, enumLike_layout h_el,
      refEnumLayoutData_scalar ety tagW tagS h_tr]
    cases tagW <;> cases tagS <;> cases imm <;> rfl
  dsimp only [Miri.Interpreter.ExecutionMachine.discriminantHooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    Miri.Interpreter.ExecutionMachine.operandHooks,
    Miri.Interpreter.OperandMachine.field, bind, Bind.bind]
  change (EStateM.bind (EStateM.pure (refProjectionCx rp.types)) _ st) = _
  rw [eStateM_bind_pure, h_proj_field]
  rfl

private theorem discrHooks_variantForDiscriminant_enumLike (rp : RefProg)
    (c : Choice) {ty : MirTy} {ety : EnumTy} (bits : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_el : EnumLike rp.types ty ety) :
    (Miri.Interpreter.ExecutionMachine.discriminantHooks
        (refExecCfg rp)).variantForDiscriminant c (tyIdFor rp.types ty)
          bits st =
      .ok (refFindDiscrVariant? bits ety.discriminants) st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.discriminantHooks,
    refExecCfg, Miri.Interpreter.ExecutionMachine.withValidation,
    refExecutionConfig, refDiscriminantLeaves]
  rw [h_el.2]
  dsimp only [Option.bind]
  rw [h_el.1]

private theorem discrHooks_discriminantValue_enumLike (rp : RefProg)
    (c : Choice) {ty : MirTy} {ety : EnumTy} (variant disc : Nat)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_el : EnumLike rp.types ty ety)
    (h_get_d : MirSemantics.getElem? ety.discriminants variant = some disc) :
    (Miri.Interpreter.ExecutionMachine.discriminantHooks
        (refExecCfg rp)).discriminantValue c (tyIdFor rp.types ty)
          variant st =
      .ok (some (tyIdFor rp.types (.int ety.discrWidth ety.discrSigned),
        BitVec.ofNat 128 disc)) st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.discriminantHooks,
    refExecCfg, Miri.Interpreter.ExecutionMachine.withValidation,
    refExecutionConfig, refDiscriminantLeaves]
  rw [h_el.2]
  dsimp only [Option.bind]
  rw [h_el.1]
  dsimp only
  rw [h_get_d]

namespace RvalueStepInternal
/-- `Discriminant.readDiscriminant` on an initialized scalar-tag immediate of an
`EnumLike` local type (`.enum ety` or `core::cmp::Ordering`). -/
theorem discrHooks_readDiscriminant_scalar_ok (rp : RefProg)
    (c : Choice) (ty : MirTy) (ety : EnumTy) (tagW : IntWidth) (tagS : Bool)
    (variant disc : Nat)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_el : EnumLike rp.types ty ety)
    (h_tr : ety.tagRepr = .scalar tagW tagS)
    (h_adm : enumAdmitted ety = true)
    (h_get_d : MirSemantics.getElem? ety.discriminants variant = some disc)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    Miri.Interpreter.Discriminant.readDiscriminant
        (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
        ⟨.immediate (.scalar (.fromScalarInt
            (miriScalar tagW (BitVec.ofNat 128 disc)))),
          refLocalLayoutForTy rp.types ty⟩ st =
      .ok variant st := by
  let dh := Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)
  have h_lay : refLayoutDataForTy ty = refEnumLayoutData ety :=
    enumLike_layoutData h_el.1
  have h_dl := discrHooks_discriminantLayout_enumLike rp c st h_el h_adm
  have h_tl : dh.tagLayout c (.Union (value := .Int (toMiriInteger tagW) tagS)) st =
      .ok (refLocalLayoutForTy rp.types (.int (intWidthOfMiriInteger (toMiriInteger tagW)) tagS)) st := rfl
  have h_pr' := discrHooks_projectRead_imm_enumLike rp c tagW tagS
    (.scalar (.fromScalarInt (miriScalar tagW (BitVec.ofNat 128 disc)))) st h_el h_tr
  have h_ri : dh.readImmediate c
      ⟨.immediate (.scalar (.fromScalarInt (miriScalar tagW (BitVec.ofNat 128 disc)))),
        refLocalLayoutForTy rp.types (.int tagW tagS)⟩ st =
      .ok ⟨.scalar (.fromScalarInt (miriScalar tagW (BitVec.ofNat 128 disc))),
        refLocalLayoutForTy rp.types (.int tagW tagS)⟩ st :=
    readImmediate_imm_int_ok tagW tagS (BitVec.ofNat 128 disc) rp.types st h_pmd
  have h_vars : (refLocalLayoutForTy rp.types ty).layout.variants =
      .Multiple (.Union (value := .Int (toMiriInteger tagW) tagS)) .Direct 0
        (ety.discriminants.map (fun _ => refInhabitedVariantLayout)).toArray := by
    dsimp only [refLocalLayoutForTy]
    rw [h_lay]
    dsimp only [refEnumLayoutData]
    rw [h_tr]
  have h_t_sz : (refLocalLayoutForTy rp.types
      (.int (intWidthOfMiriInteger (toMiriInteger tagW)) tagS)).layout.size = toMiriSize tagW := by
    cases tagW <;> cases tagS <;> rfl
  have h_v_sz : (refLocalLayoutForTy rp.types (.int tagW tagS)).layout.size = toMiriSize tagW := by
    cases tagW <;> cases tagS <;> rfl
  have h_t_sgn : (refLocalLayoutForTy rp.types
      (.int (intWidthOfMiriInteger (toMiriInteger tagW)) tagS)).layout.backendRepr.isSigned = .ok tagS := by
    cases tagW <;> cases tagS <;> rfl
  have h_v_sgn : (refLocalLayoutForTy rp.types (.int tagW tagS)).layout.backendRepr.isSigned = .ok tagS := by
    cases tagW <;> cases tagS <;> rfl
  have h_dl_sz : (refLocalLayoutForTy rp.types
      (.int ety.discrWidth ety.discrSigned)).layout.size = toMiriSize ety.discrWidth := by
    cases ety.discrWidth <;> cases ety.discrSigned <;> rfl
  have h_vr : (Miri.ABI.Scalar.Union (value := .Int (toMiriInteger tagW) tagS)).validRange
      dh.runtimeTarget = .ok (refFullWrappingRangeSize (toMiriSize tagW)) := by
    cases tagW <;> cases tagS <;> rfl
  let ⟨_, _, h_tag_all⟩ := enumAdmitted_parts h_adm
  rw [h_tr] at h_tag_all
  have h_tag_ok : tagBitsToDiscrBits tagW tagS ety.discrWidth
      (truncateBits tagW (BitVec.ofNat 128 disc)) = BitVec.ofNat 128 disc :=
    eq_of_beq (list_all_mirGetElem?
      (p := fun d =>
        tagBitsToDiscrBits tagW tagS ety.discrWidth
          (truncateBits tagW (BitVec.ofNat 128 d)) == BitVec.ofNat 128 d)
      h_tag_all h_get_d)
  have h_vf' : dh.variantForDiscriminant c (tyIdFor rp.types ty)
      (BitVec.ofNat 128 disc) st = .ok (some variant) st := by
    have h := discrHooks_variantForDiscriminant_enumLike rp c (BitVec.ofNat 128 disc) st h_el
    rw [refFindDiscrVariant?_eq, findDiscrVariant?_of_enumAdmitted h_adm h_get_d] at h
    exact h
  dsimp only [Miri.Interpreter.Discriminant.readDiscriminant,
    Miri.Interpreter.Discriminant.readTag, bind, Bind.bind]
  change (EStateM.bind (dh.discriminantLayout c (tyIdFor rp.types ty)) _ st) = _
  rw [eStateM_bind_ok h_dl]
  rw [h_vars]
  change (EStateM.bind (dh.tagLayout c (.Union (value := .Int (toMiriInteger tagW) tagS))) _ st) = _
  rw [eStateM_bind_ok h_tl]
  change (EStateM.bind (dh.projectRead c _ 0) _ st) = _
  rw [eStateM_bind_ok h_pr']
  change (EStateM.bind (dh.readImmediate c _) _ st) = _
  rw [eStateM_bind_ok h_ri]
  rw [h_t_sz, h_v_sz, bne_self_eq_false]
  dsimp only [ite_false_eq]
  change (EStateM.bind
      (match (refLocalLayoutForTy rp.types (.int (intWidthOfMiriInteger (toMiriInteger tagW)) tagS)).layout.backendRepr.isSigned with
       | .ok v => EStateM.pure v | .error _ => EStateM.throw (StepError.invalidProgram "discriminant requires scalar backend representation")) _ st) = _
  rw [h_t_sgn, eStateM_bind_pure]
  change (EStateM.bind
      (match (refLocalLayoutForTy rp.types (.int tagW tagS)).layout.backendRepr.isSigned with
       | .ok v => EStateM.pure v | .error _ => EStateM.throw (StepError.invalidProgram "discriminant requires scalar backend representation")) _ st) = _
  rw [h_v_sgn, eStateM_bind_pure]
  rw [bne_self_eq_false]
  dsimp only [ite_false_eq]
  have h_tb : (miriScalar tagW (BitVec.ofNat 128 disc)).toBits (toMiriSize tagW) =
      .ok (truncateBits tagW (BitVec.ofNat 128 disc)) :=
    scalarInt_toBits_miriScalar tagW (BitVec.ofNat 128 disc)
  change (EStateM.bind (EStateM.pure (Miri.Memory.Scalar.fromScalarInt (Prov := Miri.Memory.Provenance) (miriScalar tagW (BitVec.ofNat 128 disc)))) _ st) = _
  rw [eStateM_bind_pure]
  change (EStateM.bind (EStateM.pure (Miri.Memory.ScalarIntCastResult.integer (miriScalar tagW (BitVec.ofNat 128 disc)))) _ st) = _
  rw [eStateM_bind_pure]
  dsimp only
  rw [h_tb]
  dsimp only [Except.mapError]
  change (EStateM.bind (EStateM.pure (truncateBits tagW (BitVec.ofNat 128 disc))) _ st) = _
  rw [eStateM_bind_pure]
  change (EStateM.bind
      (match (Miri.ABI.Scalar.Union (value := .Int (toMiriInteger tagW) tagS)).validRange dh.runtimeTarget with
       | .ok v => EStateM.pure v | .error _ => _) _ st) = _
  rw [h_vr, eStateM_bind_pure,
    wrappingRange_full_contains_truncateBits tagW (BitVec.ofNat 128 disc),
    ite_not_true_eq]
  have h_uninh_v :
      (refLocalLayoutForTy rp.types ty).layout.isVariantUninhabited variant = false := by
    dsimp only [refLocalLayoutForTy]
    rw [h_lay]
    exact refEnum_isVariantUninhabited_false ety tagW tagS variant h_tr
      (mirGetElem?_lt_of_some h_get_d)
  cases tagS with
  | false =>
    dsimp only [ite_false_eq, pure, Pure.pure]
    rw [eStateM_bind_pure, h_dl_sz, size_truncate_eq]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure]
    have h_tag_f : truncateBits ety.discrWidth (truncateBits tagW (BitVec.ofNat 128 disc)) =
        BitVec.ofNat 128 disc := by
      have h_eq : tagBitsToDiscrBits tagW false ety.discrWidth
          (truncateBits tagW (BitVec.ofNat 128 disc)) =
          truncateBits ety.discrWidth (truncateBits tagW (BitVec.ofNat 128 disc)) := by
        dsimp only [tagBitsToDiscrBits]
        rw [ite_false_eq, truncateBits_idem]
      rw [← h_eq]; exact h_tag_ok
    rw [h_tag_f]
    change (EStateM.bind (dh.variantForDiscriminant c (tyIdFor rp.types ty)
      (BitVec.ofNat 128 disc)) _ st) = _
    rw [eStateM_bind_ok h_vf']
    dsimp only
    rw [eStateM_bind_pure, h_uninh_v]
    rfl
  | true =>
    dsimp only [ite_true_eq, pure, Pure.pure]
    rw [size_signExtend_eq]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure, eStateM_bind_pure, h_dl_sz, size_truncate_eq, bitVec_ofInt_eq]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure]
    have h_tag_t : truncateBits ety.discrWidth
        (bvOfInt 128 (signExtendBits tagW (truncateBits tagW (BitVec.ofNat 128 disc)))) =
        BitVec.ofNat 128 disc := h_tag_ok
    rw [h_tag_t]
    change (EStateM.bind (dh.variantForDiscriminant c (tyIdFor rp.types ty)
      (BitVec.ofNat 128 disc)) _ st) = _
    rw [eStateM_bind_ok h_vf']
    dsimp only
    rw [eStateM_bind_pure, h_uninh_v]
    rfl

/-- `Discriminant.readDiscriminant` on an uninitialized immediate of an
`EnumLike` scalar-tagged local type fails with `.undefinedBehavior`. -/
theorem discrHooks_readDiscriminant_scalar_uninit_ub (rp : RefProg)
    (c : Choice) (ty : MirTy) (ety : EnumTy) (tagW : IntWidth) (tagS : Bool)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_el : EnumLike rp.types ty ety)
    (h_tr : ety.tagRepr = .scalar tagW tagS)
    (h_adm : enumAdmitted ety = true)
    (h_pmd : st.machine.pendingMoveDeinit = false) :
    ∃ msg,
      Miri.Interpreter.Discriminant.readDiscriminant
          (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
          ⟨.immediate .uninit, refLocalLayoutForTy rp.types ty⟩ st =
        .error (.undefinedBehavior msg) st := by
  let dh := Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)
  have h_dl := discrHooks_discriminantLayout_enumLike rp c st h_el h_adm
  have h_pr := discrHooks_projectRead_imm_enumLike rp c tagW tagS .uninit st h_el h_tr
  have h_tl : dh.tagLayout c (.Union (value := .Int (toMiriInteger tagW) tagS)) st =
      .ok (refLocalLayoutForTy rp.types (.int (intWidthOfMiriInteger (toMiriInteger tagW)) tagS)) st := rfl
  let ⟨msg, h_ri⟩ := readImmediate_imm_int_uninit tagW tagS rp.types st h_pmd
  have h_ri' : dh.readImmediate c
      ⟨.immediate .uninit, refLocalLayoutForTy rp.types (.int tagW tagS)⟩ st =
      .error (.undefinedBehavior msg) st := h_ri
  have h_vars : (refLocalLayoutForTy rp.types ty).layout.variants =
      .Multiple (.Union (value := .Int (toMiriInteger tagW) tagS)) .Direct 0
        (ety.discriminants.map (fun _ => refInhabitedVariantLayout)).toArray := by
    rw [enumLike_layout h_el]
    dsimp only [refEnumLayoutData]
    rw [h_tr]
  refine ⟨msg, ?_⟩
  dsimp only [Miri.Interpreter.Discriminant.readDiscriminant,
    Miri.Interpreter.Discriminant.readTag, bind, Bind.bind]
  change (EStateM.bind (dh.discriminantLayout c (tyIdFor rp.types ty)) _ st) = _
  rw [eStateM_bind_ok h_dl]
  rw [h_vars]
  change (EStateM.bind (dh.tagLayout c (.Union (value := .Int (toMiriInteger tagW) tagS))) _ st) = _
  rw [eStateM_bind_ok h_tl]
  change (EStateM.bind (dh.projectRead c _ 0) _ st) = _
  rw [eStateM_bind_ok h_pr]
  change (EStateM.bind (dh.readImmediate c _) _ st) = _
  rw [eStateM_bind_err h_ri']

/-- `Discriminant.discriminantForVariant` for an `EnumLike` local type whose
admitted descriptor `ety` maps `variant` to `disc`. -/
theorem discrHooks_discriminantForVariant_ok (rp : RefProg)
    (c : Choice) (ty : MirTy) (ety : EnumTy) (variant disc : Nat)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_el : EnumLike rp.types ty ety)
    (h_adm : enumAdmitted ety = true)
    (h_get_d : MirSemantics.getElem? ety.discriminants variant = some disc) :
    Miri.Interpreter.Discriminant.discriminantForVariant
        (Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)) c
        (tyIdFor rp.types ty) variant st =
      .ok ⟨.scalar (.fromScalarInt (miriScalar ety.discrWidth (BitVec.ofNat 128 disc))),
        refLocalLayoutForTy rp.types (.int ety.discrWidth ety.discrSigned)⟩ st := by
  let dh := Miri.Interpreter.ExecutionMachine.discriminantHooks (refExecCfg rp)
  have h_dl := discrHooks_discriminantLayout_enumLike rp c st h_el h_adm
  have h_dv := discrHooks_discriminantValue_enumLike rp c variant disc st h_el h_get_d
  let ⟨h_all, _, _⟩ := enumAdmitted_parts h_adm
  have hd_blt : Nat.blt disc (Nat.pow 2 ety.discrWidth.bitWidth) = true :=
    list_all_mirGetElem? (p := fun d => Nat.blt d (Nat.pow 2 ety.discrWidth.bitWidth))
      h_all h_get_d
  have hd_mod : disc < Nat.pow 2 ety.discrWidth.bitWidth :=
    Nat.blt_eq.mp hd_blt
  have hd_u128 : disc < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hd_mod (intWidth_pow_le_128 ety.discrWidth)
  have h_trunc_eq :
      truncateBits ety.discrWidth (BitVec.ofNat 128 disc) = BitVec.ofNat 128 disc := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_truncateBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_u128]
    exact Nat.mod_eq_of_lt hd_mod
  have h_from_uint :
      Miri.Memory.Scalar.fromUInt (Prov := Miri.Memory.Provenance)
        (BitVec.ofNat 128 disc) (toMiriSize ety.discrWidth) =
        .ok (.fromScalarInt (miriScalar ety.discrWidth (BitVec.ofNat 128 disc))) := by
    dsimp only [Miri.Memory.Scalar.fromUInt]
    rw [tryFromUInt_eq_truncateFromUInt,
      truncateFromUInt_eq_miriScalar ety.discrWidth (BitVec.ofNat 128 disc),
      h_trunc_eq, bne_self_eq_false]
    rfl
  have h_dl_sz : (refLocalLayoutForTy rp.types
      (.int ety.discrWidth ety.discrSigned)).layout.size = toMiriSize ety.discrWidth := by
    cases ety.discrWidth <;> cases ety.discrSigned <;> rfl
  dsimp only [Miri.Interpreter.Discriminant.discriminantForVariant, bind, Bind.bind, pure, Pure.pure]
  change (EStateM.bind (dh.discriminantLayout c (tyIdFor rp.types ty)) _ st) = _
  rw [eStateM_bind_ok h_dl]
  change (EStateM.bind (dh.discriminantValue c (tyIdFor rp.types ty) variant) _ st) = _
  rw [eStateM_bind_ok h_dv]
  have h_ne_ty :
      (tyIdFor rp.types (.int ety.discrWidth ety.discrSigned) !=
        (refLocalLayoutForTy rp.types (.int ety.discrWidth ety.discrSigned)).ty) = false :=
    bne_self_eq_false _
  simp only [h_ne_ty, Bool.false_eq_true, ite_false]
  rw [eStateM_bind_pure, h_dl_sz, h_from_uint]
  rfl
end RvalueStepInternal

end Anneal.MirCorrespondence
