// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_abi::{Endian, FieldsShape, HasDataLayout, Size};
use rustc_middle::mir;
use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_middle::ty::adjustment::PointerCoercion;

use crate::ctfe;
use crate::ir::{self, ConstLit, IntTy, IntWidth};
pub(super) use crate::mir_shared::{
    bin_op, cast_kind, decode_rodata_ref_lit, decode_scalar_bits, read_rodata_bytes_from_alloc,
    un_op,
};

use super::{FnPtrCollector, Result};
use super::atomic::mentions_core_atomic;
use super::calls::{
    CoreRange, check_non_null_rvalue, core_def_path, core_or_alloc_def_path, core_range,
    is_core_option, is_global_allocator, is_nonnull_ptr_ty, is_unique_ptr_ty,
    resolve_reifiable_fn_callee, verify_ptr_copy_elem_layout,
};
use super::places::place;
use super::types::{
    adt_enum_aggregate, current_aliasing_mode, int_ty, is_core_phantom_data_adt, ty,
};
use crate::mir_shared::{is_core_manually_drop_adt, is_core_maybe_uninit_adt};

// RUSTC-WORKAROUND(#4369): `Const::eval` ICEs on non-value `Const::Ty`.
/// Evaluate an operand or `required_consts` constant under `typing_env`.
///
/// Upstream `Const::eval` resolves `Const::Unevaluated` via
/// `const_eval_resolve`, lowers `ConstKind::Value(cv)` via
/// `valtree_to_const_val`, triggers `bug!("Normalization of
/// \`ty::ConstKind::Expr\` is unimplemented")` on `ConstKind::Expr`, and calls
/// `delayed_bug("Unevaluated \`ty::Const\` in MIR body")` on any other
/// `Const::Ty`; guard `Const::Ty` before calling `eval`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L268-L341
pub(super) fn eval_mir_const<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    constant: mir::Const<'tcx>,
    span: rustc_span::Span,
) -> Result<mir::ConstValue> {
    ctfe::eval_mir_const_audited(tcx, typing_env, constant, span)
}

/// Evaluate every `required_consts` entry on a body under `typing_env` so
/// dead-branch or generic post-monomorphization constant errors fail closed.
///
/// Upstream `Body::required_consts` documents: "We hold in this field all the
/// constants we are not able to evaluate yet. `None` indicates that the list
/// has not been computed yet. This is soundness-critical, we make a guarantee
/// that all consts syntactically mentioned in a function have successfully
/// evaluated if the function ever gets executed at runtime."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L266-L271
pub(super) fn eval_required_consts<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
) -> Result<()> {
    let Some(required_consts) = body.required_consts.as_deref() else {
        return Err("required constants are unavailable in the scalar model".into());
    };
    for const_op in required_consts {
        eval_mir_const(tcx, typing_env, const_op.const_, const_op.span)?;
    }
    Ok(())
}

/// Copy and move are distinct constructors. The source says a move "may
/// additionally overwrite the place with `uninit` bytes"; the model owns that
/// operational choice rather than having the adapter erase the distinction.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1303-L1330
pub(super) fn operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    op: &mir::Operand<'tcx>,
) -> Result<ir::Operand> {
    operand_with_fn_ptrs(tcx, typing_env, op, None)
}

pub(super) fn operand_with_fn_ptrs<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    op: &mir::Operand<'tcx>,
    fn_ptrs: Option<&mut FnPtrCollector<'_, 'tcx>>,
) -> Result<ir::Operand> {
    match op {
        mir::Operand::Copy(p) => {
            let p = place(tcx, p)?;
            if p.projection.is_empty() {
                Ok(ir::Operand::Copy { local: p.local })
            } else {
                Ok(ir::Operand::CopyPlace { place: p })
            }
        }
        mir::Operand::Move(p) => {
            let p = place(tcx, p)?;
            if p.projection.is_empty() {
                Ok(ir::Operand::Move { local: p.local })
            } else {
                Ok(ir::Operand::MovePlace { place: p })
            }
        }
        mir::Operand::Constant(constant) => {
            let raw_ty = constant.const_.ty();
            let t = ty(tcx, raw_ty)?;
            let const_val = eval_mir_const(tcx, typing_env, constant.const_, constant.span)?;
            let width = match &t {
                ir::Ty::Bool | ir::Ty::Ordering => 8,
                ir::Ty::Char => 32,
                ir::Ty::Unit => {
                    // `ZeroSized` is documented as "Only for ZSTs." The
                    // source type must independently be the empty tuple;
                    // other zero-sized types do not acquire unit semantics.
                    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L38-L39
                    if matches!(const_val, mir::ConstValue::ZeroSized) {
                        return Ok(ir::Operand::Constant { ty: t, lit: ConstLit::ZeroSized });
                    }
                    return Err("unit constant lacks the compiler ZeroSized representation".into());
                }
                ir::Ty::FnDef { .. } => {
                    if matches!(const_val, mir::ConstValue::ZeroSized) {
                        return Ok(ir::Operand::Constant {
                            ty: t,
                            lit: ConstLit::ZeroSized,
                        });
                    }
                    return Err(
                        "fn item constant lacks the compiler ZeroSized representation".into(),
                    );
                }
                ir::Ty::Never => {
                    return Err("the never type has no scalar constants".into());
                }
                ir::Ty::Array { .. } => {
                    let lit = decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                // As for `()`, a zero-sized struct constant must be the
                // compiler's `ZeroSized` value ("Only for ZSTs."); every other
                // struct constant becomes its provenance-free byte image.
                // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L38-L39
                ir::Ty::Struct(sty) => {
                    let lit = if sty.layout().size() == 0 {
                        if !matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Err("zero-sized struct constant lacks the compiler ZeroSized \
                                 representation"
                                .into());
                        }
                        ConstLit::ZeroSized
                    } else {
                        decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?
                    };
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::Union(uty) => {
                    let lit = if uty.layout().size() == 0 {
                        if !matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Err("zero-sized union constant lacks the compiler ZeroSized \
                                 representation"
                                .into());
                        }
                        ConstLit::ZeroSized
                    } else {
                        decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?
                    };
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::AdtEnum(aty) => {
                    let lit = if aty.layout().size() == 0 {
                        if !matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Err("zero-sized payload enum constant lacks the compiler \
                                 ZeroSized representation"
                                .into());
                        }
                        ConstLit::ZeroSized
                    } else {
                        decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?
                    };
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::RecAdt { defn, .. } if matches!(&**defn, ir::Ty::AdtEnum(_)) => {
                    let lit = decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::Simd { .. } => {
                    let lit = decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::Ref { mutability, .. } | ir::Ty::RawPtr { mutability, .. } => {
                    if *mutability != ir::Mutability::Shared {
                        return Err(format!(
                            "mutable constant references/pointers of type {t:?} are unsupported"
                        ));
                    }
                    let lit = decode_rodata_ref_lit(tcx, const_val, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::OverflowPair(_)
                | ir::Ty::Tuple { .. }
                | ir::Ty::Slice { .. }
                | ir::Ty::Str
                | ir::Ty::FmtFormatter
                | ir::Ty::Vec { .. }
                | ir::Ty::Box { .. }
                | ir::Ty::RangeTo { .. }
                | ir::Ty::RangeFrom { .. }
                | ir::Ty::Range { .. }
                | ir::Ty::Option { .. }
                | ir::Ty::RecAdt { .. }
                | ir::Ty::RecSelf { .. }
                | ir::Ty::DynTrait { .. }
                | ir::Ty::DynMetadata { .. }
                | ir::Ty::UnsafeCell { .. }
                | ir::Ty::Atomic { .. } => {
                    return Err(format!(
                        "constants of compound/pointer type {t:?} are unsupported"
                    ));
                }
                ir::Ty::Int(ity) | ir::Ty::NonZero(ity) => ity.width.bits(),
                ir::Ty::Float { width } => width.bits_width().bits(),
                ir::Ty::FnPtr { .. } => {
                    if let mir::ConstValue::Scalar(Scalar::Ptr(ptr, _)) = const_val {
                        let (prov, offset) = ptr.prov_and_relative_offset();
                        if offset != Size::ZERO {
                            return Err(format!(
                                "non-zero offset fn pointer constant ({:?}) is unsupported",
                                offset
                            ));
                        }
                        match tcx.global_alloc(prov.alloc_id()) {
                            GlobalAlloc::Function { instance } => {
                                if !matches!(instance.def, ty::InstanceKind::Item(_)) {
                                    return Err(format!(
                                        "fn pointer constant pointing to shim `{instance:?}` is unsupported"
                                    ));
                                }
                                let Some(collector) = fn_ptrs else {
                                    return Err(
                                        "reified fn pointer constant requires callee resolution context"
                                            .into(),
                                    );
                                };
                                let (callee_ref, _callee_abi) = resolve_reifiable_fn_callee(
                                    tcx,
                                    typing_env,
                                    instance.def_id(),
                                    instance.args,
                                    collector.instances,
                                )?;
                                let slot = collector.push_callee(callee_ref);
                                let lit = ConstLit::FnPtr { callee: slot };
                                ir::validate_constant(&t, &lit)?;
                                return Ok(ir::Operand::Constant { ty: t, lit });
                            }
                            other => {
                                return Err(format!(
                                    "fn pointer constant with non-function provenance ({other:?}) is unsupported"
                                ));
                            }
                        }
                    }
                    ir::IntWidth::Isize.bits()
                }
                ir::Ty::Enum(ety) => match ety.tag_repr() {
                    ir::EnumTagRepr::ZeroSized => {
                        if matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Ok(ir::Operand::Constant { ty: t, lit: ConstLit::ZeroSized });
                        }
                        return Err(
                            "zero-sized enum constant lacks the compiler ZeroSized representation"
                                .into(),
                        );
                    }
                    ir::EnumTagRepr::Scalar(tag) => tag.width.bits(),
                },
            };
            let bits = decode_scalar_bits(tcx, typing_env, const_val, raw_ty, width)?;
            let lit = ConstLit::Scalar { bits };
            ir::validate_constant(&t, &lit)?;
            Ok(ir::Operand::Constant { ty: t, lit })
        }
        // `RuntimeChecks` evaluates to the crate's session check flag
        // (`UbChecks => sess.ub_checks()`,
        // `ContractChecks => sess.contract_checks()`,
        // `OverflowChecks => sess.overflow_checks()`), matching codegen's
        // `Scalar::from_bool(checks.value(bx.tcx().sess))`.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1579-L1599
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/operand.rs#L1057-L1065
        mir::Operand::RuntimeChecks(checks) => {
            let lit = ConstLit::Scalar {
                bits: u128::from(checks.value(tcx.sess)),
            };
            ir::validate_constant(&ir::Ty::Bool, &lit)?;
            Ok(ir::Operand::Constant {
                ty: ir::Ty::Bool,
                lit,
            })
        }
    }
}

/// Decode a by-value array or non-zero-sized struct constant into its byte
/// image, cross-checking the model layout size against `rustc`'s layout and
/// refusing provenance (see [`read_rodata_bytes_from_alloc`]).
pub(super) fn decode_rodata_bytes_lit<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    value: mir::ConstValue,
    raw_ty: ty::Ty<'tcx>,
    ty_ir: &ir::Ty,
) -> Result<ConstLit> {
    let Some((expected_size, _)) = ty_ir.v2_layout() else {
        return Err(format!("constant type {ty_ir:?} lacks layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for constant {raw_ty:?}: {err}"))?;
    if layout.is_unsized() || layout.size.bytes() as usize != expected_size {
        return Err("constant size disagrees with its layout".into());
    }
    match value {
        mir::ConstValue::ZeroSized if expected_size == 0 => {
            Ok(ConstLit::RodataBytes { bytes: Vec::new() })
        }
        mir::ConstValue::Scalar(mir::interpret::Scalar::Int(si)) => {
            if tcx.data_layout().endian != Endian::Little {
                return Err("non-little-endian array constants are unsupported".into());
            }
            if si.size().bytes() as usize != expected_size {
                return Err("scalar constant width disagrees with its type".into());
            }
            let le = si.to_bits_unchecked().to_le_bytes();
            let bytes =
                le[..expected_size].iter().map(|&byte| ir::RodataByte::Init { byte }).collect();
            Ok(ConstLit::RodataBytes { bytes })
        }
        mir::ConstValue::Indirect { alloc_id, offset } => {
            let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id) else {
                return Err(
                    "non-memory global allocations are unsupported in by-value constants".into()
                );
            };
            let (bytes, _) =
                read_rodata_bytes_from_alloc(&tcx, const_alloc.inner(), offset, expected_size)?;
            Ok(ConstLit::RodataBytes { bytes })
        }
        other => Err(format!("unsupported by-value constant representation: {other:?}")),
    }
}

/// `Use` "yields the operand unchanged, except for a potential retag."
/// `rustc` lowers ordinary assignments to `Rvalue::Use(_, WithRetag::Yes)`,
/// which in Miri (`Miri/Interpreter/Rvalue.lean` + `ValidityVisitor.lean`)
/// invokes `retagSafePointer` only on safe-pointer types (`&T`, `&mut T`,
/// `Box<T>`). `ir::Body::try_new` admits `with_retag == true` only when
/// `dst_ty.is_retag_noop()`, so future pointer/reference extensions fail
/// closed until retagging is modeled. Binary operands may have different types
/// for shifts; no casts are inserted.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1365
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1403-L1443
#[cfg(test)]
pub(super) fn rvalue<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    value: &mir::Rvalue<'tcx>,
) -> Result<ir::Rvalue> {
    rvalue_with_fn_ptrs(tcx, typing_env, local_decls, value, None)
}

pub(super) fn rvalue_with_fn_ptrs<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    value: &mir::Rvalue<'tcx>,
    mut fn_ptrs: Option<&mut FnPtrCollector<'_, 'tcx>>,
) -> Result<ir::Rvalue> {
    check_non_null_rvalue(tcx, value)?;
    Ok(match value {
        mir::Rvalue::Use(op, with_retag) => {
            let op_ty = ty(tcx, op.ty(local_decls, tcx))?;
            let operand_ir = operand_with_fn_ptrs(tcx, typing_env, op, fn_ptrs.as_deref_mut())?;
            if with_retag.yes() && !op_ty.is_retag_noop() {
                ir::Rvalue::UseRetag { operand: operand_ir }
            } else {
                ir::Rvalue::Use { operand: operand_ir, with_retag: with_retag.yes() }
            }
        }
        mir::Rvalue::BinaryOp(op, values) => ir::Rvalue::Binary {
            op: bin_op(*op)?,
            left: operand_with_fn_ptrs(tcx, typing_env, &values.0, fn_ptrs.as_deref_mut())?,
            right: operand_with_fn_ptrs(tcx, typing_env, &values.1, fn_ptrs.as_deref_mut())?,
        },
        mir::Rvalue::UnaryOp(op, value) => ir::Rvalue::Unary {
            op: un_op(*op)?,
            operand: operand_with_fn_ptrs(tcx, typing_env, value, fn_ptrs.as_deref_mut())?,
        },
        mir::Rvalue::Cast(mir::CastKind::Transmute, value, target_ty) => {
            if let Some(opnd) =
                try_peel_box_raw_ptr_transmute(tcx, typing_env, local_decls, value, *target_ty)?
            {
                ir::Rvalue::Cast {
                    cast_kind: ir::CastKind::BoxAsRawPtr,
                    operand: opnd,
                    ty: ty(tcx, *target_ty)?,
                }
            } else {
                let dst_ir = ty(tcx, *target_ty)?;
                if current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3 {
                    let src_raw = value.ty(local_decls, tcx);
                    // A source type that does not lower is refused with its
                    // operand below.
                    if let Ok(src_ir) = ty(tcx, src_raw)
                        && ir::Ty::is_ptr_transmute_pair_tb(&src_ir, &dst_ir)
                    {
                        mir_transmute_repr_witness_check(tcx, typing_env, src_raw, *target_ty)?;
                    }
                }
                ir::Rvalue::Cast {
                    cast_kind: cast_kind(mir::CastKind::Transmute)?,
                    operand: operand_with_fn_ptrs(tcx, typing_env, value, fn_ptrs.as_deref_mut())?,
                    ty: dst_ir,
                }
            }
        }
        // `CastKind::Subtype` ("This cast doesn't impact the runtime behavior
        // of the program except for potentially changing some type metadata")
        // is inserted by `Subtyper` (`add_subtyping_projections.rs`) after
        // `PostAnalysisNormalize` and executes in Miri via
        // `copy_op_allow_transmute` under ambient `RetagMode::Default`. When
        // both source and target lower to the identical erased-region `ir::Ty`
        // with matching sized `rustc` layouts, it lowers identically to
        // `Rvalue::Use(_, WithRetag::Yes)` (`UseRetag` or retag-noop `Use`);
        // distinct lowered types or mismatched layouts stay fail-closed.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1521-L1531
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/cast.rs#L136-L151
        mir::Rvalue::Cast(mir::CastKind::Subtype, value, target_ty) => {
            let src_raw = value.ty(local_decls, tcx);
            let src_ir = ty(tcx, src_raw)?;
            let dst_ir = ty(tcx, *target_ty)?;
            if src_ir != dst_ir {
                return Err(format!(
                    "unsupported CastKind::Subtype with distinct lowered types \
                     {src_ir:?} -> {dst_ir:?}"
                ));
            }
            let src_layout = tcx
                .layout_of(typing_env.as_query_input(tcx.erase_and_anonymize_regions(src_raw)))
                .map_err(|err| format!("failed to compute Subtype source layout: {err}"))?;
            let dst_layout = tcx
                .layout_of(typing_env.as_query_input(tcx.erase_and_anonymize_regions(*target_ty)))
                .map_err(|err| format!("failed to compute Subtype target layout: {err}"))?;
            if src_layout.is_unsized()
                || dst_layout.is_unsized()
                || src_layout.size != dst_layout.size
                || src_layout.align.abi != dst_layout.align.abi
            {
                return Err(format!(
                    "unsupported CastKind::Subtype layout mismatch: {src_raw:?} -> {target_ty:?}"
                ));
            }
            let operand_ir = operand_with_fn_ptrs(tcx, typing_env, value, fn_ptrs.as_deref_mut())?;
            if !dst_ir.is_retag_noop() {
                ir::Rvalue::UseRetag {
                    operand: operand_ir,
                }
            } else {
                ir::Rvalue::Use {
                    operand: operand_ir,
                    with_retag: true,
                }
            }
        }
        mir::Rvalue::Cast(
            mir::CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _),
            value,
            target_ty,
        ) => {
            let src_raw = value.ty(local_decls, tcx);
            let src_norm = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(src_raw))
                .unwrap_or(src_raw);
            let ty::FnDef(callee_did, generic_args) = *src_norm.kind() else {
                return Err(format!(
                    "ReifyFnPointer source type must be FnDef, got {src_norm:?}"
                ));
            };
            let dst_norm = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(*target_ty))
                .unwrap_or(*target_ty);
            let ty::FnPtr(_, dst_hdr) = *dst_norm.kind() else {
                return Err(format!(
                    "ReifyFnPointer target type must be FnPtr, got {dst_norm:?}"
                ));
            };
            let dst_abi = super::admitted_fn_ptr_abi(tcx, dst_hdr.abi(), dst_hdr.c_variadic())
                .map_err(|reason| {
                    format!(
                        "ReifyFnPointer to unsupported ABI fn pointer ({dst_norm:?}): {reason}"
                    )
                })?;
            let Some(collector) = fn_ptrs.as_deref_mut() else {
                return Err("ReifyFnPointer requires callee resolution context".into());
            };
            let (callee_ref, callee_abi) = resolve_reifiable_fn_callee(
                tcx,
                typing_env,
                callee_did,
                generic_args,
                collector.instances,
            )?;
            if dst_abi != callee_abi {
                return Err(format!(
                    "ReifyFnPointer ABI mismatch: callee has {callee_abi:?}, target has {dst_abi:?}"
                ));
            }
            let slot = collector.push_callee(callee_ref);
            let operand_ir = operand_with_fn_ptrs(tcx, typing_env, value, None)?;
            ir::Rvalue::ReifyFnPtr {
                callee: slot,
                operand: operand_ir,
                ty: ty(tcx, *target_ty)?,
            }
        }
        mir::Rvalue::Cast(
            mir::CastKind::PointerCoercion(PointerCoercion::UnsafeFnPointer, _),
            value,
            target_ty,
        ) => {
            let src_raw = value.ty(local_decls, tcx);
            let src_norm = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(src_raw))
                .unwrap_or(src_raw);
            let dst_norm = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(*target_ty))
                .unwrap_or(*target_ty);
            let (ty::FnPtr(src_sig, src_hdr), ty::FnPtr(dst_sig, dst_hdr)) =
                (*src_norm.kind(), *dst_norm.kind())
            else {
                return Err(format!(
                    "UnsafeFnPointer requires FnPtr source and target, got {src_norm:?} -> {dst_norm:?}"
                ));
            };
            let src_abi = super::admitted_fn_ptr_abi(tcx, src_hdr.abi(), src_hdr.c_variadic())
                .map_err(|reason| {
                    format!(
                        "unsupported UnsafeFnPointer coercion from {src_norm:?} to {dst_norm:?}: \
                         {reason}"
                    )
                })?;
            let dst_abi = super::admitted_fn_ptr_abi(tcx, dst_hdr.abi(), dst_hdr.c_variadic())
                .map_err(|reason| {
                    format!(
                        "unsupported UnsafeFnPointer coercion from {src_norm:?} to {dst_norm:?}: \
                         {reason}"
                    )
                })?;
            if src_abi != dst_abi
                || !src_hdr.safety().is_safe()
                || !dst_hdr.safety().is_unsafe()
                || tcx.erase_and_anonymize_regions(src_sig)
                    != tcx.erase_and_anonymize_regions(dst_sig)
            {
                return Err(format!(
                    "unsupported UnsafeFnPointer coercion from {src_norm:?} to {dst_norm:?}"
                ));
            }
            ir::Rvalue::Cast {
                cast_kind: ir::CastKind::UnsafeFnPointer,
                operand: operand_with_fn_ptrs(tcx, typing_env, value, fn_ptrs.as_deref_mut())?,
                ty: ty(tcx, *target_ty)?,
            }
        }
        mir::Rvalue::Cast(kind, value, target_ty) => ir::Rvalue::Cast {
            cast_kind: cast_kind(*kind)?,
            operand: operand_with_fn_ptrs(tcx, typing_env, value, fn_ptrs.as_deref_mut())?,
            ty: ty(tcx, *target_ty)?,
        },
        mir::Rvalue::Discriminant(p) => ir::Rvalue::Discriminant { place: place(tcx, p)? },
        // `Ref` "Creates a reference of the indicated kind to the place";
        // its semantics "are essentially entirely a part of the aliasing
        // model." Profile v2 has no aliasing model, so `ir::Body::try_new`
        // admits only unprojected or `(*ref)` reborrow places, and
        // `ir::validate_local_tys_with_exemptions` refuses every body that
        // mixes reference and non-fake raw-pointer locals. `BorrowKind::Shared`
        // ("Data must be immutable and is aliasable") and `Mut` ("Data is
        // mutable and not aliasable") map to `ir::Mutability`; `Fake` borrows,
        // which `CleanupPostBorrowck` turns into `Nop`s, stay refused.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1372-L1379
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L149-L176
        mir::Rvalue::Ref(_region, borrow_kind, p) => {
            let mutability = match borrow_kind {
                mir::BorrowKind::Shared => ir::Mutability::Shared,
                mir::BorrowKind::Mut { .. } => ir::Mutability::Mut,
                mir::BorrowKind::Fake(_) => {
                    return Err(format!("unsupported fake borrow: {borrow_kind:?}"));
                }
            };
            ir::Rvalue::Ref { mutability, place: place(tcx, p)? }
        }
        // `RawPtr` "Creates a raw pointer with the indicated mutability to the
        // place" and "is generated by pointer casts like `&v as *const _` or
        // raw borrow expressions like `&raw const v`." `RawPtrKind::Const` and
        // `RawPtrKind::Mut` map to `ir::Mutability`. `FakeForPtrMetadata`
        // ("Creates a raw pointer to a place that will only be used to access
        // its metadata, not the data behind the pointer. Note that this
        // limitation is *not* enforced by the validator."; "In terms of the
        // operational semantics (i.e., Miri), this is equivalent to
        // `RawPtrKind::Mut`, but will never incur a retag.") lowers to
        // `ir::Rvalue::FakeAddressOf`, and `ir::Body::try_new` enforces the
        // single-purpose `PtrMetadata` discipline (`isFakePtrMetadataLocalV2`).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1394-L1401
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L180-L192
        mir::Rvalue::RawPtr(raw_kind, p) => match raw_kind {
            mir::RawPtrKind::Const => {
                ir::Rvalue::AddressOf { mutability: ir::Mutability::Shared, place: place(tcx, p)? }
            }
            mir::RawPtrKind::Mut => {
                ir::Rvalue::AddressOf { mutability: ir::Mutability::Mut, place: place(tcx, p)? }
            }
            mir::RawPtrKind::FakeForPtrMetadata => {
                ir::Rvalue::FakeAddressOf { place: place(tcx, p)? }
            }
        },
        mir::Rvalue::Repeat(op, count) => {
            let op_ir = operand_with_fn_ptrs(tcx, typing_env, op, fn_ptrs.as_deref_mut())?;
            let elem_ty = ty(tcx, op.ty(local_decls, tcx))?;
            let count_u64 = count
                .try_to_target_usize(tcx)
                .ok_or_else(|| format!("unevaluated repeat count in {value:?}"))?;
            let count_usize = usize::try_from(count_u64)
                .map_err(|_| format!("repeat count {count_u64} overflows usize in {value:?}"))?;
            ir::Rvalue::Repeat { operand: op_ir, elem_ty, count: count_usize }
        }
        // `Aggregate` "Creates an aggregate value, like a tuple or struct."
        // Arrays lower to `ir::Rvalue::AggregateArray`, and tuples (including
        // the empty unit tuple `()`) lower to `ir::Rvalue::AggregateTuple`,
        // except a tuple [`tuple_ty`] lowers to a struct, which lowers to
        // `ir::Rvalue::AggregateStruct` of that struct. For
        // `AggregateKind::Adt(def, variant, ..)`, "The second field is the
        // variant index. It's equal to 0 for struct and union expressions."
        // Among non-local structs, only sysroot
        // `core::ops::range::{RangeTo, RangeFrom, Range}` lang-item structs are
        // admitted (see [`core_range`]), requiring `VariantIdx::ZERO` and the
        // matching field count (`1` for `RangeTo`/`RangeFrom`, `2` for
        // `Range`): `usize` ranges lower to `ir::Rvalue::AggregateRange*` while
        // non-`usize` owned-data ranges lower to `ir::Rvalue::AggregateStruct`;
        // the active-field slot is for unions and must be `None`.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1445-L1453
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1546-L1556
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L77-L89
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L192-L201
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L276-L285
        mir::Rvalue::Aggregate(agg_kind, ops) => match &**agg_kind {
            mir::AggregateKind::Array(elem_ty) => {
                let elem_ir = ty(tcx, *elem_ty)?;
                let mut elems = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    elems.push(operand_with_fn_ptrs(tcx, typing_env, op, fn_ptrs.as_deref_mut())?);
                }
                ir::Rvalue::AggregateArray { elem_ty: elem_ir, elems }
            }
            mir::AggregateKind::Tuple => {
                let mut fields = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    fields.push(operand_with_fn_ptrs(tcx, typing_env, op, fn_ptrs.as_deref_mut())?);
                }
                // A tuple lowered to a struct ([`tuple_ty`]) is built as that
                // struct, from the same operands in the same order.
                let tuple_raw =
                    ty::Ty::new_tup_from_iter(tcx, ops.iter().map(|op| op.ty(local_decls, tcx)));
                match ty(tcx, tuple_raw)? {
                    ty_ir @ ir::Ty::Struct(_) => ir::Rvalue::AggregateStruct { ty: ty_ir, fields },
                    _ => ir::Rvalue::AggregateTuple { fields },
                }
            }
            // For `AggregateKind::Adt`, "The second field is the variant
            // index. It's equal to 0 for struct and union expressions. The
            // last field is the active field number and is present only for
            // union expressions". A crate-local struct aggregate therefore has
            // variant `0` and no active field, and its operands are indexed
            // by `FieldIdx`. The user type annotation index is a borrowck-only
            // annotation: `CleanupPostBorrowck` runs
            // `body.user_type_annotations.raw.clear();`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1550-L1556
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs#L81
            // A variant of a payload enum: a crate-local enum with a variant
            // that has fields, or `core::result::Result`. (`Option` is below.)
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if tcx.adt_def(*adt_did).is_enum()
                    && ((adt_did.is_local()
                        && tcx
                            .adt_def(*adt_did)
                            .variants()
                            .iter()
                            .any(|v| !v.fields.is_empty()))
                        || core_def_path(tcx, *adt_did).as_deref()
                            == Some("core::result::Result")) =>
            {
                let enum_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                adt_enum_aggregate(
                    tcx,
                    typing_env,
                    enum_raw,
                    *variant,
                    &ops.raw,
                    fn_ptrs.as_deref_mut(),
                )?
            }
            // A variant of a crate-local fieldless enum (`ty` lowers it to
            // `ir::Ty::Enum` when its layout matches its tag, or to
            // `ir::Ty::AdtEnum` when overaligned via `#[repr(align(N))]`). Its
            // aggregate has no operands, and its value is the variant itself.
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if adt_did.is_local() && tcx.adt_def(*adt_did).is_enum() =>
            {
                let enum_ir = ty(tcx, ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs))?;
                if !matches!(enum_ir, ir::Ty::Enum(_) | ir::Ty::AdtEnum(_)) || !ops.is_empty() {
                    return Err(format!("unsupported fieldless enum aggregate: {value:?}"));
                }
                ir::Rvalue::AggregateAdtEnum {
                    ty: enum_ir,
                    variant_idx: variant.as_usize(),
                    fields: Vec::new(),
                }
            }
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2
                    && substs.is_empty()
                    && ops.is_empty()
                    && tcx.adt_def(*adt_did).is_enum()
                    && core_def_path(tcx, *adt_did).as_deref()
                        == Some("core::sync::atomic::Ordering") =>
            {
                let enum_ir = ty(tcx, ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs))?;
                ir::Rvalue::AggregateAdtEnum {
                    ty: enum_ir,
                    variant_idx: variant.as_usize(),
                    fields: Vec::new(),
                }
            }
            mir::AggregateKind::Adt(adt_did, variant, substs, _user_ty, Some(active_field))
                if adt_did.is_local() && tcx.adt_def(*adt_did).is_union() =>
            {
                if variant.as_usize() != 0 || ops.len() != 1 {
                    return Err(format!("unsupported union aggregate: {value:?}"));
                }
                let union_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                let union_ty = ty(tcx, union_raw)?;
                let val = operand_with_fn_ptrs(
                    tcx,
                    typing_env,
                    &ops[rustc_abi::FieldIdx::from_u32(0)],
                    fn_ptrs.as_deref_mut(),
                )?;
                ir::Rvalue::AggregateUnion { union_ty, field_idx: active_field.as_usize(), val }
            }
            mir::AggregateKind::RawPtr(pointee_ty, mutability) => {
                if ops.len() != 2 {
                    return Err(format!("unsupported raw-ptr aggregate arity: {value:?}"));
                }
                let raw_ptr_ty = ty::Ty::new_ptr(tcx, *pointee_ty, *mutability);
                let ir::Ty::RawPtr { mutability: ir_mut, pointee: ir_pointee } =
                    ty(tcx, raw_ptr_ty)?
                else {
                    return Err(format!(
                        "raw-ptr aggregate type did not lower to RawPtr: {value:?}"
                    ));
                };
                let data_ptr = operand_with_fn_ptrs(
                    tcx,
                    typing_env,
                    &ops[rustc_abi::FieldIdx::from_u32(0)],
                    fn_ptrs.as_deref_mut(),
                )?;
                let meta = operand_with_fn_ptrs(
                    tcx,
                    typing_env,
                    &ops[rustc_abi::FieldIdx::from_u32(1)],
                    fn_ptrs.as_deref_mut(),
                )?;
                ir::Rvalue::AggregateRawPtr {
                    pointee_ty: *ir_pointee,
                    mutability: ir_mut,
                    data_ptr,
                    meta,
                }
            }
            mir::AggregateKind::Adt(adt_did, variant, substs, _user_ty, active_field)
                if adt_did.is_local() && tcx.adt_def(*adt_did).is_struct() =>
            {
                if variant.as_usize() != 0 || active_field.is_some() {
                    return Err(format!("unsupported struct aggregate: {value:?}"));
                }
                let struct_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                let struct_ir = ty(tcx, struct_raw)?;
                let mut fields = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    fields.push(operand_with_fn_ptrs(tcx, typing_env, op, fn_ptrs.as_deref_mut())?);
                }
                ir::Rvalue::AggregateStruct { ty: struct_ir, fields }
            }
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None) if substs.len() == 1 => {
                let Some(arg_ty) = substs[0].as_type() else {
                    return Err(format!("unsupported ADT aggregate: {value:?}"));
                };
                if let Some(range) = core_range(tcx, *adt_did) {
                    if *variant != rustc_abi::VariantIdx::ZERO || !tcx.adt_def(*adt_did).is_struct()
                    {
                        return Err(format!("unsupported ADT aggregate: {value:?}"));
                    }
                    let range_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                    match (ty(tcx, range_raw)?, range, ops.len()) {
                        (ir::Ty::RangeTo { elem }, CoreRange::To, 1) => {
                            let op =
                                operand_with_fn_ptrs(
                                    tcx,
                                    typing_env,
                                    &ops[rustc_abi::FieldIdx::from_u32(0)],
                                    fn_ptrs.as_deref_mut(),
                                )?;
                            ir::Rvalue::AggregateRangeTo { elem_ty: *elem, end: op }
                        }
                        (ir::Ty::RangeFrom { elem }, CoreRange::From, 1) => {
                            let op =
                                operand_with_fn_ptrs(
                                    tcx,
                                    typing_env,
                                    &ops[rustc_abi::FieldIdx::from_u32(0)],
                                    fn_ptrs.as_deref_mut(),
                                )?;
                            ir::Rvalue::AggregateRangeFrom { elem_ty: *elem, start: op }
                        }
                        (ir::Ty::Range { elem }, CoreRange::Range, 2) => {
                            let start =
                                operand_with_fn_ptrs(
                                    tcx,
                                    typing_env,
                                    &ops[rustc_abi::FieldIdx::from_u32(0)],
                                    fn_ptrs.as_deref_mut(),
                                )?;
                            let end =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(1)])?;
                            ir::Rvalue::AggregateRange { elem_ty: *elem, start, end }
                        }
                        (
                            struct_ir @ ir::Ty::Struct(_),
                            CoreRange::To | CoreRange::From | CoreRange::ToInclusive,
                            1,
                        )
                        | (struct_ir @ ir::Ty::Struct(_), CoreRange::Range, 2)
                        | (struct_ir @ ir::Ty::Struct(_), CoreRange::Inclusive, 3) => {
                            let mut fields = Vec::with_capacity(ops.len());
                            for op in ops.iter() {
                                fields.push(operand(tcx, typing_env, op)?);
                            }
                            ir::Rvalue::AggregateStruct { ty: struct_ir, fields }
                        }
                        _ => return Err(format!("unsupported ADT aggregate: {value:?}")),
                    }
                } else if is_core_option(tcx, *adt_did)
                    && matches!(
                        ty(tcx, ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs))?,
                        ir::Ty::AdtEnum(_)
                    )
                {
                    // An `Option<T>` without a `MirTy.option` layout is a
                    // payload enum (`ty_in`).
                    let enum_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                    adt_enum_aggregate(
                    tcx,
                    typing_env,
                    enum_raw,
                    *variant,
                    &ops.raw,
                    fn_ptrs.as_deref_mut(),
                )?
                } else if is_core_option(tcx, *adt_did) {
                    let elem_ty = ty(tcx, arg_ty)?;
                    match (variant.as_usize(), ops.len()) {
                        (0, 0) => ir::Rvalue::AggregateOption {
                            variant_idx: 0,
                            inner_ty: elem_ty,
                            payload: None,
                        },
                        (1, 1) => {
                            let op =
                                operand_with_fn_ptrs(
                                    tcx,
                                    typing_env,
                                    &ops[rustc_abi::FieldIdx::from_u32(0)],
                                    fn_ptrs.as_deref_mut(),
                                )?;
                            ir::Rvalue::AggregateOption {
                                variant_idx: 1,
                                inner_ty: elem_ty,
                                payload: Some(Box::new(op)),
                            }
                        }
                        _ => return Err(format!("unsupported ADT aggregate: {value:?}")),
                    }
                } else {
                    return Err(format!("unsupported non-core ADT aggregate: {value:?}"));
                }
            }
            // `core::ops::RangeFull` (`..`) is a zero-field ZST sysroot struct
            // lowered to a synthetic `MirTy.struct_`.
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if substs.is_empty()
                    && ops.is_empty()
                    && matches!(core_range(tcx, *adt_did), Some(CoreRange::Full)) =>
            {
                if *variant != rustc_abi::VariantIdx::ZERO || !tcx.adt_def(*adt_did).is_struct() {
                    return Err(format!("unsupported ADT aggregate: {value:?}"));
                }
                let range_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                let struct_ir = ty(tcx, range_raw)?;
                if !matches!(struct_ir, ir::Ty::Struct(_)) {
                    return Err(format!("unsupported ADT aggregate: {value:?}"));
                }
                ir::Rvalue::AggregateStruct {
                    ty: struct_ir,
                    fields: Vec::new(),
                }
            }
            // `core::cmp::Ordering` (`#[lang = "Ordering"]`, `#[repr(i8)]` with
            // `Less = -1`, `Equal = 0`, `Greater = 1`;
            // `library/core/src/cmp.rs:400-415`, `rust-lang/rust`
            // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) lowers its zero-field
            // variant aggregates to `ir::Rvalue::AggregateOrdering` keyed by
            // `adt.discriminant_for_variant` rather than variant index order.
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if substs.is_empty()
                    && ops.is_empty()
                    && tcx.is_lang_item(*adt_did, rustc_hir::LangItem::OrderingEnum) =>
            {
                let adt = tcx.adt_def(*adt_did);
                if !adt.is_enum() {
                    return Err(format!("unsupported non-enum Ordering aggregate: {value:?}"));
                }
                let discr = adt.discriminant_for_variant(tcx, *variant);
                let discr_ty = int_ty(discr.ty)?;
                if discr_ty != (IntTy { width: IntWidth::I8, signed: true }) {
                    return Err(format!(
                        "Ordering aggregate discriminant type disagrees with i8: {discr_ty:?}"
                    ));
                }
                let tag_bits = u8::try_from(discr.val).map_err(|_| {
                    format!("Ordering aggregate discriminant {:#x} exceeds i8", discr.val)
                })?;
                if !matches!(tag_bits, 0 | 1 | 0xff) {
                    return Err(format!("invalid Ordering aggregate discriminant {tag_bits:#x}"));
                }
                ir::Rvalue::AggregateOrdering { tag_bits }
            }
            mir::AggregateKind::Closure(def, args) => super::closures::closure_aggregate(
                tcx,
                typing_env,
                *def,
                args,
                &ops.raw,
                fn_ptrs.as_deref_mut(),
            )?,
            _ => return Err(format!("unsupported rvalue aggregate: {value:?}")),
        },
        // `Rvalue::Reborrow(target_ty, mutability, place)`
        // (`#![feature(reborrow)]`):
        // - Exclusive (`Mutability::Mut`): bitwise copy of the same struct ADT
        //   (`eval_place_to_op` + `copy_op` under `RetagMode::Default`),
        //   identical to `Rvalue::Use(Operand::Copy(place), WithRetag::Yes)`.
        // - Shared (`Mutability::Not`, `CoerceShared`): bitwise copy into an
        //   equal-layout target struct (`copy_op_allow_transmute` under
        //   `RetagMode::Default`), lowered to `Use`/`UseRetag` when erased
        //   types match or to `CastKind::Transmute` for admitted plain-data /
        //   `is_coerce_shared_struct_pair_v2` struct pairs.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1470-L1487
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/step.rs#L233-L242
        mir::Rvalue::Reborrow(target_ty, mutability, p) => {
            let src_raw = p.ty(local_decls, tcx).ty;
            let src_ir = ty(tcx, src_raw)?;
            let dst_ir = ty(tcx, *target_ty)?;
            if !matches!(src_ir, ir::Ty::Struct(_)) || !matches!(dst_ir, ir::Ty::Struct(_)) {
                return Err(format!(
                    "unsupported Reborrow on non-struct types {src_ir:?} -> {dst_ir:?}"
                ));
            }
            let src_layout = tcx
                .layout_of(typing_env.as_query_input(tcx.erase_and_anonymize_regions(src_raw)))
                .map_err(|err| format!("failed to compute Reborrow source layout: {err}"))?;
            let dst_layout = tcx
                .layout_of(typing_env.as_query_input(tcx.erase_and_anonymize_regions(*target_ty)))
                .map_err(|err| format!("failed to compute Reborrow target layout: {err}"))?;
            if src_layout.is_unsized()
                || dst_layout.is_unsized()
                || src_layout.size != dst_layout.size
                || src_layout.align.abi != dst_layout.align.abi
            {
                return Err(format!(
                    "unsupported Reborrow layout mismatch: {src_raw:?} -> {target_ty:?}"
                ));
            }
            let p_ir = place(tcx, p)?;
            let copy_op = if p_ir.projection.is_empty() {
                ir::Operand::Copy { local: p_ir.local }
            } else {
                ir::Operand::CopyPlace { place: p_ir }
            };
            match mutability {
                rustc_ast::Mutability::Mut => {
                    if src_ir != dst_ir {
                        return Err(format!(
                            "unsupported exclusive Reborrow with mismatched types \
                             {src_ir:?} -> {dst_ir:?}"
                        ));
                    }
                    if !dst_ir.is_retag_noop() {
                        ir::Rvalue::UseRetag { operand: copy_op }
                    } else {
                        ir::Rvalue::Use {
                            operand: copy_op,
                            with_retag: true,
                        }
                    }
                }
                rustc_ast::Mutability::Not => {
                    if src_ir == dst_ir {
                        if !dst_ir.is_retag_noop() {
                            ir::Rvalue::UseRetag { operand: copy_op }
                        } else {
                            ir::Rvalue::Use {
                                operand: copy_op,
                                with_retag: true,
                            }
                        }
                    } else if (src_ir.is_transmute_data_v2() && dst_ir.is_transmute_data_v2())
                        || ir::is_coerce_shared_struct_pair_v2(&src_ir, &dst_ir)
                    {
                        ir::Rvalue::Cast {
                            cast_kind: ir::CastKind::Transmute,
                            operand: copy_op,
                            ty: dst_ir,
                        }
                    } else {
                        return Err(format!(
                            "unsupported shared Reborrow (CoerceShared) from \
                             {src_ir:?} to {dst_ir:?}"
                        ));
                    }
                }
            }
        }
        // `CopyForDeref` is pre-runtime only: `EraseDerefTemps` rewrites every
        // occurrence to `Rvalue::Use(Operand::Copy(place), WithRetag::No)`
        // before `MirPhase::Runtime(RuntimePhase::Initial)`, MIR validation
        // rejects it in runtime MIR, and Miri/const-eval ICEs on it.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/erase_deref_temps.rs#L17-L23
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/validate.rs#L1010-L1014
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/step.rs#L180
        mir::Rvalue::CopyForDeref(p) => {
            return Err(format!(
                "unsupported rvalue CopyForDeref({p:?}): pre-runtime rvalue removed by \
                 EraseDerefTemps before Runtime(PostCleanup)"
            ));
        }
        // `WrapUnsafeBinder` requires `#![feature(unsafe_binders)]` (marked
        // `incomplete` upstream) and constructs `ty::UnsafeBinder`, whose
        // validity invariant is unimplemented in `rustc_const_eval`
        // (`ty::UnsafeBinder(_)` hits an unimplemented panic at
        // `validity.rs:994`).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1467-L1468
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_feature/src/unstable.rs#L753-L754
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/validity.rs#L994
        mir::Rvalue::WrapUnsafeBinder(_, binder_ty) => {
            return Err(format!(
                "unsupported rvalue WrapUnsafeBinder({binder_ty:?}): \
                 #![feature(unsafe_binders)] is incomplete and unvalidated in \
                 rustc_const_eval"
            ));
        }
        mir::Rvalue::ThreadLocalRef(def_id) => {
            return Err(format!("unsupported rvalue: ThreadLocalRef({def_id:?})"));
        }
    })
}

/// Storage markers survive capture (`"Using a local in any way (not only
/// reading/writing from it) while it is unallocated is UB."`).
/// `PlaceMention` survives capture because `-Zmir-preserve-ub` disables
/// `RemovePlaceMention`. Unprojected `Sized` locals are recorded as
/// [`ir::Statement::PlaceMention`], validated as `Sized` in
/// [`ir::Body::try_new`], and lowered to `StatementKind.nop` matching Miri
/// (`eval_place` + `local_to_place` check only local bounds without `.access()`
/// or loading memory; see `Trusted/MirSemantics.lean` and
/// `Trusted/MirAst/Statements.lean`). A mention with projections (`"When
/// executed at runtime, this computes the given place, but then discards it
/// without doing a load."`) can dereference pointers or project fields, so it
/// is recorded as [`ir::Statement::PlaceMentionPlace`] and lowered to
/// `StatementKind.placeMention`, which Profile v2 evaluates as a non-moving
/// read. `Nop`, `FakeRead`, `AscribeUserType`, `Coverage`, `ConstEvalCounter`,
/// and `BackwardIncompatibleDropHint` are runtime no-ops in `rustc`
/// (`eval_statement` in `rustc_const_eval/src/interpret/step.rs` and
/// `codegen_statement` in `rustc_codegen_ssa/src/mir/statement.rs`) and lower
/// to [`ir::Statement::Nop`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L364-L456
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/step.rs#L110-L148
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/statement.rs#L97-L103
#[cfg(test)]
pub(super) fn statement<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    stmt: &mir::StatementKind<'tcx>,
) -> Result<ir::Statement> {
    statement_with_fn_ptrs(tcx, typing_env, local_decls, stmt, None)
}

pub(super) fn statement_with_fn_ptrs<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    stmt: &mir::StatementKind<'tcx>,
    fn_ptrs: Option<&mut FnPtrCollector<'_, 'tcx>>,
) -> Result<ir::Statement> {
    Ok(match stmt {
        mir::StatementKind::Assign(value) => {
            let p = place(tcx, &value.0)?;
            let rv = rvalue_with_fn_ptrs(tcx, typing_env, local_decls, &value.1, fn_ptrs)?;
            if p.projection.is_empty() {
                ir::Statement::Assign { local: p.local, value: rv }
            } else {
                ir::Statement::AssignPlace { place: p, value: rv }
            }
        }
        mir::StatementKind::StorageLive(local) => {
            ir::Statement::StorageLive { local: local.as_u32() }
        }
        mir::StatementKind::StorageDead(local) => {
            ir::Statement::StorageDead { local: local.as_u32() }
        }
        mir::StatementKind::PlaceMention(mention) => {
            if mention.projection.is_empty() {
                ir::Statement::PlaceMention { local: mention.local.as_u32() }
            } else {
                ir::Statement::PlaceMentionPlace { place: place(tcx, mention)? }
            }
        }
        mir::StatementKind::SetDiscriminant { place: p, variant_index } => {
            ir::Statement::SetDiscriminant {
                place: place(tcx, p)?,
                variant_idx: variant_index.as_usize(),
            }
        }
        mir::StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
            mir::NonDivergingIntrinsic::Assume(cond) => ir::Statement::IntrinsicAssume {
                cond: operand(tcx, typing_env, cond)?,
            },
            mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                let src_ty = cno.src.ty(local_decls, tcx);
                let dst_ty = cno.dst.ty(local_decls, tcx);
                let count_ty = cno.count.ty(local_decls, tcx);
                let (
                    ty::RawPtr(src_elem, rustc_ast::Mutability::Not),
                    ty::RawPtr(dst_elem, rustc_ast::Mutability::Mut),
                ) = (*src_ty.kind(), *dst_ty.kind())
                else {
                    return Err(format!(
                        "unsupported CopyNonOverlapping pointer types: \
                         src={src_ty:?}, dst={dst_ty:?}"
                    ));
                };
                if !matches!(count_ty.kind(), ty::Uint(ty::UintTy::Usize)) {
                    return Err(format!(
                        "unsupported CopyNonOverlapping count type: {count_ty:?}"
                    ));
                }
                if mentions_core_atomic(tcx, src_elem) || mentions_core_atomic(tcx, dst_elem) {
                    return Err(format!(
                        "CopyNonOverlapping over atomic pointee type is unsupported: \
                         src={src_elem:?}, dst={dst_elem:?}"
                    ));
                }
                let elem = verify_ptr_copy_elem_layout(
                    tcx,
                    typing_env,
                    src_elem,
                    "NonDivergingIntrinsic::CopyNonOverlapping",
                )?;
                let dst_elem_ir = verify_ptr_copy_elem_layout(
                    tcx,
                    typing_env,
                    dst_elem,
                    "NonDivergingIntrinsic::CopyNonOverlapping",
                )?;
                if elem != dst_elem_ir {
                    return Err(format!(
                        "mismatched CopyNonOverlapping pointee types: \
                         src={elem:?}, dst={dst_elem_ir:?}"
                    ));
                }
                ir::Statement::IntrinsicCopyNonoverlapping {
                    elem,
                    src: operand(tcx, typing_env, &cno.src)?,
                    dst: operand(tcx, typing_env, &cno.dst)?,
                    count: operand(tcx, typing_env, &cno.count)?,
                }
            }
        },
        mir::StatementKind::Nop
        | mir::StatementKind::FakeRead(_)
        | mir::StatementKind::AscribeUserType(..)
        | mir::StatementKind::Coverage(_)
        | mir::StatementKind::ConstEvalCounter
        | mir::StatementKind::BackwardIncompatibleDropHint { .. } => ir::Statement::Nop,
        // All `StatementKind` variants on the pinned nightly are handled above;
        // retain the default-deny arm for future compiler additions.
        #[allow(unreachable_patterns)]
        other => return reject_unsupported_statement(other),
    })
}

pub(super) fn reject_unsupported_statement(stmt: &mir::StatementKind<'_>) -> Result<ir::Statement> {
    Err(format!("unsupported statement: {stmt:?}"))
}

/// Recognize the pointer temporary that `rustc`'s `ElaborateBoxDerefs` pass
/// introduces for each `*b` dereference of a `Box<P>` and lower it to
/// `CastKind::BoxAsRawPtr` of the box itself. The pass builds a `*const P`
/// temporary from a transmute of the box's `Unique<P>`/`NonNull<P>` pointer
/// field (`compiler/rustc_mir_transform/src/elaborate_box_derefs.rs`, lines
/// 23, 29-34, and 68-83, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// > let ptr_ty = Ty::new_imm_ptr(tcx, pointee);
///
/// > [PlaceElem::Field(FieldIdx::ZERO, unique_ty),
/// > PlaceElem::Field(FieldIdx::ZERO, nonnull_ty)]
///
/// (one line upstream)
///
/// > Rvalue::Cast(
/// >     CastKind::Transmute,
/// >     Operand::Copy(
/// >         Place::from(place.local)
/// >             .project_deeper(&build_projection(unique_ty, nonnull_ty),
/// > tcx),
/// >     ),
/// >     ptr_ty,
/// > ),
///
/// (the `project_deeper` line is wrapped here), so this matches exactly a
/// transmute of `<place>.0.0` (with `Unique` and
/// `NonNull` field types) of a `Box<P, Global>` place to a raw pointer to `P`.
/// `promote_box_as_ref` turns admitted uses into `CastKind::BoxAsRef`, and
/// `ir::check_cast_types` refuses the rest. Any other transmute is left to the
/// caller, which refuses it.
// RUSTC-WORKAROUND(#4367): peel rustc 1.98's `ElaborateBoxDerefs` transmute
// of `<box>.0.0`; rustc 1.99 lowers `*b` with `BoxDerefTransmute` instead.
pub(super) fn try_peel_box_raw_ptr_transmute<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    value: &mir::Operand<'tcx>,
    target_ty: ty::Ty<'tcx>,
) -> Result<Option<ir::Operand>> {
    let ty::RawPtr(target_pointee, _) = *target_ty.kind() else {
        return Ok(None);
    };
    let (is_move, src_place) = match value {
        mir::Operand::Copy(p) => (false, p),
        mir::Operand::Move(p) => (true, p),
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => return Ok(None),
    };
    let proj = src_place.projection;
    if proj.len() < 2 {
        return Ok(None);
    }
    let prefix = &proj[..proj.len() - 2];
    let mir::ProjectionElem::Field(f0, uniq_ty) = proj[proj.len() - 2] else {
        return Ok(None);
    };
    let mir::ProjectionElem::Field(f1, nn_ty) = proj[proj.len() - 1] else {
        return Ok(None);
    };
    if f0.as_usize() != 0
        || f1.as_usize() != 0
        || !is_unique_ptr_ty(tcx, uniq_ty)
        || !is_nonnull_ptr_ty(tcx, nn_ty)
    {
        return Ok(None);
    }
    let mut place_ty = mir::PlaceTy::from_ty(local_decls[src_place.local].ty);
    for elem in prefix {
        place_ty = place_ty.projection_ty(tcx, *elem);
    }
    let ty::Adt(adt, args) = *place_ty.ty.kind() else {
        return Ok(None);
    };
    if !tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OwnedBox)
        || core_or_alloc_def_path(tcx, adt.did()).as_deref() != Some("alloc::boxed::Box")
        || !matches!(args.len(), 1 | 2)
        || !args
            .get(1)
            .is_none_or(|a| a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty)))
    {
        return Ok(None);
    }
    if args[0].as_type() != Some(target_pointee) {
        return Ok(None);
    }
    let _ = typing_env;
    let mut peeled_proj = Vec::with_capacity(prefix.len());
    for elem in prefix {
        match *elem {
            mir::ProjectionElem::Deref => peeled_proj.push(ir::PlaceElem::Deref),
            mir::ProjectionElem::Field(idx, field_ty) => peeled_proj
                .push(ir::PlaceElem::Field { index: idx.as_usize(), ty: ty(tcx, field_ty)? }),
            other => {
                return Err(format!("unsupported Box projection `{other:?}` in `{src_place:?}`"));
            }
        }
    }
    let peeled_ir = ir::Place { local: src_place.local.as_u32(), projection: peeled_proj };
    Ok(Some(match (is_move, peeled_ir.projection.is_empty()) {
        (false, true) => ir::Operand::Copy { local: peeled_ir.local },
        (false, false) => ir::Operand::CopyPlace { place: peeled_ir },
        (true, true) => ir::Operand::Move { local: peeled_ir.local },
        (true, false) => ir::Operand::MovePlace { place: peeled_ir },
    }))
}

/// Upper bound on the raw-pointer spans [`mir_transmute_repr_witness_check`]
/// collects per side (bounding the work on large pointer arrays).
const TRANSMUTE_PTR_SPAN_LIMIT: u64 = 1 << 16;

/// Capture-time layout witness for a pointer-bearing `CastKind::Transmute`
/// (`ir::Ty::is_ptr_transmute_pair_tb`, executed under Tree Borrows by
/// `Trusted.MirSemantics.evalPtrTransmuteTb`).
///
/// The model reinterprets the source's bytes at the target type using the
/// field offsets that capture took from this compilation's `tcx.layout_of`.
/// A `#[repr(Rust)]` layout is unspecified and may differ in another
/// compilation (`compiler/rustc_abi/src/layout.rs` reorders fields), so a
/// result proved about the captured layout would not carry over. This check
/// therefore requires that:
///
/// - every ADT on either side is `#[repr(C)]` or `#[repr(transparent)]`
///   (sysroot `MaybeUninit` and `ManuallyDrop` are `#[repr(transparent)]`,
///   `PhantomData` is a ZST), every enum has `#[repr(C)]` or a primitive
///   representation and holds no pointer, and no non-empty tuple appears;
/// - both sides have the same `rustc` size and alignment; and
/// - both sides hold raw pointers at exactly the same byte offsets and widths
///   (thin pointers only).
pub(super) fn mir_transmute_repr_witness_check<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    src_raw: ty::Ty<'tcx>,
    dst_raw: ty::Ty<'tcx>,
) -> Result<()> {
    let src = tcx.erase_and_anonymize_regions(src_raw);
    let dst = tcx.erase_and_anonymize_regions(dst_raw);
    let layout = |t: ty::Ty<'tcx>| {
        tcx.layout_of(typing_env.as_query_input(t))
            .map_err(|err| format!("failed to compute transmute layout of {t:?}: {err}"))
    };
    let (src_layout, dst_layout) = (layout(src)?, layout(dst)?);
    if src_layout.is_unsized()
        || dst_layout.is_unsized()
        || src_layout.size != dst_layout.size
        || src_layout.align.abi != dst_layout.align.abi
    {
        return Err(format!(
            "pointer-bearing transmute from {src:?} to {dst:?} requires equal rustc size and \
             alignment"
        ));
    }
    let mut src_spans = Vec::new();
    let mut dst_spans = Vec::new();
    transmute_ptr_spans(tcx, typing_env, src, 0, 0, &mut src_spans)
        .map_err(|reason| format!("pointer-bearing transmute source {src:?}: {reason}"))?;
    transmute_ptr_spans(tcx, typing_env, dst, 0, 0, &mut dst_spans)
        .map_err(|reason| format!("pointer-bearing transmute target {dst:?}: {reason}"))?;
    src_spans.sort_unstable();
    src_spans.dedup();
    dst_spans.sort_unstable();
    dst_spans.dedup();
    if src_spans != dst_spans {
        return Err(format!(
            "pointer-bearing transmute from {src:?} to {dst:?} moves raw pointers: source \
             pointer (offset, width) spans {src_spans:?} differ from target spans {dst_spans:?}"
        ));
    }
    Ok(())
}

/// Append to `out` the `(offset, width)` byte spans, relative to `base`, of
/// every raw pointer inside a value of type `t`, refusing types whose layout
/// is unspecified (see [`mir_transmute_repr_witness_check`]). Union fields all
/// sit at offset `0`, so a union contributes every field's spans.
fn transmute_ptr_spans<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
    base: u64,
    depth: u32,
    out: &mut Vec<(u64, u64)>,
) -> Result<()> {
    if depth > 64 {
        return Err(format!("type nesting is too deep at {t:?}"));
    }
    if out.len() as u64 > TRANSMUTE_PTR_SPAN_LIMIT {
        return Err(format!("more than {TRANSMUTE_PTR_SPAN_LIMIT} raw pointers"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute layout of {t:?}: {err}"))?;
    match t.kind() {
        ty::RawPtr(pointee, _) => {
            if !pointee.is_sized(tcx, typing_env) {
                return Err(format!("wide raw pointer {t:?} is unsupported"));
            }
            out.push((base, layout.size.bytes()));
            Ok(())
        }
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Never => Ok(()),
        ty::Tuple(fields) if fields.is_empty() => Ok(()),
        ty::Array(elem, _) => {
            let FieldsShape::Array { stride, count } = layout.fields else {
                return Err(format!("unexpected array layout of {t:?}"));
            };
            let mut elem_spans = Vec::new();
            transmute_ptr_spans(tcx, typing_env, *elem, 0, depth + 1, &mut elem_spans)?;
            if elem_spans.is_empty() {
                return Ok(());
            }
            let total = count.checked_mul(elem_spans.len() as u64);
            if total.is_none_or(|n| n > TRANSMUTE_PTR_SPAN_LIMIT) {
                return Err(format!("more than {TRANSMUTE_PTR_SPAN_LIMIT} raw pointers in {t:?}"));
            }
            for i in 0..count {
                for (off, width) in &elem_spans {
                    out.push((base + i * stride.bytes() + off, *width));
                }
            }
            Ok(())
        }
        ty::Adt(adt, _) if is_core_phantom_data_adt(tcx, *adt) => Ok(()),
        ty::Adt(adt, args) => {
            let repr = adt.repr();
            if adt.is_enum() {
                if !repr.c() && repr.int.is_none() {
                    return Err(format!(
                        "enum {t:?} has no `#[repr(C)]` or primitive representation, so its \
                         layout is unspecified"
                    ));
                }
                let mut walk = t.walk();
                while let Some(arg) = walk.next() {
                    if let Some(inner) = arg.as_type() {
                        match inner.kind() {
                            ty::FnDef(..) | ty::FnPtr(..) => walk.skip_current_subtree(),
                            ty::RawPtr(..) | ty::Ref(..) => {
                                return Err(format!("enum {t:?} holds a pointer"));
                            }
                            _ => {}
                        }
                    }
                }
                return Ok(());
            }
            let sysroot_wrapper =
                is_core_maybe_uninit_adt(tcx, *adt) || is_core_manually_drop_adt(tcx, *adt);
            if !repr.c() && !repr.transparent() && !sysroot_wrapper {
                return Err(format!(
                    "{t:?} is `#[repr(Rust)]`, whose layout is unspecified; a pointer-bearing \
                     transmute requires `#[repr(C)]` or `#[repr(transparent)]`"
                ));
            }
            for (index, field) in adt.non_enum_variant().fields.iter_enumerated() {
                let field_raw = tcx
                    .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                    .map_err(|_| format!("unnormalizable field {index:?} in {t:?}"))?;
                let offset = layout.fields.offset(index.as_usize()).bytes();
                transmute_ptr_spans(tcx, typing_env, field_raw, base + offset, depth + 1, out)?;
            }
            Ok(())
        }
        _ => Err(format!("{t:?} has no layout witness for a pointer-bearing transmute")),
    }
}
