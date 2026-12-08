// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure scalar, comparison, `size_of`, `Default`, and little-endian byte
//! conversion `CoreCallOp` contracts aligned with
//! `Trusted.MirSemantics.CoreContracts` and `Trusted.MirSemantics.Step`.

use alloc::{boxed::Box, vec::Vec};

use crate::{
    ir::{BinOp, CoreCallOp, IntTy, IntWidth, Ty},
    memory::{ISIZE_MAX_BYTES, TargetEndian, decode_uint, encode_uint, layout_of_ty},
    ops::eval_bin_op,
    value::{FaultDetail, ScalarVal, Val, is_supported_v2_local_ty},
};

/// Canonical signature-mismatch fault reason preserved for fail-closed tests.
pub(crate) const INVALID_CORE_CALL_SIG: &str = "invalid CoreCallOp arguments or signature";

const U8_TY: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U32_TY: IntTy = IntTy { width: IntWidth::I32, signed: false };

fn invalid_sig() -> FaultDetail {
    FaultDetail::unsupported(INVALID_CORE_CALL_SIG)
}

fn req_sig(ok: bool) -> Result<(), FaultDetail> {
    ok.then_some(()).ok_or_else(invalid_sig)
}

const fn signed_bounds(w: IntWidth) -> (i128, i128) {
    let bits = w.bits();
    if bits == 128 {
        (i128::MIN, i128::MAX)
    } else {
        let half = 1i128 << (bits - 1);
        (-half, half - 1)
    }
}

fn byte_array_vals(vals: &[Val]) -> Option<Vec<u8>> {
    vals.iter()
        .map(|v| match v {
            Val::Scalar(sv) if sv.width == IntWidth::I8 && !sv.signed && sv.wf() => {
                Some(sv.bits as u8)
            }
            _ => None,
        })
        .collect()
}

fn exec_pure_num_bin(
    op: &CoreCallOp,
    ity: IntTy,
    (l_ity, l_sv): (IntTy, ScalarVal),
    (r_ity, r_sv): (IntTy, ScalarVal),
    dst_ty: &Ty,
) -> Result<Val, FaultDetail> {
    let (w, s) = (ity.width, ity.signed);
    let (l_bits, r_bits) = (l_sv.bits & w.mask(), r_sv.bits & w.mask());
    let same_args = l_ity == ity && r_ity == ity;
    let lhs_v = || Val::Scalar(ScalarVal::new(w, s, l_sv.bits));
    let rhs_v = || Val::Scalar(ScalarVal::new(w, s, r_sv.bits));
    match op {
        CoreCallOp::NumIsMultipleOf(_) => {
            req_sig(!s && same_args && *dst_ty == Ty::Bool)?;
            Ok(Val::Bool(l_bits.is_multiple_of(r_bits)))
        }
        CoreCallOp::NumNextMultipleOf(_) => {
            req_sig(!s && same_args && *dst_ty == Ty::Int(ity))?;
            if r_bits == 0 {
                return Err(FaultDetail::unsupported("next_multiple_of with zero divisor panics"));
            }
            let rem = l_bits % r_bits;
            let res = if rem == 0 { Some(l_bits) } else { l_bits.checked_add(r_bits - rem) };
            match res {
                Some(v) if v <= w.mask() => Ok(Val::Scalar(ScalarVal::new(w, false, v))),
                _ => Err(FaultDetail::unsupported("next_multiple_of overflow panics")),
            }
        }
        CoreCallOp::NumDivCeil(_) => {
            req_sig(!s && same_args && *dst_ty == Ty::Int(ity))?;
            if r_bits == 0 {
                return Err(FaultDetail::unsupported("div_ceil by zero panics"));
            }
            let d = l_bits / r_bits;
            let res = if l_bits.is_multiple_of(r_bits) { d } else { d + 1 };
            Ok(Val::Scalar(ScalarVal::new(w, false, res)))
        }
        CoreCallOp::NumCheckedShl(_) => {
            let opt_dst = Ty::Option { elem: Box::new(Ty::Int(ity)) };
            req_sig(l_ity == ity && r_ity == U32_TY && dst_ty.structural_eq(&opt_dst))?;
            let amt = (r_sv.bits & IntWidth::I32.mask()) as u32;
            if amt >= w.bits() {
                Ok(Val::OptionVal(None))
            } else {
                Ok(Val::OptionVal(Some(Box::new(eval_bin_op(
                    BinOp::Shl,
                    &lhs_v(),
                    &Val::u32(amt),
                )?))))
            }
        }
        CoreCallOp::NumSaturatingAdd(_) => {
            req_sig(same_args && *dst_ty == Ty::Int(ity))?;
            let bits = if s {
                let l = ScalarVal::new(w, true, l_sv.bits).to_signed_i128();
                let r = ScalarVal::new(w, true, r_sv.bits).to_signed_i128();
                let (min, max) = signed_bounds(w);
                l.saturating_add(r).clamp(min, max) as u128
            } else {
                l_bits.saturating_add(r_bits).min(w.mask())
            };
            Ok(Val::Scalar(ScalarVal::new(w, s, bits)))
        }
        CoreCallOp::NumWrappingShl(_) | CoreCallOp::NumWrappingShr(_) => {
            req_sig(l_ity == ity && r_ity == U32_TY && *dst_ty == Ty::Int(ity))?;
            let amt = ((r_sv.bits & IntWidth::I32.mask()) as u32) % w.bits();
            let bop =
                if matches!(op, CoreCallOp::NumWrappingShl(_)) { BinOp::Shl } else { BinOp::Shr };
            eval_bin_op(bop, &lhs_v(), &Val::u32(amt))
        }
        CoreCallOp::NumOverflowingAdd(_)
        | CoreCallOp::NumOverflowingSub(_)
        | CoreCallOp::NumOverflowingMul(_) => {
            req_sig(same_args && dst_ty.structural_eq(&Ty::OverflowPair(ity)))?;
            let bop = match op {
                CoreCallOp::NumOverflowingAdd(_) => BinOp::AddWithOverflow,
                CoreCallOp::NumOverflowingSub(_) => BinOp::SubWithOverflow,
                _ => BinOp::MulWithOverflow,
            };
            eval_bin_op(bop, &lhs_v(), &rhs_v())
        }
        CoreCallOp::CmpMin(_) | CoreCallOp::CmpMax(_) => {
            req_sig(same_args && *dst_ty == Ty::Int(ity))?;
            let is_min = matches!(op, CoreCallOp::CmpMin(_));
            let take_l = if s {
                let l = ScalarVal::new(w, true, l_sv.bits).to_signed_i128();
                let r = ScalarVal::new(w, true, r_sv.bits).to_signed_i128();
                if is_min { l <= r } else { r < l }
            } else if is_min {
                l_bits <= r_bits
            } else {
                r_bits < l_bits
            };
            Ok(Val::Scalar(if take_l { l_sv } else { r_sv }))
        }
        _ => Err(invalid_sig()),
    }
}

fn exec_pure_num_unary(
    op: &CoreCallOp,
    ity: IntTy,
    l_ity: IntTy,
    l_sv: ScalarVal,
    dst_ty: &Ty,
) -> Result<Val, FaultDetail> {
    let (w, bits, bw) = (ity.width, l_sv.bits & ity.width.mask(), ity.width.bits());
    match op {
        CoreCallOp::NumLeadingZeros(_)
        | CoreCallOp::NumCountOnes(_)
        | CoreCallOp::NumTrailingZeros(_) => {
            req_sig(l_ity == ity && *dst_ty == Ty::Int(U32_TY))?;
            let n = match op {
                CoreCallOp::NumLeadingZeros(_) => bits.leading_zeros() - (u128::BITS - bw),
                CoreCallOp::NumCountOnes(_) => bits.count_ones(),
                _ => bits.trailing_zeros().min(bw),
            };
            Ok(Val::u32(n))
        }
        CoreCallOp::NumNextPowerOfTwo(_) => {
            req_sig(!ity.signed && l_ity == ity && *dst_ty == Ty::Int(ity))?;
            if bits > (1u128 << (bw - 1)) {
                Err(FaultDetail::unsupported("next_power_of_two overflow panics"))
            } else {
                Ok(Val::Scalar(ScalarVal::new(w, false, bits.next_power_of_two())))
            }
        }
        _ => Err(invalid_sig()),
    }
}

/// Try executing a pure (memory-independent) `CoreCallOp`. Returns `None` for
/// operations owned by the memory-aware executor.
pub(crate) fn try_exec_pure_core_call(
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> Option<Result<Val, FaultDetail>> {
    match op {
        CoreCallOp::NumIsMultipleOf(ity)
        | CoreCallOp::NumNextMultipleOf(ity)
        | CoreCallOp::NumDivCeil(ity)
        | CoreCallOp::NumCheckedShl(ity)
        | CoreCallOp::NumSaturatingAdd(ity)
        | CoreCallOp::NumWrappingShl(ity)
        | CoreCallOp::NumWrappingShr(ity)
        | CoreCallOp::NumOverflowingAdd(ity)
        | CoreCallOp::NumOverflowingSub(ity)
        | CoreCallOp::NumOverflowingMul(ity)
        | CoreCallOp::CmpMin(ity)
        | CoreCallOp::CmpMax(ity) => Some(match args {
            [(Ty::Int(li), Val::Scalar(ls)), (Ty::Int(ri), Val::Scalar(rs))] => {
                exec_pure_num_bin(op, *ity, (*li, *ls), (*ri, *rs), dst_ty)
            }
            _ => Err(invalid_sig()),
        }),
        CoreCallOp::NumLeadingZeros(ity)
        | CoreCallOp::NumCountOnes(ity)
        | CoreCallOp::NumTrailingZeros(ity)
        | CoreCallOp::NumNextPowerOfTwo(ity) => Some(match args {
            [(Ty::Int(li), Val::Scalar(ls))] => exec_pure_num_unary(op, *ity, *li, *ls, dst_ty),
            _ => Err(invalid_sig()),
        }),
        CoreCallOp::MemSizeOf { ty } => Some((|| {
            req_sig(
                args.is_empty()
                    && dst_ty.is_usize()
                    && !ty.is_unsized()
                    && is_supported_v2_local_ty(ty),
            )?;
            let lay = layout_of_ty(ty, true).filter(|l| l.size < ISIZE_MAX_BYTES);
            lay.map(|l| Val::usize_val(l.size)).ok_or_else(invalid_sig)
        })()),
        CoreCallOp::DefaultVal { ty } => Some((|| {
            req_sig(args.is_empty() && dst_ty.structural_eq(ty))?;
            match ty {
                Ty::Int(ity) => Ok(Val::Scalar(ScalarVal::new(ity.width, ity.signed, 0))),
                Ty::Bool => Ok(Val::Bool(false)),
                _ => Err(invalid_sig()),
            }
        })()),
        CoreCallOp::IntToLeBytes { int_ty } => Some(match args {
            [(Ty::Int(arg_ity), Val::Scalar(sv))] => (|| {
                let n = int_ty.width.byte_size();
                let dst_ok = matches!(
                    dst_ty,
                    Ty::Array { elem, len } if **elem == Ty::Int(U8_TY) && *len == n as u64
                );
                req_sig(
                    arg_ity == int_ty
                        && sv.width == int_ty.width
                        && sv.signed == int_ty.signed
                        && sv.wf()
                        && dst_ok,
                )?;
                let bs = encode_uint(TargetEndian::Little, n, sv.bits);
                Ok(Val::Array(bs.into_iter().map(Val::u8).collect()))
            })(),
            _ => Err(invalid_sig()),
        }),
        CoreCallOp::IntFromLeBytes { int_ty } => Some(match args {
            [(Ty::Array { elem, len }, Val::Array(vs))] => (|| {
                let n = int_ty.width.byte_size();
                req_sig(
                    **elem == Ty::Int(U8_TY)
                        && *len == n as u64
                        && vs.len() == n
                        && *dst_ty == Ty::Int(*int_ty),
                )?;
                let bs = byte_array_vals(vs).ok_or_else(invalid_sig)?;
                let raw = decode_uint(TargetEndian::Little, &bs);
                Ok(Val::Scalar(ScalarVal::new(int_ty.width, int_ty.signed, raw)))
            })(),
            _ => Err(invalid_sig()),
        }),
        _ => None,
    }
}
