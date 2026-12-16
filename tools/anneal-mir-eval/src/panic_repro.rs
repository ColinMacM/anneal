// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Concrete `.aborted` panic counterexample minimization and standalone Rust
//! `#[test]` reproducer formatting for `--find-panic`.

use alloc::{
    boxed::Box,
    format,
    string::{String, ToString},
    vec::Vec,
};

use serde::{Deserialize, Serialize};

use crate::{
    counterexample::{
        Counterexample, ProbeConfig, ProbeReport, TraceLocation, probe_body_with_policy,
    },
    eval::{EvalConfig, Outcome, StepTrace, eval_body_with_caller_mem, layout_of_array_elem_v2},
    ir::{IntTy, IntWidth, Mutability, Program, Ty},
    memory::{CallerMemory, TargetEndian, decode_val, int_layout, layout_of_ty},
    value::{AllocByte, OrderingVal, ScalarVal, Val},
};

/// Upper bound on evaluator invocations spent shrinking a single `.aborted`
/// witness so minimization stays deterministic and fast.
const MAX_SHRINK_EVALS: usize = 256;

/// Minimized concrete `.aborted` panic counterexample paired with a standalone
/// Rust `#[test]` reproducer snippet.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PanicCounterexample {
    pub body_id: usize,
    pub identity: String,
    pub counterexample: Counterexample,
    pub reproducer_rust: String,
}

/// Combined result for `--find-panic` mode: standard [`ProbeReport`] plus an
/// optional minimized [`PanicCounterexample`] when an `.aborted` witness was
/// discovered.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FindPanicReport {
    pub report: ProbeReport,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub panic_counterexample: Option<PanicCounterexample>,
}

fn count_val_alloc_refs(val: &Val, target_aid: u64) -> usize {
    match val {
        Val::Ptr(p) | Val::SlicePtr { ptr: p, .. } => usize::from(p.alloc_id == Some(target_aid)),
        Val::Tuple(vs) => vs.iter().map(|v| count_val_alloc_refs(v, target_aid)).sum(),
        Val::OptionVal(Some(inner)) => count_val_alloc_refs(inner, target_aid),
        _ => 0,
    }
}

fn alloc_ref_count(args: &[Val], target_aid: u64) -> usize {
    args.iter().map(|v| count_val_alloc_refs(v, target_aid)).sum()
}

fn slice_elem_size(ty: Option<&Ty>) -> usize {
    match ty {
        Some(Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }) => match pointee.as_ref() {
            Ty::Slice { elem } => layout_of_array_elem_v2(elem).map_or(1, |l| l.size as usize),
            Ty::Str => 1,
            _ => 1,
        },
        _ => 1,
    }
}

struct ShrinkCtx<'a> {
    program: &'a Program,
    body_id: usize,
    fuel: usize,
    config: &'a EvalConfig,
    evals: usize,
}

impl<'a> ShrinkCtx<'a> {
    fn test_aborts(&mut self, args: &[Val], caller_mem: &CallerMemory) -> Option<StepTrace> {
        if self.evals >= MAX_SHRINK_EVALS {
            return None;
        }
        self.evals += 1;
        let trace = eval_body_with_caller_mem(
            self.program,
            self.body_id,
            args,
            caller_mem.clone(),
            self.fuel,
            self.config,
        );
        matches!(trace.outcome, Outcome::Aborted { .. }).then_some(trace)
    }
}

fn shrink_unsigned(
    ctx: &mut ShrinkCtx<'_>,
    args: &mut [Val],
    caller_mem: &CallerMemory,
    best_trace: &mut StepTrace,
    idx: usize,
    width: IntWidth,
    cur: u128,
) {
    if cur == 0 {
        return;
    }
    let set_val = |args: &mut [Val], v: u128| {
        args[idx] = Val::Scalar(ScalarVal::new(width, false, v));
    };
    set_val(args, 0);
    if let Some(tr) = ctx.test_aborts(args, caller_mem) {
        *best_trace = tr;
        return;
    }
    // Binary search for the smallest unsigned value in `1..=cur` that aborts.
    let mut lo = 0u128;
    let mut hi = cur;
    while hi.saturating_sub(lo) > 1 && ctx.evals < MAX_SHRINK_EVALS {
        let mid = lo + (hi - lo) / 2;
        set_val(args, mid);
        if let Some(tr) = ctx.test_aborts(args, caller_mem) {
            *best_trace = tr;
            hi = mid;
        } else {
            lo = mid;
        }
    }
    set_val(args, hi);
}

fn shrink_signed(
    ctx: &mut ShrinkCtx<'_>,
    args: &mut [Val],
    caller_mem: &CallerMemory,
    best_trace: &mut StepTrace,
    idx: usize,
    width: IntWidth,
    cur: i128,
) {
    if cur == 0 {
        return;
    }
    let set_val = |args: &mut [Val], v: i128| {
        args[idx] = Val::Scalar(ScalarVal::new(width, true, v as u128));
    };
    for probe in [0i128, 1, -1] {
        if probe == cur {
            continue;
        }
        set_val(args, probe);
        if let Some(tr) = ctx.test_aborts(args, caller_mem) {
            *best_trace = tr;
            return;
        }
    }
    // Binary search toward 0 while preserving sign.
    let mut lo = 0i128;
    let mut hi = cur;
    while (hi - lo).unsigned_abs() > 1 && ctx.evals < MAX_SHRINK_EVALS {
        let mid = lo + (hi - lo) / 2;
        set_val(args, mid);
        if let Some(tr) = ctx.test_aborts(args, caller_mem) {
            *best_trace = tr;
            hi = mid;
        } else {
            lo = mid;
        }
    }
    set_val(args, hi);
}

fn shrink_slice_arg(
    ctx: &mut ShrinkCtx<'_>,
    args: &mut [Val],
    caller_mem: &mut CallerMemory,
    best_trace: &mut StepTrace,
    idx: usize,
    elem_size: usize,
) {
    let Val::SlicePtr { ptr, len } = args[idx] else {
        return;
    };
    let Some(aid) = ptr.alloc_id else {
        return;
    };
    if alloc_ref_count(args, aid) != 1 {
        return;
    }
    let Some(alloc_pos) = caller_mem.allocations.iter().position(|a| a.alloc_id == aid) else {
        return;
    };

    // 1. Normalize non-zero slice offset down to 0 if the trimmed view aborts.
    let mut cur_off = ptr.offset_bytes;
    let mut cur_len = len;
    if cur_off > 0 {
        let start = cur_off as usize;
        let byte_len = (cur_len as usize).saturating_mul(elem_size);
        if let Some(slice_bytes) = caller_mem.allocations[alloc_pos]
            .bytes
            .get(start..start.saturating_add(byte_len))
            .map(<[AllocByte]>::to_vec)
        {
            let saved_alloc = caller_mem.allocations[alloc_pos].bytes.clone();
            let saved_arg = args[idx].clone();
            caller_mem.allocations[alloc_pos].bytes = slice_bytes;
            args[idx] = Val::SlicePtr {
                ptr: crate::value::PtrVal { offset_bytes: 0, ..ptr },
                len: cur_len,
            };
            if let Some(tr) = ctx.test_aborts(args, caller_mem) {
                *best_trace = tr;
                cur_off = 0;
            } else {
                caller_mem.allocations[alloc_pos].bytes = saved_alloc;
                args[idx] = saved_arg;
            }
        }
    }

    // 2. Binary search for the minimal slice length that still aborts.
    if cur_len > 0 {
        let try_len = |ctx: &mut ShrinkCtx<'_>,
                       new_len: u64,
                       args: &mut [Val],
                       caller_mem: &mut CallerMemory,
                       best_trace: &mut StepTrace|
         -> bool {
            let saved_bytes = caller_mem.allocations[alloc_pos].bytes.clone();
            let saved_arg = args[idx].clone();
            let keep_bytes = (cur_off as usize)
                .saturating_add((new_len as usize).saturating_mul(elem_size))
                .min(saved_bytes.len());
            caller_mem.allocations[alloc_pos].bytes.truncate(keep_bytes);
            args[idx] = Val::SlicePtr {
                ptr: crate::value::PtrVal { offset_bytes: cur_off, ..ptr },
                len: new_len,
            };
            if let Some(tr) = ctx.test_aborts(args, caller_mem) {
                *best_trace = tr;
                true
            } else {
                caller_mem.allocations[alloc_pos].bytes = saved_bytes;
                args[idx] = saved_arg;
                false
            }
        };

        if try_len(ctx, 0, args, caller_mem, best_trace) {
            cur_len = 0;
        } else {
            let mut lo = 0u64;
            let mut hi = cur_len;
            while hi.saturating_sub(lo) > 1 && ctx.evals < MAX_SHRINK_EVALS {
                let mid = lo + (hi - lo) / 2;
                if try_len(ctx, mid, args, caller_mem, best_trace) {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            cur_len = hi;
        }
    }

    // 3. Simplify slice bytes toward 0x00 (all-zeros first, then tail-to-head
    //    byte zeroing).
    let start = cur_off as usize;
    let byte_len = (cur_len as usize).saturating_mul(elem_size);
    if byte_len == 0
        || start.saturating_add(byte_len) > caller_mem.allocations[alloc_pos].bytes.len()
    {
        return;
    }
    let has_nonzero = caller_mem.allocations[alloc_pos].bytes[start..start + byte_len]
        .iter()
        .any(|b| !matches!(b, AllocByte::Init { byte: 0, prov: None }));
    if !has_nonzero {
        return;
    }
    let saved_bytes = caller_mem.allocations[alloc_pos].bytes.clone();
    for slot in &mut caller_mem.allocations[alloc_pos].bytes[start..start + byte_len] {
        *slot = AllocByte::Init { byte: 0, prov: None };
    }
    if let Some(tr) = ctx.test_aborts(args, caller_mem) {
        *best_trace = tr;
        return;
    }
    caller_mem.allocations[alloc_pos].bytes = saved_bytes;

    // Zero individual non-zero bytes from back to front while budget allows.
    for pos in (start..start + byte_len).rev() {
        if ctx.evals >= MAX_SHRINK_EVALS {
            break;
        }
        let prev = caller_mem.allocations[alloc_pos].bytes[pos];
        if matches!(prev, AllocByte::Init { byte: 0, prov: None }) {
            continue;
        }
        caller_mem.allocations[alloc_pos].bytes[pos] = AllocByte::Init { byte: 0, prov: None };
        if let Some(tr) = ctx.test_aborts(args, caller_mem) {
            *best_trace = tr;
        } else {
            caller_mem.allocations[alloc_pos].bytes[pos] = prev;
        }
    }
}

/// Deterministically shrink an `.aborted` input `(args, caller_mem)` into a
/// minimal concrete input that still produces `Outcome::Aborted`.
pub fn minimize_panic_counterexample(
    program: &Program,
    body_id: usize,
    args: Vec<Val>,
    caller_mem: CallerMemory,
    initial_trace: StepTrace,
    fuel: usize,
    config: &EvalConfig,
) -> (Vec<Val>, CallerMemory, StepTrace) {
    let mut best_args = args;
    let mut best_mem = caller_mem;
    let mut best_trace = initial_trace;
    let param_tys = program.bodies.get(body_id).and_then(|b| b.param_tys()).unwrap_or(&[]);
    let mut ctx = ShrinkCtx { program, body_id, fuel, config, evals: 0 };

    for idx in 0..best_args.len() {
        if ctx.evals >= MAX_SHRINK_EVALS {
            break;
        }
        match best_args[idx].clone() {
            Val::Scalar(sv) => {
                if sv.signed {
                    shrink_signed(
                        &mut ctx,
                        &mut best_args,
                        &best_mem,
                        &mut best_trace,
                        idx,
                        sv.width,
                        sv.to_signed_i128(),
                    );
                } else {
                    shrink_unsigned(
                        &mut ctx,
                        &mut best_args,
                        &best_mem,
                        &mut best_trace,
                        idx,
                        sv.width,
                        sv.truncated_bits(),
                    );
                }
            }
            Val::Bool(true) => {
                best_args[idx] = Val::Bool(false);
                if let Some(tr) = ctx.test_aborts(&best_args, &best_mem) {
                    best_trace = tr;
                } else {
                    best_args[idx] = Val::Bool(true);
                }
            }
            Val::RangeTo(end) if end > 0 => {
                let mut lo = 0u64;
                let mut hi = end;
                best_args[idx] = Val::RangeTo(0);
                if let Some(tr) = ctx.test_aborts(&best_args, &best_mem) {
                    best_trace = tr;
                    continue;
                }
                while hi.saturating_sub(lo) > 1 && ctx.evals < MAX_SHRINK_EVALS {
                    let mid = lo + (hi - lo) / 2;
                    best_args[idx] = Val::RangeTo(mid);
                    if let Some(tr) = ctx.test_aborts(&best_args, &best_mem) {
                        best_trace = tr;
                        hi = mid;
                    } else {
                        lo = mid;
                    }
                }
                best_args[idx] = Val::RangeTo(hi);
            }
            Val::RangeFrom(start) if start > 0 => {
                let mut lo = 0u64;
                let mut hi = start;
                best_args[idx] = Val::RangeFrom(0);
                if let Some(tr) = ctx.test_aborts(&best_args, &best_mem) {
                    best_trace = tr;
                    continue;
                }
                while hi.saturating_sub(lo) > 1 && ctx.evals < MAX_SHRINK_EVALS {
                    let mid = lo + (hi - lo) / 2;
                    best_args[idx] = Val::RangeFrom(mid);
                    if let Some(tr) = ctx.test_aborts(&best_args, &best_mem) {
                        best_trace = tr;
                        hi = mid;
                    } else {
                        lo = mid;
                    }
                }
                best_args[idx] = Val::RangeFrom(hi);
            }
            Val::OptionVal(Some(inner)) => {
                best_args[idx] = Val::OptionVal(None);
                if let Some(tr) = ctx.test_aborts(&best_args, &best_mem) {
                    best_trace = tr;
                } else {
                    best_args[idx] = Val::OptionVal(Some(inner));
                    // Shrink an inner scalar payload when present.
                    if let Val::OptionVal(Some(boxed)) = &best_args[idx]
                        && let Val::Scalar(sv) = boxed.as_ref()
                        && !sv.signed
                        && sv.truncated_bits() > 0
                    {
                        let width = sv.width;
                        let mut lo = 0u128;
                        let mut hi = sv.truncated_bits();
                        best_args[idx] = Val::OptionVal(Some(Box::new(Val::Scalar(
                            ScalarVal::new(width, false, 0),
                        ))));
                        if let Some(tr) = ctx.test_aborts(&best_args, &best_mem) {
                            best_trace = tr;
                        } else {
                            while hi.saturating_sub(lo) > 1 && ctx.evals < MAX_SHRINK_EVALS {
                                let mid = lo + (hi - lo) / 2;
                                best_args[idx] = Val::OptionVal(Some(Box::new(Val::Scalar(
                                    ScalarVal::new(width, false, mid),
                                ))));
                                if let Some(tr) = ctx.test_aborts(&best_args, &best_mem) {
                                    best_trace = tr;
                                    hi = mid;
                                } else {
                                    lo = mid;
                                }
                            }
                            best_args[idx] = Val::OptionVal(Some(Box::new(Val::Scalar(
                                ScalarVal::new(width, false, hi),
                            ))));
                        }
                    }
                }
            }
            Val::SlicePtr { .. } => {
                let elem_size = slice_elem_size(param_tys.get(idx));
                shrink_slice_arg(
                    &mut ctx,
                    &mut best_args,
                    &mut best_mem,
                    &mut best_trace,
                    idx,
                    elem_size,
                );
            }
            _ => {}
        }
    }

    (best_args, best_mem, best_trace)
}

fn rust_ty_str(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::Ordering => "core::cmp::Ordering".into(),
        Ty::Unit => "()".into(),
        Ty::Never => "!".into(),
        Ty::Int(ity) => ity.width.rust_name(ity.signed).into(),
        Ty::NonZero(ity) => format!("core::num::NonZero<{}>", ity.width.rust_name(ity.signed)),
        Ty::Float { width } => width.rust_name().into(),
        Ty::Simd { elem, lanes, .. } => format!("/* simd<{}, {lanes}> */ _", elem.rust_name()),
        Ty::Enum(ety) => format!("/* enum#{} */ _", ety.id),
        Ty::Struct(st) => format!("/* struct#{} */ _", st.layout.id),
        Ty::AdtEnum(aety) => format!("/* adt_enum#{} */ _", aety.layout.id),
        Ty::OverflowPair(ity) => format!("({}, bool)", ity.width.rust_name(ity.signed)),
        Ty::Tuple { fields } => {
            if fields.len() == 1 {
                format!("({},)", rust_ty_str(&fields[0]))
            } else {
                let inner: Vec<String> = fields.iter().map(rust_ty_str).collect();
                format!("({})", inner.join(", "))
            }
        }
        Ty::Ref { mutability, pointee } => {
            let pfx = match mutability {
                Mutability::Shared => "&",
                Mutability::Mut => "&mut ",
            };
            format!("{pfx}{}", rust_ty_str(pointee))
        }
        Ty::RawPtr { mutability, pointee } => {
            let pfx = match mutability {
                Mutability::Shared => "*const ",
                Mutability::Mut => "*mut ",
            };
            format!("{pfx}{}", rust_ty_str(pointee))
        }
        Ty::NonNull { pointee } => {
            format!("core::ptr::NonNull<{}>", rust_ty_str(pointee))
        }
        Ty::Slice { elem } => format!("[{}]", rust_ty_str(elem)),
        Ty::Str => "str".into(),
        Ty::Vec { elem } => format!("Vec<{}>", rust_ty_str(elem)),
        Ty::Box { pointee } => format!("Box<{}>", rust_ty_str(pointee)),
        Ty::RangeTo { elem } => format!("core::ops::RangeTo<{}>", rust_ty_str(elem)),
        Ty::RangeFrom { elem } => format!("core::ops::RangeFrom<{}>", rust_ty_str(elem)),
        Ty::Range { elem } => format!("core::ops::Range<{}>", rust_ty_str(elem)),
        Ty::Option { elem } => format!("Option<{}>", rust_ty_str(elem)),
        Ty::Array { elem, len } => format!("[{}; {len}]", rust_ty_str(elem)),
        Ty::RecAdt { id, .. } => format!("/* rec_adt#{id} */ _"),
        Ty::RecSelf { id } => format!("/* rec_self#{id} */ _"),
        Ty::Unsupported => "_".into(),
    }
}

fn format_scalar_rust(sv: ScalarVal) -> String {
    let suffix = sv.width.rust_name(sv.signed);
    if sv.signed {
        let val = sv.to_signed_i128();
        let min_val = match sv.width {
            IntWidth::I8 => i128::from(i8::MIN),
            IntWidth::I16 => i128::from(i16::MIN),
            IntWidth::I32 => i128::from(i32::MIN),
            IntWidth::I64 | IntWidth::Isize => i128::from(i64::MIN),
            IntWidth::I128 => i128::MIN,
        };
        if val == min_val { format!("{suffix}::MIN") } else { format!("{val}{suffix}") }
    } else {
        format!("{}{suffix}", sv.truncated_bits())
    }
}

fn format_u8_array_literal(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".into();
    }
    if bytes.len() >= 4 && bytes.iter().all(|&b| b == bytes[0]) {
        return format!("[0x{:02x}u8; {}]", bytes[0], bytes.len());
    }
    let elems: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", elems.join(", "))
}

fn extract_init_bytes(
    caller_mem: &CallerMemory,
    alloc_id: Option<u64>,
    offset: u64,
    byte_len: usize,
) -> Option<Vec<u8>> {
    if byte_len == 0 {
        return Some(Vec::new());
    }
    let aid = alloc_id?;
    let alloc = caller_mem.allocations.iter().find(|a| a.alloc_id == aid)?;
    let start = usize::try_from(offset).ok()?;
    let end = start.checked_add(byte_len)?;
    let raw = alloc.bytes.get(start..end)?;
    let mut out = Vec::with_capacity(byte_len);
    for b in raw {
        match b {
            AllocByte::Init { byte, .. } => out.push(*byte),
            AllocByte::Uninit => return None,
        }
    }
    Some(out)
}

fn format_val_expr_rust(
    val: &Val,
    ty: Option<&Ty>,
    caller_mem: &CallerMemory,
    endian: TargetEndian,
    faithful: &mut bool,
) -> String {
    match val {
        Val::Scalar(sv) => format_scalar_rust(*sv),
        Val::Bool(b) => b.to_string(),
        Val::Char(c) => format!("{c:?}"),
        Val::Ordering(OrderingVal::Less) => "core::cmp::Ordering::Less".into(),
        Val::Ordering(OrderingVal::Equal) => "core::cmp::Ordering::Equal".into(),
        Val::Ordering(OrderingVal::Greater) => "core::cmp::Ordering::Greater".into(),
        Val::Unit => "()".into(),
        Val::RangeTo(end) => format!("..{end}usize"),
        Val::RangeFrom(start) => format!("{start}usize.."),
        Val::Array(elems) => {
            let elem_ty = match ty {
                Some(Ty::Array { elem, .. }) => Some(elem.as_ref()),
                _ => None,
            };
            let parts: Vec<String> = elems
                .iter()
                .map(|elem| format_val_expr_rust(elem, elem_ty, caller_mem, endian, faithful))
                .collect();
            format!("[{}]", parts.join(", "))
        }
        Val::Vec { ptr, cap, len } => {
            *faithful = false;
            match ptr.alloc_id {
                Some(aid) => format!("/* unrenderable vec(len={len}, cap={cap}, alloc#{aid}) */"),
                None => format!("/* unrenderable vec(len={len}, cap={cap}) */"),
            }
        }
        Val::BoxPtr { ptr, len } => {
            *faithful = false;
            match ptr.alloc_id {
                Some(aid) => format!("/* unrenderable box(len={len:?}, alloc#{aid}) */"),
                None => format!("/* unrenderable box(len={len:?}) */"),
            }
        }
        Val::AdtVal { variant, payload } => {
            *faithful = false;
            let _ = payload;
            format!("/* unrenderable adt_val(variant={variant}) */")
        }
        Val::OptionVal(None) => "None".into(),
        Val::OptionVal(Some(inner)) => {
            let inner_ty = match ty {
                Some(Ty::Option { elem }) => Some(elem.as_ref()),
                _ => None,
            };
            format!("Some({})", format_val_expr_rust(inner, inner_ty, caller_mem, endian, faithful))
        }
        Val::Tuple(fields) => {
            let field_tys: Option<&[Ty]> = match ty {
                Some(Ty::Tuple { fields: ts }) => Some(ts.as_slice()),
                _ => None,
            };
            let parts: Vec<String> = fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    format_val_expr_rust(
                        f,
                        field_tys.and_then(|ts| ts.get(i)),
                        caller_mem,
                        endian,
                        faithful,
                    )
                })
                .collect();
            if parts.len() == 1 {
                format!("({},)", parts[0])
            } else {
                format!("({})", parts.join(", "))
            }
        }
        Val::SlicePtr { ptr, len } => {
            if let Some(Ty::Ref { mutability: Mutability::Shared, pointee }) = ty
                && **pointee == Ty::Str
                && let Some(bytes) =
                    extract_init_bytes(caller_mem, ptr.alloc_id, ptr.offset_bytes, *len as usize)
                && let Ok(s) = core::str::from_utf8(&bytes)
            {
                return format!("{s:?}");
            }
            if let Some(Ty::Ref { mutability: Mutability::Shared, pointee }) = ty
                && let Ty::Slice { elem } = pointee.as_ref()
                && matches!(elem.as_ref(), Ty::Int(IntTy { width: IntWidth::I8, signed: false }))
                && let Some(bytes) =
                    extract_init_bytes(caller_mem, ptr.alloc_id, ptr.offset_bytes, *len as usize)
            {
                return format!("&{}", format_u8_array_literal(&bytes));
            }
            *faithful = false;
            format!("/* unrenderable slice(len={len}) */")
        }
        Val::Ptr(p) => {
            if let Some(Ty::Ref { mutability: Mutability::Shared, pointee }) = ty
                && let Some(lay) = layout_of_ty(pointee, true)
            {
                if lay.size == 0
                    && p.alloc_id.is_none()
                    && let Ok(Some(decoded)) = decode_val(endian, pointee, &[], true)
                {
                    return format!(
                        "&{}",
                        format_val_expr_rust(&decoded, Some(pointee), caller_mem, endian, faithful)
                    );
                }
                if let Some(aid) = p.alloc_id
                    && let Some(alloc) = caller_mem.allocations.iter().find(|a| a.alloc_id == aid)
                    && let Some(start) = usize::try_from(p.offset_bytes).ok()
                    && let Some(end) = start.checked_add(lay.size as usize)
                    && let Some(raw) = alloc.bytes.get(start..end)
                    && let Ok(Some(decoded)) = decode_val(endian, pointee, raw, true)
                {
                    return format!(
                        "&{}",
                        format_val_expr_rust(&decoded, Some(pointee), caller_mem, endian, faithful)
                    );
                }
            }
            if let Some(Ty::RawPtr { mutability, .. }) = ty
                && p.alloc_id.is_none()
            {
                return match mutability {
                    Mutability::Shared => {
                        format!("core::ptr::without_provenance({:#x})", p.offset_bytes)
                    }
                    Mutability::Mut => {
                        format!("core::ptr::without_provenance_mut({:#x})", p.offset_bytes)
                    }
                };
            }
            *faithful = false;
            match p.alloc_id {
                Some(aid) => format!("/* unrenderable ptr(alloc#{aid}+{}) */", p.offset_bytes),
                None => format!("/* unrenderable ptr(addr={:#x}) */", p.offset_bytes),
            }
        }
        Val::EnumVal { ty: ety, variant } => {
            *faithful = false;
            let discr = ety.discriminants.get(*variant).copied().unwrap_or(0);
            format!("/* unrenderable enum#{}::v{variant} (discr={discr}) */", ety.id)
        }
        Val::Bytes(bs) => {
            *faithful = false;
            format!("/* unrenderable [{} bytes] */", bs.len())
        }
    }
}

fn push_arg_binding(
    lines: &mut Vec<String>,
    idx: usize,
    val: &Val,
    ty: Option<&Ty>,
    caller_mem: &CallerMemory,
    endian: TargetEndian,
    faithful: &mut bool,
) {
    let name = format!("arg{idx}");
    match (ty, val) {
        (Some(Ty::Ref { mutability, pointee }), Val::SlicePtr { ptr, len }) => {
            if **pointee == Ty::Str {
                let expr = format_val_expr_rust(val, ty, caller_mem, endian, faithful);
                lines.push(format!("    let {name}: &str = {expr};"));
                return;
            }
            if let Ty::Slice { elem } = pointee.as_ref()
                && let Ty::Int(ity) = elem.as_ref()
            {
                let elem_size = int_layout(ity.width).size as usize;
                let n = *len as usize;
                let array_lit = if ity.width == IntWidth::I8 && !ity.signed {
                    extract_init_bytes(caller_mem, ptr.alloc_id, ptr.offset_bytes, n)
                        .map(|bytes| format_u8_array_literal(&bytes))
                } else {
                    let mut items = Vec::with_capacity(n);
                    let mut all_ok = true;
                    for i in 0..n {
                        let off = ptr.offset_bytes.saturating_add((i * elem_size) as u64);
                        let decoded = ptr
                            .alloc_id
                            .and_then(|aid| {
                                caller_mem.allocations.iter().find(|a| a.alloc_id == aid)
                            })
                            .and_then(|alloc| {
                                let start = usize::try_from(off).ok()?;
                                let raw = alloc.bytes.get(start..start.checked_add(elem_size)?)?;
                                decode_val(endian, elem, raw, true).ok().flatten()
                            });
                        match decoded {
                            Some(v) => items.push(format_val_expr_rust(
                                &v,
                                Some(elem),
                                caller_mem,
                                endian,
                                faithful,
                            )),
                            None => {
                                all_ok = false;
                                break;
                            }
                        }
                    }
                    all_ok.then(|| format!("[{}]", items.join(", ")))
                };
                if let Some(array_lit) = array_lit {
                    let elem_ty_name = ity.width.rust_name(ity.signed);
                    match mutability {
                        Mutability::Shared => {
                            lines
                                .push(format!("    let {name}: &[{elem_ty_name}] = &{array_lit};"));
                        }
                        Mutability::Mut => {
                            lines.push(format!("    let mut {name}_buf = {array_lit};"));
                            lines.push(format!(
                                "    let {name}: &mut [{elem_ty_name}] = &mut {name}_buf;"
                            ));
                        }
                    }
                    return;
                }
                *faithful = false;
                let ty_s = rust_ty_str(ty.unwrap());
                lines.push(format!(
                    "    let {name}: {ty_s} = /* unrenderable slice(len={len}) */;",
                ));
                return;
            }
        }
        (Some(Ty::Ref { mutability: Mutability::Mut, pointee }), Val::Ptr(p)) => {
            if let Some(lay) = layout_of_ty(pointee, true)
                && let Some(aid) = p.alloc_id
                && let Some(alloc) = caller_mem.allocations.iter().find(|a| a.alloc_id == aid)
                && let Some(start) = usize::try_from(p.offset_bytes).ok()
                && let Some(end) = start.checked_add(lay.size as usize)
                && let Some(raw) = alloc.bytes.get(start..end)
                && let Ok(Some(decoded)) = decode_val(endian, pointee, raw, true)
            {
                let inner_expr =
                    format_val_expr_rust(&decoded, Some(pointee), caller_mem, endian, faithful);
                let pt_ty = rust_ty_str(pointee);
                lines.push(format!("    let mut {name}_val: {pt_ty} = {inner_expr};"));
                lines.push(format!("    let {name}: &mut {pt_ty} = &mut {name}_val;"));
                return;
            }
        }
        _ => {}
    }
    let expr = format_val_expr_rust(val, ty, caller_mem, endian, faithful);
    if let Some(t) = ty {
        let ty_s = rust_ty_str(t);
        lines.push(format!("    let {name}: {ty_s} = {expr};"));
    } else {
        lines.push(format!("    let {name} = {expr};"));
    }
}

fn sanitize_test_ident(fn_path: &str, body_id: usize) -> String {
    let mut out = String::from("repro_panic_");
    let mut last_underscore = true;
    for ch in fn_path.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
            last_underscore = false;
        } else if !last_underscore {
            out.push('_');
            last_underscore = true;
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out == "repro_panic" { format!("repro_panic_body_{body_id}") } else { out }
}

enum AbortSiteKind {
    PanicAbort,
    CatchableExpected(&'static str),
    CatchableGeneric,
}

fn classify_abort_site(program: &Program, fault_location: Option<&TraceLocation>) -> AbortSiteKind {
    use crate::ir::{AssertKind, BinOp, CoreCallOp, Terminator};
    let Some(loc) = fault_location else {
        return AbortSiteKind::CatchableGeneric;
    };
    if loc.is_sysroot || !loc.is_terminator {
        return AbortSiteKind::CatchableGeneric;
    }
    let Some(term) = program
        .bodies
        .get(loc.def_id)
        .and_then(|b| b.blocks.get(loc.block_idx))
        .map(|bb| &bb.terminator)
    else {
        return AbortSiteKind::CatchableGeneric;
    };
    match term {
        Terminator::CoreCall { op: CoreCallOp::PanicAbort, target: None, .. } => {
            AbortSiteKind::PanicAbort
        }
        Terminator::CoreCall { op: CoreCallOp::OptionUnwrap { .. }, .. } => {
            AbortSiteKind::CatchableExpected("called `Option::unwrap()` on a `None` value")
        }
        Terminator::Assert { msg, .. } => match msg {
            AssertKind::BoundsCheck => AbortSiteKind::CatchableExpected("index out of bounds"),
            AssertKind::Overflow { op: BinOp::Add } => {
                AbortSiteKind::CatchableExpected("attempt to add with overflow")
            }
            AssertKind::Overflow { op: BinOp::Sub } => {
                AbortSiteKind::CatchableExpected("attempt to subtract with overflow")
            }
            AssertKind::Overflow { op: BinOp::Mul } => {
                AbortSiteKind::CatchableExpected("attempt to multiply with overflow")
            }
            AssertKind::Overflow { op: BinOp::Div } => {
                AbortSiteKind::CatchableExpected("attempt to divide with overflow")
            }
            AssertKind::Overflow { op: BinOp::Rem } => {
                AbortSiteKind::CatchableExpected("attempt to calculate the remainder with overflow")
            }
            AssertKind::Overflow { op: BinOp::Shl } => {
                AbortSiteKind::CatchableExpected("attempt to shift left with overflow")
            }
            AssertKind::Overflow { op: BinOp::Shr } => {
                AbortSiteKind::CatchableExpected("attempt to shift right with overflow")
            }
            AssertKind::OverflowNeg => {
                AbortSiteKind::CatchableExpected("attempt to negate with overflow")
            }
            AssertKind::DivByZero => AbortSiteKind::CatchableExpected("attempt to divide by zero"),
            AssertKind::RemByZero => AbortSiteKind::CatchableExpected(
                "attempt to calculate the remainder with a divisor of zero",
            ),
            _ => AbortSiteKind::CatchableGeneric,
        },
        _ => AbortSiteKind::CatchableGeneric,
    }
}

fn is_simple_call_path(path: &str) -> bool {
    if path.is_empty() {
        return false;
    }
    path.split("::").all(|seg| {
        let mut chars = seg.chars();
        let Some(first) = chars.next() else {
            return false;
        };
        (first.is_ascii_alphabetic() || first == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    })
}

/// Format a standalone Rust `#[test]` reproducer snippet for a concrete
/// `.aborted` panic witness.
///
/// When every argument renders faithfully, the call path is a plain identifier
/// path (no undeclared lifetimes, generics, or trait-impl syntax), and the
/// abort site is a catchable panic (`Terminator::Assert`, `Option::unwrap`,
/// etc.), emits `#[test] #[should_panic(expected = "...")]` targeted at the
/// default unwinding test profile (noting `-Coverflow-checks=yes` when
/// `program.overflow_checks` is set). If any argument cannot be faithfully
/// rendered or the captured call path needs manual adjustment, emits
/// `#[ignore = ...]` with no panicking placeholder or `#[should_panic]` so the
/// test cannot fail to compile silently or pass vacuously. For
/// `CoreCallOp::PanicAbort` (which may originate from `panic_nounwind`), emits
/// an ignored harness noting child-process verification.
pub fn format_rust_panic_reproducer(
    program: &Program,
    body_id: usize,
    args: &[Val],
    caller_mem: &CallerMemory,
    fault_location: Option<&TraceLocation>,
    endian: TargetEndian,
) -> String {
    let body = program.bodies.get(body_id);
    let identity = body.map_or("", |b| b.identity.as_str());
    let fn_path = identity.strip_prefix("rust-path-v1::").unwrap_or(identity);
    let call_path_faithful = is_simple_call_path(fn_path);
    let call_target = if fn_path.is_empty() { "target_fn" } else { fn_path };
    let test_name = sanitize_test_ident(call_target, body_id);
    let param_tys = body.and_then(|b| b.param_tys()).unwrap_or(&[]);
    let is_unsafe = body.is_some_and(|b| b.is_unsafe);
    let site_kind = classify_abort_site(program, fault_location);

    let mut faithful = true;
    let mut arg_lines = Vec::new();
    for (idx, val) in args.iter().enumerate() {
        push_arg_binding(
            &mut arg_lines,
            idx,
            val,
            param_tys.get(idx),
            caller_mem,
            endian,
            &mut faithful,
        );
    }

    let mut lines = Vec::new();
    lines.push("// Synthesized by anneal-mir-eval --find-panic".to_string());
    lines.push(format!("// Target: {identity} (body[{body_id}])"));
    if let Some(loc) = fault_location {
        lines.push(format!("// Abort site: {}", loc.format_site(Some(body_id))));
    }
    if !faithful {
        lines.push(
            "// Contains unrenderable argument(s); fill in concrete values before running."
                .to_string(),
        );
        lines.push("#[test]".to_string());
        lines.push("#[ignore = \"unrenderable argument\"]".to_string());
    } else if !call_path_faithful {
        lines.push(
            "// Captured call path contains lifetimes/generics/trait-impl syntax;".to_string(),
        );
        lines.push("// adjust the target call path before running.".to_string());
        lines.push("#[test]".to_string());
        lines.push(
            "#[ignore = \"non-standalone call path; adjust target path before running\"]"
                .to_string(),
        );
    } else {
        match site_kind {
            AbortSiteKind::PanicAbort => {
                lines.push(
                    "// Abort found under -Cpanic=abort model (CoreCallOp::PanicAbort /"
                        .to_string(),
                );
                lines.push(
                    "// nounwind-capable); verify process abort in a child harness.".to_string(),
                );
                lines.push("#[test]".to_string());
                lines.push(
                    "#[ignore = \"aborts process via panic_abort; run in a child harness\"]"
                        .to_string(),
                );
            }
            AbortSiteKind::CatchableExpected(expected) => {
                lines.push(
                    "// Abort found under -Cpanic=abort model; run under default unwinding"
                        .to_string(),
                );
                if program.overflow_checks {
                    lines.push("// test profile with -Coverflow-checks=yes.".to_string());
                } else {
                    lines.push("// test profile.".to_string());
                }
                lines.push("#[test]".to_string());
                lines.push(format!("#[should_panic(expected = \"{expected}\")]"));
            }
            AbortSiteKind::CatchableGeneric => {
                lines.push(
                    "// Abort found under -Cpanic=abort model; run under default unwinding"
                        .to_string(),
                );
                if program.overflow_checks {
                    lines.push("// test profile with -Coverflow-checks=yes.".to_string());
                } else {
                    lines.push("// test profile.".to_string());
                }
                lines.push("#[test]".to_string());
                lines.push("#[should_panic]".to_string());
            }
        }
    }
    lines.push(format!("fn {test_name}() {{"));
    lines.extend(arg_lines);
    let call_args: Vec<String> = (0..args.len()).map(|i| format!("arg{i}")).collect();
    if is_unsafe {
        lines.push(format!("    let _ = unsafe {{ {call_target}({}) }};", call_args.join(", ")));
    } else {
        lines.push(format!("    let _ = {call_target}({});", call_args.join(", ")));
    }
    lines.push("}".to_string());
    lines.join("\n")
}

/// Probe `body_id` and, if any concrete input reaches `Outcome::Aborted`,
/// shrink it into a minimal [`PanicCounterexample`] with a standalone Rust
/// `#[test]` reproducer snippet.
pub fn find_panic_body_with_policy(
    program: &Program,
    body_id: usize,
    probe: &ProbeConfig,
    config: &EvalConfig,
    skip_unsafe: bool,
) -> FindPanicReport {
    let report = probe_body_with_policy(program, body_id, probe, config, skip_unsafe);
    let panic_counterexample = report.first_aborted.as_ref().map(|initial| {
        let (min_args, min_mem, min_trace) = minimize_panic_counterexample(
            program,
            body_id,
            initial.args.clone(),
            initial.caller_mem.clone(),
            initial.trace.clone(),
            probe.fuel,
            config,
        );
        let counterexample =
            Counterexample::from_trace_in_program(program, min_args, min_mem, min_trace);
        let reproducer_rust = format_rust_panic_reproducer(
            program,
            body_id,
            &counterexample.args,
            &counterexample.caller_mem,
            counterexample.fault_location.as_ref(),
            config.endian,
        );
        PanicCounterexample {
            body_id,
            identity: report.identity.clone(),
            counterexample,
            reproducer_rust,
        }
    });
    FindPanicReport { report, panic_counterexample }
}

/// Convenience wrapper around [`find_panic_body_with_policy`] that probes all
/// bodies including `unsafe fn`.
pub fn find_panic_body(
    program: &Program,
    body_id: usize,
    probe: &ProbeConfig,
    config: &EvalConfig,
) -> FindPanicReport {
    find_panic_body_with_policy(program, body_id, probe, config, false)
}
