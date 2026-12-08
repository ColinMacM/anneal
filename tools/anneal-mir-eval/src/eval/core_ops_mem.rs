// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Memory-reading, memory-mutating, slice, `Option`, `Try`, equality, and
//! safe-panicking Profile v2 `CoreCallOp` contracts aligned with
//! `Trusted.MirSemantics.CoreContracts` and `Trusted.MirSemantics.Step`.

use alloc::{boxed::Box, vec, vec::Vec};

use super::core_ops_pure::INVALID_CORE_CALL_SIG;
use crate::{
    ir::{BinOp, CoreCallOp as Op, IntTy, IntWidth, Mutability as Mut, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, decode_val, layout_of_ty, load_indirect,
        offset_is_aligned, ptr_add_in_mem, ref_valid_in_mem, refs_valid_in_mem,
        slice_get_unchecked_check, spans_pairwise_disjoint, store_indirect, value_access_spans,
    },
    ops::eval_bin_op,
    value::{
        FaultDetail, FaultKind, PtrVal, UbClass, Val, check_val, is_array_eq_elem_supported,
        is_option_payload_supported_v2, is_sized_no_ref_v2_ty,
    },
};

/// Structured outcome of evaluating a Profile v2 `CoreCallOp` against memory,
/// matching `Trusted.MirSemantics.CoreCallOutcome`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreCallOutcome {
    Ok(Val, MemoryState),
    Panicked,
    Fault(FaultDetail),
}

impl CoreCallOutcome {
    pub(crate) fn of_except(res: Result<(Val, MemoryState), FaultDetail>) -> Self {
        res.map_or_else(Self::Fault, |(v, m)| Self::Ok(v, m))
    }
    pub(crate) fn of_val(mem: &MemoryState, res: Result<Val, FaultDetail>) -> Self {
        res.map_or_else(Self::Fault, |v| Self::Ok(v, mem.clone()))
    }
    fn of_opt(mem: &MemoryState, res: Result<Option<Val>, FaultDetail>) -> Self {
        match res {
            Ok(Some(v)) => Self::Ok(v, mem.clone()),
            Ok(None) => Self::Panicked,
            Err(e) => Self::Fault(e),
        }
    }
}

type Res<T> = Result<T, FaultDetail>;
fn sig() -> FaultDetail {
    FaultDetail::unsupported(INVALID_CORE_CALL_SIG)
}
fn ud(m: &'static str) -> FaultDetail {
    FaultDetail::undefined(m)
}
fn req(ok: bool) -> Res<()> {
    ok.then_some(()).ok_or_else(sig)
}
fn no_upgrade(im: Mut, om: Mut) -> Res<()> {
    if im == Mut::Shared && om == Mut::Mut { Err(ud("shared-to-mut ref upgrade")) } else { Ok(()) }
}
fn adt_val(variant: usize, fields: Vec<Val>) -> Val {
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(fields)) }
}
fn adt1(variant: usize, v: Val) -> Val {
    adt_val(variant, vec![v])
}
fn unpack1(payload: &Val) -> Option<&Val> {
    if let Val::Tuple(vs) = payload
        && vs.len() == 1
    {
        Some(&vs[0])
    } else {
        None
    }
}
fn as_ref(ty: &Ty) -> Option<(Mut, &Ty)> {
    if let Ty::Ref { mutability, pointee } = ty { Some((*mutability, pointee)) } else { None }
}
fn as_rslice(ty: &Ty) -> Option<(Mut, &Ty, &Ty)> {
    let (m, pt) = as_ref(ty)?;
    if let Ty::Slice { elem } = pt { Some((m, pt, elem)) } else { None }
}
fn one_field(ty: &Ty) -> Option<&Ty> {
    if let Ty::Struct(s) = ty
        && s.fields.len() == 1
    {
        Some(&s.fields[0])
    } else {
        None
    }
}
fn opt_shape(inner: &Ty, vs: &[Ty]) -> bool {
    matches!(vs, [Ty::Struct(v0), v1] if v0.fields.is_empty() && one_field(v1).is_some_and(|t| t.structural_eq(inner)))
}
fn res_shape(ok: &Ty, err: &Ty, vs: &[Ty]) -> bool {
    matches!(vs, [v0, v1] if one_field(v0).is_some_and(|t| t.structural_eq(ok)) && one_field(v1).is_some_and(|t| t.structural_eq(err)))
}
fn ctrl_flow(cont: &Ty, is_res: impl Fn(&Ty) -> bool, ty: &Ty) -> bool {
    let Ty::AdtEnum(a) = ty else { return false };
    matches!(a.variants.as_slice(), [v0, v1] if one_field(v0).is_some_and(|t| t.structural_eq(cont)) && one_field(v1).is_some_and(is_res))
}

fn array_val_eq(ty: &Ty, x: &Val, y: &Val) -> Res<bool> {
    match (ty, x, y) {
        (Ty::Int(_) | Ty::Bool | Ty::Char, _, _) => match eval_bin_op(BinOp::Eq, x, y)? {
            Val::Bool(b) => Ok(b),
            _ => Err(sig()),
        },
        (Ty::Unit, Val::Unit, Val::Unit) => Ok(true),
        (Ty::Ordering, Val::Ordering(a), Val::Ordering(b)) => Ok(a == b),
        (Ty::Array { elem, .. }, Val::Array(xs), Val::Array(ys)) if xs.len() == ys.len() => {
            for (a, b) in xs.iter().zip(ys) {
                if !array_val_eq(elem, a, b)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Err(sig()),
    }
}

struct Ctx<'a> {
    m: &'a MemoryState,
    e: TargetEndian,
}

impl Ctx<'_> {
    fn check_try(&self, ty: &Ty, v: &Val) -> Res<()> {
        if let Err(err) = refs_valid_in_mem(self.m, self.e, ty, v) {
            return Err(if err.kind == FaultKind::Unsupported {
                err
            } else {
                ud("invalid or aliasing Try payload")
            });
        }
        spans_pairwise_disjoint(&value_access_spans(self.m, self.e, ty, v)?)
            .then_some(())
            .ok_or_else(|| ud("invalid or aliasing Try payload"))
    }

    fn load_ptr(&self, ty: &Ty, p: PtrVal) -> Res<Val> {
        let aid = p.alloc_id.ok_or_else(|| ud("reference lacks allocation provenance"))?;
        let pl = MemPlace { alloc_id: aid, offset: p.offset_bytes };
        load_indirect(self.m, self.e, ty, pl, true)?.ok_or_else(|| ud("uninit or invalid pointee"))
    }

    /// Load a validated reference pointee, matching `loadRefPointeeV2`.
    fn load_ref_pointee(&self, ty: &Ty, p: PtrVal) -> Res<Val> {
        match p.alloc_id {
            None => decode_val(self.e, ty, &[], true)?.ok_or_else(|| ud("invalid ZST")),
            Some(_) => self.load_ptr(ty, p),
        }
    }

    fn load_ref_int(&self, ity: IntTy, p: PtrVal) -> Res<Val> {
        let ir = Ty::Ref { mutability: Mut::Shared, pointee: Box::new(Ty::Int(ity)) };
        ref_valid_in_mem(self.m, self.e, Mut::Shared, &ir, &Val::Ptr(p))?;
        let Val::Ptr(ip) = self.load_ptr(&ir, p)? else { return Err(ud("bad &&int slot")) };
        match self.load_ptr(&Ty::Int(ity), ip)? {
            v @ Val::Scalar(_) => Ok(v),
            _ => Err(ud("bad &int slot")),
        }
    }

    fn mem_replace(&self, ty: &Ty, p: PtrVal, src: &Val) -> Res<(Val, MemoryState)> {
        req(is_sized_no_ref_v2_ty(ty) && check_val(src, ty, true))?;
        refs_valid_in_mem(self.m, self.e, ty, src)?;
        ref_valid_in_mem(self.m, self.e, Mut::Mut, ty, &Val::Ptr(p))?;
        let lay = layout_of_ty(ty, true).ok_or_else(sig)?;
        let Some(aid) = p.alloc_id else {
            let bad = p.offset_bytes == 0
                || lay.size > 0
                || !offset_is_aligned(p.offset_bytes, lay.align_log2);
            if bad {
                return Err(ud("invalid provenance-free ptr in mem::replace"));
            }
            let old = decode_val(self.e, ty, &[], true)?.ok_or_else(|| ud("invalid ZST"))?;
            return Ok((old, self.m.clone()));
        };
        let a = self.m.find(aid).ok_or_else(|| ud("mem::replace target missing"))?;
        if !a.live || (lay.size > 0 && a.mutability != Mut::Mut) {
            return Err(ud("mem::replace target dead or immutable"));
        }
        let pl = MemPlace { alloc_id: aid, offset: p.offset_bytes };
        let old = self.load_ptr(ty, p)?;
        let mut next = self.m.clone();
        store_indirect(&mut next, self.e, ty, pl, src, true)?;
        Ok((old, next))
    }

    fn slice_index(
        &self,
        rm: Mut,
        el: &Ty,
        args: &[(Ty, Val)],
        dst: &Ty,
        fr: bool,
    ) -> Res<Option<Val>> {
        let (om, _, oe) = as_rslice(dst).ok_or_else(sig)?;
        let [(a0_t, a0_v), (a1_t, a1_v)] = args else { return Err(sig()) };
        req(rm == om && el.structural_eq(oe) && is_sized_no_ref_v2_ty(el))?;
        let (im, pt) = as_ref(a0_t).ok_or_else(sig)?;
        let (ie, ptr, len) = match (pt, a0_v) {
            (Ty::Slice { elem: ie }, Val::SlicePtr { ptr, len }) => (ie.as_ref(), *ptr, *len),
            (Ty::Array { elem: ie, len }, Val::Ptr(ptr)) => (ie.as_ref(), *ptr, *len),
            _ => return Err(sig()),
        };
        let (start, end) = match (fr, a1_t, a1_v) {
            (false, Ty::Range { elem: x }, Val::Range { start, end }) if x.is_usize() => {
                (*start, *end)
            }
            (true, Ty::RangeFrom { elem: x }, Val::RangeFrom(s)) if x.is_usize() => (*s, len),
            _ => return Err(sig()),
        };
        req(el.structural_eq(ie))?;
        no_upgrade(im, rm)?;
        let st = Ty::Slice { elem: Box::new(el.clone()) };
        ref_valid_in_mem(self.m, self.e, im, &st, &Val::SlicePtr { ptr, len })?;
        if start > end || end > len {
            return Ok(None);
        }
        let lay = layout_of_ty(el, true).ok_or_else(sig)?;
        let p2 = ptr_add_in_mem(self.m, lay.size, ptr, start)?;
        Ok(Some(Val::SlicePtr { ptr: p2, len: end - start }))
    }

    fn slice_split_at(&self, rm: Mut, el: &Ty, args: &[(Ty, Val)], dst: &Ty) -> Res<Option<Val>> {
        let [(a0, v @ Val::SlicePtr { ptr, len }), (mt, Val::Scalar(sv))] = args else {
            return Err(sig());
        };
        let ((im, pt, ie), Ty::Tuple { fields }) = (as_rslice(a0).ok_or_else(sig)?, dst) else {
            return Err(sig());
        };
        let [d0, d1] = fields.as_slice() else { return Err(sig()) };
        let ((m1, _, e1), (m2, _, e2)) =
            (as_rslice(d0).ok_or_else(sig)?, as_rslice(d1).ok_or_else(sig)?);
        let ok = mt.is_usize() && rm == m1 && rm == m2 && is_sized_no_ref_v2_ty(el);
        req(ok && el.structural_eq(ie) && el.structural_eq(e1) && el.structural_eq(e2))?;
        no_upgrade(im, rm)?;
        ref_valid_in_mem(self.m, self.e, im, pt, v)?;
        let mid = (sv.bits & IntWidth::Isize.mask()) as u64;
        if mid > *len {
            return Ok(None);
        }
        let lay = layout_of_ty(el, true).ok_or_else(sig)?;
        let p2 = ptr_add_in_mem(self.m, lay.size, *ptr, mid)?;
        let pre = Val::SlicePtr { ptr: *ptr, len: mid };
        Ok(Some(Val::Tuple(vec![pre, Val::SlicePtr { ptr: p2, len: *len - mid }])))
    }

    fn slice_misc(&self, op: &Op, args: &[(Ty, Val)], dst: &Ty) -> Res<Val> {
        let [(a0, v @ Val::SlicePtr { ptr, len }), rest @ ..] = args else { return Err(sig()) };
        let (im, pt, ie) = as_rslice(a0).ok_or_else(sig)?;
        match (op, rest) {
            (Op::SliceGetUncheckedRange, [(Ty::Range { elem: x }, Val::Range { start, end })])
                if x.is_usize() =>
            {
                let (Ty::Int(ity), (om, dpt)) = (ie, as_ref(dst).ok_or_else(sig)?) else {
                    return Err(sig());
                };
                req(dpt.structural_eq(pt))?;
                no_upgrade(im, om)?;
                ref_valid_in_mem(self.m, self.e, im, pt, v)?;
                let esz = ity.width.byte_size() as u64;
                slice_get_unchecked_check(self.m, *ptr, *len, *start, *end, esz)
            }
            (Op::SliceGetUncheckedIndex, [(x, Val::Scalar(sv))]) if x.is_usize() => {
                let (om, oe) = as_ref(dst).ok_or_else(sig)?;
                req(is_sized_no_ref_v2_ty(ie) && ie.structural_eq(oe))?;
                no_upgrade(im, om)?;
                ref_valid_in_mem(self.m, self.e, im, pt, v)?;
                let idx = (sv.bits & IntWidth::Isize.mask()) as u64;
                if idx >= *len {
                    let cls = UbClass::SliceGetUncheckedOutOfBounds;
                    return Err(FaultDetail::undefined_classified(cls, "slice::get_unchecked oob"));
                }
                let lay = layout_of_ty(ie, true).ok_or_else(sig)?;
                ptr_add_in_mem(self.m, lay.size, *ptr, idx).map(Val::Ptr)
            }
            (Op::SliceIsEmpty { elem }, []) => {
                req(elem.structural_eq(ie) && *dst == Ty::Bool && is_sized_no_ref_v2_ty(elem))?;
                ref_valid_in_mem(self.m, self.e, im, pt, v)?;
                Ok(Val::Bool(*len == 0))
            }
            _ => Err(sig()),
        }
    }

    fn option_and_try(&self, op: &Op, args: &[(Ty, Val)], dst: &Ty) -> Res<Val> {
        let is_or = |t: &Ty| matches!(t, Ty::AdtEnum(a) if opt_shape(&Ty::Never, &a.variants));
        let is_rr =
            |e: &Ty, t: &Ty| matches!(t, Ty::AdtEnum(a) if res_shape(&Ty::Never, e, &a.variants));
        let [(a0_t, a0_v)] = args else { return Err(sig()) };
        match (op, a0_t, a0_v) {
            (Op::OptionIsSome { inner } | Op::OptionIsNone { inner }, _, Val::Ptr(p)) => {
                req(*dst == Ty::Bool)?;
                let ((rm, pt), want) =
                    (as_ref(a0_t).ok_or_else(sig)?, matches!(op, Op::OptionIsSome { .. }));
                let hit = match pt {
                    Ty::Option { elem } if inner.structural_eq(elem) => {
                        req(is_sized_no_ref_v2_ty(inner) && is_option_payload_supported_v2(inner))?;
                        ref_valid_in_mem(self.m, self.e, rm, pt, &Val::Ptr(*p))?;
                        match self.load_ptr(pt, *p)? {
                            Val::OptionVal(v) => v.is_some() == want,
                            _ => return Err(ud("bad Option")),
                        }
                    }
                    Ty::AdtEnum(a) if opt_shape(inner, &a.variants) => {
                        ref_valid_in_mem(self.m, self.e, rm, pt, &Val::Ptr(*p))?;
                        match self.load_ptr(pt, *p)? {
                            Val::AdtVal { variant, .. } => variant == usize::from(want),
                            _ => return Err(ud("bad AdtEnum")),
                        }
                    }
                    _ => return Err(sig()),
                };
                Ok(Val::Bool(hit))
            }
            (Op::TryBranchResult { ok, err }, Ty::AdtEnum(a), Val::AdtVal { variant, payload }) => {
                req(res_shape(ok, err, &a.variants) && ctrl_flow(ok, |b| is_rr(err, b), dst))?;
                match (*variant, unpack1(payload)) {
                    (0, Some(v)) => {
                        self.check_try(ok, v)?;
                        Ok(adt1(0, v.clone()))
                    }
                    (1, Some(e)) => {
                        self.check_try(err, e)?;
                        Ok(adt1(1, adt1(1, e.clone())))
                    }
                    _ => Err(ud("malformed Result variant")),
                }
            }
            (Op::TryBranchOption { inner }, _, _) => {
                req(ctrl_flow(inner, is_or, dst))?;
                let ov = match (a0_t, a0_v) {
                    (Ty::Option { elem }, Val::OptionVal(o)) if inner.structural_eq(elem) => {
                        o.as_deref()
                    }
                    (Ty::AdtEnum(a), Val::AdtVal { variant, payload })
                        if opt_shape(inner, &a.variants) =>
                    {
                        match (*variant, payload.as_ref()) {
                            (1, p) if unpack1(p).is_some() => unpack1(p),
                            (0, Val::Tuple(vs)) if vs.is_empty() => None,
                            _ => return Err(ud("malformed Option variant")),
                        }
                    }
                    _ => return Err(sig()),
                };
                match ov {
                    Some(v) => {
                        self.check_try(inner, v)?;
                        Ok(adt1(0, v.clone()))
                    }
                    None => Ok(adt1(1, adt_val(0, Vec::new()))),
                }
            }
            (Op::FromResidualResult { ok, err }, rt, Val::AdtVal { variant: 1, payload }) => {
                let (Some(ev), Ty::AdtEnum(da)) = (unpack1(payload), dst) else {
                    return Err(sig());
                };
                req(is_rr(err, rt) && res_shape(ok, err, &da.variants))?;
                self.check_try(err, ev)?;
                Ok(adt1(1, ev.clone()))
            }
            (Op::FromResidualOption { inner }, rt, Val::AdtVal { variant: 0, payload }) if matches!(payload.as_ref(), Val::Tuple(vs) if vs.is_empty()) =>
            {
                req(is_or(rt))?;
                match dst {
                    Ty::Option { elem } if elem.structural_eq(inner) => Ok(Val::OptionVal(None)),
                    Ty::AdtEnum(a) if opt_shape(inner, &a.variants) => Ok(adt_val(0, Vec::new())),
                    _ => Err(sig()),
                }
            }
            _ => Err(sig()),
        }
    }

    fn eq_and_clone(&self, op: &Op, args: &[(Ty, Val)], dst: &Ty) -> Res<Val> {
        if let (Op::ScalarClone { ty }, [(a0, Val::Ptr(p))]) = (op, args) {
            let (Mut::Shared, pt) = as_ref(a0).ok_or_else(sig)? else { return Err(sig()) };
            let prim = matches!(ty, Ty::Bool | Ty::Char | Ty::Int(_));
            req(prim && ty.structural_eq(pt) && dst.structural_eq(ty))?;
            return self.load_ptr(ty, *p);
        }
        let [(a0, Val::Ptr(p1)), (a1, Val::Ptr(p2))] = args else { return Err(sig()) };
        let ((m1, t1), (m2, t2)) = (as_ref(a0).ok_or_else(sig)?, as_ref(a1).ok_or_else(sig)?);
        req(*dst == Ty::Bool)?;
        match op {
            Op::ArrayEq { elem, len } => {
                let aty = Ty::Array { elem: Box::new(elem.clone()), len: *len };
                req(t1.structural_eq(&aty)
                    && t2.structural_eq(&aty)
                    && is_array_eq_elem_supported(elem))?;
                ref_valid_in_mem(self.m, self.e, m1, &aty, &Val::Ptr(*p1))?;
                ref_valid_in_mem(self.m, self.e, m2, &aty, &Val::Ptr(*p2))?;
                let load = |p: PtrVal| match p.alloc_id {
                    None => decode_val(self.e, &aty, &[], true)?
                        .filter(|v| matches!(v, Val::Array(_)))
                        .ok_or_else(sig),
                    Some(_) => match self.load_ptr(&aty, p)? {
                        v @ Val::Array(_) => Ok(v),
                        _ => Err(sig()),
                    },
                };
                array_val_eq(&aty, &load(*p1)?, &load(*p2)?).map(Val::Bool)
            }
            Op::PartialEqNe { ty } => {
                req(ty.structural_eq(t1)
                    && ty.structural_eq(t2)
                    && is_array_eq_elem_supported(ty))?;
                ref_valid_in_mem(self.m, self.e, m1, ty, &Val::Ptr(*p1))?;
                ref_valid_in_mem(self.m, self.e, m2, ty, &Val::Ptr(*p2))?;
                let (v1, v2) = (self.load_ref_pointee(ty, *p1)?, self.load_ref_pointee(ty, *p2)?);
                array_val_eq(ty, &v1, &v2).map(|eq| Val::Bool(!eq))
            }
            Op::RefIntPartialEq { int_ty, is_ne } => {
                let ir = Ty::Ref { mutability: Mut::Shared, pointee: Box::new(Ty::Int(*int_ty)) };
                req(m1 == Mut::Shared
                    && m2 == Mut::Shared
                    && t1.structural_eq(&ir)
                    && t2.structural_eq(&ir))?;
                let (v1, v2) = (self.load_ref_int(*int_ty, *p1)?, self.load_ref_int(*int_ty, *p2)?);
                eval_bin_op(if *is_ne { BinOp::Ne } else { BinOp::Eq }, &v1, &v2)
            }
            Op::UnitPartialEq { is_ne } => {
                req(*t1 == Ty::Unit && *t2 == Ty::Unit)?;
                ref_valid_in_mem(self.m, self.e, m1, &Ty::Unit, &Val::Ptr(*p1))?;
                ref_valid_in_mem(self.m, self.e, m2, &Ty::Unit, &Val::Ptr(*p2))?;
                Ok(Val::Bool(!*is_ne))
            }
            _ => Err(sig()),
        }
    }
}

/// Try executing a memory-reading, memory-mutating, slice, equality, `Option`,
/// `Try`, or safe-panicking `CoreCallOp`. Returns `None` for pure, pre-existing
/// inline, and deferred heap ops (handled by `exec_core_call_op`).
pub(crate) fn try_exec_mem_core_call(
    m: &MemoryState,
    op: &Op,
    args: &[(Ty, Val)],
    dst: &Ty,
    e: TargetEndian,
) -> Option<CoreCallOutcome> {
    let ctx = Ctx { m, e };
    Some(match op {
        Op::SliceIndexRange { mutability, elem } => {
            CoreCallOutcome::of_opt(m, ctx.slice_index(*mutability, elem, args, dst, false))
        }
        Op::SliceIndexRangeFrom { mutability, elem } => {
            CoreCallOutcome::of_opt(m, ctx.slice_index(*mutability, elem, args, dst, true))
        }
        Op::SliceSplitAt { mutability, elem } => {
            CoreCallOutcome::of_opt(m, ctx.slice_split_at(*mutability, elem, args, dst))
        }
        Op::OptionUnwrap { inner } => CoreCallOutcome::of_opt(
            m,
            match args {
                [(Ty::Option { elem }, Val::OptionVal(opt))]
                    if inner.structural_eq(elem) && inner.structural_eq(dst) =>
                {
                    match opt {
                        Some(v) => refs_valid_in_mem(m, e, inner, v).map(|()| Some((**v).clone())),
                        None => Ok(None),
                    }
                }
                _ => Err(sig()),
            },
        ),
        Op::MemReplace { ty } => CoreCallOutcome::of_except(match args {
            [(a0, Val::Ptr(p)), (st, sv)]
                if matches!(as_ref(a0), Some((Mut::Mut, pt)) if ty.structural_eq(pt))
                    && ty.structural_eq(st)
                    && ty.structural_eq(dst) =>
            {
                ctx.mem_replace(ty, *p, sv)
            }
            _ => Err(sig()),
        }),
        Op::OptionTake { inner } => CoreCallOutcome::of_except(match args {
            [(a0, Val::Ptr(p))] => match as_ref(a0) {
                Some((Mut::Mut, pt @ Ty::Option { elem }))
                    if inner.structural_eq(elem) && dst.structural_eq(pt) =>
                {
                    ctx.mem_replace(pt, *p, &Val::OptionVal(None))
                }
                _ => Err(sig()),
            },
            _ => Err(sig()),
        }),
        Op::SliceGetUncheckedRange | Op::SliceGetUncheckedIndex | Op::SliceIsEmpty { .. } => {
            CoreCallOutcome::of_val(m, ctx.slice_misc(op, args, dst))
        }
        Op::OptionIsSome { .. }
        | Op::OptionIsNone { .. }
        | Op::TryBranchResult { .. }
        | Op::TryBranchOption { .. }
        | Op::FromResidualResult { .. }
        | Op::FromResidualOption { .. } => {
            CoreCallOutcome::of_val(m, ctx.option_and_try(op, args, dst))
        }
        Op::ScalarClone { .. }
        | Op::ArrayEq { .. }
        | Op::PartialEqNe { .. }
        | Op::RefIntPartialEq { .. }
        | Op::UnitPartialEq { .. } => CoreCallOutcome::of_val(m, ctx.eq_and_clone(op, args, dst)),
        _ => return None,
    })
}
