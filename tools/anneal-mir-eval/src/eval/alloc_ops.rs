// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Heap allocation contracts (`Box`, `Vec`, and recursive drop glue) and
//! `CastKind::BoxAsRef` aligned with `Trusted.MirSemantics.AllocContracts` and
//! `Trusted.MirSemantics.Step`.
//!
//! Unlike `AllocContracts.lean:64-78` (unbounded heap), concrete host
//! allocations above `MAX_HOST_ALLOC_BYTES` fail closed with
//! `FaultKind::Unsupported`.

use alloc::{boxed::Box, rc::Rc, vec, vec::Vec};

use super::{core_ops_mem::CoreCallOutcome, core_ops_pure::INVALID_CORE_CALL_SIG};
use crate::{
    ir::{CoreCallOp as Op, IntWidth, Mutability as Mut, StructTy, Ty},
    memory::{
        ISIZE_MAX_BYTES, LayoutData, MAX_HOST_ALLOC_BYTES, MAX_HOST_DECODE_NODES, MemPlace,
        MemoryState, TargetEndian, box_pointee_valid_in_mem, dangling_aligned, encode_val,
        heap_buf_valid_in_mem, layout_of_ty, load_indirect, load_indirect_with_budget,
        owned_heap_buf_valid_in_mem, ptr_add_in_mem, rec_resolve_v2, ref_valid_in_mem,
        store_indirect,
    },
    value::{
        AllocByte, FaultDetail, PtrVal, Val, check_val, is_owned_data_ty_v2,
        is_supported_v2_data_ty, ty_needs_drop_v2,
    },
};

const U64_BOUND: u128 = 1u128 << 64;

type Res<T> = Result<T, FaultDetail>;
fn sig() -> FaultDetail {
    FaultDetail::unsupported(INVALID_CORE_CALL_SIG)
}
fn unsup(m: &'static str) -> FaultDetail {
    FaultDetail::unsupported(m)
}
fn ud(m: &'static str) -> FaultDetail {
    FaultDetail::undefined(m)
}
fn req(ok: bool) -> Res<()> {
    ok.then_some(()).ok_or_else(sig)
}
fn box_inner(pt: &Ty) -> &Ty {
    if let Ty::Slice { elem } = pt { elem } else { pt }
}
fn usize_arg(ty: &Ty, val: &Val) -> Res<u64> {
    match (ty, val) {
        (t, Val::Scalar(sv)) if t.is_usize() => Ok((sv.bits & IntWidth::Isize.mask()) as u64),
        _ => Err(sig()),
    }
}
fn unit_out(res: Res<MemoryState>) -> CoreCallOutcome {
    match res {
        Ok(m) => CoreCallOutcome::Ok(Val::Unit, m),
        Err(err) => CoreCallOutcome::Fault(err),
    }
}

#[derive(Clone)]
pub(super) struct VecModel {
    pub(super) elem: Ty,
    pub(super) ptr: PtrVal,
    pub(super) cap: u64,
    pub(super) len: u64,
}

impl VecModel {
    pub(super) fn to_val(&self) -> Val {
        Val::Vec { ptr: self.ptr, cap: self.cap, len: self.len }
    }
}

fn vec_grow_cap(elem_size: u64, cur_cap: u64, min_cap: u128) -> Option<u64> {
    if min_cap >= U64_BOUND {
        return None;
    }
    if elem_size == 0 {
        return (min_cap < u128::from(ISIZE_MAX_BYTES)).then_some(ISIZE_MAX_BYTES - 1);
    }
    if min_cap.saturating_mul(u128::from(elem_size)) >= u128::from(ISIZE_MAX_BYTES) {
        return None;
    }
    let min_nz: u128 = if elem_size == 1 {
        8
    } else if elem_size <= 1024 {
        4
    } else {
        1
    };
    let doubled = (u128::from(cur_cap) * 2).max(min_cap.max(min_nz));
    let bytes = doubled.saturating_mul(u128::from(elem_size));
    (bytes < u128::from(ISIZE_MAX_BYTES) && doubled < U64_BOUND).then_some(doubled as u64)
}

fn ensure_vec_capacity(
    m: &MemoryState,
    lay: LayoutData,
    v: &VecModel,
    min_cap: u128,
) -> Option<Res<(MemoryState, VecModel)>> {
    if min_cap < u128::from(v.len) {
        return Some(Err(ud("Vec min_cap smaller than len")));
    }
    if lay.size == 0 {
        return (min_cap < U64_BOUND).then(|| Ok((m.clone(), v.clone())));
    }
    if min_cap <= u128::from(v.cap) {
        return Some(Ok((m.clone(), v.clone())));
    }
    let new_cap = vec_grow_cap(lay.size, v.cap, min_cap)?;
    Some((|| {
        let copy_bytes = v.len * lay.size;
        let old_bytes = if copy_bytes == 0 {
            Vec::new()
        } else {
            let aid = v.ptr.alloc_id.ok_or_else(|| ud("Vec buffer missing prov"))?;
            m.read_bytes(
                MemPlace { alloc_id: aid, offset: v.ptr.offset_bytes },
                copy_bytes,
                lay.align_log2,
            )?
        };
        let mut next = m.clone();
        if v.cap > 0 {
            next.retire_heap_buffer(v.ptr)?;
        }
        let new_ptr = next.try_alloc_heap_buffer(new_cap * lay.size, lay.align_log2)?;
        if copy_bytes > 0 {
            let aid = new_ptr.alloc_id.ok_or_else(|| ud("fresh Vec buffer missing prov"))?;
            next.write_bytes(MemPlace { alloc_id: aid, offset: 0 }, lay.align_log2, &old_bytes)?;
        }
        Ok((next, VecModel { ptr: new_ptr, cap: new_cap, ..v.clone() }))
    })())
}

fn ptr_advance_elem(m: &MemoryState, elem_size: u64, p: PtrVal, count: u64) -> Res<PtrVal> {
    if elem_size == 0 { Ok(p) } else { ptr_add_in_mem(m, elem_size, p, count) }
}

fn write_vec_to_ref(m: &mut MemoryState, e: TargetEndian, sp: PtrVal, v: &VecModel) -> Res<()> {
    let aid = sp.alloc_id.ok_or_else(|| ud("Vec ref lacks provenance"))?;
    let vty = Ty::Vec { elem: Box::new(v.elem.clone()) };
    store_indirect(
        m,
        e,
        &vty,
        MemPlace { alloc_id: aid, offset: sp.offset_bytes },
        &v.to_val(),
        true,
    )
}

pub(super) fn alloc_and_write_heap(m: &mut MemoryState, al: u32, bs: &[AllocByte]) -> Res<PtrVal> {
    let p = m.try_alloc_heap_buffer(bs.len() as u64, al)?;
    let aid = p.alloc_id.ok_or_else(|| ud("fresh heap buffer missing prov"))?;
    m.write_bytes(MemPlace { alloc_id: aid, offset: 0 }, al, bs)?;
    Ok(p)
}

fn box_to_ref(
    m: &MemoryState,
    e: TargetEndian,
    rm: Mut,
    pt: &Ty,
    p: PtrVal,
    l: Option<u64>,
) -> Res<Val> {
    let rv = match (pt, l) {
        (Ty::Slice { .. }, Some(len)) => Val::SlicePtr { ptr: p, len },
        (inner, None) if !inner.is_unsized() => Val::Ptr(p),
        _ => return Err(unsup("Box pointee/metadata mismatch")),
    };
    ref_valid_in_mem(m, e, rm, pt, &rv)?;
    Ok(rv)
}

pub(super) struct AllocCtx<'a> {
    pub(super) m: &'a MemoryState,
    pub(super) e: TargetEndian,
}

impl AllocCtx<'_> {
    pub(super) fn vec_valid(
        &self,
        is_mut: bool,
        el: &Ty,
        p: PtrVal,
        cap: u64,
        len: u64,
    ) -> Res<()> {
        if !is_owned_data_ty_v2(el) {
            return Err(unsup("Vec element outside owned data fragment"));
        }
        if cap >= ISIZE_MAX_BYTES {
            return Err(ud("Vec capacity exceeds isize::MAX"));
        }
        owned_heap_buf_valid_in_mem(self.m, self.e, is_mut, el, p, cap, len)
    }

    pub(super) fn box_valid(&self, is_mut: bool, pt: &Ty, p: PtrVal, l: Option<u64>) -> Res<()> {
        if !is_owned_data_ty_v2(box_inner(pt)) {
            return Err(unsup("Box pointee outside owned data fragment"));
        }
        box_pointee_valid_in_mem(self.m, self.e, is_mut, pt, p, l)
    }

    pub(super) fn read_vec(&self, req_mut: bool, el: &Ty, sp: PtrVal) -> Res<VecModel> {
        if !is_owned_data_ty_v2(el) {
            return Err(unsup("Vec element outside owned data fragment"));
        }
        let rm = if req_mut { Mut::Mut } else { Mut::Shared };
        let vty = Ty::Vec { elem: Box::new(el.clone()) };
        ref_valid_in_mem(self.m, self.e, rm, &vty, &Val::Ptr(sp))?;
        let aid = sp.alloc_id.ok_or_else(|| ud("Vec ref lacks provenance"))?;
        let pl = MemPlace { alloc_id: aid, offset: sp.offset_bytes };
        match load_indirect(self.m, self.e, &vty, pl, true)? {
            Some(Val::Vec { ptr, cap, len }) => {
                self.vec_valid(req_mut, el, ptr, cap, len)?;
                Ok(VecModel { elem: el.clone(), ptr, cap, len })
            }
            _ => Err(ud("uninitialized or malformed Vec handle")),
        }
    }

    fn vec_new(&self, el: &Ty) -> Res<Val> {
        if !is_owned_data_ty_v2(el) {
            return Err(unsup("Vec::new element outside owned data fragment"));
        }
        let lay = layout_of_ty(el, true).ok_or_else(|| unsup("Vec::new layout"))?;
        Ok(Val::Vec { ptr: dangling_aligned(lay.align_log2), cap: 0, len: 0 })
    }

    fn vec_with_capacity(&self, el: &Ty, cap: u64) -> CoreCallOutcome {
        if !is_owned_data_ty_v2(el) {
            return CoreCallOutcome::Fault(unsup("Vec::with_capacity element unsupported"));
        }
        let Some(lay) = layout_of_ty(el, true) else {
            return CoreCallOutcome::Fault(unsup("Vec::with_capacity layout"));
        };
        let total = u128::from(cap) * u128::from(lay.size);
        if total >= u128::from(ISIZE_MAX_BYTES) {
            return CoreCallOutcome::Panicked;
        }
        if total == 0 {
            let v = Val::Vec { ptr: dangling_aligned(lay.align_log2), cap: 0, len: 0 };
            return CoreCallOutcome::Ok(v, self.m.clone());
        }
        let mut next = self.m.clone();
        match next.try_alloc_heap_buffer(total as u64, lay.align_log2) {
            Ok(ptr) => CoreCallOutcome::Ok(Val::Vec { ptr, cap, len: 0 }, next),
            Err(err) => CoreCallOutcome::Fault(err),
        }
    }

    fn vec_len(&self, el: &Ty, sp: PtrVal) -> Res<Val> {
        Ok(Val::usize_val(self.read_vec(false, el, sp)?.len))
    }

    fn vec_push(&self, el: &Ty, sp: PtrVal, val: &Val) -> CoreCallOutcome {
        if !check_val(val, el, true) {
            return CoreCallOutcome::Fault(unsup("Vec::push value type mismatch"));
        }
        let v = match self.read_vec(true, el, sp) {
            Ok(v) => v,
            Err(err) => return CoreCallOutcome::Fault(err),
        };
        let Some(lay) = layout_of_ty(el, true) else {
            return CoreCallOutcome::Fault(unsup("Vec::push layout"));
        };
        let bs = match encode_val(self.e, el, val, true) {
            Ok(bs) => bs,
            Err(err) => return CoreCallOutcome::Fault(err),
        };
        let new_len = u128::from(v.len) + 1;
        let (mut m1, mut v1) = match ensure_vec_capacity(self.m, lay, &v, new_len) {
            None => return CoreCallOutcome::Panicked,
            Some(Err(err)) => return CoreCallOutcome::Fault(err),
            Some(Ok(ok)) => ok,
        };
        unit_out((|| {
            if lay.size > 0 {
                let aid = v1.ptr.alloc_id.ok_or_else(|| ud("Vec::push buffer lacks prov"))?;
                let off = v1.ptr.offset_bytes + v1.len * lay.size;
                m1.write_bytes(MemPlace { alloc_id: aid, offset: off }, lay.align_log2, &bs)?;
            }
            v1.len = new_len as u64;
            write_vec_to_ref(&mut m1, self.e, sp, &v1)?;
            Ok(m1)
        })())
    }

    fn vec_reserve(&self, el: &Ty, sp: PtrVal, add: u64) -> CoreCallOutcome {
        let v = match self.read_vec(true, el, sp) {
            Ok(v) => v,
            Err(err) => return CoreCallOutcome::Fault(err),
        };
        let Some(lay) = layout_of_ty(el, true) else {
            return CoreCallOutcome::Fault(unsup("Vec::reserve layout"));
        };
        let min_cap = u128::from(v.len) + u128::from(add);
        if min_cap >= U64_BOUND {
            return CoreCallOutcome::Panicked;
        }
        let (mut m1, v1) = match ensure_vec_capacity(self.m, lay, &v, min_cap) {
            None => return CoreCallOutcome::Panicked,
            Some(Err(err)) => return CoreCallOutcome::Fault(err),
            Some(Ok(ok)) => ok,
        };
        unit_out(write_vec_to_ref(&mut m1, self.e, sp, &v1).map(|()| m1))
    }

    fn vec_resize(&self, el: &Ty, sp: PtrVal, new_len: u64, val: &Val) -> CoreCallOutcome {
        if !is_supported_v2_data_ty(el) || !check_val(val, el, true) {
            return CoreCallOutcome::Fault(unsup("Vec::resize requires plain data element"));
        }
        let v = match self.read_vec(true, el, sp) {
            Ok(v) => v,
            Err(err) => return CoreCallOutcome::Fault(err),
        };
        let Some(lay) = layout_of_ty(el, true) else {
            return CoreCallOutcome::Fault(unsup("Vec::resize layout"));
        };
        let bs = match encode_val(self.e, el, val, true) {
            Ok(bs) => bs,
            Err(err) => return CoreCallOutcome::Fault(err),
        };
        if new_len <= v.len {
            let mut m1 = self.m.clone();
            let v1 = VecModel { len: new_len, ..v };
            return unit_out(write_vec_to_ref(&mut m1, self.e, sp, &v1).map(|()| m1));
        }
        let (mut m1, mut v1) = match ensure_vec_capacity(self.m, lay, &v, u128::from(new_len)) {
            None => return CoreCallOutcome::Panicked,
            Some(Err(err)) => return CoreCallOutcome::Fault(err),
            Some(Ok(ok)) => ok,
        };
        unit_out((|| {
            if lay.size > 0 {
                let add = (new_len - v1.len) as usize;
                let fill_bytes = (add as u64).saturating_mul(lay.size);
                if fill_bytes > MAX_HOST_ALLOC_BYTES {
                    return Err(unsup("allocation exceeds evaluator host byte limit"));
                }
                let aid = v1.ptr.alloc_id.ok_or_else(|| ud("Vec::resize buffer lacks prov"))?;
                let off = v1.ptr.offset_bytes + v1.len * lay.size;
                let mut rep = Vec::with_capacity(add * bs.len());
                for _ in 0..add {
                    rep.extend_from_slice(&bs);
                }
                m1.write_bytes(MemPlace { alloc_id: aid, offset: off }, lay.align_log2, &rep)?;
            }
            v1.len = new_len;
            write_vec_to_ref(&mut m1, self.e, sp, &v1)?;
            Ok(m1)
        })())
    }

    fn vec_extend_from_slice(
        &self,
        el: &Ty,
        sp: PtrVal,
        src_p: PtrVal,
        src_len: u64,
    ) -> CoreCallOutcome {
        if !is_supported_v2_data_ty(el) {
            return CoreCallOutcome::Fault(unsup("Vec::extend_from_slice requires data elem"));
        }
        let v = match self.read_vec(true, el, sp) {
            Ok(v) => v,
            Err(err) => return CoreCallOutcome::Fault(err),
        };
        if let Err(err) = heap_buf_valid_in_mem(self.m, self.e, false, el, src_p, src_len, src_len)
        {
            return CoreCallOutcome::Fault(err);
        }
        let Some(lay) = layout_of_ty(el, true) else {
            return CoreCallOutcome::Fault(unsup("Vec::extend_from_slice layout"));
        };
        let new_len = u128::from(v.len) + u128::from(src_len);
        if new_len >= U64_BOUND {
            return CoreCallOutcome::Panicked;
        }
        let (mut m1, mut v1) = match ensure_vec_capacity(self.m, lay, &v, new_len) {
            None => return CoreCallOutcome::Panicked,
            Some(Err(err)) => return CoreCallOutcome::Fault(err),
            Some(Ok(ok)) => ok,
        };
        unit_out((|| {
            let src_bytes_len = src_len * lay.size;
            if src_bytes_len > 0 {
                let src_aid = src_p.alloc_id.ok_or_else(|| ud("extend src lacks prov"))?;
                let copied = m1.read_bytes(
                    MemPlace { alloc_id: src_aid, offset: src_p.offset_bytes },
                    src_bytes_len,
                    lay.align_log2,
                )?;
                let dst_aid = v1.ptr.alloc_id.ok_or_else(|| ud("extend dst lacks prov"))?;
                let dst_off = v1.ptr.offset_bytes + v1.len * lay.size;
                let (so, doff, n) = (
                    u128::from(src_p.offset_bytes),
                    u128::from(dst_off),
                    u128::from(src_bytes_len),
                );
                if src_aid == dst_aid && so < doff + n && doff < so + n {
                    return Err(ud("Vec::extend_from_slice overlapping ranges"));
                }
                m1.write_bytes(
                    MemPlace { alloc_id: dst_aid, offset: dst_off },
                    lay.align_log2,
                    &copied,
                )?;
            }
            v1.len = new_len as u64;
            write_vec_to_ref(&mut m1, self.e, sp, &v1)?;
            Ok(m1)
        })())
    }

    fn vec_index(&self, rm: Mut, el: &Ty, sp: PtrVal, idx: u64) -> CoreCallOutcome {
        let v = match self.read_vec(rm == Mut::Mut, el, sp) {
            Ok(v) => v,
            Err(err) => return CoreCallOutcome::Fault(err),
        };
        let Some(lay) = layout_of_ty(el, true) else {
            return CoreCallOutcome::Fault(unsup("Vec::index layout"));
        };
        if idx >= v.len {
            return CoreCallOutcome::Panicked;
        }
        CoreCallOutcome::of_val(
            self.m,
            (|| {
                let ep = ptr_advance_elem(self.m, lay.size, v.ptr, idx)?;
                let rv = Val::Ptr(ep);
                ref_valid_in_mem(self.m, self.e, rm, el, &rv)?;
                Ok(rv)
            })(),
        )
    }

    fn vec_deref(&self, rm: Mut, el: &Ty, sp: PtrVal) -> Res<Val> {
        let v = self.read_vec(rm == Mut::Mut, el, sp)?;
        let rv = Val::SlicePtr { ptr: v.ptr, len: v.len };
        let sty = Ty::Slice { elem: Box::new(el.clone()) };
        ref_valid_in_mem(self.m, self.e, rm, &sty, &rv)?;
        Ok(rv)
    }

    fn box_from_vec(&self, el: &Ty, p: PtrVal, cap: u64, len: u64) -> Res<(Val, MemoryState)> {
        self.vec_valid(true, el, p, cap, len)?;
        let lay = layout_of_ty(el, true).ok_or_else(|| unsup("Box::from(Vec) layout"))?;
        if lay.size == 0 || cap == len {
            return Ok((Val::BoxPtr { ptr: p, len: Some(len) }, self.m.clone()));
        }
        let byte_count = len * lay.size;
        let aid = p.alloc_id.ok_or_else(|| ud("Box::from(Vec) buffer lacks prov"))?;
        let copied = if byte_count == 0 {
            Vec::new()
        } else {
            self.m.read_bytes(
                MemPlace { alloc_id: aid, offset: p.offset_bytes },
                byte_count,
                lay.align_log2,
            )?
        };
        let mut next = self.m.clone();
        next.retire_heap_buffer(p)?;
        if byte_count == 0 {
            let dp = dangling_aligned(lay.align_log2);
            return Ok((Val::BoxPtr { ptr: dp, len: Some(len) }, next));
        }
        let new_ptr = alloc_and_write_heap(&mut next, lay.align_log2, &copied)?;
        Ok((Val::BoxPtr { ptr: new_ptr, len: Some(len) }, next))
    }

    pub(super) fn read_box(
        &self,
        req_mut: bool,
        pt: &Ty,
        sp: PtrVal,
    ) -> Res<(PtrVal, Option<u64>)> {
        let rm = if req_mut { Mut::Mut } else { Mut::Shared };
        let bty = Ty::Box { pointee: Box::new(pt.clone()) };
        ref_valid_in_mem(self.m, self.e, rm, &bty, &Val::Ptr(sp))?;
        let aid = sp.alloc_id.ok_or_else(|| ud("Box ref lacks provenance"))?;
        let pl = MemPlace { alloc_id: aid, offset: sp.offset_bytes };
        match load_indirect(self.m, self.e, &bty, pl, true)? {
            Some(Val::BoxPtr { ptr, len }) => {
                self.box_valid(req_mut, pt, ptr, len)?;
                Ok((ptr, len))
            }
            _ => Err(ud("uninitialized or malformed Box handle")),
        }
    }

    fn box_new(&self, pt: &Ty, val: &Val) -> Res<(Val, MemoryState)> {
        if pt.is_unsized() || !is_owned_data_ty_v2(pt) || !check_val(val, pt, true) {
            return Err(unsup("Box::new pointee or value unsupported"));
        }
        let lay = layout_of_ty(pt, true).ok_or_else(|| unsup("Box::new layout"))?;
        let bs = encode_val(self.e, pt, val, true)?;
        if lay.size == 0 {
            let p = dangling_aligned(lay.align_log2);
            return Ok((Val::BoxPtr { ptr: p, len: None }, self.m.clone()));
        }
        let mut next = self.m.clone();
        let ptr = alloc_and_write_heap(&mut next, lay.align_log2, &bs)?;
        Ok((Val::BoxPtr { ptr, len: None }, next))
    }

    fn box_deref(&self, rm: Mut, pt: &Ty, sp: PtrVal) -> Res<Val> {
        let (p, l) = self.read_box(rm == Mut::Mut, pt, sp)?;
        box_to_ref(self.m, self.e, rm, pt, p, l)
    }

    fn box_clone(&self, pt: &Ty, sp: PtrVal) -> Res<(Val, MemoryState)> {
        let (p, len) = self.read_box(false, pt, sp)?;
        let (lay, count) = match (pt, len) {
            (Ty::Slice { elem }, Some(n)) if is_supported_v2_data_ty(elem) => {
                (layout_of_ty(elem, true).ok_or_else(|| unsup("Box<[T]>::clone layout"))?, n)
            }
            (t, None) if !t.is_unsized() && is_supported_v2_data_ty(t) => {
                (layout_of_ty(t, true).ok_or_else(|| unsup("Box<T>::clone layout"))?, 1)
            }
            _ => return Err(unsup("Box::clone requires plain data pointee")),
        };
        let total = u128::from(count) * u128::from(lay.size);
        if total == 0 {
            let dp = dangling_aligned(lay.align_log2);
            return Ok((Val::BoxPtr { ptr: dp, len }, self.m.clone()));
        }
        let sz = u64::try_from(total).map_err(|_| ud("Box::clone byte size overflow"))?;
        let aid = p.alloc_id.ok_or_else(|| ud("Box::clone source lacks prov"))?;
        let copied = self.m.read_bytes(
            MemPlace { alloc_id: aid, offset: p.offset_bytes },
            sz,
            lay.align_log2,
        )?;
        let mut next = self.m.clone();
        let ptr = alloc_and_write_heap(&mut next, lay.align_log2, &copied)?;
        Ok((Val::BoxPtr { ptr, len }, next))
    }
}

/// Evaluate `CastKind::BoxAsRef` (`&*b`), matching `evalCastKindV2`.
pub(super) fn eval_box_as_ref_v2(
    m: &MemoryState,
    e: TargetEndian,
    dst: &Ty,
    src: &Ty,
    val: Val,
    cast: &Ty,
) -> Res<Val> {
    if !dst.structural_eq(cast) {
        return Err(unsup("BoxAsRef destination type mismatch"));
    }
    let (
        Ty::Box { pointee: pt },
        Val::BoxPtr { ptr: p, len },
        Ty::Ref { mutability: Mut::Shared, pointee: cpt },
    ) = (src, val, cast)
    else {
        return Err(unsup("BoxAsRef requires Box source and shared reference target"));
    };
    if !pt.structural_eq(cpt) {
        return Err(unsup("BoxAsRef pointee type mismatch"));
    }
    box_to_ref(m, e, Mut::Shared, pt, p, len)
}

enum DropTask {
    Glue {
        fuel: Option<usize>,
        sb: Option<(u32, Rc<Ty>)>,
        ty: Ty,
        val: Val,
    },
    LoadElem {
        fuel: Option<usize>,
        elem: Ty,
        aid: u64,
        base: u64,
        elem_size: u64,
        idx: u64,
        count: u64,
    },
    Retire(PtrVal),
}

fn push_heap_buf(
    work: &mut Vec<DropTask>,
    m: &mut MemoryState,
    fuel: Option<usize>,
    elem: Ty,
    ptr: PtrVal,
    elem_count: u64,
    alloc_count: u64,
) -> Res<()> {
    let lay = layout_of_ty(&elem, true).ok_or_else(|| unsup("heap elem layout"))?;
    let non_zero = u128::from(alloc_count) * u128::from(lay.size) != 0;
    if ty_needs_drop_v2(&elem) && elem_count > 0 {
        if lay.size == 0 {
            return Err(unsup("zero-sized element with drop glue"));
        }
        let aid = ptr.alloc_id.ok_or_else(|| ud("dropping owned elements without prov"))?;
        if non_zero {
            work.push(DropTask::Retire(ptr));
        }
        work.push(DropTask::LoadElem {
            fuel,
            elem,
            aid,
            base: ptr.offset_bytes,
            elem_size: lay.size,
            idx: 0,
            count: elem_count,
        });
        return Ok(());
    }
    if !non_zero {
        return Ok(());
    }
    if ptr.alloc_id.is_none() {
        return Err(ud("dropping non-empty heap buffer without prov"));
    }
    m.retire_heap_buffer(ptr)
}

/// Run the Profile v2 drop glue of `val : ty` against `mem`, matching
/// `Trusted.MirSemantics.dropGlueV2` up to `MAX_HOST_DECODE_NODES` (iterative
/// worklist avoids host call-stack overflow on deep `RecAdt` chains).
pub fn drop_glue_v2(mem: &mut MemoryState, endian: TargetEndian, ty: &Ty, val: &Val) -> Res<()> {
    let mut budget = MAX_HOST_DECODE_NODES;
    let mut work = vec![DropTask::Glue { fuel: None, sb: None, ty: ty.clone(), val: val.clone() }];
    while let Some(task) = work.pop() {
        match task {
            DropTask::Retire(ptr) => mem.retire_heap_buffer(ptr)?,
            DropTask::LoadElem { fuel, elem, aid, base, elem_size, idx, count } => {
                let offset = idx
                    .checked_mul(elem_size)
                    .and_then(|d| base.checked_add(d))
                    .ok_or_else(|| unsup("heap element offset overflow"))?;
                let pl = MemPlace { alloc_id: aid, offset };
                let v = load_indirect_with_budget(mem, endian, &elem, pl, true, &mut budget)?
                    .ok_or_else(|| ud("dropping uninitialized heap element"))?;
                let next = match fuel {
                    None => None,
                    Some(f) => Some(
                        f.checked_sub(1).ok_or_else(|| unsup("recursive drop fuel exhausted"))?,
                    ),
                };
                if idx + 1 < count {
                    work.push(DropTask::LoadElem {
                        fuel,
                        elem: elem.clone(),
                        aid,
                        base,
                        elem_size,
                        idx: idx + 1,
                        count,
                    });
                }
                work.push(DropTask::Glue { fuel: next, sb: None, ty: elem, val: v });
            }
            DropTask::Glue { fuel, sb, ty, val } => {
                let sb_ref = sb.as_ref().map(|(id, d)| (*id, d.as_ref()));
                match (ty, val) {
                    (Ty::RecAdt { id, defn }, v) => {
                        let f = fuel.unwrap_or(mem.allocations.len() + 1);
                        let rc = Rc::new(*defn);
                        work.push(DropTask::Glue {
                            fuel: Some(f),
                            sb: Some((id, Rc::clone(&rc))),
                            ty: (*rc).clone(),
                            val: v,
                        });
                    }
                    (Ty::Vec { elem }, Val::Vec { ptr, cap, len }) => {
                        let el = match fuel {
                            Some(_) => rec_resolve_v2(sb_ref, &elem)
                                .ok_or_else(|| unsup("unbound rec Vec"))?,
                            None => *elem,
                        };
                        AllocCtx { m: mem, e: endian }.vec_valid(true, &el, ptr, cap, len)?;
                        push_heap_buf(&mut work, mem, fuel, el, ptr, len, cap)?;
                    }
                    (Ty::Box { pointee }, Val::BoxPtr { ptr, len }) => {
                        let (el, cpt) = match (fuel, pointee.as_ref()) {
                            (Some(_), Ty::Slice { elem }) => {
                                let c = rec_resolve_v2(sb_ref, elem)
                                    .ok_or_else(|| unsup("unbound rec Box<[T]>"))?;
                                (c.clone(), Ty::Slice { elem: Box::new(c) })
                            }
                            (Some(_), pt) => {
                                let c = rec_resolve_v2(sb_ref, pt)
                                    .ok_or_else(|| unsup("unbound rec Box<T>"))?;
                                (c.clone(), c)
                            }
                            (None, pt) => (box_inner(pt).clone(), pt.clone()),
                        };
                        AllocCtx { m: mem, e: endian }.box_valid(true, &cpt, ptr, len)?;
                        let n = len.unwrap_or(1);
                        push_heap_buf(&mut work, mem, fuel, el, ptr, n, n)?;
                    }
                    (
                        Ty::Tuple { fields: ts } | Ty::Struct(StructTy { fields: ts, .. }),
                        Val::Tuple(vs),
                    ) => {
                        if ts.len() != vs.len() {
                            return Err(unsup("drop field count mismatch"));
                        }
                        for (t, v) in ts.into_iter().zip(vs).rev() {
                            work.push(DropTask::Glue { fuel, sb: sb.clone(), ty: t, val: v });
                        }
                    }
                    (Ty::Option { .. }, Val::OptionVal(None)) => {}
                    (Ty::Option { elem }, Val::OptionVal(Some(v))) => {
                        work.push(DropTask::Glue { fuel, sb, ty: *elem, val: *v });
                    }
                    (Ty::AdtEnum(a), Val::AdtVal { variant, payload }) => {
                        let vty = a
                            .variants
                            .into_iter()
                            .nth(variant)
                            .ok_or_else(|| unsup("drop variant oob"))?;
                        work.push(DropTask::Glue { fuel, sb, ty: vty, val: *payload });
                    }
                    (arr_ty @ Ty::Array { .. }, Val::Array(vs)) => {
                        if !ty_needs_drop_v2(&arr_ty) {
                            continue;
                        }
                        let Ty::Array { elem, len } = arr_ty else { continue };
                        if vs.len() as u64 != len {
                            return Err(unsup("drop array len mismatch"));
                        }
                        for v in vs.into_iter().rev() {
                            work.push(DropTask::Glue {
                                fuel,
                                sb: sb.clone(),
                                ty: (*elem).clone(),
                                val: v,
                            });
                        }
                    }
                    (Ty::RecSelf { .. }, _) => return Err(unsup("inline RecSelf in drop glue")),
                    (ty, _) => {
                        if ty_needs_drop_v2(&ty) {
                            return Err(unsup("drop value shape"));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Try executing an allocation `CoreCallOp`, matching
/// `Trusted.MirSemantics.execAllocCoreCallOutcome`.
pub(super) fn try_exec_alloc_core_call(
    m: &MemoryState,
    op: &Op,
    args: &[(Ty, Val)],
    dst: &Ty,
    e: TargetEndian,
) -> Option<CoreCallOutcome> {
    let ctx = AllocCtx { m, e };
    Some(match op {
        Op::VecNew { elem } => CoreCallOutcome::of_val(
            m,
            match args {
                [] => req(dst.structural_eq(&Ty::Vec { elem: Box::new(elem.clone()) }))
                    .and_then(|()| ctx.vec_new(elem)),
                _ => Err(sig()),
            },
        ),
        Op::VecWithCapacity { elem } => match args {
            [(ct, cv)] => match usize_arg(ct, cv).and_then(|c| {
                req(dst.structural_eq(&Ty::Vec { elem: Box::new(elem.clone()) })).map(|()| c)
            }) {
                Ok(cap) => ctx.vec_with_capacity(elem, cap),
                Err(err) => CoreCallOutcome::Fault(err),
            },
            _ => CoreCallOutcome::Fault(sig()),
        },
        Op::VecLen => CoreCallOutcome::of_val(
            m,
            match args {
                [(Ty::Ref { pointee: a, .. }, Val::Ptr(sp))] => match a.as_ref() {
                    Ty::Vec { elem } => req(dst.is_usize()).and_then(|()| ctx.vec_len(elem, *sp)),
                    _ => Err(sig()),
                },
                _ => Err(sig()),
            },
        ),
        Op::VecPush => match args {
            [(Ty::Ref { mutability: Mut::Mut, pointee: a }, Val::Ptr(sp)), (vt, v)] => {
                match a.as_ref() {
                    Ty::Vec { elem } if *dst == Ty::Unit && vt.structural_eq(elem) => {
                        ctx.vec_push(elem, *sp, v)
                    }
                    _ => CoreCallOutcome::Fault(sig()),
                }
            }
            _ => CoreCallOutcome::Fault(sig()),
        },
        Op::VecReserve => match args {
            [(Ty::Ref { mutability: Mut::Mut, pointee: a }, Val::Ptr(sp)), (at, av)] => {
                match (a.as_ref(), usize_arg(at, av)) {
                    (Ty::Vec { elem }, Ok(add)) if *dst == Ty::Unit => {
                        ctx.vec_reserve(elem, *sp, add)
                    }
                    _ => CoreCallOutcome::Fault(sig()),
                }
            }
            _ => CoreCallOutcome::Fault(sig()),
        },
        Op::VecResize => match args {
            [(Ty::Ref { mutability: Mut::Mut, pointee: a }, Val::Ptr(sp)), (lt, lv), (vt, v)] => {
                match (a.as_ref(), usize_arg(lt, lv)) {
                    (Ty::Vec { elem }, Ok(n)) if *dst == Ty::Unit && vt.structural_eq(elem) => {
                        ctx.vec_resize(elem, *sp, n, v)
                    }
                    _ => CoreCallOutcome::Fault(sig()),
                }
            }
            _ => CoreCallOutcome::Fault(sig()),
        },
        Op::VecExtendFromSlice => match args {
            [
                (Ty::Ref { mutability: Mut::Mut, pointee: a }, Val::Ptr(sp)),
                (Ty::Ref { pointee: sa, .. }, Val::SlicePtr { ptr: src_p, len: src_l }),
            ] => match (a.as_ref(), sa.as_ref()) {
                (Ty::Vec { elem }, Ty::Slice { elem: se })
                    if *dst == Ty::Unit && se.structural_eq(elem) =>
                {
                    ctx.vec_extend_from_slice(elem, *sp, *src_p, *src_l)
                }
                _ => CoreCallOutcome::Fault(sig()),
            },
            _ => CoreCallOutcome::Fault(sig()),
        },
        Op::VecIndex | Op::VecIndexMut => {
            let rm = if matches!(op, Op::VecIndexMut) { Mut::Mut } else { Mut::Shared };
            match args {
                [(Ty::Ref { mutability: im, pointee: a }, Val::Ptr(sp)), (it, iv)]
                    if rm == Mut::Shared || *im == Mut::Mut =>
                {
                    match (a.as_ref(), usize_arg(it, iv)) {
                        (Ty::Vec { elem }, Ok(idx))
                            if dst.structural_eq(&Ty::Ref {
                                mutability: rm,
                                pointee: elem.clone(),
                            }) =>
                        {
                            ctx.vec_index(rm, elem, *sp, idx)
                        }
                        _ => CoreCallOutcome::Fault(sig()),
                    }
                }
                _ => CoreCallOutcome::Fault(sig()),
            }
        }
        Op::VecDeref | Op::VecDerefMut => {
            let rm = if matches!(op, Op::VecDerefMut) { Mut::Mut } else { Mut::Shared };
            CoreCallOutcome::of_val(
                m,
                match args {
                    [(Ty::Ref { mutability: im, pointee: a }, Val::Ptr(sp))]
                        if rm == Mut::Shared || *im == Mut::Mut =>
                    {
                        match a.as_ref() {
                            Ty::Vec { elem } => {
                                let want = Ty::Ref {
                                    mutability: rm,
                                    pointee: Box::new(Ty::Slice { elem: elem.clone() }),
                                };
                                req(dst.structural_eq(&want))
                                    .and_then(|()| ctx.vec_deref(rm, elem, *sp))
                            }
                            _ => Err(sig()),
                        }
                    }
                    _ => Err(sig()),
                },
            )
        }
        Op::BoxFromVec => CoreCallOutcome::of_except(match args {
            [(Ty::Vec { elem }, Val::Vec { ptr, cap, len })] => {
                let want = Ty::Box { pointee: Box::new(Ty::Slice { elem: elem.clone() }) };
                req(dst.structural_eq(&want))
                    .and_then(|()| ctx.box_from_vec(elem, *ptr, *cap, *len))
            }
            _ => Err(sig()),
        }),
        Op::BoxNew { pointee } => CoreCallOutcome::of_except(match args {
            [(vt, v)] => {
                let want = Ty::Box { pointee: Box::new(pointee.clone()) };
                req(vt.structural_eq(pointee) && dst.structural_eq(&want))
                    .and_then(|()| ctx.box_new(pointee, v))
            }
            _ => Err(sig()),
        }),
        Op::BoxDeref | Op::BoxDerefMut => {
            let rm = if matches!(op, Op::BoxDerefMut) { Mut::Mut } else { Mut::Shared };
            CoreCallOutcome::of_val(
                m,
                match args {
                    [(Ty::Ref { mutability: im, pointee: a }, Val::Ptr(sp))]
                        if rm == Mut::Shared || *im == Mut::Mut =>
                    {
                        match a.as_ref() {
                            Ty::Box { pointee: pt } => {
                                let want = Ty::Ref { mutability: rm, pointee: pt.clone() };
                                req(dst.structural_eq(&want))
                                    .and_then(|()| ctx.box_deref(rm, pt, *sp))
                            }
                            _ => Err(sig()),
                        }
                    }
                    _ => Err(sig()),
                },
            )
        }
        Op::BoxClone => CoreCallOutcome::of_except(match args {
            [(Ty::Ref { pointee: a, .. }, Val::Ptr(sp))] => match a.as_ref() {
                Ty::Box { pointee: pt } => {
                    req(dst.structural_eq(a)).and_then(|()| ctx.box_clone(pt, *sp))
                }
                _ => Err(sig()),
            },
            _ => Err(sig()),
        }),
        _ => return None,
    })
}
