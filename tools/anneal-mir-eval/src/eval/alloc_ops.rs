// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Heap allocation contracts (`Box`, recursive drop glue) and
//! `CastKind::BoxAsRef` aligned with `Trusted.MirSemantics.AllocContracts` and
//! `Trusted.MirSemantics.Step`.
//!
//! Unlike `AllocContracts.lean:64-78` (unbounded heap), concrete host
//! allocations above `MAX_HOST_ALLOC_BYTES` fail closed with
//! `FaultKind::Unsupported`.

use alloc::{boxed::Box, rc::Rc, vec, vec::Vec};

use super::{core_ops_mem::CoreCallOutcome, core_ops_pure::INVALID_CORE_CALL_SIG};
use crate::{
    ir::{CoreCallOp as Op, Mutability as Mut, StructTy, Ty},
    memory::{
        ISIZE_MAX_BYTES, MAX_HOST_DECODE_NODES, MemPlace, MemoryState, TargetEndian,
        box_pointee_valid_in_mem, dangling_aligned, encode_val, layout_of_ty, load_indirect,
        load_indirect_with_budget, owned_heap_buf_valid_in_mem, rec_resolve_v2, ref_valid_in_mem,
    },
    value::{
        AllocByte, FaultDetail, PtrVal, Val, check_val, is_owned_data_ty_v2,
        is_supported_v2_data_ty, ty_needs_drop_v2,
    },
};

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
