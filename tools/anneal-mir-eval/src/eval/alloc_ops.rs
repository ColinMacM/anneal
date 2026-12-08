// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Heap allocation contracts (`Box`) and `CastKind::BoxAsRef` aligned with
//! `Trusted.MirSemantics.AllocContracts` and `Trusted.MirSemantics.Step`.
//!
//! Unlike `AllocContracts.lean:64-78` (unbounded heap), concrete host
//! allocations above `MAX_HOST_ALLOC_BYTES` fail closed with
//! `FaultKind::Unsupported`.

use alloc::boxed::Box;

use super::{core_ops_mem::CoreCallOutcome, core_ops_pure::INVALID_CORE_CALL_SIG};
use crate::{
    ir::{CoreCallOp as Op, Mutability as Mut, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, box_pointee_valid_in_mem, dangling_aligned,
        encode_val, layout_of_ty, load_indirect, ref_valid_in_mem,
    },
    value::{
        AllocByte, FaultDetail, PtrVal, Val, check_val, is_owned_data_ty_v2,
        is_supported_v2_data_ty,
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
