// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 `Terminator::Drop`, projected place drops, and handle-ref drops
//! aligned with `Trusted.MirSemantics.Step`.

use alloc::vec::Vec;

use super::{
    LocalSlot, MoveTracker, ReadSlotVal,
    alloc_ops::{AllocCtx, drop_glue_v2},
    deinit_indirect_tracked, live_uninit_slot, promote_local_to_memory, read_place_v2,
};
use crate::{
    ir::{IntTy, IntWidth, Mutability as Mut, Place, ProjectionElem, StructTy, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, int_layout, layout_of_ty, load_indirect, unfold_rec_v2,
    },
    value::{
        FaultDetail, PtrVal, UbClass, Val, is_option_payload_supported_v2,
        is_supported_v2_local_ty, ty_needs_drop_v2,
    },
};

type Res<T> = Result<T, FaultDetail>;
fn unsup(m: &'static str) -> FaultDetail {
    FaultDetail::unsupported(m)
}
fn ud(m: &'static str) -> FaultDetail {
    FaultDetail::undefined(m)
}
fn req(ok: bool, m: &'static str) -> Res<()> {
    ok.then_some(()).ok_or_else(|| unsup(m))
}

/// Whether `local_id` is `&mut Vec<T>` or `&mut Box<P>`, whose `Drop(*r)`
/// routes through handle readers (`Trusted.MirSemantics.isDropHandleRefV2`).
pub fn is_drop_handle_ref_v2(body_locals: &[Ty], local_id: u32) -> bool {
    matches!(
        body_locals.get(local_id as usize),
        Some(Ty::Ref { mutability: Mut::Mut, pointee })
            if matches!(pointee.as_ref(), Ty::Vec { .. } | Ty::Box { .. })
    )
}

fn step_field(s: &StructTy, idx: usize, f_ty: &Ty) -> Res<(Ty, u64)> {
    let (Some(et), Some(&fo)) = (s.fields.get(idx), s.layout.field_offsets.get(idx)) else {
        return Err(unsup("struct field out of bounds"));
    };
    req(et.structural_eq(f_ty), "struct field projection type mismatch")?;
    Ok((et.clone(), fo as u64))
}

fn project_layout_v2(base_ty: &Ty, projs: &[ProjectionElem]) -> Res<(Ty, u64)> {
    let (mut cur, mut off) = (base_ty.clone(), 0u64);
    for elem in projs {
        let ProjectionElem::Field { field_idx, ty: f_ty } = elem else {
            return Err(unsup("unsupported projection in memory layout drop"));
        };
        let (next, add) = if let Some(ity) = cur.as_overflow_pair() {
            match *field_idx {
                0 if f_ty.structural_eq(&Ty::Int(ity)) => (Ty::Int(ity), 0),
                1 if *f_ty == Ty::Bool => (Ty::Bool, int_layout(ity.width).size),
                _ => return Err(unsup("invalid overflow pair field projection")),
            }
        } else {
            match &cur {
                Ty::Struct(s) => step_field(s, *field_idx as usize, f_ty)?,
                Ty::RecAdt { id, defn } => match unfold_rec_v2(*id, defn) {
                    Ty::Struct(s) => step_field(&s, *field_idx as usize, f_ty)?,
                    _ => return Err(unsup("field projection on non-struct RecAdt")),
                },
                Ty::RangeTo { elem } | Ty::RangeFrom { elem }
                    if elem.is_usize() && *field_idx == 0 && f_ty.is_usize() =>
                {
                    (Ty::Int(IntTy { width: IntWidth::Isize, signed: false }), 0)
                }
                _ => return Err(unsup("unsupported memory field projection base")),
            }
        };
        off = off.checked_add(add).ok_or_else(|| unsup("field offset overflow"))?;
        cur = next;
    }
    Ok((cur, off))
}

fn option_some_offset(inner: &Ty) -> Option<u64> {
    match inner {
        Ty::Ref { .. } | Ty::Box { .. } => Some(0),
        Ty::Vec { elem } => layout_of_ty(elem, true).filter(|l| l.size != 0).map(|_| 0),
        Ty::Bool | Ty::Unit => None,
        _ if is_option_payload_supported_v2(inner) => {
            layout_of_ty(inner, true).map(|l| 1u64 << l.align_log2)
        }
        _ => None,
    }
}

fn adt_variant_payload(ty: &Ty, vi: usize) -> Option<Ty> {
    match ty {
        Ty::AdtEnum(a) => a.variants.get(vi).cloned(),
        Ty::RecAdt { id, defn } => match unfold_rec_v2(*id, defn) {
            Ty::AdtEnum(a) => a.variants.get(vi).cloned(),
            _ => None,
        },
        _ => None,
    }
}

fn project_place_v2(
    m: &MemoryState,
    e: TargetEndian,
    aid: u64,
    mut base: u64,
    start_ty: &Ty,
    projs: &[ProjectionElem],
) -> Res<(Ty, u64)> {
    let (mut cur, mut pre, mut i) = (start_ty.clone(), Vec::new(), 0);
    while i < projs.len() {
        if let ProjectionElem::Downcast { variant_idx } = &projs[i]
            && let Some(ProjectionElem::Field { field_idx, ty: f_ty }) = projs.get(i + 1)
        {
            let (mid, off) = project_layout_v2(&cur, &pre)?;
            base = base.checked_add(off).ok_or_else(|| ud("projected offset overflow"))?;
            pre.clear();
            let mp = MemPlace { alloc_id: aid, offset: base };
            if let Ty::Option { elem: inner } = &mid {
                req(
                    *variant_idx == 1 && *field_idx == 0 && inner.structural_eq(f_ty),
                    "Option dc",
                )?;
                let so = option_some_offset(inner).ok_or_else(|| unsup("Option payload offset"))?;
                match load_indirect(m, e, &mid, mp, true)? {
                    Some(Val::OptionVal(Some(_))) => {
                        base = base.checked_add(so).ok_or_else(|| ud("Option offset overflow"))?;
                        cur = (**inner).clone();
                    }
                    Some(Val::OptionVal(None)) | None => return Err(ud("downcast on None/uninit")),
                    Some(_) => return Err(unsup("malformed Option value in downcast")),
                }
            } else {
                let vi = usize::try_from(*variant_idx).map_err(|_| unsup("variant overflow"))?;
                let pty = adt_variant_payload(&mid, vi).ok_or_else(|| unsup("AdtEnum downcast"))?;
                match load_indirect(m, e, &mid, mp, true)? {
                    Some(Val::AdtVal { variant: w, .. }) if w == vi => {
                        cur = pty;
                        pre.push(ProjectionElem::Field { field_idx: *field_idx, ty: f_ty.clone() });
                    }
                    Some(Val::AdtVal { .. }) | None => return Err(ud("inactive/uninit variant")),
                    Some(_) => return Err(unsup("malformed AdtEnum value in downcast")),
                }
            }
            i += 2;
            continue;
        }
        pre.push(projs[i].clone());
        i += 1;
    }
    let (leaf, off) = project_layout_v2(&cur, &pre)?;
    Ok((leaf, base.checked_add(off).ok_or_else(|| ud("projected offset overflow"))?))
}

struct DropCtx<'a, 'b> {
    tys: &'a [Ty],
    locals: &'a mut [LocalSlot],
    moved: &'a mut MoveTracker<'b>,
    m: &'a mut MemoryState,
    e: TargetEndian,
}

impl DropCtx<'_, '_> {
    fn read_mut_ref(&self, rty: &Ty, slot: &LocalSlot) -> Res<Option<Val>> {
        match slot {
            LocalSlot::Dead => {
                Err(FaultDetail::undefined_classified(UbClass::DeadLocalAccess, "drop dead ref"))
            }
            LocalSlot::PartialTuple { .. } => Err(FaultDetail::undefined_classified(
                UbClass::MoveDeinitLocalRead,
                "drop partial ref",
            )),
            LocalSlot::Immediate { val } => Ok(val.clone()),
            LocalSlot::Indirect { place } => load_indirect(self.m, self.e, rty, *place, true),
        }
    }

    fn drop_deref(&mut self, pt: &Ty, pv: PtrVal, rest: &[ProjectionElem]) -> Res<()> {
        let pt_lay = layout_of_ty(pt, true).ok_or_else(|| unsup("drop deref pointee layout"))?;
        let (leaf_ty, sub_off) = project_layout_v2(pt, rest)?;
        let aid = pv.alloc_id.ok_or_else(|| unsup("drop deref pointer lacks prov"))?;
        req(is_supported_v2_local_ty(&leaf_ty) && ty_needs_drop_v2(&leaf_ty), "drop deref leaf")?;
        let a = self.m.find(aid).ok_or_else(|| ud("drop deref unknown allocation"))?;
        if !a.live
            || a.mutability != Mut::Mut
            || !MemoryState::is_in_bounds(a, pv.offset_bytes, pt_lay.size)
            || !MemoryState::is_aligned(a, pv.offset_bytes, pt_lay.align_log2)
        {
            return Err(ud("drop deref target dead, immutable, misaligned, or oob"));
        }
        let off = pv.offset_bytes.checked_add(sub_off).ok_or_else(|| ud("drop offset overflow"))?;
        let leaf = MemPlace { alloc_id: aid, offset: off };
        let v = load_indirect(self.m, self.e, &leaf_ty, leaf, true)?
            .ok_or_else(|| unsup("dropping uninitialized deref leaf"))?;
        drop_glue_v2(self.m, self.e, &leaf_ty, &v)?;
        deinit_indirect_tracked(self.m, self.moved, &leaf_ty, leaf, true)
    }

    fn drop_local_place(&mut self, place: &Place) -> Res<()> {
        let (lt, mp) = promote_local_to_memory(
            self.tys,
            self.locals,
            self.moved,
            self.m,
            place.local,
            self.e,
        )?;
        req(mp.offset == 0, "drop local stack allocation has non-zero offset")?;
        if place.projection.iter().any(|p| matches!(p, ProjectionElem::Downcast { .. })) {
            let (leaf_ty, off) =
                project_place_v2(self.m, self.e, mp.alloc_id, mp.offset, &lt, &place.projection)?;
            req(
                is_supported_v2_local_ty(&leaf_ty) && ty_needs_drop_v2(&leaf_ty),
                "drop downcast leaf",
            )?;
            let leaf = MemPlace { alloc_id: mp.alloc_id, offset: off };
            let v = load_indirect(self.m, self.e, &leaf_ty, leaf, true)?
                .ok_or_else(|| unsup("dropping uninitialized downcast leaf"))?;
            return drop_glue_v2(self.m, self.e, &leaf_ty, &v);
        }
        let pv = PtrVal { alloc_id: Some(mp.alloc_id), offset_bytes: 0, width: IntWidth::Isize };
        self.drop_deref(&lt, pv, &place.projection)
    }

    fn drop_projected(&mut self, place: &Place) -> Res<()> {
        let idx = place.local as usize;
        match place.projection.as_slice() {
            [ProjectionElem::Deref, rest @ ..] => {
                let (Some(rty @ Ty::Ref { mutability: Mut::Mut, pointee }), Some(slot)) =
                    (self.tys.get(idx), self.locals.get(idx))
                else {
                    return Err(unsup("projected deref drop requires &mut local"));
                };
                match self.read_mut_ref(rty, slot)? {
                    None => Err(ud("dropping through uninitialized &mut reference")),
                    Some(Val::Ptr(pv)) => self.drop_deref(pointee, pv, rest),
                    Some(_) => Err(unsup("projected deref drop requires thin pointer")),
                }
            }
            [ProjectionElem::Field { .. }, ..]
                if matches!(
                    (self.tys.get(idx), self.locals.get(idx)),
                    (
                        Some(Ty::Tuple { .. }),
                        Some(LocalSlot::Immediate { .. } | LocalSlot::PartialTuple { .. })
                    )
                ) =>
            {
                let (f_ty, sv) = read_place_v2(
                    self.tys,
                    self.locals,
                    self.moved,
                    self.m,
                    true,
                    place.local,
                    &place.projection,
                    self.e,
                )?;
                let ReadSlotVal::Init(v) = sv else { return Err(unsup("uninit tuple field drop")) };
                req(
                    is_supported_v2_local_ty(&f_ty) && ty_needs_drop_v2(&f_ty),
                    "tuple field drop",
                )?;
                drop_glue_v2(self.m, self.e, &f_ty, &v)
            }
            [] => Err(unsup("drop_projected requires non-empty projection")),
            _ => self.drop_local_place(place),
        }
    }

    fn run(&mut self, place: &Place) -> Res<()> {
        let idx = place.local as usize;
        match place.projection.as_slice() {
            [] => {
                let (Some(ty), Some(slot)) = (self.tys.get(idx), self.locals.get(idx).cloned())
                else {
                    return Err(unsup("dropped local out of bounds"));
                };
                req(is_supported_v2_local_ty(ty), "dropped local outside Profile v2 fragment")?;
                match slot {
                    LocalSlot::Immediate { val } => {
                        if ty_needs_drop_v2(ty) {
                            let v = val.ok_or_else(|| unsup("dropping uninit local with glue"))?;
                            drop_glue_v2(self.m, self.e, ty, &v)?;
                        }
                        let next = live_uninit_slot(ty);
                        if matches!(next, LocalSlot::Immediate { val: None }) {
                            self.moved.mark_local(place.local);
                        }
                        self.locals[idx] = next;
                        Ok(())
                    }
                    LocalSlot::Indirect { place: mp } => {
                        if ty_needs_drop_v2(ty) {
                            let v = load_indirect(self.m, self.e, ty, mp, true)?
                                .ok_or_else(|| unsup("dropping uninit indirect local with glue"))?;
                            drop_glue_v2(self.m, self.e, ty, &v)?;
                        }
                        deinit_indirect_tracked(self.m, self.moved, ty, mp, true)?;
                        if layout_of_ty(ty, true).is_some_and(|l| l.size > 0) {
                            self.moved.mark_local(place.local);
                        }
                        Ok(())
                    }
                    _ => Err(unsup("cannot drop dead or partially moved local")),
                }
            }
            [ProjectionElem::Deref] if is_drop_handle_ref_v2(self.tys, place.local) => {
                let (Some(rty @ Ty::Ref { mutability: Mut::Mut, pointee }), Some(slot)) =
                    (self.tys.get(idx), self.locals.get(idx))
                else {
                    return Err(unsup("drop handle ref local mismatch"));
                };
                let Some(Val::Ptr(sp)) = self.read_mut_ref(rty, slot)? else {
                    return Err(ud("dropping through uninit or non-ptr handle ref"));
                };
                let v = match pointee.as_ref() {
                    Ty::Box { pointee: pt } => {
                        let (ptr, len) =
                            AllocCtx { m: self.m, e: self.e }.read_box(true, pt, sp)?;
                        Val::BoxPtr { ptr, len }
                    }
                    Ty::Vec { elem } => {
                        AllocCtx { m: self.m, e: self.e }.read_vec(true, elem, sp)?.to_val()
                    }
                    _ => return Err(unsup("drop handle ref requires Vec or Box pointee")),
                };
                let aid = sp.alloc_id.ok_or_else(|| ud("drop handle ref lacks prov"))?;
                drop_glue_v2(self.m, self.e, pointee, &v)?;
                let mp = MemPlace { alloc_id: aid, offset: sp.offset_bytes };
                deinit_indirect_tracked(self.m, self.moved, pointee, mp, true)
            }
            _ => self.drop_projected(place),
        }
    }
}

/// Evaluate `Terminator::Drop`, matching `Step.lean`'s `.drop` arm.
pub(super) fn eval_drop_terminator_v2(
    tys: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    m: &mut MemoryState,
    place: &Place,
    e: TargetEndian,
) -> Res<()> {
    DropCtx { tys, locals, moved, m, e }.run(place)
}
