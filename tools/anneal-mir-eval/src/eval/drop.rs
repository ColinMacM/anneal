// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 `Terminator::Drop`, projected place drops, and handle-ref drops
//! aligned with `Trusted.MirSemantics.Step`.

use super::{
    LocalSlot, MoveTracker, ReadSlotVal,
    alloc_ops::{AllocCtx, drop_glue_v2},
    deinit_indirect_tracked, live_uninit_slot,
    proj_v2::{PlaceCtx, project_memory_layout_v2, project_memory_place_v2},
    promote_local_to_memory, read_place_v2,
};
use crate::{
    ir::{IntWidth, Mutability as Mut, Place, ProjectionElem, Ty},
    memory::{MemPlace, MemoryState, TargetEndian, layout_of_ty, load_indirect},
    value::{FaultDetail, PtrVal, UbClass, Val, is_supported_v2_local_ty, ty_needs_drop_v2},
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
        let (leaf_ty, sub_off) = project_memory_layout_v2(pt, rest)?;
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
        let pctx = PlaceCtx {
            tys: self.tys,
            locals: self.locals,
            moved: Some(self.moved.as_view()),
            mem: self.m,
            endian: self.e,
        };
        let resolved = pctx.resolve_index_projs(&place.projection)?;
        if resolved.iter().any(|p| matches!(p, ProjectionElem::Downcast { .. })) {
            let (leaf_ty, off) =
                project_memory_place_v2(self.m, self.e, mp.alloc_id, mp.offset, &lt, &resolved)?;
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
        self.drop_deref(&lt, pv, &resolved)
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
                    Some(Val::Ptr(pv)) => {
                        let pctx = PlaceCtx {
                            tys: self.tys,
                            locals: self.locals,
                            moved: Some(self.moved.as_view()),
                            mem: self.m,
                            endian: self.e,
                        };
                        let resolved = pctx.resolve_index_projs(rest)?;
                        self.drop_deref(pointee, pv, &resolved)
                    }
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
