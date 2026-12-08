// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 `ProjectionElem::{Index, ConstantIndex}` bounds checks, slice and
//! array read projections, layout projections, and projected discriminants
//! aligned with `Trusted.MirSemantics.Step`.

use alloc::{boxed::Box, vec::Vec};

use super::{
    LocalSlot, MoveTracker, MoveView, PlaceDestV2, ReadSlotVal, layout_of_array_elem_v2,
    store_indirect_tracked, tuple_field_tys,
};
use crate::{
    ir::{AdtEnumTy, IntTy, IntWidth, Mutability, Place, ProjectionElem, StructTy, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, decode_val, encode_val, int_layout, layout_of_ty,
        load_indirect, offset_is_aligned, ptr_add_in_mem, ref_valid_in_mem, unfold_rec_v2,
    },
    value::{FaultDetail, FaultKind, PtrVal, UbClass, Val, is_option_payload_supported_v2},
};

type Res<T> = Result<T, FaultDetail>;
fn unsup(m: &'static str) -> FaultDetail {
    FaultDetail::unsupported(m)
}
fn ud(m: &'static str) -> FaultDetail {
    FaultDetail::undefined(m)
}
const fn usize_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
}
fn unfold_adt_enum(ty: &Ty) -> Option<Box<AdtEnumTy>> {
    match ty {
        Ty::AdtEnum(a) => Some(a.clone()),
        Ty::RecAdt { id, defn } => match unfold_rec_v2(*id, defn) {
            Ty::AdtEnum(a) => Some(a),
            _ => None,
        },
        _ => None,
    }
}

fn check_alloc_access(
    mem: &MemoryState,
    aid: u64,
    off: u64,
    size: u64,
    align_log2: u32,
    prefix: &str,
) -> Res<()> {
    let Some(a) = mem.find(aid) else {
        return Err(FaultDetail::undefined_classified(
            UbClass::DanglingOrUnknownAllocAccess,
            alloc::format!("{prefix} through pointer to unknown allocation"),
        ));
    };
    if !a.live {
        return Err(FaultDetail::undefined_classified(
            UbClass::DanglingOrUnknownAllocAccess,
            alloc::format!("{prefix} through dangling pointer"),
        ));
    }
    if !MemoryState::is_in_bounds(a, off, size) {
        return Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            alloc::format!("{prefix} base pointer out of allocation bounds"),
        ));
    }
    if !MemoryState::is_aligned(a, off, align_log2) {
        let cls = if align_log2 > a.align_log2 {
            UbClass::SymbolicAllocAlignment
        } else {
            UbClass::MisalignedMemoryAccess
        };
        return Err(FaultDetail::undefined_classified(
            cls,
            alloc::format!("misaligned base pointer in {prefix} projection"),
        ));
    }
    Ok(())
}

/// Read-only context for resolving Profile v2 projected places.
#[derive(Clone, Copy)]
pub(super) struct PlaceCtx<'a> {
    pub(super) tys: &'a [Ty],
    pub(super) locals: &'a [LocalSlot],
    pub(super) moved: Option<MoveView<'a>>,
    pub(super) mem: &'a MemoryState,
    pub(super) endian: TargetEndian,
}

impl PlaceCtx<'_> {
    fn uninit_loc(&self, lid: u32) -> UbClass {
        self.moved.map_or(UbClass::UninitLocalRead, |m| m.uninit_local(lid))
    }
    fn uninit_ind(&self, lid: u32, mp: MemPlace, ty: &Ty) -> UbClass {
        self.moved.map_or(UbClass::UninitMemoryRead, |m| m.uninit_indirect_local(lid, mp, ty, true))
    }
    fn uninit_deref(&self, mp: MemPlace, sz: u64) -> UbClass {
        self.moved.map_or(UbClass::UninitMemoryRead, |m| m.uninit_deref(mp, sz))
    }

    pub(super) fn read_slot_val(
        &self,
        lid: u32,
        ty: &Ty,
        slot: &LocalSlot,
        msg: &'static str,
    ) -> Res<Val> {
        match slot {
            LocalSlot::Dead => {
                Err(FaultDetail::undefined_classified(UbClass::DeadLocalAccess, msg))
            }
            LocalSlot::PartialTuple { .. } => {
                Err(FaultDetail::undefined_classified(UbClass::MoveDeinitLocalRead, msg))
            }
            LocalSlot::Immediate { val } => val
                .clone()
                .ok_or_else(|| FaultDetail::undefined_classified(self.uninit_loc(lid), msg)),
            LocalSlot::Indirect { place } => {
                load_indirect(self.mem, self.endian, ty, *place, true)?.ok_or_else(|| {
                    FaultDetail::undefined_classified(self.uninit_ind(lid, *place, ty), msg)
                })
            }
        }
    }

    /// Resolve every `ProjectionElem::Index` to `ConstantIndex`
    /// (`resolveIndexProjsV2`).
    pub(super) fn resolve_index_projs(&self, projs: &[ProjectionElem]) -> Res<Vec<ProjectionElem>> {
        resolve_index_projs_impl(*self, projs)
    }

    /// Copy out of an immediate or indirect local along resolved projections.
    pub(super) fn read_projected_local(
        &self,
        lid: u32,
        base_ty: &Ty,
        slot: &LocalSlot,
        projs: &[ProjectionElem],
        uninit_msg: &'static str,
    ) -> Res<(Ty, ReadSlotVal)> {
        match slot {
            LocalSlot::Dead => unreachable!("checked by caller"),
            LocalSlot::Immediate { val: None } => {
                Err(FaultDetail::undefined_classified(self.uninit_loc(lid), uninit_msg))
            }
            LocalSlot::Immediate { val: Some(v) } => {
                let (fty, fv) = project_val_field_v2(base_ty, v, projs)?;
                Ok((fty, ReadSlotVal::Init(fv)))
            }
            LocalSlot::Indirect { place } => {
                let (leaf_ty, off) = project_memory_place_v2(
                    self.mem,
                    self.endian,
                    place.alloc_id,
                    place.offset,
                    base_ty,
                    projs,
                )?;
                let mp = MemPlace { alloc_id: place.alloc_id, offset: off };
                let sv = match load_indirect(self.mem, self.endian, &leaf_ty, mp, true)? {
                    Some(v) => ReadSlotVal::Init(v),
                    None => ReadSlotVal::UninitMsg(self.uninit_ind(lid, mp, &leaf_ty), uninit_msg),
                };
                Ok((leaf_ty, sv))
            }
            LocalSlot::PartialTuple { .. } => unreachable!("handled by caller"),
        }
    }

    /// Read `(*p).rest`, including slice elements `(*p)[i].rest`
    /// (`readDerefProjectedV2`).
    pub(super) fn read_deref_projected(
        &self,
        is_ref: bool,
        lid: u32,
        base_ty: &Ty,
        pt: &Ty,
        slot: &LocalSlot,
        rest: &[ProjectionElem],
    ) -> Res<(Ty, ReadSlotVal)> {
        let map_unsup = |e: FaultDetail| {
            if e.kind == FaultKind::Unsupported {
                unsup("chained projection after Deref unsupported in Profile v2")
            } else {
                e
            }
        };
        if pt.is_unsized() {
            let Ty::Slice { elem } = pt else {
                return Err(unsup("chained projection after Deref unsupported in Profile v2"));
            };
            let Val::SlicePtr { ptr, len } = self.read_slot_val(lid, base_ty, slot, "slice ptr")?
            else {
                return Err(unsup("slice deref local does not hold wide pointer"));
            };
            let (leaf_ty, aid, off) = slice_elem_addr_v2(self.mem, elem, ptr, len, rest)?;
            let lay = layout_of_ty(&leaf_ty, true)
                .ok_or_else(|| unsup("projected slice leaf has no Profile v2 layout"))?;
            let mp = MemPlace { alloc_id: aid, offset: off };
            let sv = match load_indirect(self.mem, self.endian, &leaf_ty, mp, true)? {
                Some(v) => ReadSlotVal::Init(v),
                None => ReadSlotVal::Uninit(self.uninit_deref(mp, lay.size)),
            };
            return Ok((leaf_ty, sv));
        }
        let pt_lay = layout_of_array_elem_v2(pt)
            .ok_or_else(|| unsup("deref pointee has no Profile v2 layout"))?;
        let Val::Ptr(pv) = self.read_slot_val(lid, base_ty, slot, "deref pointer local")? else {
            return Err(unsup("deref operand local does not hold thin pointer"));
        };
        let (leaf_ty, sub_off, via_dc) = match project_memory_layout_v2(pt, rest) {
            Ok((lt, so)) => (lt, so, false),
            Err(err) => {
                let Some(aid) = pv.alloc_id else { return Err(map_unsup(err)) };
                let (lt, abs) =
                    project_memory_place_v2(self.mem, self.endian, aid, pv.offset_bytes, pt, rest)
                        .map_err(map_unsup)?;
                (lt, abs - pv.offset_bytes, true)
            }
        };
        let leaf_lay = layout_of_ty(&leaf_ty, true)
            .ok_or_else(|| unsup("projected deref leaf has no Profile v2 layout"))?;
        let Some(aid) = pv.alloc_id else {
            let Some(addr) = pv.offset_bytes.checked_add(sub_off) else {
                return Err(FaultDetail::undefined_classified(
                    UbClass::OutOfBoundsMemoryAccess,
                    "projected deref address overflow",
                ));
            };
            if !offset_is_aligned(pv.offset_bytes, pt_lay.align_log2) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::MisalignedMemoryAccess,
                    "misaligned projected deref of provenance-free pointer",
                ));
            }
            if is_ref && (pv.offset_bytes == 0 || pt_lay.size > 0) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::NullOrNoProvPtrAccess,
                    "projected deref of invalid provenance-free reference",
                ));
            }
            if sub_off > 0 || addr == 0 || leaf_lay.size > 0 {
                let class = if addr == 0 && leaf_lay.size == 0 {
                    UbClass::ZstNullRawPtrDeref
                } else {
                    UbClass::NullOrNoProvPtrAccess
                };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "projected deref of provenance-free pointer",
                ));
            }
            let sv = decode_val(self.endian, &leaf_ty, &[], true)?
                .map_or(ReadSlotVal::Uninit(UbClass::UninitMemoryRead), ReadSlotVal::Init);
            return Ok((leaf_ty, sv));
        };
        let Some(a) = self.mem.find(aid) else {
            return Err(FaultDetail::undefined_classified(
                UbClass::DanglingOrUnknownAllocAccess,
                "projected deref of unknown allocation",
            ));
        };
        if !MemoryState::is_aligned(a, pv.offset_bytes, pt_lay.align_log2) {
            let class = if pt_lay.align_log2 > a.align_log2 {
                UbClass::SymbolicAllocAlignment
            } else {
                UbClass::MisalignedMemoryAccess
            };
            return Err(FaultDetail::undefined_classified(
                class,
                "misaligned base pointer in projected deref",
            ));
        }
        if is_ref {
            if !a.live {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DanglingOrUnknownAllocAccess,
                    "projected deref of dangling reference",
                ));
            }
            if !MemoryState::is_in_bounds(a, pv.offset_bytes, pt_lay.size) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::OutOfBoundsMemoryAccess,
                    "projected deref base reference out of bounds",
                ));
            }
        } else {
            if (leaf_lay.size > 0 || sub_off > 0) && !a.live {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DanglingOrUnknownAllocAccess,
                    "projected deref of dangling raw pointer",
                ));
            }
            if sub_off > 0 {
                let in_b = if via_dc {
                    pv.offset_bytes.checked_add(sub_off).is_some_and(|leaf_off| {
                        MemoryState::is_in_bounds(a, leaf_off, leaf_lay.size)
                    })
                } else {
                    sub_off
                        .checked_add(leaf_lay.size)
                        .is_some_and(|s| MemoryState::is_in_bounds(a, pv.offset_bytes, s))
                };
                if !in_b {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "projected raw pointer offset out of bounds",
                    ));
                }
            }
        }
        let off = pv.offset_bytes.checked_add(sub_off).ok_or_else(|| {
            FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "projected deref leaf offset overflow",
            )
        })?;
        let mp = MemPlace { alloc_id: aid, offset: off };
        let sv = match load_indirect(self.mem, self.endian, &leaf_ty, mp, true)? {
            Some(v) => ReadSlotVal::Init(v),
            None => ReadSlotVal::Uninit(self.uninit_deref(mp, leaf_lay.size)),
        };
        Ok((leaf_ty, sv))
    }

    /// Resolve `[ProjectionElem::Deref, rest @ ..]` destination place.
    pub(super) fn resolve_projected_dest(
        &self,
        local: u32,
        projs: &[ProjectionElem],
        dst_ty: &Ty,
    ) -> Res<PlaceDestV2> {
        let [ProjectionElem::Deref, rest @ ..] = projs else {
            return Err(unsup("unsupported destination place projection in Profile v2"));
        };
        let (Some(ptr_ty), Some(slot)) =
            (self.tys.get(local as usize), self.locals.get(local as usize))
        else {
            return Err(unsup("deref destination local out of bounds"));
        };
        if matches!(slot, LocalSlot::Dead) {
            return Err(FaultDetail::undefined_classified(
                UbClass::DeadLocalAccess,
                "deref destination pointer local is storage-dead",
            ));
        }
        let (ptr_mut, pointee) = match ptr_ty {
            Ty::Ref { mutability, pointee } | Ty::RawPtr { mutability, pointee } => {
                (*mutability, pointee.as_ref())
            }
            _ => return Err(unsup("deref destination requires pointer or reference local")),
        };
        let resolved_rest = self.resolve_index_projs(rest)?;
        if ptr_mut != Mutability::Mut {
            return Err(ud("store through shared reference or *const pointer"));
        }
        if pointee.is_unsized() {
            let Ty::Slice { elem } = pointee else {
                return Err(unsup("unsupported unsized deref destination"));
            };
            let Val::SlicePtr { ptr, len } =
                self.read_slot_val(local, ptr_ty, slot, "deref destination")?
            else {
                return Err(unsup("deref slice destination slot does not hold slice pointer"));
            };
            let (leaf_ty, alloc_id, offset) =
                slice_elem_addr_v2(self.mem, elem, ptr, len, &resolved_rest)?;
            if !leaf_ty.structural_eq(dst_ty) {
                return Err(unsup("deref slice destination leaf type mismatch"));
            }
            Ok(PlaceDestV2::DerefSlice { leaf_ty, alloc_id, offset })
        } else {
            let pt_lay =
                layout_of_ty(pointee, true).ok_or_else(|| unsup("deref pointee has no layout"))?;
            let (leaf_ty, sub_off) = project_memory_layout_v2(pointee, &resolved_rest)?;
            if !leaf_ty.structural_eq(dst_ty) {
                return Err(unsup("deref projected destination leaf type mismatch"));
            }
            let Val::Ptr(pv) = self.read_slot_val(local, ptr_ty, slot, "deref destination")? else {
                return Err(unsup("deref destination slot does not hold thin ptr"));
            };
            Ok(PlaceDestV2::DerefProjected { pt_lay, leaf_ty, sub_off, pv })
        }
    }
}

/// Bounds-checked index offset for `ProjectionElem::ConstantIndex`, matching
/// `Trusted.MirSemantics.constantIndexOffset` (`Step/PlacesV2.lean`).
pub(super) fn constant_index_offset(
    len: u64,
    offset: u64,
    min_length: u64,
    from_end: bool,
) -> Res<u64> {
    if len < min_length {
        return Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "constant index min_length exceeds length",
        ));
    }
    if from_end {
        if offset == 0 || offset > len {
            Err(FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "constant index from_end out of bounds",
            ))
        } else {
            Ok(len - offset)
        }
    } else if offset >= len {
        Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "constant index out of bounds",
        ))
    } else {
        Ok(offset)
    }
}

/// Bounds-checked `(start_idx, sub_len)` for `ProjectionElem::Subslice`,
/// matching `Trusted.MirSemantics.subsliceRange` (`Step/PlacesV2.lean`).
pub(super) fn subslice_range(
    len: u64,
    from: u64,
    to: u64,
    from_end: bool,
) -> Result<(u64, u64), FaultDetail> {
    if from_end {
        let Some(sum) = from.checked_add(to) else {
            return Err(FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "subslice from_end sum overflow",
            ));
        };
        if sum > len {
            Err(FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "subslice from_end out of bounds",
            ))
        } else {
            Ok((from, len - sum))
        }
    } else if from > to || to > len {
        Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "subslice out of bounds",
        ))
    } else {
        Ok((from, to - from))
    }
}

/// Step a dereferenced slice wide pointer `(ptr, len)` along a chain of
/// `Subslice` projections, matching `Trusted.MirSemantics.sliceSubslicePtrV2`.
pub(super) fn slice_subslice_ptr_v2(
    mem: &MemoryState,
    elem_ty: &Ty,
    ptr: PtrVal,
    len: u64,
    projs: &[ProjectionElem],
) -> Result<(PtrVal, u64), FaultDetail> {
    let mut cur_ptr = ptr;
    let mut cur_len = len;
    for elem in projs {
        let ProjectionElem::Subslice { from, to, from_end } = elem else {
            return Err(FaultDetail::unsupported(
                "unsupported non-Subslice projection in slice subslice chain",
            ));
        };
        let Some(elem_lay) = layout_of_array_elem_v2(elem_ty) else {
            return Err(FaultDetail::unsupported("slice element has no Profile v2 layout"));
        };
        let (start_idx, sub_len) = subslice_range(cur_len, *from, *to, *from_end)?;
        cur_ptr = ptr_add_in_mem(mem, elem_lay.size, cur_ptr, start_idx)?;
        cur_len = sub_len;
    }
    Ok((cur_ptr, cur_len))
}

/// Read the `usize` index local of `ProjectionElem::Index`, matching
/// `Trusted.MirSemantics.readIndexLocalV2` (`Step/PlacesV2.lean`).
fn read_index_local_v2(ctx: PlaceCtx<'_>, local_id: u32) -> Res<u64> {
    let idx = local_id as usize;
    let (Some(ty), Some(slot)) = (ctx.tys.get(idx), ctx.locals.get(idx)) else {
        return Err(unsup("Index projection local out of bounds"));
    };
    if !ty.is_usize() {
        return Err(unsup("Index projection local must have type usize"));
    }
    match ctx.read_slot_val(
        local_id,
        ty,
        slot,
        "Index local is dead, uninitialized, or partially moved",
    )? {
        Val::Scalar(sv) if sv.width == IntWidth::Isize && !sv.signed => {
            Ok(sv.truncated_bits() as u64)
        }
        _ => Err(unsup("Index projection local does not hold usize")),
    }
}

fn resolve_index_projs_impl(
    ctx: PlaceCtx<'_>,
    projs: &[ProjectionElem],
) -> Res<Vec<ProjectionElem>> {
    projs
        .iter()
        .map(|elem| match elem {
            ProjectionElem::Index { local } => {
                let i = read_index_local_v2(ctx, *local)?;
                let Some(min_length) = i.checked_add(1) else {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "slice/array index usize::MAX out of bounds",
                    ));
                };
                Ok(ProjectionElem::ConstantIndex { offset: i, min_length, from_end: false })
            }
            other => Ok(other.clone()),
        })
        .collect()
}

fn step_field(s: &StructTy, idx: usize, f_ty: &Ty) -> Res<(Ty, u64)> {
    let (Some(et), Some(&fo)) = (s.fields.get(idx), s.layout.field_offsets.get(idx)) else {
        return Err(unsup("struct field out of bounds"));
    };
    if !et.structural_eq(f_ty) {
        return Err(unsup("struct field projection type mismatch"));
    }
    Ok((et.clone(), fo as u64))
}

/// Project a memory-backed `Ty` along `.field` and `.constantIndex` steps
/// (`projectMemoryLayoutV2`).
pub(super) fn project_memory_layout_v2(base_ty: &Ty, projs: &[ProjectionElem]) -> Res<(Ty, u64)> {
    let (mut cur, mut off) = (base_ty.clone(), 0u64);
    for elem in projs {
        let (next, add) = match elem {
            ProjectionElem::Field { field_idx, ty: f_ty } => {
                if let Some(ity) = cur.as_overflow_pair() {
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
                            (usize_ty(), 0)
                        }
                        _ => return Err(unsup("unsupported memory layout projection")),
                    }
                }
            }
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                let Ty::Array { elem, len } = &cur else {
                    return Err(unsup("unsupported place projection element"));
                };
                let elay = layout_of_array_elem_v2(elem)
                    .ok_or_else(|| unsup("array element has no Profile v2 layout"))?;
                let idx = constant_index_offset(*len, *offset, *min_length, *from_end)?;
                let delta = idx.checked_mul(elay.size).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array element byte offset overflow",
                    )
                })?;
                ((**elem).clone(), delta)
            }
            ProjectionElem::Subslice { from, to, from_end } => {
                let Ty::Array { elem, len } = &cur else {
                    return Err(unsup("unsupported memory layout projection"));
                };
                let elay = layout_of_array_elem_v2(elem)
                    .ok_or_else(|| unsup("array element has no Profile v2 layout"))?;
                let (start_idx, sub_len) = subslice_range(*len, *from, *to, *from_end)?;
                let delta = start_idx.checked_mul(elay.size).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array subslice byte offset overflow",
                    )
                })?;
                (Ty::Array { elem: elem.clone(), len: sub_len }, delta)
            }
            _ => return Err(unsup("unsupported memory layout projection")),
        };
        off = off.checked_add(add).ok_or_else(|| {
            FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "projected byte offset overflow",
            )
        })?;
        cur = next;
    }
    Ok((cur, off))
}

/// Resolve the element place `(*p)[i].rest` of a slice `[elem]` addressed by
/// `(ptr, len)` after `resolve_index_projs_v2`, matching
/// `Trusted.MirSemantics.sliceElemAddrV2` (`Step/PlacesV2.lean`).
pub(super) fn slice_elem_addr_v2(
    mem: &MemoryState,
    elem_ty: &Ty,
    ptr: PtrVal,
    len: u64,
    rest: &[ProjectionElem],
) -> Res<(Ty, u64, u64)> {
    let mut cur_ptr = ptr;
    let mut cur_len = len;
    let mut cur_rest = rest;
    while let [ProjectionElem::Subslice { from, to, from_end }, tail @ ..] = cur_rest {
        let elem_lay = layout_of_array_elem_v2(elem_ty)
            .ok_or_else(|| unsup("slice element has no Profile v2 layout"))?;
        let (start_idx, sub_len) = subslice_range(cur_len, *from, *to, *from_end)?;
        cur_ptr = ptr_add_in_mem(mem, elem_lay.size, cur_ptr, start_idx)?;
        cur_len = sub_len;
        cur_rest = tail;
    }
    let [ProjectionElem::ConstantIndex { offset, min_length, from_end }, tail @ ..] = cur_rest
    else {
        return Err(unsup("slice deref requires leading Index or ConstantIndex"));
    };
    let elem_lay = layout_of_array_elem_v2(elem_ty)
        .ok_or_else(|| unsup("slice element has no Profile v2 layout"))?;
    let idx = constant_index_offset(cur_len, *offset, *min_length, *from_end)?;
    let (leaf_ty, sub_off) = project_memory_layout_v2(elem_ty, tail)?;
    let aid = cur_ptr
        .alloc_id
        .ok_or_else(|| unsup("provenance-free slice element projection unsupported"))?;
    let Some(alloc) = mem.find(aid) else {
        return Err(FaultDetail::undefined_classified(
            UbClass::DanglingOrUnknownAllocAccess,
            "slice element projection on unknown allocation",
        ));
    };
    let elem_delta = idx.checked_mul(elem_lay.size).ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "slice element byte offset overflow",
        )
    })?;
    let elem_off = cur_ptr.offset_bytes.checked_add(elem_delta).ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "slice element byte offset overflow",
        )
    })?;
    if !alloc.live {
        return Err(FaultDetail::undefined_classified(
            UbClass::DanglingOrUnknownAllocAccess,
            "slice element projection on dangling allocation",
        ));
    }
    if !MemoryState::is_in_bounds(alloc, elem_off, elem_lay.size) {
        return Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "slice element projection out of allocation bounds",
        ));
    }
    if !MemoryState::is_aligned(alloc, elem_off, elem_lay.align_log2) {
        let class = if elem_lay.align_log2 > alloc.align_log2 {
            UbClass::SymbolicAllocAlignment
        } else {
            UbClass::MisalignedMemoryAccess
        };
        return Err(FaultDetail::undefined_classified(
            class,
            "misaligned slice element projection",
        ));
    }
    let leaf_off = elem_off.checked_add(sub_off).ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "slice element leaf offset overflow",
        )
    })?;
    Ok((leaf_ty, aid, leaf_off))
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

fn step_field_ty(cur: &Ty, idx: usize, f_ty: &Ty) -> Res<Ty> {
    if let Some(ts) = tuple_field_tys(cur) {
        let et = ts.get(idx).ok_or_else(|| unsup("tuple field index out of bounds"))?;
        return if et.structural_eq(f_ty) {
            Ok(et.clone())
        } else {
            Err(unsup("tuple field projection type mismatch"))
        };
    }
    match cur {
        Ty::Struct(s) => {
            let et = s.fields.get(idx).ok_or_else(|| unsup("struct field index out of bounds"))?;
            if et.structural_eq(f_ty) {
                Ok(et.clone())
            } else {
                Err(unsup("struct field mismatch"))
            }
        }
        Ty::RecAdt { id, defn } => match unfold_rec_v2(*id, defn) {
            Ty::Struct(s) => step_field_ty(&Ty::Struct(s), idx, f_ty),
            _ => Err(unsup("field projection on non-struct RecAdt")),
        },
        Ty::RangeTo { elem } | Ty::RangeFrom { elem }
            if elem.is_usize() && idx == 0 && f_ty.is_usize() =>
        {
            Ok(usize_ty())
        }
        Ty::Range { elem } if elem.is_usize() && idx < 2 && f_ty.is_usize() => Ok(usize_ty()),
        _ => Err(unsup("field projection on non-tuple/range value")),
    }
}

fn project_one_elem_v2(ty: &Ty, v: &Val, proj: &ProjectionElem, step_idx: usize) -> Res<(Ty, Val)> {
    let bad = || {
        unsup(if step_idx == 0 {
            "unsupported place projection element"
        } else {
            "unsupported nested projection element"
        })
    };
    match proj {
        ProjectionElem::Field { field_idx, ty: f_ty } => {
            let idx = *field_idx as usize;
            let et = step_field_ty(ty, idx, f_ty)?;
            let ev = match (ty, v) {
                (
                    Ty::Tuple { .. } | Ty::OverflowPair(_) | Ty::Struct(_) | Ty::RecAdt { .. },
                    Val::Tuple(vs),
                ) => vs.get(idx).cloned().ok_or_else(|| unsup("field index out of bounds"))?,
                (Ty::RangeTo { .. }, Val::RangeTo(e)) => Val::usize_val(*e),
                (Ty::RangeFrom { .. }, Val::RangeFrom(s)) => Val::usize_val(*s),
                (Ty::Range { .. }, Val::Range { start, end }) => {
                    Val::usize_val(if idx == 0 { *start } else { *end })
                }
                _ => return Err(unsup("field projection on non-tuple/range value")),
            };
            Ok((et, ev))
        }
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            let (Ty::Array { elem, len }, Val::Array(vs)) = (ty, v) else { return Err(bad()) };
            if vs.len() as u64 != *len {
                return Err(unsup("array value length disagrees with type"));
            }
            let idx = constant_index_offset(*len, *offset, *min_length, *from_end)?;
            let ev = usize::try_from(idx)
                .ok()
                .and_then(|i| vs.get(i))
                .ok_or_else(|| ud("ConstantIndex array element out of bounds"))?;
            Ok(((**elem).clone(), ev.clone()))
        }
        _ => Err(bad()),
    }
}

/// Project tuple, struct, range, `Option`, payload enum, or fixed-size array
/// elements through an immediate `Val` (`projectValFieldV2`).
pub(super) fn project_val_field_v2(
    base_ty: &Ty,
    val: &Val,
    projs: &[ProjectionElem],
) -> Res<(Ty, Val)> {
    let (mut cur_ty, mut cur_val, mut i) = (base_ty.clone(), val.clone(), 0);
    while i < projs.len() {
        if let ProjectionElem::Downcast { variant_idx } = &projs[i] {
            let Some(f @ ProjectionElem::Field { field_idx, ty: f_ty }) = projs.get(i + 1) else {
                return Err(unsup("Downcast must be followed by field projection"));
            };
            match (&cur_ty, &cur_val) {
                (Ty::Option { elem: inner }, Val::OptionVal(opt)) => {
                    if *variant_idx != 1 || *field_idx != 0 || !inner.structural_eq(f_ty) {
                        return Err(unsup("Option payload projection mismatch"));
                    }
                    let Some(p) = opt else {
                        let cls = if **inner == Ty::Unit {
                            UbClass::ZstOptionNonePayloadRead
                        } else {
                            UbClass::InactiveOptionPayloadRead
                        };
                        return Err(FaultDetail::undefined_classified(
                            cls,
                            "Option downcast on None",
                        ));
                    };
                    (cur_ty, cur_val) = ((**inner).clone(), (**p).clone());
                }
                (_, Val::AdtVal { variant: w, payload }) => {
                    let a = unfold_adt_enum(&cur_ty).ok_or_else(|| unsup("AdtEnum downcast"))?;
                    let vi =
                        usize::try_from(*variant_idx).map_err(|_| unsup("variant overflow"))?;
                    let p_ty = a.variants.get(vi).ok_or_else(|| unsup("AdtEnum variant oob"))?;
                    if vi != *w {
                        return Err(ud("downcast on inactive enum variant"));
                    }
                    (cur_ty, cur_val) = project_one_elem_v2(p_ty, payload, f, i + 1)?;
                }
                _ => return Err(unsup("Downcast projection requires Option or AdtEnum value")),
            }
            i += 2;
            continue;
        }
        (cur_ty, cur_val) = project_one_elem_v2(&cur_ty, &cur_val, &projs[i], i)?;
        i += 1;
    }
    Ok((cur_ty, cur_val))
}

/// Resolve a projected place in `aid`, including downcasts
/// (`projectMemoryPlaceV2`).
pub(super) fn project_memory_place_v2(
    mem: &MemoryState,
    endian: TargetEndian,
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
            let (mid, off) = project_memory_layout_v2(&cur, &pre)?;
            base = base.checked_add(off).ok_or_else(|| ud("projected offset overflow"))?;
            pre.clear();
            let mp = MemPlace { alloc_id: aid, offset: base };
            if let Ty::Option { elem: inner } = &mid {
                if *variant_idx != 1 || *field_idx != 0 || !inner.structural_eq(f_ty) {
                    return Err(unsup("Option downcast mismatch"));
                }
                let so = option_some_offset(inner).ok_or_else(|| unsup("Option offset"))?;
                match load_indirect(mem, endian, &mid, mp, true)? {
                    Some(Val::OptionVal(Some(_))) => {
                        base = base.checked_add(so).ok_or_else(|| ud("Option offset overflow"))?;
                        cur = (**inner).clone();
                    }
                    Some(Val::OptionVal(None)) | None => return Err(ud("downcast on None/uninit")),
                    Some(_) => return Err(unsup("malformed Option value in downcast")),
                }
            } else {
                let vi = usize::try_from(*variant_idx).map_err(|_| unsup("variant overflow"))?;
                let pty = unfold_adt_enum(&mid)
                    .and_then(|a| a.variants.into_iter().nth(vi))
                    .ok_or_else(|| unsup("Adt downcast"))?;
                match load_indirect(mem, endian, &mid, mp, true)? {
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
    let (leaf, off) = project_memory_layout_v2(&cur, &pre)?;
    Ok((leaf, base.checked_add(off).ok_or_else(|| ud("projected offset overflow"))?))
}

/// Step a static `Ty` along `Field`, `ConstantIndex`, and `Index` projections.
fn step_projected_ty_v2(ty: &Ty, projs: &[ProjectionElem]) -> Option<Ty> {
    let mut cur = ty.clone();
    for elem in projs {
        match elem {
            ProjectionElem::Field { field_idx, ty: f_ty } => {
                if let Some(ts) = tuple_field_tys(&cur) {
                    let elem_ty = ts.get(*field_idx as usize)?;
                    if !elem_ty.structural_eq(f_ty) {
                        return None;
                    }
                    cur = elem_ty.clone();
                } else if (matches!(
                    &cur,
                    Ty::RangeTo { elem } | Ty::RangeFrom { elem } if elem.is_usize()
                ) && *field_idx == 0
                    || matches!(&cur, Ty::Range { elem } if elem.is_usize())
                        && (*field_idx == 0 || *field_idx == 1))
                    && f_ty.is_usize()
                {
                    cur = usize_ty();
                } else {
                    return None;
                }
            }
            ProjectionElem::ConstantIndex { .. } | ProjectionElem::Index { .. } => {
                let Ty::Array { elem, .. } = cur else { return None };
                cur = *elem;
            }
            ProjectionElem::Subslice { from, to, from_end } => {
                let Ty::Array { elem, len } = cur else { return None };
                let (_, sub_len) = subslice_range(len, *from, *to, *from_end).ok()?;
                cur = Ty::Array { elem, len: sub_len };
            }
            _ => return None,
        }
    }
    Some(cur)
}

fn slice_projected_ty_v2(ty: &Ty, projs: &[ProjectionElem]) -> Option<Ty> {
    let Ty::Slice { elem } = ty else { return None };
    let mut rest = projs;
    while let [ProjectionElem::Subslice { .. }, tail @ ..] = rest {
        rest = tail;
    }
    match rest {
        [ProjectionElem::Index { .. } | ProjectionElem::ConstantIndex { .. }, tail @ ..] => {
            step_projected_ty_v2(elem, tail)
        }
        _ => None,
    }
}

/// Resolve the static `Ty` of a `Place` (`placeStaticTyV2`).
pub(super) fn place_static_ty_v2(
    body_locals: &[Ty],
    local: u32,
    projection: &[ProjectionElem],
) -> Option<Ty> {
    let base = body_locals.get(local as usize)?;
    match projection {
        [] => Some(base.clone()),
        [ProjectionElem::Deref, rest @ ..] => match base {
            Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => {
                if rest.is_empty() {
                    (!pointee.is_unsized()).then(|| (**pointee).clone())
                } else if pointee.is_unsized() {
                    slice_projected_ty_v2(pointee, rest)
                } else {
                    step_projected_ty_v2(pointee, rest)
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Store into the projected deref variants of `PlaceDestV2`.
pub(super) fn write_projected_dest_v2(
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dest: &PlaceDestV2,
    val: Val,
    endian: TargetEndian,
) -> Res<()> {
    match dest {
        PlaceDestV2::DerefProjected { pt_lay, leaf_ty, sub_off, pv } => match pv.alloc_id {
            None => {
                if pv.offset_bytes == 0 {
                    let cls = if pt_lay.size == 0 {
                        UbClass::ZstNullRawPtrDeref
                    } else {
                        UbClass::NullOrNoProvPtrAccess
                    };
                    return Err(FaultDetail::undefined_classified(
                        cls,
                        "projected write through null pointer",
                    ));
                }
                if pt_lay.size > 0 {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::NullOrNoProvPtrAccess,
                        "projected write through provenance-free pointer",
                    ));
                }
                if !offset_is_aligned(pv.offset_bytes, pt_lay.align_log2) {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::MisalignedMemoryAccess,
                        "misaligned projected write through provenance-free pointer",
                    ));
                }
                if encode_val(endian, leaf_ty, &val, true)?.is_empty() {
                    Ok(())
                } else {
                    Err(unsup("zero-sized pointee encoded non-empty bytes"))
                }
            }
            Some(aid) => {
                check_alloc_access(
                    mem,
                    aid,
                    pv.offset_bytes,
                    pt_lay.size,
                    pt_lay.align_log2,
                    "projected deref",
                )?;
                let off = pv.offset_bytes.checked_add(*sub_off).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "projected write leaf offset overflow",
                    )
                })?;
                store_indirect_tracked(
                    mem,
                    moved,
                    endian,
                    leaf_ty,
                    MemPlace { alloc_id: aid, offset: off },
                    &val,
                    true,
                )
            }
        },
        PlaceDestV2::DerefSlice { leaf_ty, alloc_id, offset } => {
            let Some(alloc) = mem.find(*alloc_id) else {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DanglingOrUnknownAllocAccess,
                    "slice element write to unknown allocation",
                ));
            };
            if !alloc.live {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DanglingOrUnknownAllocAccess,
                    "slice element write to dangling allocation",
                ));
            }
            store_indirect_tracked(
                mem,
                moved,
                endian,
                leaf_ty,
                MemPlace { alloc_id: *alloc_id, offset: *offset },
                &val,
                true,
            )
        }
        PlaceDestV2::Local(_) | PlaceDestV2::Deref { .. } => {
            Err(unsup("non-projected destination routed to write_projected_dest_v2"))
        }
    }
}

/// Evaluate `[ProjectionElem::Deref, rest @ ..]` for `Rvalue::Ref` or
/// `Rvalue::AddressOf`.
#[allow(clippy::too_many_arguments)]
pub(super) fn eval_projected_borrow_v2(
    tys: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    via_ref: bool,
    dst_ty: &Ty,
    req_mut: Mutability,
    place: &Place,
    endian: TargetEndian,
) -> Res<Val> {
    let [ProjectionElem::Deref, rest @ ..] = place.projection.as_slice() else {
        return Err(unsup(if via_ref {
            "unsupported Ref place projection in Profile v2"
        } else {
            "unsupported AddressOf place projection in Profile v2"
        }));
    };
    let idx = place.local as usize;
    let (Some(base_ty), Some(slot)) = (tys.get(idx), locals.get(idx)) else {
        return Err(unsup(if via_ref {
            "reborrow local out of bounds"
        } else {
            "AddressOf local out of bounds"
        }));
    };
    if matches!(slot, LocalSlot::Dead) {
        return Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            if via_ref {
                "reborrowing dead reference local"
            } else {
                "AddressOf on dead raw pointer local"
            },
        ));
    }
    let (src_mut, pointee) = match (via_ref, base_ty) {
        (true, Ty::Ref { mutability, pointee }) | (false, Ty::RawPtr { mutability, pointee }) => {
            (*mutability, pointee.as_ref())
        }
        (true, _) => {
            return Err(unsup("Profile v2 Ref(&*x) only supports reborrowing reference locals"));
        }
        (false, _) => {
            return Err(unsup("Profile v2 AddressOf(&raw *p) only supports raw pointer locals"));
        }
    };
    if !via_ref && (pointee.has_raw_ptr_v2() || pointee.has_ref_v2()) {
        return Err(unsup(
            "AddressOf through raw pointer to pointer-, reference-, or \
             heap-handle-bearing pointee is unsupported in Profile v2",
        ));
    }
    if src_mut == Mutability::Shared && req_mut == Mutability::Mut {
        return Err(ud(if via_ref {
            "mutable reborrow through shared reference"
        } else {
            "mutable raw reborrow through *const pointer"
        }));
    }
    let ctx = PlaceCtx { tys, locals, moved: Some(moved), mem, endian };
    let resolved_rest = ctx.resolve_index_projs(rest)?;
    let ptr_val =
        ctx.read_slot_val(place.local, base_ty, slot, if via_ref { "Ref" } else { "AddressOf" })?;
    let (leaf_ty, aid, off) = if pointee.is_unsized() {
        let Ty::Slice { elem } = pointee else {
            return Err(unsup(if via_ref {
                "unsupported Ref place projection in Profile v2"
            } else {
                "unsupported AddressOf place projection in Profile v2"
            }));
        };
        let Val::SlicePtr { ptr, len } = ptr_val else {
            return Err(unsup(if via_ref {
                "Ref slice reborrow local does not hold slice pointer"
            } else {
                "AddressOf slice reborrow local does not hold slice pointer"
            }));
        };
        if !resolved_rest.is_empty()
            && resolved_rest.iter().all(|e| matches!(e, ProjectionElem::Subslice { .. }))
        {
            let expected = if via_ref {
                Ty::Ref { mutability: req_mut, pointee: Box::new(pointee.clone()) }
            } else {
                Ty::RawPtr { mutability: req_mut, pointee: Box::new(pointee.clone()) }
            };
            if !dst_ty.structural_eq(&expected) {
                return Err(unsup(if via_ref {
                    "reborrow destination type disagrees with projected slice subslice"
                } else {
                    "AddressOf destination type disagrees with projected slice subslice"
                }));
            }
            let (new_ptr, new_len) = slice_subslice_ptr_v2(mem, elem, ptr, len, &resolved_rest)?;
            let rv = Val::SlicePtr { ptr: new_ptr, len: new_len };
            if via_ref {
                ref_valid_in_mem(mem, endian, req_mut, pointee, &rv)?;
            }
            return Ok(rv);
        }
        slice_elem_addr_v2(mem, elem, ptr, len, &resolved_rest)?
    } else {
        let pt_lay = layout_of_ty(pointee, true).ok_or_else(|| {
            unsup(if via_ref {
                "Ref pointee has no Profile v2 layout"
            } else {
                "AddressOf pointee has no Profile v2 layout"
            })
        })?;
        let (leaf_ty, sub_off) = project_memory_layout_v2(pointee, &resolved_rest)?;
        let Val::Ptr(pv) = ptr_val else {
            return Err(unsup(if via_ref {
                "Ref reborrow local does not hold thin pointer"
            } else {
                "AddressOf local does not hold thin pointer"
            }));
        };
        let Some(aid) = pv.alloc_id else {
            return Err(unsup(if via_ref {
                "Ref through provenance-free pointer is unsupported"
            } else {
                "AddressOf through provenance-free pointer is unsupported"
            }));
        };
        check_alloc_access(
            mem,
            aid,
            pv.offset_bytes,
            pt_lay.size,
            pt_lay.align_log2,
            if via_ref { "Ref" } else { "AddressOf" },
        )?;
        let off = pv.offset_bytes.checked_add(sub_off).ok_or_else(|| {
            FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                if via_ref { "Ref leaf offset overflow" } else { "AddressOf leaf offset overflow" },
            )
        })?;
        (leaf_ty, aid, off)
    };
    let expected = if via_ref {
        Ty::Ref { mutability: req_mut, pointee: Box::new(leaf_ty.clone()) }
    } else {
        Ty::RawPtr { mutability: req_mut, pointee: Box::new(leaf_ty.clone()) }
    };
    if !dst_ty.structural_eq(&expected) {
        return Err(unsup(if via_ref {
            "reborrow destination type disagrees with projected reference pointee"
        } else {
            "AddressOf destination type disagrees with projected raw pointer pointee"
        }));
    }
    let rv = Val::Ptr(PtrVal { alloc_id: Some(aid), offset_bytes: off, width: IntWidth::Isize });
    if via_ref {
        ref_valid_in_mem(mem, endian, req_mut, &leaf_ty, &rv)?;
    }
    Ok(rv)
}

/// Evaluate a projected `Rvalue::Discriminant` in Profile v2
/// (`Step.lean:3206-3228`).
pub(super) fn eval_projected_discriminant_v2(
    ctx: PlaceCtx<'_>,
    place: &Place,
    dst_ty: &Ty,
) -> Res<Val> {
    let mut loc_copy = ctx.locals.to_vec();
    let (mut ml, mut mb) =
        ctx.moved.map_or_else(Default::default, |m| (m.locals.clone(), m.bytes.clone()));
    let mut mem_copy = ctx.mem.clone();
    let mut tracker = MoveTracker { locals: &mut ml, bytes: &mut mb };
    let (src_ty, sv) = super::read_place_v2(
        ctx.tys,
        &mut loc_copy,
        &mut tracker,
        &mut mem_copy,
        false,
        place.local,
        &place.projection,
        ctx.endian,
    )?;
    let (opt_val, cls) = match sv {
        ReadSlotVal::Init(v) => (Some(v), UbClass::UninitMemoryRead),
        ReadSlotVal::Uninit(c) | ReadSlotVal::UninitMsg(c, _) => (None, c),
    };
    super::eval_discriminant_value_v2(&src_ty, opt_val.as_ref(), dst_ty, cls)
}
