// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 `ProjectionElem::{Index, ConstantIndex}` bounds checks, slice and
//! array projections, immediate projection updates, and projected place
//! destinations and addresses aligned with `Trusted.MirSemantics.Step`.

use alloc::{boxed::Box, vec, vec::Vec};

use super::{
    LocalSlot, MoveTracker, MoveView, PlaceDestV2, ReadSlotVal, layout_of_array_elem_v2,
    promote_local_to_memory, store_indirect_tracked, tuple_field_tys,
};
use crate::{
    ir::{
        AdtEnumLayout, AdtEnumTy, AdtTagEncoding, IntTy, IntWidth, Mutability, Place,
        ProjectionElem, StructTy, Ty,
    },
    memory::{
        ISIZE_MAX_BYTES, MemPlace, MemoryState, TargetEndian, VEC_CAP_OFFSET_V2, decode_val,
        encode_val, int_layout, layout_of_ty, load_indirect, offset_is_aligned, ptr_add_in_mem,
        ref_valid_in_mem, unfold_rec_v2,
    },
    value::{
        FaultDetail, FaultKind, PtrVal, UbClass, Val, check_val, is_option_payload_supported_v2,
    },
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

    /// Resolve a non-empty projected destination after index resolution
    /// (`resolvePlaceDestV2`).
    pub(super) fn resolve_projected_dest(
        &self,
        local: u32,
        projs: Vec<ProjectionElem>,
        dst_ty: &Ty,
    ) -> Res<PlaceDestV2> {
        let (Some(base_ty), Some(slot)) =
            (self.tys.get(local as usize), self.locals.get(local as usize))
        else {
            return Err(unsup("projected destination local out of bounds"));
        };
        if matches!(slot, LocalSlot::Dead) {
            return Err(FaultDetail::undefined_classified(
                UbClass::DeadLocalAccess,
                "projected destination local is storage-dead",
            ));
        }
        if let [ProjectionElem::Deref, rest @ ..] = projs.as_slice() {
            let (Ty::Ref { mutability: pm, pointee } | Ty::RawPtr { mutability: pm, pointee }) =
                base_ty
            else {
                return Err(unsup("deref destination requires pointer or reference local"));
            };
            if *pm != Mutability::Mut {
                return Err(ud("store through shared reference or *const pointer"));
            }
            if pointee.is_unsized() {
                let Ty::Slice { elem } = pointee.as_ref() else {
                    return Err(unsup("unsupported unsized deref destination"));
                };
                let Val::SlicePtr { ptr, len } =
                    self.read_slot_val(local, base_ty, slot, "deref slice dest ptr")?
                else {
                    return Err(unsup("slice deref destination does not hold wide pointer"));
                };
                let (leaf_ty, aid, off) = slice_elem_addr_v2(self.mem, elem, ptr, len, rest)?;
                if !leaf_ty.structural_eq(dst_ty) {
                    return Err(unsup("slice deref destination type mismatch"));
                }
                return Ok(PlaceDestV2::DerefSlice { leaf_ty, aid, off });
            }
            let pt_lay =
                layout_of_ty(pointee, true).ok_or_else(|| unsup("deref pointee has no layout"))?;
            let (leaf_ty, sub_off) = project_memory_layout_v2(pointee, rest)?;
            if !leaf_ty.structural_eq(dst_ty) {
                return Err(unsup("projected deref destination type mismatch"));
            }
            let Val::Ptr(pv) =
                self.read_slot_val(local, base_ty, slot, "projected deref dest ptr")?
            else {
                return Err(unsup("projected deref destination does not hold thin ptr"));
            };
            return Ok(PlaceDestV2::DerefProjected { pt_lay, leaf_ty, sub_off, pv });
        }
        match slot {
            LocalSlot::Dead => unreachable!(),
            LocalSlot::Immediate { .. } => {
                let leaf_ty = validate_place_proj_v2(base_ty, &projs)?;
                if !leaf_ty.structural_eq(dst_ty) {
                    return Err(unsup("projected local destination type mismatch"));
                }
                Ok(PlaceDestV2::LocalProj { local, base_ty: base_ty.clone(), projs })
            }
            LocalSlot::Indirect { place } => {
                let (leaf_ty, sub_off) = project_memory_layout_v2(base_ty, &projs)?;
                if !leaf_ty.structural_eq(dst_ty) {
                    return Err(unsup("projected indirect destination type mismatch"));
                }
                Ok(PlaceDestV2::IndirectProj { leaf_ty, mplace: *place, sub_off })
            }
            LocalSlot::PartialTuple { .. } => Err(unsup("projected dest on partially moved tuple")),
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

/// Resolve a memory-backed place's `(leaf_ty, abs_offset)` via static layout
/// first, falling back to downcast-aware `project_memory_place_v2`.
pub(super) fn project_mem_leaf_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    aid: u64,
    base: u64,
    ty: &Ty,
    projs: &[ProjectionElem],
) -> Res<(Ty, u64)> {
    match project_memory_layout_v2(ty, projs) {
        Ok((lt, sub)) => Ok((lt, base.checked_add(sub).ok_or_else(|| ud("off overflow"))?)),
        Err(_) => project_memory_place_v2(mem, endian, aid, base, ty, projs),
    }
}

/// Step a static `Ty` along `.field`, `.constantIndex`, and `.index`
/// (`stepProjectedTyV2`).
fn step_projected_ty_v2(ty: &Ty, projs: &[ProjectionElem]) -> Option<Ty> {
    let mut cur = ty.clone();
    for elem in projs {
        cur = match elem {
            ProjectionElem::Field { field_idx, ty: f_ty } => {
                step_field_ty(&cur, *field_idx as usize, f_ty).ok()?
            }
            ProjectionElem::ConstantIndex { .. } | ProjectionElem::Index { .. } => match &cur {
                Ty::Array { elem, .. } => (**elem).clone(),
                _ => return None,
            },
            ProjectionElem::Subslice { from, to, from_end } => match &cur {
                Ty::Array { elem, len } => {
                    let (_, sub_len) = subslice_range(*len, *from, *to, *from_end).ok()?;
                    Ty::Array { elem: elem.clone(), len: sub_len }
                }
                _ => return None,
            },
            _ => return None,
        };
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

/// Resolve the static `Ty` of a `Place` (`placeStaticTyV2` /
/// `placeProjectedTyV2`).
pub(super) fn place_static_ty_v2(
    body_locals: &[Ty],
    local: u32,
    projection: &[ProjectionElem],
) -> Option<Ty> {
    let base = body_locals.get(local as usize)?;
    match projection {
        [] => Some(base.clone()),
        [ProjectionElem::Deref, rest @ ..] => match base {
            Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } if pointee.is_unsized() => {
                slice_projected_ty_v2(pointee, rest)
            }
            Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => {
                step_projected_ty_v2(pointee, rest)
            }
            _ => None,
        },
        projs => step_projected_ty_v2(base, projs),
    }
}

fn update_range_usize(old: u64, rest: &[ProjectionElem], new_val: Val) -> Res<u64> {
    let Val::Scalar(sv) = update_val_at_proj_v2(&usize_ty(), &Val::usize_val(old), rest, new_val)?
    else {
        return Err(unsup("Range update requires scalar"));
    };
    Ok(sv.truncated_bits() as u64)
}

/// Update an immediate `Val` along `.field` / `.constantIndex`
/// (`updateValAtProjV2`).
pub(super) fn update_val_at_proj_v2(
    ty: &Ty,
    old_val: &Val,
    projs: &[ProjectionElem],
    new_val: Val,
) -> Res<Val> {
    let Some((head, rest)) = projs.split_first() else {
        return if check_val(&new_val, ty, true) {
            Ok(new_val)
        } else {
            Err(unsup("assigned value disagrees with projected destination type"))
        };
    };
    match head {
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            let (Ty::Array { elem, len }, Val::Array(vs)) = (ty, old_val) else {
                return Err(unsup("ConstantIndex update requires array"));
            };
            if vs.len() as u64 != *len {
                return Err(unsup("array value length disagrees with type"));
            }
            let idx =
                usize::try_from(constant_index_offset(*len, *offset, *min_length, *from_end)?)
                    .map_err(|_| ud("array index overflow"))?;
            let old_e = vs.get(idx).ok_or_else(|| ud("array index out of bounds"))?;
            let mut next = vs.clone();
            next[idx] = update_val_at_proj_v2(elem, old_e, rest, new_val)?;
            Ok(Val::Array(next))
        }
        ProjectionElem::Field { field_idx, ty: f_ty } => {
            let idx = *field_idx as usize;
            let et = step_field_ty(ty, idx, f_ty)?;
            match (ty, old_val) {
                (
                    Ty::Tuple { .. } | Ty::OverflowPair(_) | Ty::Struct(_) | Ty::RecAdt { .. },
                    Val::Tuple(vs),
                ) => {
                    let old_e = vs.get(idx).ok_or_else(|| unsup("field index out of bounds"))?;
                    let mut next = vs.clone();
                    next[idx] = update_val_at_proj_v2(&et, old_e, rest, new_val)?;
                    Ok(Val::Tuple(next))
                }
                (Ty::RangeTo { .. }, Val::RangeTo(e)) => {
                    Ok(Val::RangeTo(update_range_usize(*e, rest, new_val)?))
                }
                (Ty::RangeFrom { .. }, Val::RangeFrom(s)) => {
                    Ok(Val::RangeFrom(update_range_usize(*s, rest, new_val)?))
                }
                (Ty::Range { .. }, Val::Range { start, end }) => {
                    let v =
                        update_range_usize(if idx == 0 { *start } else { *end }, rest, new_val)?;
                    Ok(if idx == 0 {
                        Val::Range { start: v, end: *end }
                    } else {
                        Val::Range { start: *start, end: v }
                    })
                }
                _ => Err(unsup("unsupported immediate value projection update")),
            }
        }
        _ => Err(unsup("unsupported immediate value projection update")),
    }
}

fn validate_place_proj_v2(base_ty: &Ty, projs: &[ProjectionElem]) -> Res<Ty> {
    let mut cur = base_ty.clone();
    for elem in projs {
        cur = match elem {
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                let Ty::Array { elem, len } = &cur else {
                    return Err(unsup("ConstantIndex destination requires array"));
                };
                constant_index_offset(*len, *offset, *min_length, *from_end)?;
                (**elem).clone()
            }
            ProjectionElem::Field { field_idx, ty: f_ty } => {
                step_field_ty(&cur, *field_idx as usize, f_ty)?
            }
            _ => return Err(unsup("unsupported destination place projection in Profile v2")),
        };
    }
    Ok(cur)
}

/// Store into the projected variants of `PlaceDestV2` (`writePlaceDestV2`).
pub(super) fn write_projected_dest_v2(
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dest: &PlaceDestV2,
    dst_ty: &Ty,
    val: Val,
    endian: TargetEndian,
) -> Res<()> {
    match dest {
        PlaceDestV2::LocalProj { local, base_ty, projs } => {
            let slot = locals
                .get_mut(*local as usize)
                .ok_or_else(|| unsup("projected destination local out of bounds"))?;
            match slot {
                LocalSlot::Dead => Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "write to dead projected local",
                )),
                LocalSlot::Immediate { val: Some(old) } => {
                    *slot = LocalSlot::Immediate {
                        val: Some(update_val_at_proj_v2(base_ty, old, projs, val)?),
                    };
                    Ok(())
                }
                LocalSlot::Immediate { val: None } | LocalSlot::PartialTuple { .. } => {
                    Err(unsup("write to uninitialized or partial projected local"))
                }
                LocalSlot::Indirect { place } => {
                    let (leaf_ty, sub_off) = project_memory_layout_v2(base_ty, projs)?;
                    if !leaf_ty.structural_eq(dst_ty) {
                        return Err(unsup("projected indirect destination type mismatch"));
                    }
                    let off =
                        place.offset.checked_add(sub_off).ok_or_else(|| ud("off overflow"))?;
                    let mp = MemPlace { alloc_id: place.alloc_id, offset: off };
                    store_indirect_tracked(mem, moved, endian, &leaf_ty, mp, &val, true)
                }
            }
        }
        PlaceDestV2::IndirectProj { leaf_ty, mplace, sub_off } => {
            let off = mplace.offset.checked_add(*sub_off).ok_or_else(|| ud("offset overflow"))?;
            let mp = MemPlace { alloc_id: mplace.alloc_id, offset: off };
            store_indirect_tracked(mem, moved, endian, leaf_ty, mp, &val, true)
        }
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
        PlaceDestV2::DerefSlice { leaf_ty, aid, off } => {
            let Some(a) = mem.find(*aid) else {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DanglingOrUnknownAllocAccess,
                    "slice deref target allocation is unknown",
                ));
            };
            if !a.live {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DanglingOrUnknownAllocAccess,
                    "slice deref target allocation is dead",
                ));
            }
            store_indirect_tracked(
                mem,
                moved,
                endian,
                leaf_ty,
                MemPlace { alloc_id: *aid, offset: *off },
                &val,
                true,
            )
        }
        PlaceDestV2::Local(_) | PlaceDestV2::Deref { .. } => {
            Err(unsup("non-projected destination routed to write_projected_dest_v2"))
        }
    }
}

fn has_downcast(projs: &[ProjectionElem]) -> bool {
    projs.iter().any(|p| matches!(p, ProjectionElem::Downcast { .. }))
}

fn niche_scalar_ranges_v2(ty: &Ty, off: u64, w: u64) -> Option<Vec<(u128, u128)>> {
    match ty {
        Ty::Bool => (off == 0 && w == 1).then(|| vec![(0, 1)]),
        Ty::Option { elem } if matches!(**elem, Ty::Int(_)) => {
            let tw = 1u64.checked_shl(layout_of_ty(elem, true)?.align_log2)?;
            (off == 0 && w == tw).then(|| vec![(0, 1)])
        }
        Ty::Vec { .. } => (off == VEC_CAP_OFFSET_V2 as u64 && w == 8)
            .then(|| vec![(0, u128::from(ISIZE_MAX_BYTES - 1))]),
        Ty::Struct(s) => {
            let oe = off.checked_add(w)?;
            for (&fo, f) in s.layout.field_offsets.iter().zip(&s.fields) {
                let (fo, fl) = (fo as u64, layout_of_ty(f, true)?);
                let fe = fo.checked_add(fl.size)?;
                if fo <= off && oe <= fe {
                    return niche_scalar_ranges_v2(f, off - fo, w);
                }
                if oe > fo && fe > off {
                    return None;
                }
            }
            None
        }
        _ => None,
    }
}

fn niche_ranges_untagged_v2(
    l: &AdtEnumLayout,
    first: u32,
    last: u32,
    start: u128,
    rs: &[(u128, u128)],
) -> bool {
    let (mask, span) = (l.tag.width.mask(), u128::from(last - first));
    let ve = l.tag_valid_end.wrapping_sub(l.tag_valid_start) & mask;
    start <= mask
        && l.tag_valid_start <= mask
        && l.tag_valid_end <= mask
        && rs.iter().all(|&(lo, hi)| {
            let n = lo.wrapping_sub(start) & mask;
            let v = lo.wrapping_sub(l.tag_valid_start) & mask;
            lo <= hi
                && hi <= mask
                && span < n
                && n.checked_add(hi - lo).is_some_and(|s| s <= mask)
                && v.checked_add(hi - lo).is_some_and(|s| s <= ve)
        })
}

fn adt_field_borrow_safe_v2(ty: &Ty, vi: usize, fi: usize, f_ty: &Ty) -> bool {
    let Some(a) = unfold_adt_enum(ty) else { return false };
    let Some(Ty::Struct(s)) = a.variants.get(vi) else { return false };
    let (Some(&off), Some(et)) = (s.layout.field_offsets.get(fi), s.fields.get(fi)) else {
        return false;
    };
    let Some(lay) = et.structural_eq(f_ty).then(|| layout_of_ty(f_ty, true)).flatten() else {
        return false;
    };
    let (ao, az, to, tz) =
        (off as u64, lay.size, a.layout.tag_offset as u64, a.layout.tag.width.byte_size() as u64);
    let disj = az == 0
        || tz == 0
        || ao.checked_add(az).is_some_and(|ae| ae <= to)
        || to.checked_add(tz).is_some_and(|te| te <= ao);
    match a.layout.encoding {
        AdtTagEncoding::Direct => disj,
        AdtTagEncoding::Niche { untagged, first, last, start }
            if vi == untagged as usize && first <= last =>
        {
            disj || (ao <= to
                && to
                    .checked_add(tz)
                    .is_some_and(|te| ao.checked_add(az).is_some_and(|ae| te <= ae))
                && niche_scalar_ranges_v2(f_ty, to - ao, tz)
                    .is_some_and(|rs| niche_ranges_untagged_v2(&a.layout, first, last, start, &rs)))
        }
        _ => false,
    }
}

fn projs_downcast_unsafe_v2(ty: &Ty, projs: &[ProjectionElem], allow_direct_off_tag: bool) -> bool {
    match projs {
        [] => false,
        [
            ProjectionElem::Downcast { variant_idx },
            ProjectionElem::Field { field_idx, ty: f_ty },
            rest @ ..,
        ] if allow_direct_off_tag => {
            if matches!(ty, Ty::Option { .. }) {
                projs_downcast_unsafe_v2(f_ty, rest, true)
            } else {
                let ok = usize::try_from(*variant_idx)
                    .is_ok_and(|vi| adt_field_borrow_safe_v2(ty, vi, *field_idx as usize, f_ty));
                !ok || projs_downcast_unsafe_v2(f_ty, rest, true)
            }
        }
        [ProjectionElem::Downcast { .. }, rest @ ..] => {
            !matches!(ty, Ty::Option { .. })
                || projs_downcast_unsafe_v2(ty, rest, allow_direct_off_tag)
        }
        [ProjectionElem::Field { ty: f_ty, .. }, rest @ ..] => {
            projs_downcast_unsafe_v2(f_ty, rest, allow_direct_off_tag)
        }
        [ProjectionElem::Deref, rest @ ..] => match ty {
            Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } | Ty::Box { pointee } => {
                projs_downcast_unsafe_v2(pointee, rest, allow_direct_off_tag)
            }
            _ => has_downcast(rest),
        },
        [ProjectionElem::Index { .. } | ProjectionElem::ConstantIndex { .. }, rest @ ..] => {
            match ty {
                Ty::Array { elem, .. } | Ty::Slice { elem } => {
                    projs_downcast_unsafe_v2(elem, rest, allow_direct_off_tag)
                }
                _ => has_downcast(rest),
            }
        }
        [ProjectionElem::Subslice { from, to, from_end }, rest @ ..] => match ty {
            Ty::Array { elem, len } => {
                if let Ok((_, sub_len)) = subslice_range(*len, *from, *to, *from_end) {
                    projs_downcast_unsafe_v2(
                        &Ty::Array { elem: elem.clone(), len: sub_len },
                        rest,
                        allow_direct_off_tag,
                    )
                } else {
                    has_downcast(rest)
                }
            }
            Ty::Slice { .. } => projs_downcast_unsafe_v2(ty, rest, allow_direct_off_tag),
            _ => has_downcast(rest),
        },
        [ProjectionElem::Unsupported, rest @ ..] => has_downcast(rest),
    }
}

#[allow(clippy::too_many_arguments)]
fn place_addr_v2(
    tys: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    via_ref: bool,
    lid: u32,
    projs: &[ProjectionElem],
    endian: TargetEndian,
) -> Res<(Ty, Mutability, PtrVal)> {
    if let [ProjectionElem::Deref, rest @ ..] = projs {
        let (Some(base_ty), Some(slot)) = (tys.get(lid as usize), locals.get(lid as usize)) else {
            return Err(unsup("projected borrow local out of bounds"));
        };
        if matches!(slot, LocalSlot::Dead) {
            return Err(FaultDetail::undefined_classified(
                UbClass::DeadLocalAccess,
                "projected borrow on dead pointer local",
            ));
        }
        let (src_mut, pt) = match (via_ref, base_ty) {
            (true, Ty::Ref { mutability, pointee })
            | (false, Ty::RawPtr { mutability, pointee }) => (*mutability, pointee.as_ref()),
            _ => return Err(unsup("projected borrow pointer kind mismatch")),
        };
        if !via_ref
            && (pt.has_raw_ptr_v2() || pt.has_ref_v2() || crate::memory::ty_has_heap_handle_v2(pt))
        {
            return Err(unsup(
                "AddressOf through raw pointer to pointer-, reference-, or \
                 heap-handle-bearing pointee is unsupported in Profile v2",
            ));
        }
        let ctx = PlaceCtx { tys, locals, moved: Some(moved.as_view()), mem, endian };
        return match ctx.read_slot_val(lid, base_ty, slot, "borrow ptr")? {
            Val::SlicePtr { ptr, len } => {
                let Ty::Slice { elem } = pt else { return Err(unsup("wide ptr requires slice")) };
                let (lt, aid, off) = slice_elem_addr_v2(mem, elem, ptr, len, rest)?;
                Ok((
                    lt,
                    src_mut,
                    PtrVal { alloc_id: Some(aid), offset_bytes: off, width: IntWidth::Isize },
                ))
            }
            Val::Ptr(p) => {
                if pt.is_unsized() {
                    return Err(unsup("thin pointer borrow of unsized pointee"));
                }
                let pt_lay =
                    layout_of_ty(pt, true).ok_or_else(|| unsup("borrow pointee layout"))?;
                let (lt, aid, abs) = match project_memory_layout_v2(pt, rest) {
                    Ok((lt, sub)) => {
                        let aid = p.alloc_id.ok_or_else(|| unsup("borrow ptr lacks provenance"))?;
                        (
                            lt,
                            aid,
                            p.offset_bytes.checked_add(sub).ok_or_else(|| ud("off overflow"))?,
                        )
                    }
                    Err(e) => {
                        let Some(aid) = p.alloc_id else { return Err(e) };
                        let (lt, off) =
                            project_memory_place_v2(mem, endian, aid, p.offset_bytes, pt, rest)?;
                        (lt, aid, off)
                    }
                };
                check_alloc_access(
                    mem,
                    aid,
                    p.offset_bytes,
                    pt_lay.size,
                    pt_lay.align_log2,
                    if via_ref { "Ref" } else { "AddressOf" },
                )?;
                Ok((
                    lt,
                    src_mut,
                    PtrVal { alloc_id: Some(aid), offset_bytes: abs, width: IntWidth::Isize },
                ))
            }
            _ => Err(unsup("projected borrow slot does not hold pointer")),
        };
    }
    if !via_ref {
        let base_ty = tys.get(lid as usize).unwrap_or(&Ty::Unsupported);
        if base_ty.has_raw_ptr_v2()
            || base_ty.has_ref_v2()
            || crate::memory::ty_has_heap_handle_v2(base_ty)
        {
            return Err(unsup(
                "AddressOf on pointer-, reference-, or heap-handle-bearing local is \
                 unsupported in Profile v2",
            ));
        }
    }
    let (local_ty, mp) = promote_local_to_memory(tys, locals, moved, mem, lid, endian)?;
    let (lt, abs_off) = project_mem_leaf_v2(mem, endian, mp.alloc_id, mp.offset, &local_ty, projs)?;
    Ok((
        lt,
        Mutability::Mut,
        PtrVal { alloc_id: Some(mp.alloc_id), offset_bytes: abs_off, width: IntWidth::Isize },
    ))
}

/// Evaluate projected `Rvalue::Ref` (`via_ref = true`) or `Rvalue::AddressOf`
/// (`via_ref = false`) in Profile v2 (`evalRefRvalueV2` /
/// `evalAddressOfRvalueV2`).
#[allow(clippy::too_many_arguments)]
pub(super) fn eval_projected_borrow_v2(
    tys: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    via_ref: bool,
    dst_ty: &Ty,
    req_mut: Mutability,
    place: &Place,
    endian: TargetEndian,
) -> Res<Val> {
    let unsup_msg = if via_ref {
        "unsupported Ref place projection in Profile v2"
    } else {
        "unsupported AddressOf place projection in Profile v2"
    };
    let ctx = PlaceCtx { tys, locals, moved: Some(moved.as_view()), mem, endian };
    let projs = ctx.resolve_index_projs(&place.projection)?;
    if let [ProjectionElem::Deref, rest @ ..] = projs.as_slice()
        && !rest.is_empty()
        && rest.iter().all(|e| matches!(e, ProjectionElem::Subslice { .. }))
        && let Some((src_mut, pointee)) = match (via_ref, tys.get(place.local as usize)) {
            (true, Some(Ty::Ref { mutability, pointee }))
            | (false, Some(Ty::RawPtr { mutability, pointee })) => {
                Some((*mutability, pointee.as_ref()))
            }
            _ => None,
        }
        && let Ty::Slice { elem } = pointee
    {
        let slot = locals.get(place.local as usize).ok_or_else(|| unsup(unsup_msg))?;
        if matches!(slot, LocalSlot::Dead) {
            return Err(FaultDetail::undefined_classified(
                UbClass::DeadLocalAccess,
                "projected borrow on dead pointer local",
            ));
        }
        if !via_ref
            && (pointee.has_raw_ptr_v2()
                || pointee.has_ref_v2()
                || crate::memory::ty_has_heap_handle_v2(pointee))
        {
            return Err(unsup(
                "AddressOf through raw pointer to pointer-, reference-, or \
                 heap-handle-bearing pointee is unsupported in Profile v2",
            ));
        }
        if src_mut == Mutability::Shared && req_mut == Mutability::Mut {
            return Err(ud("mutable reborrow through shared reference or *const pointer"));
        }
        let base_ty = &tys[place.local as usize];
        let Val::SlicePtr { ptr, len } =
            ctx.read_slot_val(place.local, base_ty, slot, "borrow ptr")?
        else {
            return Err(unsup(if via_ref {
                "Ref slice reborrow local does not hold slice pointer"
            } else {
                "AddressOf slice reborrow local does not hold slice pointer"
            }));
        };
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
        let (new_ptr, new_len) = slice_subslice_ptr_v2(mem, elem, ptr, len, rest)?;
        let rv = Val::SlicePtr { ptr: new_ptr, len: new_len };
        if via_ref {
            ref_valid_in_mem(mem, endian, req_mut, pointee, &rv)?;
        }
        return Ok(rv);
    }
    let base_ty = tys.get(place.local as usize).unwrap_or(&Ty::Unsupported);
    if req_mut == Mutability::Mut && projs_downcast_unsafe_v2(base_ty, &projs, via_ref) {
        return Err(unsup(unsup_msg));
    }
    let (leaf_ty, src_mut, ptr) =
        place_addr_v2(tys, locals, moved, mem, via_ref, place.local, &projs, endian).map_err(
            |e| {
                if e.kind == FaultKind::Unsupported { unsup(unsup_msg) } else { e }
            },
        )?;
    if src_mut == Mutability::Shared && req_mut == Mutability::Mut {
        return Err(ud("mutable reborrow through shared reference or *const pointer"));
    }
    let expected = if via_ref {
        Ty::Ref { mutability: req_mut, pointee: Box::new(leaf_ty.clone()) }
    } else {
        Ty::RawPtr { mutability: req_mut, pointee: Box::new(leaf_ty.clone()) }
    };
    if !dst_ty.structural_eq(&expected) {
        return Err(unsup(unsup_msg));
    }
    let rv = Val::Ptr(ptr);
    if via_ref {
        ref_valid_in_mem(mem, endian, req_mut, &leaf_ty, &rv)?;
    }
    Ok(rv)
}

/// Normalized step inside an unpromoted immediate local (`ImmProjStepV2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ImmProjStepV2 {
    Field(u32),
    Index(u64),
}

/// Normalize a non-deref projection path on an immediate local
/// (`normalizeImmProjPathV2`).
pub(super) fn normalize_imm_proj_path_v2(
    base_ty: &Ty,
    projs: &[ProjectionElem],
) -> Option<Vec<ImmProjStepV2>> {
    let (mut cur, mut steps, mut i) = (base_ty.clone(), Vec::with_capacity(projs.len()), 0);
    while i < projs.len() {
        match &projs[i] {
            ProjectionElem::Downcast { variant_idx } => {
                let Some(ProjectionElem::Field { field_idx, ty: f_ty }) = projs.get(i + 1) else {
                    return None;
                };
                if let Ty::Option { elem: inner } = &cur {
                    if *variant_idx != 1 || *field_idx != 0 || !inner.structural_eq(f_ty) {
                        return None;
                    }
                    steps.push(ImmProjStepV2::Field(0));
                    cur = (**inner).clone();
                    i += 2;
                    continue;
                }
                let p_ty = unfold_adt_enum(&cur)?
                    .variants
                    .into_iter()
                    .nth(usize::try_from(*variant_idx).ok()?)?;
                normalize_imm_proj_path_v2(&p_ty, &projs[i + 1..])?;
                return Some(steps);
            }
            ProjectionElem::Field { field_idx, ty: f_ty } => {
                cur = step_field_ty(&cur, *field_idx as usize, f_ty).ok()?;
                steps.push(ImmProjStepV2::Field(*field_idx));
                i += 1;
            }
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                let Ty::Array { elem, len } = &cur else { return None };
                let idx = constant_index_offset(*len, *offset, *min_length, *from_end).ok()?;
                steps.push(ImmProjStepV2::Index(idx));
                cur = (**elem).clone();
                i += 1;
            }
            _ => return None,
        }
    }
    Some(steps)
}

/// Evaluate a projected `Rvalue::Discriminant` in Profile v2
/// (`Step/RvaluesV2.lean:1142-1165`).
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
