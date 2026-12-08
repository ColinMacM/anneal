// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 value projection, chained dereference reads, and drop-layout
//! helpers extracted from `eval` and `eval::drop`.

use alloc::vec::Vec;

use super::{
    LocalSlot, MoveView, ReadSlotVal, layout_of_array_elem_v2, read_ptr_slot_v2, tuple_field_tys,
};
use crate::{
    ir::{IntTy, IntWidth, ProjectionElem, StructTy, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, decode_val, int_layout, layout_of_ty, load_indirect,
        offset_is_aligned, ptr_add_in_mem, unfold_rec_v2,
    },
    value::{FaultDetail, PtrVal, UbClass, Val, is_option_payload_supported_v2},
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
    fn uninit_deref(&self, mp: MemPlace, sz: u64) -> UbClass {
        self.moved.map_or(UbClass::UninitMemoryRead, |m| m.uninit_deref(mp, sz))
    }

    pub(super) fn read_deref_projected(
        &self,
        is_ref: bool,
        lid: u32,
        base_ty: &Ty,
        pt: &Ty,
        slot: &LocalSlot,
        rest: &[ProjectionElem],
    ) -> Res<(Ty, ReadSlotVal)> {
        let m = self.moved.ok_or_else(|| unsup("missing move view for deref read"))?;
        let resolved_rest =
            resolve_index_projs_v2(self.tys, self.locals, m, self.mem, rest, self.endian)?;
        let ptr_val =
            read_ptr_slot_v2(base_ty, lid, slot, m, self.mem, self.endian, "deref operand")?;
        if pt.is_unsized() {
            let Ty::Slice { elem } = pt else {
                return Err(unsup("unsupported chained projection after Deref in Profile v2"));
            };
            let Val::SlicePtr { ptr, len } = ptr_val else {
                return Err(unsup("deref slice operand local does not hold slice pointer"));
            };
            let (leaf_ty, aid, off) = slice_elem_addr_v2(self.mem, elem, ptr, len, &resolved_rest)?;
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
        let Val::Ptr(pv) = ptr_val else {
            return Err(unsup("deref operand local does not hold thin pointer"));
        };
        let (leaf_ty, sub_off) = project_memory_layout_v2(pt, &resolved_rest)?;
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
            if sub_off > 0
                && sub_off
                    .checked_add(leaf_lay.size)
                    .is_none_or(|span| !MemoryState::is_in_bounds(a, pv.offset_bytes, span))
            {
                return Err(FaultDetail::undefined_classified(
                    UbClass::OutOfBoundsMemoryAccess,
                    "projected raw pointer offset out of bounds",
                ));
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
}

/// Bounds-checked index offset for `ProjectionElem::ConstantIndex`, matching
/// `Trusted.MirSemantics.constantIndexOffset` (`Step/PlacesV2.lean`).
fn constant_index_offset(
    len: u64,
    offset: u64,
    min_length: u64,
    from_end: bool,
) -> Result<u64, FaultDetail> {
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
fn read_index_local_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    local_id: u32,
    endian: TargetEndian,
) -> Result<u64, FaultDetail> {
    let idx = local_id as usize;
    let (Some(ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
        return Err(FaultDetail::unsupported("Index projection local out of bounds"));
    };
    if !ty.is_usize() {
        return Err(FaultDetail::unsupported("Index projection local must have type usize"));
    }
    match slot {
        LocalSlot::Dead => Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            "Index projection local is storage-dead",
        )),
        LocalSlot::PartialTuple { .. } => Err(FaultDetail::undefined_classified(
            UbClass::MoveDeinitLocalRead,
            "Index projection local is partially moved",
        )),
        LocalSlot::Immediate { val: None } => Err(FaultDetail::undefined_classified(
            moved.uninit_local(local_id),
            "Index projection local is uninitialized",
        )),
        LocalSlot::Immediate { val: Some(Val::Scalar(sv)) }
            if sv.width == IntWidth::Isize && !sv.signed =>
        {
            Ok(sv.truncated_bits() as u64)
        }
        LocalSlot::Indirect { place } => match load_indirect(mem, endian, ty, *place, true)? {
            Some(Val::Scalar(sv)) if sv.width == IntWidth::Isize && !sv.signed => {
                Ok(sv.truncated_bits() as u64)
            }
            None => Err(FaultDetail::undefined_classified(
                moved.uninit_indirect_local(local_id, *place, ty, true),
                "Index projection indirect local is uninitialized",
            )),
            Some(_) => Err(FaultDetail::unsupported("Index projection local does not hold usize")),
        },
        _ => Err(FaultDetail::unsupported("Index projection local does not hold usize")),
    }
}

/// Replace every `ProjectionElem::Index { local }` with the equivalent
/// `ConstantIndex { offset: i, min_length: i + 1, from_end: false }`, matching
/// `Trusted.MirSemantics.resolveIndexProjsV2` (`Step/PlacesV2.lean`).
pub(super) fn resolve_index_projs_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    projs: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<Vec<ProjectionElem>, FaultDetail> {
    let mut out = Vec::with_capacity(projs.len());
    for elem in projs {
        match elem {
            ProjectionElem::Index { local } => {
                let i = read_index_local_v2(body_locals, locals, moved, mem, *local, endian)?;
                let Some(min_length) = i.checked_add(1) else {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "slice/array index usize::MAX out of bounds",
                    ));
                };
                out.push(ProjectionElem::ConstantIndex { offset: i, min_length, from_end: false });
            }
            other => out.push(other.clone()),
        }
    }
    Ok(out)
}

/// Project a memory-backed `Ty` along `Field` and `ConstantIndex` projections,
/// matching `Trusted.MirSemantics.projectMemoryLayoutV2`
/// (`Step/PlacesV2.lean#projectMemoryLayoutV2`).
pub(super) fn project_memory_layout_v2(
    base_ty: &Ty,
    projs: &[ProjectionElem],
) -> Result<(Ty, u64), FaultDetail> {
    let mut cur_ty = base_ty.clone();
    let mut off = 0u64;
    for elem in projs {
        match elem {
            ProjectionElem::Field { field_idx, ty: f_ty } => {
                if let Some(ity) = cur_ty.as_overflow_pair() {
                    match *field_idx {
                        0 => {
                            let expected = Ty::Int(ity);
                            if !expected.structural_eq(f_ty) {
                                return Err(FaultDetail::unsupported(
                                    "unsupported chained projection after Deref in Profile v2",
                                ));
                            }
                            cur_ty = expected;
                        }
                        1 => {
                            if *f_ty != Ty::Bool {
                                return Err(FaultDetail::unsupported(
                                    "unsupported chained projection after Deref in Profile v2",
                                ));
                            }
                            off = off.checked_add(int_layout(ity.width).size).ok_or_else(|| {
                                FaultDetail::undefined_classified(
                                    UbClass::OutOfBoundsMemoryAccess,
                                    "projected field byte offset overflow",
                                )
                            })?;
                            cur_ty = Ty::Bool;
                        }
                        _ => {
                            return Err(FaultDetail::unsupported(
                                "unsupported chained projection after Deref in Profile v2",
                            ));
                        }
                    }
                } else if matches!(
                    &cur_ty,
                    Ty::RangeTo { elem } | Ty::RangeFrom { elem } if elem.is_usize()
                ) && *field_idx == 0
                    && f_ty.is_usize()
                {
                    cur_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                } else {
                    return Err(FaultDetail::unsupported(
                        "unsupported chained projection after Deref in Profile v2",
                    ));
                }
            }
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                let Ty::Array { elem, len } = &cur_ty else {
                    return Err(FaultDetail::unsupported(
                        "unsupported chained projection after Deref in Profile v2",
                    ));
                };
                let Some(elem_lay) = layout_of_array_elem_v2(elem) else {
                    return Err(FaultDetail::unsupported("array element has no Profile v2 layout"));
                };
                let idx = constant_index_offset(*len, *offset, *min_length, *from_end)?;
                let delta = idx.checked_mul(elem_lay.size).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array element byte offset overflow",
                    )
                })?;
                off = off.checked_add(delta).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array element byte offset overflow",
                    )
                })?;
                cur_ty = (**elem).clone();
            }
            ProjectionElem::Subslice { from, to, from_end } => {
                let Ty::Array { elem, len } = &cur_ty else {
                    return Err(FaultDetail::unsupported(
                        "unsupported chained projection after Deref in Profile v2",
                    ));
                };
                let Some(elem_lay) = layout_of_array_elem_v2(elem) else {
                    return Err(FaultDetail::unsupported("array element has no Profile v2 layout"));
                };
                let (start_idx, sub_len) = subslice_range(*len, *from, *to, *from_end)?;
                let delta = start_idx.checked_mul(elem_lay.size).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array subslice byte offset overflow",
                    )
                })?;
                off = off.checked_add(delta).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array subslice byte offset overflow",
                    )
                })?;
                cur_ty = Ty::Array { elem: elem.clone(), len: sub_len };
            }
            _ => {
                return Err(FaultDetail::unsupported(
                    "unsupported chained projection after Deref in Profile v2",
                ));
            }
        }
    }
    Ok((cur_ty, off))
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
) -> Result<(Ty, u64, u64), FaultDetail> {
    let mut cur_ptr = ptr;
    let mut cur_len = len;
    let mut cur_rest = rest;
    while let [ProjectionElem::Subslice { from, to, from_end }, tail @ ..] = cur_rest {
        let Some(elem_lay) = layout_of_array_elem_v2(elem_ty) else {
            return Err(FaultDetail::unsupported("slice element has no Profile v2 layout"));
        };
        let (start_idx, sub_len) = subslice_range(cur_len, *from, *to, *from_end)?;
        cur_ptr = ptr_add_in_mem(mem, elem_lay.size, cur_ptr, start_idx)?;
        cur_len = sub_len;
        cur_rest = tail;
    }
    let [ProjectionElem::ConstantIndex { offset, min_length, from_end }, tail @ ..] = cur_rest
    else {
        return Err(FaultDetail::unsupported(
            "unsupported chained projection after Deref in Profile v2",
        ));
    };
    let Some(elem_lay) = layout_of_array_elem_v2(elem_ty) else {
        return Err(FaultDetail::unsupported("slice element has no Profile v2 layout"));
    };
    let idx = constant_index_offset(cur_len, *offset, *min_length, *from_end)?;
    let (leaf_ty, sub_off) = project_memory_layout_v2(elem_ty, tail)?;
    let Some(aid) = cur_ptr.alloc_id else {
        return Err(FaultDetail::unsupported(
            "provenance-free slice element projection unsupported",
        ));
    };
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

fn step_field(s: &StructTy, idx: usize, f_ty: &Ty) -> Res<(Ty, u64)> {
    let (Some(et), Some(&fo)) = (s.fields.get(idx), s.layout.field_offsets.get(idx)) else {
        return Err(unsup("struct field out of bounds"));
    };
    req(et.structural_eq(f_ty), "struct field projection type mismatch")?;
    Ok((et.clone(), fo as u64))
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

/// Project tuple, range, or `Option` elements through an immediate [`Val`].
pub(super) fn project_val_field_v2(
    base_ty: &Ty,
    val: &Val,
    projection: &[ProjectionElem],
) -> Res<(Ty, Val)> {
    let mut cur_ty = base_ty.clone();
    let mut cur_val = val.clone();
    let mut iter = projection.iter();
    while let Some(elem) = iter.next() {
        // `projectValFieldV2`'s `.downcast 1 :: .field 0 fTy :: rest` arm: the
        // `Some` payload of an immediate `Option`.
        if let ProjectionElem::Downcast { variant_idx } = elem {
            let Some(ProjectionElem::Field { field_idx: 0, ty: f_ty }) = iter.next() else {
                return Err(unsup("Downcast must be followed by field 0 of the Option payload"));
            };
            let (1, Ty::Option { elem: inner }, Val::OptionVal(opt)) =
                (*variant_idx, &cur_ty, &cur_val)
            else {
                return Err(unsup("Downcast projection requires variant 1 of an Option value"));
            };
            if !inner.structural_eq(f_ty) {
                return Err(unsup("Option payload projection type mismatch"));
            }
            let Some(payload) = opt else {
                let class = if **inner == Ty::Unit {
                    UbClass::ZstOptionNonePayloadRead
                } else {
                    UbClass::InactiveOptionPayloadRead
                };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "Option payload projection on None",
                ));
            };
            let next_val = (**payload).clone();
            cur_ty = (**inner).clone();
            cur_val = next_val;
            continue;
        }
        let ProjectionElem::Field { field_idx, ty: f_ty } = elem else {
            return Err(unsup("unsupported nested projection element"));
        };
        let idx = *field_idx as usize;
        match (&cur_ty, &cur_val) {
            (Ty::Tuple { .. } | Ty::OverflowPair(_), Val::Tuple(vs)) => {
                let Some(ts) = tuple_field_tys(&cur_ty) else {
                    return Err(unsup("expected tuple field types"));
                };
                let (Some(elem_ty), Some(elem_val)) = (ts.get(idx), vs.get(idx)) else {
                    return Err(unsup("tuple field index out of bounds"));
                };
                if !elem_ty.structural_eq(f_ty) {
                    return Err(unsup("tuple field projection type mismatch"));
                }
                cur_ty = elem_ty.clone();
                cur_val = elem_val.clone();
            }
            (Ty::RangeTo { elem }, Val::RangeTo(end)) if elem.is_usize() && idx == 0 => {
                if !f_ty.is_usize() {
                    return Err(unsup("RangeTo field 0 must be usize"));
                }
                cur_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                cur_val = Val::usize_val(*end);
            }
            (Ty::RangeFrom { elem }, Val::RangeFrom(start)) if elem.is_usize() && idx == 0 => {
                if !f_ty.is_usize() {
                    return Err(unsup("RangeFrom field 0 must be usize"));
                }
                cur_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                cur_val = Val::usize_val(*start);
            }
            _ => {
                return Err(unsup("field projection on non-tuple/range value"));
            }
        }
    }
    Ok((cur_ty, cur_val))
}

/// Project a memory-backed place layout for Profile v2 drop targets.
pub(super) fn project_drop_layout_v2(base_ty: &Ty, projs: &[ProjectionElem]) -> Res<(Ty, u64)> {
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

/// Resolve a downcast-bearing memory place for Profile v2 drop targets.
pub(super) fn project_drop_place_v2(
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
            let (mid, off) = project_drop_layout_v2(&cur, &pre)?;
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
    let (leaf, off) = project_drop_layout_v2(&cur, &pre)?;
    Ok((leaf, base.checked_add(off).ok_or_else(|| ud("projected offset overflow"))?))
}
