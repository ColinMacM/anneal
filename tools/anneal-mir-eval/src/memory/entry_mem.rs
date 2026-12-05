// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema v5 Profile v2 entry-memory reference validity and access-span
//! collection aligned with `Trusted.MirSemantics.{Bytes,Enum,Memory}`.

use alloc::vec::Vec;

use super::{
    MemoryState, RefAccessSpan, TargetEndian, decode_val, int_layout, layout_of_ty,
    offset_is_aligned, slice_from_raw_parts_check,
};
use crate::{
    ir::{Mutability, Ty},
    value::{FaultDetail, FaultKind, UbClass, Val},
};

/// Validate Rust language validity invariants for a `&T`, `&mut T`, `&[uN]`,
/// `&mut [uN]`, or `&str` value in `mem`
/// (`Trusted.MirSemantics.refValidInMem`).
pub fn ref_valid_in_mem(
    mem: &MemoryState,
    endian: TargetEndian,
    req_mut: Mutability,
    pointee: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    match (pointee, val) {
        (Ty::Str, Val::SlicePtr { ptr, len }) => {
            if req_mut == Mutability::Mut {
                return Err(FaultDetail::unsupported("`&mut str` is unsupported in Profile v2"));
            }
            slice_from_raw_parts_check(mem, false, 1, 0, *ptr, *len)?;
            Ok(())
        }
        (Ty::Str, _) => {
            Err(FaultDetail::unsupported("`&str` reference requires a SlicePtr runtime value"))
        }
        (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => {
            let Ty::Int(ity) = elem.as_ref() else {
                return Err(FaultDetail::unsupported(
                    "only integer slice references are supported in Profile v2",
                ));
            };
            let lay = int_layout(ity.width);
            slice_from_raw_parts_check(
                mem,
                req_mut == Mutability::Mut,
                lay.size,
                lay.align_log2,
                *ptr,
                *len,
            )?;
            Ok(())
        }
        (Ty::Slice { .. }, _) => {
            Err(FaultDetail::unsupported("slice reference requires a SlicePtr runtime value"))
        }
        (Ty::Ref { mutability: inner_mut, pointee: inner_pt }, Val::Ptr(p)) => {
            if req_mut != Mutability::Shared {
                return Err(FaultDetail::unsupported(
                    "two-level references are admitted only with a shared outer reference",
                ));
            }
            if !crate::value::is_supported_nested_ref_v2(*inner_mut, inner_pt) {
                return Err(FaultDetail::unsupported(
                    "unsupported inner reference type in two-level reference",
                ));
            }
            let Some(lay) = layout_of_ty(pointee, true) else {
                return Err(FaultDetail::unsupported("inner reference has no Profile v2 layout"));
            };
            let Some(aid) = p.alloc_id else {
                return Err(FaultDetail::undefined_classified(
                    UbClass::InvalidReferenceProduced,
                    "null or provenance-free two-level reference",
                ));
            };
            let Some(alloc) = mem.find(aid) else {
                return Err(FaultDetail::undefined_classified(
                    UbClass::InvalidReferenceProduced,
                    "two-level reference points to unknown allocation",
                ));
            };
            if !alloc.live || !MemoryState::is_in_bounds(alloc, p.offset_bytes, lay.size) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::InvalidReferenceProduced,
                    "two-level reference is dangling or out of bounds",
                ));
            }
            if !MemoryState::is_aligned(alloc, p.offset_bytes, lay.align_log2) {
                let class = if lay.align_log2 > alloc.align_log2 {
                    UbClass::SymbolicAllocAlignment
                } else {
                    UbClass::InvalidReferenceProduced
                };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "two-level reference is misaligned",
                ));
            }
            let start = usize::try_from(p.offset_bytes).expect("in-bounds offset fits usize");
            let len = usize::try_from(lay.size).expect("in-bounds size fits usize");
            let inner_val =
                match decode_val(endian, pointee, &alloc.bytes[start..start + len], true)? {
                    Some(v) => v,
                    None => {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::RefPointeeUninitOrInvalid,
                            "two-level reference points to uninitialized inner reference slot",
                        ));
                    }
                };
            ref_valid_in_mem(mem, endian, *inner_mut, inner_pt, &inner_val)
        }
        (pt, Val::Ptr(p)) => {
            let Some(lay) = layout_of_ty(pt, true) else {
                return Err(FaultDetail::unsupported("reference pointee has no Profile v2 layout"));
            };
            match p.alloc_id {
                None => {
                    if p.offset_bytes == 0 || lay.size > 0 {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::InvalidReferenceProduced,
                            "null or non-ZST provenance-free reference",
                        ));
                    }
                    if !offset_is_aligned(p.offset_bytes, lay.align_log2) {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::InvalidReferenceProduced,
                            "misaligned provenance-free ZST reference",
                        ));
                    }
                    match decode_val(endian, pt, &[], true) {
                        Ok(Some(_)) => Ok(()),
                        Ok(None) => Err(FaultDetail::undefined_classified(
                            UbClass::RefPointeeUninitOrInvalid,
                            "reference points to uninhabited or invalid ZST pointee",
                        )),
                        Err(err) if err.kind == FaultKind::Undefined => {
                            Err(FaultDetail::undefined_classified(
                                UbClass::RefPointeeUninitOrInvalid,
                                err.reason,
                            ))
                        }
                        Err(err) => Err(err),
                    }
                }
                Some(aid) => {
                    let Some(alloc) = mem.find(aid) else {
                        let class = if lay.size == 0 {
                            UbClass::ZstProvenanceDeadOrOob
                        } else {
                            UbClass::InvalidReferenceProduced
                        };
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "reference points to unknown allocation",
                        ));
                    };
                    if !alloc.live || !MemoryState::is_in_bounds(alloc, p.offset_bytes, lay.size) {
                        let class = if lay.size == 0 {
                            UbClass::ZstProvenanceDeadOrOob
                        } else {
                            UbClass::InvalidReferenceProduced
                        };
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "reference is dangling or out of bounds",
                        ));
                    }
                    if !MemoryState::is_aligned(alloc, p.offset_bytes, lay.align_log2) {
                        let class = if lay.align_log2 > alloc.align_log2 {
                            UbClass::SymbolicAllocAlignment
                        } else {
                            UbClass::InvalidReferenceProduced
                        };
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "reference is misaligned",
                        ));
                    }
                    if req_mut == Mutability::Mut
                        && lay.size > 0
                        && alloc.mutability != Mutability::Mut
                    {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::InvalidReferenceProduced,
                            "mutable reference points to immutable allocation",
                        ));
                    }
                    let start =
                        usize::try_from(p.offset_bytes).expect("in-bounds offset fits usize");
                    let len = usize::try_from(lay.size).expect("in-bounds size fits usize");
                    match decode_val(endian, pt, &alloc.bytes[start..start + len], true) {
                        Ok(Some(_)) => Ok(()),
                        Ok(None) => Err(FaultDetail::undefined_classified(
                            UbClass::RefPointeeUninitOrInvalid,
                            "reference points to uninitialized or uninhabited memory",
                        )),
                        Err(err) if err.kind == FaultKind::Undefined => {
                            Err(FaultDetail::undefined_classified(
                                UbClass::RefPointeeUninitOrInvalid,
                                err.reason,
                            ))
                        }
                        Err(err) => Err(err),
                    }
                }
            }
        }
        _ => Err(FaultDetail::unsupported("reference type requires a pointer runtime value")),
    }
}

pub(super) fn collect_spans(ty: &Ty, val: &Val, out: &mut Vec<RefAccessSpan>) {
    match (ty, val) {
        (Ty::Ref { mutability, pointee }, Val::SlicePtr { ptr, len }) if **pointee == Ty::Str => {
            if let Some(alloc_id) = ptr.alloc_id {
                out.push(RefAccessSpan {
                    is_mut: *mutability == Mutability::Mut,
                    alloc_id,
                    offset: ptr.offset_bytes,
                    size: u128::from(*len),
                });
            }
        }
        (Ty::Ref { mutability, pointee }, Val::SlicePtr { ptr, len }) => {
            if let Ty::Slice { elem } = pointee.as_ref()
                && let Ty::Int(ity) = elem.as_ref()
                && let Some(alloc_id) = ptr.alloc_id
            {
                let lay = int_layout(ity.width);
                out.push(RefAccessSpan {
                    is_mut: *mutability == Mutability::Mut,
                    alloc_id,
                    offset: ptr.offset_bytes,
                    size: u128::from(*len) * u128::from(lay.size),
                });
            }
        }
        (Ty::Ref { mutability, pointee }, Val::Ptr(p)) => {
            if let (Some(lay), Some(alloc_id)) = (layout_of_ty(pointee, true), p.alloc_id) {
                out.push(RefAccessSpan {
                    is_mut: *mutability == Mutability::Mut,
                    alloc_id,
                    offset: p.offset_bytes,
                    size: u128::from(lay.size),
                });
            }
        }
        (Ty::Tuple { fields }, Val::Tuple(vals)) => {
            for (t, v) in fields.iter().zip(vals.iter()) {
                collect_spans(t, v, out);
            }
        }
        (Ty::Option { elem }, Val::OptionVal(Some(inner))) => {
            collect_spans(elem, inner, out);
        }
        _ => {}
    }
}
