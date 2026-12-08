// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema v5 Profile v2 entry memory validation, owned-buffer walk,
//! recursive ADT checks, and live-ZST helpers aligned with
//! `Trusted.MirSemantics.{Bytes,Enum,Memory}`.

use alloc::{boxed::Box, collections::BTreeSet, vec::Vec};

use super::{
    Allocation, ISIZE_MAX_BYTES, MAX_HOST_DECODE_NODES, MemoryState, OWNED_WALK_PTR_REF_MSG,
    RefAccessSpan, TargetEndian, WALK_DEPTH_LIMIT_MSG, decode_val_with_budget, int_layout,
    layout_of_ty, offset_is_aligned, slice_from_raw_parts_check,
};
use crate::{
    ir::{AdtEnumTy, IntWidth, Mutability, StructTy, Ty},
    value::{
        AllocByte, FaultDetail, FaultKind, PtrVal, UbClass, Val, enum_admitted,
        is_supported_v1_local_ty,
    },
};

fn unsup(m: &'static str) -> FaultDetail {
    FaultDetail::unsupported(m)
}
fn ud(m: &'static str) -> FaultDetail {
    FaultDetail::undefined(m)
}
fn req(ok: bool, m: &'static str) -> Result<(), FaultDetail> {
    ok.then_some(()).ok_or_else(|| unsup(m))
}
fn req_ud(ok: bool, m: &'static str) -> Result<(), FaultDetail> {
    ok.then_some(()).ok_or_else(|| ud(m))
}
fn box_inner(pt: &Ty) -> &Ty {
    if let Ty::Slice { elem } = pt { elem } else { pt }
}

fn simd_admitted(elem: crate::ir::SimdElemTy, lanes: usize, align_log2: u32) -> bool {
    let eb = match elem {
        crate::ir::SimdElemTy::Int(ity) => ity.width.byte_size() as u64,
        crate::ir::SimdElemTy::Float { width } => match width {
            crate::ir::FloatWidth::F32 => 4,
            crate::ir::FloatWidth::F64 => 8,
        },
    };
    let ealign = eb.trailing_zeros();
    let Some(size) = (lanes as u64).checked_mul(eb) else {
        return false;
    };
    (1..=32768).contains(&lanes)
        && size < (1u64 << 61)
        && align_log2 >= ealign
        && align_log2 <= 29
        && size.is_multiple_of(1u64 << align_log2)
}

fn is_inhabited(ty: &Ty) -> bool {
    match ty {
        Ty::Bool
        | Ty::Char
        | Ty::Ordering
        | Ty::Unit
        | Ty::Int(_)
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::OverflowPair(_)
        | Ty::RecSelf { .. }
        | Ty::Option { .. }
        | Ty::RawPtr { .. }
        | Ty::Vec { .. } => true,
        Ty::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
        Ty::Never | Ty::Slice { .. } | Ty::Str | Ty::Unsupported => false,
        Ty::Enum(ety) => enum_admitted(ety),
        Ty::Array { elem, len } => *len == 0 || is_inhabited(elem),
        Ty::Tuple { fields } => fields.iter().all(is_inhabited),
        Ty::Struct(s) => s.fields.iter().all(is_inhabited),
        Ty::AdtEnum(a) => a.variants.iter().any(is_inhabited),
        Ty::RecAdt { defn, .. } => is_inhabited(defn),
        Ty::Ref { pointee, .. } => {
            matches!(**pointee, Ty::Slice { .. } | Ty::Str) || is_inhabited(pointee)
        }
        Ty::Box { pointee } => matches!(**pointee, Ty::Slice { .. }) || is_inhabited(pointee),
        Ty::RangeTo { elem } | Ty::RangeFrom { elem } | Ty::Range { elem } => elem.is_usize(),
    }
}

fn is_owned_data(ty: &Ty) -> bool {
    match ty {
        Ty::Vec { elem: p } | Ty::Box { pointee: p } if matches!(**p, Ty::RecSelf { .. }) => true,
        Ty::Vec { elem } | Ty::Array { elem, .. } => is_owned_data(elem),
        Ty::Box { pointee } => is_owned_data(box_inner(pointee)),
        Ty::Struct(s) => s.fields.iter().all(is_owned_data),
        Ty::Option { elem } => {
            matches!(**elem, Ty::Bool | Ty::Unit | Ty::Int(_))
                || (matches!(**elem, Ty::Vec { .. } | Ty::Box { .. }) && is_owned_data(elem))
        }
        Ty::RecAdt { defn, .. } => is_owned_data(defn),
        Ty::AdtEnum(a) => a.variants.iter().all(is_owned_data),
        t => t.as_overflow_pair().is_none() && is_supported_v1_local_ty(t),
    }
}

/// Whether `ty` contains any owned heap handle (`Vec` or `Box`).
pub fn ty_has_heap_handle_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Vec { .. } | Ty::Box { .. } => true,
        Ty::Array { elem, .. } | Ty::Option { elem } | Ty::RecAdt { defn: elem, .. } => {
            ty_has_heap_handle_v2(elem)
        }
        Ty::Tuple { fields: xs } | Ty::Struct(StructTy { fields: xs, .. }) => {
            xs.iter().any(ty_has_heap_handle_v2)
        }
        Ty::AdtEnum(a) => a.variants.iter().any(ty_has_heap_handle_v2),
        _ => false,
    }
}

/// Whether `ty` contains any reference or raw-pointer leaf (`Enum.lean:805`).
pub(super) fn ty_has_ptr_or_ref_leaf(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { .. } | Ty::RawPtr { .. } => true,
        Ty::Array { elem, .. }
        | Ty::Option { elem }
        | Ty::RangeTo { elem }
        | Ty::RangeFrom { elem }
        | Ty::Range { elem } => ty_has_ptr_or_ref_leaf(elem),
        Ty::Tuple { fields: xs } | Ty::Struct(StructTy { fields: xs, .. }) => {
            xs.iter().any(ty_has_ptr_or_ref_leaf)
        }
        Ty::AdtEnum(a) => a.variants.iter().any(ty_has_ptr_or_ref_leaf),
        Ty::RecAdt { defn, .. } => ty_has_ptr_or_ref_leaf(defn),
        _ => false,
    }
}

fn is_nested_ref_pt(pt: &Ty) -> bool {
    !matches!(pt, Ty::Slice { .. } | Ty::Ref { .. } | Ty::RawPtr { .. }) && is_owned_data(pt)
}

/// Whether `ty` is a payload enum with shared ref fields (`isRefEnumTyV2`).
pub fn is_ref_enum_ty_v2(ty: &Ty) -> bool {
    let Ty::AdtEnum(a) = ty else { return false };
    let mut has_ref = false;
    a.variants.iter().all(|v| match v {
        Ty::Struct(sv) => sv.fields.iter().all(|f| match f {
            Ty::Ref { mutability: Mutability::Shared, pointee } if is_nested_ref_pt(pointee) => {
                has_ref = true;
                true
            }
            t => is_owned_data(t) && !ty_has_heap_handle_v2(t),
        }),
        _ => false,
    }) && has_ref
}

fn subst_rec(id: u32, r: &Ty, ty: &Ty) -> Ty {
    let go = |t: &Ty| subst_rec(id, r, t);
    let gb = |t: &Ty| Box::new(go(t));
    let mv = |xs: &[Ty]| xs.iter().map(go).collect();
    match ty {
        Ty::RecSelf { id: j } if *j == id => r.clone(),
        Ty::Tuple { fields } => Ty::Tuple { fields: mv(fields) },
        Ty::Ref { mutability: m, pointee: p } => Ty::Ref { mutability: *m, pointee: gb(p) },
        Ty::RawPtr { mutability: m, pointee: p } => Ty::RawPtr { mutability: *m, pointee: gb(p) },
        Ty::Slice { elem } => Ty::Slice { elem: gb(elem) },
        Ty::Array { elem, len } => Ty::Array { elem: gb(elem), len: *len },
        Ty::Vec { elem } => Ty::Vec { elem: gb(elem) },
        Ty::Box { pointee } => Ty::Box { pointee: gb(pointee) },
        Ty::Option { elem } => Ty::Option { elem: gb(elem) },
        Ty::Struct(s) => Ty::Struct(StructTy { layout: s.layout.clone(), fields: mv(&s.fields) }),
        Ty::AdtEnum(a) => {
            let (layout, local, variants) = (a.layout.clone(), a.local, mv(&a.variants));
            Ty::AdtEnum(Box::new(AdtEnumTy { layout, local, variants }))
        }
        other => other.clone(),
    }
}

/// Check that every `RecSelf` back-edge sits directly under `Box` or `Vec` and
/// refers to the innermost enclosing `RecAdt` binder (`recTyWfV2`).
pub fn rec_ty_wf_v2(scope: Option<u32>, ty: &Ty) -> bool {
    match ty {
        Ty::RecSelf { .. } => false,
        Ty::Box { pointee: p } | Ty::Vec { elem: p } if matches!(**p, Ty::RecSelf { .. }) => {
            matches!(**p, Ty::RecSelf { id } if scope == Some(id))
        }
        Ty::RecAdt { id, defn } => {
            let ok = matches!(**defn, Ty::Struct(ref s) if s.layout.id == *id)
                || matches!(**defn, Ty::AdtEnum(ref a) if a.layout.id == *id);
            scope != Some(*id) && ok && rec_ty_wf_v2(Some(*id), defn)
        }
        Ty::Tuple { fields: xs } | Ty::Struct(StructTy { fields: xs, .. }) => {
            xs.iter().all(|f| rec_ty_wf_v2(scope, f))
        }
        Ty::AdtEnum(a) => a.variants.iter().all(|v| rec_ty_wf_v2(scope, v)),
        Ty::Ref { pointee: p, .. }
        | Ty::RawPtr { pointee: p, .. }
        | Ty::Slice { elem: p }
        | Ty::Array { elem: p, .. }
        | Ty::Vec { elem: p }
        | Ty::Box { pointee: p }
        | Ty::RangeTo { elem: p }
        | Ty::RangeFrom { elem: p }
        | Ty::Range { elem: p }
        | Ty::Option { elem: p } => rec_ty_wf_v2(scope, p),
        _ => true,
    }
}

fn close_rec(sb: Option<(u32, &Ty)>, ty: &Ty) -> Ty {
    match sb {
        Some((id, d)) => subst_rec(id, &Ty::RecAdt { id, defn: Box::new(d.clone()) }, ty),
        None => ty.clone(),
    }
}

fn raw_range_check(
    mem: &MemoryState,
    is_mut: bool,
    elem_sz: u64,
    al: u32,
    p: PtrVal,
    len: u64,
) -> Result<Option<&Allocation>, FaultDetail> {
    use UbClass::{
        InvalidReferenceProduced as Inv, SymbolicAllocAlignment as Sym,
        ZstProvenanceDeadOrOob as Zst,
    };
    let mk = |c, m| Err(FaultDetail::undefined_classified(c, m));
    let total = u128::from(len) * u128::from(elem_sz);
    if total >= u128::from(ISIZE_MAX_BYTES) {
        return mk(Inv, "range byte length exceeds isize::MAX");
    }
    let sz = total as u64;
    let Some(aid) = p.alloc_id else {
        if p.offset_bytes == 0 || sz > 0 || !offset_is_aligned(p.offset_bytes, al) {
            return mk(Inv, "invalid provenance-free pointer");
        }
        return Ok(None);
    };
    let cls = if sz == 0 { Zst } else { Inv };
    let a = mem.find(aid).ok_or_else(|| FaultDetail::undefined_classified(cls, "unknown alloc"))?;
    if !a.live || !MemoryState::is_in_bounds(a, p.offset_bytes, sz) {
        return mk(cls, "reference is dangling or out of bounds");
    }
    if !MemoryState::is_aligned(a, p.offset_bytes, al) {
        return mk(if al > a.align_log2 { Sym } else { Inv }, "reference is misaligned");
    }
    if is_mut && sz > 0 && a.mutability != Mutability::Mut {
        return mk(Inv, "mutable reference to immutable alloc");
    }
    Ok(Some(a))
}

fn dec_valid_with_budget(
    e: TargetEndian,
    ty: &Ty,
    bs: &[AllocByte],
    budget: &mut u64,
) -> Result<Val, FaultDetail> {
    let mk = |m| FaultDetail::undefined_classified(UbClass::RefPointeeUninitOrInvalid, m);
    match decode_val_with_budget(e, ty, bs, true, budget) {
        Ok(Some(v)) => Ok(v),
        Ok(None) => Err(mk("uninit or invalid value")),
        Err(err) if err.kind == FaultKind::Undefined => Err(mk(&err.reason)),
        Err(err) => Err(err),
    }
}

fn heap_elems_with_budget(
    mem: &MemoryState,
    e: TargetEndian,
    ty: &Ty,
    p: PtrVal,
    count: u64,
    budget: &mut u64,
) -> Result<Vec<Val>, FaultDetail> {
    let st = layout_of_ty(ty, true).ok_or_else(|| unsup("heap elem layout"))?.size as usize;
    let n = usize::try_from(if st == 0 { count.min(1) } else { count }).map_err(|_| ud("oob"))?;
    let (bs, s) = match p.alloc_id {
        None => (&[][..], 0),
        Some(id) => {
            let a = mem.find(id).ok_or_else(|| ud("unknown alloc"))?;
            (a.bytes.as_slice(), usize::try_from(p.offset_bytes).map_err(|_| ud("off oob"))?)
        }
    };
    (0..n)
        .map(|i| {
            let sl = if st == 0 {
                Some(&[][..])
            } else {
                i.checked_mul(st)
                    .and_then(|o| s.checked_add(o))
                    .and_then(|lo| bs.get(lo..lo.checked_add(st)?))
            };
            dec_valid_with_budget(e, ty, sl.ok_or_else(|| ud("oob"))?, budget)
        })
        .collect()
}

/// Validate an owned `Vec`/`Box` heap buffer (`ownedHeapBufValidInMem`).
pub fn owned_heap_buf_valid_in_mem(
    mem: &MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    elem: &Ty,
    p: PtrVal,
    cap: u64,
    len: u64,
) -> Result<(), FaultDetail> {
    let mut budget = MAX_HOST_DECODE_NODES;
    owned_heap_buf_valid_in_mem_with_budget(mem, endian, is_mut, elem, p, cap, len, &mut budget)
}

#[allow(clippy::too_many_arguments)]
fn owned_heap_buf_valid_in_mem_with_budget(
    mem: &MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    elem: &Ty,
    p: PtrVal,
    cap: u64,
    len: u64,
    budget: &mut u64,
) -> Result<(), FaultDetail> {
    req(p.width == IntWidth::Isize, "heap ptr width")?;
    let lay = layout_of_ty(elem, true).ok_or_else(|| unsup("heap elem layout"))?;
    req_ud(lay.size == 0 || len <= cap, "heap len > cap")?;
    let chk = if lay.size == 0 { 0 } else { cap };
    let opt_a = raw_range_check(mem, is_mut && chk > 0, lay.size, lay.align_log2, p, chk)?;
    if lay.size == 0 || cap == 0 {
        if lay.size == 0 && len > 0 {
            dec_valid_with_budget(endian, elem, &[], budget)?;
        }
        return Ok(());
    }
    let a = opt_a.ok_or_else(|| ud("no prov"))?;
    let (s, st) = (p.offset_bytes as usize, lay.size as usize);
    (0..len as usize).try_for_each(|i| {
        dec_valid_with_budget(endian, elem, &a.bytes[s + i * st..s + (i + 1) * st], budget)
            .map(|_| ())
    })?;
    let exact = p.offset_bytes == 0
        && a.bytes.len() as u64 == cap * lay.size
        && a.align_log2 == lay.align_log2;
    req_ud(exact, "owned heap buffer layout mismatch")
}

const MAX_WALK_DEPTH: usize = 512;

fn walk_owned(
    w: &mut MemWalk<'_>,
    sb: Option<(u32, &Ty)>,
    ty: &Ty,
    val: &Val,
    depth: usize,
) -> Result<(), FaultDetail> {
    let next_depth = depth.checked_sub(1).ok_or_else(|| unsup(WALK_DEPTH_LIMIT_MSG))?;
    match (ty, val) {
        (Ty::RecAdt { id, defn }, v) => walk_owned(w, Some((*id, defn)), defn, v, next_depth),
        (Ty::Vec { elem }, Val::Vec { ptr, cap, len }) => {
            w.on_buf(&close_rec(sb, elem), *ptr, *cap, *len, true, next_depth)
        }
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len: Some(len) })
            if matches!(**pointee, Ty::Slice { .. }) =>
        {
            w.on_buf(&close_rec(sb, box_inner(pointee)), *ptr, *len, *len, false, next_depth)
        }
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len: None }) => {
            let cl = close_rec(sb, pointee);
            if cl.is_unsized() {
                return Err(unsup("thin Box unsized"));
            }
            w.on_buf(&cl, *ptr, 1, 1, false, next_depth)
        }
        (Ty::Ref { .. } | Ty::RawPtr { .. }, _) => Err(unsup(OWNED_WALK_PTR_REF_MSG)),
        (Ty::Struct(StructTy { fields, .. }) | Ty::Tuple { fields }, Val::Tuple(vs))
            if fields.len() == vs.len() =>
        {
            fields.iter().zip(vs).try_for_each(|(f, v)| walk_owned(w, sb, f, v, next_depth))
        }
        (Ty::Option { elem }, Val::OptionVal(Some(v))) => walk_owned(w, sb, elem, v, next_depth),
        (Ty::Option { .. }, Val::OptionVal(None)) => Ok(()),
        (Ty::Array { elem, len }, Val::Array(vs)) => {
            req(rec_ty_wf_v2(None, &close_rec(sb, elem)), "ill-formed rec array")?;
            req_ud(vs.len() as u64 == *len, "array len mismatch")?;
            vs.iter().try_for_each(|v| walk_owned(w, sb, elem, v, next_depth))
        }
        (Ty::AdtEnum(a), Val::AdtVal { variant, payload }) => match a.variants.get(*variant) {
            Some(vty) => walk_owned(w, sb, vty, payload, next_depth),
            None => Err(ud("variant oob")),
        },
        (Ty::RecSelf { .. }, _) => Err(unsup("unbound inline RecSelf")),
        (
            Ty::Vec { .. }
            | Ty::Box { .. }
            | Ty::Struct(_)
            | Ty::Tuple { .. }
            | Ty::Option { .. }
            | Ty::Array { .. }
            | Ty::AdtEnum(_),
            _,
        ) => Err(ud("value shape disagrees with owned data type")),
        _ => Ok(()),
    }
}

struct MemWalk<'a> {
    mem: &'a MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    fuel: usize,
    vis: &'a mut BTreeSet<u64>,
    budget: &'a mut u64,
}

impl MemWalk<'_> {
    fn on_buf(
        &mut self,
        e: &Ty,
        p: PtrVal,
        cap: u64,
        len: u64,
        is_v: bool,
        depth: usize,
    ) -> Result<(), FaultDetail> {
        req(rec_ty_wf_v2(None, e), "ill-formed rec handle")?;
        if is_v {
            req_ud(cap < ISIZE_MAX_BYTES, "Vec cap > isize::MAX")?;
        }
        if let Some(aid) = p.alloc_id {
            req_ud(self.vis.insert(aid), "duplicate, cyclic, or aliasing owned heap buffer")?;
        }
        owned_heap_buf_valid_in_mem_with_budget(
            self.mem,
            self.endian,
            self.is_mut,
            e,
            p,
            cap,
            len,
            self.budget,
        )?;
        if ty_has_heap_handle_v2(e) {
            let fuel = self.fuel.checked_sub(1).ok_or_else(|| unsup("recursive fuel exhausted"))?;
            let vs = heap_elems_with_budget(self.mem, self.endian, e, p, len, self.budget)?;
            let mut next = MemWalk {
                mem: self.mem,
                endian: self.endian,
                is_mut: self.is_mut,
                fuel,
                vis: self.vis,
                budget: self.budget,
            };
            vs.iter().try_for_each(|v| walk_owned(&mut next, None, e, v, depth))?;
        }
        Ok(())
    }
}

/// Validate owned heap buffers reachable from `(ty, val)` (`ownedValidInMem`,
/// `Bytes.lean:1529-1653`).
pub fn owned_valid_in_mem(
    mem: &MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    let mut b = MAX_HOST_DECODE_NODES;
    owned_valid_in_mem_with_budget(mem, endian, is_mut, ty, val, &mut b)
}

pub(super) fn owned_valid_in_mem_with_budget(
    mem: &MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    ty: &Ty,
    val: &Val,
    budget: &mut u64,
) -> Result<(), FaultDetail> {
    walk_owned_with_vis(
        (mem, endian),
        is_mut,
        BTreeSet::new(),
        core::slice::from_ref(ty),
        core::slice::from_ref(val),
        budget,
    )
}

fn walk_owned_with_vis(
    (mem, endian): (&MemoryState, TargetEndian),
    is_mut: bool,
    mut vis: BTreeSet<u64>,
    tys: &[Ty],
    vals: &[Val],
    budget: &mut u64,
) -> Result<(), FaultDetail> {
    let mut w =
        MemWalk { mem, endian, is_mut, fuel: mem.allocations.len() + 1, vis: &mut vis, budget };
    for (ty, val) in tys.iter().zip(vals) {
        walk_owned(&mut w, None, ty, val, MAX_WALK_DEPTH)?;
    }
    Ok(())
}

fn dec_slice_elems(
    mem: &MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    aid: u64,
    off: u64,
    len: u64,
    budget: &mut u64,
) -> Result<Vec<Val>, FaultDetail> {
    let lay = layout_of_ty(elem, true).ok_or_else(|| unsup("slice elem layout"))?;
    let a = mem.find(aid).ok_or_else(|| ud("unknown alloc"))?;
    if len == 0 || lay.size == 0 {
        return Ok(Vec::new());
    }
    let st = usize::try_from(lay.size).map_err(|_| ud("elem size oob"))?;
    let n = usize::try_from(len).map_err(|_| ud("slice len oob"))?;
    let s = usize::try_from(off).map_err(|_| ud("offset oob"))?;
    let end = n.checked_mul(st).and_then(|t| s.checked_add(t)).ok_or_else(|| ud("oob"))?;
    if end > a.bytes.len() {
        return Err(ud("slice oob"));
    }
    (0..n)
        .map(|i| {
            dec_valid_with_budget(endian, elem, &a.bytes[s + i * st..s + (i + 1) * st], budget)
        })
        .collect()
}

fn ptr_valid_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    outer_vis: &[u64],
    pt: &Ty,
    p: PtrVal,
    budget: &mut u64,
) -> Result<(), FaultDetail> {
    req(is_owned_data(pt), "reference pointee outside Profile v2 fragment")?;
    let lay = layout_of_ty(pt, true).ok_or_else(|| unsup("ref pointee layout"))?;
    let slice = match raw_range_check(mem, is_mut, lay.size, lay.align_log2, p, 1)? {
        None => &[][..],
        Some(a) => &a.bytes[p.offset_bytes as usize..p.offset_bytes as usize + lay.size as usize],
    };
    let dec = dec_valid_with_budget(endian, pt, slice, budget)?;
    let mut vis: BTreeSet<u64> = outer_vis.iter().copied().collect();
    vis.extend(p.alloc_id);
    // Seed `vis` with pointee (+ outer ref) alloc
    // (`Bytes.lean:1609-1617, 1846-1847`).
    walk_owned_with_vis(
        (mem, endian),
        is_mut,
        vis,
        core::slice::from_ref(pt),
        core::slice::from_ref(&dec),
        budget,
    )
}

pub(super) fn ref_valid_in_mem_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    req_mut: Mutability,
    pt: &Ty,
    val: &Val,
    budget: &mut u64,
) -> Result<(), FaultDetail> {
    ref_valid_in_mem_from_v2(mem, endian, &[], req_mut, pt, val, budget)
}

fn ref_valid_in_mem_from_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    outer_vis: &[u64],
    req_mut: Mutability,
    pt: &Ty,
    val: &Val,
    budget: &mut u64,
) -> Result<(), FaultDetail> {
    let is_mut = req_mut == Mutability::Mut;
    match (pt, val) {
        (Ty::Str, Val::SlicePtr { ptr, len }) if !is_mut => {
            slice_from_raw_parts_check(mem, false, 1, 0, *ptr, *len).map(|_| ())
        }
        (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => {
            req(is_owned_data(elem), "slice elem unsupported")?;
            let lay = layout_of_ty(elem, true).ok_or_else(|| unsup("slice elem layout"))?;
            if matches!(**elem, Ty::Int(_)) {
                return slice_from_raw_parts_check(
                    mem,
                    is_mut,
                    lay.size,
                    lay.align_log2,
                    *ptr,
                    *len,
                )
                .map(|_| ());
            }
            if *len > 0 && !is_inhabited(elem) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::RefPointeeUninitOrInvalid,
                    "uninhabited slice",
                ));
            }
            let opt_a = raw_range_check(mem, is_mut, lay.size, lay.align_log2, *ptr, *len)?;
            if *len == 0 || lay.size == 0 {
                return Ok(());
            }
            let a = opt_a.ok_or_else(|| ud("non-empty slice missing alloc"))?;
            let vs =
                dec_slice_elems(mem, endian, elem, a.alloc_id, ptr.offset_bytes, *len, budget)?;
            if !ty_has_heap_handle_v2(elem) {
                return Ok(());
            }
            // Seed `[a.alloc_id]` (+ outer) matching `sliceValidInMemFromV2` /
            // `refValidInMem` (`Bytes.lean:1856, 1954`).
            let mut vis: BTreeSet<u64> = outer_vis.iter().copied().collect();
            vis.insert(a.alloc_id);
            let elem_tys = alloc::vec![elem.as_ref().clone(); vs.len()];
            walk_owned_with_vis((mem, endian), is_mut, vis, &elem_tys, &vs, budget)
        }
        (Ty::Ref { mutability: im, pointee: ipt }, Val::Ptr(p)) => {
            if !outer_vis.is_empty() || is_mut {
                return Err(unsup(
                    "two-level references are admitted only with a shared outer reference",
                ));
            }
            if !(crate::value::is_supported_nested_ref_v2(*im, ipt) || is_nested_ref_pt(ipt)) {
                return Err(unsup("nested reference pointee is unsupported in Profile v2"));
            }
            let lay = layout_of_ty(pt, true)
                .ok_or_else(|| unsup("two-level reference pointee has no Profile v2 layout"))?;
            let a = raw_range_check(mem, false, lay.size, lay.align_log2, *p, 1)?
                .ok_or_else(|| ud("null or provenance-free two-level reference"))?;
            let inner = dec_valid_with_budget(
                endian,
                pt,
                &a.bytes[p.offset_bytes as usize..p.offset_bytes as usize + lay.size as usize],
                budget,
            )?;
            ref_valid_in_mem_from_v2(mem, endian, &[a.alloc_id], *im, ipt, &inner, budget)
        }
        (p_ty, Val::Ptr(p)) if !p_ty.is_unsized() => {
            ptr_valid_v2(mem, endian, is_mut, outer_vis, p_ty, *p, budget)
        }
        _ => Err(unsup("reference type requires matching pointer value")),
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

#[cfg(test)]
mod simd_inhabited_tests {
    use super::*;
    use crate::ir::{FloatWidth, IntTy, IntWidth, SimdElemTy};

    #[test]
    fn simd_inhabited_matches_enum_lean_admission() {
        let u32_e = SimdElemTy::Int(IntTy { width: IntWidth::I32, signed: false });
        let f64_e = SimdElemTy::Float { width: FloatWidth::F64 };
        assert!(is_inhabited(&Ty::Simd { elem: u32_e, lanes: 4, align_log2: 4 }));
        assert!(is_inhabited(&Ty::Simd { elem: f64_e, lanes: 2, align_log2: 4 }));
        for bad in [
            Ty::Simd { elem: u32_e, lanes: 0, align_log2: 2 },
            Ty::Simd { elem: u32_e, lanes: 32769, align_log2: 4 },
            Ty::Simd { elem: u32_e, lanes: 4, align_log2: 1 },
            Ty::Simd { elem: f64_e, lanes: 2, align_log2: 5 },
            Ty::Simd { elem: u32_e, lanes: 1, align_log2: 30 },
        ] {
            assert!(!is_inhabited(&bad), "must reject {bad:?}");
        }
    }
}
