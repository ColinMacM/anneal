// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Per-local Tree Borrows freeze-map extraction (`TbProgramMeta` /
//! `MiriTypeFacts`) for `AliasingMode::TreeBorrowsV3`, aligned with Miri's
//! `visit_freeze_sensitive`
//! (`vendor/lean-miri/Miri/TreeBorrows/FreezeVisitor.lean`).

use std::collections::BTreeMap;

use rustc_abi::{FieldIdx, FieldsShape, Variants};
use rustc_hir::LangItem;
use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypingEnv},
};

use crate::{
    extract::{
        Result,
        calls::{core_def_path, core_or_alloc_def_path, is_global_allocator},
    },
    ir::{AliasingMode, TbFreezeSpan, TbLocalFacts, Ty},
};

const MAX_FREEZE_VISIT_DEPTH: usize = 64;
const MAX_MIXED_ARRAY_REPEAT: usize = 256;

/// Whether `t` is the authenticated sysroot `core::cell::UnsafeCell<T>` lang
/// item.
pub(crate) fn is_sysroot_unsafe_cell<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(
        *t.kind(),
        ty::Adt(adt, args)
            if args.len() == 1
                && tcx.is_lang_item(adt.did(), LangItem::UnsafeCell)
                && core_def_path(tcx, adt.did()).as_deref() == Some("core::cell::UnsafeCell")
    )
}

/// Whether `t` is the authenticated sysroot `core::cell::Cell<T>` wrapper.
pub(crate) fn is_sysroot_cell<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(
        *t.kind(),
        ty::Adt(adt, args)
            if args.len() == 1
                && adt.is_struct()
                && core_def_path(tcx, adt.did()).as_deref() == Some("core::cell::Cell")
    )
}

fn owned_box_pointee<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = *t.kind() else {
        return None;
    };
    if tcx.is_lang_item(adt.did(), LangItem::OwnedBox)
        && core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::boxed::Box")
        && matches!(args.len(), 1 | 2)
        && args
            .get(1)
            .is_none_or(|a| a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty)))
    {
        args[0].as_type()
    } else {
        None
    }
}

fn push_span(
    spans: &mut Vec<TbFreezeSpan>,
    offset: usize,
    size: usize,
    frozen: bool,
) -> Result<()> {
    if size == 0 {
        return Ok(());
    }
    if let Some(last) = spans.last_mut() {
        let last_end = last
            .offset
            .checked_add(last.size)
            .ok_or_else(|| "freeze span offset overflow".to_owned())?;
        if last_end != offset {
            return Err(format!(
                "non-contiguous freeze span: previous ended at {last_end}, next starts at {offset}"
            ));
        }
        if last.frozen == frozen {
            last.size = last
                .size
                .checked_add(size)
                .ok_or_else(|| "freeze span size overflow".to_owned())?;
            return Ok(());
        }
    } else if offset != 0 {
        return Err(format!("first freeze span starts at non-zero offset {offset}"));
    }
    spans.push(TbFreezeSpan { offset, size, frozen });
    Ok(())
}

fn emit_unfrozen_range(
    base_off: usize,
    size: usize,
    cursor: &mut usize,
    spans: &mut Vec<TbFreezeSpan>,
) -> Result<()> {
    if size == 0 {
        return Ok(());
    }
    if base_off < *cursor {
        return Err(format!(
            "UnsafeCell freeze visitor encountered overlapping/out-of-order fields \
             (field at {base_off} < cursor {})",
            *cursor
        ));
    }
    let frozen_gap = base_off - *cursor;
    if frozen_gap > 0 {
        push_span(spans, *cursor, frozen_gap, true)?;
        *cursor = base_off;
    }
    push_span(spans, *cursor, size, false)?;
    *cursor =
        cursor.checked_add(size).ok_or_else(|| "freeze visitor cursor overflow".to_owned())?;
    Ok(())
}

fn visit_freeze_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    base_off: usize,
    cursor: &mut usize,
    spans: &mut Vec<TbFreezeSpan>,
    depth: usize,
) -> Result<()> {
    if depth == 0 {
        return Err(format!("freeze-sensitive visitor depth exhausted on {raw_ty:?}"));
    }
    let t = tcx.erase_and_anonymize_regions(raw_ty);
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute layout during freeze scan for {t:?}: {err}"))?;
    if layout.is_unsized() {
        return Err(format!("unsized type in sized freeze scan: {t:?}"));
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("type size overflows usize in freeze scan: {t:?}"))?;

    if is_sysroot_unsafe_cell(tcx, t) {
        return emit_unfrozen_range(base_off, size, cursor, spans);
    }
    if t.is_freeze(tcx, typing_env) {
        return Ok(());
    }
    if matches!(layout.fields, FieldsShape::Union(_))
        || matches!(layout.variants, Variants::Multiple { .. })
    {
        // Mirrors Miri's `FreezeVisitor.lean:85-89`: never inspect
        // discriminants or union payloads of a `!Freeze` value; mark the whole
        // span unfrozen.
        return emit_unfrozen_range(base_off, size, cursor, spans);
    }

    match &layout.fields {
        FieldsShape::Primitive => Ok(()),
        FieldsShape::Union(_) => unreachable!("handled above"),
        FieldsShape::Arbitrary { offsets, .. } => {
            let mut fields: Vec<(usize, usize, ty::Ty<'tcx>)> = Vec::with_capacity(offsets.len());
            match *t.kind() {
                ty::Adt(adt, args) => {
                    let vidx = match layout.variants {
                        Variants::Single { index } => index,
                        Variants::Empty => return Ok(()),
                        Variants::Multiple { .. } => unreachable!("handled above"),
                    };
                    let variant = adt.variant(vidx);
                    if offsets.len() != variant.fields.len() {
                        return Err(format!(
                            "ADT field count disagrees with layout in freeze scan: {t:?}"
                        ));
                    }
                    for (idx, field) in variant.fields.iter_enumerated() {
                        let off = usize::try_from(offsets[idx].bytes())
                            .map_err(|_| format!("field offset overflows usize in {t:?}"))?;
                        let fty = tcx
                            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                            .map_err(|_| format!("failed to normalize field {idx:?} in {t:?}"))?;
                        fields.push((off, idx.as_usize(), fty));
                    }
                }
                ty::Tuple(elems) => {
                    if offsets.len() != elems.len() {
                        return Err(format!(
                            "tuple field count disagrees with layout in freeze scan: {t:?}"
                        ));
                    }
                    for (idx, elem) in elems.iter().enumerate() {
                        let off = usize::try_from(offsets[FieldIdx::from_usize(idx)].bytes())
                            .map_err(|_| format!("tuple offset overflows usize in {t:?}"))?;
                        fields.push((off, idx, elem));
                    }
                }
                ty::Closure(_, args) => {
                    let upvars = args.as_closure().upvar_tys();
                    if offsets.len() != upvars.len() {
                        return Err(format!(
                            "closure upvar count disagrees with layout in freeze scan: {t:?}"
                        ));
                    }
                    for (idx, upvar) in upvars.iter().enumerate() {
                        let off = usize::try_from(offsets[FieldIdx::from_usize(idx)].bytes())
                            .map_err(|_| format!("closure offset overflows usize in {t:?}"))?;
                        fields.push((off, idx, upvar));
                    }
                }
                _ => {
                    return Err(format!(
                        "unsupported `!Freeze` composite type in Tree Borrows freeze scan: {t:?}"
                    ));
                }
            }
            fields.sort_by_key(|&(off, idx, _)| (off, idx));
            for (off, _, fty) in fields {
                let child_off = base_off
                    .checked_add(off)
                    .ok_or_else(|| format!("field byte offset overflow in {t:?}"))?;
                visit_freeze_value(tcx, typing_env, fty, child_off, cursor, spans, depth - 1)?;
            }
            Ok(())
        }
        FieldsShape::Array { stride, count } => {
            let ty::Array(elem_ty, _) = *t.kind() else {
                return Err(format!("non-array type with Array FieldsShape in freeze scan: {t:?}"));
            };
            let count_usize = usize::try_from(*count)
                .map_err(|_| format!("array length overflows usize in freeze scan: {t:?}"))?;
            if count_usize == 0 || size == 0 {
                return Ok(());
            }
            let stride_bytes = usize::try_from(stride.bytes())
                .map_err(|_| format!("array stride overflows usize in freeze scan: {t:?}"))?;
            // Fast path: if a single element is uniformly unfrozen across its
            // entire stride, emit the whole array span in O(1).
            let elem_spans = compute_sized_freeze_spans(tcx, typing_env, elem_ty, depth - 1)?;
            if elem_spans.len() == 1 && !elem_spans[0].frozen && elem_spans[0].size == stride_bytes
            {
                return emit_unfrozen_range(base_off, size, cursor, spans);
            }
            if count_usize > MAX_MIXED_ARRAY_REPEAT {
                return Err(format!(
                    "partially-frozen `!Freeze` array of length {count_usize} exceeds \
                     Tree Borrows freeze-span limit ({MAX_MIXED_ARRAY_REPEAT}): {t:?}"
                ));
            }
            for i in 0..count_usize {
                let elem_off = i
                    .checked_mul(stride_bytes)
                    .and_then(|d| base_off.checked_add(d))
                    .ok_or_else(|| format!("array element offset overflow in {t:?}"))?;
                visit_freeze_value(tcx, typing_env, elem_ty, elem_off, cursor, spans, depth - 1)?;
            }
            Ok(())
        }
    }
}

fn compute_sized_freeze_spans<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    pointee: ty::Ty<'tcx>,
    depth: usize,
) -> Result<Vec<TbFreezeSpan>> {
    let layout = tcx
        .layout_of(typing_env.as_query_input(pointee))
        .map_err(|err| format!("failed to compute layout for {pointee:?}: {err}"))?;
    if layout.is_unsized() {
        return Err(format!("expected sized pointee in freeze scan, got {pointee:?}"));
    }
    let total_size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("pointee size overflows usize: {pointee:?}"))?;
    if total_size == 0 {
        return Ok(Vec::new());
    }
    let mut cursor = 0usize;
    let mut spans = Vec::new();
    visit_freeze_value(tcx, typing_env, pointee, 0, &mut cursor, &mut spans, depth)?;
    if cursor < total_size {
        push_span(&mut spans, cursor, total_size - cursor, true)?;
    } else if cursor != total_size {
        return Err(format!(
            "freeze visitor cursor {cursor} exceeded total size {total_size} for {pointee:?}"
        ));
    }
    Ok(spans)
}

fn compute_pointee_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_pointee: ty::Ty<'tcx>,
) -> Result<Option<TbLocalFacts>> {
    let pointee = tcx.erase_and_anonymize_regions(raw_pointee);
    if !pointee.is_unpin(tcx, typing_env) {
        return Err(format!(
            "!Unpin reference/Box pointee is unsupported under TreeBorrowsV3: {pointee:?}"
        ));
    }
    if pointee.is_freeze(tcx, typing_env) {
        return Ok(None);
    }
    if let ty::Slice(elem) = *pointee.kind() {
        let elem_spans = compute_sized_freeze_spans(tcx, typing_env, elem, MAX_FREEZE_VISIT_DEPTH)?;
        let uniformly_unfrozen =
            elem_spans.is_empty() || (elem_spans.len() == 1 && !elem_spans[0].frozen);
        if !uniformly_unfrozen {
            return Err(format!(
                "reference/Box to slice of partially-frozen `!Freeze` elements is unsupported \
                 under TreeBorrowsV3: {pointee:?}"
            ));
        }
        return Ok(Some(TbLocalFacts {
            is_freeze: false,
            is_unpin: true,
            is_unsafe_unpin: true,
            freeze_spans: Vec::new(),
            is_dyn_trait: false,
        }));
    }
    let spans = compute_sized_freeze_spans(tcx, typing_env, pointee, MAX_FREEZE_VISIT_DEPTH)?;
    // When all bytes are uniformly unfrozen (or ZST), `freeze_spans = []` with
    // `is_freeze = false` normalizes to `[0, size) -> frozen = false` in Lean.
    let freeze_spans = if spans.len() == 1 && !spans[0].frozen { Vec::new() } else { spans };
    Ok(Some(TbLocalFacts {
        is_freeze: false,
        is_unpin: true,
        is_unsafe_unpin: true,
        freeze_spans,
        is_dyn_trait: false,
    }))
}

fn contains_ref_or_box_to_non_freeze<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    depth: usize,
) -> Result<bool> {
    if depth == 0 {
        return Err(format!("nested !Freeze ref scan depth exhausted on {raw_ty:?}"));
    }
    let t = tcx.erase_and_anonymize_regions(raw_ty);
    if let Some(pt) = owned_box_pointee(tcx, t) {
        return Ok(!pt.is_freeze(tcx, typing_env)
            || contains_ref_or_box_to_non_freeze(tcx, typing_env, pt, depth - 1)?);
    }
    match *t.kind() {
        ty::Ref(_, pt, _) => Ok(!pt.is_freeze(tcx, typing_env)
            || contains_ref_or_box_to_non_freeze(tcx, typing_env, pt, depth - 1)?),
        ty::RawPtr(_, _) => Ok(false),
        ty::Array(elem, _) | ty::Slice(elem) => {
            contains_ref_or_box_to_non_freeze(tcx, typing_env, elem, depth - 1)
        }
        ty::Tuple(elems) => {
            for elem in elems {
                if contains_ref_or_box_to_non_freeze(tcx, typing_env, elem, depth - 1)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        ty::Adt(adt, args) => {
            if core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::vec::Vec")
                && let Some(elem) = args.first().and_then(|a| a.as_type())
            {
                return contains_ref_or_box_to_non_freeze(tcx, typing_env, elem, depth - 1);
            }
            for variant in adt.variants() {
                for field in &variant.fields {
                    let fty = tcx
                        .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                        .map_err(|_| {
                            format!("failed to normalize field in nested !Freeze scan: {t:?}")
                        })?;
                    if contains_ref_or_box_to_non_freeze(tcx, typing_env, fty, depth - 1)? {
                        return Ok(true);
                    }
                }
            }
            Ok(false)
        }
        ty::Closure(_, args) => {
            for upvar in args.as_closure().upvar_tys() {
                if contains_ref_or_box_to_non_freeze(tcx, typing_env, upvar, depth - 1)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// Collect per-struct-field `TbLocalFacts` for any struct reachable through
/// `raw_ty` (aligned with the lowered `ir_ty`), returning `Err` if a
/// non-struct composite (tuple, array, enum, or closure) or a nested ref/Box
/// pointee embeds a reference or `Box` to a `!Freeze` pointee.
fn collect_struct_field_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    ir_ty: &Ty,
    depth: usize,
    struct_facts: &mut BTreeMap<(u32, usize), TbLocalFacts>,
    context: &str,
) -> Result<()> {
    if depth == 0 {
        return Err(format!("nested !Freeze ref scan depth exhausted on {raw_ty:?}"));
    }
    let t = tcx.erase_and_anonymize_regions(raw_ty);
    if let (ty::Adt(adt, args), Ty::Struct(sty)) = (*t.kind(), ir_ty)
        && adt.is_struct()
        && !adt.is_manually_drop()
        && adt.non_enum_variant().fields.len() == sty.fields().len()
    {
        let sid = sty.layout().id();
        for (idx, (field, ir_field)) in
            adt.non_enum_variant().fields.iter().zip(sty.fields()).enumerate()
        {
            let fty = tcx
                .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                .map_err(|_| {
                    format!("failed to normalize field in nested !Freeze scan: {t:?}")
                })?;
            let fty = tcx.erase_and_anonymize_regions(fty);
            if let ty::Ref(_, pointee, _) = *fty.kind() {
                if let Some(facts) = compute_pointee_facts(tcx, typing_env, pointee)? {
                    if let Some(existing) = struct_facts.get(&(sid, idx))
                        && existing != &facts
                    {
                        return Err(format!(
                            "{context}: conflicting Tree Borrows field facts for struct \
                             id {sid} field {idx}: {t:?}"
                        ));
                    }
                    struct_facts.insert((sid, idx), facts);
                }
                if contains_ref_or_box_to_non_freeze(tcx, typing_env, pointee, depth - 1)? {
                    return Err(format!(
                        "{context} has nested reference/Box to `!Freeze` pointee, which is \
                         unsupported until per-field TbTypeMeta lands: {raw_ty:?}"
                    ));
                }
            } else if let Some(pointee) = owned_box_pointee(tcx, fty) {
                if let Some(facts) = compute_pointee_facts(tcx, typing_env, pointee)? {
                    if let Some(existing) = struct_facts.get(&(sid, idx))
                        && existing != &facts
                    {
                        return Err(format!(
                            "{context}: conflicting Tree Borrows field facts for struct \
                             id {sid} field {idx}: {t:?}"
                        ));
                    }
                    struct_facts.insert((sid, idx), facts);
                }
                if contains_ref_or_box_to_non_freeze(tcx, typing_env, pointee, depth - 1)? {
                    return Err(format!(
                        "{context} has nested reference/Box to `!Freeze` pointee, which is \
                         unsupported until per-field TbTypeMeta lands: {raw_ty:?}"
                    ));
                }
            } else {
                collect_struct_field_facts(
                    tcx,
                    typing_env,
                    fty,
                    ir_field,
                    depth - 1,
                    struct_facts,
                    context,
                )?;
            }
        }
        return Ok(());
    }
    if let (ty::Tuple(elems), Ty::Tuple { fields: ir_elems }) = (*t.kind(), ir_ty)
        && elems.len() == ir_elems.len()
    {
        for (elem, ir_elem) in elems.iter().zip(ir_elems) {
            collect_struct_field_facts(
                tcx,
                typing_env,
                elem,
                ir_elem,
                depth - 1,
                struct_facts,
                context,
            )?;
        }
        return Ok(());
    }
    if let (ty::Array(elem, _), Ty::Array { elem: ir_elem, .. }) = (*t.kind(), ir_ty) {
        return collect_struct_field_facts(
            tcx,
            typing_env,
            elem,
            ir_elem,
            depth - 1,
            struct_facts,
            context,
        );
    }
    if contains_ref_or_box_to_non_freeze(tcx, typing_env, t, depth)? {
        return Err(format!(
            "composite {context} contains a reference or Box to a `!Freeze` pointee, \
             which is unsupported until per-field TbTypeMeta lands: {raw_ty:?}"
        ));
    }
    Ok(())
}

fn inspect_local_tb_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_tys: &[Ty],
    idx: usize,
    raw: ty::Ty<'tcx>,
    out: &mut Vec<(usize, TbLocalFacts)>,
    struct_facts: &mut BTreeMap<(u32, usize), TbLocalFacts>,
) -> Result<()> {
    let raw_ty = tcx.erase_and_anonymize_regions(raw);
    let ir_ty = local_tys.get(idx);
    if let ty::Ref(_, pointee, _) = *raw_ty.kind() {
        if let Some(facts) = compute_pointee_facts(tcx, typing_env, pointee)? {
            out.push((idx, facts));
        }
        if contains_ref_or_box_to_non_freeze(tcx, typing_env, pointee, MAX_FREEZE_VISIT_DEPTH)? {
            return Err(format!(
                "local _{idx} has nested reference/Box to `!Freeze` pointee, which is \
                 unsupported until per-field TbTypeMeta lands: {raw_ty:?}"
            ));
        }
    } else if let ty::RawPtr(pointee, _) = *raw_ty.kind()
        && matches!(ir_ty, Some(Ty::Ref { .. }))
    {
        // Promoted `BoxAsRef` temporary (`promote_box_as_ref` retyped a
        // `*const P` temporary to `&P`): attach `P`'s freeze facts.
        if let Some(facts) = compute_pointee_facts(tcx, typing_env, pointee)? {
            out.push((idx, facts));
        }
    } else if let Some(pointee) = owned_box_pointee(tcx, raw_ty) {
        if let Some(facts) = compute_pointee_facts(tcx, typing_env, pointee)? {
            out.push((idx, facts));
        }
        if contains_ref_or_box_to_non_freeze(tcx, typing_env, pointee, MAX_FREEZE_VISIT_DEPTH)? {
            return Err(format!(
                "local _{idx} has nested reference/Box to `!Freeze` pointee, which is \
                 unsupported until per-field TbTypeMeta lands: {raw_ty:?}"
            ));
        }
    } else if let Some(ir_ty) = ir_ty {
        let ctx = format!("local _{idx}");
        collect_struct_field_facts(
            tcx,
            typing_env,
            raw_ty,
            ir_ty,
            MAX_FREEZE_VISIT_DEPTH,
            struct_facts,
            &ctx,
        )?;
    }
    Ok(())
}

/// Extract per-local and per-struct-field Tree Borrows `TbLocalFacts`
/// (`Body.tbMeta` / `TbProgramMeta`) for all locals in `body` (plus any
/// appended locals whose `rustc` types are recorded in `extra_local_raw_tys`)
/// under `aliasing_mode`.
///
/// Under `NoAliasingV2`, always returns empty vectors. Under `TreeBorrowsV3`,
/// populates exact per-byte freeze maps for every direct `&P`, `&mut P`, or
/// `Box<P>` local (and struct field) whose pointee `P` is `!Freeze`, and fails
/// closed if any non-struct composite local embeds a reference or `Box` to a
/// `!Freeze` pointee.
pub(crate) fn extract_body_tb_local_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    erased_locals: &[bool],
    never_locals: &[bool],
    local_tys: &[Ty],
    extra_local_raw_tys: &[Option<ty::Ty<'tcx>>],
    aliasing_mode: AliasingMode,
) -> Result<(Vec<(usize, TbLocalFacts)>, Vec<((u32, usize), TbLocalFacts)>)> {
    if aliasing_mode != AliasingMode::TreeBorrowsV3 {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut out = Vec::new();
    let mut struct_facts: BTreeMap<(u32, usize), TbLocalFacts> = BTreeMap::new();
    for (local, decl) in body.local_decls.iter_enumerated() {
        let idx = local.as_usize();
        if erased_locals.get(idx).copied().unwrap_or(false)
            || never_locals.get(idx).copied().unwrap_or(false)
        {
            continue;
        }
        // Dead unmentioned locals replaced with `()` carry no reference.
        if local_tys.get(idx) == Some(&Ty::Unit) && !decl.ty.is_unit() {
            continue;
        }
        inspect_local_tb_facts(
            tcx,
            typing_env,
            local_tys,
            idx,
            decl.ty,
            &mut out,
            &mut struct_facts,
        )?;
    }
    let orig_len = body.local_decls.len();
    for (offset, opt_raw) in extra_local_raw_tys.iter().enumerate() {
        if let Some(raw_ty) = *opt_raw {
            inspect_local_tb_facts(
                tcx,
                typing_env,
                local_tys,
                orig_len + offset,
                raw_ty,
                &mut out,
                &mut struct_facts,
            )?;
        }
    }
    Ok((out, struct_facts.into_iter().collect()))
}

/// Extract signature-level Tree Borrows `TbLocalFacts` (`Body.tbMeta`) for an
/// external stub (`locals = [output, inputs...]`) under `aliasing_mode`.
pub(crate) fn extract_stub_tb_local_facts<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    output: ty::Ty<'tcx>,
    inputs: &[ty::Ty<'tcx>],
    local_tys: &[Ty],
    aliasing_mode: AliasingMode,
) -> Result<(Vec<(usize, TbLocalFacts)>, Vec<((u32, usize), TbLocalFacts)>)> {
    if aliasing_mode != AliasingMode::TreeBorrowsV3 {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut out = Vec::new();
    let mut struct_facts: BTreeMap<(u32, usize), TbLocalFacts> = BTreeMap::new();
    inspect_local_tb_facts(tcx, typing_env, local_tys, 0, output, &mut out, &mut struct_facts)?;
    for (i, &input) in inputs.iter().enumerate() {
        inspect_local_tb_facts(
            tcx,
            typing_env,
            local_tys,
            i + 1,
            input,
            &mut out,
            &mut struct_facts,
        )?;
    }
    Ok((out, struct_facts.into_iter().collect()))
}
